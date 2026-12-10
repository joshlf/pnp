/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GT24FregeUnificationAndShoenfield
import PNP.GT24WeakExpanderClosureCore

/-!
# GT '24 Canonical Merged Formulas, Formula Assignments, & `Lemmas 30–31`

Formalizes the canonical merged-formula AST and bottom-up formula-restriction core of Svyatoslav
Gryaznov and Navid Talebanfard, *"Bounded-Depth Frege Lower Bounds for Random 3-CNFs via
Deterministic Restrictions"* (`arXiv:2403.02275v3`, `https://doi.org/10.48550/arXiv.2403.02275`),
Sections 3.1 and 5:

1. **Canonical Merged Formulas (`MergedForm n`) & `toMerged` Translation (`Section 1`):**
   - Defines unbounded-fan-in `{¬, ⋁, 0, 1}` formulas `MergedForm n` over `Fin n` with a
     computable injective encoding `encode : MergedForm n → Nat` (giving `DecidableEq` and a
     canonical strictly sorted representation for disjunctions `.disj cs` of length `≥ 2` without
     nested `.disj` or `.const` children).
   - Implements `mkNeg` **without** double-negation cancellation (guaranteeing that restriction
     never turns a non-disjunction child into a disjunction, preserving fan-in bounds in
     `Claim 23`), while applying `cancelNeg` once during `toMerged` so `(toMerged φ).depth ≤
     altDepth φ` and `|dagMergedSubforms d| ≤ |dagSubforms d| + 2`.

2. **Formula Assignments (`FormulaAssign n`), Bottom-Up Restriction, & `Lemmas 30–31` (`Section 2`):**
   - Formalizes GT '24 Definition 7 (`IsFormulaAssign`: functional assignments to variables and
     `1`-assigned canonical disjunctions) and Definition 8 (`restrictFormula`: bottom-up
     constant propagation with disjunction weakening).
   - Proves canonical/depth/variable/fan-in preservation, **`Lemma 30`** (unconditional
     idempotence `(C|σ)|σ = C|σ` and subformula idempotence), **`Lemma 31`** (distributivity
     over `mkOr` and non-constant commutation), and exact variable-assignment composition.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GT24FormulaAssignmentsCore

open PNP.FiniteSearch
open PNP.GeneralFregeRobustness
open PNP.GT24FregeUnificationAndShoenfield
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.GT24WeakExpanderClosureCore

/-! ## Section 1: Canonical Merged Formulas (`MergedForm n`) & `toMerged` Translation -/

/-- Unbounded-fan-in propositional formulas over `{¬, ⋁, 0, 1}` on `n` variables `Fin n`. -/
inductive MergedForm (n : Nat) : Type where
  | const (b : Bool) : MergedForm n
  | var (v : Fin n) : MergedForm n
  | neg (φ : MergedForm n) : MergedForm n
  | disj (cs : List (MergedForm n)) : MergedForm n

namespace MergedForm

/-- Cantor pairing function `Nat × Nat → Nat` used for a computable injective AST encoding. -/
def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private theorem pairNat_inj {a₁ b₁ a₂ b₂ : Nat} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  dsimp only [pairNat] at h
  have htri : ∀ s : Nat, 2 * (s * (s + 1) / 2) = s * (s + 1) := by
    intro s
    have heven : 2 ∣ s * (s + 1) := by
      rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    exact Nat.mul_div_cancel' heven
  have hs : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      have h1 : 2 * ((a₁ + b₁) * (a₁ + b₁ + 1) / 2 + b₁) <
          2 * ((a₂ + b₂) * (a₂ + b₂ + 1) / 2 + b₂) := by
        nlinarith [htri (a₁ + b₁), htri (a₂ + b₂)]
      omega
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      have h1 : 2 * ((a₂ + b₂) * (a₂ + b₂ + 1) / 2 + b₂) <
          2 * ((a₁ + b₁) * (a₁ + b₁ + 1) / 2 + b₁) := by
        nlinarith [htri (a₁ + b₁), htri (a₂ + b₂)]
      omega
  rw [hs] at h
  have hb : b₁ = b₂ := by omega
  exact ⟨by omega, hb⟩

/-- Computable injective encoding `MergedForm n → Nat` yielding a canonical total order and
`DecidableEq` without nested-inductive deriving issues. -/
def encode {n : Nat} : MergedForm n → Nat
  | .const false => 0
  | .const true => 1
  | .var v => 4 * v.val + 2
  | .neg φ => 4 * φ.encode + 3
  | .disj cs => 4 * encodeList cs + 4
where
  encodeList : List (MergedForm n) → Nat
    | [] => 0
    | c :: cs => pairNat c.encode (encodeList cs) + 1

private theorem encode_injective_aux {n : Nat} :
    ∀ (φ ψ : MergedForm n), φ.encode = ψ.encode → φ = ψ
  | .const false, .const false, _ => rfl
  | .const true, .const true, _ => rfl
  | .var v, .var w, h => by
      simp only [encode] at h
      exact congrArg MergedForm.var (Fin.ext (by omega))
  | .neg a, .neg b, h => by
      simp only [encode] at h
      exact congrArg MergedForm.neg (encode_injective_aux a b (by omega))
  | .disj xs, .disj ys, h => by
      simp only [encode] at h
      have hlist : ∀ (as bs : List (MergedForm n)),
          (∀ a ∈ as, ∀ b, a.encode = b.encode → a = b) →
          encode.encodeList as = encode.encodeList bs → as = bs := by
        intro as
        induction as with
        | nil =>
            intro bs _ hEq
            cases bs with
            | nil => rfl
            | cons _ _ => simp [encode.encodeList] at hEq
        | cons a as ih =>
            intro bs hinj hEq
            cases bs with
            | nil => simp [encode.encodeList] at hEq
            | cons b bs =>
                simp only [encode.encodeList, Nat.add_right_cancel_iff] at hEq
                have ⟨he1, he2⟩ := pairNat_inj hEq
                have hab := hinj a List.mem_cons_self b he1
                have hrest := ih bs (fun x hx => hinj x (List.mem_cons_of_mem _ hx)) he2
                rw [hab, hrest]
      exact congrArg MergedForm.disj
        (hlist xs ys (fun a _ b h' => encode_injective_aux a b h') (by omega))
  | .const false, .const true, h => by simp [encode] at h
  | .const false, .var _, h => by simp [encode] at h
  | .const false, .neg _, h => by simp [encode] at h
  | .const false, .disj _, h => by simp [encode] at h
  | .const true, .const false, h => by simp [encode] at h
  | .const true, .var _, h => by simp [encode] at h
  | .const true, .neg _, h => by simp [encode] at h
  | .const true, .disj _, h => by simp [encode] at h
  | .var _, .const false, h => by simp [encode] at h
  | .var _, .const true, h => by simp [encode] at h
  | .var _, .neg _, h => by simp [encode] at h; omega
  | .var _, .disj _, h => by simp [encode] at h; omega
  | .neg _, .const false, h => by simp [encode] at h
  | .neg _, .const true, h => by simp [encode] at h
  | .neg _, .var _, h => by simp [encode] at h; omega
  | .neg _, .disj _, h => by simp [encode] at h; omega
  | .disj _, .const false, h => by simp [encode] at h
  | .disj _, .const true, h => by simp [encode] at h
  | .disj _, .var _, h => by simp [encode] at h; omega
  | .disj _, .neg _, h => by simp [encode] at h; omega
termination_by φ => sizeOf φ

/-- Injectivity of `MergedForm.encode`. -/
theorem encode_injective {n : Nat} {φ ψ : MergedForm n} (h : φ.encode = ψ.encode) : φ = ψ :=
  encode_injective_aux φ ψ h

/-- Computable decidable equality on `MergedForm n` derived from `encode_injective`. -/
instance instDecidableEq {n : Nat} : DecidableEq (MergedForm n) := fun φ ψ =>
  decidable_of_iff (φ.encode = ψ.encode) ⟨encode_injective, congrArg encode⟩

/-- Boolean evaluation of `MergedForm n` under total assignment `a : Assignment n`. -/
def eval {n : Nat} : MergedForm n → Assignment n → Bool
  | .const b, _ => b
  | .var v, a => a v
  | .neg φ, a => !(eval φ a)
  | .disj cs, a => evalList cs a
where
  evalList : List (MergedForm n) → Assignment n → Bool
    | [], _ => false
    | c :: cs, a => eval c a || evalList cs a

private theorem evalList_eq_any {n : Nat} (cs : List (MergedForm n)) (a : Assignment n) :
    eval.evalList cs a = cs.any (fun c => c.eval a) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [eval.evalList, ih]

/-- Evaluation of `.disj cs` equals `true` iff some child `c ∈ cs` evaluates to `true`. -/
theorem eval_disj_iff {n : Nat} (cs : List (MergedForm n)) (a : Assignment n) :
    (MergedForm.disj cs).eval a = true ↔ ∃ c ∈ cs, c.eval a = true := by
  simp [eval, evalList_eq_any]

/-- Finite set of variables occurring in a `MergedForm n`. -/
def vars {n : Nat} : MergedForm n → Finset (Fin n)
  | .const _ => ∅
  | .var v => {v}
  | .neg φ => φ.vars
  | .disj cs => varsList cs
where
  varsList : List (MergedForm n) → Finset (Fin n)
    | [] => ∅
    | c :: cs => c.vars ∪ varsList cs

private theorem mem_varsList_iff {n : Nat} (cs : List (MergedForm n)) (v : Fin n) :
    v ∈ vars.varsList cs ↔ ∃ c ∈ cs, v ∈ c.vars := by
  induction cs with
  | nil => simp [vars.varsList]
  | cons c cs ih =>
      simp only [vars.varsList, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨x, hx, hv⟩)
        · exact ⟨c, Or.inl rfl, h⟩
        · exact ⟨x, Or.inr hx, hv⟩
      · rintro ⟨x, rfl | hx, hv⟩
        · exact Or.inl hv
        · exact Or.inr ⟨x, hx, hv⟩

/-- Variable membership in `.disj cs`. -/
theorem mem_vars_disj_iff {n : Nat} (cs : List (MergedForm n)) (v : Fin n) :
    v ∈ (MergedForm.disj cs).vars ↔ ∃ c ∈ cs, v ∈ c.vars :=
  mem_varsList_iff cs v

/-- Evaluation of `φ : MergedForm n` depends only on variables in `φ.vars`. -/
theorem eval_congr_vars {n : Nat} :
    ∀ (φ : MergedForm n) (a₁ a₂ : Assignment n),
      (∀ v ∈ φ.vars, a₁ v = a₂ v) → φ.eval a₁ = φ.eval a₂
  | .const _, _, _, _ => rfl
  | .var v, a₁, a₂, h => h v (Finset.mem_singleton_self v)
  | .neg φ, a₁, a₂, h => by
      simp only [eval, eval_congr_vars φ a₁ a₂ h]
  | .disj cs, a₁, a₂, h => by
      have hlist : ∀ xs : List (MergedForm n),
          (∀ x ∈ xs, ∀ v ∈ x.vars, a₁ v = a₂ v) →
          (∀ x ∈ xs, (∀ v ∈ x.vars, a₁ v = a₂ v) → x.eval a₁ = x.eval a₂) →
          eval.evalList xs a₁ = eval.evalList xs a₂ := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons x xs ih =>
            intro hvars hev
            simp only [eval.evalList,
              hev x List.mem_cons_self (hvars x List.mem_cons_self),
              ih (fun y hy => hvars y (List.mem_cons_of_mem _ hy))
                 (fun y hy => hev y (List.mem_cons_of_mem _ hy))]
      exact hlist cs
        (fun x hx v hv => h v ((mem_vars_disj_iff cs v).mpr ⟨x, hx, hv⟩))
        (fun x _ hxv => eval_congr_vars x a₁ a₂ hxv)
termination_by φ => sizeOf φ

/-- Formula depth of a `MergedForm n` (`0` for constants/variables, `+1` per `¬` or `⋁`). -/
def depth {n : Nat} : MergedForm n → Nat
  | .const _ => 0
  | .var _ => 0
  | .neg φ => φ.depth + 1
  | .disj cs => depthList cs + 1
where
  depthList : List (MergedForm n) → Nat
    | [] => 0
    | c :: cs => max c.depth (depthList cs)

private theorem depthList_le_iff {n : Nat} (cs : List (MergedForm n)) (d : Nat) :
    depth.depthList cs ≤ d ↔ ∀ c ∈ cs, c.depth ≤ d := by
  induction cs with
  | nil => simp [depth.depthList]
  | cons c cs ih =>
      simp only [depth.depthList, Nat.max_le, ih, List.mem_cons]
      constructor
      · rintro ⟨hc, hcs⟩ x (rfl | hx)
        · exact hc
        · exact hcs x hx
      · intro h
        exact ⟨h c (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

/-- Number of non-constant AST nodes in a `MergedForm n` (strictly decreases whenever any
non-constant subformula is collapsed to a constant). -/
def nonConstNodes {n : Nat} : MergedForm n → Nat
  | .const _ => 0
  | .var _ => 1
  | .neg φ => φ.nonConstNodes + 1
  | .disj cs => nonConstNodesList cs + 1
where
  nonConstNodesList : List (MergedForm n) → Nat
    | [] => 0
    | c :: cs => c.nonConstNodes + nonConstNodesList cs

/-- `nonConstNodes φ = 0` iff `φ` is a constant `.const b`. -/
theorem nonConstNodes_eq_zero_iff {n : Nat} (φ : MergedForm n) :
    φ.nonConstNodes = 0 ↔ ∃ b : Bool, φ = .const b := by
  cases φ with
  | const b => exact ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩
  | var _ => simp [nonConstNodes]
  | neg _ => simp [nonConstNodes]
  | disj _ => simp [nonConstNodes]

/-- Finite set of all subformulas of a `MergedForm n`. -/
def subforms {n : Nat} : MergedForm n → Finset (MergedForm n)
  | .const b => {.const b}
  | .var v => {.var v}
  | .neg φ => insert (.neg φ) φ.subforms
  | .disj cs => insert (.disj cs) (subformsList cs)
where
  subformsList : List (MergedForm n) → Finset (MergedForm n)
    | [] => ∅
    | c :: cs => c.subforms ∪ subformsList cs

/-- Every formula belongs to its own `subforms`. -/
theorem mem_subforms_self {n : Nat} (φ : MergedForm n) : φ ∈ φ.subforms := by
  cases φ <;> simp [subforms]

private theorem mem_subformsList_iff {n : Nat} (cs : List (MergedForm n)) (u : MergedForm n) :
    u ∈ subforms.subformsList cs ↔ ∃ c ∈ cs, u ∈ c.subforms := by
  induction cs with
  | nil => simp [subforms.subformsList]
  | cons c cs ih =>
      simp only [subforms.subformsList, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨x, hx, hu⟩)
        · exact ⟨c, Or.inl rfl, h⟩
        · exact ⟨x, Or.inr hx, hu⟩
      · rintro ⟨x, rfl | hx, hu⟩
        · exact Or.inl hu
        · exact Or.inr ⟨x, hx, hu⟩

/-- Subformula membership in `.disj cs`. -/
theorem mem_subforms_disj_iff {n : Nat} (cs : List (MergedForm n)) (u : MergedForm n) :
    u ∈ (MergedForm.disj cs).subforms ↔ u = .disj cs ∨ ∃ c ∈ cs, u ∈ c.subforms := by
  simp [subforms, mem_subformsList_iff]

/-- Every child of `.disj cs` belongs to `(.disj cs).subforms`. -/
theorem child_mem_subforms_disj {n : Nat} {cs : List (MergedForm n)} {c : MergedForm n}
    (hc : c ∈ cs) : c ∈ (MergedForm.disj cs).subforms :=
  (mem_subforms_disj_iff cs c).mpr (Or.inr ⟨c, hc, mem_subforms_self c⟩)

/-- Transitivity of subformula inclusion: `ψ ∈ φ.subforms → ψ.subforms ⊆ φ.subforms`. -/
theorem subforms_trans {n : Nat} :
    ∀ (φ ψ : MergedForm n), ψ ∈ φ.subforms → ψ.subforms ⊆ φ.subforms
  | .const _, ψ, h => by simp [subforms] at h; subst h; exact Finset.Subset.refl _
  | .var _, ψ, h => by simp [subforms] at h; subst h; exact Finset.Subset.refl _
  | .neg φ, ψ, h => by
      simp only [subforms, Finset.mem_insert] at h
      rcases h with rfl | h'
      · exact Finset.Subset.refl _
      · exact Finset.Subset.trans (subforms_trans φ ψ h') (Finset.subset_insert _ _)
  | .disj cs, ψ, h => by
      rw [mem_subforms_disj_iff] at h
      rcases h with rfl | ⟨c, hc, hψc⟩
      · exact Finset.Subset.refl _
      · intro u hu
        have huc := subforms_trans c ψ hψc hu
        exact (mem_subforms_disj_iff cs u).mpr (Or.inr ⟨c, hc, huc⟩)
termination_by φ => sizeOf φ

/-- Subformulas have variable subsets of the parent formula. -/
theorem subforms_vars_subset {n : Nat} :
    ∀ (φ ψ : MergedForm n), ψ ∈ φ.subforms → ψ.vars ⊆ φ.vars
  | .const _, ψ, h => by simp [subforms] at h; subst h; exact Finset.Subset.refl _
  | .var _, ψ, h => by simp [subforms] at h; subst h; exact Finset.Subset.refl _
  | .neg φ, ψ, h => by
      simp only [subforms, Finset.mem_insert] at h
      rcases h with rfl | h'
      · exact Finset.Subset.refl _
      · exact subforms_vars_subset φ ψ h'
  | .disj cs, ψ, h => by
      rw [mem_subforms_disj_iff] at h
      rcases h with rfl | ⟨c, hc, hψc⟩
      · exact Finset.Subset.refl _
      · intro v hv
        exact (mem_vars_disj_iff cs v).mpr ⟨c, hc, subforms_vars_subset c ψ hψc hv⟩
termination_by φ => sizeOf φ

/-- Subformulas have depth bounded by the parent formula's depth. -/
theorem subforms_depth_le {n : Nat} :
    ∀ (φ ψ : MergedForm n), ψ ∈ φ.subforms → ψ.depth ≤ φ.depth
  | .const _, ψ, h => by simp [subforms] at h; subst h; exact Nat.le_refl _
  | .var _, ψ, h => by simp [subforms] at h; subst h; exact Nat.le_refl _
  | .neg φ, ψ, h => by
      simp only [subforms, Finset.mem_insert] at h
      rcases h with rfl | h'
      · exact Nat.le_refl _
      · have := subforms_depth_le φ ψ h'; dsimp only [depth]; omega
  | .disj cs, ψ, h => by
      rw [mem_subforms_disj_iff] at h
      rcases h with rfl | ⟨c, hc, hψc⟩
      · exact Nat.le_refl _
      · have h1 := subforms_depth_le c ψ hψc
        have h2 := (depthList_le_iff cs (depth.depthList cs)).mp (Nat.le_refl _) c hc
        dsimp only [depth]; omega
termination_by φ => sizeOf φ

/-- Strict `sizeOf` monotonicity for proper subformulas (used to pick minimal forced subformulas). -/
theorem sizeOf_lt_of_mem_subforms_ne {n : Nat} :
    ∀ (φ ψ : MergedForm n), ψ ∈ φ.subforms → ψ ≠ φ → sizeOf ψ < sizeOf φ
  | .const _, ψ, h, hne => by simp [subforms] at h; exact False.elim (hne h)
  | .var _, ψ, h, hne => by simp [subforms] at h; exact False.elim (hne h)
  | .neg φ, ψ, h, hne => by
      simp only [subforms, Finset.mem_insert] at h
      rcases h with rfl | h'
      · exact False.elim (hne rfl)
      · by_cases heq : ψ = φ
        · subst heq; simp
        · have := sizeOf_lt_of_mem_subforms_ne φ ψ h' heq
          have : sizeOf φ < sizeOf (MergedForm.neg φ) := by simp
          omega
  | .disj cs, ψ, h, hne => by
      rw [mem_subforms_disj_iff] at h
      rcases h with rfl | ⟨c, hc, hψc⟩
      · exact False.elim (hne rfl)
      · have hc_lt : sizeOf c < sizeOf (MergedForm.disj cs) := by
          have hmem : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
          simp only [MergedForm.disj.sizeOf_spec]; omega
        by_cases heq : ψ = c
        · subst heq; exact hc_lt
        · exact Nat.lt_trans (sizeOf_lt_of_mem_subforms_ne c ψ hψc heq) hc_lt
termination_by φ => sizeOf φ

/-- Predicate asserting that `φ` is neither `.const _` nor `.disj _`. -/
def IsAtomicOrNeg {n : Nat} : MergedForm n → Prop
  | .const _ => False
  | .var _ => True
  | .neg _ => True
  | .disj _ => False

/-- Predicate asserting that `φ` is not a `.disj _`. -/
def IsNonDisj {n : Nat} : MergedForm n → Prop
  | .disj _ => False
  | _ => True

/-- Canonical form invariant for `MergedForm n`:
1. `.neg φ` has non-constant canonical child `φ`;
2. `.disj cs` has `cs.length ≥ 2`, `cs` strictly sorted by `encode`, every child `c ∈ cs` is
   `IsAtomicOrNeg c` (no `.const` or nested `.disj`) and canonical. -/
def IsCanonical {n : Nat} : MergedForm n → Prop
  | .const _ => True
  | .var _ => True
  | .neg φ => (∀ b, φ ≠ .const b) ∧ IsCanonical φ
  | .disj cs =>
      2 ≤ cs.length ∧
      cs.Pairwise (fun a b => a.encode < b.encode) ∧
      allChildren cs
where
  allChildren : List (MergedForm n) → Prop
    | [] => True
    | c :: cs => (IsAtomicOrNeg c ∧ IsCanonical c) ∧ allChildren cs

private theorem allChildren_iff {n : Nat} (cs : List (MergedForm n)) :
    IsCanonical.allChildren cs ↔ ∀ c ∈ cs, IsAtomicOrNeg c ∧ IsCanonical c := by
  induction cs with
  | nil => simp [IsCanonical.allChildren]
  | cons c cs ih =>
      simp only [IsCanonical.allChildren, ih, List.mem_cons, forall_eq_or_imp]

/-- Children of a canonical `.disj cs` are `IsAtomicOrNeg` and canonical. -/
theorem IsCanonical.child {n : Nat} {cs : List (MergedForm n)} (h : IsCanonical (.disj cs))
    {c : MergedForm n} (hc : c ∈ cs) : IsAtomicOrNeg c ∧ IsCanonical c :=
  (allChildren_iff cs).mp h.2.2 c hc

/-- Construct `IsCanonical (.disj cs)` from length, sortedness, and child invariants. -/
theorem IsCanonical.mkDisj {n : Nat} {cs : List (MergedForm n)}
    (hlen : 2 ≤ cs.length) (hpw : cs.Pairwise (fun a b => a.encode < b.encode))
    (hall : ∀ c ∈ cs, IsAtomicOrNeg c ∧ IsCanonical c) : IsCanonical (.disj cs) :=
  ⟨hlen, hpw, (allChildren_iff cs).mpr hall⟩

/-- Every subformula of a canonical formula is canonical. -/
theorem isCanonical_of_mem_subforms {n : Nat} :
    ∀ {φ ψ : MergedForm n}, IsCanonical φ → ψ ∈ φ.subforms → IsCanonical ψ
  | .const _, ψ, h, hmem => by simp [subforms] at hmem; subst hmem; exact h
  | .var _, ψ, h, hmem => by simp [subforms] at hmem; subst hmem; exact h
  | .neg φ, ψ, h, hmem => by
      simp only [subforms, Finset.mem_insert] at hmem
      rcases hmem with rfl | h'
      · exact h
      · exact isCanonical_of_mem_subforms h.2 h'
  | .disj cs, ψ, h, hmem => by
      rw [mem_subforms_disj_iff] at hmem
      rcases hmem with rfl | ⟨c, hc, hψc⟩
      · exact h
      · exact isCanonical_of_mem_subforms (h.child hc).2 hψc
termination_by φ => sizeOf φ

/-- Strictly sorted canonical lists with the same membership are literally equal. -/
theorem eq_of_pairwise_encode_iff {n : Nat} :
    ∀ {xs ys : List (MergedForm n)},
      xs.Pairwise (fun a b => a.encode < b.encode) →
      ys.Pairwise (fun a b => a.encode < b.encode) →
      (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by
      have := (h y).mpr List.mem_cons_self; cases this
  | x :: _, [], _, _, h => by
      have := (h x).mp List.mem_cons_self; cases this
  | x :: xs, y :: ys, hpx, hpy, hiff => by
      obtain ⟨hxlt, hpx'⟩ := List.pairwise_cons.mp hpx
      obtain ⟨hylt, hpy'⟩ := List.pairwise_cons.mp hpy
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hiff x).mp List.mem_cons_self
        have hy_in : y ∈ x :: xs := (hiff y).mpr List.mem_cons_self
        rcases List.mem_cons.mp hx_in with rfl | hxy'
        · rfl
        · rcases List.mem_cons.mp hy_in with rfl | hyx'
          · rfl
          · have h1 := hylt x hxy'
            have h2 := hxlt y hyx'
            omega
      subst hxy
      congr 1
      refine eq_of_pairwise_encode_iff hpx' hpy' fun z => ?_
      have hxz : z ∈ x :: xs ↔ z ∈ x :: ys := hiff z
      simp only [List.mem_cons] at hxz
      constructor
      · intro hz
        have hne : z ≠ x := fun h => by subst h; exact Nat.lt_irrefl _ (hxlt z hz)
        rcases hxz.mp (Or.inr hz) with rfl | h'
        · exact False.elim (hne rfl)
        · exact h'
      · intro hz
        have hne : z ≠ x := fun h => by subst h; exact Nat.lt_irrefl _ (hylt z hz)
        rcases hxz.mpr (Or.inr hz) with rfl | h'
        · exact False.elim (hne rfl)
        · exact h'

/-- Insert `x` into a strictly `encode`-sorted list, deduplicating equal elements. -/
def insertSorted {n : Nat} (x : MergedForm n) : List (MergedForm n) → List (MergedForm n)
  | [] => [x]
  | y :: ys =>
      if x.encode < y.encode then x :: y :: ys
      else if x.encode = y.encode then y :: ys
      else y :: insertSorted x ys

private theorem mem_insertSorted_iff {n : Nat} (x : MergedForm n) (xs : List (MergedForm n))
    (z : MergedForm n) : z ∈ insertSorted x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
      dsimp only [insertSorted]
      split_ifs with hlt heq
      · simp [List.mem_cons]
      · have hxy : x = y := encode_injective heq
        subst hxy
        simp only [List.mem_cons]
        tauto
      · simp only [List.mem_cons, ih]
        tauto

private theorem pairwise_insertSorted {n : Nat} (x : MergedForm n) {xs : List (MergedForm n)}
    (hp : xs.Pairwise (fun a b => a.encode < b.encode)) :
    (insertSorted x xs).Pairwise (fun a b => a.encode < b.encode) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons y ys ih =>
      obtain ⟨hylt, hp'⟩ := List.pairwise_cons.mp hp
      dsimp only [insertSorted]
      split_ifs with hlt heq
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨hylt, hp'⟩⟩
        rcases List.mem_cons.mp hz with rfl | hys
        · exact hlt
        · exact Nat.lt_trans hlt (hylt z hys)
      · exact List.pairwise_cons.mpr ⟨hylt, hp'⟩
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih hp'⟩
        rcases (mem_insertSorted_iff x ys z).mp hz with rfl | hys
        · omega
        · exact hylt z hys

/-- Deduplicating sorted merge of two lists of `MergedForm n`. -/
def sortDedup {n : Nat} : List (MergedForm n) → List (MergedForm n)
  | [] => []
  | x :: xs => insertSorted x (sortDedup xs)

/-- Membership in `sortDedup xs` coincides with membership in `xs`. -/
theorem mem_sortDedup_iff {n : Nat} (xs : List (MergedForm n)) (z : MergedForm n) :
    z ∈ sortDedup xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortDedup]
  | cons x xs ih => simp [sortDedup, mem_insertSorted_iff, ih]

private theorem pairwise_sortDedup {n : Nat} (xs : List (MergedForm n)) :
    (sortDedup xs).Pairwise (fun a b => a.encode < b.encode) := by
  induction xs with
  | nil => simp [sortDedup]
  | cons x xs ih => exact pairwise_insertSorted x ih

private theorem sortDedup_length_le {n : Nat} (xs : List (MergedForm n)) :
    (sortDedup xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [sortDedup]
  | cons x xs ih =>
      have hins : ∀ (a : MergedForm n) (ys : List (MergedForm n)),
          (insertSorted a ys).length ≤ ys.length + 1 := by
        intro a ys
        induction ys with
        | nil => simp [insertSorted]
        | cons y ys ihy =>
            dsimp only [insertSorted]; split_ifs <;> simp only [List.length_cons] <;> omega
      exact le_trans (hins x (sortDedup xs)) (Nat.add_le_add_right ih 1)

/-- Canonical negation constructor **without** double-negation cancellation (so restriction never
turns a non-`.disj` child into `.disj`, preserving `Claim 23`). -/
def mkNeg {n : Nat} : MergedForm n → MergedForm n
  | .const b => .const (!b)
  | φ => .neg φ

/-- Double-negation-cancelling negation constructor used **once** inside `toMerged` so
`(toMerged φ).depth ≤ altDepth φ`. -/
def cancelNeg {n : Nat} : MergedForm n → MergedForm n
  | .const b => .const (!b)
  | .neg φ => φ
  | φ => .neg φ

/-- Evaluation of `mkNeg`. -/
@[simp] theorem eval_mkNeg {n : Nat} (φ : MergedForm n) (a : Assignment n) :
    (mkNeg φ).eval a = !(φ.eval a) := by
  cases φ <;> rfl

/-- Evaluation of `cancelNeg`. -/
@[simp] theorem eval_cancelNeg {n : Nat} (φ : MergedForm n) (a : Assignment n) :
    (cancelNeg φ).eval a = !(φ.eval a) := by
  cases φ <;> simp [cancelNeg, eval]

/-- Variables of `mkNeg`. -/
@[simp] theorem vars_mkNeg {n : Nat} (φ : MergedForm n) : (mkNeg φ).vars = φ.vars := by
  cases φ <;> rfl

/-- Variables of `cancelNeg`. -/
@[simp] theorem vars_cancelNeg {n : Nat} (φ : MergedForm n) : (cancelNeg φ).vars = φ.vars := by
  cases φ <;> rfl

/-- `mkNeg` preserves `IsCanonical`. -/
theorem isCanonical_mkNeg {n : Nat} {φ : MergedForm n} (h : IsCanonical φ) :
    IsCanonical (mkNeg φ) := by
  cases φ with
  | const _ => trivial
  | var _ => exact And.intro (fun _ h => nomatch h) h
  | neg _ => exact And.intro (fun _ h => nomatch h) h
  | disj _ => exact And.intro (fun _ h => nomatch h) h

/-- `cancelNeg` preserves `IsCanonical`. -/
theorem isCanonical_cancelNeg {n : Nat} {φ : MergedForm n} (h : IsCanonical φ) :
    IsCanonical (cancelNeg φ) := by
  cases φ with
  | const _ => trivial
  | var _ => exact And.intro (fun _ h => nomatch h) h
  | neg _ => exact h.2
  | disj _ => exact And.intro (fun _ h => nomatch h) h

/-- `mkNeg` always produces a non-`.disj` formula. -/
theorem isNonDisj_mkNeg {n : Nat} (φ : MergedForm n) : IsNonDisj (mkNeg φ) := by
  cases φ <;> trivial

/-- Extract the top-level disjuncts of a canonical formula (flattening `.disj` and dropping
`.const false`). -/
def flatDisjElems {n : Nat} : List (MergedForm n) → Option (List (MergedForm n))
  | [] => some []
  | .const true :: _ => none
  | .const false :: xs => flatDisjElems xs
  | .disj ds :: xs =>
      match flatDisjElems xs with
      | none => none
      | some rest => some (ds ++ rest)
  | x :: xs =>
      match flatDisjElems xs with
      | none => none
      | some rest => some (x :: rest)

/-- `flatDisjElems xs = none` iff `.const true ∈ xs`. -/
theorem flatDisjElems_eq_none_iff {n : Nat} (xs : List (MergedForm n)) :
    flatDisjElems xs = none ↔ .const true ∈ xs := by
  induction xs with
  | nil => simp [flatDisjElems]
  | cons x xs ih =>
      cases x with
      | const b =>
          cases b
          · simp [flatDisjElems, ih]
          · simp [flatDisjElems]
      | var v =>
          dsimp only [flatDisjElems]
          cases h : flatDisjElems xs with
          | none => simp [ih.mp h]
          | some _ =>
              have hnt : .const true ∉ xs := fun hm => by rw [ih.mpr hm] at h; cases h
              simp [hnt]
      | neg φ =>
          dsimp only [flatDisjElems]
          cases h : flatDisjElems xs with
          | none => simp [ih.mp h]
          | some _ =>
              have hnt : .const true ∉ xs := fun hm => by rw [ih.mpr hm] at h; cases h
              simp [hnt]
      | disj ds =>
          dsimp only [flatDisjElems]
          cases h : flatDisjElems xs with
          | none => simp [ih.mp h]
          | some _ =>
              have hnt : .const true ∉ xs := fun hm => by rw [ih.mpr hm] at h; cases h
              simp [hnt]

/-- Disjunct elements of a single canonical formula (`[]` for `.const false`, `ds` for `.disj ds`,
`[φ]` otherwise). -/
def disjElems {n : Nat} : MergedForm n → List (MergedForm n)
  | .const false => []
  | .const true => [.const true]
  | .disj ds => ds
  | φ => [φ]

/-- Membership in `flatDisjElems xs = some ys` characterizes flattened disjuncts of `xs`. -/
theorem flatDisjElems_mem_iff {n : Nat} {xs ys : List (MergedForm n)}
    (h : flatDisjElems xs = some ys) (z : MergedForm n) :
    z ∈ ys ↔ ∃ x ∈ xs, z ∈ disjElems x := by
  induction xs generalizing ys with
  | nil => simp [flatDisjElems] at h; subst h; simp
  | cons x xs ih =>
      cases x with
      | const b =>
          cases b with
          | true => simp [flatDisjElems] at h
          | false =>
              dsimp only [flatDisjElems] at h
              rw [ih h]
              simp [disjElems]
      | var v =>
          dsimp only [flatDisjElems] at h
          cases h' : flatDisjElems xs with
          | none => rw [h'] at h; cases h
          | some rest =>
              rw [h'] at h; injection h with heq; subst heq
              simp only [List.mem_cons, ih h']
              constructor
              · rintro (rfl | ⟨u, hu, hz⟩)
                · exact ⟨.var v, Or.inl rfl, List.mem_singleton_self _⟩
                · exact ⟨u, Or.inr hu, hz⟩
              · rintro ⟨u, rfl | hu, hz⟩
                · exact Or.inl (List.mem_singleton.mp hz)
                · exact Or.inr ⟨u, hu, hz⟩
      | neg φ =>
          dsimp only [flatDisjElems] at h
          cases h' : flatDisjElems xs with
          | none => rw [h'] at h; cases h
          | some rest =>
              rw [h'] at h; injection h with heq; subst heq
              simp only [List.mem_cons, ih h']
              constructor
              · rintro (rfl | ⟨u, hu, hz⟩)
                · exact ⟨.neg φ, Or.inl rfl, List.mem_singleton_self _⟩
                · exact ⟨u, Or.inr hu, hz⟩
              · rintro ⟨u, rfl | hu, hz⟩
                · exact Or.inl (List.mem_singleton.mp hz)
                · exact Or.inr ⟨u, hu, hz⟩
      | disj ds =>
          dsimp only [flatDisjElems] at h
          cases h' : flatDisjElems xs with
          | none => rw [h'] at h; cases h
          | some rest =>
              rw [h'] at h; injection h with heq; subst heq
              simp only [List.mem_append, ih h', List.mem_cons, disjElems]
              constructor
              · rintro (hz | ⟨u, hu, hz⟩)
                · exact ⟨.disj ds, Or.inl rfl, hz⟩
                · exact ⟨u, Or.inr hu, hz⟩
              · rintro ⟨u, rfl | hu, hz⟩
                · exact Or.inl hz
                · exact Or.inr ⟨u, hu, hz⟩

private theorem flatDisjElems_length_le_of_nonDisj {n : Nat} {xs ys : List (MergedForm n)}
    (hnd : ∀ x ∈ xs, IsNonDisj x) (h : flatDisjElems xs = some ys) : ys.length ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [flatDisjElems] at h; subst h; simp
  | cons x xs ih =>
      have hx := hnd x List.mem_cons_self
      have hxs : ∀ y ∈ xs, IsNonDisj y := fun y hy => hnd y (List.mem_cons_of_mem _ hy)
      cases x with
      | const b =>
          cases b
          · dsimp only [flatDisjElems] at h
            have := ih hxs h; simp only [List.length_cons]; omega
          · simp [flatDisjElems] at h
      | var _ =>
          dsimp only [flatDisjElems] at h
          cases h' : flatDisjElems xs with
          | none => rw [h'] at h; cases h
          | some rest =>
              rw [h'] at h; injection h with heq; subst heq
              have := ih hxs h'; simp only [List.length_cons]; omega
      | neg _ =>
          dsimp only [flatDisjElems] at h
          cases h' : flatDisjElems xs with
          | none => rw [h'] at h; cases h
          | some rest =>
              rw [h'] at h; injection h with heq; subst heq
              have := ih hxs h'; simp only [List.length_cons]; omega
      | disj _ => exact False.elim hx

/-- Build a canonical disjunction from a strictly sorted deduplicated list of non-constant
non-disjunction formulas. -/
def mkDisjFromSorted {n : Nat} : List (MergedForm n) → MergedForm n
  | [] => .const false
  | [c] => c
  | c₁ :: c₂ :: rest => .disj (c₁ :: c₂ :: rest)

/-- Canonical unbounded-fan-in disjunction constructor from a list of canonical formulas. -/
def mkDisjFromList {n : Nat} (xs : List (MergedForm n)) : MergedForm n :=
  match flatDisjElems xs with
  | none => .const true
  | some flat => mkDisjFromSorted (sortDedup flat)

/-- Canonical binary disjunction `mkOr φ ψ := mkDisjFromList [φ, ψ]`. -/
def mkOr {n : Nat} (φ ψ : MergedForm n) : MergedForm n :=
  mkDisjFromList [φ, ψ]

/-- `mkDisjFromList` preserves `IsCanonical`. -/
theorem isCanonical_mkDisjFromList {n : Nat} {xs : List (MergedForm n)}
    (hxs : ∀ x ∈ xs, IsCanonical x) : IsCanonical (mkDisjFromList xs) := by
  dsimp only [mkDisjFromList]
  cases hf : flatDisjElems xs with
  | none => trivial
  | some flat =>
      dsimp only
      have hflat : ∀ z ∈ flat, IsAtomicOrNeg z ∧ IsCanonical z := by
        intro z hz
        obtain ⟨x, hx, hzx⟩ := (flatDisjElems_mem_iff hf z).mp hz
        have hcx := hxs x hx
        cases x with
        | const b =>
            cases b
            · simp [disjElems] at hzx
            · exfalso; have hnone := (flatDisjElems_eq_none_iff xs).mpr hx; rw [hf] at hnone; cases hnone
        | var _ => simp [disjElems] at hzx; subst hzx; exact ⟨trivial, hcx⟩
        | neg _ => simp [disjElems] at hzx; subst hzx; exact ⟨trivial, hcx⟩
        | disj ds => exact hcx.child hzx
      have hp := pairwise_sortDedup flat
      cases hs : sortDedup flat with
      | nil => trivial
      | cons c cs =>
          cases cs with
          | nil =>
              exact (hflat c ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))).2
          | cons c₂ rest =>
              refine IsCanonical.mkDisj (by simp) (by rw [← hs]; exact hp) (fun z hz => ?_)
              exact hflat z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))

/-- `mkOr` preserves `IsCanonical`. -/
theorem isCanonical_mkOr {n : Nat} {φ ψ : MergedForm n}
    (hφ : IsCanonical φ) (hψ : IsCanonical ψ) : IsCanonical (mkOr φ ψ) :=
  isCanonical_mkDisjFromList (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)

/-- For canonical inputs `xs`, `mkDisjFromList xs = .const true ↔ .const true ∈ xs`. -/
theorem mkDisjFromList_eq_true_iff {n : Nat} {xs : List (MergedForm n)}
    (hxs : ∀ x ∈ xs, IsCanonical x) : mkDisjFromList xs = .const true ↔ .const true ∈ xs := by
  constructor
  · intro h
    by_contra hnt
    dsimp only [mkDisjFromList] at h
    cases hf : flatDisjElems xs with
    | none => exact hnt ((flatDisjElems_eq_none_iff xs).mp hf)
    | some flat =>
        rw [hf] at h; dsimp only at h
        cases hs : sortDedup flat with
        | nil => rw [hs] at h; cases h
        | cons c cs =>
            cases cs with
            | nil =>
                rw [hs] at h; dsimp only [mkDisjFromSorted] at h; subst h
                obtain ⟨x, hx, hcx⟩ := (flatDisjElems_mem_iff hf (.const true)).mp
                  ((mem_sortDedup_iff flat _).mp (by rw [hs]; exact List.mem_cons_self))
                cases x with
                | const b => cases b; simp [disjElems] at hcx; exact hnt hx
                | var _ => simp [disjElems] at hcx
                | neg _ => simp [disjElems] at hcx
                | disj ds => exact ((hxs _ hx).child hcx).1
            | cons _ _ => rw [hs] at h; cases h
  · intro h; dsimp only [mkDisjFromList]; rw [(flatDisjElems_eq_none_iff xs).mpr h]

/-- Extensionality of `mkDisjFromList`: two lists with the same `.const true` status and same
flattened disjunct membership yield literally identical `MergedForm`s. -/
theorem mkDisjFromList_eq_of_iff {n : Nat} {xs ys : List (MergedForm n)}
    (htrue : (.const true ∈ xs) ↔ (.const true ∈ ys))
    (helems : (.const true ∉ xs) →
      ∀ z, (∃ x ∈ xs, z ∈ disjElems x) ↔ (∃ y ∈ ys, z ∈ disjElems y)) :
    mkDisjFromList xs = mkDisjFromList ys := by
  dsimp only [mkDisjFromList]
  cases hfx : flatDisjElems xs with
  | none =>
      rw [(flatDisjElems_eq_none_iff ys).mpr (htrue.mp ((flatDisjElems_eq_none_iff xs).mp hfx))]
  | some fx =>
      have hntx : .const true ∉ xs := fun h => by
        have := (flatDisjElems_eq_none_iff xs).mpr h; rw [hfx] at this; cases this
      cases hfy : flatDisjElems ys with
      | none => exact False.elim (hntx (htrue.mpr ((flatDisjElems_eq_none_iff ys).mp hfy)))
      | some fy =>
          dsimp only
          have hseq : sortDedup fx = sortDedup fy := by
            refine eq_of_pairwise_encode_iff (pairwise_sortDedup fx) (pairwise_sortDedup fy) fun z => ?_
            rw [mem_sortDedup_iff, mem_sortDedup_iff, flatDisjElems_mem_iff hfx,
              flatDisjElems_mem_iff hfy]
            exact helems hntx z
          rw [hseq]

/-- `mkDisjFromList` on an already-canonical `.disj cs` recovers `.disj cs`. -/
theorem mkDisjFromList_of_canonical_disj {n : Nat} {cs : List (MergedForm n)}
    (h : IsCanonical (.disj cs)) : mkDisjFromList cs = .disj cs := by
  dsimp only [mkDisjFromList]
  have hnt : .const true ∉ cs := fun hm => (h.child hm).1
  cases hf : flatDisjElems cs with
  | none => exact False.elim (hnt ((flatDisjElems_eq_none_iff cs).mp hf))
  | some flat =>
      dsimp only
      have hseq : sortDedup flat = cs := by
        refine eq_of_pairwise_encode_iff (pairwise_sortDedup flat) h.2.1 fun z => ?_
        rw [mem_sortDedup_iff, flatDisjElems_mem_iff hf]
        constructor
        · rintro ⟨x, hx, hzx⟩
          have ha := (h.child hx).1
          cases x with
          | const _ => exact False.elim ha
          | disj _ => exact False.elim ha
          | var _ => simp [disjElems] at hzx; subst hzx; exact hx
          | neg _ => simp [disjElems] at hzx; subst hzx; exact hx
        · intro hz
          have ha := (h.child hz).1
          cases z with
          | const _ => exact False.elim ha
          | disj _ => exact False.elim ha
          | var _ => exact ⟨_, hz, List.mem_singleton_self _⟩
          | neg _ => exact ⟨_, hz, List.mem_singleton_self _⟩
      rw [hseq]
      rcases cs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
      · have := h.1; simp at this
      · have := h.1; simp at this
      · rfl

/-- `mkDisjFromList [φ] = φ` for any canonical `φ`. -/
theorem mkDisjFromList_singleton {n : Nat} {φ : MergedForm n} (h : IsCanonical φ) :
    mkDisjFromList [φ] = φ := by
  cases φ with
  | const b => cases b <;> rfl
  | var _ => rfl
  | neg _ => rfl
  | disj cs =>
      have h1 : mkDisjFromList [.disj cs] = mkDisjFromList cs := by
        have hnt : .const true ∉ cs := fun hm => (h.child hm).1
        refine mkDisjFromList_eq_of_iff (by simp [hnt]) fun _ z => ?_
        simp only [List.mem_singleton, exists_eq_left, disjElems]
        constructor
        · intro hz
          have ha := (h.child hz).1
          cases z with
          | const _ => exact False.elim ha
          | disj _ => exact False.elim ha
          | var _ => exact ⟨_, hz, List.mem_singleton_self _⟩
          | neg _ => exact ⟨_, hz, List.mem_singleton_self _⟩
        · rintro ⟨x, hx, hzx⟩
          have ha := (h.child hx).1
          cases x with
          | const _ => exact False.elim ha
          | disj _ => exact False.elim ha
          | var _ => simp [disjElems] at hzx; subst hzx; exact hx
          | neg _ => simp [disjElems] at hzx; subst hzx; exact hx
      rw [h1, mkDisjFromList_of_canonical_disj h]

/-- Evaluation of `mkDisjFromList xs` is the disjunction of evaluations of `x ∈ xs`. -/
theorem eval_mkDisjFromList_iff {n : Nat} (xs : List (MergedForm n)) (a : Assignment n) :
    (mkDisjFromList xs).eval a = true ↔ ∃ x ∈ xs, x.eval a = true := by
  dsimp only [mkDisjFromList]
  cases hf : flatDisjElems xs with
  | none => exact ⟨fun _ => ⟨.const true, (flatDisjElems_eq_none_iff xs).mp hf, rfl⟩, fun _ => rfl⟩
  | some flat =>
      dsimp only
      have hnt : .const true ∉ xs := fun h => by
        have := (flatDisjElems_eq_none_iff xs).mpr h; rw [hf] at this; cases this
      have hflat_iff : (∃ z ∈ sortDedup flat, z.eval a = true) ↔ ∃ x ∈ xs, x.eval a = true := by
        constructor
        · rintro ⟨z, hz, hza⟩
          obtain ⟨x, hx, hzx⟩ := (flatDisjElems_mem_iff hf z).mp ((mem_sortDedup_iff flat z).mp hz)
          refine ⟨x, hx, ?_⟩
          cases x with
          | const b => cases b; simp [disjElems] at hzx; exact False.elim (hnt hx)
          | var _ => simp [disjElems] at hzx; subst hzx; exact hza
          | neg _ => simp [disjElems] at hzx; subst hzx; exact hza
          | disj ds => exact (eval_disj_iff ds a).mpr ⟨z, hzx, hza⟩
        · rintro ⟨x, hx, hxa⟩
          cases x with
          | const b => cases b; cases hxa; exact False.elim (hnt hx)
          | var v =>
              exact ⟨.var v, (mem_sortDedup_iff flat _).mpr
                ((flatDisjElems_mem_iff hf _).mpr ⟨.var v, hx, List.mem_singleton_self _⟩), hxa⟩
          | neg φ =>
              exact ⟨.neg φ, (mem_sortDedup_iff flat _).mpr
                ((flatDisjElems_mem_iff hf _).mpr ⟨.neg φ, hx, List.mem_singleton_self _⟩), hxa⟩
          | disj ds =>
              obtain ⟨z, hz, hza⟩ := (eval_disj_iff ds a).mp hxa
              exact ⟨z, (mem_sortDedup_iff flat z).mpr
                ((flatDisjElems_mem_iff hf z).mpr ⟨.disj ds, hx, hz⟩), hza⟩
      cases hs : sortDedup flat with
      | nil =>
          simp only [mkDisjFromSorted, eval, Bool.false_eq_true, false_iff]
          intro hex; obtain ⟨z, hz, _⟩ := hflat_iff.mpr hex; rw [hs] at hz; cases hz
      | cons c cs =>
          cases cs with
          | nil => dsimp only [mkDisjFromSorted]; rw [← hflat_iff, hs]; simp
          | cons c₂ rest => dsimp only [mkDisjFromSorted]; rw [eval_disj_iff, ← hflat_iff, hs]

/-- Evaluation of `mkOr φ ψ`. -/
@[simp] theorem eval_mkOr {n : Nat} (φ ψ : MergedForm n) (a : Assignment n) :
    (mkOr φ ψ).eval a = (φ.eval a || ψ.eval a) := by
  cases h : (mkOr φ ψ).eval a with
  | true =>
      obtain ⟨x, hx, hxa⟩ := (eval_mkDisjFromList_iff [φ, ψ] a).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [hxa]
  | false =>
      have hno : ¬ (∃ x ∈ [φ, ψ], x.eval a = true) := fun hex => by
        have ht := (eval_mkDisjFromList_iff [φ, ψ] a).mpr hex
        change (mkOr φ ψ).eval a = true at ht; rw [h] at ht; cases ht
      have hφ : φ.eval a = false := Bool.eq_false_iff.mpr (fun ht => hno ⟨φ, List.mem_cons_self, ht⟩)
      have hψ : ψ.eval a = false :=
        Bool.eq_false_iff.mpr (fun ht => hno ⟨ψ, List.mem_cons_of_mem _ List.mem_cons_self, ht⟩)
      simp [hφ, hψ]

/-- Variables of `mkDisjFromList xs` are a subset of the union of variables of `x ∈ xs`. -/
theorem vars_mkDisjFromList_subset {n : Nat} (xs : List (MergedForm n)) (v : Fin n)
    (hv : v ∈ (mkDisjFromList xs).vars) : ∃ x ∈ xs, v ∈ x.vars := by
  dsimp only [mkDisjFromList] at hv
  cases hf : flatDisjElems xs with
  | none => rw [hf] at hv; simp [vars] at hv
  | some flat =>
      rw [hf] at hv; dsimp only at hv
      have hmem_z : ∃ z ∈ sortDedup flat, v ∈ z.vars := by
        cases hs : sortDedup flat with
        | nil => rw [hs] at hv; simp [mkDisjFromSorted, vars] at hv
        | cons c cs =>
            cases cs with
            | nil => rw [hs] at hv; exact ⟨c, List.mem_cons_self, hv⟩
            | cons c₂ rest => rw [hs] at hv; exact (mem_vars_disj_iff (c :: c₂ :: rest) v).mp hv
      obtain ⟨z, hz, hvz⟩ := hmem_z
      obtain ⟨x, hx, hzx⟩ := (flatDisjElems_mem_iff hf z).mp ((mem_sortDedup_iff flat z).mp hz)
      refine ⟨x, hx, ?_⟩
      cases x with
      | const b =>
          cases b
          · simp [disjElems] at hzx
          · exfalso; have := (flatDisjElems_eq_none_iff xs).mpr hx; rw [hf] at this; cases this
      | var _ => simp [disjElems] at hzx; subst hzx; exact hvz
      | neg _ => simp [disjElems] at hzx; subst hzx; exact hvz
      | disj ds => exact (mem_vars_disj_iff ds v).mpr ⟨z, hzx, hvz⟩

/-- Exact commutativity of canonical `mkOr`. -/
theorem mkOr_comm {n : Nat} (φ ψ : MergedForm n) : mkOr φ ψ = mkOr ψ φ :=
  mkDisjFromList_eq_of_iff (by simp [or_comm]) fun _ z => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨x, rfl | rfl, hz⟩
      · exact ⟨x, Or.inr rfl, hz⟩
      · exact ⟨x, Or.inl rfl, hz⟩
    · rintro ⟨x, rfl | rfl, hz⟩
      · exact ⟨x, Or.inr rfl, hz⟩
      · exact ⟨x, Or.inl rfl, hz⟩

/-- Exact idempotence of canonical `mkOr`. -/
theorem mkOr_idem {n : Nat} {φ : MergedForm n} (h : IsCanonical φ) : mkOr φ φ = φ := by
  have h1 : mkOr φ φ = mkDisjFromList [φ] := mkDisjFromList_eq_of_iff (by simp) fun _ _ => by simp
  rw [h1, mkDisjFromList_singleton h]

/-- `mkOr (.const false) φ = φ` for canonical `φ`. -/
theorem mkOr_const_false_left {n : Nat} {φ : MergedForm n} (h : IsCanonical φ) :
    mkOr (.const false) φ = φ := by
  have h1 : mkOr (.const false) φ = mkDisjFromList [φ] :=
    mkDisjFromList_eq_of_iff (by simp) fun _ _ => by simp [disjElems]
  rw [h1, mkDisjFromList_singleton h]

/-- `mkOr (.const true) φ = .const true`. -/
theorem mkOr_const_true_left {n : Nat} (φ : MergedForm n) :
    mkOr (.const true) φ = .const true := rfl

/-- When `.const true ∉ xs` and all elements of `xs` are canonical, `disjElems (mkDisjFromList xs)`
contains exactly the disjunct elements of elements of `xs`. -/
theorem disjElems_mkDisjFromList_iff {n : Nat} {xs : List (MergedForm n)}
    (hxs : ∀ x ∈ xs, IsCanonical x) (hnt : .const true ∉ xs) (z : MergedForm n) :
    z ∈ disjElems (mkDisjFromList xs) ↔ ∃ x ∈ xs, z ∈ disjElems x := by
  dsimp only [mkDisjFromList]
  cases hf : flatDisjElems xs with
  | none => exact False.elim (hnt ((flatDisjElems_eq_none_iff xs).mp hf))
  | some flat =>
      dsimp only
      have hflat_a : ∀ u ∈ flat, IsAtomicOrNeg u := by
        intro u hu
        obtain ⟨x, hx, hux⟩ := (flatDisjElems_mem_iff hf u).mp hu
        cases x with
        | const b => cases b; simp [disjElems] at hux; exact False.elim (hnt hx)
        | var _ => simp [disjElems] at hux; subst hux; trivial
        | neg _ => simp [disjElems] at hux; subst hux; trivial
        | disj ds => exact ((hxs _ hx).child hux).1
      rw [← flatDisjElems_mem_iff hf, ← mem_sortDedup_iff flat]
      cases hs : sortDedup flat with
      | nil => simp [mkDisjFromSorted, disjElems]
      | cons c cs =>
          cases cs with
          | nil =>
              have hc := hflat_a c ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
              cases c with
              | const _ => exact False.elim hc
              | disj _ => exact False.elim hc
              | var _ => simp [mkDisjFromSorted, disjElems]
              | neg _ => simp [mkDisjFromSorted, disjElems]
          | cons c₂ rest => simp [mkDisjFromSorted, disjElems]

/-- Exact associativity of canonical `mkOr`. -/
theorem mkOr_assoc {n : Nat} {φ ψ χ : MergedForm n}
    (hφ : IsCanonical φ) (hψ : IsCanonical ψ) (hχ : IsCanonical χ) :
    mkOr (mkOr φ ψ) χ = mkOr φ (mkOr ψ χ) := by
  by_cases hct : φ = .const true ∨ ψ = .const true ∨ χ = .const true
  · rcases hct with rfl | rfl | rfl
    · simp [mkOr_const_true_left]
    · have h1 : mkOr φ (.const true) = .const true := by rw [mkOr_comm]; rfl
      rw [h1, mkOr_const_true_left, h1]
    · have h1 : mkOr ψ (.const true) = .const true := by rw [mkOr_comm]; rfl
      have h2 : mkOr φ (.const true) = .const true := by rw [mkOr_comm]; rfl
      have h3 : mkOr (mkOr φ ψ) (.const true) = .const true := by rw [mkOr_comm]; rfl
      rw [h1, h2, h3]
  · push Not at hct
    have hnt12 : .const true ∉ [φ, ψ] := by simp [hct.1.symm, hct.2.1.symm]
    have hnt23 : .const true ∉ [ψ, χ] := by simp [hct.2.1.symm, hct.2.2.symm]
    have hcan12 : ∀ x ∈ [φ, ψ], IsCanonical x := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have hcan23 : ∀ x ∈ [ψ, χ], IsCanonical x := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have h12_ne : mkOr φ ψ ≠ .const true := fun h => hnt12 ((mkDisjFromList_eq_true_iff hcan12).mp h)
    have h23_ne : mkOr ψ χ ≠ .const true := fun h => hnt23 ((mkDisjFromList_eq_true_iff hcan23).mp h)
    refine mkDisjFromList_eq_of_iff (by simp [h12_ne.symm, h23_ne.symm, hct.1.symm, hct.2.2.symm]) fun _ z => ?_
    have h12_iff := disjElems_mkDisjFromList_iff hcan12 hnt12 z
    have h23_iff := disjElems_mkDisjFromList_iff hcan23 hnt23 z
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h12_iff h23_iff ⊢
    change z ∈ disjElems (mkDisjFromList [φ, ψ]) ∨ z ∈ disjElems χ ↔
      z ∈ disjElems φ ∨ z ∈ disjElems (mkDisjFromList [ψ, χ])
    rw [h12_iff, h23_iff, or_assoc]

/-! ### Translation `toMerged` from `BasisForm gt24Basis` & Depth / Subformula Bounds -/

/-- Map a `Nat` variable index into `Fin n` (clamping out-of-range indices to `⟨0, hn⟩`). -/
def varOfNat (n : Nat) (hn : 0 < n) (v : Nat) : Fin n :=
  if h : v < n then ⟨v, h⟩ else ⟨0, hn⟩

/-- Lift a total Boolean assignment `a : Assignment n` to `Nat → Bool` matching `varOfNat`. -/
def liftAssign {n : Nat} (hn : 0 < n) (a : Assignment n) : Nat → Bool :=
  fun v => a (varOfNat n hn v)

/-- Translate a raw `gt24Basis` AST into a canonical `MergedForm n` (collapsing `¬¬` once). -/
def toMergedRaw (n : Nat) (hn : 0 < n) : RawBasisForm gt24Basis → MergedForm n
  | .var v => .var (varOfNat n hn v)
  | .app ⟨0, _⟩ [a] => cancelNeg (toMergedRaw n hn a)
  | .app ⟨1, _⟩ [a, b] => mkOr (toMergedRaw n hn a) (toMergedRaw n hn b)
  | .app ⟨2, _⟩ [] => .const false
  | .app ⟨3, _⟩ [] => .const true
  | .app _ _ => .const false

/-- Translate a well-formed `BasisForm gt24Basis` into a canonical `MergedForm n`. -/
def toMerged (n : Nat) (hn : 0 < n) (φ : BasisForm gt24Basis) : MergedForm n :=
  toMergedRaw n hn φ.val

/-- `toMergedRaw` always produces a canonical `MergedForm n`. -/
theorem toMergedRaw_isCanonical (n : Nat) (hn : 0 < n) :
    ∀ φ : RawBasisForm gt24Basis, IsCanonical (toMergedRaw n hn φ)
  | .var _ => trivial
  | .app ⟨0, _⟩ [a] => isCanonical_cancelNeg (toMergedRaw_isCanonical n hn a)
  | .app ⟨1, _⟩ [a, b] =>
      isCanonical_mkOr (toMergedRaw_isCanonical n hn a) (toMergedRaw_isCanonical n hn b)
  | .app ⟨2, _⟩ [] => trivial
  | .app ⟨3, _⟩ [] => trivial
  | .app ⟨0, _⟩ [] => trivial
  | .app ⟨0, _⟩ (_ :: _ :: _) => trivial
  | .app ⟨1, _⟩ [] => trivial
  | .app ⟨1, _⟩ [_] => trivial
  | .app ⟨1, _⟩ (_ :: _ :: _ :: _) => trivial
  | .app ⟨2, _⟩ (_ :: _) => trivial
  | .app ⟨3, _⟩ (_ :: _) => trivial

/-- `toMerged` always produces a canonical `MergedForm n`. -/
theorem toMerged_isCanonical (n : Nat) (hn : 0 < n) (φ : BasisForm gt24Basis) :
    IsCanonical (toMerged n hn φ) :=
  toMergedRaw_isCanonical n hn φ.val

/-- `toMerged` on `gtNeg`. -/
@[simp] theorem toMerged_gtNeg (n : Nat) (hn : 0 < n) (φ : BasisForm gt24Basis) :
    toMerged n hn (gtNeg φ) = cancelNeg (toMerged n hn φ) := rfl

/-- `toMerged` on `gtOr`. -/
@[simp] theorem toMerged_gtOr (n : Nat) (hn : 0 < n) (φ ψ : BasisForm gt24Basis) :
    toMerged n hn (gtOr φ ψ) = mkOr (toMerged n hn φ) (toMerged n hn ψ) := rfl

/-- `toMerged` on `gtZero`. -/
@[simp] theorem toMerged_gtZero (n : Nat) (hn : 0 < n) :
    toMerged n hn gtZero = .const false := rfl

/-- `toMerged` on `gtOne`. -/
@[simp] theorem toMerged_gtOne (n : Nat) (hn : 0 < n) :
    toMerged n hn gtOne = .const true := rfl

private theorem gt24_arity_0 (h : 0 < gt24Basis.numConns) : gt24Basis.arity ⟨0, h⟩ = 1 := rfl
private theorem gt24_arity_1 (h : 1 < gt24Basis.numConns) : gt24Basis.arity ⟨1, h⟩ = 2 := rfl
private theorem gt24_arity_2 (h : 2 < gt24Basis.numConns) : gt24Basis.arity ⟨2, h⟩ = 0 := rfl
private theorem gt24_arity_3 (h : 3 < gt24Basis.numConns) : gt24Basis.arity ⟨3, h⟩ = 0 := rfl

private theorem toMergedRaw_eval (n : Nat) (hn : 0 < n) (a : Assignment n) :
    ∀ φ : RawBasisForm gt24Basis, φ.wf = true →
      (toMergedRaw n hn φ).eval a = φ.eval (liftAssign hn a)
  | .var v, _ => rfl
  | .app ⟨0, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩
      · exact absurd (of_decide_eq_true hwf.1) (by decide)
      · have hxwf : x.wf = true := by
          have h2 := hwf.2; simp only [RawBasisForm.wfList, Bool.and_true] at h2; exact h2
        simp only [toMergedRaw, eval_cancelNeg, toMergedRaw_eval n hn a x hxwf]
        rfl
      · cases of_decide_eq_true hwf.1
  | .app ⟨1, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · exact absurd (of_decide_eq_true hwf.1) (by decide)
      · cases of_decide_eq_true hwf.1
      · have hwf2 := hwf.2
        simp only [RawBasisForm.wfList, Bool.and_eq_true, Bool.and_true] at hwf2
        simp only [toMergedRaw, eval_mkOr, toMergedRaw_eval n hn a x hwf2.1,
          toMergedRaw_eval n hn a y hwf2.2]
        rfl
      · cases of_decide_eq_true hwf.1
  | .app ⟨2, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨_, _⟩
      · rfl
      · cases of_decide_eq_true hwf.1
  | .app ⟨3, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨_, _⟩
      · rfl
      · cases of_decide_eq_true hwf.1

/-- Semantic preservation of `toMerged`: `(toMerged n hn φ).eval a = φ.eval (liftAssign hn a)`. -/
theorem toMerged_eval (n : Nat) (hn : 0 < n) (φ : BasisForm gt24Basis) (a : Assignment n) :
    (toMerged n hn φ).eval a = φ.eval (liftAssign hn a) :=
  toMergedRaw_eval n hn a φ.val φ.property

/-- Depth as a child of a disjunction (`(.disj cs).depth` if already `.disj`, else `ψ.depth + 1`). -/
private def disjChildDepthM {n : Nat} : MergedForm n → Nat
  | .disj cs => (MergedForm.disj cs).depth
  | ψ => ψ.depth + 1

private theorem disjChildDepthM_ge_one {n : Nat} (ψ : MergedForm n) : 1 ≤ disjChildDepthM ψ := by
  cases ψ <;> simp [disjChildDepthM, depth]

private theorem disjElems_depth_lt {n : Nat} (ψ : MergedForm n) (z : MergedForm n)
    (hz : z ∈ disjElems ψ) : z.depth + 1 ≤ disjChildDepthM ψ := by
  cases ψ with
  | const b =>
      cases b
      · simp [disjElems] at hz
      · simp [disjElems] at hz; subst hz; simp [disjChildDepthM, depth]
  | var _ => simp [disjElems] at hz; subst hz; simp [disjChildDepthM, depth]
  | neg _ => simp [disjElems] at hz; subst hz; simp [disjChildDepthM, depth]
  | disj ds =>
      have h1 := (depthList_le_iff ds (depth.depthList ds)).mp (Nat.le_refl _) z hz
      simp only [disjChildDepthM, depth]; omega

private theorem mkOr_depth_and_disjChild {n : Nat} (x y : MergedForm n) :
    (mkOr x y).depth ≤ max (disjChildDepthM x) (disjChildDepthM y) ∧
    disjChildDepthM (mkOr x y) ≤ max (disjChildDepthM x) (disjChildDepthM y) := by
  dsimp only [mkOr, mkDisjFromList]
  have hge1 : 1 ≤ max (disjChildDepthM x) (disjChildDepthM y) :=
    le_trans (disjChildDepthM_ge_one x) (Nat.le_max_left _ _)
  cases hf : flatDisjElems [x, y] with
  | none => exact ⟨by simp [depth], by simpa [disjChildDepthM, depth] using hge1⟩
  | some flat =>
      dsimp only
      have hbound : ∀ z ∈ flat, z.depth + 1 ≤ max (disjChildDepthM x) (disjChildDepthM y) := by
        intro z hz
        obtain ⟨u, hu, hzu⟩ := (flatDisjElems_mem_iff hf z).mp hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact le_trans (disjElems_depth_lt u z hzu) (Nat.le_max_left _ _)
        · exact le_trans (disjElems_depth_lt u z hzu) (Nat.le_max_right _ _)
      cases hs : sortDedup flat with
      | nil => exact ⟨by simp [mkDisjFromSorted, depth], by simpa [mkDisjFromSorted, disjChildDepthM, depth] using hge1⟩
      | cons c cs =>
          cases cs with
          | nil =>
              dsimp only [mkDisjFromSorted]
              have hc := hbound c ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
              have hcd : disjChildDepthM c ≤ c.depth + 1 := by
                cases c <;> simp [disjChildDepthM]
              exact ⟨by omega, le_trans hcd hc⟩
          | cons c₂ rest =>
              dsimp only [mkDisjFromSorted]
              have hall : ∀ z ∈ c :: c₂ :: rest,
                  z.depth + 1 ≤ max (disjChildDepthM x) (disjChildDepthM y) := fun z hz =>
                hbound z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))
              have hdl : depth.depthList (c :: c₂ :: rest) + 1 ≤
                  max (disjChildDepthM x) (disjChildDepthM y) := by
                have hle := (depthList_le_iff (c :: c₂ :: rest)
                  (max (disjChildDepthM x) (disjChildDepthM y) - 1)).mpr (fun z hz => by
                    have := hall z hz; omega)
                omega
              exact ⟨hdl, hdl⟩

private theorem rawAltDepth_le_negChild_m :
    ∀ x : RawBasisForm gt24Basis, rawAltDepth x ≤ rawNegChildDepth x
  | .var _ => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨0, _⟩ [a] => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨0, _⟩ [] => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨0, _⟩ (_ :: _ :: _) => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨1, _⟩ _ => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨2, _⟩ _ => by simp [rawAltDepth, rawNegChildDepth]
  | .app ⟨3, _⟩ _ => by simp [rawAltDepth, rawNegChildDepth]

private theorem mem_rawSubforms_self_m {B : ConnectiveSig} (φ : RawBasisForm B) :
    φ ∈ rawSubforms φ := by
  cases φ <;> simp [rawSubforms]

private theorem toMergedRaw_depth_aux (n : Nat) (hn : 0 < n) :
    ∀ (φ : RawBasisForm gt24Basis), φ.wf = true →
      (toMergedRaw n hn φ).depth ≤ rawAltDepth φ ∧
      (cancelNeg (toMergedRaw n hn φ)).depth ≤ rawNegChildDepth φ ∧
      disjChildDepthM (toMergedRaw n hn φ) ≤ rawDisjChildDepth φ
  | .var _, _ => by simp [toMergedRaw, depth, cancelNeg, disjChildDepthM, rawAltDepth,
      rawNegChildDepth, rawDisjChildDepth]
  | .app ⟨0, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩
      · exact absurd (of_decide_eq_true hwf.1) (by decide)
      · have hxwf : x.wf = true := by
          have h2 := hwf.2; simp only [RawBasisForm.wfList, Bool.and_true] at h2; exact h2
        have ih := toMergedRaw_depth_aux n hn x hxwf
        simp only [toMergedRaw, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
        have hcc : (cancelNeg (cancelNeg (toMergedRaw n hn x))).depth ≤ (toMergedRaw n hn x).depth := by
          cases toMergedRaw n hn x with
          | const _ => simp [cancelNeg, depth]
          | var _ => simp [cancelNeg, depth]
          | disj _ => simp [cancelNeg, depth]
          | neg ψ => cases ψ <;> simp [cancelNeg, depth]; omega
        have hdc : disjChildDepthM (cancelNeg (toMergedRaw n hn x)) ≤
            (cancelNeg (toMergedRaw n hn x)).depth + 1 := by
          cases cancelNeg (toMergedRaw n hn x) <;> simp [disjChildDepthM]
        have hle := rawAltDepth_le_negChild_m x
        exact ⟨ih.2.1, le_trans hcc (le_trans ih.1 hle), by have := ih.2.1; omega⟩
      · cases of_decide_eq_true hwf.1
  | .app ⟨1, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · exact absurd (of_decide_eq_true hwf.1) (by decide)
      · cases of_decide_eq_true hwf.1
      · have hwf2 := hwf.2
        simp only [RawBasisForm.wfList, Bool.and_eq_true, Bool.and_true] at hwf2
        have ihx := toMergedRaw_depth_aux n hn x hwf2.1
        have ihy := toMergedRaw_depth_aux n hn y hwf2.2
        have hm := mkOr_depth_and_disjChild (toMergedRaw n hn x) (toMergedRaw n hn y)
        simp only [toMergedRaw, rawAltDepth, rawNegChildDepth, rawDisjChildDepth]
        have hmax : max (disjChildDepthM (toMergedRaw n hn x)) (disjChildDepthM (toMergedRaw n hn y)) ≤
            max (rawDisjChildDepth x) (rawDisjChildDepth y) :=
          max_le_max ihx.2.2 ihy.2.2
        have hneg : (cancelNeg (mkOr (toMergedRaw n hn x) (toMergedRaw n hn y))).depth ≤
            (mkOr (toMergedRaw n hn x) (toMergedRaw n hn y)).depth + 1 := by
          cases mkOr (toMergedRaw n hn x) (toMergedRaw n hn y) <;> simp [cancelNeg, depth]; omega
        exact ⟨le_trans hm.1 hmax, by omega, le_trans hm.2 hmax⟩
      · cases of_decide_eq_true hwf.1
  | .app ⟨2, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨_, _⟩
      · simp [toMergedRaw, depth, cancelNeg, disjChildDepthM, rawAltDepth,
          rawNegChildDepth, rawDisjChildDepth]
      · cases of_decide_eq_true hwf.1
  | .app ⟨3, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨_, _⟩
      · simp [toMergedRaw, depth, cancelNeg, disjChildDepthM, rawAltDepth,
          rawNegChildDepth, rawDisjChildDepth]
      · cases of_decide_eq_true hwf.1

/-- `toMerged` never exceeds the alternation depth `altDepth` of the input binary formula. -/
theorem toMerged_depth_le (n : Nat) (hn : 0 < n) (φ : BasisForm gt24Basis) :
    (toMerged n hn φ).depth ≤ altDepth φ :=
  (toMergedRaw_depth_aux n hn φ.val φ.property).1

private theorem subforms_toMergedRaw_subset (n : Nat) (hn : 0 < n) :
    ∀ (φ : RawBasisForm gt24Basis), φ.wf = true →
      (toMergedRaw n hn φ).subforms ⊆
        (rawSubforms φ).image (toMergedRaw n hn) ∪ {.const false, .const true}
  | .var v, _ => by
      intro u hu
      simp only [toMergedRaw, subforms, Finset.mem_singleton] at hu
      subst hu
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨.var v, mem_rawSubforms_self_m _, rfl⟩)
  | .app ⟨0, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨x, _ | ⟨_, _⟩⟩
      · exact absurd (of_decide_eq_true hwf.1) (by decide)
      · have hxwf : x.wf = true := by
          have h2 := hwf.2; simp only [RawBasisForm.wfList, Bool.and_true] at h2; exact h2
        have ih := subforms_toMergedRaw_subset n hn x hxwf
        have hx_sub : rawSubforms x ⊆ rawSubforms (.app ⟨0, by decide⟩ [x]) := by
          intro y hy
          simp only [rawSubforms, rawSubformsList, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl hy)
        intro u hu
        have hu : u ∈ (cancelNeg (toMergedRaw n hn x)).subforms := hu
        cases htx : toMergedRaw n hn x with
        | const b =>
            rw [htx] at hu; simp only [cancelNeg, subforms, Finset.mem_singleton] at hu
            subst hu; cases b <;> simp
        | neg ψ =>
            rw [htx] at hu; dsimp only [cancelNeg] at hu
            have hu_in : u ∈ (toMergedRaw n hn x).subforms := by
              rw [htx]; exact Finset.mem_insert_of_mem hu
            rcases Finset.mem_union.mp (ih hu_in) with h1 | h2
            · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hx_sub hy, rfl⟩)
            · exact Finset.mem_union_right _ h2
        | var v =>
            rw [htx] at hu; simp only [cancelNeg, subforms, Finset.mem_insert] at hu
            rcases hu with rfl | hu'
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨.app ⟨0, by decide⟩ [x], mem_rawSubforms_self_m _, ?_⟩)
              simp [toMergedRaw, htx, cancelNeg]
            · have hu_in : u ∈ (toMergedRaw n hn x).subforms := by rw [htx]; exact hu'
              rcases Finset.mem_union.mp (ih hu_in) with h1 | h2
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hx_sub hy, rfl⟩)
              · exact Finset.mem_union_right _ h2
        | disj ds =>
            rw [htx] at hu; dsimp only [cancelNeg] at hu
            rw [subforms, Finset.mem_insert] at hu
            rcases hu with rfl | hu'
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨.app ⟨0, by decide⟩ [x], mem_rawSubforms_self_m _, ?_⟩)
              simp [toMergedRaw, htx, cancelNeg]
            · have hu_in : u ∈ (toMergedRaw n hn x).subforms := by rw [htx]; exact hu'
              rcases Finset.mem_union.mp (ih hu_in) with h1 | h2
              · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
                exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hx_sub hy, rfl⟩)
              · exact Finset.mem_union_right _ h2
      · cases of_decide_eq_true hwf.1
  | .app ⟨1, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
      · exact absurd (of_decide_eq_true hwf.1) (by decide)
      · cases of_decide_eq_true hwf.1
      · have hwf2 := hwf.2
        simp only [RawBasisForm.wfList, Bool.and_eq_true, Bool.and_true] at hwf2
        have ihx := subforms_toMergedRaw_subset n hn x hwf2.1
        have ihy := subforms_toMergedRaw_subset n hn y hwf2.2
        have hx_sub : rawSubforms x ⊆ rawSubforms (.app ⟨1, by decide⟩ [x, y]) := by
          intro z hz
          simp only [rawSubforms, rawSubformsList, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inl hz)
        have hy_sub : rawSubforms y ⊆ rawSubforms (.app ⟨1, by decide⟩ [x, y]) := by
          intro z hz
          simp only [rawSubforms, rawSubformsList, Finset.mem_insert, Finset.mem_union]
          exact Or.inr (Or.inr (Or.inl hz))
        have hlift : ∀ u, u ∈ (toMergedRaw n hn x).subforms ∨ u ∈ (toMergedRaw n hn y).subforms →
            u ∈ (rawSubforms (.app ⟨1, by decide⟩ [x, y])).image (toMergedRaw n hn) ∪
              {.const false, .const true} := by
          intro u hu
          rcases hu with hux | huy
          · rcases Finset.mem_union.mp (ihx hux) with h1 | h2
            · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hx_sub hz, rfl⟩)
            · exact Finset.mem_union_right _ h2
          · rcases Finset.mem_union.mp (ihy huy) with h1 | h2
            · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h1
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, hy_sub hz, rfl⟩)
            · exact Finset.mem_union_right _ h2
        have hdisj_sub : ∀ (w c : MergedForm n), c ∈ disjElems w → c ∈ w.subforms := by
          intro w c hc
          cases w with
          | const b =>
              cases b
              · simp [disjElems] at hc
              · simp [disjElems] at hc; subst hc; exact mem_subforms_self _
          | var _ => simp [disjElems] at hc; subst hc; exact mem_subforms_self _
          | neg _ => simp [disjElems] at hc; subst hc; exact mem_subforms_self _
          | disj ds => exact child_mem_subforms_disj hc
        intro u hu
        change u ∈ (mkDisjFromList [toMergedRaw n hn x, toMergedRaw n hn y]).subforms at hu
        dsimp only [mkDisjFromList] at hu
        cases hf : flatDisjElems [toMergedRaw n hn x, toMergedRaw n hn y] with
        | none =>
            rw [hf] at hu; simp only [subforms, Finset.mem_singleton] at hu
            subst hu; simp
        | some flat =>
            rw [hf] at hu; dsimp only at hu
            have hflat_in : ∀ c ∈ flat, c ∈ (toMergedRaw n hn x).subforms ∨
                c ∈ (toMergedRaw n hn y).subforms := by
              intro c hc
              obtain ⟨w, hw, hcw⟩ := (flatDisjElems_mem_iff hf c).mp hc
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hw with rfl | rfl
              · exact Or.inl (hdisj_sub _ c hcw)
              · exact Or.inr (hdisj_sub _ c hcw)
            cases hs : sortDedup flat with
            | nil =>
                rw [hs] at hu; simp only [mkDisjFromSorted, subforms, Finset.mem_singleton] at hu
                subst hu; simp
            | cons c cs =>
                cases cs with
                | nil =>
                    rw [hs] at hu; dsimp only [mkDisjFromSorted] at hu
                    have hc_in := hflat_in c
                      ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
                    rcases hc_in with h1 | h2
                    · exact hlift u (Or.inl (subforms_trans _ c h1 hu))
                    · exact hlift u (Or.inr (subforms_trans _ c h2 hu))
                | cons c₂ rest =>
                    rw [hs] at hu; dsimp only [mkDisjFromSorted] at hu
                    rw [mem_subforms_disj_iff] at hu
                    rcases hu with rfl | ⟨c', hc', huc'⟩
                    · refine Finset.mem_union_left _ (Finset.mem_image.mpr
                        ⟨.app ⟨1, by decide⟩ [x, y], mem_rawSubforms_self_m _, ?_⟩)
                      simp [toMergedRaw, mkOr, mkDisjFromList, hf, hs, mkDisjFromSorted]
                    · have hc'_in := hflat_in c'
                        ((mem_sortDedup_iff flat c').mp (by rw [hs]; exact hc'))
                      rcases hc'_in with h1 | h2
                      · exact hlift u (Or.inl (subforms_trans _ c' h1 huc'))
                      · exact hlift u (Or.inr (subforms_trans _ c' h2 huc'))
      · cases of_decide_eq_true hwf.1
  | .app ⟨2, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨_, _⟩
      · intro u hu; simp [toMergedRaw, subforms] at hu; subst hu; simp
      · cases of_decide_eq_true hwf.1
  | .app ⟨3, _⟩ args, hwf => by
      simp only [RawBasisForm.wf, gt24_arity_0, gt24_arity_1, gt24_arity_2, gt24_arity_3, Bool.and_eq_true] at hwf
      rcases args with _ | ⟨_, _⟩
      · intro u hu; simp [toMergedRaw, subforms] at hu; subst hu; simp
      · cases of_decide_eq_true hwf.1

/-- Union of all merged subformulas appearing across all lines of a `gt24Basis` DAG Frege proof. -/
def dagMergedSubforms (n : Nat) (hn : 0 < n) {R : List (FregeRule gt24Basis)}
    {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
    (d : DAGFregeDeriv gt24Basis R Γ φ) : Finset (MergedForm n) :=
  d.lines.foldl (fun acc l => acc ∪ (toMerged n hn l.formula).subforms) ∅

private theorem mem_dagMergedSubforms_iff (n : Nat) (hn : 0 < n) {R : List (FregeRule gt24Basis)}
    {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
    (d : DAGFregeDeriv gt24Basis R Γ φ) (u : MergedForm n) :
    u ∈ dagMergedSubforms n hn d ↔ ∃ l ∈ d.lines, u ∈ (toMerged n hn l.formula).subforms := by
  have hgo : ∀ (ls : List (DAGFregeLine gt24Basis)) (acc : Finset (MergedForm n)),
      u ∈ ls.foldl (fun a l => a ∪ (toMerged n hn l.formula).subforms) acc ↔
        u ∈ acc ∨ ∃ l ∈ ls, u ∈ (toMerged n hn l.formula).subforms := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons l ls ih =>
        intro acc
        simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
        constructor
        · rintro ((h | hl) | ⟨x, hx, hu⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, Or.inl rfl, hl⟩
          · exact Or.inr ⟨x, Or.inr hx, hu⟩
        · rintro (h | ⟨x, rfl | hx, hu⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr hu)
          · exact Or.inr ⟨x, hx, hu⟩
  simpa [dagMergedSubforms] using hgo d.lines ∅

/-- `dagMergedSubforms n hn d` contains at most `(dagSubforms d).card + 2` formulas, is
subformula-closed, contains only canonical formulas of depth `≤ dagMaxAltDepth d`, and includes
`toMerged n hn l.formula` for every line `l ∈ d.lines`. -/
theorem dagMergedSubforms_spec (n : Nat) (hn : 0 < n) {R : List (FregeRule gt24Basis)}
    {Γ : List (BasisForm gt24Basis)} {φ : BasisForm gt24Basis}
    (d : DAGFregeDeriv gt24Basis R Γ φ) :
    (dagMergedSubforms n hn d).card ≤ (dagSubforms d).card + 2 ∧
    (∀ l ∈ d.lines, toMerged n hn l.formula ∈ dagMergedSubforms n hn d) ∧
    (∀ u ∈ dagMergedSubforms n hn d, IsCanonical u ∧ u.depth ≤ dagMaxAltDepth d ∧
      u.subforms ⊆ dagMergedSubforms n hn d) := by
  have hsub : dagMergedSubforms n hn d ⊆
      (dagSubforms d).image (toMergedRaw n hn) ∪ {.const false, .const true} := by
    intro u hu
    obtain ⟨l, hl, hul⟩ := (mem_dagMergedSubforms_iff n hn d u).mp hu
    rcases Finset.mem_union.mp (subforms_toMergedRaw_subset n hn l.formula.val l.formula.property hul) with
      h1 | h2
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h1
      have hr_dag : r ∈ dagSubforms d := by
        have hgo : ∀ (xs : List (BasisForm gt24Basis)) (x : BasisForm gt24Basis),
            x ∈ xs → formSubforms x ⊆ listSubforms xs := by
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons y ys ih =>
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hy
              · exact Finset.subset_union_left
              · exact Finset.Subset.trans (ih x hy) Finset.subset_union_right
        exact hgo (d.lines.map DAGFregeLine.formula) l.formula
          (List.mem_map.mpr ⟨l, hl, rfl⟩) hr
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr_dag, rfl⟩)
    · exact Finset.mem_union_right _ h2
  have hcard : (dagMergedSubforms n hn d).card ≤ (dagSubforms d).card + 2 := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((dagSubforms d).image (toMergedRaw n hn))
      ({.const false, .const true} : Finset (MergedForm n))
    have h3 : ((dagSubforms d).image (toMergedRaw n hn)).card ≤ (dagSubforms d).card :=
      Finset.card_image_le
    have h4 : ({.const false, .const true} : Finset (MergedForm n)).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    omega
  refine ⟨hcard, fun l hl => (mem_dagMergedSubforms_iff n hn d _).mpr
      ⟨l, hl, mem_subforms_self _⟩, fun u hu => ?_⟩
  obtain ⟨l, hl, hul⟩ := (mem_dagMergedSubforms_iff n hn d u).mp hu
  have hcan := isCanonical_of_mem_subforms (toMerged_isCanonical n hn l.formula) hul
  have hdep := le_trans (subforms_depth_le _ _ hul)
    (le_trans (toMerged_depth_le n hn l.formula)
      ((dagMaxAltDepth_le_iff d (dagMaxAltDepth d)).mp (Nat.le_refl _) l hl))
  have hcl : u.subforms ⊆ dagMergedSubforms n hn d := fun w hw =>
    (mem_dagMergedSubforms_iff n hn d w).mpr ⟨l, hl, subforms_trans _ _ hul hw⟩
  exact ⟨hcan, hdep, hcl⟩

end MergedForm

/-! ## Section 2: Formula Assignments (`FormulaAssign n`), Bottom-Up Restriction, & `Lemmas 30–31` -/

open MergedForm

/-- A formula assignment `σ` is a finite set of `(formula, value)` pairs. -/
abbrev FormulaAssign (n : Nat) := Finset (MergedForm n × Bool)

/-- Functionality predicate for a formula assignment `σ`. -/
def IsFuncAssign {n : Nat} (σ : FormulaAssign n) : Prop :=
  ∀ φ b₁ b₂, (φ, b₁) ∈ σ → (φ, b₂) ∈ σ → b₁ = b₂

/-- **GT '24 Definition 7 (`IsFormulaAssign`):** `σ` is functional, every assigned formula is
canonical, and every pair `(φ, b) ∈ σ` is either a variable `(.var v, b)` or a `1`-assigned
disjunction `(.disj ds, true)`. -/
def IsFormulaAssign {n : Nat} (σ : FormulaAssign n) : Prop :=
  IsFuncAssign σ ∧
  ∀ φ b, (φ, b) ∈ σ →
    IsCanonical φ ∧
    ((∃ v : Fin n, φ = .var v) ∨ (∃ ds : List (MergedForm n), φ = .disj ds ∧ b = true))

/-- Lookup a variable `v` in formula assignment `σ`. -/
def lookupVar {n : Nat} (σ : FormulaAssign n) (v : Fin n) : Option Bool :=
  if (.var v, true) ∈ σ then some true
  else if (.var v, false) ∈ σ then some false
  else none

/-- Under `IsFuncAssign σ`, `lookupVar σ v = some b ↔ (.var v, b) ∈ σ`. -/
theorem lookupVar_eq_some_iff {n : Nat} {σ : FormulaAssign n} (hf : IsFuncAssign σ)
    (v : Fin n) (b : Bool) : lookupVar σ v = some b ↔ (.var v, b) ∈ σ := by
  dsimp only [lookupVar]
  cases b with
  | true =>
      split_ifs with ht hf'
      · simp [ht]
      · simp [ht]
      · simp [ht]
  | false =>
      split_ifs with ht hf'
      · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
        intro hmem; have := hf (.var v) true false ht hmem; cases this
      · simp [hf']
      · simp [hf']

/-- `lookupVar σ v = none ↔ ∀ b, (.var v, b) ∉ σ`. -/
theorem lookupVar_eq_none_iff {n : Nat} (σ : FormulaAssign n) (v : Fin n) :
    lookupVar σ v = none ↔ ∀ b, (.var v, b) ∉ σ := by
  dsimp only [lookupVar]
  split_ifs with ht hf
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact ⟨true, ht⟩
  · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact ⟨false, hf⟩
  · simp only [true_iff]; intro b; cases b <;> assumption

private def pairWeakens {n : Nat} (cs : List (MergedForm n)) : MergedForm n × Bool → Bool
  | (.disj ds, true) => ds.all fun d => decide (d ∈ cs)
  | _ => false

/-- Decidable weakening test: whether `cs` is a superset of some `ds` with `(.disj ds, true) ∈ σ`. -/
def disjIsWeakened {n : Nat} (σ : FormulaAssign n) (cs : List (MergedForm n)) : Bool :=
  decide (∃ p ∈ σ, pairWeakens cs p = true)

/-- Characterization of `disjIsWeakened σ cs = true`. -/
theorem disjIsWeakened_eq_true_iff {n : Nat} (σ : FormulaAssign n) (cs : List (MergedForm n)) :
    disjIsWeakened σ cs = true ↔ ∃ ds : List (MergedForm n), (.disj ds, true) ∈ σ ∧ ∀ d ∈ ds, d ∈ cs := by
  simp only [disjIsWeakened, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨φ, b⟩, hp, hpw⟩
    cases φ with
    | disj ds =>
        cases b with
        | true =>
            refine ⟨ds, hp, fun d hd => ?_⟩
            exact of_decide_eq_true (List.all_eq_true.mp hpw d hd)
        | false => cases hpw
    | const _ => cases hpw
    | var _ => cases hpw
    | neg _ => cases hpw
  · rintro ⟨ds, hp, hsub⟩
    refine ⟨(.disj ds, true), hp, List.all_eq_true.mpr fun d hd => decide_eq_true (hsub d hd)⟩

/-- Apply the top-level disjunction-weakening rule of GT '24 Definition 8. -/
def applyDisjWeak {n : Nat} (σ : FormulaAssign n) : MergedForm n → MergedForm n
  | .disj cs => if disjIsWeakened σ cs then .const true else .disj cs
  | φ => φ

/-- **GT '24 Definition 8 (`restrictFormula`):** bottom-up restriction of a `MergedForm n` by a
formula assignment `σ` (propagating constants, without `¬¬` cancellation, and setting any
disjunction weakening an element of `dom(σ)` to `.const true`). -/
def restrictFormula {n : Nat} (σ : FormulaAssign n) : MergedForm n → MergedForm n
  | .const b => .const b
  | .var v =>
      match lookupVar σ v with
      | some b => .const b
      | none => .var v
  | .neg φ => mkNeg (restrictFormula σ φ)
  | .disj cs => applyDisjWeak σ (mkDisjFromList (restrictList cs))
where
  restrictList : List (MergedForm n) → List (MergedForm n)
    | [] => []
    | c :: cs => restrictFormula σ c :: restrictList cs

private theorem restrictList_eq_map {n : Nat} (σ : FormulaAssign n) (cs : List (MergedForm n)) :
    restrictFormula.restrictList σ cs = cs.map (restrictFormula σ) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [restrictFormula.restrictList, ih]

/-- Unfolding equation for `restrictFormula` on `.disj cs`. -/
theorem restrictFormula_disj {n : Nat} (σ : FormulaAssign n) (cs : List (MergedForm n)) :
    restrictFormula σ (.disj cs) = applyDisjWeak σ (mkDisjFromList (cs.map (restrictFormula σ))) := by
  rw [restrictFormula, restrictList_eq_map]

/-- `restrictFormula` preserves `IsCanonical`. -/
theorem restrictFormula_isCanonical {n : Nat} (σ : FormulaAssign n) :
    ∀ {φ : MergedForm n}, IsCanonical φ → IsCanonical (restrictFormula σ φ)
  | .const _, _ => trivial
  | .var v, _ => by dsimp only [restrictFormula]; cases lookupVar σ v <;> trivial
  | .neg φ, h => isCanonical_mkNeg (restrictFormula_isCanonical σ h.2)
  | .disj cs, h => by
      rw [restrictFormula_disj]
      have hmap : ∀ y ∈ cs.map (restrictFormula σ), IsCanonical y := by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        exact restrictFormula_isCanonical σ (h.child hc).2
      have hcan := isCanonical_mkDisjFromList hmap
      cases hmk : mkDisjFromList (cs.map (restrictFormula σ)) with
      | disj ds =>
          rw [hmk] at hcan; dsimp only [applyDisjWeak]
          split_ifs; trivial; exact hcan
      | const _ => rw [hmk] at hcan; exact hcan
      | var _ => rw [hmk] at hcan; exact hcan
      | neg _ => rw [hmk] at hcan; exact hcan
termination_by φ => sizeOf φ

/-- `restrictFormula` never turns a non-`.disj` formula into a `.disj` formula (key to `Claim 23`). -/
theorem restrictFormula_isNonDisj {n : Nat} (σ : FormulaAssign n) {φ : MergedForm n}
    (h : IsNonDisj φ) : IsNonDisj (restrictFormula σ φ) := by
  cases φ with
  | const _ => trivial
  | var v => dsimp only [restrictFormula]; cases lookupVar σ v <;> trivial
  | neg _ => exact isNonDisj_mkNeg _
  | disj _ => exact False.elim h

/-- `restrictFormula` never increases formula depth. -/
theorem restrictFormula_depth_le {n : Nat} (σ : FormulaAssign n) :
    ∀ {φ : MergedForm n}, IsCanonical φ → (restrictFormula σ φ).depth ≤ φ.depth
  | .const _, _ => Nat.le_refl _
  | .var v, _ => by dsimp only [restrictFormula]; cases lookupVar σ v <;> simp [depth]
  | .neg φ, h => by
      have ih := restrictFormula_depth_le σ h.2
      dsimp only [restrictFormula]
      cases h' : restrictFormula σ φ with
      | const _ => simp [mkNeg, depth]
      | var _ => rw [h'] at ih; simp [mkNeg, depth] at ih ⊢
      | neg _ => rw [h'] at ih; simp [mkNeg, depth] at ih ⊢; omega
      | disj _ => rw [h'] at ih; simp [mkNeg, depth] at ih ⊢; omega
  | .disj cs, h => by
      rw [restrictFormula_disj]
      have hnd : ∀ y ∈ cs.map (restrictFormula σ), IsNonDisj y := by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        have ha := (h.child hc).1
        refine restrictFormula_isNonDisj σ ?_
        cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      have hdep_child : ∀ y ∈ cs.map (restrictFormula σ), y.depth ≤ depth.depthList cs := by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        exact le_trans (restrictFormula_depth_le σ (h.child hc).2)
          ((depthList_le_iff cs (depth.depthList cs)).mp (Nat.le_refl _) c hc)
      dsimp only [mkDisjFromList]
      cases hf : flatDisjElems (cs.map (restrictFormula σ)) with
      | none => simp [applyDisjWeak, depth]
      | some flat =>
          dsimp only
          have hflat_dep : ∀ z ∈ flat, z.depth ≤ depth.depthList cs := by
            intro z hz
            obtain ⟨y, hy, hzy⟩ := (flatDisjElems_mem_iff hf z).mp hz
            have hynd := hnd y hy
            cases y with
            | const b =>
                cases b
                · simp [disjElems] at hzy
                · simp [disjElems] at hzy; subst hzy; simp [depth]
            | var _ => simp [disjElems] at hzy; subst hzy; exact hdep_child _ hy
            | neg _ => simp [disjElems] at hzy; subst hzy; exact hdep_child _ hy
            | disj _ => exact False.elim hynd
          cases hs : sortDedup flat with
          | nil => simp [mkDisjFromSorted, applyDisjWeak, depth]
          | cons c cs' =>
              cases cs' with
              | nil =>
                  dsimp only [mkDisjFromSorted]
                  have hc_dep := hflat_dep c
                    ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
                  have hc_nd : IsNonDisj c := by
                    obtain ⟨y, hy, hcy⟩ := (flatDisjElems_mem_iff hf c).mp
                      ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
                    have hynd := hnd y hy
                    cases y with
                    | const b =>
                        cases b
                        · simp [disjElems] at hcy
                        · simp [disjElems] at hcy; subst hcy; trivial
                    | var _ => simp [disjElems] at hcy; subst hcy; trivial
                    | neg _ => simp [disjElems] at hcy; subst hcy; trivial
                    | disj _ => exact False.elim hynd
                  have hap : applyDisjWeak σ c = c := by cases c <;> simp_all [applyDisjWeak, IsNonDisj]
                  rw [hap]; dsimp only [depth]; omega
              | cons c₂ rest =>
                  dsimp only [mkDisjFromSorted, applyDisjWeak]
                  split_ifs
                  · simp [depth]
                  · have hdl : depth.depthList (c :: c₂ :: rest) ≤ depth.depthList cs :=
                      (depthList_le_iff _ _).mpr fun z hz =>
                        hflat_dep z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))
                    dsimp only [depth]; omega
termination_by φ => sizeOf φ

/-- `restrictFormula` never introduces new variables. -/
theorem restrictFormula_vars_subset {n : Nat} (σ : FormulaAssign n) :
    ∀ φ : MergedForm n, (restrictFormula σ φ).vars ⊆ φ.vars
  | .const _ => Finset.Subset.refl _
  | .var v => by
      dsimp only [restrictFormula]
      cases lookupVar σ v <;> simp [vars]
  | .neg φ => by
      dsimp only [restrictFormula]; rw [vars_mkNeg]; exact restrictFormula_vars_subset σ φ
  | .disj cs => by
      rw [restrictFormula_disj]
      intro v hv
      have hv' : v ∈ (mkDisjFromList (cs.map (restrictFormula σ))).vars := by
        cases hmk : mkDisjFromList (cs.map (restrictFormula σ)) with
        | disj ds =>
            rw [hmk] at hv; dsimp only [applyDisjWeak] at hv
            split_ifs at hv
            · simp [vars] at hv
            · exact hv
        | const _ => rw [hmk] at hv; exact hv
        | var _ => rw [hmk] at hv; exact hv
        | neg _ => rw [hmk] at hv; exact hv
      obtain ⟨y, hy, hvy⟩ := vars_mkDisjFromList_subset _ v hv'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      exact (mem_vars_disj_iff cs v).mpr ⟨c, hc, restrictFormula_vars_subset σ c hvy⟩
termination_by φ => sizeOf φ

/-- Fan-in measure of a formula (`cs.length` for `.disj cs`, `0` otherwise). -/
def disjFanIn {n : Nat} : MergedForm n → Nat
  | .disj cs => cs.length
  | _ => 0

/-- **Fan-in Monotonicity (core of `Claim 23`):** for any canonical `.disj cs`, restricting by any
`FormulaAssign σ` never increases the number of disjuncts! -/
theorem restrictFormula_disjFanIn_le {n : Nat} (σ : FormulaAssign n) {cs : List (MergedForm n)}
    (h : IsCanonical (.disj cs)) :
    disjFanIn (restrictFormula σ (.disj cs)) ≤ cs.length := by
  rw [restrictFormula_disj]
  have hnd : ∀ y ∈ cs.map (restrictFormula σ), IsNonDisj y := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
    refine restrictFormula_isNonDisj σ ?_
    have ha := (h.child hc).1
    cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
  dsimp only [mkDisjFromList]
  cases hf : flatDisjElems (cs.map (restrictFormula σ)) with
  | none => simp [applyDisjWeak, disjFanIn]
  | some flat =>
      dsimp only
      have hlen1 : flat.length ≤ (cs.map (restrictFormula σ)).length :=
        flatDisjElems_length_le_of_nonDisj hnd hf
      have hlen2 : (sortDedup flat).length ≤ flat.length := sortDedup_length_le flat
      have hlen3 : (cs.map (restrictFormula σ)).length = cs.length := List.length_map _
      cases hs : sortDedup flat with
      | nil => simp [mkDisjFromSorted, applyDisjWeak, disjFanIn]
      | cons c cs' =>
          cases cs' with
          | nil =>
              dsimp only [mkDisjFromSorted]
              have hc_nd : IsNonDisj c := by
                obtain ⟨y, hy, hcy⟩ := (flatDisjElems_mem_iff hf c).mp
                  ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
                have hynd := hnd y hy
                cases y with
                | const b =>
                    cases b
                    · simp [disjElems] at hcy
                    · simp [disjElems] at hcy; subst hcy; trivial
                | var _ => simp [disjElems] at hcy; subst hcy; trivial
                | neg _ => simp [disjElems] at hcy; subst hcy; trivial
                | disj _ => exact False.elim hynd
              cases c <;> simp_all [applyDisjWeak, disjFanIn, IsNonDisj]
          | cons c₂ rest =>
              dsimp only [mkDisjFromSorted, applyDisjWeak]
              split_ifs
              · simp [disjFanIn]
              · simp only [disjFanIn]; rw [hs] at hlen2; omega

/-- Helper: `nonConstNodesList` of a deduplicated sorted list of non-`.disj` restricted children
never exceeds the sum of `nonConstNodes` of the original list (and strictly drops if any child
strictly drops). -/
private theorem nonConstNodes_restrict_aux {n : Nat} (σ : FormulaAssign n) :
    ∀ {φ : MergedForm n}, IsCanonical φ →
      (restrictFormula σ φ).nonConstNodes ≤ φ.nonConstNodes ∧
      ((∃ u ∈ φ.subforms, (∀ b, u ≠ .const b) ∧ ∃ b, restrictFormula σ u = .const b) →
        (restrictFormula σ φ).nonConstNodes < φ.nonConstNodes)
  | .const _, _ =>
      ⟨Nat.le_refl _, fun ⟨u, hu, hnc, _⟩ => by
        simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact False.elim (hnc _ rfl)⟩
  | .var v, _ => by
      dsimp only [restrictFormula]
      cases h : lookupVar σ v with
      | none =>
          refine ⟨Nat.le_refl _, fun ⟨u, hu, _, b, hb⟩ => ?_⟩
          simp only [subforms, Finset.mem_singleton] at hu; subst hu
          simp [restrictFormula, h] at hb
      | some b =>
          exact ⟨by simp [nonConstNodes], fun _ => by simp [nonConstNodes]⟩
  | .neg φ, h => by
      have ih := nonConstNodes_restrict_aux σ h.2
      dsimp only [restrictFormula]
      cases hr : restrictFormula σ φ with
      | const b =>
          exact ⟨by simp [mkNeg, nonConstNodes], fun _ => by simp [mkNeg, nonConstNodes]⟩
      | var _ =>
          refine ⟨by rw [hr] at ih; simp [mkNeg, nonConstNodes]; exact ih.1, ?_⟩
          rintro ⟨u, hu, hnc, b, hb⟩
          simp only [subforms, Finset.mem_insert] at hu
          rcases hu with rfl | hu'
          · simp [restrictFormula, hr, mkNeg] at hb
          · have hlt := ih.2 ⟨u, hu', hnc, b, hb⟩
            rw [hr] at hlt; simp [mkNeg, nonConstNodes] at hlt ⊢; omega
      | neg _ =>
          refine ⟨by rw [hr] at ih; simp [mkNeg, nonConstNodes]; exact ih.1, ?_⟩
          rintro ⟨u, hu, hnc, b, hb⟩
          simp only [subforms, Finset.mem_insert] at hu
          rcases hu with rfl | hu'
          · simp [restrictFormula, hr, mkNeg] at hb
          · have hlt := ih.2 ⟨u, hu', hnc, b, hb⟩
            rw [hr] at hlt; simp [mkNeg, nonConstNodes] at hlt ⊢; omega
      | disj _ =>
          refine ⟨by rw [hr] at ih; simp [mkNeg, nonConstNodes]; exact ih.1, ?_⟩
          rintro ⟨u, hu, hnc, b, hb⟩
          simp only [subforms, Finset.mem_insert] at hu
          rcases hu with rfl | hu'
          · simp [restrictFormula, hr, mkNeg] at hb
          · have hlt := ih.2 ⟨u, hu', hnc, b, hb⟩
            rw [hr] at hlt; simp [mkNeg, nonConstNodes] at hlt ⊢; omega
  | .disj cs, h => by
      rw [restrictFormula_disj]
      have hnd : ∀ c ∈ cs, IsNonDisj (restrictFormula σ c) := fun c hc => by
        refine restrictFormula_isNonDisj σ ?_
        have ha := (h.child hc).1
        cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      have hsum_map : ∀ (xs : List (MergedForm n)),
          (∀ x ∈ xs, (restrictFormula σ x).nonConstNodes ≤ x.nonConstNodes) →
          nonConstNodes.nonConstNodesList (xs.map (restrictFormula σ)) ≤
            nonConstNodes.nonConstNodesList xs := by
        intro xs
        induction xs with
        | nil => intro _; exact Nat.le_refl _
        | cons x xs ih =>
            intro hle
            have h1 := hle x List.mem_cons_self
            have h2 := ih (fun y hy => hle y (List.mem_cons_of_mem _ hy))
            simp only [List.map_cons, nonConstNodes.nonConstNodesList]; omega
      have hsum_map_lt : ∀ (xs : List (MergedForm n)),
          (∀ x ∈ xs, (restrictFormula σ x).nonConstNodes ≤ x.nonConstNodes) →
          (∃ x ∈ xs, (restrictFormula σ x).nonConstNodes < x.nonConstNodes) →
          nonConstNodes.nonConstNodesList (xs.map (restrictFormula σ)) <
            nonConstNodes.nonConstNodesList xs := by
        intro xs
        induction xs with
        | nil => intro _ ⟨_, h, _⟩; cases h
        | cons x xs ih =>
            intro hle ⟨y, hy, hlt⟩
            simp only [List.map_cons, nonConstNodes.nonConstNodesList]
            rcases List.mem_cons.mp hy with rfl | hys
            · have h2 := hsum_map xs (fun z hz => hle z (List.mem_cons_of_mem _ hz))
              omega
            · have h1 := hle x List.mem_cons_self
              have h2 := ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨y, hys, hlt⟩
              omega
      have hflat_le : ∀ (ys zs : List (MergedForm n)),
          (∀ y ∈ ys, IsNonDisj y) → flatDisjElems ys = some zs →
          nonConstNodes.nonConstNodesList zs ≤ nonConstNodes.nonConstNodesList ys := by
        intro ys
        induction ys with
        | nil => intro zs _ hf; simp [flatDisjElems] at hf; subst hf; exact Nat.le_refl _
        | cons y ys ih =>
            intro zs hynd hf
            have hy := hynd y List.mem_cons_self
            have hys := fun w hw => hynd w (List.mem_cons_of_mem _ hw)
            cases y with
            | const b =>
                cases b
                · dsimp only [flatDisjElems] at hf
                  have := ih zs hys hf
                  simp only [nonConstNodes.nonConstNodesList, nonConstNodes]; omega
                · simp [flatDisjElems] at hf
            | var _ =>
                dsimp only [flatDisjElems] at hf
                cases hf' : flatDisjElems ys with
                | none => rw [hf'] at hf; cases hf
                | some rest =>
                    rw [hf'] at hf; injection hf with heq; subst heq
                    have := ih rest hys hf'
                    simp only [nonConstNodes.nonConstNodesList]; omega
            | neg _ =>
                dsimp only [flatDisjElems] at hf
                cases hf' : flatDisjElems ys with
                | none => rw [hf'] at hf; cases hf
                | some rest =>
                    rw [hf'] at hf; injection hf with heq; subst heq
                    have := ih rest hys hf'
                    simp only [nonConstNodes.nonConstNodesList]; omega
            | disj _ => exact False.elim hy
      have hdedup_le : ∀ zs : List (MergedForm n),
          nonConstNodes.nonConstNodesList (sortDedup zs) ≤ nonConstNodes.nonConstNodesList zs := by
        intro zs
        have hins : ∀ (a : MergedForm n) (ws : List (MergedForm n)),
            nonConstNodes.nonConstNodesList (insertSorted a ws) ≤
              a.nonConstNodes + nonConstNodes.nonConstNodesList ws := by
          intro a ws
          induction ws with
          | nil => simp [insertSorted, nonConstNodes.nonConstNodesList]
          | cons w ws ihw =>
              dsimp only [insertSorted]
              split_ifs <;> simp only [nonConstNodes.nonConstNodesList] <;> omega
        induction zs with
        | nil => simp [sortDedup]
        | cons z zs ih =>
            simp only [sortDedup, nonConstNodes.nonConstNodesList]
            exact le_trans (hins z (sortDedup zs)) (Nat.add_le_add_left ih _)
      have hih_le : ∀ c ∈ cs, (restrictFormula σ c).nonConstNodes ≤ c.nonConstNodes :=
        fun c hc => (nonConstNodes_restrict_aux σ (h.child hc).2).1
      have hmap_nd : ∀ y ∈ cs.map (restrictFormula σ), IsNonDisj y := by
        intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy; exact hnd c hc
      have hmk_le : (applyDisjWeak σ (mkDisjFromList (cs.map (restrictFormula σ)))).nonConstNodes ≤
          nonConstNodes.nonConstNodesList (cs.map (restrictFormula σ)) + 1 := by
        dsimp only [mkDisjFromList]
        cases hf : flatDisjElems (cs.map (restrictFormula σ)) with
        | none => simp [applyDisjWeak, nonConstNodes]
        | some flat =>
            dsimp only
            have h1 := hflat_le _ flat hmap_nd hf
            have h2 := hdedup_le flat
            cases hs : sortDedup flat with
            | nil => simp [mkDisjFromSorted, applyDisjWeak, nonConstNodes]
            | cons c rest =>
                cases rest with
                | nil =>
                    dsimp only [mkDisjFromSorted]
                    have hc_nd : IsNonDisj c := by
                      obtain ⟨y, hy, hcy⟩ := (flatDisjElems_mem_iff hf c).mp
                        ((mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self))
                      have hynd := hmap_nd y hy
                      cases y with
                      | const b =>
                          cases b
                          · simp [disjElems] at hcy
                          · simp [disjElems] at hcy; subst hcy; trivial
                      | var _ => simp [disjElems] at hcy; subst hcy; trivial
                      | neg _ => simp [disjElems] at hcy; subst hcy; trivial
                      | disj _ => exact False.elim hynd
                    have hap : applyDisjWeak σ c = c := by cases c <;> simp_all [applyDisjWeak, IsNonDisj]
                    rw [hap]; rw [hs] at h2; simp only [nonConstNodes.nonConstNodesList] at h2; omega
                | cons c₂ rest₂ =>
                    dsimp only [mkDisjFromSorted, applyDisjWeak]; split_ifs
                    · simp [nonConstNodes]
                    · rw [hs] at h2; simp only [nonConstNodes]; omega
      have hle_tot : (applyDisjWeak σ (mkDisjFromList (cs.map (restrictFormula σ)))).nonConstNodes ≤
          (MergedForm.disj cs).nonConstNodes := by
        have hsm := hsum_map cs hih_le
        simp only [nonConstNodes]; omega
      refine ⟨hle_tot, ?_⟩
      rintro ⟨u, hu, hnc, b, hb⟩
      rw [mem_subforms_disj_iff] at hu
      rcases hu with rfl | ⟨c, hc, huc⟩
      · rw [restrictFormula_disj] at hb
        rw [hb]; simp [nonConstNodes]
      · have hclt : (restrictFormula σ c).nonConstNodes < c.nonConstNodes :=
          (nonConstNodes_restrict_aux σ (h.child hc).2).2 ⟨u, huc, hnc, b, hb⟩
        have hsm := hsum_map_lt cs hih_le ⟨c, hc, hclt⟩
        simp only [nonConstNodes]; omega
termination_by φ => sizeOf φ

/-- `restrictFormula` never increases `nonConstNodes`. -/
theorem nonConstNodes_restrict_le {n : Nat} (σ : FormulaAssign n) {φ : MergedForm n}
    (h : IsCanonical φ) : (restrictFormula σ φ).nonConstNodes ≤ φ.nonConstNodes :=
  (nonConstNodes_restrict_aux σ h).1

/-- If any non-constant subformula `u` of canonical `φ` collapses to a constant under `σ`, then
`(restrictFormula σ φ).nonConstNodes < φ.nonConstNodes`. -/
theorem nonConstNodes_restrict_lt {n : Nat} (σ : FormulaAssign n) {φ u : MergedForm n}
    (h : IsCanonical φ) (hu : u ∈ φ.subforms) (hnc : ∀ b, u ≠ .const b)
    (b : Bool) (hb : restrictFormula σ u = .const b) :
    (restrictFormula σ φ).nonConstNodes < φ.nonConstNodes :=
  (nonConstNodes_restrict_aux σ h).2 ⟨u, hu, hnc, b, hb⟩

/-- **`Lemma 30` (`gt24_lemma30_idemp`, GT '24 Sec. 5):**
For EVERY formula assignment `σ` and EVERY canonical `φ`, restriction is idempotent:
`(φ | σ) | σ = φ | σ`. -/
theorem gt24_lemma30_idemp {n : Nat} (σ : FormulaAssign n) :
    ∀ {φ : MergedForm n}, IsCanonical φ →
      restrictFormula σ (restrictFormula σ φ) = restrictFormula σ φ
  | .const _, _ => rfl
  | .var v, _ => by
      dsimp only [restrictFormula]
      cases h : lookupVar σ v with
      | some _ => rfl
      | none => simp [restrictFormula, h]
  | .neg φ, h => by
      have ih := gt24_lemma30_idemp σ h.2
      dsimp only [restrictFormula]
      cases h' : restrictFormula σ φ with
      | const _ => rfl
      | var _ => rw [h'] at ih; exact congrArg mkNeg ih
      | neg _ => rw [h'] at ih; exact congrArg mkNeg ih
      | disj _ => rw [h'] at ih; exact congrArg mkNeg ih
  | .disj cs, h => by
      rw [restrictFormula_disj]
      have hnd : ∀ c ∈ cs, IsNonDisj (restrictFormula σ c) := fun c hc => by
        refine restrictFormula_isNonDisj σ ?_
        have ha := (h.child hc).1
        cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      have hfix_map : ∀ y ∈ cs.map (restrictFormula σ), restrictFormula σ y = y := by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        exact gt24_lemma30_idemp σ (h.child hc).2
      have hcan_map : ∀ y ∈ cs.map (restrictFormula σ), IsCanonical y := by
        intro y hy
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
        exact restrictFormula_isCanonical σ (h.child hc).2
      have hmk_can := isCanonical_mkDisjFromList hcan_map
      dsimp only [mkDisjFromList] at hmk_can ⊢
      cases hf : flatDisjElems (cs.map (restrictFormula σ)) with
      | none => rfl
      | some flat =>
          rw [hf] at hmk_can; dsimp only at hmk_can ⊢
          have hflat_fix : ∀ z ∈ flat, restrictFormula σ z = z := by
            intro z hz
            obtain ⟨y, hy, hzy⟩ := (flatDisjElems_mem_iff hf z).mp hz
            have hynd : IsNonDisj y := by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy; exact hnd c hc
            cases y with
            | const b =>
                cases b
                · simp [disjElems] at hzy
                · simp [disjElems] at hzy; subst hzy; rfl
            | var _ => simp [disjElems] at hzy; subst hzy; exact hfix_map _ hy
            | neg _ => simp [disjElems] at hzy; subst hzy; exact hfix_map _ hy
            | disj _ => exact False.elim hynd
          cases hs : sortDedup flat with
          | nil => rfl
          | cons c rest =>
              cases rest with
              | nil =>
                  dsimp only [mkDisjFromSorted]
                  have hc_in : c ∈ flat :=
                    (mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self)
                  have hc_nd : IsNonDisj c := by
                    obtain ⟨y, hy, hcy⟩ := (flatDisjElems_mem_iff hf c).mp hc_in
                    have hynd : IsNonDisj y := by
                      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hy; exact hnd c₀ hc₀
                    cases y with
                    | const b =>
                        cases b
                        · simp [disjElems] at hcy
                        · simp [disjElems] at hcy; subst hcy; trivial
                    | var _ => simp [disjElems] at hcy; subst hcy; trivial
                    | neg _ => simp [disjElems] at hcy; subst hcy; trivial
                    | disj _ => exact False.elim hynd
                  have hap : applyDisjWeak σ c = c := by cases c <;> simp_all [applyDisjWeak, IsNonDisj]
                  rw [hap]; exact hflat_fix c hc_in
              | cons c₂ rest₂ =>
                  rw [hs] at hmk_can; dsimp only [mkDisjFromSorted] at hmk_can ⊢
                  dsimp only [applyDisjWeak]
                  split_ifs with hwk
                  · rfl
                  · rw [restrictFormula_disj]
                    have hmap_id : (c :: c₂ :: rest₂).map (restrictFormula σ) = c :: c₂ :: rest₂ :=
                      (List.map_congr_left (g := id) fun z hz =>
                        hflat_fix z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))).trans
                        (List.map_id _)
                    rw [hmap_id, mkDisjFromList_of_canonical_disj hmk_can]
                    simp [applyDisjWeak, hwk]
termination_by φ => sizeOf φ

/-- Subformula idempotence strengthening of `Lemma 30`: every subformula `u` of `X | σ` (for
canonical `X`) is fixed by `restrictFormula σ`. -/
theorem restrictFormula_idemp_of_mem_subforms {n : Nat} (σ : FormulaAssign n) :
    ∀ {X u : MergedForm n}, IsCanonical X → u ∈ (restrictFormula σ X).subforms →
      restrictFormula σ u = u
  | .const _, u, _, hu => by
      simp only [restrictFormula, subforms, Finset.mem_singleton] at hu; subst hu; rfl
  | .var v, u, _, hu => by
      have hfix := gt24_lemma30_idemp σ (φ := .var v) trivial
      dsimp only [restrictFormula] at hu hfix ⊢
      cases hl : lookupVar σ v with
      | some b => rw [hl] at hu; simp only [subforms, Finset.mem_singleton] at hu; subst hu; rfl
      | none =>
          rw [hl] at hu hfix
          simp only [subforms, Finset.mem_singleton] at hu; subst hu; exact hfix
  | .neg φ, u, h, hu => by
      have hfix := gt24_lemma30_idemp σ h
      dsimp only [restrictFormula] at hu hfix
      cases hr : restrictFormula σ φ with
      | const b => rw [hr] at hu; simp only [mkNeg, subforms, Finset.mem_singleton] at hu; subst hu; rfl
      | var _ =>
          rw [hr] at hu hfix; dsimp only [mkNeg] at hu hfix
          rw [subforms, Finset.mem_insert] at hu
          rcases hu with rfl | hu'; exact hfix
          exact restrictFormula_idemp_of_mem_subforms σ h.2 (by rwa [hr])
      | neg _ =>
          rw [hr] at hu hfix; dsimp only [mkNeg] at hu hfix
          rw [subforms, Finset.mem_insert] at hu
          rcases hu with rfl | hu'; exact hfix
          exact restrictFormula_idemp_of_mem_subforms σ h.2 (by rwa [hr])
      | disj _ =>
          rw [hr] at hu hfix; dsimp only [mkNeg] at hu hfix
          rw [subforms, Finset.mem_insert] at hu
          rcases hu with rfl | hu'; exact hfix
          exact restrictFormula_idemp_of_mem_subforms σ h.2 (by rwa [hr])
  | .disj cs, u, h, hu => by
      have hfix := gt24_lemma30_idemp σ h
      rw [restrictFormula_disj] at hu hfix
      have hnd : ∀ c ∈ cs, IsNonDisj (restrictFormula σ c) := fun c hc => by
        refine restrictFormula_isNonDisj σ ?_
        have ha := (h.child hc).1; cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      dsimp only [mkDisjFromList] at hu hfix
      cases hf : flatDisjElems (cs.map (restrictFormula σ)) with
      | none =>
          rw [hf] at hu; simp only [applyDisjWeak, subforms, Finset.mem_singleton] at hu; subst hu; rfl
      | some flat =>
          rw [hf] at hu hfix; dsimp only at hu hfix
          have hflat_sub : ∀ z ∈ flat, ∃ c ∈ cs, z = restrictFormula σ c := by
            intro z hz
            obtain ⟨y, hy, hzy⟩ := (flatDisjElems_mem_iff hf z).mp hz
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
            have hynd := hnd c hc
            cases hrc : restrictFormula σ c with
            | const b =>
                rw [hrc] at hzy
                cases b
                · simp [disjElems] at hzy
                · simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hrc.symm⟩
            | var _ => rw [hrc] at hzy; simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hrc.symm⟩
            | neg _ => rw [hrc] at hzy; simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hrc.symm⟩
            | disj _ => rw [hrc] at hynd; exact False.elim hynd
          cases hs : sortDedup flat with
          | nil =>
              rw [hs] at hu; simp only [mkDisjFromSorted, applyDisjWeak, subforms, Finset.mem_singleton] at hu
              subst hu; rfl
          | cons a rest =>
              cases rest with
              | nil =>
                  rw [hs] at hu; dsimp only [mkDisjFromSorted] at hu
                  obtain ⟨c, hc, rfl⟩ := hflat_sub a
                    ((mem_sortDedup_iff flat a).mp (by rw [hs]; exact List.mem_cons_self))
                  have hap : applyDisjWeak σ (restrictFormula σ c) = restrictFormula σ c := by
                    have hynd := hnd c hc
                    cases hrc : restrictFormula σ c <;> simp_all [applyDisjWeak, IsNonDisj]
                  rw [hap] at hu
                  exact restrictFormula_idemp_of_mem_subforms σ (h.child hc).2 hu
              | cons a₂ rest₂ =>
                  rw [hs] at hu hfix; dsimp only [mkDisjFromSorted, applyDisjWeak] at hu hfix
                  split_ifs at hu hfix with hwk
                  · simp only [subforms, Finset.mem_singleton] at hu; subst hu; rfl
                  · rw [mem_subforms_disj_iff] at hu
                    rcases hu with rfl | ⟨e, he, hue⟩
                    · exact hfix
                    · obtain ⟨c, hc, rfl⟩ := hflat_sub e ((mem_sortDedup_iff flat e).mp (by rw [hs]; exact he))
                      exact restrictFormula_idemp_of_mem_subforms σ (h.child hc).2 hue
termination_by X => sizeOf X

/-- **`Lemma 31` (`gt24_lemma31_mkOr`, GT '24 Sec. 5):**
1. `(mkOr C D) | σ = (mkOr (C | σ) (D | σ)) | σ` for all canonical `C, D`;
2. If `(mkOr C D) | σ` is not a constant, then `(mkOr C D) | σ = mkOr (C | σ) (D | σ)`. -/
theorem gt24_lemma31_mkOr {n : Nat} (σ : FormulaAssign n) {C D : MergedForm n}
    (hC : IsCanonical C) (hD : IsCanonical D) :
    restrictFormula σ (mkOr C D) =
      restrictFormula σ (mkOr (restrictFormula σ C) (restrictFormula σ D)) ∧
    ((∀ b, restrictFormula σ (mkOr C D) ≠ .const b) →
      restrictFormula σ (mkOr C D) = mkOr (restrictFormula σ C) (restrictFormula σ D)) := by
  -- Helper: applying `restrictFormula σ` after `mkDisjFromList` on already-idempotent elements.
  have hfix_elem : ∀ x ∈ (disjElems C ++ disjElems D),
      IsNonDisj x ∧ IsCanonical x ∧ restrictFormula σ (restrictFormula σ x) = restrictFormula σ x := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · cases C with
      | const b =>
          cases b
          · simp [disjElems] at h1
          · simp [disjElems] at h1; subst h1; exact ⟨trivial, trivial, rfl⟩
      | var _ => simp [disjElems] at h1; subst h1; exact ⟨trivial, hC, gt24_lemma30_idemp σ hC⟩
      | neg _ => simp [disjElems] at h1; subst h1; exact ⟨trivial, hC, gt24_lemma30_idemp σ hC⟩
      | disj ds =>
          have ⟨ha, hcx⟩ := hC.child h1
          refine ⟨?_, hcx, gt24_lemma30_idemp σ hcx⟩
          cases x <;> simp_all [IsAtomicOrNeg, IsNonDisj]
    · cases D with
      | const b =>
          cases b
          · simp [disjElems] at h2
          · simp [disjElems] at h2; subst h2; exact ⟨trivial, trivial, rfl⟩
      | var _ => simp [disjElems] at h2; subst h2; exact ⟨trivial, hD, gt24_lemma30_idemp σ hD⟩
      | neg _ => simp [disjElems] at h2; subst h2; exact ⟨trivial, hD, gt24_lemma30_idemp σ hD⟩
      | disj ds =>
          have ⟨ha, hcx⟩ := hD.child h2
          refine ⟨?_, hcx, gt24_lemma30_idemp σ hcx⟩
          cases x <;> simp_all [IsAtomicOrNeg, IsNonDisj]
  -- Handle constant inputs immediately.
  by_cases hct : C = .const true ∨ D = .const true
  · rcases hct with rfl | rfl
    · simp [mkOr_const_true_left, restrictFormula]
    · rw [mkOr_comm, mkOr_const_true_left, mkOr_comm]; simp [mkOr_const_true_left, restrictFormula]
  push Not at hct
  by_cases hcfC : C = .const false
  · subst hcfC
    rw [mkOr_const_false_left hD]
    have hDcan := restrictFormula_isCanonical σ hD
    simp [restrictFormula, mkOr_const_false_left hDcan, gt24_lemma30_idemp σ hD]
  by_cases hcfD : D = .const false
  · subst hcfD
    rw [mkOr_comm, mkOr_const_false_left hC]
    have hCcan := restrictFormula_isCanonical σ hC
    rw [mkOr_comm]
    simp [restrictFormula, mkOr_const_false_left hCcan, gt24_lemma30_idemp σ hC]
  -- Both `C` and `D` are non-constant canonical formulas.
  let S_C := (disjElems C).map (restrictFormula σ)
  let S_D := (disjElems D).map (restrictFormula σ)
  let E := mkDisjFromList (S_C ++ S_D)
  have hS_app : S_C ++ S_D = (disjElems C ++ disjElems D).map (restrictFormula σ) := by
    simp [S_C, S_D, List.map_append]
  have hE_can : IsCanonical E := isCanonical_mkDisjFromList fun y hy => by
    rw [hS_app] at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact restrictFormula_isCanonical σ (hfix_elem x hx).2.1
  have hE_eq_mkOr : mkDisjFromList [mkDisjFromList S_C, mkDisjFromList S_D] = E := by
    have hS_can : ∀ y ∈ S_C, IsCanonical y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact restrictFormula_isCanonical σ (hfix_elem x (List.mem_append_left _ hx)).2.1
    have hD_can : ∀ y ∈ S_D, IsCanonical y := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact restrictFormula_isCanonical σ (hfix_elem x (List.mem_append_right _ hx)).2.1
    have hnt_C : .const true ∈ S_C ↔ mkDisjFromList S_C = .const true :=
      (mkDisjFromList_eq_true_iff hS_can).symm
    have hnt_D : .const true ∈ S_D ↔ mkDisjFromList S_D = .const true :=
      (mkDisjFromList_eq_true_iff hD_can).symm
    refine mkDisjFromList_eq_of_iff ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append,
        eq_comm (a := MergedForm.const true)]
      rw [← hnt_C, ← hnt_D]
    · intro hnt z
      have hntC : .const true ∉ S_C := fun h => hnt (by simp [hnt_C.mp h])
      have hntD : .const true ∉ S_D := fun h => hnt (by simp [hnt_D.mp h])
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        disjElems_mkDisjFromList_iff hS_can hntC, disjElems_mkDisjFromList_iff hD_can hntD,
        List.mem_append]
      constructor
      · rintro (⟨x, hx, hz⟩ | ⟨x, hx, hz⟩)
        · exact ⟨x, Or.inl hx, hz⟩
        · exact ⟨x, Or.inr hx, hz⟩
      · rintro ⟨x, hx | hx, hz⟩
        · exact Or.inl ⟨x, hx, hz⟩
        · exact Or.inr ⟨x, hx, hz⟩
  -- Compute `restrictFormula σ (mkOr C D) = applyDisjWeak σ E`.
  have hLHS : restrictFormula σ (mkOr C D) = applyDisjWeak σ E := by
    have hntCD : .const true ∉ [C, D] := by simp [hct.1.symm, hct.2.symm]
    have hCD_can : IsCanonical (mkOr C D) := isCanonical_mkOr hC hD
    have hCD_elems : ∀ z, z ∈ disjElems (mkOr C D) ↔ z ∈ disjElems C ∨ z ∈ disjElems D := fun z => by
      simpa [mkOr] using disjElems_mkDisjFromList_iff (xs := [C, D]) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption) hntCD z
    cases hmk : mkOr C D with
    | const b =>
        exfalso
        have h1 : ∀ z, z ∈ disjElems (.const b) ↔ z ∈ disjElems C ∨ z ∈ disjElems D := by
          rw [← hmk]; exact hCD_elems
        cases b with
        | true =>
            have hne : mkOr C D ≠ .const true := fun h => hntCD
              ((mkDisjFromList_eq_true_iff (xs := [C, D]) (fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> assumption)).mp h)
            exact hne hmk
        | false =>
            have hCne : ∃ z, z ∈ disjElems C := by
              cases C with
              | const b' => cases b'; exact False.elim (hcfC rfl); exact False.elim (hct.1 rfl)
              | var v => exact ⟨.var v, List.mem_singleton_self _⟩
              | neg φ => exact ⟨.neg φ, List.mem_singleton_self _⟩
              | disj ds =>
                  rcases ds with _ | ⟨d, _⟩
                  · have := hC.1; simp at this
                  · exact ⟨d, List.mem_cons_self⟩
            obtain ⟨z, hz⟩ := hCne
            have := (h1 z).mpr (Or.inl hz)
            simp [disjElems] at this
    | var v =>
        have h1 : ∀ z, z = .var v ↔ z ∈ disjElems C ∨ z ∈ disjElems D := fun z => by
          simpa [hmk, disjElems] using hCD_elems z
        have hE_eq : E = restrictFormula σ (.var v) := by
          have hE1 : E = mkDisjFromList [restrictFormula σ (.var v)] := by
            dsimp only [E]; rw [hS_app]
            refine mkDisjFromList_eq_of_iff ?_ ?_
            · simp only [List.mem_map, List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨x, hx, heq⟩; have := (h1 x).mpr hx; subst this; exact heq.symm
              · intro heq; exact ⟨.var v, (h1 (.var v)).mp rfl, heq.symm⟩
            · intro _ z
              simp only [List.mem_singleton, exists_eq_left, List.mem_map, List.mem_append]
              constructor
              · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩; have := (h1 x).mpr hx; subst this; exact hz
              · intro hz; exact ⟨_, ⟨.var v, (h1 (.var v)).mp rfl, rfl⟩, hz⟩
          rw [hE1, mkDisjFromList_singleton (restrictFormula_isCanonical σ (φ := .var v) trivial)]
        rw [hE_eq]
        dsimp only [restrictFormula]; cases lookupVar σ v <;> rfl
    | neg φ =>
        have h1 : ∀ z, z = .neg φ ↔ z ∈ disjElems C ∨ z ∈ disjElems D := fun z => by
          simpa [hmk, disjElems] using hCD_elems z
        have hφ_can : IsCanonical (.neg φ) := by rw [← hmk]; exact hCD_can
        have hE_eq : E = restrictFormula σ (.neg φ) := by
          have hE1 : E = mkDisjFromList [restrictFormula σ (.neg φ)] := by
            dsimp only [E]; rw [hS_app]
            refine mkDisjFromList_eq_of_iff ?_ ?_
            · simp only [List.mem_map, List.mem_append, List.mem_singleton]
              constructor
              · rintro ⟨x, hx, heq⟩; have := (h1 x).mpr hx; subst this; exact heq.symm
              · intro heq; exact ⟨.neg φ, (h1 (.neg φ)).mp rfl, heq.symm⟩
            · intro _ z
              simp only [List.mem_singleton, exists_eq_left, List.mem_map, List.mem_append]
              constructor
              · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩; have := (h1 x).mpr hx; subst this; exact hz
              · intro hz; exact ⟨_, ⟨.neg φ, (h1 (.neg φ)).mp rfl, rfl⟩, hz⟩
          rw [hE1, mkDisjFromList_singleton (restrictFormula_isCanonical σ hφ_can)]
        rw [hE_eq]
        have hnd : IsNonDisj (restrictFormula σ (.neg φ)) := restrictFormula_isNonDisj σ trivial
        cases h : restrictFormula σ (.neg φ) <;> simp_all [applyDisjWeak, IsNonDisj]
    | disj ms =>
        rw [restrictFormula_disj]
        have hms_eq : mkDisjFromList (ms.map (restrictFormula σ)) = E := by
          have h1 : ∀ z, z ∈ ms ↔ z ∈ disjElems C ∨ z ∈ disjElems D := fun z => by
            simpa [hmk, disjElems] using hCD_elems z
          dsimp only [E]; rw [hS_app]
          refine mkDisjFromList_eq_of_iff ?_ ?_
          · simp only [List.mem_map, List.mem_append]
            constructor
            · rintro ⟨x, hx, heq⟩; exact ⟨x, (h1 x).mp hx, heq⟩
            · rintro ⟨x, hx, heq⟩; exact ⟨x, (h1 x).mpr hx, heq⟩
          · intro _ z
            simp only [List.mem_map, List.mem_append]
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩; exact ⟨_, ⟨x, (h1 x).mp hx, rfl⟩, hz⟩
            · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩; exact ⟨_, ⟨x, (h1 x).mpr hx, rfl⟩, hz⟩
        rw [hms_eq]
  -- Also note `restrictFormula σ E = applyDisjWeak σ E` because every element of `S_C ++ S_D` is fixed!
  have hE_restrict : restrictFormula σ E = applyDisjWeak σ E := by
    dsimp only [E, mkDisjFromList]
    cases hf : flatDisjElems (S_C ++ S_D) with
    | none => rfl
    | some flat =>
        dsimp only
        have hflat_fix : ∀ z ∈ flat, restrictFormula σ z = z := by
          intro z hz
          obtain ⟨y, hy, hzy⟩ := (flatDisjElems_mem_iff hf z).mp hz
          rw [hS_app] at hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hxf := hfix_elem x hx
          have hynd := restrictFormula_isNonDisj σ hxf.1
          cases hrx : restrictFormula σ x with
          | const b =>
              rw [hrx] at hzy
              cases b
              · simp [disjElems] at hzy
              · simp [disjElems] at hzy; subst hzy; rfl
          | var _ => rw [hrx] at hzy; simp [disjElems] at hzy; subst hzy; rw [← hrx]; exact hxf.2.2
          | neg _ => rw [hrx] at hzy; simp [disjElems] at hzy; subst hzy; rw [← hrx]; exact hxf.2.2
          | disj _ => rw [hrx] at hynd; exact False.elim hynd
        cases hs : sortDedup flat with
        | nil => rfl
        | cons c rest =>
            cases rest with
            | nil =>
                dsimp only [mkDisjFromSorted]
                have hc_in := (mem_sortDedup_iff flat c).mp (by rw [hs]; exact List.mem_cons_self)
                have hc_nd : IsNonDisj c := by
                  obtain ⟨y, hy, hcy⟩ := (flatDisjElems_mem_iff hf c).mp hc_in
                  rw [hS_app] at hy
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                  have hynd := restrictFormula_isNonDisj σ (hfix_elem x hx).1
                  cases hrx : restrictFormula σ x with
                  | const b =>
                      rw [hrx] at hcy
                      cases b
                      · simp [disjElems] at hcy
                      · simp [disjElems] at hcy; subst hcy; trivial
                  | var _ => rw [hrx] at hcy; simp [disjElems] at hcy; subst hcy; trivial
                  | neg _ => rw [hrx] at hcy; simp [disjElems] at hcy; subst hcy; trivial
                  | disj _ => rw [hrx] at hynd; exact False.elim hynd
                have hap : applyDisjWeak σ c = c := by cases c <;> simp_all [applyDisjWeak, IsNonDisj]
                rw [hap]; exact hflat_fix c hc_in
            | cons c₂ rest₂ =>
                dsimp only [mkDisjFromSorted]
                have hcan_d : IsCanonical (.disj (c :: c₂ :: rest₂)) := by
                  have := hE_can; dsimp only [E, mkDisjFromList] at this; rw [hf] at this
                  dsimp only at this; rw [hs] at this; exact this
                rw [restrictFormula_disj]
                have hmap_id : (c :: c₂ :: rest₂).map (restrictFormula σ) = c :: c₂ :: rest₂ :=
                  (List.map_congr_left (g := id) fun z hz =>
                    hflat_fix z ((mem_sortDedup_iff flat z).mp (by rw [hs]; exact hz))).trans
                    (List.map_id _)
                rw [hmap_id, mkDisjFromList_of_canonical_disj hcan_d]
  -- Compare `C|σ` with `mkDisjFromList S_C` and `D|σ` with `mkDisjFromList S_D`.
  have hC_rel : restrictFormula σ C = applyDisjWeak σ (mkDisjFromList S_C) := by
    cases C with
    | const b => cases b; exact False.elim (hcfC rfl); exact False.elim (hct.1 rfl)
    | var v =>
        simp only [S_C, disjElems, List.map_cons, List.map_nil]
        rw [mkDisjFromList_singleton (restrictFormula_isCanonical σ (φ := .var v) trivial)]
        dsimp only [restrictFormula]; cases lookupVar σ v <;> rfl
    | neg φ =>
        simp only [S_C, disjElems, List.map_cons, List.map_nil]
        rw [mkDisjFromList_singleton (restrictFormula_isCanonical σ hC)]
        have hnd := restrictFormula_isNonDisj σ (φ := .neg φ) trivial
        cases h : restrictFormula σ (.neg φ) <;> simp_all [applyDisjWeak, IsNonDisj]
    | disj ds => rw [restrictFormula_disj]; rfl
  have hD_rel : restrictFormula σ D = applyDisjWeak σ (mkDisjFromList S_D) := by
    cases D with
    | const b => cases b; exact False.elim (hcfD rfl); exact False.elim (hct.2 rfl)
    | var v =>
        simp only [S_D, disjElems, List.map_cons, List.map_nil]
        rw [mkDisjFromList_singleton (restrictFormula_isCanonical σ (φ := .var v) trivial)]
        dsimp only [restrictFormula]; cases lookupVar σ v <;> rfl
    | neg φ =>
        simp only [S_D, disjElems, List.map_cons, List.map_nil]
        rw [mkDisjFromList_singleton (restrictFormula_isCanonical σ hD)]
        have hnd := restrictFormula_isNonDisj σ (φ := .neg φ) trivial
        cases h : restrictFormula σ (.neg φ) <;> simp_all [applyDisjWeak, IsNonDisj]
    | disj ds => rw [restrictFormula_disj]; rfl
  -- Helper: weakening of `mkDisjFromList S_C` lifts to `applyDisjWeak σ E = .const true`.
  have hwk_lift : ∀ (S₁ S₂ : List (MergedForm n)),
      (∀ y ∈ S₁, IsCanonical y) → (∀ y ∈ S₂, IsCanonical y) →
      (∃ cs₁, mkDisjFromList S₁ = .disj cs₁ ∧ disjIsWeakened σ cs₁ = true) →
      applyDisjWeak σ (mkDisjFromList (S₁ ++ S₂)) = .const true := by
    intro S₁ S₂ h1can h2can ⟨cs₁, hmk₁, hwk₁⟩
    obtain ⟨ds, hds_mem, hds_sub⟩ := (disjIsWeakened_eq_true_iff σ cs₁).mp hwk₁
    have hnt₁ : .const true ∉ S₁ := fun h => by
      have : mkDisjFromList S₁ = .const true := by
        dsimp only [mkDisjFromList]; rw [(flatDisjElems_eq_none_iff S₁).mpr h]
      rw [hmk₁] at this; cases this
    have hcs₁_sub : ∀ d ∈ ds, ∃ x ∈ S₁, d ∈ disjElems x := fun d hd => by
      have h1 := disjElems_mkDisjFromList_iff h1can hnt₁ d
      rw [hmk₁] at h1; exact h1.mp (hds_sub d hd)
    by_cases hnt12 : .const true ∈ S₁ ++ S₂
    · dsimp only [mkDisjFromList]; rw [(flatDisjElems_eq_none_iff _).mpr hnt12]; rfl
    · have hall12 : ∀ y ∈ S₁ ++ S₂, IsCanonical y := fun y hy =>
        (List.mem_append.mp hy).elim (h1can y) (h2can y)
      have he12 := disjElems_mkDisjFromList_iff hall12 hnt12
      have hds_in : ∀ d ∈ ds, d ∈ disjElems (mkDisjFromList (S₁ ++ S₂)) := fun d hd => by
        obtain ⟨x, hx, hdx⟩ := hcs₁_sub d hd
        exact (he12 d).mpr ⟨x, List.mem_append_left _ hx, hdx⟩
      have hcs₁_can : IsCanonical (.disj cs₁) := by
        rw [← hmk₁]; exact isCanonical_mkDisjFromList h1can
      have hcs₁_in : ∀ c ∈ cs₁, c ∈ disjElems (mkDisjFromList (S₁ ++ S₂)) := fun c hc => by
        have h1 := disjElems_mkDisjFromList_iff h1can hnt₁ c
        rw [hmk₁] at h1
        obtain ⟨x, hx, hcx⟩ := h1.mp hc
        exact (he12 c).mpr ⟨x, List.mem_append_left _ hx, hcx⟩
      rcases cs₁ with _ | ⟨a₁, _ | ⟨a₂, rest₁⟩⟩
      · have := hcs₁_can.1; simp at this
      · have := hcs₁_can.1; simp at this
      · have hne12 : a₁ ≠ a₂ := fun heq => by
          subst heq
          have hp := (List.pairwise_cons.mp hcs₁_can.2.1).1 a₁ List.mem_cons_self
          exact Nat.lt_irrefl _ hp
        have ha₁ := hcs₁_in a₁ List.mem_cons_self
        have ha₂ := hcs₁_in a₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        cases h12 : mkDisjFromList (S₁ ++ S₂) with
        | const b =>
            rw [h12] at ha₁ ha₂
            cases b
            · simp [disjElems] at ha₁
            · simp [disjElems] at ha₁ ha₂; exact False.elim (hne12 (ha₁.trans ha₂.symm))
        | var v =>
            rw [h12] at ha₁ ha₂; simp [disjElems] at ha₁ ha₂
            exact False.elim (hne12 (ha₁.trans ha₂.symm))
        | neg φ =>
            rw [h12] at ha₁ ha₂; simp [disjElems] at ha₁ ha₂
            exact False.elim (hne12 (ha₁.trans ha₂.symm))
        | disj cs₁₂ =>
            dsimp only [applyDisjWeak]
            have hwk12 : disjIsWeakened σ cs₁₂ = true := by
              rw [disjIsWeakened_eq_true_iff]
              refine ⟨ds, hds_mem, fun d hd => ?_⟩
              have hmem := hcs₁_in d (hds_sub d hd)
              rwa [h12, disjElems] at hmem
            simp [hwk12]
  have hS_can : ∀ y ∈ S_C, IsCanonical y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact restrictFormula_isCanonical σ (hfix_elem x (List.mem_append_left _ hx)).2.1
  have hD_can : ∀ y ∈ S_D, IsCanonical y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact restrictFormula_isCanonical σ (hfix_elem x (List.mem_append_right _ hx)).2.1
  -- Case split on whether `C` or `D` triggered disjunction weakening.
  by_cases hwkC : ∃ cs₁, mkDisjFromList S_C = .disj cs₁ ∧ disjIsWeakened σ cs₁ = true
  · obtain ⟨cs₁, hmkC, hwk1⟩ := hwkC
    have hCt : restrictFormula σ C = .const true := by
      rw [hC_rel, hmkC]; simp [applyDisjWeak, hwk1]
    have hEt : applyDisjWeak σ E = .const true := hwk_lift S_C S_D hS_can hD_can ⟨cs₁, hmkC, hwk1⟩
    rw [hLHS, hEt, hCt, mkOr_const_true_left]
    exact ⟨rfl, fun hnc => False.elim (hnc true rfl)⟩
  by_cases hwkD : ∃ cs₂, mkDisjFromList S_D = .disj cs₂ ∧ disjIsWeakened σ cs₂ = true
  · obtain ⟨cs₂, hmkD, hwk2⟩ := hwkD
    have hDt : restrictFormula σ D = .const true := by
      rw [hD_rel, hmkD]; simp [applyDisjWeak, hwk2]
    have hswap : mkDisjFromList (S_C ++ S_D) = mkDisjFromList (S_D ++ S_C) :=
      mkDisjFromList_eq_of_iff (by simp [or_comm]) fun _ z => by
        simp only [List.mem_append]; constructor
        · rintro ⟨x, h1 | h2, hz⟩; exact ⟨x, Or.inr h1, hz⟩; exact ⟨x, Or.inl h2, hz⟩
        · rintro ⟨x, h1 | h2, hz⟩; exact ⟨x, Or.inr h1, hz⟩; exact ⟨x, Or.inl h2, hz⟩
    have hEt : applyDisjWeak σ E = .const true := by
      dsimp only [E]; rw [hswap]; exact hwk_lift S_D S_C hD_can hS_can ⟨cs₂, hmkD, hwk2⟩
    rw [hLHS, hEt, hDt, mkOr_comm, mkOr_const_true_left]
    exact ⟨rfl, fun hnc => False.elim (hnc true rfl)⟩
  -- Neither `C` nor `D` triggered weakening, so `C|σ = mkDisjFromList S_C` and `D|σ = mkDisjFromList S_D`.
  have hC_eq : restrictFormula σ C = mkDisjFromList S_C := by
    rw [hC_rel]
    cases hmk : mkDisjFromList S_C with
    | disj cs₁ =>
        dsimp only [applyDisjWeak]
        split_ifs with hw
        · exact False.elim (hwkC ⟨cs₁, hmk, hw⟩)
        · rfl
    | const _ => rfl
    | var _ => rfl
    | neg _ => rfl
  have hD_eq : restrictFormula σ D = mkDisjFromList S_D := by
    rw [hD_rel]
    cases hmk : mkDisjFromList S_D with
    | disj cs₂ =>
        dsimp only [applyDisjWeak]
        split_ifs with hw
        · exact False.elim (hwkD ⟨cs₂, hmk, hw⟩)
        · rfl
    | const _ => rfl
    | var _ => rfl
    | neg _ => rfl
  have hmk_eq : mkOr (restrictFormula σ C) (restrictFormula σ D) = E := by
    rw [hC_eq, hD_eq]; exact hE_eq_mkOr
  refine ⟨by rw [hLHS, hmk_eq, hE_restrict], fun hnc => ?_⟩
  rw [hLHS] at hnc ⊢; rw [hmk_eq]
  cases hE_val : E with
  | disj es =>
      rw [hE_val] at hnc
      dsimp only [applyDisjWeak] at hnc ⊢
      split_ifs with hw
      · exact False.elim (hnc true (by simp [hw]))
      · rfl
  | const _ => rfl
  | var _ => rfl
  | neg _ => rfl

/-- Evaluation of `(cancelNeg φ) | σ` always equals `!((φ | σ).eval a)`. -/
theorem restrictFormula_eval_cancelNeg {n : Nat} (σ : FormulaAssign n) (φ : MergedForm n)
    (a : Assignment n) :
    (restrictFormula σ (cancelNeg φ)).eval a = !((restrictFormula σ φ).eval a) := by
  cases φ with
  | const b => simp [cancelNeg, restrictFormula, eval]
  | var v => simp [cancelNeg, restrictFormula, eval_mkNeg]
  | neg ψ => simp [cancelNeg, restrictFormula, eval_mkNeg]
  | disj ds => simp [cancelNeg, restrictFormula, eval_mkNeg]

/-- Embed a partial variable assignment `ρ : PartialAssign n` as a `FormulaAssign n` containing
only variable pairs `(.var v, b)`. -/
def varAssignOfPartial {n : Nat} (ρ : PartialAssign n) : FormulaAssign n :=
  Finset.univ.filterMap (fun v : Fin n => (ρ v).map fun b => (MergedForm.var v, b)) (by
    intro v₁ v₂ p h1 h2
    simp only [Option.mem_def, Option.map_eq_some_iff] at h1 h2
    obtain ⟨b₁, _, rfl⟩ := h1
    obtain ⟨b₂, _, heq⟩ := h2
    injection heq with hvar
    injection hvar with hv
    exact hv.symm)

/-- Membership characterization for `varAssignOfPartial ρ`. -/
theorem mem_varAssignOfPartial_iff {n : Nat} (ρ : PartialAssign n) (φ : MergedForm n) (b : Bool) :
    (φ, b) ∈ varAssignOfPartial ρ ↔ ∃ v : Fin n, φ = .var v ∧ ρ v = some b := by
  simp only [varAssignOfPartial, Finset.mem_filterMap, Finset.mem_univ, true_and,
    Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨v, b', hrv, rfl, rfl⟩; exact ⟨v, rfl, hrv⟩
  · rintro ⟨v, rfl, hrv⟩; exact ⟨v, b, hrv, rfl, rfl⟩

/-- `varAssignOfPartial ρ` satisfies Definition 7 (`IsFormulaAssign`). -/
theorem isFormulaAssign_varAssignOfPartial {n : Nat} (ρ : PartialAssign n) :
    IsFormulaAssign (varAssignOfPartial ρ) := by
  refine ⟨fun φ b₁ b₂ h1 h2 => ?_, fun φ b h => ?_⟩
  · obtain ⟨v, rfl, hv1⟩ := (mem_varAssignOfPartial_iff ρ φ b₁).mp h1
    obtain ⟨w, hvw, hv2⟩ := (mem_varAssignOfPartial_iff ρ (.var v) b₂).mp h2
    injection hvw with hvw'; subst hvw'
    rw [hv1] at hv2; exact Option.some.inj hv2
  · obtain ⟨v, rfl, _⟩ := (mem_varAssignOfPartial_iff ρ φ b).mp h
    exact ⟨trivial, Or.inl ⟨v, rfl⟩⟩

/-- Lookup on `varAssignOfPartial ρ` recovers `ρ v`. -/
theorem lookupVar_varAssignOfPartial {n : Nat} (ρ : PartialAssign n) (v : Fin n) :
    lookupVar (varAssignOfPartial ρ) v = ρ v := by
  cases hrv : ρ v with
  | none =>
      rw [lookupVar_eq_none_iff]
      intro b hmem
      obtain ⟨w, hvw, hw⟩ := (mem_varAssignOfPartial_iff ρ (.var v) b).mp hmem
      injection hvw with hvw'; subst hvw'; rw [hrv] at hw; cases hw
  | some b =>
      exact (lookupVar_eq_some_iff (isFormulaAssign_varAssignOfPartial ρ).1 v b).mpr
        ((mem_varAssignOfPartial_iff ρ (.var v) b).mpr ⟨v, rfl, hrv⟩)

/-- Disjunction weakening never fires for a pure variable assignment `varAssignOfPartial ρ`. -/
theorem disjIsWeakened_varAssignOfPartial {n : Nat} (ρ : PartialAssign n)
    (cs : List (MergedForm n)) : disjIsWeakened (varAssignOfPartial ρ) cs = false := by
  cases h : disjIsWeakened (varAssignOfPartial ρ) cs with
  | false => rfl
  | true =>
      obtain ⟨ds, hmem, _⟩ := (disjIsWeakened_eq_true_iff _ cs).mp h
      obtain ⟨_, hcontra, _⟩ := (mem_varAssignOfPartial_iff ρ (.disj ds) true).mp hmem
      cases hcontra

/-- Evaluation of `φ | (varAssignOfPartial ρ)` under `a` equals `φ.eval (overrideAssign ρ a)`. -/
theorem restrictFormula_eval_of_varAssign {n : Nat} (ρ : PartialAssign n) :
    ∀ (φ : MergedForm n) (a : Assignment n),
      (restrictFormula (varAssignOfPartial ρ) φ).eval a = φ.eval (F2LinSys.overrideAssign ρ a)
  | .const _, _ => rfl
  | .var v, a => by
      dsimp only [restrictFormula]
      rw [lookupVar_varAssignOfPartial]
      cases hrv : ρ v <;> simp [eval, F2LinSys.overrideAssign, hrv]
  | .neg φ, a => by
      dsimp only [restrictFormula]
      rw [eval_mkNeg, restrictFormula_eval_of_varAssign ρ φ a]; rfl
  | .disj cs, a => by
      rw [restrictFormula_disj]
      have hap : applyDisjWeak (varAssignOfPartial ρ)
          (mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ)))) =
          mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ))) := by
        dsimp only [applyDisjWeak]
        cases mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ))) with
        | disj ds => simp [disjIsWeakened_varAssignOfPartial]
        | const _ => rfl
        | var _ => rfl
        | neg _ => rfl
      rw [hap]
      cases h : (mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ)))).eval a with
      | true =>
          obtain ⟨y, hy, hya⟩ := (eval_mkDisjFromList_iff _ a).mp h
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
          rw [restrictFormula_eval_of_varAssign ρ c a] at hya
          exact ((eval_disj_iff cs _).mpr ⟨c, hc, hya⟩).symm
      | false =>
          symm
          exact Bool.eq_false_iff.mpr fun ht => by
            obtain ⟨c, hc, hca⟩ := (eval_disj_iff cs _).mp ht
            rw [← restrictFormula_eval_of_varAssign ρ c a] at hca
            have h1 := (eval_mkDisjFromList_iff _ a).mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hca⟩
            rw [h] at h1; cases h1
termination_by φ => sizeOf φ

/-- Variables surviving `varAssignOfPartial ρ` are disjoint from `dom(ρ)`. -/
theorem restrictFormula_vars_disjoint_dom {n : Nat} (ρ : PartialAssign n) :
    ∀ (φ : MergedForm n) (v : Fin n),
      v ∈ (restrictFormula (varAssignOfPartial ρ) φ).vars → ρ v = none
  | .const _, _, h => by simp [restrictFormula, vars] at h
  | .var w, v, h => by
      dsimp only [restrictFormula] at h
      rw [lookupVar_varAssignOfPartial] at h
      cases hrv : ρ w with
      | some b => rw [hrv] at h; simp [vars] at h
      | none =>
          rw [hrv] at h; simp only [vars, Finset.mem_singleton] at h
          subst h; exact hrv
  | .neg φ, v, h => by
      dsimp only [restrictFormula] at h
      rw [vars_mkNeg] at h
      exact restrictFormula_vars_disjoint_dom ρ φ v h
  | .disj cs, v, h => by
      rw [restrictFormula_disj] at h
      have hap : applyDisjWeak (varAssignOfPartial ρ)
          (mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ)))) =
          mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ))) := by
        dsimp only [applyDisjWeak]
        cases mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial ρ))) with
        | disj ds => simp [disjIsWeakened_varAssignOfPartial]
        | const _ => rfl
        | var _ => rfl
        | neg _ => rfl
      rw [hap] at h
      obtain ⟨y, hy, hvy⟩ := vars_mkDisjFromList_subset _ v h
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
      exact restrictFormula_vars_disjoint_dom ρ c v hvy
termination_by φ => sizeOf φ

/-- Overlay two partial variable assignments `ρ₁` followed by `ρ₂` (`ρ₁` takes precedence). -/
def composePartial {n : Nat} (ρ₁ ρ₂ : PartialAssign n) : PartialAssign n :=
  fun v => match ρ₁ v with | some b => some b | none => ρ₂ v

/-- Sequential variable restriction equals restriction by `composePartial ρ₁ ρ₂`. -/
theorem restrictFormula_varAssign_comp {n : Nat} (ρ₁ ρ₂ : PartialAssign n) :
    ∀ {φ : MergedForm n}, IsCanonical φ →
      restrictFormula (varAssignOfPartial ρ₂) (restrictFormula (varAssignOfPartial ρ₁) φ) =
        restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂)) φ
  | .const _, _ => rfl
  | .var v, _ => by
      dsimp only [restrictFormula]
      rw [lookupVar_varAssignOfPartial, lookupVar_varAssignOfPartial]
      dsimp only [composePartial]
      cases h1 : ρ₁ v with
      | some b => simp [restrictFormula]
      | none => simp [restrictFormula, lookupVar_varAssignOfPartial]
  | .neg φ, h => by
      have ih := restrictFormula_varAssign_comp ρ₁ ρ₂ h.2
      dsimp only [restrictFormula]
      cases h1 : restrictFormula (varAssignOfPartial ρ₁) φ with
      | const b =>
          rw [h1] at ih; dsimp only [restrictFormula] at ih
          rw [← ih]; rfl
      | var _ => rw [h1] at ih; exact congrArg mkNeg ih
      | neg _ => rw [h1] at ih; exact congrArg mkNeg ih
      | disj _ => rw [h1] at ih; exact congrArg mkNeg ih
  | .disj cs, h => by
      have hap : ∀ (ρ : PartialAssign n) (ψ : MergedForm n),
          applyDisjWeak (varAssignOfPartial ρ) ψ = ψ := fun ρ ψ => by
        dsimp only [applyDisjWeak]
        cases ψ with
        | disj ds => simp [disjIsWeakened_varAssignOfPartial]
        | const _ => rfl
        | var _ => rfl
        | neg _ => rfl
      rw [restrictFormula_disj, restrictFormula_disj, hap, hap]
      have hnd₁ : ∀ c ∈ cs, IsNonDisj (restrictFormula (varAssignOfPartial ρ₁) c) := fun c hc => by
        refine restrictFormula_isNonDisj _ ?_
        have ha := (h.child hc).1
        cases c <;> simp_all [IsAtomicOrNeg, IsNonDisj]
      have hih : ∀ c ∈ cs,
          restrictFormula (varAssignOfPartial ρ₂) (restrictFormula (varAssignOfPartial ρ₁) c) =
            restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂)) c := fun c hc =>
        restrictFormula_varAssign_comp ρ₁ ρ₂ (h.child hc).2
      dsimp only [mkDisjFromList]
      cases hf : flatDisjElems (cs.map (restrictFormula (varAssignOfPartial ρ₁))) with
      | none =>
          have hct : .const true ∈ cs.map (restrictFormula (varAssignOfPartial ρ₁)) :=
            (flatDisjElems_eq_none_iff _).mp hf
          obtain ⟨c, hc, hceq⟩ := List.mem_map.mp hct
          have hct12 : .const true ∈ cs.map (restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂))) :=
            List.mem_map.mpr ⟨c, hc, by rw [← hih c hc, hceq]; rfl⟩
          rw [(flatDisjElems_eq_none_iff _).mpr hct12]; rfl
      | some flat =>
          dsimp only
          have hnt₁ : .const true ∉ cs.map (restrictFormula (varAssignOfPartial ρ₁)) := fun hm => by
            have := (flatDisjElems_eq_none_iff _).mpr hm; rw [hf] at this; cases this
          have hflat_iff : ∀ z, z ∈ flat ↔ ∃ c ∈ cs, z = restrictFormula (varAssignOfPartial ρ₁) c ∧
              z ≠ .const false := by
            intro z
            rw [flatDisjElems_mem_iff hf]
            constructor
            · rintro ⟨y, hy, hzy⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
              have hynd := hnd₁ c hc
              cases hr : restrictFormula (varAssignOfPartial ρ₁) c with
              | const b =>
                  rw [hr] at hzy
                  cases b
                  · simp [disjElems] at hzy
                  · exact False.elim (hnt₁ (List.mem_map.mpr ⟨c, hc, hr⟩))
              | var _ => rw [hr] at hzy; simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hr.symm, by intro h; cases h⟩
              | neg _ => rw [hr] at hzy; simp [disjElems] at hzy; subst hzy; exact ⟨c, hc, hr.symm, by intro h; cases h⟩
              | disj _ => rw [hr] at hynd; exact False.elim hynd
            · rintro ⟨c, hc, rfl, hne⟩
              refine ⟨restrictFormula (varAssignOfPartial ρ₁) c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
              have hynd := hnd₁ c hc
              cases hr : restrictFormula (varAssignOfPartial ρ₁) c with
              | const b =>
                  rw [hr] at hne
                  cases b
                  · exact False.elim (hne rfl)
                  · exact False.elim (hnt₁ (List.mem_map.mpr ⟨c, hc, hr⟩))
              | var _ => simp [disjElems]
              | neg _ => simp [disjElems]
              | disj _ => rw [hr] at hynd; exact False.elim hynd
          have hmk_eq_flat : ∀ (ws : List (MergedForm n)),
              (∀ z, z ∈ ws ↔ z ∈ flat) →
              mkDisjFromList (ws.map (restrictFormula (varAssignOfPartial ρ₂))) =
                mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂)))) := by
            intro ws hws
            refine mkDisjFromList_eq_of_iff ?_ ?_
            · simp only [List.mem_map]
              constructor
              · rintro ⟨z, hz, heq⟩
                obtain ⟨c, hc, rfl, _⟩ := (hflat_iff z).mp ((hws z).mp hz)
                exact ⟨c, hc, (hih c hc).symm.trans heq⟩
              · rintro ⟨c, hc, heq⟩
                have hne : restrictFormula (varAssignOfPartial ρ₁) c ≠ .const false := fun hf0 => by
                  rw [← hih c hc, hf0] at heq; cases heq
                exact ⟨restrictFormula (varAssignOfPartial ρ₁) c,
                  (hws _).mpr ((hflat_iff _).mpr ⟨c, hc, rfl, hne⟩), (hih c hc).trans heq⟩
            · intro _ z
              simp only [List.mem_map]
              constructor
              · rintro ⟨_, ⟨w, hw, rfl⟩, hz⟩
                obtain ⟨c, hc, rfl, _⟩ := (hflat_iff w).mp ((hws w).mp hw)
                exact ⟨_, ⟨c, hc, rfl⟩, by rwa [← hih c hc]⟩
              · rintro ⟨_, ⟨c, hc, rfl⟩, hz⟩
                by_cases hcf : restrictFormula (varAssignOfPartial ρ₁) c = .const false
                · rw [← hih c hc, hcf] at hz; simp [restrictFormula, disjElems] at hz
                · exact ⟨_, ⟨restrictFormula (varAssignOfPartial ρ₁) c,
                    (hws _).mpr ((hflat_iff _).mpr ⟨c, hc, rfl, hcf⟩), rfl⟩, by rwa [hih c hc]⟩
          cases hs : sortDedup flat with
          | nil =>
              have hws : ∀ z, z ∈ ([] : List (MergedForm n)) ↔ z ∈ flat := fun z => by
                rw [← mem_sortDedup_iff flat z, hs]
              have h1 := hmk_eq_flat [] hws
              change restrictFormula (varAssignOfPartial ρ₂) (.const false) =
                mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂))))
              rw [← h1]; rfl
          | cons a rest =>
              cases rest with
              | nil =>
                  have hws : ∀ z, z ∈ [a] ↔ z ∈ flat := fun z => by
                    rw [← mem_sortDedup_iff flat z, hs]
                  have ha_can : IsCanonical a := by
                    obtain ⟨c, hc, rfl, _⟩ := (hflat_iff a).mp ((hws a).mp List.mem_cons_self)
                    exact restrictFormula_isCanonical _ (h.child hc).2
                  have h1 := hmk_eq_flat [a] hws
                  rw [List.map_singleton, mkDisjFromList_singleton (restrictFormula_isCanonical _ ha_can)] at h1
                  change restrictFormula (varAssignOfPartial ρ₂) a =
                    mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂))))
                  exact h1
              | cons a₂ rest₂ =>
                  have hws : ∀ z, z ∈ a :: a₂ :: rest₂ ↔ z ∈ flat := fun z => by
                    rw [← mem_sortDedup_iff flat z, hs]
                  change restrictFormula (varAssignOfPartial ρ₂) (.disj (a :: a₂ :: rest₂)) =
                    mkDisjFromList (cs.map (restrictFormula (varAssignOfPartial (composePartial ρ₁ ρ₂))))
                  rw [restrictFormula_disj, hap]
                  exact hmk_eq_flat (a :: a₂ :: rest₂) hws
termination_by φ => sizeOf φ


end PNP.GT24FormulaAssignmentsCore
