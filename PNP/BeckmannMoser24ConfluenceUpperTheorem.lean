/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannMoser24DisjointParAndGACore

/-!
# Beckmann–Moser (2024): Polynomial Confluence and Product-Size Church–Rosser Upper Bounds

This module formalizes the orthogonal confluence and Church–Rosser upper bounds of Arnold Beckmann
and Georg Moser, *"On Complexity of Confluence and Church-Rosser Proofs"*, *MFCS 2024*, LIPIcs
Vol. 306, Art. 21, pp. 21:1–21:16 (`doi:10.4230/LIPIcs.MFCS.2024.21`), Sections 4 and 6:

- Full `(j + 1) × (i + 1)` orthogonal tiling grids and full-rectangle Proposition 11.
- **Lemma 13:** Injectivity of the `(vertGA, horizGA)` ancestor pair on all tree positions
  (including variables and vertically created symbols).
- **Lemma 14:** Redex-count bounds `|H_{j,ν}| ≤ |t'|` and `|V_{μ,i}| ≤ |t|`.
- **Corollary 15:** Join term-size bound `|t''| ≤ |t| · |t'|`.
- **Corollary 16:** Subtraction-free join-length bound `2 · L ≤ ‖D‖²` (and `4 · L ≤ ‖D‖²`).
- **Shrinking-First Sequentialization:** Every disjoint parallel step `s ⇒ t` sequentializes into
  `d.redexes.length` one-step rewrites with intermediate term sizes bounded by `max |s| |t|`,
  paired with an explicit growing-first counterexample (`9 → 12 → 7`, `12 > max 9 7`).
- **Theorem 17 & Corollary 18:** `(L + 1) · M ≤ ‖D‖⁴` and `‖D'‖ ≤ ‖D‖⁴` (`Conf_R(n) ≤ n⁴`).
- **Theorem 22:** Every orthogonal conversion `a₀ ↔ ⋯ ↔ aₖ` joins at a common reduct `b` with
  `|b| ≤ ∏ |aᵢ|`.
-/

namespace PNP.BeckmannMoser24ConfluenceUpperTheorem

open PNP.Huet80AbstractRewritingCore
open PNP.Huet80TermUnificationCriticalPairCore
open PNP.Huet80KnuthBendixConfluenceTheorem
open PNP.BeckmannMoser24DisjointParAndGACore

/-! ## Section 1: Position Cardinality and Injection Counting -/

private theorem positionsList_length_eq_sizeList {F V : Type} (idx : Nat) (args : List (Term F V))
    (ih : ∀ t ∈ args, t.positions.length = t.size) : (Term.positionsList idx args).length = Term.sizeList args := by
  induction args generalizing idx with
  | nil => simp [Term.positionsList, Term.sizeList]
  | cons a as ihl =>
    simp only [Term.positionsList, List.length_append, List.length_map, Term.sizeList]
    rw [ih a (by simp), ihl (idx + 1) (fun t ht => ih t (by simp [ht]))]

/-- The number of valid positions of `t` equals its syntactic size `t.size`. -/
theorem positions_length_eq_size {F V : Type} (t : Term F V) : t.positions.length = t.size := by
  induction t using Term.ind with | hvar _ => simp [Term.positions, Term.size] | happ _ args ih =>
    simp only [Term.positions, List.length_cons, Term.size]; rw [positionsList_length_eq_sizeList 0 args ih]; omega

private theorem positionsList_nodup {F V : Type} (idx : Nat) (args : List (Term F V))
    (ih : ∀ t ∈ args, t.positions.Nodup) : (Term.positionsList idx args).Nodup := by
  induction args generalizing idx with | nil => simp [Term.positionsList] | cons a as ihl =>
    simp only [Term.positionsList, List.nodup_append]
    refine ⟨(ih a (by simp)).map (fun _ _ h => (List.cons.inj h).2),
      ihl (idx + 1) (fun t ht => ih t (by simp [ht])), fun p hp q hq hpq => ?_⟩
    subst hpq; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
    rcases Term.mem_positionsList_iff.mp hq with ⟨i, _, _, hcons, _, _⟩; have := (List.cons.inj hcons).1; omega

/-- Every term's position enumeration `t.positions` is duplicate-free (`Nodup`). -/
theorem positions_nodup {F V : Type} (t : Term F V) : t.positions.Nodup := by
  induction t using Term.ind with | hvar _ => simp [Term.positions] | happ _ args ih =>
    simp only [Term.positions, List.nodup_cons]
    refine ⟨fun hnil => ?_, positionsList_nodup 0 args ih⟩
    rcases Term.mem_positionsList_iff.mp hnil with ⟨_, _, _, hc, _, _⟩; cases hc

/-- Injection counting on duplicate-free lists: if `f` maps `l₁` injectively into `l₂`,
then `l₁.length ≤ l₂.length`. -/
theorem list_length_le_of_inj {α β : Type} [DecidableEq β] {l₁ : List α} {l₂ : List β}
    (f : α → β) (hnd : l₁.Nodup) (hmem : ∀ a ∈ l₁, f a ∈ l₂)
    (hinj : ∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → a = b) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with | nil => exact Nat.zero_le _ | cons a as ih =>
    simp only [List.nodup_cons] at hnd; have hfa : f a ∈ l₂ := hmem a (by simp)
    have hsub := ih (l₂ := l₂.erase (f a)) hnd.2
      (fun b hb => (List.mem_erase_of_ne (fun h => hnd.1 (hinj b (by simp [hb]) a (by simp) h ▸ hb))).mpr
        (hmem b (by simp [hb])))
      (fun x hx y hy hxy => hinj x (by simp [hx]) y (by simp [hy]) hxy)
    have hlen : (l₂.erase (f a)).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hfa]; have := List.length_pos_of_mem hfa; omega
    simp only [List.length_cons]; omega

/-- Product-injection counting: if `(f, g)` maps `l₁` injectively into `l₂ × l₃`,
then `l₁.length ≤ l₂.length * l₃.length`. -/
theorem list_length_le_mul_of_pair_inj {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {l₁ : List α} {l₂ : List β} {l₃ : List γ} (f : α → β) (g : α → γ)
    (hnd : l₁.Nodup) (hf : ∀ a ∈ l₁, f a ∈ l₂) (hg : ∀ a ∈ l₁, g a ∈ l₃)
    (hinj : ∀ a ∈ l₁, ∀ b ∈ l₁, f a = f b → g a = g b → a = b) : l₁.length ≤ l₂.length * l₃.length := by
  have hlen : ∀ (xs : List β), (xs.flatMap (fun b => l₃.map (fun c => (b, c)))).length = xs.length * l₃.length := by
    intro xs; induction xs with | nil => simp | cons _ bs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [← hlen l₂]
  exact list_length_le_of_inj (fun a => (f a, g a)) hnd
    (fun a ha => List.mem_flatMap.mpr ⟨f a, hf a ha, List.mem_map.mpr ⟨g a, hg a ha, rfl⟩⟩)
    (fun a ha b hb h => hinj a ha b hb (congrArg Prod.fst h) (congrArg Prod.snd h))

/-! ## Section 2: Concrete Derivations, Peaks, Joins, and Equational Proofs -/

private theorem replaceAtList_append_cons {F V : Type} (pre post : List (Term F V)) (s u : Term F V) :
    Term.replaceAtList (pre ++ s :: post) pre.length [] u = pre ++ u :: post := by
  induction pre with | nil => simp [Term.replaceAtList] | cons _ _ ih => simp [Term.replaceAtList, ih]

section Derivations
variable {F V : Type} [DecidableEq V] {R : TRS F V}

/-- A concrete sequential rewrite derivation `s = s₀ →_R s₁ →_R ⋯ →_R sₖ = t`. -/
inductive SeqDeriv (R : TRS F V) : Term F V → Term F V → Type where
  -- Zero-step derivation `s →⁰ s`.
  | refl (s : Term F V) : SeqDeriv R s s
  -- Prepending a one-step rewrite `s →_R u` to `u →*_R t`.
  | cons {s u t : Term F V} (h : TRSStep R s u) (rest : SeqDeriv R u t) : SeqDeriv R s t

/-- Cast the endpoints of a `SeqDeriv` along equalities. -/
def SeqDeriv.cast {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (d : SeqDeriv R s₁ t₁) : SeqDeriv R s₂ t₂ := hs ▸ ht ▸ d

/-- Number of one-step rewrites in a sequential derivation. -/
def SeqDeriv.steps : {s t : Term F V} → SeqDeriv R s t → Nat
  | _, _, .refl _ => 0
  | _, _, .cons _ rest => rest.steps + 1

/-- Total syntactic proof size `‖D‖ = ∑ᵢ |sᵢ|` summing all terms in `D` (including endpoints). -/
def SeqDeriv.size : {s t : Term F V} → SeqDeriv R s t → Nat
  | _, _, .refl s => s.size
  | s, _, .cons _ rest => s.size + rest.size

/-- Sum of syntactic sizes of all terms in `D` strictly after its starting term `s`. -/
def SeqDeriv.tailSize : {s t : Term F V} → SeqDeriv R s t → Nat
  | _, _, .refl _ => 0
  | _, _, .cons _ rest => rest.size

/-- Sum of syntactic sizes of all terms in `D` strictly before its ending term `t`. -/
def SeqDeriv.initSize : {s t : Term F V} → SeqDeriv R s t → Nat
  | _, _, .refl _ => 0
  | s, _, .cons _ rest => s.size + rest.initSize

/-- Maximum syntactic size of any term appearing in `D`. -/
def SeqDeriv.maxTermSize : {s t : Term F V} → SeqDeriv R s t → Nat
  | _, _, .refl s => s.size
  | s, _, .cons _ rest => max s.size rest.maxTermSize

/-- Concatenation of sequential derivations `s →* u` and `u →* t`. -/
def SeqDeriv.append : {s u t : Term F V} → SeqDeriv R s u → SeqDeriv R u t → SeqDeriv R s t
  | _, _, _, .refl _, d₂ => d₂
  | _, _, _, .cons h rest, d₂ => .cons h (rest.append d₂)

/-- Embed a concrete `SeqDeriv` into `RedStar (TRSStep R)`. -/
theorem SeqDeriv.toRedStar : {s t : Term F V} → SeqDeriv R s t → RedStar (TRSStep R) s t
  | _, _, .refl s => RedStar.refl s
  | _, _, .cons h rest => RedStar.head h rest.toRedStar

/-- Casting preserves `SeqDeriv.steps`. -/
@[simp] theorem SeqDeriv.steps_cast {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (d : SeqDeriv R s₁ t₁) : (d.cast hs ht).steps = d.steps := by subst hs; subst ht; rfl

/-- Casting preserves `SeqDeriv.maxTermSize`. -/
@[simp] theorem SeqDeriv.maxTermSize_cast {s₁ s₂ t₁ t₂ : Term F V} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (d : SeqDeriv R s₁ t₁) : (d.cast hs ht).maxTermSize = d.maxTermSize := by subst hs; subst ht; rfl

/-- `d.size = s.size + d.tailSize`. -/
theorem SeqDeriv.size_eq_start_add_tailSize : ∀ {s t : Term F V} (d : SeqDeriv R s t), d.size = s.size + d.tailSize
  | _, _, .refl _ => by simp [SeqDeriv.size, SeqDeriv.tailSize]
  | _, _, .cons _ _ => rfl

/-- Step count is additive under `SeqDeriv.append`. -/
@[simp] theorem SeqDeriv.steps_append :
    ∀ {s u t : Term F V} (d₁ : SeqDeriv R s u) (d₂ : SeqDeriv R u t), (d₁.append d₂).steps = d₁.steps + d₂.steps
  | _, _, _, .refl _, _ => by simp [SeqDeriv.append, SeqDeriv.steps]
  | _, _, _, .cons _ rest, d₂ => by simp only [SeqDeriv.append, SeqDeriv.steps, rest.steps_append d₂]; omega

/-- Maximum term size under `SeqDeriv.append` is the maximum of the two halves. -/
@[simp] theorem SeqDeriv.maxTermSize_append :
    ∀ {s u t : Term F V} (d₁ : SeqDeriv R s u) (d₂ : SeqDeriv R u t),
      (d₁.append d₂).maxTermSize = max d₁.maxTermSize d₂.maxTermSize
  | _, _, _, .refl s, d₂ => by
    have hle : s.size ≤ d₂.maxTermSize := by
      cases d₂ with | refl _ => exact Nat.le_refl _ | cons _ _ => exact Nat.le_max_left _ _
    simp [SeqDeriv.append, SeqDeriv.maxTermSize, Nat.max_eq_right hle]
  | _, _, _, .cons _ rest, d₂ => by
    simp [SeqDeriv.append, SeqDeriv.maxTermSize, rest.maxTermSize_append d₂, Nat.max_assoc]

/-- `d.size ≤ (d.steps + 1) * d.maxTermSize`. -/
theorem SeqDeriv.size_le_steps_succ_mul_max :
    ∀ {s t : Term F V} (d : SeqDeriv R s t), d.size ≤ (d.steps + 1) * d.maxTermSize
  | _, _, .refl _ => by simp [SeqDeriv.size, SeqDeriv.steps, SeqDeriv.maxTermSize]
  | s, _, .cons _ rest => by
    simp only [SeqDeriv.size, SeqDeriv.steps, SeqDeriv.maxTermSize]
    have h1 := rest.size_le_steps_succ_mul_max
    have h2 := Nat.mul_le_mul_left (rest.steps + 1) (Nat.le_max_right s.size rest.maxTermSize)
    have h3 := Nat.le_max_left s.size rest.maxTermSize
    have h4 : (rest.steps + 1 + 1) * max s.size rest.maxTermSize =
        (rest.steps + 1) * max s.size rest.maxTermSize + max s.size rest.maxTermSize := Nat.succ_mul _ _; omega

/-- `d.initSize ≤ d.steps * d.maxTermSize`. -/
theorem SeqDeriv.initSize_le_steps_mul_max :
    ∀ {s t : Term F V} (d : SeqDeriv R s t), d.initSize ≤ d.steps * d.maxTermSize
  | _, _, .refl _ => by simp [SeqDeriv.initSize, SeqDeriv.steps]
  | s, _, .cons _ rest => by
    simp only [SeqDeriv.initSize, SeqDeriv.steps, SeqDeriv.maxTermSize]
    have h1 := rest.initSize_le_steps_mul_max
    have h2 := Nat.mul_le_mul_left rest.steps (Nat.le_max_right s.size rest.maxTermSize)
    have h3 := Nat.le_max_left s.size rest.maxTermSize
    have h4 : (rest.steps + 1) * max s.size rest.maxTermSize =
        rest.steps * max s.size rest.maxTermSize + max s.size rest.maxTermSize := Nat.succ_mul _ _; omega

/-- `d.steps ≤ d.tailSize` (every step appends a term of size at least `1`). -/
theorem SeqDeriv.steps_le_tailSize : ∀ {s t : Term F V} (d : SeqDeriv R s t), d.steps ≤ d.tailSize
  | _, _, .refl _ => Nat.le_refl 0
  | _, _, .cons (u := u) _ rest => by
    simp only [SeqDeriv.steps, SeqDeriv.tailSize]
    have h1 := rest.steps_le_tailSize; have h2 := u.size_pos; rw [rest.size_eq_start_add_tailSize]; omega

/-- For any non-empty derivation (`d.steps ≥ 1`), `d.steps - 1 + t.size ≤ d.tailSize`. -/
theorem SeqDeriv.steps_pred_add_end_le_tailSize :
    ∀ {s t : Term F V} (d : SeqDeriv R s t), 1 ≤ d.steps → d.steps - 1 + t.size ≤ d.tailSize
  | _, _, .refl _, h => by simp [SeqDeriv.steps] at h
  | _, _, .cons (u := u) _ rest, _ => by cases rest with
    | refl _ => simp [SeqDeriv.steps, SeqDeriv.tailSize, SeqDeriv.size]
    | cons h' rest' =>
      have ih := (SeqDeriv.cons h' rest').steps_pred_add_end_le_tailSize (by simp [SeqDeriv.steps])
      simp only [SeqDeriv.steps, SeqDeriv.tailSize, SeqDeriv.size] at ih ⊢; have := u.size_pos; omega

/-- Every term size in `d` is at most `d.size`. -/
theorem SeqDeriv.maxTermSize_le_size : ∀ {s t : Term F V} (d : SeqDeriv R s t), d.maxTermSize ≤ d.size
  | _, _, .refl _ => Nat.le_refl _
  | _, _, .cons _ rest => by simp only [SeqDeriv.maxTermSize, SeqDeriv.size]; have := rest.maxTermSize_le_size; omega

/-- Ending term size is at most `d.maxTermSize`. -/
theorem SeqDeriv.end_size_le_max : ∀ {s t : Term F V} (d : SeqDeriv R s t), t.size ≤ d.maxTermSize
  | _, _, .refl _ => Nat.le_refl _
  | _, _, .cons _ rest => Nat.le_trans rest.end_size_le_max (Nat.le_max_right _ _)

/-- If a sequential derivation has `0` steps, its endpoints coincide. -/
theorem SeqDeriv.eq_of_steps_zero : ∀ {s t : Term F V} (d : SeqDeriv R s t), d.steps = 0 → s = t
  | _, _, .refl _, _ => rfl
  | _, _, .cons _ _, h => by simp [SeqDeriv.steps] at h

/-- Extract the `k`-th term (`0 ≤ k ≤ d.steps`) along `d : SeqDeriv R s t`. -/
def SeqDeriv.nth : {s t : Term F V} → (d : SeqDeriv R s t) → (k : Nat) → k ≤ d.steps → Term F V
  | s, _, .refl _, _, _ => s
  | s, _, .cons _ _, 0, _ => s
  | _, _, .cons _ rest, k + 1, hk => rest.nth k (Nat.le_of_succ_le_succ hk)

/-- The initial term `d.nth 0` equals the starting term `s`. -/
theorem SeqDeriv.nth_zero : ∀ {s t : Term F V} (d : SeqDeriv R s t), d.nth 0 (Nat.zero_le _) = s
  | _, _, .refl _ => rfl | _, _, .cons _ _ => rfl

/-- The final term `d.nth d.steps` equals the target `t`. -/
theorem SeqDeriv.nth_last : ∀ {s t : Term F V} (d : SeqDeriv R s t), d.nth d.steps (Nat.le_refl _) = t
  | _, _, .refl _ => rfl | _, _, .cons _ rest => rest.nth_last

/-- Every `k`-th term along `d` has size at most `d.maxTermSize`. -/
theorem SeqDeriv.nth_size_le_max :
    ∀ {s t : Term F V} (d : SeqDeriv R s t) (k : Nat) (hk : k ≤ d.steps), (d.nth k hk).size ≤ d.maxTermSize
  | _, _, .refl _, _, _ => Nat.le_refl _
  | _, _, .cons _ _, 0, _ => Nat.le_max_left _ _
  | _, _, .cons _ rest, k + 1, hk =>
    Nat.le_trans (rest.nth_size_le_max k (Nat.le_of_succ_le_succ hk)) (Nat.le_max_right _ _)

/-- Extract the `k`-th rewrite step `d.nth k →_R d.nth (k + 1)` (`k < d.steps`). -/
theorem SeqDeriv.nthStep :
    ∀ {s t : Term F V} (d : SeqDeriv R s t) (k : Nat) (hk : k < d.steps),
      TRSStep R (d.nth k (Nat.le_of_lt hk)) (d.nth (k + 1) hk)
  | _, _, .refl _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _, _, .cons h rest, 0, _ => by cases rest <;> exact h
  | _, _, .cons _ rest, k + 1, hk => rest.nthStep k (Nat.lt_of_succ_lt_succ hk)

/-- Lift a `SeqDeriv R s t` into a single argument slot of `Term.app f (pre ++ · :: post)`. -/
def SeqDeriv.mapAppChild (f : F) (pre post : List (Term F V)) :
    {s t : Term F V} → SeqDeriv R s t → SeqDeriv R (.app f (pre ++ s :: post)) (.app f (pre ++ t :: post))
  | _, _, .refl _ => .refl _
  | s, _, .cons (u := u) h rest =>
    have hat : (Term.app f (pre ++ s :: post)).atPos [pre.length] = some s := by simp [Term.atPos]
    have hrep : (Term.app f (pre ++ s :: post)).replaceAt [pre.length] u = Term.app f (pre ++ u :: post) := by
      simp only [Term.replaceAt_app_cons, replaceAtList_append_cons]
    .cons (hrep ▸ trsStep_context hat h) (rest.mapAppChild f pre post)

/-- Lifting into an application slot preserves step count. -/
@[simp] theorem SeqDeriv.steps_mapAppChild (f : F) (pre post : List (Term F V)) :
    ∀ {s t : Term F V} (d : SeqDeriv R s t), (d.mapAppChild f pre post).steps = d.steps
  | _, _, .refl _ => rfl
  | _, _, .cons _ rest => by simp [SeqDeriv.mapAppChild, SeqDeriv.steps, rest.steps_mapAppChild]

/-- Maximum term size of a child-lifted derivation adds the constant context overhead. -/
theorem SeqDeriv.maxTermSize_mapAppChild (f : F) (pre post : List (Term F V)) :
    ∀ {s t : Term F V} (d : SeqDeriv R s t),
      (d.mapAppChild f pre post).maxTermSize = 1 + Term.sizeList pre + Term.sizeList post + d.maxTermSize
  | _, _, .refl _ => by
    simp only [SeqDeriv.mapAppChild, SeqDeriv.maxTermSize, Term.size, Term.sizeList_append, Term.sizeList]; omega
  | _, _, .cons _ rest => by
    simp only [SeqDeriv.mapAppChild, SeqDeriv.maxTermSize, Term.size, Term.sizeList_append, Term.sizeList,
      rest.maxTermSize_mapAppChild]; omega

/-- A concrete divergence peak `t ←*_R apex →*_R t'`. -/
structure Peak (R : TRS F V) (t t' : Term F V) where
  -- Common ancestor (apex) of the peak.
  apex : Term F V
  -- Left branch `apex →^i t`.
  left : SeqDeriv R apex t
  -- Right branch `apex →^j t'`.
  right : SeqDeriv R apex t'

/-- Total proof size `‖P‖` of a peak `t ←* apex →* t'` (counting `apex` once, subtraction-free). -/
def Peak.size {t t' : Term F V} (P : Peak R t t') : Nat := P.left.size + P.right.tailSize

/-- Peak size is symmetric in the left and right branches. -/
theorem Peak.size_symm {t t' : Term F V} (P : Peak R t t') : P.size = P.right.size + P.left.tailSize := by
  simp only [Peak.size, P.left.size_eq_start_add_tailSize, P.right.size_eq_start_add_tailSize]; omega

/-- A concrete joining valley `t →*_R join ←*_R t'`. -/
structure JoinDeriv (R : TRS F V) (t t' : Term F V) where
  -- Common reduct closing the peak.
  join : Term F V
  -- Left joining branch `t →* join`.
  left : SeqDeriv R t join
  -- Right joining branch `t' →* join`.
  right : SeqDeriv R t' join

/-- Total number of rewrite steps in a joining valley `J`. -/
def JoinDeriv.steps {t t' : Term F V} (J : JoinDeriv R t t') : Nat := J.left.steps + J.right.steps

/-- Total proof size `‖J‖` of a joining valley (counting `join` once, subtraction-free). -/
def JoinDeriv.size {t t' : Term F V} (J : JoinDeriv R t t') : Nat := J.left.size + J.right.initSize

/-- Maximum term size appearing anywhere in a joining valley `J`. -/
def JoinDeriv.maxTermSize {t t' : Term F V} (J : JoinDeriv R t t') : Nat :=
  max J.left.maxTermSize J.right.maxTermSize

/-- Valley size satisfies `‖J‖ ≤ (J.steps + 1) · J.maxTermSize`. -/
theorem JoinDeriv.size_le_steps_succ_mul_max {t t' : Term F V} (J : JoinDeriv R t t') :
    J.size ≤ (J.steps + 1) * J.maxTermSize := by
  simp only [JoinDeriv.size, JoinDeriv.steps, JoinDeriv.maxTermSize]
  have h1 := J.left.size_le_steps_succ_mul_max; have h2 := J.right.initSize_le_steps_mul_max
  have h3 := Nat.mul_le_mul_left (J.left.steps + 1) (Nat.le_max_left J.left.maxTermSize J.right.maxTermSize)
  have h4 := Nat.mul_le_mul_left J.right.steps (Nat.le_max_right J.left.maxTermSize J.right.maxTermSize)
  have h5 : (J.left.steps + J.right.steps + 1) * max J.left.maxTermSize J.right.maxTermSize =
      (J.left.steps + 1) * max J.left.maxTermSize J.right.maxTermSize +
      J.right.steps * max J.left.maxTermSize J.right.maxTermSize := by rw [← Nat.add_mul]; congr 1; omega
  omega

/-- Concrete equational derivation `a₀ ↔_R a₁ ↔_R ⋯ ↔_R aₖ`. -/
inductive EqDeriv (R : TRS F V) : Term F V → Term F V → Type where
  -- Zero-step equational proof `s ↔⁰ s`.
  | refl (s : Term F V) : EqDeriv R s s
  -- Forward step `s →_R u` followed by `u ↔*_R t`.
  | fwd {s u t : Term F V} (h : TRSStep R s u) (rest : EqDeriv R u t) : EqDeriv R s t
  -- Backward step `s ←_R u` followed by `u ↔*_R t`.
  | bwd {s u t : Term F V} (h : TRSStep R u s) (rest : EqDeriv R u t) : EqDeriv R s t

/-- Additive proof size `‖D‖ = ∑ᵢ |aᵢ|` of an equational derivation. -/
def EqDeriv.size : {a b : Term F V} → EqDeriv R a b → Nat
  | _, _, .refl a => a.size | a, _, .fwd _ rest => a.size + rest.size | a, _, .bwd _ rest => a.size + rest.size

/-- Product of all term sizes `∏ᵢ |aᵢ|` along an equational derivation (Theorem 22). -/
def EqDeriv.prodSize : {a b : Term F V} → EqDeriv R a b → Nat
  | _, _, .refl a => a.size
  | a, _, .fwd _ rest => a.size * rest.prodSize
  | a, _, .bwd _ rest => a.size * rest.prodSize

/-- Embed a concrete `EqDeriv` into `Conv (TRSStep R)`. -/
theorem EqDeriv.toConv : {a b : Term F V} → EqDeriv R a b → Conv (TRSStep R) a b
  | _, _, .refl a => RedStar.refl a
  | _, _, .fwd h rest => RedStar.head (Or.inl h) rest.toConv
  | _, _, .bwd h rest => RedStar.head (Or.inr h) rest.toConv

end Derivations

/-! ## Section 3: Full `(j + 1) × (i + 1)` Orthogonal Tiling Grid & Proposition 11 -/

section Grid
variable {F V : Type} [DecidableEq V] {R : TRS F V}

/-- A horizontal chain of `i` disjoint parallel steps `terms 0 ⇒ terms 1 ⇒ ⋯ ⇒ terms i`. -/
structure HChain (R : TRS F V) (i : Nat) where
  -- Term at column `ν ≤ i`.
  terms : (ν : Nat) → ν ≤ i → Term F V
  -- Disjoint parallel step from column `ν` to `ν + 1` (`ν < i`).
  steps : (ν : Nat) → (hν : ν < i) → DisjointParStep R (terms ν (Nat.le_of_lt hν)) (terms (ν + 1) hν)

/-- Convert a sequential derivation `d : SeqDeriv R s t` into a singleton-redex `HChain R d.steps`. -/
noncomputable def HChain.ofSeqDeriv {s t : Term F V} (d : SeqDeriv R s t) : HChain R d.steps where
  terms ν hν := d.nth ν hν
  steps ν hν := Classical.choose (exists_disjointParStep_of_trsStep (d.nthStep ν hν))

/-- Every step in `HChain.ofSeqDeriv d` contracts exactly `1` redex. -/
theorem HChain.ofSeqDeriv_redexes_length {s t : Term F V} (d : SeqDeriv R s t) (ν : Nat) (hν : ν < d.steps) :
    ((HChain.ofSeqDeriv d).steps ν hν).redexes.length = 1 :=
  Classical.choose_spec (exists_disjointParStep_of_trsStep (d.nthStep ν hν))

/-- Advance column `ν` of `row` down by one vertical step starting from `v0` at column `0`. -/
def advanceCell (horth : IsOrthogonal R) {i : Nat} (row : HChain R i) {next0 : Term F V}
    (v0 : DisjointParStep R (row.terms 0 (Nat.zero_le i)) next0) :
    (ν : Nat) → (hν : ν ≤ i) → Σ w : Term F V, DisjointParStep R (row.terms ν hν) w
  | 0, _ => ⟨next0, v0⟩
  | k + 1, hk =>
    let sq := diamondSquare horth (row.steps k hk) (advanceCell horth row v0 k (Nat.le_of_lt hk)).2
    ⟨sq.join, sq.vertRes⟩

/-- Advance an entire `HChain R i` down by one vertical step `v0` at column `0`. -/
def advanceRow (horth : IsOrthogonal R) {i : Nat} (row : HChain R i) {next0 : Term F V}
    (v0 : DisjointParStep R (row.terms 0 (Nat.zero_le i)) next0) : HChain R i where
  terms ν hν := (advanceCell horth row v0 ν hν).1
  steps ν hν :=
    (diamondSquare horth (row.steps ν hν) (advanceCell horth row v0 ν (Nat.le_of_lt hν)).2).horizRes

/-- Row `μ ≤ j` of the orthogonal tiling grid generated by a peak `P : Peak R t t'`. -/
noncomputable def gridRow (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    (μ : Nat) → (hμ : μ ≤ P.right.steps) →
    Σ' row : HChain R P.left.steps, row.terms 0 (Nat.zero_le _) = P.right.nth μ hμ
  | 0, _ => ⟨HChain.ofSeqDeriv P.left, P.left.nth_zero.trans P.right.nth_zero.symm⟩
  | k + 1, hk =>
    let prev := gridRow horth P k (Nat.le_of_lt hk)
    let v0 := ((HChain.ofSeqDeriv P.right).steps k hk).cast prev.2.symm rfl
    ⟨advanceRow horth prev.1 v0, rfl⟩

/-- Grid term `t_{μ,ν}` at row `μ ≤ P.right.steps` and column `ν ≤ P.left.steps`. -/
noncomputable def gridTerm (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν ≤ P.left.steps) : Term F V :=
  (gridRow horth P μ hμ).1.terms ν hν

/-- Horizontal disjoint parallel step `H_{μ,ν} : t_{μ,ν} ⇒ t_{μ,ν+1}`. -/
noncomputable def gridHStep (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν < P.left.steps) :
    DisjointParStep R (gridTerm horth P μ hμ ν (Nat.le_of_lt hν)) (gridTerm horth P μ hμ (ν + 1) hν) :=
  (gridRow horth P μ hμ).1.steps ν hν

/-- Vertical disjoint parallel step `V_{μ,ν} : t_{μ,ν} ⇒ t_{μ+1,ν}`. -/
noncomputable def gridVStep (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ < P.right.steps) (ν : Nat) (hν : ν ≤ P.left.steps) :
    DisjointParStep R (gridTerm horth P μ (Nat.le_of_lt hμ) ν hν) (gridTerm horth P (μ + 1) hμ ν hν) :=
  (advanceCell horth (gridRow horth P μ (Nat.le_of_lt hμ)).1
    (((HChain.ofSeqDeriv P.right).steps μ hμ).cast (gridRow horth P μ (Nat.le_of_lt hμ)).2.symm rfl) ν hν).2

/-- Top-row horizontal steps `H_{0,ν}` contract exactly one redex. -/
theorem gridHStep_top_redexes_len (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (ν : Nat) (hν : ν < P.left.steps) : (gridHStep horth P 0 (Nat.zero_le _) ν hν).redexes.length = 1 :=
  HChain.ofSeqDeriv_redexes_length P.left ν hν

/-- Left-column vertical steps `V_{μ,0}` contract exactly one redex. -/
theorem gridVStep_left_redexes_len (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ < P.right.steps) : (gridVStep horth P μ hμ 0 (Nat.zero_le _)).redexes.length = 1 := by
  have heq : (gridVStep horth P μ hμ 0 (Nat.zero_le _)).redexes = ((HChain.ofSeqDeriv P.right).steps μ hμ).redexes :=
    DisjointParStep.redexes_cast (gridRow horth P μ (Nat.le_of_lt hμ)).2.symm rfl _
  rw [heq]; exact HChain.ofSeqDeriv_redexes_length P.right μ hμ

/-- Left-column grid terms match `P.right.nth μ`. -/
theorem gridTerm_left (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) : gridTerm horth P μ hμ 0 (Nat.zero_le _) = P.right.nth μ hμ :=
  (gridRow horth P μ hμ).2

/-- Horizontal generalised ancestor along row `μ` from column `ν₂` back to `ν₁` (`ν₁ ≤ ν₂`). -/
noncomputable def horizGA (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) (ν₁ : Nat) : (ν₂ : Nat) → (hν₂ : ν₂ ≤ P.left.steps) → Pos → Pos
  | 0, _, p => p
  | k + 1, hk, p =>
    if ν₁ ≤ k then horizGA horth P μ hμ ν₁ k (Nat.le_of_succ_le hk) (stepGA (gridHStep horth P μ hμ k hk) p) else p

/-- Vertical generalised ancestor along column `ν` from row `μ₂` back to `μ₁` (`μ₁ ≤ μ₂`). -/
noncomputable def vertGA (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') (μ₁ : Nat) :
    (μ₂ : Nat) → (hμ₂ : μ₂ ≤ P.right.steps) → (ν : Nat) → (hν : ν ≤ P.left.steps) → Pos → Pos
  | 0, _, _, _, p => p
  | k + 1, hk, ν, hν, p =>
    if μ₁ ≤ k then vertGA horth P μ₁ k (Nat.le_of_succ_le hk) ν hν (stepGA (gridVStep horth P k hk ν hν) p) else p

/-- `horizGA` preserves valid positions. -/
theorem horizGA_mem_positions (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) (ν₁ : Nat) :
    ∀ (ν₂ : Nat) (h12 : ν₁ ≤ ν₂) (hν₂ : ν₂ ≤ P.left.steps) (p : Pos),
      ((gridTerm horth P μ hμ ν₂ hν₂).atPos p).isSome →
      ((gridTerm horth P μ hμ ν₁ (Nat.le_trans h12 hν₂)).atPos (horizGA horth P μ hμ ν₁ ν₂ hν₂ p)).isSome
  | 0, h12, _, _, hp => by have h0 : ν₁ = 0 := by omega
                           subst h0; exact hp
  | k + 1, h12, hk, _, hp => by
    simp only [horizGA]; by_cases hle : ν₁ ≤ k
    · simp only [hle, ↓reduceIte]
      exact horizGA_mem_positions horth P μ hμ ν₁ k hle (Nat.le_of_succ_le hk) _
        (stepGA_mem_positions (gridHStep horth P μ hμ k hk) hp)
    · have hk1 : ν₁ = k + 1 := by omega
      subst hk1; simpa [hle] using hp

/-- `vertGA` preserves valid positions. -/
theorem vertGA_mem_positions (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') (μ₁ : Nat) :
    ∀ (μ₂ : Nat) (h12 : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ P.right.steps) (ν : Nat) (hν : ν ≤ P.left.steps) (p : Pos),
      ((gridTerm horth P μ₂ hμ₂ ν hν).atPos p).isSome →
      ((gridTerm horth P μ₁ (Nat.le_trans h12 hμ₂) ν hν).atPos (vertGA horth P μ₁ μ₂ hμ₂ ν hν p)).isSome
  | 0, h12, _, _, _, _, hp => by have h0 : μ₁ = 0 := by omega
                                 subst h0; exact hp
  | k + 1, h12, hk, ν, hν, _, hp => by
    simp only [vertGA]; by_cases hle : μ₁ ≤ k
    · simp only [hle, ↓reduceIte]
      exact vertGA_mem_positions horth P μ₁ k hle (Nat.le_of_succ_le hk) ν hν _
        (stepGA_mem_positions (gridVStep horth P k hk ν hν) hp)
    · have hk1 : μ₁ = k + 1 := by omega
      subst hk1; simpa [hle] using hp

/-- Single-row path independence of generalised ancestors. -/
theorem grid_ga_strip_comm (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ < P.right.steps) (ν₁ : Nat) :
    ∀ (ν₂ : Nat) (h12 : ν₁ ≤ ν₂) (hν₂ : ν₂ ≤ P.left.steps) (p : Pos),
      ((gridTerm horth P (μ + 1) hμ ν₂ hν₂).atPos p).isSome →
      horizGA horth P μ (Nat.le_of_lt hμ) ν₁ ν₂ hν₂ (stepGA (gridVStep horth P μ hμ ν₂ hν₂) p) =
      stepGA (gridVStep horth P μ hμ ν₁ (Nat.le_trans h12 hν₂)) (horizGA horth P (μ + 1) hμ ν₁ ν₂ hν₂ p)
  | 0, h12, _, _, _ => by have h0 : ν₁ = 0 := by omega
                          subst h0; rfl
  | k + 1, h12, hk, p, hp => by
    simp only [horizGA]; by_cases hle : ν₁ ≤ k
    · simp only [hle, ↓reduceIte]
      have hsq := (diamondSquare horth (gridHStep horth P μ (Nat.le_of_lt hμ) k hk)
        (gridVStep horth P μ hμ k (Nat.le_of_succ_le hk))).ga_comm p hp
      have hih := grid_ga_strip_comm horth P μ hμ ν₁ k hle (Nat.le_of_succ_le hk) _
        (stepGA_mem_positions (gridHStep horth P (μ + 1) hμ k hk) hp)
      exact (congrArg (horizGA horth P μ (Nat.le_of_lt hμ) ν₁ k (Nat.le_of_succ_le hk)) hsq).trans hih
    · have hk1 : ν₁ = k + 1 := by omega
      subst hk1; simp [hle]

/-- **Proposition 11 (Full-Rectangle Form, Beckmann–Moser 2024):** Across any sub-rectangle
`[μ₁..μ₂] × [ν₁..ν₂]` of the orthogonal tiling grid, horizontal-then-vertical and
vertical-then-horizontal generalised ancestors agree on all valid positions (including variables). -/
theorem grid_ga_path_independent (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') (μ₁ : Nat) :
    ∀ (μ₂ : Nat) (hμ12 : μ₁ ≤ μ₂) (hμ₂ : μ₂ ≤ P.right.steps)
      (ν₁ ν₂ : Nat) (hν12 : ν₁ ≤ ν₂) (hν₂ : ν₂ ≤ P.left.steps) (p : Pos),
      ((gridTerm horth P μ₂ hμ₂ ν₂ hν₂).atPos p).isSome →
      horizGA horth P μ₁ (Nat.le_trans hμ12 hμ₂) ν₁ ν₂ hν₂ (vertGA horth P μ₁ μ₂ hμ₂ ν₂ hν₂ p) =
      vertGA horth P μ₁ μ₂ hμ₂ ν₁ (Nat.le_trans hν12 hν₂) (horizGA horth P μ₂ hμ₂ ν₁ ν₂ hν₂ p)
  | 0, hμ12, _, _, _, _, _, _, _ => by have h0 : μ₁ = 0 := by omega
                                       subst h0; rfl
  | k + 1, hμ12, hk, ν₁, ν₂, hν12, hν₂, p, hp => by
    simp only [vertGA]; by_cases hle : μ₁ ≤ k
    · simp only [hle, ↓reduceIte]
      have hih := grid_ga_path_independent horth P μ₁ k hle (Nat.le_of_succ_le hk) ν₁ ν₂ hν12 hν₂ _
        (stepGA_mem_positions (gridVStep horth P k hk ν₂ hν₂) hp)
      have hstrip := grid_ga_strip_comm horth P k hk ν₁ ν₂ hν12 hν₂ p hp
      exact hih.trans (congrArg (vertGA horth P μ₁ k (Nat.le_of_succ_le hk) ν₁ (Nat.le_trans hν12 hν₂)) hstrip)
    · have hk1 : μ₁ = k + 1 := by omega
      subst hk1; simp [hle]

/-! ## Section 4: Lemma 13, Lemma 14, and Corollaries 15–16 -/

private theorem vertGA_ne_of_horiz_collision (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    ∀ (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν < P.left.steps) (r₁ r₂ : Pos),
      ((gridTerm horth P μ hμ (ν + 1) hν).atPos r₁).isSome →
      ((gridTerm horth P μ hμ (ν + 1) hν).atPos r₂).isSome → r₁ ≠ r₂ →
      stepGA (gridHStep horth P μ hμ ν hν) r₁ = stepGA (gridHStep horth P μ hμ ν hν) r₂ →
      vertGA horth P 0 μ hμ (ν + 1) hν r₁ ≠ vertGA horth P 0 μ hμ (ν + 1) hν r₂
  | 0, _, _, _, _, _, _, _, hne, _ => hne
  | k + 1, hk, ν, hν, r₁, r₂, hr₁, hr₂, hne, hcol => by
    let sq := diamondSquare horth (gridHStep horth P k (Nat.le_of_lt hk) ν hν)
      (gridVStep horth P k hk ν (Nat.le_of_lt hν))
    simp only [vertGA, Nat.zero_le, ↓reduceIte]
    exact vertGA_ne_of_horiz_collision horth P k (Nat.le_of_lt hk) ν hν _ _
      (stepGA_mem_positions _ hr₁) (stepGA_mem_positions _ hr₂)
      (sq.horiz_collision_vert_ne r₁ r₂ hr₁ hr₂ hne hcol)
      ((sq.ga_comm r₁ hr₁).trans ((congrArg _ hcol).trans (sq.ga_comm r₂ hr₂).symm))

private theorem exists_horiz_collision (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) :
    ∀ (ν : Nat) (hν : ν ≤ P.left.steps) (p₁ p₂ : Pos),
      p₁ ≠ p₂ → horizGA horth P μ hμ 0 ν hν p₁ = horizGA horth P μ hμ 0 ν hν p₂ →
      ∃ (ν' : Nat) (hν' : ν' < ν),
        let r₁ := horizGA horth P μ hμ (ν' + 1) ν hν p₁; let r₂ := horizGA horth P μ hμ (ν' + 1) ν hν p₂
        r₁ ≠ r₂ ∧ stepGA (gridHStep horth P μ hμ ν' (Nat.lt_of_lt_of_le hν' hν)) r₁ =
          stepGA (gridHStep horth P μ hμ ν' (Nat.lt_of_lt_of_le hν' hν)) r₂
  | 0, _, _, _, hne, hcol => False.elim (hne hcol)
  | k + 1, hk, p₁, p₂, hne, hcol => by
    simp only [horizGA, Nat.zero_le, ↓reduceIte] at hcol
    by_cases hstep : stepGA (gridHStep horth P μ hμ k hk) p₁ = stepGA (gridHStep horth P μ hμ k hk) p₂
    · exact ⟨k, Nat.lt_succ_self k, by simp [horizGA, Nat.not_succ_le_self, hne],
        by simp [horizGA, Nat.not_succ_le_self, hstep]⟩
    · rcases exists_horiz_collision horth P μ hμ k (Nat.le_of_succ_le hk) _ _ hstep hcol with ⟨ν', hν', hne', hcol'⟩
      have hle : ν' + 1 ≤ k := hν'
      refine ⟨ν', Nat.lt_succ_of_lt hν', ?_, ?_⟩ <;> simp only [horizGA, hle, ↓reduceIte]
      · exact hne'
      · exact hcol'

/-- **Lemma 13 (Beckmann–Moser 2024):** In the orthogonal tiling grid of any peak `P`, every valid
position `p` of `t_{μ,ν}` (function symbol or variable alike, whether created horizontally or
vertically) is uniquely determined by its vertical ancestor in the top row `t_{0,ν}` together with
its horizontal ancestor in the left column `t_{μ,0}`. -/
theorem lemma13_ga_pair_injective (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν ≤ P.left.steps) {p₁ p₂ : Pos}
    (hp₁ : ((gridTerm horth P μ hμ ν hν).atPos p₁).isSome)
    (hp₂ : ((gridTerm horth P μ hμ ν hν).atPos p₂).isSome)
    (hvert : vertGA horth P 0 μ hμ ν hν p₁ = vertGA horth P 0 μ hμ ν hν p₂)
    (hhoriz : horizGA horth P μ hμ 0 ν hν p₁ = horizGA horth P μ hμ 0 ν hν p₂) : p₁ = p₂ := by
  by_contra hne
  rcases exists_horiz_collision horth P μ hμ ν hν p₁ p₂ hne hhoriz with ⟨ν', hν', hne', hcol'⟩
  have h12 : ν' + 1 ≤ ν := hν'
  have hr₁ := horizGA_mem_positions horth P μ hμ (ν' + 1) ν h12 hν p₁ hp₁
  have hr₂ := horizGA_mem_positions horth P μ hμ (ν' + 1) ν h12 hν p₂ hp₂
  have hvne := vertGA_ne_of_horiz_collision horth P μ hμ ν' (Nat.lt_of_lt_of_le hν' hν) _ _ hr₁ hr₂ hne' hcol'
  have hpi1 := grid_ga_path_independent horth P 0 μ (Nat.zero_le _) hμ (ν' + 1) ν h12 hν p₁ hp₁
  have hpi2 := grid_ga_path_independent horth P 0 μ (Nat.zero_le _) hμ (ν' + 1) ν h12 hν p₂ hp₂
  exact hvne (hpi1.symm.trans ((congrArg _ hvert).trans hpi2))

private theorem gridHStep_redex_vertGA_mem_top (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    ∀ (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν < P.left.steps) {q : Pos},
      q ∈ (gridHStep horth P μ hμ ν hν).redexes →
      vertGA horth P 0 μ hμ ν (Nat.le_of_lt hν) q ∈ (gridHStep horth P 0 (Nat.zero_le _) ν hν).redexes
  | 0, _, _, _, _, hq => hq
  | k + 1, hk, ν, hν, q, hq => by
    simp only [vertGA, Nat.zero_le, ↓reduceIte]
    exact gridHStep_redex_vertGA_mem_top horth P k (Nat.le_of_lt hk) ν hν
      ((diamondSquare horth (gridHStep horth P k (Nat.le_of_lt hk) ν hν)
        (gridVStep horth P k hk ν (Nat.le_of_lt hν))).horizRes_redex_ga q hq)

private theorem gridVStep_redex_horizGA_mem_left (horth : IsOrthogonal R) {t t' : Term F V}
    (P : Peak R t t') (μ : Nat) (hμ : μ < P.right.steps) :
    ∀ (ν : Nat) (hν : ν ≤ P.left.steps) {q : Pos},
      q ∈ (gridVStep horth P μ hμ ν hν).redexes →
      horizGA horth P μ (Nat.le_of_lt hμ) 0 ν hν q ∈ (gridVStep horth P μ hμ 0 (Nat.zero_le _)).redexes
  | 0, _, _, hq => hq
  | k + 1, hk, q, hq => by
    simp only [horizGA, Nat.zero_le, ↓reduceIte]
    exact gridVStep_redex_horizGA_mem_left horth P μ hμ k (Nat.le_of_lt hk)
      ((diamondSquare horth (gridHStep horth P μ (Nat.le_of_lt hμ) k hk)
        (gridVStep horth P μ hμ k (Nat.le_of_lt hk))).vertRes_redex_ga q hq)

private theorem eq_of_mem_len_one {α : Type} {l : List α} (hl : l.length = 1)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b := by
  cases l with | nil => simp at hl | cons _ xs => cases xs with
    | nil => simp only [List.mem_singleton] at ha hb; exact ha.trans hb.symm
    | cons _ _ => simp at hl

/-- **Lemma 14 (Horizontal Side, Beckmann–Moser 2024):** Every bottom-row horizontal step
`H_{j,ν}` contracts at most `|t'|` redexes, via injection of its redexes into `t'.positions`. -/
theorem lemma14_bottom_redexes_le (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (ν : Nat) (hν : ν < P.left.steps) :
    (gridHStep horth P P.right.steps (Nat.le_refl _) ν hν).redexes.length ≤ t'.size := by
  have ht' : gridTerm horth P P.right.steps (Nat.le_refl _) 0 (Nat.zero_le _) = t' :=
    (gridTerm_left horth P P.right.steps (Nat.le_refl _)).trans P.right.nth_last
  have hsz : t'.size = (gridTerm horth P P.right.steps (Nat.le_refl _) 0 (Nat.zero_le _)).positions.length := by
    rw [ht', positions_length_eq_size]
  rw [hsz]
  exact list_length_le_of_inj (horizGA horth P P.right.steps (Nat.le_refl _) 0 ν (Nat.le_of_lt hν))
    (gridHStep horth P P.right.steps (Nat.le_refl _) ν hν).redexes_nodup
    (fun q hq => Term.mem_positions_iff.mpr (horizGA_mem_positions horth P P.right.steps
      (Nat.le_refl _) 0 ν (Nat.zero_le _) (Nat.le_of_lt hν) q (DisjointParStep.redexes_mem_positions _ hq)))
    (fun q₁ hq₁ q₂ hq₂ hheq => lemma13_ga_pair_injective horth P P.right.steps (Nat.le_refl _)
      ν (Nat.le_of_lt hν) (DisjointParStep.redexes_mem_positions _ hq₁)
      (DisjointParStep.redexes_mem_positions _ hq₂)
      (eq_of_mem_len_one (gridHStep_top_redexes_len horth P ν hν)
        (gridHStep_redex_vertGA_mem_top horth P P.right.steps (Nat.le_refl _) ν hν hq₁)
        (gridHStep_redex_vertGA_mem_top horth P P.right.steps (Nat.le_refl _) ν hν hq₂)) hheq)

/-- **Lemma 14 (Vertical Side, Beckmann–Moser 2024):** Every right-column vertical step
`V_{μ,i}` contracts at most `|t|` redexes, via injection of its redexes into `t.positions`. -/
theorem lemma14_right_redexes_le (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ < P.right.steps) :
    (gridVStep horth P μ hμ P.left.steps (Nat.le_refl _)).redexes.length ≤ t.size := by
  have ht : gridTerm horth P 0 (Nat.zero_le _) P.left.steps (Nat.le_refl _) = t := P.left.nth_last
  have hsz : t.size = (gridTerm horth P 0 (Nat.zero_le _) P.left.steps (Nat.le_refl _)).positions.length := by
    rw [ht, positions_length_eq_size]
  rw [hsz]
  exact list_length_le_of_inj (vertGA horth P 0 μ (Nat.le_of_lt hμ) P.left.steps (Nat.le_refl _))
    (gridVStep horth P μ hμ P.left.steps (Nat.le_refl _)).redexes_nodup
    (fun q hq => Term.mem_positions_iff.mpr (vertGA_mem_positions horth P 0 μ (Nat.zero_le _)
      (Nat.le_of_lt hμ) P.left.steps (Nat.le_refl _) q (DisjointParStep.redexes_mem_positions _ hq)))
    (fun q₁ hq₁ q₂ hq₂ hveq => lemma13_ga_pair_injective horth P μ (Nat.le_of_lt hμ)
      P.left.steps (Nat.le_refl _) (DisjointParStep.redexes_mem_positions _ hq₁)
      (DisjointParStep.redexes_mem_positions _ hq₂) hveq
      (eq_of_mem_len_one (gridVStep_left_redexes_len horth P μ hμ)
        (gridVStep_redex_horizGA_mem_left horth P μ hμ P.left.steps (Nat.le_refl _) hq₁)
        (gridVStep_redex_horizGA_mem_left horth P μ hμ P.left.steps (Nat.le_refl _) hq₂)))

/-- **Corollary 15 (Grid Form, Beckmann–Moser 2024):** Every grid term `t_{μ,ν}` has size at most
`|t_{0,ν}| · |t_{μ,0}|`. -/
theorem corollary15_grid_size_le (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t')
    (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν ≤ P.left.steps) :
    (gridTerm horth P μ hμ ν hν).size ≤
    (gridTerm horth P 0 (Nat.zero_le _) ν hν).size * (gridTerm horth P μ hμ 0 (Nat.zero_le _)).size := by
  rw [← positions_length_eq_size, ← positions_length_eq_size, ← positions_length_eq_size]
  exact list_length_le_mul_of_pair_inj (vertGA horth P 0 μ hμ ν hν) (horizGA horth P μ hμ 0 ν hν) (positions_nodup _)
    (fun p hp => Term.mem_positions_iff.mpr
      (vertGA_mem_positions horth P 0 μ (Nat.zero_le _) hμ ν hν p (Term.mem_positions_iff.mp hp)))
    (fun p hp => Term.mem_positions_iff.mpr
      (horizGA_mem_positions horth P μ hμ 0 ν (Nat.zero_le _) hν p (Term.mem_positions_iff.mp hp)))
    (fun p₁ hp₁ p₂ hp₂ hv hh => lemma13_ga_pair_injective horth P μ hμ ν hν
      (Term.mem_positions_iff.mp hp₁) (Term.mem_positions_iff.mp hp₂) hv hh)

/-- **Corollary 15 (Join Term Bound, Beckmann–Moser 2024):** The bottom-right join term `t''`
of any orthogonal peak `t ←* s →* t'` satisfies `|t''| ≤ |t| · |t'|`. -/
theorem corollary15_join_size_le (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    (gridTerm horth P P.right.steps (Nat.le_refl _) P.left.steps (Nat.le_refl _)).size ≤ t.size * t'.size := by
  have h := corollary15_grid_size_le horth P P.right.steps (Nat.le_refl _) P.left.steps (Nat.le_refl _)
  have ht : gridTerm horth P 0 (Nat.zero_le _) P.left.steps (Nat.le_refl _) = t := P.left.nth_last
  have ht' : gridTerm horth P P.right.steps (Nat.le_refl _) 0 (Nat.zero_le _) = t' :=
    (gridTerm_left horth P P.right.steps (Nat.le_refl _)).trans P.right.nth_last
  rwa [ht, ht'] at h

private theorem mul4_le_add_sq (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hle : ∀ x y : Nat, x ≤ y → 2 * (x * y) ≤ x * x + y * y := fun x y hxy => by
    let d := y - x; have hy : y = x + d := by omega
    have hmul : x * x + (x + d) * (x + d) = 2 * (x * (x + d)) + d * d := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]; omega
    rw [← hy] at hmul; omega
  have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm b a]; omega
  cases Nat.le_total a b with
  | inl h => have := hle a b h; omega
  | inr h => have := hle b a h; rw [Nat.mul_comm b a] at this; omega

/-- **Corollary 16 Arithmetic Core (Subtraction-Free):** For every peak `P : t ←^i s →^j t'`,
`4 · (i · |t'| + j · |t|) ≤ ‖P‖²` (hence `2 · (i · |t'| + j · |t|) ≤ ‖P‖²`). -/
theorem corollary16_arith_bound {t t' : Term F V} (P : Peak R t t') :
    4 * (P.left.steps * t'.size + P.right.steps * t.size) ≤ P.size * P.size := by
  cases hi : P.left.steps with
  | zero =>
    have hts : t.size = P.apex.size := congrArg Term.size (P.left.eq_of_steps_zero hi).symm
    have hsum : P.right.steps + t.size ≤ P.size := by
      rw [Peak.size, P.left.size_eq_start_add_tailSize, hts]; have := P.right.steps_le_tailSize; omega
    calc 4 * (0 * t'.size + P.right.steps * t.size) = 4 * (P.right.steps * t.size) := by omega
      _ ≤ (P.right.steps + t.size) * (P.right.steps + t.size) := mul4_le_add_sq _ _
      _ ≤ P.size * P.size := Nat.mul_le_mul hsum hsum
  | succ i' => cases hj : P.right.steps with
    | zero =>
      have ht's : t'.size = P.apex.size := congrArg Term.size (P.right.eq_of_steps_zero hj).symm
      have hsum : P.left.steps + t'.size ≤ P.size := by
        rw [Peak.size, P.left.size_eq_start_add_tailSize, ht's]; have := P.left.steps_le_tailSize; omega
      rw [← hi]
      calc 4 * (P.left.steps * t'.size + 0 * t.size) = 4 * (P.left.steps * t'.size) := by omega
        _ ≤ (P.left.steps + t'.size) * (P.left.steps + t'.size) := mul4_le_add_sq _ _
        _ ≤ P.size * P.size := Nat.mul_le_mul hsum hsum
    | succ j' =>
      have hl_b := P.left.steps_pred_add_end_le_tailSize (by omega)
      have hr_b := P.right.steps_pred_add_end_le_tailSize (by omega)
      have hap := P.apex.size_pos; have ht := t.size_pos; have ht' := t'.size_pos
      let u := (i' + 1) + t'.size; let v := (j' + 1) + t.size
      have hP : u + v - 1 ≤ P.size := by rw [Peak.size, P.left.size_eq_start_add_tailSize]; omega
      have huv : u * u + v * v ≤ (u + v - 1) * (u + v - 1) := by
        have hu1 : u = (u - 1) + 1 := by omega
        have hv1 : v = (v - 1) + 1 := by omega
        have h1 : (u + v - 1) + 1 = u + v := by omega
        have h2 : (u + v) * (u + v) = (u + v - 1) * (u + v - 1) + 2 * (u + v - 1) + 1 := by
          conv_lhs => rw [← h1]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        have h3 : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm v u]; omega
        have hpos : 1 ≤ (u - 1) * (v - 1) := Nat.mul_pos (by omega) (by omega)
        have hmul : u * v = (u - 1) * (v - 1) + u + v - 1 := by
          conv_lhs => rw [hu1, hv1]
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        omega
      calc 4 * ((i' + 1) * t'.size + (j' + 1) * t.size)
          = 4 * ((i' + 1) * t'.size) + 4 * ((j' + 1) * t.size) := Nat.mul_add ..
        _ ≤ u * u + v * v := Nat.add_le_add (mul4_le_add_sq _ _) (mul4_le_add_sq _ _)
        _ ≤ (u + v - 1) * (u + v - 1) := huv
        _ ≤ P.size * P.size := Nat.mul_le_mul hP hP

end Grid

/-! ## Section 5: Shrinking-First Sequentialization & Growing-First Counterexample -/

private theorem sizeList_le_of_pointwise {F V : Type} {ss ts : List (Term F V)} (hlen : ss.length = ts.length)
    (hle : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), ss[i].size ≤ ts[i].size) :
    Term.sizeList ss ≤ Term.sizeList ts := by
  induction ss generalizing ts with
  | nil => cases ts with | nil => exact Nat.le_refl 0 | cons _ _ => simp at hlen
  | cons _ _ ih => cases ts with | nil => simp at hlen | cons _ _ =>
    simp only [Term.sizeList]; have h0 := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest := ih (Nat.succ.inj hlen) (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    simp only [List.getElem_cons_zero] at h0; omega

section Seq
variable {F V : Type} [DecidableEq V] {R : TRS F V}

/-- Left-to-right sequentialization of child derivations inside `Term.app f (pre ++ ·)`. -/
def seqAppArgs (f : F) (pre : List (Term F V)) :
    (ss ts : List (Term F V)) → (hlen : ss.length = ts.length) →
    (∀ i (h1 : i < ss.length) (h2 : i < ts.length), SeqDeriv R ss[i] ts[i]) →
    SeqDeriv R (.app f (pre ++ ss)) (.app f (pre ++ ts))
  | [], [], _, _ => .refl _
  | _ :: ss, t :: ts, hlen, ds =>
    let d0 := (ds 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).mapAppChild f pre ss
    let drest := seqAppArgs f (pre ++ [t]) ss ts (Nat.succ.inj hlen)
      (fun i h1 h2 => ds (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    d0.append (drest.cast (by simp [List.append_assoc]) (by simp [List.append_assoc]))

private theorem steps_seqAppArgs_add (f : F) (pre₁ pre₂ : List (Term F V)) (ss ms ts : List (Term F V))
    (hm : ss.length = ms.length) (ht : ms.length = ts.length)
    (d1 : ∀ i (h1 : i < ss.length) (h2 : i < ms.length), SeqDeriv R ss[i] ms[i])
    (d2 : ∀ i (h1 : i < ms.length) (h2 : i < ts.length), SeqDeriv R ms[i] ts[i])
    (lens : ∀ i, i < ss.length → List Pos)
    (hsum : ∀ i (h1 : i < ss.length),
      (d1 i h1 (hm ▸ h1)).steps + (d2 i (hm ▸ h1) (ht ▸ hm ▸ h1)).steps = (lens i h1).length) :
    (seqAppArgs f pre₁ ss ms hm d1).steps + (seqAppArgs f pre₂ ms ts ht d2).steps =
    ((List.finRange ss.length).flatMap (fun i => (lens i.1 i.2).map (i.1 :: ·))).length := by
  induction ss generalizing pre₁ pre₂ ms ts with
  | nil => cases ms with
    | nil => cases ts with | nil => simp [seqAppArgs, SeqDeriv.steps] | cons _ _ => simp at ht
    | cons _ _ => simp at hm
  | cons s ss ih => cases ms with | nil => simp at hm | cons m ms => cases ts with | nil => simp at ht | cons t ts =>
    simp only [seqAppArgs, SeqDeriv.steps_append, SeqDeriv.steps_mapAppChild, SeqDeriv.steps_cast, List.length_cons,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append, List.length_map,
      Fin.val_zero, Fin.val_succ]
    have h0 := hsum 0 (Nat.zero_lt_succ _)
    have hrest := ih (pre₁ ++ [m]) (pre₂ ++ [t]) ms ts (Nat.succ.inj hm) (Nat.succ.inj ht)
      (fun i h1 h2 => d1 (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun i h1 h2 => d2 (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun i h1 => lens (i + 1) (Nat.succ_lt_succ h1)) (fun i h1 => hsum (i + 1) (Nat.succ_lt_succ h1))
    have hcongr : ∀ (l : List (Fin ss.length)) (g₁ g₂ : Fin ss.length → List Pos),
        (∀ x, (g₁ x).length = (g₂ x).length) → (l.flatMap g₁).length = (l.flatMap g₂).length := fun l g₁ g₂ heq => by
      induction l with | nil => simp | cons _ _ ihl => simp only [List.flatMap_cons, List.length_append, heq, ihl]
    have hmap_eq := hcongr (List.finRange ss.length)
      (fun i => (lens (i.1 + 1) (Nat.succ_lt_succ i.2)).map (i.1 :: ·))
      (fun i => (lens (i.1 + 1) (Nat.succ_lt_succ i.2)).map ((i.1 + 1) :: ·)) (fun _ => by simp)
    omega

private theorem maxTermSize_seqAppArgs_nonGrowing (f : F) (pre : List (Term F V))
    (ss ts : List (Term F V)) (hlen : ss.length = ts.length)
    (ds : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), SeqDeriv R ss[i] ts[i])
    (hshrink : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), ts[i].size ≤ ss[i].size)
    (hmax : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), (ds i h1 h2).maxTermSize ≤ ss[i].size) :
    (seqAppArgs f pre ss ts hlen ds).maxTermSize ≤ (Term.app f (pre ++ ss)).size := by
  induction ss generalizing pre ts with
  | nil => cases ts with | nil => simp [seqAppArgs, SeqDeriv.maxTermSize] | cons _ _ => simp at hlen
  | cons s ss ih => cases ts with | nil => simp at hlen | cons t ts =>
    simp only [seqAppArgs, SeqDeriv.maxTermSize_append, SeqDeriv.maxTermSize_mapAppChild, SeqDeriv.maxTermSize_cast]
    have h0 := hmax 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hs0 := hshrink 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest := ih (pre ++ [t]) ts (Nat.succ.inj hlen)
      (fun i h1 h2 => ds (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun i h1 h2 => hshrink (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun i h1 h2 => hmax (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    simp only [Term.size, Term.sizeList_append, Term.sizeList] at hrest ⊢
    simp only [List.getElem_cons_zero] at h0 hs0; omega

private theorem maxTermSize_seqAppArgs_nonShrinking (f : F) (pre : List (Term F V))
    (ss ts : List (Term F V)) (hlen : ss.length = ts.length)
    (ds : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), SeqDeriv R ss[i] ts[i])
    (hgrow : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), ss[i].size ≤ ts[i].size)
    (hmax : ∀ i (h1 : i < ss.length) (h2 : i < ts.length), (ds i h1 h2).maxTermSize ≤ ts[i].size) :
    (seqAppArgs f pre ss ts hlen ds).maxTermSize ≤ (Term.app f (pre ++ ts)).size := by
  induction ss generalizing pre ts with
  | nil => cases ts with | nil => simp [seqAppArgs, SeqDeriv.maxTermSize] | cons _ _ => simp at hlen
  | cons s ss ih => cases ts with | nil => simp at hlen | cons t ts =>
    simp only [seqAppArgs, SeqDeriv.maxTermSize_append, SeqDeriv.maxTermSize_mapAppChild, SeqDeriv.maxTermSize_cast]
    have h0 := hmax 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest := ih (pre ++ [t]) ts (Nat.succ.inj hlen)
      (fun i h1 h2 => ds (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun i h1 h2 => hgrow (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      (fun i h1 h2 => hmax (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    have hss := sizeList_le_of_pointwise (Nat.succ.inj hlen)
      (fun i h1 h2 => hgrow (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    simp only [Term.size, Term.sizeList_append, Term.sizeList] at hrest ⊢
    simp only [List.getElem_cons_zero] at h0; omega

/-- Constructive two-phase (non-growing then non-shrinking) sequentialization bundle for a
`DisjointParStep R s t`. -/
def seqShrinkGrow : {s t : Term F V} → (d : DisjointParStep R s t) →
    Σ' (m : Term F V) (d1 : SeqDeriv R s m) (d2 : SeqDeriv R m t),
      m.size ≤ s.size ∧ m.size ≤ t.size ∧ d1.maxTermSize ≤ s.size ∧ d2.maxTermSize ≤ t.size ∧
      d1.steps + d2.steps = d.redexes.length
  | _, _, .var v =>
    ⟨.var v, .refl _, .refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      by simp [SeqDeriv.steps, DisjointParStep.redexes]⟩
  | s, t, .rule ρ hρ σ hs ht =>
    let step : TRSStep R s t := hs.symm ▸ ht.symm ▸ TRSStep.root hρ σ
    if hle : t.size ≤ s.size then
      ⟨t, .cons step (.refl t), .refl t, hle, Nat.le_refl _,
        by simp [SeqDeriv.maxTermSize, hle], Nat.le_refl _, by simp [SeqDeriv.steps, DisjointParStep.redexes]⟩
    else
      ⟨s, .refl s, .cons step (.refl t), Nat.le_refl _, by omega,
        Nat.le_refl _, by simp [SeqDeriv.maxTermSize]; omega, by simp [SeqDeriv.steps, DisjointParStep.redexes]⟩
  | _, _, .app f (ss := ss) (ts := ts) hlen args =>
    let sub (i : Nat) (hi : i < ss.length) := seqShrinkGrow (args i hi (hlen ▸ hi))
    let ms := List.ofFn (fun i : Fin ss.length => (sub i.1 i.2).1)
    have hms_len : ss.length = ms.length := (List.length_ofFn ..).symm
    have hms_get : ∀ i (hi : i < ss.length) (hm : i < ms.length), ms[i]'hm = (sub i hi).1 := fun _ _ _ => by simp [ms]
    let d1 := seqAppArgs f [] ss ms hms_len (fun i h1 h2 => (sub i h1).2.1.cast rfl (hms_get i h1 h2).symm)
    let d2 := seqAppArgs f [] ms ts (hms_len.symm.trans hlen)
      (fun i h1 h2 => (sub i (hms_len ▸ h1)).2.2.1.cast (hms_get i (hms_len ▸ h1) h1).symm rfl)
    ⟨.app f ms, d1, d2,
      by simp only [Term.size]; have := sizeList_le_of_pointwise hms_len.symm
          (fun i h2 h1 => by rw [hms_get i h1 h2]; exact (sub i h1).2.2.2.1); omega,
      by simp only [Term.size]; have := sizeList_le_of_pointwise (hms_len.symm.trans hlen)
          (fun i h1 h2 => by rw [hms_get i (hms_len ▸ h1) h1]; exact (sub i (hms_len ▸ h1)).2.2.2.2.1); omega,
      maxTermSize_seqAppArgs_nonGrowing f [] ss ms hms_len _
        (fun i h1 h2 => by rw [hms_get i h1 h2]; exact (sub i h1).2.2.2.1)
        (fun i h1 h2 => by rw [SeqDeriv.maxTermSize_cast]; exact (sub i h1).2.2.2.2.2.1),
      maxTermSize_seqAppArgs_nonShrinking f [] ms ts (hms_len.symm.trans hlen) _
        (fun i h1 h2 => by rw [hms_get i (hms_len ▸ h1) h1]; exact (sub i (hms_len ▸ h1)).2.2.2.2.1)
        (fun i h1 h2 => by rw [SeqDeriv.maxTermSize_cast]; exact (sub i (hms_len ▸ h1)).2.2.2.2.2.2.1),
      by rw [DisjointParStep.redexes]
         exact steps_seqAppArgs_add f [] [] ss ms ts hms_len (hms_len.symm.trans hlen) _ _
          (fun i h1 => (args i h1 (hlen ▸ h1)).redexes)
          (fun i h1 => by simp only [SeqDeriv.steps_cast]; exact (sub i h1).2.2.2.2.2.2.2)⟩
termination_by s _ _ => s.size
decreasing_by exact Term.size_lt_app_of_mem (List.getElem_mem hi)

/-- **Shrinking-First Sequentialization:** Sequentialize any `d : DisjointParStep R s t` by
contracting all non-growing redexes first and all growing redexes second. -/
def toSeqDerivBounded {s t : Term F V} (d : DisjointParStep R s t) : SeqDeriv R s t :=
  (seqShrinkGrow d).2.1.append (seqShrinkGrow d).2.2.1

/-- Shrinking-first sequentialization executes exactly `d.redexes.length` one-step rewrites. -/
theorem toSeqDerivBounded_steps {s t : Term F V} (d : DisjointParStep R s t) :
    (toSeqDerivBounded d).steps = d.redexes.length := by
  simp only [toSeqDerivBounded, SeqDeriv.steps_append]; exact (seqShrinkGrow d).2.2.2.2.2.2.2

/-- Shrinking-first sequentialization keeps every intermediate term size at most `max s.size t.size`. -/
theorem toSeqDerivBounded_maxTermSize {s t : Term F V} (d : DisjointParStep R s t) :
    (toSeqDerivBounded d).maxTermSize ≤ max s.size t.size := by
  simp only [toSeqDerivBounded, SeqDeriv.maxTermSize_append]
  exact Nat.max_le.mpr ⟨Nat.le_trans (seqShrinkGrow d).2.2.2.2.2.1 (Nat.le_max_left _ _),
    Nat.le_trans (seqShrinkGrow d).2.2.2.2.2.2.1 (Nat.le_max_right _ _)⟩

end Seq

/-- Function symbols for the growing-first vs. shrinking-first sequentialization witness. -/
inductive SeqOrderSym : Type where
  | pair | f | g | k | c | z
  deriving DecidableEq

/-- Growing rule `f(x) → g(x, x, x, x)`. -/
def seqOrderGrowRule : Rule SeqOrderSym Nat where
  lhs := .app .f [.var 0]
  rhs := .app .g [.var 0, .var 0, .var 0, .var 0]
  lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv ⊢; exact hv

/-- Shrinking rule `k(x) → c`. -/
def seqOrderShrinkRule : Rule SeqOrderSym Nat where
  lhs := .app .k [.var 0]
  rhs := .app .c []
  lhs_not_var := rfl
  vars_subset := by intro v hv; simp [Term.vars, Term.varList, Term.varListList] at hv

/-- Two-rule orthogonal TRS witnessing why shrinking-first ordering is necessary. -/
def seqOrderTRS : TRS SeqOrderSym Nat := [seqOrderGrowRule, seqOrderShrinkRule]

/-- Source term `pair(f(z), k(g(z, z, z, z)))` of syntactic size `9`. -/
def seqOrderSrc : Term SeqOrderSym Nat :=
  .app .pair [.app .f [.app .z []], .app .k [.app .g [.app .z [], .app .z [], .app .z [], .app .z []]]]

/-- Target term `pair(g(z, z, z, z), c)` of syntactic size `7`. -/
def seqOrderTgt : Term SeqOrderSym Nat :=
  .app .pair [.app .g [.app .z [], .app .z [], .app .z [], .app .z []], .app .c []]

/-- Growing-first intermediate term `pair(g(z, z, z, z), k(g(z, z, z, z)))` of size `12`. -/
def seqOrderGrowMid : Term SeqOrderSym Nat :=
  .app .pair [.app .g [.app .z [], .app .z [], .app .z [], .app .z []],
    .app .k [.app .g [.app .z [], .app .z [], .app .z [], .app .z []]]]

/-- Shrinking-first intermediate term `pair(f(z), c)` of size `4`. -/
def seqOrderShrinkMid : Term SeqOrderSym Nat :=
  .app .pair [.app .f [.app .z []], .app .c []]

/-- **Negative Control (Growing-First Overshoot vs. Shrinking-First Bound):** On the parallel
step `pair(f(z), k(g(z,z,z,z))) ⇒ pair(g(z,z,z,z), c)` (`9 → 7`), growing-first sequentialization
passes through size `12 > max 9 7`, whereas shrinking-first passes through size `4 ≤ max 9 7`. -/
theorem seqOrder_growing_first_overshoot_vs_shrinking_first :
    seqOrderSrc.size = 9 ∧ seqOrderTgt.size = 7 ∧
    (∃ dGrow : SeqDeriv seqOrderTRS seqOrderSrc seqOrderTgt,
      dGrow.steps = 2 ∧ dGrow.maxTermSize = 12 ∧ max seqOrderSrc.size seqOrderTgt.size < dGrow.maxTermSize) ∧
    (∃ dShrink : SeqDeriv seqOrderTRS seqOrderSrc seqOrderTgt,
      dShrink.steps = 2 ∧ dShrink.maxTermSize = 9 ∧ dShrink.maxTermSize ≤ max seqOrderSrc.size seqOrderTgt.size) := by
  let big : Term SeqOrderSym Nat := .app .g [.app .z [], .app .z [], .app .z [], .app .z []]
  have h1 : TRSStep seqOrderTRS seqOrderSrc seqOrderGrowMid :=
    TRSStep.mk seqOrderGrowRule (by simp [seqOrderTRS]) [0] (fun _ => .app .z []) seqOrderSrc rfl
  have h2 : TRSStep seqOrderTRS seqOrderGrowMid seqOrderTgt :=
    TRSStep.mk seqOrderShrinkRule (by simp [seqOrderTRS]) [1] (fun _ => big) seqOrderGrowMid rfl
  have h3 : TRSStep seqOrderTRS seqOrderSrc seqOrderShrinkMid :=
    TRSStep.mk seqOrderShrinkRule (by simp [seqOrderTRS]) [1] (fun _ => big) seqOrderSrc rfl
  have h4 : TRSStep seqOrderTRS seqOrderShrinkMid seqOrderTgt :=
    TRSStep.mk seqOrderGrowRule (by simp [seqOrderTRS]) [0] (fun _ => .app .z []) seqOrderShrinkMid rfl
  exact ⟨rfl, rfl,
    ⟨.cons h1 (.cons h2 (.refl _)), rfl, rfl, by
      change max seqOrderSrc.size seqOrderTgt.size < max seqOrderSrc.size (max seqOrderGrowMid.size seqOrderTgt.size)
      decide⟩,
    ⟨.cons h3 (.cons h4 (.refl _)), rfl, rfl, by
      change max seqOrderSrc.size (max seqOrderShrinkMid.size seqOrderTgt.size) ≤ max seqOrderSrc.size seqOrderTgt.size
      decide⟩⟩

/-! ## Section 6: Theorem 17, Corollary 18, and Theorem 22 -/

section UpperBounds
variable {F V : Type} [DecidableEq V] {R : TRS F V}

/-- Sequentialize the bottom row of the orthogonal grid from column `P.left.steps - rem` to `P.left.steps`. -/
noncomputable def gridBottomDerivFrom (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    (rem : Nat) → (hrem : rem ≤ P.left.steps) →
    SeqDeriv R (gridTerm horth P P.right.steps (Nat.le_refl _) (P.left.steps - rem) (by omega))
      (gridTerm horth P P.right.steps (Nat.le_refl _) P.left.steps (Nat.le_refl _))
  | 0, _ => .refl _
  | r + 1, hr =>
    have hlt : P.left.steps - (r + 1) < P.left.steps := by omega
    have hsucc : P.left.steps - (r + 1) + 1 = P.left.steps - r := by omega
    let stepD := toSeqDerivBounded (gridHStep horth P P.right.steps (Nat.le_refl _) (P.left.steps - (r + 1)) hlt)
    (stepD.cast rfl (by congr 1)).append (gridBottomDerivFrom horth P r (Nat.le_of_succ_le hr))

private theorem gridBottomDerivFrom_bounds (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    ∀ (rem : Nat) (hrem : rem ≤ P.left.steps),
      (gridBottomDerivFrom horth P rem hrem).steps ≤ rem * t'.size ∧
      (gridBottomDerivFrom horth P rem hrem).maxTermSize ≤ P.left.maxTermSize * t'.size := by
  have ht' : gridTerm horth P P.right.steps (Nat.le_refl _) 0 (Nat.zero_le _) = t' :=
    (gridTerm_left horth P P.right.steps (Nat.le_refl _)).trans P.right.nth_last
  have hcol : ∀ (ν : Nat) (hν : ν ≤ P.left.steps),
      (gridTerm horth P P.right.steps (Nat.le_refl _) ν hν).size ≤ P.left.maxTermSize * t'.size := fun ν hν => by
    have h := corollary15_grid_size_le horth P P.right.steps (Nat.le_refl _) ν hν
    rw [ht'] at h; exact Nat.le_trans h (Nat.mul_le_mul_right _ (P.left.nth_size_le_max _ _))
  intro rem; induction rem with
  | zero => intro _; exact ⟨by simp [gridBottomDerivFrom, SeqDeriv.steps], hcol P.left.steps (Nat.le_refl _)⟩
  | succ r ih =>
    intro hr; rcases ih (Nat.le_of_succ_le hr) with ⟨hs, hm⟩
    simp only [gridBottomDerivFrom, SeqDeriv.steps_append, SeqDeriv.steps_cast,
      SeqDeriv.maxTermSize_append, SeqDeriv.maxTermSize_cast]
    have hlt : P.left.steps - (r + 1) < P.left.steps := by omega
    have hst : (toSeqDerivBounded (gridHStep horth P P.right.steps (Nat.le_refl _)
        (P.left.steps - (r + 1)) hlt)).steps ≤ t'.size := by
      rw [toSeqDerivBounded_steps]; exact lemma14_bottom_redexes_le horth P _ hlt
    have hmstep := Nat.le_trans
      (toSeqDerivBounded_maxTermSize (gridHStep horth P P.right.steps (Nat.le_refl _) (P.left.steps - (r + 1)) hlt))
      (Nat.max_le.mpr ⟨hcol (P.left.steps - (r + 1)) (by omega), hcol (P.left.steps - (r + 1) + 1) hlt⟩)
    refine ⟨?_, Nat.max_le.mpr ⟨hmstep, hm⟩⟩; rw [Nat.succ_mul]; omega

/-- Sequentialize the right column of the orthogonal grid from row `P.right.steps - rem` to `P.right.steps`. -/
noncomputable def gridRightDerivFrom (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    (rem : Nat) → (hrem : rem ≤ P.right.steps) →
    SeqDeriv R (gridTerm horth P (P.right.steps - rem) (by omega) P.left.steps (Nat.le_refl _))
      (gridTerm horth P P.right.steps (Nat.le_refl _) P.left.steps (Nat.le_refl _))
  | 0, _ => .refl _
  | r + 1, hr =>
    have hlt : P.right.steps - (r + 1) < P.right.steps := by omega
    have hsucc : P.right.steps - (r + 1) + 1 = P.right.steps - r := by omega
    let stepD := toSeqDerivBounded (gridVStep horth P (P.right.steps - (r + 1)) hlt P.left.steps (Nat.le_refl _))
    (stepD.cast rfl (by congr 1)).append (gridRightDerivFrom horth P r (Nat.le_of_succ_le hr))

private theorem gridRightDerivFrom_bounds (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    ∀ (rem : Nat) (hrem : rem ≤ P.right.steps),
      (gridRightDerivFrom horth P rem hrem).steps ≤ rem * t.size ∧
      (gridRightDerivFrom horth P rem hrem).maxTermSize ≤ t.size * P.right.maxTermSize := by
  have ht : gridTerm horth P 0 (Nat.zero_le _) P.left.steps (Nat.le_refl _) = t := P.left.nth_last
  have hrow : ∀ (μ : Nat) (hμ : μ ≤ P.right.steps),
      (gridTerm horth P μ hμ P.left.steps (Nat.le_refl _)).size ≤ t.size * P.right.maxTermSize := fun μ hμ => by
    have h := corollary15_grid_size_le horth P μ hμ P.left.steps (Nat.le_refl _)
    rw [ht, gridTerm_left] at h; exact Nat.le_trans h (Nat.mul_le_mul_left _ (P.right.nth_size_le_max _ _))
  intro rem; induction rem with
  | zero => intro _; exact ⟨by simp [gridRightDerivFrom, SeqDeriv.steps], hrow P.right.steps (Nat.le_refl _)⟩
  | succ r ih =>
    intro hr; rcases ih (Nat.le_of_succ_le hr) with ⟨hs, hm⟩
    simp only [gridRightDerivFrom, SeqDeriv.steps_append, SeqDeriv.steps_cast,
      SeqDeriv.maxTermSize_append, SeqDeriv.maxTermSize_cast]
    have hlt : P.right.steps - (r + 1) < P.right.steps := by omega
    have hst : (toSeqDerivBounded (gridVStep horth P (P.right.steps - (r + 1)) hlt
        P.left.steps (Nat.le_refl _))).steps ≤ t.size := by
      rw [toSeqDerivBounded_steps]; exact lemma14_right_redexes_le horth P _ hlt
    have hmstep := Nat.le_trans
      (toSeqDerivBounded_maxTermSize (gridVStep horth P (P.right.steps - (r + 1)) hlt P.left.steps (Nat.le_refl _)))
      (Nat.max_le.mpr ⟨hrow (P.right.steps - (r + 1)) (by omega), hrow (P.right.steps - (r + 1) + 1) hlt⟩)
    refine ⟨?_, Nat.max_le.mpr ⟨hmstep, hm⟩⟩; rw [Nat.succ_mul]; omega

/-- Canonical polynomial-size joining valley `JoinDeriv R t t'` constructed from the orthogonal
tiling grid and shrinking-first sequentialization. -/
noncomputable def joinOfPeak (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') : JoinDeriv R t t' where
  join := gridTerm horth P P.right.steps (Nat.le_refl _) P.left.steps (Nat.le_refl _)
  left := (gridRightDerivFrom horth P P.right.steps (Nat.le_refl _)).cast
    (by
      have h0 : P.right.steps - P.right.steps = 0 := Nat.sub_self _
      have : gridTerm horth P (P.right.steps - P.right.steps) (by omega) P.left.steps (Nat.le_refl _) =
          gridTerm horth P 0 (Nat.zero_le _) P.left.steps (Nat.le_refl _) := by congr 1
      exact this.trans P.left.nth_last) rfl
  right := (gridBottomDerivFrom horth P P.left.steps (Nat.le_refl _)).cast
    (by
      have h0 : P.left.steps - P.left.steps = 0 := Nat.sub_self _
      have : gridTerm horth P P.right.steps (Nat.le_refl _) (P.left.steps - P.left.steps) (by omega) =
          gridTerm horth P P.right.steps (Nat.le_refl _) 0 (Nat.zero_le _) := by congr 1
      exact this.trans ((gridTerm_left horth P P.right.steps (Nat.le_refl _)).trans P.right.nth_last)) rfl

/-- **Corollary 16 (Beckmann–Moser 2024, Subtraction-Free):** The joining valley of an orthogonal
peak `P` has total step count `L` satisfying `4 · L ≤ ‖P‖²` (and hence `2 · L ≤ ‖P‖²`). -/
theorem corollary16_join_steps_le (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    4 * (joinOfPeak horth P).steps ≤ P.size * P.size ∧ 2 * (joinOfPeak horth P).steps ≤ P.size * P.size := by
  have hb := (gridBottomDerivFrom_bounds horth P P.left.steps (Nat.le_refl _)).1
  have hr := (gridRightDerivFrom_bounds horth P P.right.steps (Nat.le_refl _)).1
  have hsteps : (joinOfPeak horth P).steps ≤ P.left.steps * t'.size + P.right.steps * t.size := by
    simp only [JoinDeriv.steps, joinOfPeak, SeqDeriv.steps_cast]; omega
  have h4 := Nat.le_trans (Nat.mul_le_mul_left 4 hsteps) (corollary16_arith_bound P)
  exact ⟨h4, by omega⟩

/-- **Theorem 17 (Beckmann–Moser 2024):** Every orthogonal peak `P : t ←* s →* t'` closes in a
joining valley `J = joinOfPeak horth P` satisfying:
1. `|J.join| ≤ |t| · |t'|` (Corollary 15),
2. `2 · J.steps ≤ ‖P‖²` (Corollary 16),
3. `J.maxTermSize ≤ ‖P‖²`,
4. `(J.steps + 1) · J.maxTermSize ≤ ‖P‖⁴`, and
5. `‖J‖ ≤ ‖P‖⁴`. -/
theorem theorem17_confluence_poly_bound (horth : IsOrthogonal R) {t t' : Term F V} (P : Peak R t t') :
    let J := joinOfPeak horth P
    J.join.size ≤ t.size * t'.size ∧ 2 * J.steps ≤ P.size * P.size ∧
    J.maxTermSize ≤ P.size * P.size ∧ (J.steps + 1) * J.maxTermSize ≤ P.size ^ 4 ∧ J.size ≤ P.size ^ 4 := by
  dsimp only
  have hcor16 := corollary16_join_steps_le horth P
  have hPpos : 1 ≤ P.size := by rw [Peak.size, P.left.size_eq_start_add_tailSize]; have := P.apex.size_pos; omega
  have hL1 : (joinOfPeak horth P).steps + 1 ≤ P.size * P.size := by
    cases hst : (joinOfPeak horth P).steps with
    | zero => exact Nat.mul_pos hPpos hPpos | succ _ => have := hcor16.1; rw [hst] at this; omega
  have hl_max : P.left.maxTermSize ≤ P.size := Nat.le_trans P.left.maxTermSize_le_size (by simp [Peak.size])
  have hr_max : P.right.maxTermSize ≤ P.size := Nat.le_trans P.right.maxTermSize_le_size (by rw [Peak.size_symm]; omega)
  have hM : (joinOfPeak horth P).maxTermSize ≤ P.size * P.size := by
    simp only [JoinDeriv.maxTermSize, joinOfPeak, SeqDeriv.maxTermSize_cast]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (gridRightDerivFrom_bounds horth P P.right.steps (Nat.le_refl _)).2
          (Nat.mul_le_mul (Nat.le_trans P.left.end_size_le_max hl_max) hr_max),
       Nat.le_trans (gridBottomDerivFrom_bounds horth P P.left.steps (Nat.le_refl _)).2
          (Nat.mul_le_mul hl_max (Nat.le_trans P.right.end_size_le_max hr_max))⟩
  have hpow : P.size * P.size * (P.size * P.size) = P.size ^ 4 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hprod : ((joinOfPeak horth P).steps + 1) * (joinOfPeak horth P).maxTermSize ≤ P.size ^ 4 :=
    hpow ▸ Nat.mul_le_mul hL1 hM
  exact ⟨corollary15_join_size_le horth P, hcor16.2, hM, hprod,
    Nat.le_trans (joinOfPeak horth P).size_le_steps_succ_mul_max hprod⟩

/-- **Corollary 18 (Beckmann–Moser 2024):** For every orthogonal TRS `R`, the confluence proof
complexity function satisfies `Conf_R(n) ≤ n⁴`: every peak of size at most `n` closes in a
joining valley of size at most `n⁴`. -/
theorem corollary18_conf_biquadratic (horth : IsOrthogonal R) (n : Nat) {t t' : Term F V}
    (P : Peak R t t') (hP : P.size ≤ n) : ∃ J : JoinDeriv R t t', J.size ≤ n ^ 4 :=
  ⟨joinOfPeak horth P, Nat.le_trans (theorem17_confluence_poly_bound horth P).2.2.2.2 (Nat.pow_le_pow_left hP 4)⟩

/-- **Theorem 22 (Beckmann–Moser 2024):** Every equational conversion `D : a₀ ↔ ⋯ ↔ aₖ` in an
orthogonal TRS `R` closes in a joining valley whose common reduct `b` satisfies `|b| ≤ ∏ |aᵢ|`. -/
theorem theorem22_cr_prod_upper_bound (horth : IsOrthogonal R) :
    ∀ {a b : Term F V} (D : EqDeriv R a b), ∃ J : JoinDeriv R a b, J.join.size ≤ D.prodSize
  | a, _, .refl _ => ⟨⟨a, .refl a, .refl a⟩, Nat.le_refl _⟩
  | a, _, .fwd h rest => by
    rcases theorem22_cr_prod_upper_bound horth rest with ⟨J', hJ'⟩
    exact ⟨⟨J'.join, .cons h J'.left, J'.right⟩,
      Nat.le_trans hJ' (by simp only [EqDeriv.prodSize]; exact Nat.le_mul_of_pos_left _ a.size_pos)⟩
  | a, _, .bwd h rest => by
    rcases theorem22_cr_prod_upper_bound horth rest with ⟨J', hJ'⟩
    let P : Peak R a J'.join := ⟨_, .cons h (.refl a), J'.left⟩
    let K := joinOfPeak horth P
    exact ⟨⟨K.join, K.left, J'.right.append K.right⟩,
      Nat.le_trans (corollary15_join_size_le horth P)
        (by simp only [EqDeriv.prodSize]; exact Nat.mul_le_mul_left _ hJ')⟩

end UpperBounds

end PNP.BeckmannMoser24ConfluenceUpperTheorem
