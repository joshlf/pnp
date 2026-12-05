/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Computability.EpsilonNFA
import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset

/-!
# Abstract Families of Languages: Trios, AFLs, and `a`-Transducers (GGH 1969 Core)

This module establishes the foundational definitions and the Nivat–Ginsburg–Greibach
`a`-transducer characterization theorem for *Abstract Families of Languages* following
Seymour Ginsburg, Sheila Greibach, and John Hopcroft (*Studies in abstract families of
languages*, *Memoirs of the American Mathematical Society* 87, 1969,
`doi:10.1090/memo/0087`) and Maurice Nivat (*Transductions des langages de Chomsky*,
*Ann. Inst. Fourier* 18(1):339–455, 1968).

## Main Definitions

1. **Language Families and Operations:**
   - `LangFamily`: predicates on `Language α` across alphabets `α : Type`.
   - `IsNontrivialFamily`: families containing at least one nonempty language over a finite
     alphabet.
   - `homWord`, `homImg`, `IsNonErasing`, `invHom`, `langPlus`, and `wordPow`.
2. **Finite-State Transducers:**
   - `ATransition`, `ATransducer`, `ATransducer.Run`, `ATransducer.transduce`: concrete
     finite-state `a`-transducers consuming finite input words and emitting finite output
     words per transition.
   - `NonErasingATransducer`: `ε`-free `a`-transducers whose every transition emits a
     nonempty output word.
   - `GSM`: deterministic generalized sequential machines and their faithful embedding
     `GSM.toATransducer`.
3. **AFL Hierarchy Axioms:**
   - `IsTrio` (cone: `ε`-free homomorphism, inverse homomorphism, regular intersection),
   - `IsFullTrio` (full cone: arbitrary homomorphism, inverse homomorphism, regular
     intersection),
   - `IsSemiAFL` / `IsFullSemiAFL` (adding finite union),
   - `IsAFL` (trio + union, concatenation, positive Kleene closure `+`),
   - `IsFullAFL` (full trio + union, concatenation, full Kleene star `*`).

## Main Theorems

- **Regular Closure Toolkit:** `isRegular_invHom`, `isRegular_mul`, `isRegular_kstar`,
  `isRegular_langPlus`, `isRegular_homImg`.
- **Constructive Bimorphism Factorization (`aTransducer_bimorphism`):** For every
  `a`-transducer `M : ATransducer α β` and language `L : Language α`,
  `M.transduce L = homImg h₂ (invHom h₁ L ⊓ R)` for a finite transition alphabet `Γ`,
  homomorphisms `h₁`, `h₂`, and an explicit regular language `R : Language Γ`, with
  `IsNonErasing h₂` whenever `M.IsNonErasing`.
- **Flagship Lemma 1 (`isFullTrio_iff_closed_aTransducer`,
  `isTrio_iff_closed_nonErasingATransducer`):** A family `ℱ` is a Full Trio iff it is
  closed under all finite-state `a`-transductions, and a Trio iff it is closed under all
  `ε`-free `a`-transductions.
-/

namespace PNP.GG69TrioAndTransducerCore

open scoped Computability

/-! ## Section 1: Language Families, Homomorphisms, and Basic Operations -/

/-- A language family assigns a membership predicate to languages over each alphabet `α`. -/
abbrev LangFamily : Type 1 := ∀ {α : Type}, Language α → Prop

/-- A language family is nontrivial if it contains some language over a finite alphabet
that has at least one word. -/
def IsNontrivialFamily (ℱ : LangFamily) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (L : Language α) (w : List α), ℱ L ∧ w ∈ L

/-- Applies a word homomorphism `h : α → List β` to a word `w : List α`. -/
def homWord {α β : Type} (h : α → List β) (w : List α) : List β :=
  w.flatMap h

/-- The homomorphic image `h(L)` of a language `L` under `h : α → List β`. -/
def homImg {α β : Type} (h : α → List β) (L : Language α) : Language β :=
  { y | ∃ x ∈ L, homWord h x = y }

/-- A word homomorphism `h : α → List β` is non-erasing (`ε`-free) if every symbol maps to
a nonempty word. -/
def IsNonErasing {α β : Type} (h : α → List β) : Prop :=
  ∀ a : α, h a ≠ []

/-- The inverse homomorphic image `h⁻¹(L)` of a language `L` under `h : α → List β`. -/
def invHom {α β : Type} (h : α → List β) (L : Language β) : Language α :=
  { x | homWord h x ∈ L }

/-- Positive Kleene closure `L⁺ = L · L∗` of a language `L`. -/
def langPlus {α : Type} (L : Language α) : Language α :=
  L * L∗

/-- The `n`-fold concatenation `wⁿ` of a word `w : List α`. -/
def wordPow {α : Type} (w : List α) : ℕ → List α
  | 0 => []
  | n + 1 => w ++ wordPow w n

/-- Evaluating `homWord` on the empty word yields the empty word. -/
@[simp]
theorem homWord_nil {α β : Type} (h : α → List β) : homWord h [] = [] := rfl

/-- Evaluating `homWord` on a cons word prepends `h a`. -/
@[simp]
theorem homWord_cons {α β : Type} (h : α → List β) (a : α) (w : List α) :
    homWord h (a :: w) = h a ++ homWord h w := rfl

/-- Evaluating `homWord` on a singleton word `[a]` yields `h a`. -/
@[simp]
theorem homWord_singleton {α β : Type} (h : α → List β) (a : α) :
    homWord h [a] = h a := by
  simp [homWord]

/-- `homWord` is a monoid homomorphism on word concatenation. -/
@[simp]
theorem homWord_append {α β : Type} (h : α → List β) (u v : List α) :
    homWord h (u ++ v) = homWord h u ++ homWord h v := by
  simp [homWord, List.flatMap_append]

/-- `homWord` distributes over `List.flatten`. -/
theorem homWord_flatten {α β : Type} (h : α → List β) (ws : List (List α)) :
    homWord h ws.flatten = (ws.map (homWord h)).flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih]

/-- Applying a non-erasing homomorphism never maps a nonempty word to `[]`. -/
theorem homWord_eq_nil_of_nonErasing {α β : Type} {h : α → List β}
    (hne : IsNonErasing h) {w : List α} (hw : homWord h w = []) : w = [] := by
  cases w with
  | nil => rfl
  | cons a ws =>
    simp only [homWord_cons, List.append_eq_nil_iff] at hw
    exact absurd hw.1 (hne a)

/-- Length is non-decreasing under a non-erasing homomorphism. -/
theorem length_le_homWord_of_nonErasing {α β : Type} {h : α → List β}
    (hne : IsNonErasing h) (w : List α) : w.length ≤ (homWord h w).length := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    have ha : 1 ≤ (h a).length := Nat.pos_of_ne_zero (fun h0 => hne a (List.eq_nil_of_length_eq_zero h0))
    simp only [homWord_cons, List.length_cons, List.length_append]
    omega

/-- Membership characterization for `homImg`. -/
@[simp]
theorem mem_homImg {α β : Type} {h : α → List β} {L : Language α} {y : List β} :
    y ∈ homImg h L ↔ ∃ x ∈ L, homWord h x = y := Iff.rfl

/-- Membership characterization for `invHom`. -/
@[simp]
theorem mem_invHom {α β : Type} {h : α → List β} {L : Language β} {x : List α} :
    x ∈ invHom h L ↔ homWord h x ∈ L := Iff.rfl

/-- Composition of two `homWord` applications is a single `homWord`. -/
theorem homWord_comp {α β γ : Type} (g : β → List γ) (h : α → List β) (w : List α) :
    homWord g (homWord h w) = homWord (fun a => homWord g (h a)) w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [ih]

/-- `homImg` of the empty language is empty. -/
@[simp]
theorem homImg_zero {α β : Type} (h : α → List β) : homImg h (0 : Language α) = 0 := by
  ext y; simp

/-- `invHom` of the empty language is empty. -/
@[simp]
theorem invHom_zero {α β : Type} (h : α → List β) : invHom h (0 : Language β) = 0 := by
  ext x; simp

/-- `homImg` commutes with binary union. -/
theorem homImg_add {α β : Type} (h : α → List β) (L₁ L₂ : Language α) :
    homImg h (L₁ + L₂) = homImg h L₁ + homImg h L₂ := by
  ext y
  simp only [mem_homImg, Language.mem_add]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

/-- `homImg` commutes with language concatenation. -/
theorem homImg_mul {α β : Type} (h : α → List β) (L₁ L₂ : Language α) :
    homImg h (L₁ * L₂) = homImg h L₁ * homImg h L₂ := by
  ext y
  simp only [mem_homImg, Language.mem_mul]
  constructor
  · rintro ⟨x, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨homWord h u, ⟨u, hu, rfl⟩, homWord h v, ⟨v, hv, rfl⟩, (homWord_append h u v).symm⟩
  · rintro ⟨y₁, ⟨u, hu, rfl⟩, y₂, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ++ v, ⟨u, hu, v, hv, rfl⟩, homWord_append h u v⟩

/-- `homImg` of the identity homomorphism is the identity on languages. -/
@[simp]
theorem homImg_singleton_id {α : Type} (L : Language α) :
    homImg (fun a : α => [a]) L = L := by
  ext y
  simp only [mem_homImg]
  have hid : ∀ x : List α, homWord (fun a : α => [a]) x = x := by
    intro x; induction x with | nil => rfl | cons a xs ih => simp [ih]
  simp [hid]

/-- `homImg` composes cleanly under function composition of homomorphisms. -/
theorem homImg_comp {α β γ : Type} (g : β → List γ) (h : α → List β) (L : Language α) :
    homImg g (homImg h L) = homImg (fun a => homWord g (h a)) L := by
  ext z
  simp only [mem_homImg]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (homWord_comp g h x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨homWord h x, ⟨x, hx, rfl⟩, homWord_comp g h x⟩

/-- `invHom` composes contravariantly under homomorphism composition. -/
theorem invHom_comp {α β γ : Type} (g : β → List γ) (h : α → List β) (L : Language γ) :
    invHom h (invHom g L) = invHom (fun a => homWord g (h a)) L := by
  ext x
  simp [homWord_comp]

/-- Membership in `langPlus L` is equivalent to nonempty concatenation of words from `L`. -/
theorem mem_langPlus {α : Type} {L : Language α} {x : List α} :
    x ∈ langPlus L ↔ ∃ S : List (List α), S ≠ [] ∧ x = S.flatten ∧ ∀ y ∈ S, y ∈ L := by
  constructor
  · rintro ⟨a, ha, b, ⟨S, rfl, hS⟩, rfl⟩
    refine ⟨a :: S, List.cons_ne_nil _ _, rfl, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ha
    · exact hS y hy'
  · rintro ⟨S, hne, rfl, hS⟩
    cases S with
    | nil => exact absurd rfl hne
    | cons a S' =>
      exact ⟨a, hS a List.mem_cons_self, S'.flatten,
        ⟨S', rfl, fun y hy => hS y (List.mem_cons_of_mem a hy)⟩, rfl⟩

/-- Kleene star decomposes as the empty word union positive Kleene closure: `L∗ = 1 + L⁺`. -/
theorem kstar_eq_one_add_langPlus {α : Type} (L : Language α) :
    L∗ = 1 + langPlus L := by
  ext x
  simp only [Language.mem_add, Language.mem_one, mem_langPlus, Language.mem_kstar]
  constructor
  · rintro ⟨S, rfl, hS⟩
    cases S with
    | nil => exact Or.inl rfl
    | cons a S' => exact Or.inr ⟨a :: S', List.cons_ne_nil _ _, rfl, hS⟩
  · rintro (rfl | ⟨S, _, rfl, hS⟩)
    · exact ⟨[], rfl, fun _ h => by cases h⟩
    · exact ⟨S, rfl, hS⟩

/-- Every word in `L` belongs to `langPlus L`. -/
theorem subset_langPlus {α : Type} {L : Language α} {w : List α} (hw : w ∈ L) :
    w ∈ langPlus L :=
  mem_langPlus.mpr ⟨[w], List.cons_ne_nil _ _, by simp, fun y hy => by
    simp only [List.mem_singleton] at hy; exact hy ▸ hw⟩

/-- Concatenation of two words in `langPlus L` belongs to `langPlus L`. -/
theorem append_mem_langPlus {α : Type} {L : Language α} {u v : List α}
    (hu : u ∈ langPlus L) (hv : v ∈ langPlus L) : u ++ v ∈ langPlus L := by
  obtain ⟨S₁, hne₁, rfl, hS₁⟩ := mem_langPlus.mp hu
  obtain ⟨S₂, _, rfl, hS₂⟩ := mem_langPlus.mp hv
  refine mem_langPlus.mpr ⟨S₁ ++ S₂, ?_, by simp, ?_⟩
  · intro h; exact hne₁ (List.append_eq_nil_iff.mp h).1
  · intro y hy
    rcases List.mem_append.mp hy with hy₁ | hy₂
    · exact hS₁ y hy₁
    · exact hS₂ y hy₂

/-- `wordPow w n` has length `n * w.length`. -/
@[simp]
theorem length_wordPow {α : Type} (w : List α) (n : ℕ) :
    (wordPow w n).length = n * w.length := by
  induction n with
  | zero => simp [wordPow]
  | succ n ih => simp [wordPow, ih, Nat.succ_mul, Nat.add_comm]

/-- `wordPow w (m + n) = wordPow w m ++ wordPow w n`. -/
theorem wordPow_add {α : Type} (w : List α) (m n : ℕ) :
    wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp [wordPow]
  | succ m ih => simp [wordPow, Nat.succ_add, ih, List.append_assoc]

/-! ## Section 2: Closure Properties of Regular Languages -/

/-- Any `εNFA` over a finite state space recognizes a regular language. -/
theorem isRegular_of_εNFA {α σ : Type} [Fintype σ] (M : εNFA α σ) :
    M.accepts.IsRegular := by
  classical
  refine ⟨Set σ, inferInstance, M.toNFA.toDFA, ?_⟩
  rw [NFA.toDFA_correct, εNFA.toNFA_correct]

/-- Reducing `Option` over `w.map some` recovers `w`. -/
private theorem reduceOption_map_some {α : Type} (w : List α) :
    (w.map some).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a ws ih => simp [List.reduceOption_cons_of_some, ih]

/-- The empty language `0` is regular. -/
theorem isRegular_zero (α : Type) : Language.IsRegular (0 : Language α) := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩
  ext w; simp [DFA.mem_accepts]

/-- The universal language `Set.univ` is regular. -/
theorem isRegular_univ (α : Type) : Language.IsRegular (Set.univ : Language α) := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), Set.univ⟩, ?_⟩
  ext w
  exact ⟨fun _ => trivial, fun _ => trivial⟩

/-- The empty-word singleton language `1 = {[]}` is regular. -/
theorem isRegular_one (α : Type) : Language.IsRegular (1 : Language α) := by
  refine ⟨Bool, inferInstance, ⟨fun _ _ => false, true, {true}⟩, ?_⟩
  ext w
  cases w with
  | nil => simp [DFA.mem_accepts]
  | cons a ws =>
    have hfalse : ∀ u : List α,
        (DFA.mk (fun (_ : Bool) (_ : α) => false) true {true}).evalFrom false u = false := by
      intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
    simp [DFA.mem_accepts, DFA.eval, hfalse]

/-- The language of all nonempty words `{ w | w ≠ [] }` is regular. -/
theorem isRegular_nonempty (α : Type) :
    Language.IsRegular ({ w : List α | w ≠ [] } : Language α) := by
  have heq : ({ w : List α | w ≠ [] } : Language α) = (1 : Language α)ᶜ := by
    ext w
    change (w ≠ []) ↔ w ∉ (1 : Language α)
    simp
  rw [heq]
  exact (isRegular_one α).compl

/-- Every single-word language `{w}` is regular. -/
theorem isRegular_singleton {α : Type} (w : List α) :
    Language.IsRegular ({w} : Language α) := by
  classical
  let step : Option (Fin (w.length + 1)) → α → Option (Fin (w.length + 1))
    | none, _ => none
    | some i, a =>
      if hi : i.1 < w.length then
        if w[i.1]'hi = a then some ⟨i.1 + 1, by omega⟩ else none
      else none
  let D : DFA α (Option (Fin (w.length + 1))) :=
    ⟨step, some ⟨0, Nat.zero_lt_succ _⟩, {some ⟨w.length, Nat.lt_succ_self _⟩}⟩
  have hnone : ∀ u : List α, D.evalFrom none u = none := by
    intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
  have heval : ∀ (k : ℕ) (hk : k ≤ w.length) (u : List α),
      D.evalFrom (some ⟨k, Nat.lt_succ_of_le hk⟩) u =
        some ⟨w.length, Nat.lt_succ_self _⟩ ↔ u = w.drop k := by
    intro k hk u
    induction u generalizing k with
    | nil =>
      simp only [DFA.evalFrom_nil, Option.some.injEq, Fin.mk.injEq]
      constructor
      · intro h; subst h; simp
      · intro h
        have hlen := congr_arg List.length h
        simp only [List.length_nil, List.length_drop] at hlen
        omega
    | cons a us ih =>
      rw [DFA.evalFrom_cons]
      by_cases hlt : k < w.length
      · have hdrop : w.drop k = w[k]'hlt :: w.drop (k + 1) := by
          rw [← List.getElem_cons_drop hlt]
        by_cases ha : w[k]'hlt = a
        · have hstep : D.step (some ⟨k, Nat.lt_succ_of_le hk⟩) a =
              some ⟨k + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hlt)⟩ := by
            simp [D, step, hlt, ha]
          rw [hstep, ih (k + 1) (Nat.succ_le_of_lt hlt), hdrop, ha, List.cons.injEq]
          simp
        · have hstep : D.step (some ⟨k, Nat.lt_succ_of_le hk⟩) a = none := by
            simp [D, step, hlt, ha]
          rw [hstep, hnone, hdrop]
          simp only [reduceCtorEq, List.cons.injEq, false_iff, not_and]
          intro hEq
          exact absurd hEq.symm ha
      · have hkeq : k = w.length := by omega
        have hstep : D.step (some ⟨k, Nat.lt_succ_of_le hk⟩) a = none := by
          simp [D, step, hlt]
        rw [hstep, hnone, hkeq]
        simp
  refine ⟨Option (Fin (w.length + 1)), inferInstance, D, ?_⟩
  ext u
  change D.evalFrom (some ⟨0, Nat.zero_lt_succ _⟩) u =
    some ⟨w.length, Nat.lt_succ_self _⟩ ↔ u = w
  simpa using heval 0 (Nat.zero_le _) u

/-- Every finite set of words is a regular language. -/
theorem isRegular_finset {α : Type} (S : Finset (List α)) :
    Language.IsRegular ({ w : List α | w ∈ S } : Language α) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : ({ w : List α | w ∈ (∅ : Finset (List α)) } : Language α) = (0 : Language α) := by
      ext w; simp [Language.zero_def]
    rw [heq]
    exact isRegular_zero α
  | insert a S ha ih =>
    let Ls : Language α := { w : List α | w ∈ S }
    have heq : ({ w : List α | w ∈ insert a S } : Language α) = ({a} : Language α) + Ls := by
      ext w
      change w ∈ insert a S ↔ w = a ∨ w ∈ S
      simp
    rw [heq]
    exact (isRegular_singleton a).add ih

/-- Regular languages are closed under inverse homomorphisms. -/
theorem isRegular_invHom {α β : Type} (h : α → List β) {L : Language β}
    (hL : L.IsRegular) : (invHom h L).IsRegular := by
  obtain ⟨Q, hfin, D, hD⟩ := hL
  let D' : DFA α Q := ⟨fun q a => D.evalFrom q (h a), D.start, D.accept⟩
  have heval : ∀ (q : Q) (w : List α), D'.evalFrom q w = D.evalFrom q (homWord h w) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a ws ih =>
      simp only [DFA.evalFrom_cons, homWord_cons, DFA.evalFrom_of_append]
      exact ih (D.evalFrom q (h a))
  refine ⟨Q, hfin, D', ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval, heval, mem_invHom, ← hD, DFA.mem_accepts, DFA.eval]

/-- Regular languages are closed under concatenation. -/
theorem isRegular_mul {α : Type} {L₁ L₂ : Language α}
    (h₁ : L₁.IsRegular) (h₂ : L₂.IsRegular) : (L₁ * L₂).IsRegular := by
  classical
  obtain ⟨Q₁, hfin₁, D₁, hD₁⟩ := h₁
  obtain ⟨Q₂, hfin₂, D₂, hD₂⟩ := h₂
  let M : εNFA α (Q₁ ⊕ Q₂) :=
    { step := fun s o => match s, o with
        | Sum.inl q₁, some a => {Sum.inl (D₁.step q₁ a)}
        | Sum.inl q₁, none => if q₁ ∈ D₁.accept then {Sum.inr D₂.start} else ∅
        | Sum.inr q₂, some a => {Sum.inr (D₂.step q₂ a)}
        | Sum.inr _, none => ∅
      start := {Sum.inl D₁.start}
      accept := { s | ∃ q₂ ∈ D₂.accept, s = Sum.inr q₂ } }
  have hpath_inr : ∀ (q₂ : Q₂) (t : Q₁ ⊕ Q₂) (p : List (Option α)),
      M.IsPath (Sum.inr q₂) t p →
        ∃ w : List α, p = w.map some ∧ t = Sum.inr (D₂.evalFrom q₂ w) := by
    intro q₂ t p hp
    generalize hs : Sum.inr q₂ = s at hp
    induction hp generalizing q₂ with
    | nil _ => exact ⟨[], rfl, hs.symm⟩
    | cons t' s' u a p' hstep _ ih =>
      subst hs
      cases a with
      | none => simp [M] at hstep
      | some a =>
        simp only [M, Set.mem_singleton_iff] at hstep
        obtain ⟨w, rfl, rfl⟩ := ih (D₂.step q₂ a) hstep.symm
        exact ⟨a :: w, rfl, rfl⟩
  have hpath_inl_inr : ∀ (q₁ : Q₁) (q₂ : Q₂) (p : List (Option α)),
      M.IsPath (Sum.inl q₁) (Sum.inr q₂) p →
        ∃ (w₁ w₂ : List α), p.reduceOption = w₁ ++ w₂ ∧
          D₁.evalFrom q₁ w₁ ∈ D₁.accept ∧ D₂.evalFrom D₂.start w₂ = q₂ := by
    intro q₁ q₂ p hp
    generalize hs : Sum.inl q₁ = s at hp
    generalize ht : Sum.inr q₂ = t at hp
    induction hp generalizing q₁ q₂ with
    | nil _ => rw [← hs] at ht; cases ht
    | cons t' s' u a p' hstep hrest ih =>
      subst hs; subst ht
      cases a with
      | none =>
        simp only [M] at hstep
        split_ifs at hstep with hacc
        · simp only [Set.mem_singleton_iff] at hstep
          subst hstep
          obtain ⟨w₂, rfl, hq⟩ := hpath_inr D₂.start (Sum.inr q₂) p' hrest
          have hred : (none :: w₂.map some).reduceOption = w₂ := by
            rw [List.reduceOption_cons_of_none, reduceOption_map_some]
          exact ⟨[], w₂, hred, hacc, (Sum.inr.inj hq).symm⟩
        · cases hstep
      | some a =>
        simp only [M, Set.mem_singleton_iff] at hstep
        obtain ⟨w₁, w₂, hred, hacc, hev⟩ := ih (D₁.step q₁ a) q₂ hstep.symm rfl
        refine ⟨a :: w₁, w₂, ?_, hacc, hev⟩
        simp [List.reduceOption_cons_of_some, hred]
  have hbuild_inl : ∀ (q₁ : Q₁) (w : List α),
      M.IsPath (Sum.inl q₁) (Sum.inl (D₁.evalFrom q₁ w)) (w.map some) := by
    intro q₁ w
    induction w generalizing q₁ with
    | nil => exact εNFA.IsPath.nil _
    | cons a ws ih =>
      exact εNFA.IsPath.cons _ _ _ (some a) _ (by simp [M]) (ih (D₁.step q₁ a))
  have hbuild_inr : ∀ (q₂ : Q₂) (w : List α),
      M.IsPath (Sum.inr q₂) (Sum.inr (D₂.evalFrom q₂ w)) (w.map some) := by
    intro q₂ w
    induction w generalizing q₂ with
    | nil => exact εNFA.IsPath.nil _
    | cons a ws ih =>
      exact εNFA.IsPath.cons _ _ _ (some a) _ (by simp [M]) (ih (D₂.step q₂ a))
  have hacc_eq : M.accepts = L₁ * L₂ := by
    ext x
    rw [εNFA.mem_accepts_iff_exists_path, Language.mem_mul, ← hD₁, ← hD₂]
    constructor
    · rintro ⟨s₁, s₂, p, hs₁, ⟨q₂, hq₂, rfl⟩, rfl, hp⟩
      simp only [M, Set.mem_singleton_iff] at hs₁
      subst hs₁
      obtain ⟨w₁, w₂, hred, hacc₁, hq₂eq⟩ := hpath_inl_inr D₁.start q₂ p hp
      refine ⟨w₁, hacc₁, w₂, ?_, hred.symm⟩
      change D₂.evalFrom D₂.start w₂ ∈ D₂.accept
      rwa [hq₂eq]
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      refine ⟨Sum.inl D₁.start, Sum.inr (D₂.eval w₂),
        w₁.map some ++ [none] ++ w₂.map some, rfl, ⟨D₂.eval w₂, hw₂, rfl⟩, ?_, ?_⟩
      · simp [List.reduceOption_append, reduceOption_map_some]
      · refine (εNFA.isPath_append (M := M)).mpr ⟨Sum.inr D₂.start, ?_, hbuild_inr D₂.start w₂⟩
        refine (εNFA.isPath_append (M := M)).mpr ⟨Sum.inl (D₁.eval w₁), hbuild_inl D₁.start w₁, ?_⟩
        rw [εNFA.isPath_singleton]
        change Sum.inr D₂.start ∈ if D₁.eval w₁ ∈ D₁.accept then {Sum.inr D₂.start} else ∅
        have hacc₁ : D₁.eval w₁ ∈ D₁.accept := hw₁
        simp [hacc₁]
  rw [← hacc_eq]
  exact isRegular_of_εNFA M

/-- Regular languages are closed under Kleene star. -/
theorem isRegular_kstar {α : Type} {L : Language α} (hL : L.IsRegular) :
    L∗.IsRegular := by
  classical
  obtain ⟨Q, hfin, D, hD⟩ := hL
  let M : εNFA α (Option Q) :=
    { step := fun s o => match s, o with
        | none, none => {some D.start}
        | none, some _ => ∅
        | some q, some a => {some (D.step q a)}
        | some q, none => if q ∈ D.accept then {none} else ∅
      start := {none}
      accept := {none} }
  have hsound_some : ∀ (q : Q) (p : List (Option α)),
      M.IsPath (some q) none p →
        ∃ (w : List α) (S : List (List α)),
          p.reduceOption = w ++ S.flatten ∧ D.evalFrom q w ∈ D.accept ∧
            ∀ y ∈ S, y ∈ D.accepts := by
    intro q p hp
    suffices ∀ (s t : Option Q) (p : List (Option α)), M.IsPath s t p → t = none →
        (match s with
        | none => ∃ S : List (List α), p.reduceOption = S.flatten ∧ ∀ y ∈ S, y ∈ D.accepts
        | some q => ∃ (w : List α) (S : List (List α)),
            p.reduceOption = w ++ S.flatten ∧ D.evalFrom q w ∈ D.accept ∧
              ∀ y ∈ S, y ∈ D.accepts) by
      exact this (some q) none p hp rfl
    intro s t p hp ht
    induction hp with
    | nil s =>
      subst ht
      exact ⟨[], by simp, fun _ h => by cases h⟩
    | cons t' s' u a p' hstep _ ih =>
      subst ht
      have ih' := ih rfl
      cases s' with
      | none =>
        cases a with
        | some _ => simp [M] at hstep
        | none =>
          simp only [M, Set.mem_singleton_iff] at hstep
          subst hstep
          obtain ⟨w, S, hred, hacc, hS⟩ := ih'
          refine ⟨w :: S, ?_, ?_⟩
          · simp [List.reduceOption_cons_of_none, hred]
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hacc
            · exact hS y hy'
      | some q' =>
        cases a with
        | some a =>
          simp only [M, Set.mem_singleton_iff] at hstep
          subst hstep
          obtain ⟨w, S, hred, hacc, hS⟩ := ih'
          refine ⟨a :: w, S, ?_, hacc, hS⟩
          simp [List.reduceOption_cons_of_some, hred]
        | none =>
          simp only [M] at hstep
          split_ifs at hstep with hq'
          · simp only [Set.mem_singleton_iff] at hstep
            subst hstep
            obtain ⟨S, hred, hS⟩ := ih'
            exact ⟨[], S, by simp [List.reduceOption_cons_of_none, hred], hq', hS⟩
          · cases hstep
  have hsound_none : ∀ (p : List (Option α)),
      M.IsPath none none p → p.reduceOption ∈ D.accepts∗ := by
    intro p hp
    cases hp with
    | nil => exact Language.nil_mem_kstar _
    | cons t' _ _ a p' hstep hrest =>
      cases a with
      | some _ => simp [M] at hstep
      | none =>
        simp only [M, Set.mem_singleton_iff] at hstep
        subst hstep
        obtain ⟨w, S, hred, hacc, hS⟩ := hsound_some D.start p' hrest
        refine ⟨w :: S, ?_, ?_⟩
        · simp [List.reduceOption_cons_of_none, hred]
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hacc
          · exact hS y hy'
  have hbuild_some : ∀ (q : Q) (w : List α),
      M.IsPath (some q) (some (D.evalFrom q w)) (w.map some) := by
    intro q w
    induction w generalizing q with
    | nil => exact εNFA.IsPath.nil _
    | cons a ws ih =>
      exact εNFA.IsPath.cons _ _ _ (some a) _ (by simp [M]) (ih (D.step q a))
  have hbuild_word : ∀ (w : List α), w ∈ D.accepts →
      ∃ p : List (Option α), p.reduceOption = w ∧ M.IsPath none none p := by
    intro w hw
    refine ⟨[none] ++ w.map some ++ [none],
      by simp [List.reduceOption_append, reduceOption_map_some], ?_⟩
    refine (εNFA.isPath_append (M := M)).mpr ⟨some (D.eval w), ?_, ?_⟩
    · refine (εNFA.isPath_append (M := M)).mpr ⟨some D.start, ?_, hbuild_some D.start w⟩
      rw [εNFA.isPath_singleton]; simp [M]
    · rw [εNFA.isPath_singleton]
      change none ∈ if D.eval w ∈ D.accept then {none} else ∅
      have hacc : D.eval w ∈ D.accept := hw
      simp [hacc]
  have hacc_eq : M.accepts = L∗ := by
    ext x
    rw [εNFA.mem_accepts_iff_exists_path, ← hD]
    constructor
    · rintro ⟨s₁, s₂, p, hs₁, hs₂, rfl, hp⟩
      simp only [M, Set.mem_singleton_iff] at hs₁ hs₂
      subst hs₁; subst hs₂
      exact hsound_none p hp
    · rintro ⟨S, rfl, hS⟩
      induction S with
      | nil =>
        exact ⟨none, none, [], rfl, rfl, rfl, εNFA.IsPath.nil none⟩
      | cons w S' ih =>
        obtain ⟨p₁, hp₁red, hp₁⟩ := hbuild_word w (hS w List.mem_cons_self)
        obtain ⟨s₁, s₂, p₂, hs₁, hs₂, hp₂red, hp₂⟩ :=
          ih (fun y hy => hS y (List.mem_cons_of_mem w hy))
        simp only [M, Set.mem_singleton_iff] at hs₁ hs₂
        subst hs₁; subst hs₂
        refine ⟨none, none, p₁ ++ p₂, rfl, rfl, ?_, ?_⟩
        · rw [List.reduceOption_append, hp₁red, hp₂red, List.flatten_cons]
        · exact (εNFA.isPath_append (M := M)).mpr ⟨none, hp₁, hp₂⟩
  rw [← hacc_eq]
  exact isRegular_of_εNFA M

/-- Regular languages are closed under positive Kleene closure `langPlus`. -/
theorem isRegular_langPlus {α : Type} {L : Language α} (hL : L.IsRegular) :
    (langPlus L).IsRegular :=
  isRegular_mul hL (isRegular_kstar hL)

/-- Regular languages over finite alphabets are closed under arbitrary homomorphisms. -/
theorem isRegular_homImg {α β : Type} [Fintype α] (h : α → List β) {L : Language α}
    (hL : L.IsRegular) : (homImg h L).IsRegular := by
  classical
  obtain ⟨Q, hfinQ, D, hD⟩ := hL
  let SubState := Q ⊕ (Q × (a : α) × Fin (h a).length)
  let M : εNFA β SubState :=
    { step := fun s o => match s, o with
        | Sum.inl q, none =>
          { t | ∃ a : α,
              (h a = [] ∧ t = Sum.inl (D.step q a)) ∨
              (∃ hne : 0 < (h a).length, t = Sum.inr (q, ⟨a, ⟨0, hne⟩⟩)) }
        | Sum.inl _, some _ => ∅
        | Sum.inr _, none => ∅
        | Sum.inr (q, ⟨a, i⟩), some b =>
          if (h a).get i = b then
            if hi : i.1 + 1 < (h a).length then
              {Sum.inr (q, ⟨a, ⟨i.1 + 1, hi⟩⟩)}
            else
              {Sum.inl (D.step q a)}
          else ∅
      start := {Sum.inl D.start}
      accept := { s | ∃ q ∈ D.accept, s = Sum.inl q } }
  have hsound_inr : ∀ (q : Q) (a : α) (i : Fin (h a).length) (qf : Q)
      (p : List (Option β)),
      M.IsPath (Sum.inr (q, ⟨a, i⟩)) (Sum.inl qf) p →
        ∃ (p_rest : List (Option β)),
          p.reduceOption = (h a).drop i.1 ++ p_rest.reduceOption ∧
          M.IsPath (Sum.inl (D.step q a)) (Sum.inl qf) p_rest ∧
          p_rest.length < p.length := by
    intro q a i qf p hp
    have hrem : ∀ (k : ℕ) (i : Fin (h a).length) (p : List (Option β)),
        (h a).length - i.1 = k →
        M.IsPath (Sum.inr (q, ⟨a, i⟩)) (Sum.inl qf) p →
          ∃ (p_rest : List (Option β)),
            p.reduceOption = (h a).drop i.1 ++ p_rest.reduceOption ∧
            M.IsPath (Sum.inl (D.step q a)) (Sum.inl qf) p_rest ∧
            p_rest.length < p.length := by
      intro k
      induction k with
      | zero =>
        intro i _ hk _
        omega
      | succ k ih =>
        intro i p hk hp
        cases hp with
        | cons t' _ _ o p' hstep hrest =>
          cases o with
          | none => simp [M] at hstep
          | some b =>
            simp only [M] at hstep
            split_ifs at hstep with hb hi
            · simp only [Set.mem_singleton_iff] at hstep
              subst hstep
              have hk' : (h a).length - (i.1 + 1) = k := by omega
              obtain ⟨p_rest, hred, hpath, hlen⟩ := ih ⟨i.1 + 1, hi⟩ p' hk' hrest
              refine ⟨p_rest, ?_, hpath, by simp; omega⟩
              rw [List.reduceOption_cons_of_some, hred, ← hb]
              have hdrop : (h a).drop i.1 = (h a).get i :: (h a).drop (i.1 + 1) := by
                rw [← List.getElem_cons_drop i.isLt]; rfl
              rw [hdrop, List.cons_append]
            · simp only [Set.mem_singleton_iff] at hstep
              subst hstep
              refine ⟨p', ?_, hrest, by simp⟩
              rw [List.reduceOption_cons_of_some, ← hb]
              have hlast : i.1 + 1 = (h a).length := by omega
              have hdrop : (h a).drop i.1 = [(h a).get i] := by
                have hd := List.getElem_cons_drop i.isLt
                have hnil : (h a).drop (i.1 + 1) = [] := by rw [hlast]; simp
                rw [hnil] at hd
                exact hd.symm
              rw [hdrop, List.singleton_append]
            · cases hstep
    exact hrem ((h a).length - i.1) i p rfl hp
  have hsound : ∀ (n : ℕ) (p : List (Option β)), p.length ≤ n →
      ∀ (q qf : Q), M.IsPath (Sum.inl q) (Sum.inl qf) p →
        ∃ w : List α, homWord h w = p.reduceOption ∧ D.evalFrom q w = qf := by
    intro n
    induction n with
    | zero =>
      intro p hp q qf hpath
      cases p with
      | nil =>
        have hq := Sum.inl.inj hpath.eq_of_nil
        exact ⟨[], rfl, hq⟩
      | cons _ _ => simp at hp
    | succ n ih =>
      intro p hp q qf hpath
      cases hpath with
      | nil => exact ⟨[], rfl, rfl⟩
      | cons t' _ _ o p' hstep hrest =>
        cases o with
        | some _ => simp [M] at hstep
        | none =>
          simp only [M] at hstep
          rcases hstep with ⟨a, ⟨ha_nil, rfl⟩ | ⟨hne, rfl⟩⟩
          · have hp' : p'.length ≤ n := by simp at hp; omega
            obtain ⟨w, hw, hev⟩ := ih p' hp' (D.step q a) qf hrest
            refine ⟨a :: w, ?_, hev⟩
            simp [List.reduceOption_cons_of_none, ha_nil, hw]
          · obtain ⟨p_rest, hred, hpath', hlen⟩ := hsound_inr q a ⟨0, hne⟩ qf p' hrest
            have hpr : p_rest.length ≤ n := by simp at hp; omega
            obtain ⟨w, hw, hev⟩ := ih p_rest hpr (D.step q a) qf hpath'
            refine ⟨a :: w, ?_, hev⟩
            rw [List.reduceOption_cons_of_none, hred, List.drop_zero, homWord_cons, hw]
  have hbuild_suffix : ∀ (q : Q) (a : α) (k : ℕ) (i : Fin (h a).length),
      (h a).length - i.1 = k →
      M.IsPath (Sum.inr (q, ⟨a, i⟩)) (Sum.inl (D.step q a)) (((h a).drop i.1).map some) := by
    intro q a k
    induction k with
    | zero => intro i hk; omega
    | succ k ih =>
      intro i hk
      have hdrop : (h a).drop i.1 = (h a).get i :: (h a).drop (i.1 + 1) := by
        rw [← List.getElem_cons_drop i.isLt]; rfl
      rw [hdrop, List.map_cons]
      by_cases hi : i.1 + 1 < (h a).length
      · have hk' : (h a).length - (i.1 + 1) = k := by omega
        refine εNFA.IsPath.cons (Sum.inr (q, ⟨a, ⟨i.1 + 1, hi⟩⟩)) _ _ (some ((h a).get i)) _
          ?_ (ih ⟨i.1 + 1, hi⟩ hk')
        simp [M, hi]
      · have hnil : (h a).drop (i.1 + 1) = [] := by
          have : (h a).length ≤ i.1 + 1 := by omega
          exact List.drop_eq_nil_of_le this
        rw [hnil, List.map_nil]
        refine εNFA.IsPath.cons (Sum.inl (D.step q a)) _ _ (some ((h a).get i)) _ ?_
          (εNFA.IsPath.nil _)
        simp [M, hi]
  have hbuild_step : ∀ (q : Q) (a : α),
      M.IsPath (Sum.inl q) (Sum.inl (D.step q a)) (none :: (h a).map some) := by
    intro q a
    by_cases hne : 0 < (h a).length
    · refine εNFA.IsPath.cons (Sum.inr (q, ⟨a, ⟨0, hne⟩⟩)) _ _ none _ ?_ ?_
      · exact ⟨a, Or.inr ⟨hne, rfl⟩⟩
      · simpa using hbuild_suffix q a (h a).length ⟨0, hne⟩ (by simp)
    · have ha_nil : h a = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [ha_nil, List.map_nil]
      refine εNFA.IsPath.cons (Sum.inl (D.step q a)) _ _ none _ ?_ (εNFA.IsPath.nil _)
      exact ⟨a, Or.inl ⟨ha_nil, rfl⟩⟩
  have hbuild_word : ∀ (q : Q) (w : List α),
      ∃ p : List (Option β), p.reduceOption = homWord h w ∧
        M.IsPath (Sum.inl q) (Sum.inl (D.evalFrom q w)) p := by
    intro q w
    induction w generalizing q with
    | nil => exact ⟨[], rfl, εNFA.IsPath.nil _⟩
    | cons a ws ih =>
      obtain ⟨p₂, hp₂red, hp₂⟩ := ih (D.step q a)
      refine ⟨(none :: (h a).map some) ++ p₂, ?_, ?_⟩
      · rw [List.reduceOption_append, List.reduceOption_cons_of_none, reduceOption_map_some,
          hp₂red, homWord_cons]
      · exact (εNFA.isPath_append (M := M)).mpr ⟨Sum.inl (D.step q a), hbuild_step q a, hp₂⟩
  have hacc_eq : M.accepts = homImg h L := by
    ext y
    rw [εNFA.mem_accepts_iff_exists_path, mem_homImg, ← hD]
    constructor
    · rintro ⟨s₁, s₂, p, hs₁, ⟨qf, hqf, rfl⟩, rfl, hp⟩
      simp only [M, Set.mem_singleton_iff] at hs₁
      subst hs₁
      obtain ⟨w, hw, hev⟩ := hsound p.length p le_rfl D.start qf hp
      refine ⟨w, ?_, hw⟩
      change D.evalFrom D.start w ∈ D.accept
      rwa [hev]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hpred, hp⟩ := hbuild_word D.start w
      exact ⟨Sum.inl D.start, Sum.inl (D.eval w), p, rfl, ⟨D.eval w, hw, rfl⟩, hpred, hp⟩
  rw [← hacc_eq]
  exact isRegular_of_εNFA M

/-! ## Section 3: Concrete Finite-State `a`-Transducers and GSMs -/

/-- A single transition of a finite-state `a`-transducer: from state `src`, reading
input word `inp : List α`, emitting output word `out : List β`, and moving to `dst`. -/
structure ATransition (Q α β : Type) where
  -- Source state.
  src : Q
  -- Finite input word consumed by this transition.
  inp : List α
  -- Finite output word emitted by this transition.
  out : List β
  -- Target state.
  dst : Q
  deriving DecidableEq, Repr

/-- A finite-state `a`-transducer (Ginsburg–Greibach 1969, Definition 1.2) with finite
state space `Q`, initial state `start`, Boolean accepting predicate `accept`, and finite
transition list `trans`. -/
structure ATransducer (α β : Type) where
  -- Finite state space.
  Q : Type
  -- Finiteness witness for `Q`.
  [finQ : Fintype Q]
  -- Decidable equality on `Q`.
  [decQ : DecidableEq Q]
  -- Initial state.
  start : Q
  -- Accepting state predicate.
  accept : Q → Bool
  -- Finite list of transitions.
  trans : List (ATransition Q α β)

attribute [instance] ATransducer.finQ ATransducer.decQ

namespace ATransducer

/-- Multi-step run relation of an `a`-transducer `M`: `M.Run q₁ q₂ u v` means `M` can
transition from `q₁` to `q₂` while consuming `u` and emitting `v`. -/
inductive Run {α β : Type} (M : ATransducer α β) : M.Q → M.Q → List α → List β → Prop
  | nil (q : M.Q) : Run M q q [] []
  | step {q₁ q₂ q₃ : M.Q} {u₁ u₂ : List α} {v₁ v₂ : List β}
      (ht : ⟨q₁, u₁, v₁, q₂⟩ ∈ M.trans) (hr : Run M q₂ q₃ u₂ v₂) :
      Run M q₁ q₃ (u₁ ++ u₂) (v₁ ++ v₂)

/-- Concatenation (transitivity) of `a`-transducer runs. -/
theorem Run.trans {α β : Type} {M : ATransducer α β}
    {q₁ q₂ q₃ : M.Q} {u₁ u₂ : List α} {v₁ v₂ : List β}
    (h₁ : M.Run q₁ q₂ u₁ v₁) (h₂ : M.Run q₂ q₃ u₂ v₂) :
    M.Run q₁ q₃ (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step ht _ ih =>
    rw [List.append_assoc, List.append_assoc]
    exact Run.step ht (ih h₂)

/-- Single-transition run constructor. -/
theorem Run.single {α β : Type} {M : ATransducer α β}
    {t : ATransition M.Q α β} (ht : t ∈ M.trans) :
    M.Run t.src t.dst t.inp t.out := by
  simpa using Run.step (u₂ := []) (v₂ := []) ht (Run.nil t.dst)

/-- The language transduction `M(L)` induced by an `a`-transducer `M`. -/
def transduce {α β : Type} (M : ATransducer α β) (L : Language α) : Language β :=
  { v | ∃ u ∈ L, ∃ qf : M.Q, M.accept qf = true ∧ M.Run M.start qf u v }

/-- Membership characterization for `M.transduce L`. -/
@[simp]
theorem mem_transduce {α β : Type} (M : ATransducer α β) (L : Language α) (v : List β) :
    v ∈ M.transduce L ↔ ∃ u ∈ L, ∃ qf : M.Q, M.accept qf = true ∧ M.Run M.start qf u v :=
  Iff.rfl

/-- An `a`-transducer is non-erasing (`ε`-free) if every transition emits a nonempty word. -/
def IsNonErasing {α β : Type} (M : ATransducer α β) : Prop :=
  ∀ t ∈ M.trans, t.out ≠ []

/-- Executable verification of a candidate transition-index path in an `a`-transducer,
returning `some (input, output)` if the path is valid and ends in an accepting state. -/
def execPath {α β : Type} (M : ATransducer α β) (path : List (Fin M.trans.length)) :
    Option (List α × List β) :=
  let rec go (q : M.Q) (accIn : List α) (accOut : List β) :
      List (Fin M.trans.length) → Option (List α × List β)
    | [] => if M.accept q then some (accIn, accOut) else none
    | i :: is =>
      let t := M.trans.get i
      if t.src = q then go t.dst (accIn ++ t.inp) (accOut ++ t.out) is else none
  go M.start [] [] path

-- Soundness of the executable path verifier `execPath.go` with respect to `M.Run`.
private theorem execPath_go_sound {α β : Type} (M : ATransducer α β)
    (q : M.Q) (accIn : List α) (accOut : List β)
    (path : List (Fin M.trans.length)) (u : List α) (v : List β)
    (h : execPath.go M q accIn accOut path = some (u, v)) :
    ∃ (u' : List α) (v'' : List β),
      u = accIn ++ u' ∧ v = accOut ++ v'' ∧
        ∃ qf, M.accept qf = true ∧ M.Run q qf u' v'' := by
  induction path generalizing q accIn accOut with
  | nil =>
    simp only [execPath.go] at h
    split_ifs at h with hacc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], [], by simp, by simp, q, hacc, Run.nil q⟩
  | cons i is ih =>
    simp only [execPath.go] at h
    split_ifs at h with hsrc
    · obtain ⟨u', v'', hu, hv, qf, hacc, hrun⟩ := ih _ _ _ h
      refine ⟨(M.trans.get i).inp ++ u', (M.trans.get i).out ++ v'', ?_, ?_, qf, hacc, ?_⟩
      · simpa [List.append_assoc] using hu
      · simpa [List.append_assoc] using hv
      · have ht : ⟨q, (M.trans.get i).inp, (M.trans.get i).out, (M.trans.get i).dst⟩ ∈ M.trans := by
          rw [← hsrc]
          exact List.get_mem M.trans i
        exact Run.step ht hrun

/-- If `M.execPath path = some (u, v)`, then `M` has an accepting run on `(u, v)`. -/
theorem execPath_sound {α β : Type} (M : ATransducer α β)
    (path : List (Fin M.trans.length)) (u : List α) (v : List β)
    (h : M.execPath path = some (u, v)) :
    ∃ qf : M.Q, M.accept qf = true ∧ M.Run M.start qf u v := by
  obtain ⟨u', v'', hu, hv, qf, hacc, hrun⟩ := execPath_go_sound M M.start [] [] path u v h
  simp only [List.nil_append] at hu hv
  subst hu; subst hv
  exact ⟨qf, hacc, hrun⟩

end ATransducer

/-- An `ε`-free (non-erasing) `a`-transducer, bundled with its non-erasing proof. -/
structure NonErasingATransducer (α β : Type) extends ATransducer α β where
  -- Every transition emits a nonempty output word.
  nonErasing : toATransducer.IsNonErasing

/-- A deterministic Generalized Sequential Machine (GSM) over input alphabet `α` and
output alphabet `β`, reading one input symbol per step and emitting a finite output word. -/
structure GSM (α β : Type) where
  -- Finite state space.
  Q : Type
  -- Finiteness witness for `Q`.
  [finQ : Fintype Q]
  -- Decidable equality on `Q`.
  [decQ : DecidableEq Q]
  -- Initial state.
  start : Q
  -- Accepting state predicate.
  accept : Q → Bool
  -- Deterministic state transition function.
  step : Q → α → Q
  -- Output word emitted on each `(state, input symbol)` pair.
  out : Q → α → List β

attribute [instance] GSM.finQ GSM.decQ

namespace GSM

/-- State reached by GSM `G` starting from `q` on input `w`. -/
def evalState {α β : Type} (G : GSM α β) : G.Q → List α → G.Q
  | q, [] => q
  | q, a :: ws => evalState G (G.step q a) ws

/-- Output word emitted by GSM `G` starting from `q` on input `w`. -/
def evalOut {α β : Type} (G : GSM α β) : G.Q → List α → List β
  | _, [] => []
  | q, a :: ws => G.out q a ++ evalOut G (G.step q a) ws

/-- The language transduction induced by a deterministic GSM `G`. -/
def transduce {α β : Type} (G : GSM α β) (L : Language α) : Language β :=
  { v | ∃ u ∈ L, G.accept (G.evalState G.start u) = true ∧ G.evalOut G.start u = v }

/-- A GSM is non-erasing (`ε`-free) if every step emits a nonempty word. -/
def IsNonErasing {α β : Type} (G : GSM α β) : Prop :=
  ∀ (q : G.Q) (a : α), G.out q a ≠ []

/-- Every GSM over a finite input alphabet embeds faithfully as an `ATransducer`. -/
noncomputable def toATransducer {α β : Type} [Fintype α] (G : GSM α β) : ATransducer α β where
  Q := G.Q
  start := G.start
  accept := G.accept
  trans := ((Finset.univ : Finset G.Q) ×ˢ (Finset.univ : Finset α)).toList.map
    (fun qa => ⟨qa.1, [qa.2], G.out qa.1 qa.2, G.step qa.1 qa.2⟩)

/-- Run characterization of `G.toATransducer`: runs coincide with deterministic GSM
execution `evalState` / `evalOut`. -/
theorem toATransducer_run_iff {α β : Type} [Fintype α] (G : GSM α β)
    (q₁ q₂ : G.toATransducer.Q) (u : List α) (v : List β) :
    G.toATransducer.Run q₁ q₂ u v ↔ G.evalState q₁ u = q₂ ∧ G.evalOut q₁ u = v := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨rfl, rfl⟩
    | @step q₁' q₂' q₃' u₁ u₂ v₁ v₂ ht _ ih =>
      have ht' := List.mem_map.mp ht
      rcases ht' with ⟨⟨q', a⟩, _, heq⟩
      cases heq
      obtain ⟨hst, hout⟩ := ih
      exact ⟨hst, by simp [evalOut, hout]⟩
  · rintro ⟨rfl, rfl⟩
    induction u generalizing q₁ with
    | nil => exact ATransducer.Run.nil q₁
    | cons a us ih =>
      have hmem : (q₁, a) ∈ ((Finset.univ : Finset G.Q) ×ˢ (Finset.univ : Finset α)).toList :=
        Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      have ht : (⟨q₁, [a], G.out q₁ a, G.step q₁ a⟩ : ATransition G.toATransducer.Q α β) ∈
          G.toATransducer.trans :=
        List.mem_map.mpr ⟨(q₁, a), hmem, rfl⟩
      exact ATransducer.Run.step ht (ih (G.step q₁ a))

/-- `G.toATransducer` induces the exact same language transduction as `G`. -/
theorem toATransducer_transduce {α β : Type} [Fintype α] (G : GSM α β) (L : Language α) :
    G.toATransducer.transduce L = G.transduce L := by
  ext v
  simp only [ATransducer.mem_transduce, transduce]
  constructor
  · rintro ⟨u, hu, qf, hacc, hr⟩
    obtain ⟨hst, hout⟩ := (toATransducer_run_iff G G.start qf u v).mp hr
    exact ⟨u, hu, hst ▸ hacc, hout⟩
  · rintro ⟨u, hu, hacc, rfl⟩
    exact ⟨u, hu, G.evalState G.start u, hacc,
      (toATransducer_run_iff G G.start (G.evalState G.start u) u (G.evalOut G.start u)).mpr
        ⟨rfl, rfl⟩⟩

/-- A non-erasing GSM embeds as a non-erasing `a`-transducer. -/
theorem toATransducer_isNonErasing {α β : Type} [Fintype α] {G : GSM α β}
    (hne : G.IsNonErasing) : G.toATransducer.IsNonErasing := by
  intro t ht
  obtain ⟨⟨q, a⟩, _, rfl⟩ := List.mem_map.mp ht
  exact hne q a

end GSM

/-! ## Section 4: Trio, Semi-AFL, and AFL Axioms (Ginsburg–Greibach–Hopcroft 1969) -/

/-- A **Trio** (also called a *cone*): a language family closed over finite alphabets under
`ε`-free homomorphisms, inverse homomorphisms, and intersection with regular languages. -/
structure IsTrio (ℱ : LangFamily) : Prop where
  -- Closure under `ε`-free (non-erasing) homomorphisms.
  closed_nonErasingHom : ∀ {α β : Type} [Fintype α] [Fintype β]
    (h : α → List β), IsNonErasing h → ∀ L : Language α, ℱ L → ℱ (homImg h L)
  -- Closure under arbitrary inverse homomorphisms.
  closed_invHom : ∀ {α β : Type} [Fintype α] [Fintype β]
    (h : α → List β) (L : Language β), ℱ L → ℱ (invHom h L)
  -- Closure under intersection with regular languages.
  closed_interReg : ∀ {α : Type} [Fintype α]
    (L R : Language α), ℱ L → R.IsRegular → ℱ (L ⊓ R)

/-- A **Full Trio** (also called a *full cone*): a language family closed over finite
alphabets under arbitrary homomorphisms, inverse homomorphisms, and regular intersection. -/
structure IsFullTrio (ℱ : LangFamily) : Prop where
  -- Closure under arbitrary (possibly erasing) homomorphisms.
  closed_hom : ∀ {α β : Type} [Fintype α] [Fintype β]
    (h : α → List β) (L : Language α), ℱ L → ℱ (homImg h L)
  -- Closure under arbitrary inverse homomorphisms.
  closed_invHom : ∀ {α β : Type} [Fintype α] [Fintype β]
    (h : α → List β) (L : Language β), ℱ L → ℱ (invHom h L)
  -- Closure under intersection with regular languages.
  closed_interReg : ∀ {α : Type} [Fintype α]
    (L R : Language α), ℱ L → R.IsRegular → ℱ (L ⊓ R)

/-- Every Full Trio is in particular a Trio. -/
theorem IsFullTrio.toIsTrio {ℱ : LangFamily} (h : IsFullTrio ℱ) : IsTrio ℱ where
  closed_nonErasingHom := fun f _ L hL => h.closed_hom f L hL
  closed_invHom := h.closed_invHom
  closed_interReg := h.closed_interReg

/-- A **Semi-AFL**: a Trio closed under binary union. -/
structure IsSemiAFL (ℱ : LangFamily) : Prop extends IsTrio ℱ where
  -- Closure under binary union.
  closed_union : ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ + L₂)

/-- A **Full Semi-AFL**: a Full Trio closed under binary union. -/
structure IsFullSemiAFL (ℱ : LangFamily) : Prop extends IsFullTrio ℱ where
  -- Closure under binary union.
  closed_union : ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ + L₂)

/-- Every Full Semi-AFL is a Semi-AFL. -/
theorem IsFullSemiAFL.toIsSemiAFL {ℱ : LangFamily} (h : IsFullSemiAFL ℱ) : IsSemiAFL ℱ where
  toIsTrio := h.toIsFullTrio.toIsTrio
  closed_union := h.closed_union

/-- An **AFL** (Abstract Family of Languages): a Trio closed under binary union,
concatenation, and positive Kleene closure `langPlus`. -/
structure IsAFL (ℱ : LangFamily) : Prop extends IsSemiAFL ℱ where
  -- Closure under language concatenation.
  closed_concat : ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ * L₂)
  -- Closure under positive Kleene closure `+`.
  closed_plus : ∀ {α : Type} [Fintype α] (L : Language α), ℱ L → ℱ (langPlus L)

/-- A **Full AFL**: a Full Trio closed under binary union, concatenation, and full Kleene
star `∗` (hence also positive Kleene closure `+`). -/
structure IsFullAFL (ℱ : LangFamily) : Prop extends IsFullSemiAFL ℱ where
  -- Closure under language concatenation.
  closed_concat : ∀ {α : Type} [Fintype α] (L₁ L₂ : Language α), ℱ L₁ → ℱ L₂ → ℱ (L₁ * L₂)
  -- Closure under Kleene star `∗`.
  closed_kstar : ∀ {α : Type} [Fintype α] (L : Language α), ℱ L → ℱ L∗

/-- Every Full AFL is closed under positive Kleene closure `langPlus`. -/
theorem IsFullAFL.closed_plus {ℱ : LangFamily} (h : IsFullAFL ℱ) {α : Type} [Fintype α]
    (L : Language α) (hL : ℱ L) : ℱ (langPlus L) :=
  h.closed_concat L L∗ hL (h.closed_kstar L hL)

/-- Every Full AFL is an AFL. -/
theorem IsFullAFL.toIsAFL {ℱ : LangFamily} (h : IsFullAFL ℱ) : IsAFL ℱ where
  toIsSemiAFL := h.toIsFullSemiAFL.toIsSemiAFL
  closed_concat := h.closed_concat
  closed_plus := fun L hL => h.closed_plus L hL

/-! ## Section 5: Constructive Bimorphism Factorization and Flagship Lemma 1 -/

/-- Explicit DFA over the finite transition-index alphabet `Fin M.trans.length` accepting
exact sequences of transitions forming an accepting path in `M` from `M.start`. -/
def validPathDFA {α β : Type} (M : ATransducer α β) :
    DFA (Fin M.trans.length) (Option M.Q) where
  step := fun s i => match s with
    | none => none
    | some q => if (M.trans.get i).src = q then some (M.trans.get i).dst else none
  start := some M.start
  accept := { s | ∃ q, s = some q ∧ M.accept q = true }

/-- The regular language of valid accepting transition-index paths of `M`. -/
def validPathLang {α β : Type} (M : ATransducer α β) : Language (Fin M.trans.length) :=
  (validPathDFA M).accepts

/-- `validPathLang M` is regular for every finite-state `a`-transducer `M`. -/
theorem validPathLang_isRegular {α β : Type} (M : ATransducer α β) :
    (validPathLang M).IsRegular :=
  ⟨Option M.Q, inferInstance, validPathDFA M, rfl⟩

/-- Once `validPathDFA M` enters the dead state `none`, it stays in `none`. -/
private theorem validPathDFA_evalFrom_none {α β : Type} (M : ATransducer α β)
    (is : List (Fin M.trans.length)) :
    (validPathDFA M).evalFrom none is = none := by
  induction is with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Every transition-index path evaluated by `validPathDFA M` from `some q` to `some qf`
induces a genuine `a`-transducer run `M.Run q qf (homWord inp is) (homWord out is)`. -/
private theorem validPathDFA_sound {α β : Type} (M : ATransducer α β)
    (q qf : M.Q) (is : List (Fin M.trans.length))
    (h : (validPathDFA M).evalFrom (some q) is = some qf) :
    M.Run q qf
      (homWord (fun i => (M.trans.get i).inp) is)
      (homWord (fun i => (M.trans.get i).out) is) := by
  induction is generalizing q with
  | nil =>
    simp only [DFA.evalFrom_nil, Option.some.injEq] at h
    subst h
    exact ATransducer.Run.nil q
  | cons i is ih =>
    rw [DFA.evalFrom_cons] at h
    change (validPathDFA M).evalFrom
      (if (M.trans.get i).src = q then some (M.trans.get i).dst else none) is = some qf at h
    split_ifs at h with hsrc
    · have hrun := ih (M.trans.get i).dst h
      have ht : ⟨q, (M.trans.get i).inp, (M.trans.get i).out, (M.trans.get i).dst⟩ ∈ M.trans := by
        rw [← hsrc]
        exact List.get_mem M.trans i
      exact ATransducer.Run.step ht hrun
    · rw [validPathDFA_evalFrom_none] at h
      cases h

/-- Every `a`-transducer run `M.Run q qf u v` is witnessed by a transition-index path
evaluated by `validPathDFA M` from `some q` to `some qf`. -/
private theorem validPathDFA_complete {α β : Type} (M : ATransducer α β)
    {q qf : M.Q} {u : List α} {v : List β} (hr : M.Run q qf u v) :
    ∃ is : List (Fin M.trans.length),
      (validPathDFA M).evalFrom (some q) is = some qf ∧
      homWord (fun i => (M.trans.get i).inp) is = u ∧
      homWord (fun i => (M.trans.get i).out) is = v := by
  induction hr with
  | nil q =>
    exact ⟨[], rfl, rfl, rfl⟩
  | @step q₁ q₂ q₃ u₁ u₂ v₁ v₂ ht _ ih =>
    obtain ⟨is, hev, hin, hout⟩ := ih
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
    refine ⟨i :: is, ?_, ?_, ?_⟩
    · rw [DFA.evalFrom_cons]
      change (validPathDFA M).evalFrom
        (if (M.trans.get i).src = q₁ then some (M.trans.get i).dst else none) is = some q₃
      rw [hi]; simpa using hev
    · simp only [homWord_cons, hi, hin]
    · simp only [homWord_cons, hi, hout]

/-- **Constructive Nivat Bimorphism Identity (`aTransducer_bimorphism_eq`):**
For every `a`-transducer `M : ATransducer α β` and language `L : Language α`,
`M.transduce L = homImg out (invHom inp L ⊓ validPathLang M)`. -/
theorem aTransducer_bimorphism_eq {α β : Type} (M : ATransducer α β) (L : Language α) :
    M.transduce L =
      homImg (fun i : Fin M.trans.length => (M.trans.get i).out)
        (invHom (fun i : Fin M.trans.length => (M.trans.get i).inp) L ⊓ validPathLang M) := by
  ext v
  simp only [ATransducer.mem_transduce, mem_homImg, Language.mem_inf, mem_invHom]
  constructor
  · rintro ⟨u, hu, qf, hacc, hrun⟩
    obtain ⟨is, hev, hin, hout⟩ := validPathDFA_complete M hrun
    refine ⟨is, ⟨?_, ?_⟩, hout⟩
    · rwa [hin]
    · exact ⟨qf, hev, hacc⟩
  · rintro ⟨is, ⟨hin, ⟨qf, hev, hacc⟩⟩, rfl⟩
    exact ⟨homWord (fun i => (M.trans.get i).inp) is, hin, qf, hacc,
      validPathDFA_sound M M.start qf is hev⟩

/-- **Constructive Nivat–Ginsburg–Greibach Bimorphism Factorization (`aTransducer_bimorphism`):**
Every `a`-transducer `M : ATransducer α β` factors uniformly across all languages `L` as
`M.transduce L = homImg h₂ (invHom h₁ L ⊓ R)` over a finite transition alphabet `Γ` with
regular path language `R`, preserving `ε`-freeness on `h₂` whenever `M.IsNonErasing`. -/
theorem aTransducer_bimorphism {α β : Type} (M : ATransducer α β) :
    ∃ (Γ : Type) (_ : Fintype Γ) (h₁ : Γ → List α) (h₂ : Γ → List β) (R : Language Γ),
      R.IsRegular ∧
      (M.IsNonErasing → IsNonErasing h₂) ∧
      ∀ L : Language α, M.transduce L = homImg h₂ (invHom h₁ L ⊓ R) := by
  refine ⟨Fin M.trans.length, inferInstance,
    fun i => (M.trans.get i).inp,
    fun i => (M.trans.get i).out,
    validPathLang M,
    validPathLang_isRegular M,
    ?_,
    fun L => aTransducer_bimorphism_eq M L⟩
  intro hne i
  exact hne (M.trans.get i) (List.get_mem M.trans i)

/-- Single-state `a`-transducer realizing a word homomorphism `h : α → List β`. -/
noncomputable def homATransducer {α β : Type} [Fintype α] (h : α → List β) :
    ATransducer α β where
  Q := Unit
  start := ()
  accept := fun _ => true
  trans := (Finset.univ : Finset α).toList.map (fun a => ⟨(), [a], h a, ()⟩)

/-- `homATransducer h` realizes `homImg h L` on every language `L`. -/
theorem homATransducer_transduce {α β : Type} [Fintype α] (h : α → List β) (L : Language α) :
    (homATransducer h).transduce L = homImg h L := by
  have hrun_iff : ∀ (q₁ q₂ : (homATransducer h).Q) (u : List α) (v : List β),
      (homATransducer h).Run q₁ q₂ u v ↔ homWord h u = v := by
    intro q₁ q₂ u v
    constructor
    · intro hr
      induction hr with
      | nil _ => rfl
      | @step _ _ _ _ _ _ _ ht _ ih =>
        obtain ⟨a, _, heq⟩ := List.mem_map.mp ht
        cases heq
        simp [ih]
    · rintro rfl
      have hq : q₁ = q₂ := Unit.ext q₁ q₂
      subst hq
      induction u with
      | nil => exact ATransducer.Run.nil q₁
      | cons a us ih =>
        have ht : (⟨q₁, [a], h a, q₁⟩ : ATransition (homATransducer h).Q α β) ∈
            (homATransducer h).trans :=
          List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
        exact ATransducer.Run.step ht ih
  ext v
  simp only [ATransducer.mem_transduce, mem_homImg]
  constructor
  · rintro ⟨u, hu, qf, _, hr⟩
    exact ⟨u, hu, (hrun_iff (homATransducer h).start qf u v).mp hr⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (homATransducer h).start, rfl,
      (hrun_iff (homATransducer h).start (homATransducer h).start u (homWord h u)).mpr rfl⟩

/-- `homATransducer h` is non-erasing whenever `h` is non-erasing. -/
theorem homATransducer_isNonErasing {α β : Type} [Fintype α] {h : α → List β}
    (hne : IsNonErasing h) : (homATransducer h).IsNonErasing := by
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  exact hne a

/-- Single-state `a`-transducer realizing an inverse homomorphism `invHom h` for
`h : α → List β`. Note that every transition emits a singleton `[a]`, so it is ALWAYS
non-erasing even when `h` is erasing. -/
noncomputable def invHomATransducer {α β : Type} [Fintype α] (h : α → List β) :
    ATransducer β α where
  Q := Unit
  start := ()
  accept := fun _ => true
  trans := (Finset.univ : Finset α).toList.map (fun a => ⟨(), h a, [a], ()⟩)

/-- `invHomATransducer h` realizes `invHom h L` on every language `L`. -/
theorem invHomATransducer_transduce {α β : Type} [Fintype α] (h : α → List β) (L : Language β) :
    (invHomATransducer h).transduce L = invHom h L := by
  have hrun_iff : ∀ (q₁ q₂ : (invHomATransducer h).Q) (u : List β) (v : List α),
      (invHomATransducer h).Run q₁ q₂ u v ↔ homWord h v = u := by
    intro q₁ q₂ u v
    constructor
    · intro hr
      induction hr with
      | nil _ => rfl
      | @step _ _ _ _ _ _ _ ht _ ih =>
        obtain ⟨a, _, heq⟩ := List.mem_map.mp ht
        cases heq
        simp [ih]
    · rintro rfl
      have hq : q₁ = q₂ := Unit.ext q₁ q₂
      subst hq
      induction v with
      | nil => exact ATransducer.Run.nil q₁
      | cons a vs ih =>
        have ht : (⟨q₁, h a, [a], q₁⟩ : ATransition (invHomATransducer h).Q β α) ∈
            (invHomATransducer h).trans :=
          List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
        exact ATransducer.Run.step ht ih
  ext v
  simp only [ATransducer.mem_transduce, mem_invHom]
  constructor
  · rintro ⟨u, hu, qf, _, hr⟩
    rwa [(hrun_iff (invHomATransducer h).start qf u v).mp hr]
  · intro hv
    exact ⟨homWord h v, hv, (invHomATransducer h).start, rfl,
      (hrun_iff (invHomATransducer h).start (invHomATransducer h).start (homWord h v) v).mpr rfl⟩

/-- `invHomATransducer h` is always non-erasing (`ε`-free), regardless of whether `h` erases. -/
theorem invHomATransducer_isNonErasing {α β : Type} [Fintype α] (h : α → List β) :
    (invHomATransducer h).IsNonErasing := by
  intro t ht
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
  simp

/-- Finite-state `a`-transducer realizing intersection with a DFA's accepted language.
Every transition echoes `[a]` to `[a]`, so it is always non-erasing. -/
noncomputable def interDFATransducer {α Q : Type} [Fintype α] [Fintype Q]
    (D : DFA α Q) : ATransducer α α := by
  classical
  exact
    { Q := Q
      start := D.start
      accept := fun q => decide (q ∈ D.accept)
      trans := ((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset α)).toList.map
        (fun qa => ⟨qa.1, [qa.2], [qa.2], D.step qa.1 qa.2⟩) }

/-- `interDFATransducer D` realizes `L ⊓ D.accepts` on every language `L`. -/
theorem interDFATransducer_transduce {α Q : Type} [Fintype α] [Fintype Q]
    (D : DFA α Q) (L : Language α) :
    (interDFATransducer D).transduce L = L ⊓ D.accepts := by
  classical
  have hrun_iff : ∀ (q₁ q₂ : (interDFATransducer D).Q) (u v : List α),
      (interDFATransducer D).Run q₁ q₂ u v ↔ u = v ∧ D.evalFrom q₁ u = q₂ := by
    intro q₁ q₂ u v
    constructor
    · intro hr
      induction hr with
      | nil _ => exact ⟨rfl, rfl⟩
      | @step _ _ _ _ _ _ _ ht _ ih =>
        obtain ⟨⟨q', a⟩, _, heq⟩ := List.mem_map.mp ht
        cases heq
        obtain ⟨rfl, hst⟩ := ih
        exact ⟨rfl, hst⟩
    · rintro ⟨rfl, rfl⟩
      induction u generalizing q₁ with
      | nil => exact ATransducer.Run.nil q₁
      | cons a us ih =>
        have hmem : (q₁, a) ∈ ((Finset.univ : Finset Q) ×ˢ (Finset.univ : Finset α)).toList :=
          Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        have ht : (⟨q₁, [a], [a], D.step q₁ a⟩ : ATransition (interDFATransducer D).Q α α) ∈
            (interDFATransducer D).trans :=
          List.mem_map.mpr ⟨(q₁, a), hmem, rfl⟩
        exact ATransducer.Run.step ht (ih (D.step q₁ a))
  ext v
  simp only [ATransducer.mem_transduce, Language.mem_inf, DFA.mem_accepts, DFA.eval]
  constructor
  · rintro ⟨u, hu, qf, hacc, hr⟩
    obtain ⟨rfl, rfl⟩ := (hrun_iff (interDFATransducer D).start qf u v).mp hr
    have hacc' : D.evalFrom D.start u ∈ D.accept := by
      simpa [interDFATransducer] using hacc
    exact ⟨hu, hacc'⟩
  · rintro ⟨hv, hacc⟩
    refine ⟨v, hv, D.evalFrom D.start v, ?_,
      (hrun_iff (interDFATransducer D).start _ v v).mpr ⟨rfl, rfl⟩⟩
    simpa [interDFATransducer] using hacc

/-- `interDFATransducer D` is always non-erasing (`ε`-free). -/
theorem interDFATransducer_isNonErasing {α Q : Type} [Fintype α] [Fintype Q]
    (D : DFA α Q) : (interDFATransducer D).IsNonErasing := by
  classical
  intro t ht
  obtain ⟨⟨q, a⟩, _, rfl⟩ := List.mem_map.mp ht
  simp

/-- **Flagship Lemma 1a (Nivat–Ginsburg–Greibach Full Trio Transducer Theorem):**
A language family `ℱ` is a Full Trio iff it is closed under all finite-state
`a`-transductions over finite alphabets. -/
theorem isFullTrio_iff_closed_aTransducer (ℱ : LangFamily) :
    IsFullTrio ℱ ↔
      ∀ {α β : Type} [Fintype α] [Fintype β] (M : ATransducer α β) (L : Language α),
        ℱ L → ℱ (M.transduce L) := by
  constructor
  · intro hFT α β _ _ M L hL
    obtain ⟨Γ, hfinΓ, h₁, h₂, R, hR, _, heq⟩ := aTransducer_bimorphism M
    rw [heq L]
    exact hFT.closed_hom h₂ _ (hFT.closed_interReg _ R (hFT.closed_invHom h₁ L hL) hR)
  · intro hclosed
    refine ⟨?_, ?_, ?_⟩
    · intro α β _ _ h L hL
      rw [← homATransducer_transduce h L]
      exact hclosed (homATransducer h) L hL
    · intro α β _ _ h L hL
      rw [← invHomATransducer_transduce h L]
      exact hclosed (invHomATransducer h) L hL
    · intro α _ L R hL hR
      obtain ⟨Q, hfinQ, D, rfl⟩ := hR
      rw [← interDFATransducer_transduce D L]
      exact hclosed (interDFATransducer D) L hL

/-- **Flagship Lemma 1b (Ginsburg–Greibach `ε`-Free Trio Transducer Theorem):**
A language family `ℱ` is a Trio iff it is closed under all `ε`-free (non-erasing)
finite-state `a`-transductions over finite alphabets. -/
theorem isTrio_iff_closed_nonErasingATransducer (ℱ : LangFamily) :
    IsTrio ℱ ↔
      ∀ {α β : Type} [Fintype α] [Fintype β] (M : NonErasingATransducer α β) (L : Language α),
        ℱ L → ℱ (M.toATransducer.transduce L) := by
  constructor
  · intro hT α β _ _ M L hL
    obtain ⟨Γ, hfinΓ, h₁, h₂, R, hR, hne, heq⟩ := aTransducer_bimorphism M.toATransducer
    rw [heq L]
    exact hT.closed_nonErasingHom h₂ (hne M.nonErasing) _
      (hT.closed_interReg _ R (hT.closed_invHom h₁ L hL) hR)
  · intro hclosed
    refine ⟨?_, ?_, ?_⟩
    · intro α β _ _ h hne L hL
      let M : NonErasingATransducer α β :=
        ⟨homATransducer h, homATransducer_isNonErasing hne⟩
      rw [← homATransducer_transduce h L]
      exact hclosed M L hL
    · intro α β _ _ h L hL
      let M : NonErasingATransducer β α :=
        ⟨invHomATransducer h, invHomATransducer_isNonErasing h⟩
      rw [← invHomATransducer_transduce h L]
      exact hclosed M L hL
    · intro α _ L R hL hR
      obtain ⟨Q, hfinQ, D, rfl⟩ := hR
      let M : NonErasingATransducer α α :=
        ⟨interDFATransducer D, interDFATransducer_isNonErasing D⟩
      rw [← interDFATransducer_transduce D L]
      exact hclosed M L hL

end PNP.GG69TrioAndTransducerCore
