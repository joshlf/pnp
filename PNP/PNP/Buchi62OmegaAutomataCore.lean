/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find

/-!
# Büchi (`1962`) Infinite-Word (`ω`) Automata Core (`Buchi62OmegaAutomataCore`)

This module establishes the foundational theory of infinite words (`ω`-words), `ω`-regular
languages, and nondeterministic and deterministic Büchi automata (`NBW` and `DBW`) following
J. Richard Büchi, *On a Decision Method in Restricted Second Order Arithmetic* (1962,
`doi:10.1016/s0049-237x(09)70564-6`; reprinted in *The Collected Works of J. Richard Büchi*,
`doi:10.1007/978-1-4613-8928-6_23`).

## Main Contents

1. **Infinite `ω`-Words & `ω`-Regular Operations:**
   - `OmegaWord α := ℕ → α`, `OmegaLang α := Set (OmegaWord α)`, finite-word prefix/slice
     extraction (`takeOmega`, `dropOmega`, `sliceOmega`), concatenation (`appendOmega`, `u ++ω w`),
     ultimately periodic iteration (`omegaPow`), `ω`-power of a language (`omegaPowerLang`), and
     `IsOmegaRegular` (finite unions `⋃_{i < m} U_i · V_i^ω` for regular finite-word languages
     `U_i, V_i`).
2. **Concrete Finite-State Büchi Automata (`NBW` and `DBW`):**
   - Computable finite-state `NBW` and `DBW` structures indexed by `Fin n`, runs (`NBW.IsRun`,
     `DBW.run`), infinitely-often acceptance (`InfOften`), and the embedding `DBW.toNBW`.
   - Structurally recursive finite-word run relations (`NBW.FinRun`, `NBW.FinRunHit`) with exact
     concatenation and slice-gluing laws, supporting the transition-profile congruence in
     `PNP.Buchi62RamseyComplementationCore`.
3. **Positive Closure Properties of `NBW`:**
   - Disjoint-union closure (`nbwUnion`, `nbwUnion_lang`),
   - Two-mode round-robin product intersection (`nbwInter`, `nbwInter_lang`),
   - Letter-to-letter projection / homomorphism closure (`nbwProj`, `nbwProj_lang`).
4. **Equivalence of `NBW` and `ω`-Regular Languages (`buchi62_nbw_iff_omega_regular`):**
   - Concrete hub-state `NBW` construction for `U · V^ω` from deterministic finite automata
     (`nbwOfDFAs`, `nbwOfDFAs_lang`),
   - Converse decomposition of any `NBW` into a finite union over accepting states
     `⋃_{q ∈ F} U_q · V_q^ω` via infinite pigeonhole (`isOmegaRegular_of_isNBWRecognizable`).
-/

namespace PNP.Buchi62OmegaAutomataCore

/-! ## Section 1: Infinite `ω`-Words, Slices, Concatenation, and `ω`-Regularity -/

/-- An infinite `ω`-word over an alphabet `α`. -/
abbrev OmegaWord (α : Type) := ℕ → α

/-- A language of infinite `ω`-words over an alphabet `α`. -/
abbrev OmegaLang (α : Type) := Set (OmegaWord α)

/-- Drops the first `k` symbols of an `ω`-word `w`. -/
def dropOmega {α : Type} (k : ℕ) (w : OmegaWord α) : OmegaWord α :=
  fun i => w (k + i)

/-- Extracts the finite prefix of length `k` from an `ω`-word `w`. -/
def takeOmega {α : Type} (k : ℕ) (w : OmegaWord α) : List α :=
  List.ofFn (fun i : Fin k => w i.val)

/-- Extracts the finite subword `w[i .. j)` (length `j - i`) from an `ω`-word `w`. -/
def sliceOmega {α : Type} (i j : ℕ) (w : OmegaWord α) : List α :=
  List.ofFn (fun t : Fin (j - i) => w (i + t.val))

/-- Concatenates a finite word `u` with an infinite `ω`-word `w`. -/
def appendOmega {α : Type} (u : List α) (w : OmegaWord α) : OmegaWord α :=
  fun i => if h : i < u.length then u[i] else w (i - u.length)

-- Infix notation `u ++ω w` for finite-by-infinite word concatenation.
scoped infixr:65 " ++ω " => appendOmega

/-- The periodic `ω`-word `u^ω` obtained by repeating a nonempty finite word `u`. -/
def omegaPow {α : Type} (u : List α) (hu : u ≠ []) : OmegaWord α :=
  fun i => u[i % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu))

/-- Concatenation `U · L` of a finite-word language `U` with an `ω`-language `L`. -/
def langAppendOmega {α : Type} (U : Language α) (L : OmegaLang α) : OmegaLang α :=
  { w | ∃ u ∈ U, ∃ w' ∈ L, w = u ++ω w' }

/-- The `ω`-power `V^ω` of a finite-word language `V`: infinite concatenations of nonempty words
in `V`. -/
def omegaPowerLang {α : Type} (V : Language α) : OmegaLang α :=
  { w | ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ ∀ k, sliceOmega (f k) (f (k + 1)) w ∈ V }

/-- An `ω`-language `L` is `ω`-regular if it is a finite union `⋃_{i < m} U_i · V_i^ω` where each
`U_i` and `V_i` is a regular finite-word language. -/
def IsOmegaRegular {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (m : ℕ) (U V : Fin m → Language α),
    (∀ i, (U i).IsRegular ∧ (V i).IsRegular) ∧
    L = ⋃ i : Fin m, langAppendOmega (U i) (omegaPowerLang (V i))

/-- Length of `takeOmega k w` is `k`. -/
@[simp] theorem takeOmega_length {α : Type} (k : ℕ) (w : OmegaWord α) :
    (takeOmega k w).length = k := by
  simp [takeOmega]

/-- Length of `sliceOmega i j w` is `j - i`. -/
@[simp] theorem sliceOmega_length {α : Type} (i j : ℕ) (w : OmegaWord α) :
    (sliceOmega i j w).length = j - i := by
  simp [sliceOmega]

/-- `takeOmega 0 w` is the empty list. -/
@[simp] theorem takeOmega_zero {α : Type} (w : OmegaWord α) : takeOmega 0 w = [] := by
  simp [takeOmega]

/-- `takeOmega (k + 1) w` extends `takeOmega k w` by `w k`. -/
theorem takeOmega_succ {α : Type} (k : ℕ) (w : OmegaWord α) :
    takeOmega (k + 1) w = takeOmega k w ++ [w k] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [takeOmega, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.getElem_singleton]
    split_ifs with h
    · rfl
    · have hi : i = k := by simp only [takeOmega_length] at h1; omega
      subst hi; rfl

/-- `sliceOmega 0 k w` coincides with `takeOmega k w`. -/
theorem sliceOmega_zero {α : Type} (k : ℕ) (w : OmegaWord α) :
    sliceOmega 0 k w = takeOmega k w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [sliceOmega, takeOmega]

/-- `sliceOmega i j w` is empty whenever `j ≤ i`. -/
theorem sliceOmega_eq_nil_of_ge {α : Type} {i j : ℕ} (h : j ≤ i) (w : OmegaWord α) :
    sliceOmega i j w = [] := by
  apply List.eq_nil_of_length_eq_zero
  simp only [sliceOmega_length]
  omega

/-- `sliceOmega i i w` is the empty list. -/
@[simp] theorem sliceOmega_self {α : Type} (i : ℕ) (w : OmegaWord α) :
    sliceOmega i i w = [] :=
  sliceOmega_eq_nil_of_ge (le_refl i) w

/-- `sliceOmega i j w` peels off `w i` at the front whenever `i < j`. -/
theorem sliceOmega_cons {α : Type} {i j : ℕ} (hij : i < j) (w : OmegaWord α) :
    sliceOmega i j w = w i :: sliceOmega (i + 1) j w := by
  apply List.ext_getElem
  · simp only [sliceOmega_length, List.length_cons]; omega
  · intro t h1 h2
    cases t with
    | zero => simp [sliceOmega]
    | succ t =>
      simp only [sliceOmega, List.getElem_ofFn, List.getElem_cons_succ]
      congr 1; omega

/-- `sliceOmega i (j + 1) w` extends `sliceOmega i j w` by `w j` whenever `i ≤ j`. -/
theorem sliceOmega_succ {α : Type} {i j : ℕ} (hij : i ≤ j) (w : OmegaWord α) :
    sliceOmega i (j + 1) w = sliceOmega i j w ++ [w j] := by
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    simp only [sliceOmega, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.getElem_singleton]
    split_ifs with h
    · rfl
    · have ht : t = j - i := by simp only [sliceOmega_length] at h1; omega
      have : i + t = j := by omega
      rw [this]

/-- Concatenating adjacent slices `sliceOmega i j w` and `sliceOmega j k w` yields
`sliceOmega i k w` when `i ≤ j ≤ k`. -/
theorem sliceOmega_append {α : Type} {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (w : OmegaWord α) :
    sliceOmega i j w ++ sliceOmega j k w = sliceOmega i k w := by
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    simp only [sliceOmega, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
    split_ifs with h
    · rfl
    · have : j + (t - (j - i)) = i + t := by omega
      rw [this]

/-- Shifting a slice by `d` corresponds to slicing `dropOmega d w`. -/
theorem sliceOmega_dropOmega {α : Type} (d i j : ℕ) (w : OmegaWord α) :
    sliceOmega i j (dropOmega d w) = sliceOmega (d + i) (d + j) w := by
  apply List.ext_getElem
  · simp; omega
  · intro t h1 h2
    simp only [sliceOmega, dropOmega, List.getElem_ofFn]
    have : d + (i + t) = d + i + t := by omega
    rw [this]

/-- `appendOmega u w` evaluates to `u[i]` for `i < u.length`. -/
theorem appendOmega_of_lt {α : Type} (u : List α) (w : OmegaWord α) {i : ℕ} (hi : i < u.length) :
    (u ++ω w) i = u[i] := by
  simp [appendOmega, hi]

/-- `appendOmega u w` evaluates to `w (i - u.length)` for `u.length ≤ i`. -/
theorem appendOmega_of_ge {α : Type} (u : List α) (w : OmegaWord α) {i : ℕ} (hi : u.length ≤ i) :
    (u ++ω w) i = w (i - u.length) := by
  have hnot : ¬ (i < u.length) := by omega
  simp [appendOmega, hnot]

/-- `appendOmega [] w = w`. -/
@[simp] theorem nil_appendOmega {α : Type} (w : OmegaWord α) : ([] ++ω w) = w := by
  funext i
  simp [appendOmega]

/-- `takeOmega u.length (u ++ω w) = u`. -/
@[simp] theorem takeOmega_appendOmega {α : Type} (u : List α) (w : OmegaWord α) :
    takeOmega u.length (u ++ω w) = u := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [takeOmega, List.getElem_ofFn]
    exact appendOmega_of_lt u w h2

/-- `dropOmega u.length (u ++ω w) = w`. -/
@[simp] theorem dropOmega_appendOmega {α : Type} (u : List α) (w : OmegaWord α) :
    dropOmega u.length (u ++ω w) = w := by
  funext i
  simp [dropOmega, appendOmega]

/-- Any `ω`-word splits at `k` as `takeOmega k w ++ω dropOmega k w`. -/
theorem takeOmega_appendOmega_dropOmega {α : Type} (k : ℕ) (w : OmegaWord α) :
    takeOmega k w ++ω dropOmega k w = w := by
  funext i
  by_cases hi : i < k
  · simp [appendOmega, hi, takeOmega]
  · rw [appendOmega_of_ge (takeOmega k w) (dropOmega k w) (by simp; omega)]
    simp only [takeOmega_length, dropOmega]
    congr 1; omega

/-- Associativity of finite-list concatenation with `appendOmega`. -/
theorem append_appendOmega {α : Type} (u v : List α) (w : OmegaWord α) :
    (u ++ v) ++ω w = u ++ω (v ++ω w) := by
  funext i
  by_cases h1 : i < u.length
  · have h12 : i < (u ++ v).length := by simp; omega
    rw [appendOmega_of_lt (u ++ v) w h12, appendOmega_of_lt u _ h1, List.getElem_append_left h1]
  · by_cases h2 : i < (u ++ v).length
    · have hv : i - u.length < v.length := by simp at h2; omega
      rw [appendOmega_of_lt (u ++ v) w h2, appendOmega_of_ge u _ (by omega),
        appendOmega_of_lt v w hv, List.getElem_append_right (by omega)]
    · rw [appendOmega_of_ge (u ++ v) w (by omega), appendOmega_of_ge u _ (by omega),
        appendOmega_of_ge v w (by simp at h2; omega)]
      simp only [List.length_append]
      congr 1; omega

/-- Every `u`-slice of `omegaPow u hu` equals `u`. -/
theorem sliceOmega_omegaPow {α : Type} (u : List α) (hu : u ≠ []) (k : ℕ) :
    sliceOmega (k * u.length) ((k + 1) * u.length) (omegaPow u hu) = u := by
  apply List.ext_getElem
  · simp only [sliceOmega_length]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  · intro t h1 h2
    simp only [sliceOmega, omegaPow, List.getElem_ofFn]
    have hmod : (k * u.length + t) % u.length = t := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    congr 1

/-- If `u ∈ V` is nonempty, then `omegaPow u hu ∈ omegaPowerLang V`. -/
theorem omegaPow_mem_omegaPowerLang {α : Type} {V : Language α} {u : List α} (hu : u ≠ [])
    (hmem : u ∈ V) : omegaPow u hu ∈ omegaPowerLang V := by
  have hpos : 0 < u.length := List.length_pos_of_ne_nil hu
  refine ⟨fun k => k * u.length, by simp, ?_, fun k => ?_⟩
  · intro a b hab
    exact Nat.mul_lt_mul_of_pos_right hab hpos
  · rw [sliceOmega_omegaPow u hu k]
    exact hmem

/-- `omegaPow u hu` shifts by `u.length` back to itself. -/
theorem omegaPow_shift {α : Type} (u : List α) (hu : u ≠ []) (i : ℕ) :
    omegaPow u hu (i + u.length) = omegaPow u hu i := by
  simp [omegaPow, Nat.add_mod_right]

/-! ## Section 2: Infinitely-Often Acceptance & Strictly Increasing Sequences -/

/-- A predicate `P : ℕ → Prop` holds infinitely often if for every threshold `N` there exists
`k ≥ N` with `P k`. -/
def InfOften (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, P k

/-- Equivalent strict-inequality formulation of `InfOften`. -/
theorem infOften_iff_forall_gt {P : ℕ → Prop} :
    InfOften P ↔ ∀ N : ℕ, ∃ k > N, P k := by
  constructor
  · intro h N
    obtain ⟨k, hk, hp⟩ := h (N + 1)
    exact ⟨k, by omega, hp⟩
  · intro h N
    obtain ⟨k, hk, hp⟩ := h N
    exact ⟨k, by omega, hp⟩

/-- Every strictly increasing sequence `f : ℕ → ℕ` satisfies `n ≤ f n`. -/
theorem strictMono_id_le {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) : n ≤ f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : f k < f (k + 1) := hf (Nat.lt_succ_self k)
    omega

/-- Any `P` that holds on a strictly increasing sequence `f` holds infinitely often. -/
theorem infOften_of_strictMono {P : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hP : ∀ k, P (f k)) : InfOften P := by
  intro N
  exact ⟨f N, strictMono_id_le hf N, hP N⟩

/-- For any `P` holding infinitely often, there is a strictly increasing enumeration `g : ℕ → ℕ`
satisfying `P (g k)` and skipping no witness between `g k` and `g (k + 1)` (with `g 0` least). -/
noncomputable def leastWitnessSeq (P : ℕ → Prop) (hP : InfOften P) : ℕ → ℕ
  | 0 => @Nat.find P (Classical.decPred P) (by obtain ⟨k, _, hk⟩ := hP 0; exact ⟨k, hk⟩)
  | k + 1 =>
      let prev := leastWitnessSeq P hP k
      @Nat.find (fun t => prev < t ∧ P t) (Classical.decPred _)
        (by obtain ⟨t, ht, hpt⟩ := infOften_iff_forall_gt.mp hP prev; exact ⟨t, ht, hpt⟩)

/-- Every value of `leastWitnessSeq P hP` satisfies `P`. -/
theorem leastWitnessSeq_spec (P : ℕ → Prop) (hP : InfOften P) (k : ℕ) :
    P (leastWitnessSeq P hP k) := by
  cases k with
  | zero => exact @Nat.find_spec P (Classical.decPred P) _
  | succ k => exact (@Nat.find_spec (fun t => leastWitnessSeq P hP k < t ∧ P t)
      (Classical.decPred _) _).2

/-- `leastWitnessSeq P hP` is strictly increasing. -/
theorem leastWitnessSeq_strictMono (P : ℕ → Prop) (hP : InfOften P) :
    StrictMono (leastWitnessSeq P hP) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  exact (@Nat.find_spec (fun t => leastWitnessSeq P hP k < t ∧ P t) (Classical.decPred _) _).1

/-- No index strictly below `leastWitnessSeq P hP 0` satisfies `P`. -/
theorem leastWitnessSeq_zero_min (P : ℕ → Prop) (hP : InfOften P) {t : ℕ}
    (ht : t < leastWitnessSeq P hP 0) : ¬ P t :=
  @Nat.find_min P (Classical.decPred P) _ t ht

/-- No index strictly between `leastWitnessSeq P hP k` and `leastWitnessSeq P hP (k + 1)`
satisfies `P`. -/
theorem leastWitnessSeq_succ_min (P : ℕ → Prop) (hP : InfOften P) (k : ℕ) {t : ℕ}
    (h1 : leastWitnessSeq P hP k < t) (h2 : t < leastWitnessSeq P hP (k + 1)) : ¬ P t := by
  intro hpt
  exact (@Nat.find_min (fun m => leastWitnessSeq P hP k < m ∧ P m) (Classical.decPred _) _ t h2)
    ⟨h1, hpt⟩

/-- Infinite pigeonhole principle: if `f : ℕ → α` maps into a finite type `α` and `P : ℕ → Prop`
holds infinitely often, then some value `a : α` occurs at infinitely many `k` satisfying `P k`. -/
theorem exists_infOften_eq_of_fintype {α : Type} [Fintype α] {P : ℕ → Prop} (hP : InfOften P)
    (f : ℕ → α) : ∃ a : α, InfOften (fun k => P k ∧ f k = a) := by
  by_contra h
  push Not at h
  have hbound : ∀ a : α, ∃ N : ℕ, ∀ k ≥ N, P k → f k ≠ a := by
    intro a
    have ha := h a
    unfold InfOften at ha
    push Not at ha
    exact ha
  choose N hN using hbound
  let M : ℕ := Finset.univ.sup N
  obtain ⟨k, hk, hpk⟩ := hP M
  have hle : N (f k) ≤ M := Finset.le_sup (f := N) (Finset.mem_univ (f k))
  exact hN (f k) k (le_trans hle hk) hpk rfl

/-! ## Section 3: Concrete Nondeterministic and Deterministic Büchi Automata -/

/-- A concrete finite-state nondeterministic Büchi automaton (`NBW`) over alphabet `α` with
`states` states indexed by `Fin states`. -/
structure NBW (α : Type) where
  -- Number of states.
  states : ℕ
  -- Initial-state indicator.
  start : Fin states → Bool
  -- Transition relation `step q a q' = true` iff `q --a--> q'`.
  step : Fin states → α → Fin states → Bool
  -- Accepting-state indicator.
  accept : Fin states → Bool

/-- A concrete finite-state deterministic Büchi automaton (`DBW`) over alphabet `α` with a
nonempty state set `Fin states`. -/
structure DBW (α : Type) where
  -- Number of states.
  states : ℕ
  -- Positivity witness ensuring a valid start state exists.
  nonempty : 0 < states
  -- Unique initial state.
  start : Fin states
  -- Deterministic transition function.
  step : Fin states → α → Fin states
  -- Accepting-state indicator.
  accept : Fin states → Bool

/-- A sequence of states `r : ℕ → Fin A.states` is a valid run of `A` on `w`. -/
def NBW.IsRun {α : Type} (A : NBW α) (w : OmegaWord α) (r : ℕ → Fin A.states) : Prop :=
  A.start (r 0) = true ∧ ∀ k : ℕ, A.step (r k) (w k) (r (k + 1)) = true

/-- A run `r` of `A` on `w` is accepting if it visits accepting states infinitely often. -/
def NBW.AcceptsRun {α : Type} (A : NBW α) (w : OmegaWord α) (r : ℕ → Fin A.states) : Prop :=
  A.IsRun w r ∧ InfOften (fun k => A.accept (r k) = true)

/-- `A` accepts `w` if there exists an accepting run of `A` on `w`. -/
def NBW.Accepts {α : Type} (A : NBW α) (w : OmegaWord α) : Prop :=
  ∃ r : ℕ → Fin A.states, A.AcceptsRun w r

/-- The `ω`-language recognized by an `NBW`. -/
def NBW.lang {α : Type} (A : NBW α) : OmegaLang α :=
  { w | A.Accepts w }

/-- Membership in `A.lang` unfolds to `A.Accepts w`. -/
@[simp] theorem NBW.mem_lang {α : Type} (A : NBW α) (w : OmegaWord α) :
    w ∈ A.lang ↔ A.Accepts w := Iff.rfl

/-- The unique deterministic run of a `DBW` `D` on an `ω`-word `w`. -/
def DBW.run {α : Type} (D : DBW α) (w : OmegaWord α) : ℕ → Fin D.states
  | 0 => D.start
  | k + 1 => D.step (D.run w k) (w k)

/-- `D` accepts `w` if its unique run visits accepting states infinitely often. -/
def DBW.Accepts {α : Type} (D : DBW α) (w : OmegaWord α) : Prop :=
  InfOften (fun k => D.accept (D.run w k) = true)

/-- The `ω`-language recognized by a `DBW`. -/
def DBW.lang {α : Type} (D : DBW α) : OmegaLang α :=
  { w | D.Accepts w }

/-- Membership in `D.lang` unfolds to `D.Accepts w`. -/
@[simp] theorem DBW.mem_lang {α : Type} (D : DBW α) (w : OmegaWord α) :
    w ∈ D.lang ↔ D.Accepts w := Iff.rfl

/-- Canonical embedding of a deterministic Büchi automaton `D` as an `NBW`. -/
def DBW.toNBW {α : Type} (D : DBW α) : NBW α where
  states := D.states
  start := fun q => decide (q = D.start)
  step := fun q a q' => decide (q' = D.step q a)
  accept := D.accept

/-- Any run of `D.toNBW` on `w` equals `D.run w`. -/
theorem DBW.toNBW_run_eq {α : Type} (D : DBW α) (w : OmegaWord α) {r : ℕ → Fin D.states}
    (hr : D.toNBW.IsRun w r) : r = D.run w := by
  funext k
  induction k with
  | zero =>
    have h0 := hr.1
    simpa [DBW.toNBW, DBW.run] using h0
  | succ k ih =>
    have hk := hr.2 k
    simp only [DBW.toNBW, decide_eq_true_eq] at hk
    rw [hk, ih, DBW.run]

/-- `D.toNBW` recognizes the exact same `ω`-language as `D`. -/
theorem DBW.toNBW_lang {α : Type} (D : DBW α) : D.toNBW.lang = D.lang := by
  ext w
  constructor
  · rintro ⟨r, hr, hacc⟩
    have heq := D.toNBW_run_eq w hr
    subst heq
    exact hacc
  · intro hacc
    refine ⟨D.run w, ⟨?_, ?_⟩, hacc⟩
    · simp [DBW.toNBW, DBW.run]
    · intro k; simp [DBW.toNBW, DBW.run]

/-- An `ω`-language is `NBW`-recognizable if some `NBW` recognizes it. -/
def IsNBWRecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ A : NBW α, A.lang = L

/-- An `ω`-language is `DBW`-recognizable if some `DBW` recognizes it. -/
def IsDBWRecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ D : DBW α, D.lang = L

/-- Every `DBW`-recognizable `ω`-language is `NBW`-recognizable. -/
theorem IsDBWRecognizable.toNBW {α : Type} {L : OmegaLang α} (h : IsDBWRecognizable L) :
    IsNBWRecognizable L := by
  obtain ⟨D, rfl⟩ := h
  exact ⟨D.toNBW, D.toNBW_lang⟩

/-! ## Section 4: Finite-Word Runs on `NBW` -/

/-- A finite-word run of `A` on `u` from state `q` to state `q'`, defined recursively on `u`. -/
def NBW.FinRun {α : Type} (A : NBW α) : List α → Fin A.states → Fin A.states → Prop
  | [], q, q' => q = q'
  | a :: u, q, q' => ∃ q₁, A.step q a q₁ = true ∧ A.FinRun u q₁ q'

/-- A finite-word run of `A` on `u` from `q` to `q'` that visits an accepting state at some
position along the run (including endpoints), defined recursively on `u`. -/
def NBW.FinRunHit {α : Type} (A : NBW α) : List α → Fin A.states → Fin A.states → Prop
  | [], q, q' => q = q' ∧ A.accept q = true
  | a :: u, q, q' => ∃ q₁, A.step q a q₁ = true ∧
      ((A.accept q = true ∧ A.FinRun u q₁ q') ∨ A.FinRunHit u q₁ q')

/-- Every accepting finite run is a finite run. -/
theorem NBW.FinRunHit.toFinRun {α : Type} {A : NBW α} {u : List α} {q q' : Fin A.states}
    (h : A.FinRunHit u q q') : A.FinRun u q q' := by
  induction u generalizing q with
  | nil => exact h.1
  | cons a u ih =>
    obtain ⟨q₁, hstep, hbody⟩ := h
    refine ⟨q₁, hstep, ?_⟩
    rcases hbody with ⟨_, hrun⟩ | hhit
    · exact hrun
    · exact ih hhit

/-- A finite run starting at an accepting state is an accepting finite run. -/
theorem NBW.FinRun.toFinRunHit_of_accept_start {α : Type} {A : NBW α} {u : List α}
    {q q' : Fin A.states} (h : A.FinRun u q q') (hq : A.accept q = true) :
    A.FinRunHit u q q' := by
  cases u with
  | nil => exact ⟨h, hq⟩
  | cons a u =>
    obtain ⟨q₁, hstep, hrun⟩ := h
    exact ⟨q₁, hstep, Or.inl ⟨hq, hrun⟩⟩

/-- Characterization of `FinRun` on the empty word `[]`. -/
@[simp] theorem NBW.finRun_nil {α : Type} (A : NBW α) (q q' : Fin A.states) :
    A.FinRun [] q q' ↔ q = q' := Iff.rfl

/-- Characterization of `FinRunHit` on the empty word `[]`. -/
@[simp] theorem NBW.finRunHit_nil {α : Type} (A : NBW α) (q q' : Fin A.states) :
    A.FinRunHit [] q q' ↔ q = q' ∧ A.accept q = true := Iff.rfl

/-- Characterization of `FinRun` on a singleton word `[a]`. -/
@[simp] theorem NBW.finRun_singleton {α : Type} (A : NBW α) (a : α) (q q' : Fin A.states) :
    A.FinRun [a] q q' ↔ A.step q a q' = true := by
  simp [NBW.FinRun]

/-- Characterization of `FinRunHit` on a singleton word `[a]`. -/
@[simp] theorem NBW.finRunHit_singleton {α : Type} (A : NBW α) (a : α) (q q' : Fin A.states) :
    A.FinRunHit [a] q q' ↔ A.step q a q' = true ∧ (A.accept q = true ∨ A.accept q' = true) := by
  simp only [NBW.FinRunHit, NBW.FinRun]
  constructor
  · rintro ⟨q₁, hstep, ⟨hq, rfl⟩ | ⟨rfl, hq₁⟩⟩
    · exact ⟨hstep, Or.inl hq⟩
    · exact ⟨hstep, Or.inr hq₁⟩
  · rintro ⟨hstep, hq | hq'⟩
    · exact ⟨q', hstep, Or.inl ⟨hq, rfl⟩⟩
    · exact ⟨q', hstep, Or.inr ⟨rfl, hq'⟩⟩

/-- Concatenation law for `FinRun`: `A.FinRun (u ++ v) q q₂` iff there is a midpoint `q₁` with
`A.FinRun u q q₁` and `A.FinRun v q₁ q₂`. -/
theorem NBW.finRun_append {α : Type} (A : NBW α) (u v : List α) (q q₂ : Fin A.states) :
    A.FinRun (u ++ v) q q₂ ↔ ∃ q₁, A.FinRun u q q₁ ∧ A.FinRun v q₁ q₂ := by
  induction u generalizing q with
  | nil => simp [NBW.FinRun]
  | cons a u ih =>
    simp only [List.cons_append, NBW.FinRun, ih]
    constructor
    · rintro ⟨q₁, hstep, qm, hru, hrv⟩
      exact ⟨qm, ⟨q₁, hstep, hru⟩, hrv⟩
    · rintro ⟨qm, ⟨q₁, hstep, hru⟩, hrv⟩
      exact ⟨q₁, hstep, qm, hru, hrv⟩

/-- Concatenation law for `FinRunHit`: an accepting finite run on `u ++ v` splits at a midpoint
`q₁` with an accepting visit in either the `u`-prefix or the `v`-suffix. -/
theorem NBW.finRunHit_append {α : Type} (A : NBW α) (u v : List α) (q q₂ : Fin A.states) :
    A.FinRunHit (u ++ v) q q₂ ↔
      ∃ q₁, (A.FinRunHit u q q₁ ∧ A.FinRun v q₁ q₂) ∨
            (A.FinRun u q q₁ ∧ A.FinRunHit v q₁ q₂) := by
  induction u generalizing q with
  | nil =>
    simp only [List.nil_append, NBW.finRunHit_nil, NBW.finRun_nil]
    constructor
    · intro h
      exact ⟨q, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨q₁, ⟨⟨rfl, hq⟩, hrv⟩ | ⟨rfl, hhit⟩⟩
      · exact hrv.toFinRunHit_of_accept_start hq
      · exact hhit
  | cons a u ih =>
    simp only [List.cons_append, NBW.FinRunHit, NBW.FinRun, A.finRun_append, ih]
    constructor
    · rintro ⟨q₁, hstep, ⟨hq, qm, hru, hrv⟩ | ⟨qm, ⟨hhu, hrv⟩ | ⟨hru, hhv⟩⟩⟩
      · exact ⟨qm, Or.inl ⟨⟨q₁, hstep, Or.inl ⟨hq, hru⟩⟩, hrv⟩⟩
      · exact ⟨qm, Or.inl ⟨⟨q₁, hstep, Or.inr hhu⟩, hrv⟩⟩
      · exact ⟨qm, Or.inr ⟨⟨q₁, hstep, hru⟩, hhv⟩⟩
    · rintro ⟨qm, ⟨⟨q₁, hstep, ⟨hq, hru⟩ | hhu⟩, hrv⟩ | ⟨⟨q₁, hstep, hru⟩, hhv⟩⟩
      · exact ⟨q₁, hstep, Or.inl ⟨hq, qm, hru, hrv⟩⟩
      · exact ⟨q₁, hstep, Or.inr ⟨qm, Or.inl ⟨hhu, hrv⟩⟩⟩
      · exact ⟨q₁, hstep, Or.inr ⟨qm, Or.inr ⟨hru, hhv⟩⟩⟩

/-- Extracts an explicit state trace `f : ℕ → Fin A.states` from `A.FinRun u q q'`. -/
theorem NBW.FinRun.exists_fun {α : Type} {A : NBW α} {u : List α} {q q' : Fin A.states}
    (h : A.FinRun u q q') :
    ∃ f : ℕ → Fin A.states, f 0 = q ∧ f u.length = q' ∧
      ∀ i (hi : i < u.length), A.step (f i) u[i] (f (i + 1)) = true := by
  induction u generalizing q with
  | nil =>
    subst h
    exact ⟨fun _ => q, rfl, rfl, fun i hi => by simp at hi⟩
  | cons a u ih =>
    obtain ⟨q₁, hstep, hrun⟩ := h
    obtain ⟨f, hf0, hflen, hfstep⟩ := ih hrun
    refine ⟨fun | 0 => q | i + 1 => f i, rfl, by simpa using hflen, fun i hi => ?_⟩
    cases i with
    | zero => simpa [hf0] using hstep
    | succ i =>
      have hi' : i < u.length := by simp at hi; omega
      simpa using hfstep i hi'

/-- Extracts an explicit accepting state trace `f : ℕ → Fin A.states` from `A.FinRunHit u q q'`. -/
theorem NBW.FinRunHit.exists_fun {α : Type} {A : NBW α} {u : List α} {q q' : Fin A.states}
    (h : A.FinRunHit u q q') :
    ∃ f : ℕ → Fin A.states, f 0 = q ∧ f u.length = q' ∧
      (∀ i (hi : i < u.length), A.step (f i) u[i] (f (i + 1)) = true) ∧
      (∃ t ≤ u.length, A.accept (f t) = true) := by
  induction u generalizing q with
  | nil =>
    obtain ⟨rfl, hq⟩ := h
    exact ⟨fun _ => q, rfl, rfl, fun i hi => by simp at hi, ⟨0, le_refl 0, hq⟩⟩
  | cons a u ih =>
    obtain ⟨q₁, hstep, ⟨hq, hrun⟩ | hhit⟩ := h
    · obtain ⟨f, hf0, hflen, hfstep⟩ := hrun.exists_fun
      refine ⟨fun | 0 => q | i + 1 => f i, rfl, by simpa using hflen, fun i hi => ?_,
        ⟨0, Nat.zero_le _, hq⟩⟩
      cases i with
      | zero => simpa [hf0] using hstep
      | succ i =>
        have hi' : i < u.length := by simp at hi; omega
        simpa using hfstep i hi'
    · obtain ⟨f, hf0, hflen, hfstep, ⟨t, ht, hacc⟩⟩ := ih hhit
      refine ⟨fun | 0 => q | i + 1 => f i, rfl, by simpa using hflen, fun i hi => ?_,
        ⟨t + 1, by simp; omega, hacc⟩⟩
      cases i with
      | zero => simpa [hf0] using hstep
      | succ i =>
        have hi' : i < u.length := by simp at hi; omega
        simpa using hfstep i hi'

/-- Restricting an infinite run `r` of `A` on `w` to `[i, j]` yields a `FinRun` on
`sliceOmega i j w`. -/
theorem NBW.IsRun.finRun_slice {α : Type} {A : NBW α} {w : OmegaWord α}
    {r : ℕ → Fin A.states} (hr : A.IsRun w r) {i j : ℕ} (hij : i ≤ j) :
    A.FinRun (sliceOmega i j w) (r i) (r j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    have hlt : i < i + (d + 1) := by omega
    rw [sliceOmega_cons hlt w]
    refine ⟨r (i + 1), hr.2 i, ?_⟩
    have hidx : i + 1 + d = i + (d + 1) := by omega
    rw [← hidx]
    exact ih (by omega)

/-- If an infinite run `r` visits an accepting state at `t ∈ [i, j]`, its restriction to `[i, j]`
yields a `FinRunHit` on `sliceOmega i j w`. -/
theorem NBW.IsRun.finRunHit_slice {α : Type} {A : NBW α} {w : OmegaWord α}
    {r : ℕ → Fin A.states} (hr : A.IsRun w r) {i j t : ℕ} (hit : i ≤ t) (htj : t ≤ j)
    (hacc : A.accept (r t) = true) :
    A.FinRunHit (sliceOmega i j w) (r i) (r j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans hit htj)
  induction d generalizing i with
  | zero =>
    have hti : t = i := by omega
    subst hti
    simpa [NBW.FinRunHit] using hacc
  | succ d ih =>
    have hlt : i < i + (d + 1) := by omega
    rw [sliceOmega_cons hlt w]
    refine ⟨r (i + 1), hr.2 i, ?_⟩
    by_cases hti : i = t
    · subst hti
      left
      refine ⟨hacc, ?_⟩
      exact hr.finRun_slice (by omega)
    · right
      have hidx : i + 1 + d = i + (d + 1) := by omega
      rw [← hidx]
      exact ih (by omega) (by omega)

/-- Gluing finite runs on adjacent slices `sliceOmega (g k) (g (k + 1)) w` (plus an initial
prefix `takeOmega (g 0) w`) into a single infinite run of `A` on `w`. -/
theorem NBW.accepts_of_slice_runs {α : Type} {A : NBW α} {w : OmegaWord α}
    (g : ℕ → ℕ) (hg : StrictMono g) (q : ℕ → Fin A.states)
    (s₀ : Fin A.states) (hs₀ : A.start s₀ = true)
    (hpref : A.FinRun (takeOmega (g 0) w) s₀ (q 0))
    (hseg : ∀ k, A.FinRun (sliceOmega (g k) (g (k + 1)) w) (q k) (q (k + 1)))
    (hhit : InfOften (fun k => A.FinRunHit (sliceOmega (g k) (g (k + 1)) w) (q k) (q (k + 1)))) :
    A.Accepts w := by
  classical
  obtain ⟨f₀, hf₀_start, hf₀_end, hf₀_step⟩ := hpref.exists_fun
  have hseg_choice : ∀ k, ∃ f : ℕ → Fin A.states,
      f 0 = q k ∧
      f (g (k + 1) - g k) = q (k + 1) ∧
      (∀ i, i < g (k + 1) - g k → A.step (f i) (w (g k + i)) (f (i + 1)) = true) ∧
      (A.FinRunHit (sliceOmega (g k) (g (k + 1)) w) (q k) (q (k + 1)) →
        ∃ t ≤ g (k + 1) - g k, A.accept (f t) = true) := by
    intro k
    by_cases hh : A.FinRunHit (sliceOmega (g k) (g (k + 1)) w) (q k) (q (k + 1))
    · obtain ⟨f, h0, h1, hst, ht⟩ := hh.exists_fun
      refine ⟨f, h0, by simpa [sliceOmega_length] using h1, fun i hi => ?_, fun _ => ?_⟩
      · have hs := hst i (by simpa [sliceOmega_length] using hi)
        simpa [sliceOmega] using hs
      · simpa [sliceOmega_length] using ht
    · obtain ⟨f, h0, h1, hst⟩ := (hseg k).exists_fun
      refine ⟨f, h0, by simpa [sliceOmega_length] using h1, fun i hi => ?_,
        fun h' => False.elim (hh h')⟩
      have hs := hst i (by simpa [sliceOmega_length] using hi)
      simpa [sliceOmega] using hs
  choose fSeg hfSeg_start hfSeg_end hfSeg_step hfSeg_hit using hseg_choice
  have hex_blk : ∀ t, g 0 ≤ t → ∃ k, g k ≤ t ∧ t < g (k + 1) := by
    intro t ht
    have hex_gt : ∃ m, t < g m := ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t)
      (strictMono_id_le hg (t + 1))⟩
    let m := Nat.find hex_gt
    have hm_gt : t < g m := Nat.find_spec hex_gt
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_gt
      omega
    refine ⟨m - 1, ?_, ?_⟩
    · have hnot := Nat.find_min hex_gt (show m - 1 < m by omega)
      omega
    · have : m - 1 + 1 = m := by omega
      rwa [this]
  let blk (t : ℕ) (ht : g 0 ≤ t) : ℕ := Nat.find (hex_blk t ht)
  have hblk_spec : ∀ t (ht : g 0 ≤ t), g (blk t ht) ≤ t ∧ t < g (blk t ht + 1) :=
    fun t ht => Nat.find_spec (hex_blk t ht)
  have hblk_unique : ∀ t (ht : g 0 ≤ t) k, g k ≤ t → t < g (k + 1) → blk t ht = k := by
    intro t ht k h1 h2
    have ⟨hb1, hb2⟩ := hblk_spec t ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : g (blk t ht + 1) ≤ g k := hg.monotone (by omega)
      omega
    · have : g (k + 1) ≤ g (blk t ht) := hg.monotone (by omega)
      omega
  let r : ℕ → Fin A.states := fun t =>
    if ht : t < g 0 then f₀ t
    else
      let k := blk t (by omega)
      fSeg k (t - g k)
  have hr_at_g : ∀ k, r (g k) = q k := by
    intro k
    have hge : g 0 ≤ g k := hg.monotone (Nat.zero_le k)
    have hnot : ¬ g k < g 0 := by omega
    have hbk : blk (g k) hge = k := hblk_unique (g k) hge k (le_refl _) (hg (Nat.lt_succ_self k))
    simp only [r, hnot, ↓reduceDIte, hbk, Nat.sub_self, hfSeg_start]
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · by_cases hg0 : 0 < g 0
    · simp only [r, hg0, ↓reduceDIte, hf₀_start]
      exact hs₀
    · have h0 : g 0 = 0 := by omega
      have hr0 : r 0 = q 0 := by simpa [h0] using hr_at_g 0
      rw [hr0]
      have hq0 : s₀ = q 0 := by
        rw [← hf₀_start, ← hf₀_end, takeOmega_length, h0]
      rwa [← hq0]
  · intro t
    by_cases ht1 : t + 1 < g 0
    · have ht0 : t < g 0 := by omega
      simp only [r, ht0, ht1, ↓reduceDIte]
      have hs := hf₀_step t (by simp only [takeOmega_length]; omega)
      simpa [takeOmega] using hs
    · by_cases ht0 : t < g 0
      · have hteq : t + 1 = g 0 := by omega
        have hr1 : r (t + 1) = q 0 := by rw [hteq]; exact hr_at_g 0
        rw [hr1]
        simp only [r, ht0, ↓reduceDIte]
        have hs := hf₀_step t (by simp only [takeOmega_length]; omega)
        have hend : f₀ (t + 1) = q 0 := by
          rw [hteq, ← takeOmega_length (g 0) w]
          exact hf₀_end
        rw [hend] at hs
        simpa [takeOmega] using hs
      · have hge : g 0 ≤ t := by omega
        have hge1 : g 0 ≤ t + 1 := by omega
        set k := blk t hge with hk_def
        have hk_spec : g k ≤ t ∧ t < g (k + 1) := by
          rw [hk_def]; exact hblk_spec t hge
        have hrt : r t = fSeg k (t - g k) := by
          simp only [r, ht0, ↓reduceDIte, hk_def]
        have hst := hfSeg_step k (t - g k) (by omega)
        have hadd : g k + (t - g k) = t := by omega
        rw [hadd] at hst
        rw [hrt]
        by_cases hlt1 : t + 1 < g (k + 1)
        · have hbk1 : blk (t + 1) hge1 = k := hblk_unique (t + 1) hge1 k (by omega) hlt1
          have hrt1 : r (t + 1) = fSeg k (t - g k + 1) := by
            simp only [r, ht1, ↓reduceDIte, hbk1]
            congr 1; omega
          rw [hrt1]
          exact hst
        · have hteq : t + 1 = g (k + 1) := by omega
          have hrt1 : r (t + 1) = q (k + 1) := by rw [hteq]; exact hr_at_g (k + 1)
          have hend : fSeg k (t - g k + 1) = q (k + 1) := by
            have : t - g k + 1 = g (k + 1) - g k := by omega
            rw [this, hfSeg_end]
          rw [hrt1, ← hend]
          exact hst
  · intro N
    obtain ⟨k, hk, hkhit⟩ := hhit N
    obtain ⟨t, ht, hacc⟩ := hfSeg_hit k hkhit
    by_cases hlast : t = g (k + 1) - g k
    · refine ⟨g (k + 1), ?_, ?_⟩
      · have := strictMono_id_le hg (k + 1); omega
      · change A.accept (r (g (k + 1))) = true
        rw [hr_at_g (k + 1)]
        rw [hlast, hfSeg_end] at hacc
        exact hacc
    · have ht_lt : g k + t < g (k + 1) := by omega
      have ht_ge : g 0 ≤ g k + t := le_trans (hg.monotone (Nat.zero_le k)) (Nat.le_add_right _ _)
      have hnot : ¬ g k + t < g 0 := by omega
      have hbk : blk (g k + t) ht_ge = k :=
        hblk_unique (g k + t) ht_ge k (Nat.le_add_right _ _) ht_lt
      refine ⟨g k + t, ?_, ?_⟩
      · have := strictMono_id_le hg k; omega
      · have hreq : r (g k + t) = fSeg k t := by
          simp only [r, hnot, ↓reduceDIte, hbk, Nat.add_sub_cancel_left]
        change A.accept (r (g k + t)) = true
        rw [hreq]
        exact hacc

/-! ## Section 5: Positive Closure Properties of `NBW` (`∪`, `∩`, Projection) -/

/-- The empty `NBW` recognizing `∅`. -/
def nbwEmpty (α : Type) : NBW α where
  states := 0
  start := Fin.elim0
  step := fun q => Fin.elim0 q
  accept := Fin.elim0

/-- `nbwEmpty` recognizes the empty `ω`-language `∅`. -/
@[simp] theorem nbwEmpty_lang (α : Type) : (nbwEmpty α).lang = ∅ := by
  ext w
  simp only [NBW.mem_lang, NBW.Accepts, Set.mem_empty_iff_false, iff_false]
  rintro ⟨r, _⟩
  exact Fin.elim0 (r 0)

/-- The universal `NBW` recognizing `Set.univ`. -/
def nbwUniv (α : Type) : NBW α where
  states := 1
  start := fun _ => true
  step := fun _ _ _ => true
  accept := fun _ => true

/-- `nbwUniv` recognizes the universal `ω`-language `Set.univ`. -/
@[simp] theorem nbwUniv_lang (α : Type) : (nbwUniv α).lang = Set.univ := by
  ext w
  simp only [NBW.mem_lang, NBW.Accepts, Set.mem_univ, iff_true]
  exact ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ⟨rfl, fun _ => rfl⟩, fun N => ⟨N, le_refl _, rfl⟩⟩

/-- Disjoint-union `NBW` `A ∪ B` on `Fin (A.states + B.states)`. -/
def nbwUnion {α : Type} (A B : NBW α) : NBW α where
  states := A.states + B.states
  start := fun q =>
    if h : q.val < A.states then A.start ⟨q.val, h⟩
    else B.start ⟨q.val - A.states, by omega⟩
  step := fun q a q' =>
    if h : q.val < A.states then
      if h' : q'.val < A.states then A.step ⟨q.val, h⟩ a ⟨q'.val, h'⟩ else false
    else
      if h' : q'.val < A.states then false
      else B.step ⟨q.val - A.states, by omega⟩ a ⟨q'.val - A.states, by omega⟩
  accept := fun q =>
    if h : q.val < A.states then A.accept ⟨q.val, h⟩
    else B.accept ⟨q.val - A.states, by omega⟩

/-- **Union Closure of `NBW`:** `(nbwUnion A B).lang = A.lang ∪ B.lang`. -/
theorem nbwUnion_lang {α : Type} (A B : NBW α) :
    (nbwUnion A B).lang = A.lang ∪ B.lang := by
  ext w
  simp only [NBW.mem_lang, Set.mem_union]
  constructor
  · rintro ⟨r, ⟨hstart, hstep⟩, hacc⟩
    by_cases h0 : (r 0).val < A.states
    · have hstay : ∀ k, (r k).val < A.states := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
          have hs := hstep k
          by_cases h' : (r (k + 1)).val < A.states
          · exact h'
          · simp [nbwUnion, ih, h'] at hs
      left
      refine ⟨fun k => ⟨(r k).val, hstay k⟩, ⟨?_, ?_⟩, ?_⟩
      · simpa [nbwUnion, h0] using hstart
      · intro k
        have hs := hstep k
        simpa [nbwUnion, hstay k, hstay (k + 1)] using hs
      · intro N
        obtain ⟨k, hk, hka⟩ := hacc N
        exact ⟨k, hk, by simpa [nbwUnion, hstay k] using hka⟩
    · have hstay : ∀ k, ¬ (r k).val < A.states := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
          have hs := hstep k
          by_cases h' : (r (k + 1)).val < A.states
          · simp [nbwUnion, ih, h'] at hs
          · exact h'
      right
      refine ⟨fun k => ⟨(r k).val - A.states, by
          have hlt : (r k).val < A.states + B.states := (r k).isLt
          have hge := hstay k
          omega⟩, ⟨?_, ?_⟩, ?_⟩
      · simpa [nbwUnion, h0] using hstart
      · intro k
        have hs := hstep k
        simpa [nbwUnion, hstay k, hstay (k + 1)] using hs
      · intro N
        obtain ⟨k, hk, hka⟩ := hacc N
        exact ⟨k, hk, by simpa [nbwUnion, hstay k] using hka⟩
  · rintro (⟨r, ⟨hstart, hstep⟩, hacc⟩ | ⟨r, ⟨hstart, hstep⟩, hacc⟩)
    · refine ⟨fun k => ⟨(r k).val, by change (r k).val < A.states + B.states; have := (r k).isLt; omega⟩,
        ⟨?_, ?_⟩, ?_⟩
      · simpa [nbwUnion, (r 0).isLt] using hstart
      · intro k; simpa [nbwUnion, (r k).isLt, (r (k + 1)).isLt] using hstep k
      · intro N
        obtain ⟨k, hk, hka⟩ := hacc N
        exact ⟨k, hk, by simpa [nbwUnion, (r k).isLt] using hka⟩
    · refine ⟨fun k => ⟨A.states + (r k).val, by
          change A.states + (r k).val < A.states + B.states
          have := (r k).isLt; omega⟩, ⟨?_, ?_⟩, ?_⟩
      · have hnot : ¬ A.states + (r 0).val < A.states := by omega
        simpa [nbwUnion, hnot] using hstart
      · intro k
        have hnot1 : ¬ A.states + (r k).val < A.states := by omega
        have hnot2 : ¬ A.states + (r (k + 1)).val < A.states := by omega
        simpa [nbwUnion, hnot1, hnot2] using hstep k
      · intro N
        obtain ⟨k, hk, hka⟩ := hacc N
        have hnot : ¬ A.states + (r k).val < A.states := by omega
        exact ⟨k, hk, by simpa [nbwUnion, hnot] using hka⟩

/-- Finite-list union of `NBW`s. -/
def nbwListUnion {α : Type} : List (NBW α) → NBW α
  | [] => nbwEmpty α
  | A :: As => nbwUnion A (nbwListUnion As)

/-- `nbwListUnion As` recognizes the union of the languages of the automata in `As`. -/
theorem nbwListUnion_lang {α : Type} (As : List (NBW α)) :
    (nbwListUnion As).lang = ⋃ A ∈ As, A.lang := by
  induction As with
  | nil => simp [nbwListUnion]
  | cons A As ih =>
    simp only [nbwListUnion, nbwUnion_lang, ih]
    ext w
    simp

/-- Encodes `(p, q, track)` into `Fin (n * m * 2)` for the 2-mode round-robin product `NBW`. -/
def interEncode {n m : ℕ} (p : Fin n) (q : Fin m) (track : Bool) : Fin (n * m * 2) :=
  ⟨(p.val * m + q.val) * 2 + (if track then 1 else 0), by
    have hp := p.isLt
    have hq := q.isLt
    have hmul : p.val * m + q.val < n * m := by
      calc p.val * m + q.val < p.val * m + m := Nat.add_lt_add_left hq _
        _ = (p.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ n * m := Nat.mul_le_mul_right m hp
    split_ifs <;> omega⟩

/-- Extracts the `Fin n` component from an encoded product state. -/
def interFst {n m : ℕ} (s : Fin (n * m * 2)) : Fin n :=
  ⟨(s.val / 2) / m, by
    have hs := s.isLt
    have hm : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      simp [hm0] at hs
    have hdiv : s.val / 2 < m * n := by
      have h1 : s.val / 2 < n * m := by omega
      exact lt_of_lt_of_eq h1 (Nat.mul_comm n m)
    exact Nat.div_lt_of_lt_mul hdiv⟩

/-- Extracts the `Fin m` component from an encoded product state. -/
def interSnd {n m : ℕ} (s : Fin (n * m * 2)) : Fin m :=
  ⟨(s.val / 2) % m, by
    have hs := s.isLt
    have hm : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      simp [hm0] at hs
    exact Nat.mod_lt _ hm⟩

/-- Extracts the round-robin track bit (`false` = waiting for `A`, `true` = waiting for `B`). -/
def interTrack {n m : ℕ} (s : Fin (n * m * 2)) : Bool :=
  s.val % 2 == 1

/-- `interFst` recovers `p` from `interEncode p q track`. -/
@[simp] theorem interFst_encode {n m : ℕ} (p : Fin n) (q : Fin m) (track : Bool) :
    interFst (interEncode p q track) = p := by
  apply Fin.ext
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hdiv2 : ((p.val * m + q.val) * 2 + (if track then 1 else 0)) / 2 = p.val * m + q.val := by
    cases track <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  simp only [interFst, interEncode, hdiv2]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt q.isLt, Nat.zero_add]

/-- `interSnd` recovers `q` from `interEncode p q track`. -/
@[simp] theorem interSnd_encode {n m : ℕ} (p : Fin n) (q : Fin m) (track : Bool) :
    interSnd (interEncode p q track) = q := by
  apply Fin.ext
  have hdiv2 : ((p.val * m + q.val) * 2 + (if track then 1 else 0)) / 2 = p.val * m + q.val := by
    cases track <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  simp only [interSnd, interEncode, hdiv2]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]

/-- `interTrack` recovers `track` from `interEncode p q track`. -/
@[simp] theorem interTrack_encode {n m : ℕ} (p : Fin n) (q : Fin m) (track : Bool) :
    interTrack (interEncode p q track) = track := by
  cases track <;> simp [interTrack, interEncode]

/-- Two-mode round-robin product `NBW` recognizing `A.lang ∩ B.lang`.
In mode `false`, the automaton waits for an accepting state of `A` and then switches to mode `true`;
in mode `true`, it waits for an accepting state of `B` and switches back to mode `false`.
Accepting states are those in mode `false` whose `A`-component is accepting. -/
def nbwInter {α : Type} (A B : NBW α) : NBW α where
  states := A.states * B.states * 2
  start := fun s => A.start (interFst s) && B.start (interSnd s) && !(interTrack s)
  step := fun s a s' =>
    let p := interFst s
    let q := interSnd s
    let t := interTrack s
    let expectedTrack : Bool := if !t then A.accept p else !(B.accept q)
    A.step p a (interFst s') && B.step q a (interSnd s') && (interTrack s' == expectedTrack)
  accept := fun s => !(interTrack s) && A.accept (interFst s)

/-- Helper computing the deterministic round-robin track sequence along a pair of runs `(rA, rB)`. -/
def interTrackSeq {α : Type} (A B : NBW α) (rA : ℕ → Fin A.states) (rB : ℕ → Fin B.states) :
    ℕ → Bool
  | 0 => false
  | k + 1 =>
      if !(interTrackSeq A B rA rB k) then A.accept (rA k)
      else !(B.accept (rB k))

/-- **Intersection Closure of `NBW`:** `(nbwInter A B).lang = A.lang ∩ B.lang`. -/
theorem nbwInter_lang {α : Type} (A B : NBW α) :
    (nbwInter A B).lang = A.lang ∩ B.lang := by
  ext w
  simp only [NBW.mem_lang, Set.mem_inter_iff]
  constructor
  · rintro ⟨r, ⟨hstart, hstep⟩, hacc⟩
    have hstart' : A.start (interFst (r 0)) = true ∧ B.start (interSnd (r 0)) = true ∧
        interTrack (r 0) = false := by
      simp only [nbwInter, Bool.and_eq_true, Bool.not_eq_true'] at hstart
      exact ⟨hstart.1.1, hstart.1.2, hstart.2⟩
    have hstep' : ∀ k, A.step (interFst (r k)) (w k) (interFst (r (k + 1))) = true ∧
        B.step (interSnd (r k)) (w k) (interSnd (r (k + 1))) = true ∧
        interTrack (r (k + 1)) =
          (if !(interTrack (r k)) then A.accept (interFst (r k))
           else !(B.accept (interSnd (r k)))) := by
      intro k
      have hk := hstep k
      simp only [nbwInter, Bool.and_eq_true, beq_iff_eq] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2⟩
    have hacc' : InfOften (fun k => interTrack (r k) = false ∧ A.accept (interFst (r k)) = true) := by
      intro N
      obtain ⟨k, hk, hka⟩ := hacc N
      exact ⟨k, hk, by simpa [nbwInter] using hka⟩
    refine ⟨⟨fun k => interFst (r k), ⟨hstart'.1, fun k => (hstep' k).1⟩, ?_⟩,
            ⟨fun k => interSnd (r k), ⟨hstart'.2.1, fun k => (hstep' k).2.1⟩, ?_⟩⟩
    · intro N
      obtain ⟨k, hk, _, ha⟩ := hacc' N
      exact ⟨k, hk, ha⟩
    · intro N
      obtain ⟨k, hk, htk, hak⟩ := hacc' N
      have htk1 : interTrack (r (k + 1)) = true := by
        rw [(hstep' k).2.2, htk]; simpa using hak
      obtain ⟨m, hm, htm, _⟩ := hacc' (k + 1)
      have hex : ∃ d, interTrack (r (k + 1 + d)) = false := by
        refine ⟨m - (k + 1), ?_⟩
        have heq : k + 1 + (m - (k + 1)) = m := by omega
        rwa [heq]
      let d := Nat.find hex
      have hd_false : interTrack (r (k + 1 + d)) = false := Nat.find_spec hex
      have hd_pos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0] at hd_false
        simp [htk1] at hd_false
      have hprev_true : interTrack (r (k + 1 + (d - 1))) = true := by
        have hmin := Nat.find_min hex (show d - 1 < d by omega)
        cases hb : interTrack (r (k + 1 + (d - 1)))
        · exact False.elim (hmin hb)
        · rfl
      have hstep_prev := (hstep' (k + 1 + (d - 1))).2.2
      have hidx : k + 1 + (d - 1) + 1 = k + 1 + d := by omega
      rw [hidx, hd_false, hprev_true] at hstep_prev
      refine ⟨k + 1 + (d - 1), by omega, ?_⟩
      simpa using hstep_prev.symm
  · rintro ⟨⟨rA, ⟨hsA, hstA⟩, haccA⟩, ⟨rB, ⟨hsB, hstB⟩, haccB⟩⟩
    let tr := interTrackSeq A B rA rB
    let r : ℕ → Fin (A.states * B.states * 2) := fun k => interEncode (rA k) (rB k) (tr k)
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · simp [nbwInter, r, tr, interTrackSeq, hsA, hsB]
    · intro k
      simp [nbwInter, r, tr, interTrackSeq, hstA k, hstB k]
    · intro N
      have hreach0 : ∃ m ≥ N, tr m = false := by
        cases hN : tr N
        · exact ⟨N, le_refl _, hN⟩
        · have hexB : ∃ d, B.accept (rB (N + d)) = true := by
            obtain ⟨j, hj, hjb⟩ := haccB N
            refine ⟨j - N, ?_⟩
            have heq : N + (j - N) = j := by omega
            rwa [heq]
          let d := Nat.find hexB
          have hdB : B.accept (rB (N + d)) = true := Nat.find_spec hexB
          have hstay : ∀ i ≤ d, tr (N + i) = true := by
            intro i hi
            induction i with
            | zero => simpa using hN
            | succ i ih =>
              have hlt : i < d := by omega
              have hnotB : B.accept (rB (N + i)) = false := by
                have hm := Nat.find_min hexB hlt
                cases hb : B.accept (rB (N + i))
                · rfl
                · exact False.elim (hm hb)
              have hprev : tr (N + i) = true := ih (by omega)
              have : tr (N + i + 1) = true := by
                simp only [tr, interTrackSeq, hprev, hnotB]; rfl
              simpa [Nat.add_assoc] using this
          have htrd : tr (N + d) = true := hstay d (le_refl d)
          refine ⟨N + d + 1, by omega, ?_⟩
          simp [tr, interTrackSeq, htrd, hdB]
      obtain ⟨m, hmN, htm⟩ := hreach0
      have hexA : ∃ d, A.accept (rA (m + d)) = true := by
        obtain ⟨j, hj, hja⟩ := haccA m
        refine ⟨j - m, ?_⟩
        have heq : m + (j - m) = j := by omega
        rwa [heq]
      let d := Nat.find hexA
      have hdA : A.accept (rA (m + d)) = true := Nat.find_spec hexA
      have hstay0 : ∀ i ≤ d, tr (m + i) = false := by
        intro i hi
        induction i with
        | zero => simpa using htm
        | succ i ih =>
          have hlt : i < d := by omega
          have hnotA : A.accept (rA (m + i)) = false := by
            have hm := Nat.find_min hexA hlt
            cases ha : A.accept (rA (m + i))
            · rfl
            · exact False.elim (hm ha)
          have hprev : tr (m + i) = false := ih (by omega)
          have : tr (m + i + 1) = false := by
            simp only [tr, interTrackSeq, hprev, hnotA]; rfl
          simpa [Nat.add_assoc] using this
      refine ⟨m + d, by omega, ?_⟩
      simp [nbwInter, r, hstay0 d (le_refl d), hdA]

/-- Letter-to-letter projection (homomorphism) of an `NBW` along `f : α → β`. -/
def nbwProj {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (A : NBW α) : NBW β where
  states := A.states
  start := A.start
  step := fun q b q' => decide (∃ a : α, f a = b ∧ A.step q a q' = true)
  accept := A.accept

/-- **Projection Closure of `NBW`:** `w ∈ (nbwProj f A).lang` iff `w = f ∘ w'` for some
`w' ∈ A.lang`. -/
theorem nbwProj_lang {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (A : NBW α)
    (w : OmegaWord β) :
    w ∈ (nbwProj f A).lang ↔ ∃ w' ∈ A.lang, (fun k => f (w' k)) = w := by
  constructor
  · rintro ⟨r, ⟨hstart, hstep⟩, hacc⟩
    have hex : ∀ k, ∃ a : α, f a = w k ∧ A.step (r k) a (r (k + 1)) = true := by
      intro k
      simpa [nbwProj] using hstep k
    choose w' hw'f hw'step using hex
    refine ⟨w', ⟨r, ⟨hstart, hw'step⟩, hacc⟩, funext hw'f⟩
  · rintro ⟨w', ⟨r, ⟨hstart, hstep⟩, hacc⟩, rfl⟩
    refine ⟨r, ⟨hstart, fun k => ?_⟩, hacc⟩
    simp only [nbwProj, decide_eq_true_eq]
    exact ⟨w' k, rfl, hstep k⟩

/-! ## Section 6: Equivalence of `NBW` and `ω`-Regular Languages -/

/-- Hub-state `NBW` recognizing `langAppendOmega D_U.accepts (omegaPowerLang D_V.accepts)` for
concrete finite-state DFAs `D_U : DFA α (Fin nU)` and `D_V : DFA α (Fin nV)` with Boolean
acceptance indicators `accU` and `accV`.
State `i < nU` runs `D_U`, state `nU + j` (`j < nV`) runs `D_V`, and state `nU + nV` is the
unique accepting hub entered upon finishing `U` or any nonempty word in `V`. -/
def nbwOfDFAs {α : Type} {nU nV : ℕ}
    (stepU : Fin nU → α → Fin nU) (startU : Fin nU) (accU : Fin nU → Bool)
    (stepV : Fin nV → α → Fin nV) (startV : Fin nV) (accV : Fin nV → Bool) : NBW α where
  states := nU + nV + 1
  start := fun q =>
    if h : q.val < nU then decide (q.val = startU.val)
    else if q.val = nU + nV then accU startU
    else false
  step := fun q a q' =>
    if h : q.val < nU then
      let p' := stepU ⟨q.val, h⟩ a
      if q'.val = p'.val then true
      else if q'.val = nU + nV then accU p'
      else false
    else if h' : q.val < nU + nV then
      let v' := stepV ⟨q.val - nU, by omega⟩ a
      if q'.val = nU + v'.val then true
      else if q'.val = nU + nV then accV v'
      else false
    else
      let v' := stepV startV a
      if q'.val = nU + v'.val then true
      else if q'.val = nU + nV then accV v'
      else false
  accept := fun q => decide (q.val = nU + nV)

/-- Evaluates a finite transition function `step : Fin n → α → Fin n` on a finite list. -/
def evalFinDFA {α : Type} {n : ℕ} (step : Fin n → α → Fin n) (s : Fin n) : List α → Fin n
  | [] => s
  | a :: as => evalFinDFA step (step s a) as

/-- Appending one symbol advances `evalFinDFA` by one `step`. -/
theorem evalFinDFA_append_singleton {α : Type} {n : ℕ} (step : Fin n → α → Fin n)
    (s : Fin n) (u : List α) (a : α) :
    evalFinDFA step s (u ++ [a]) = step (evalFinDFA step s u) a := by
  induction u generalizing s with
  | nil => rfl
  | cons b bs ih => exact ih (step s b)

/-- `evalFinDFA` coincides with Mathlib's `DFA.evalFrom`. -/
theorem evalFinDFA_eq_dfa_evalFrom {α : Type} {n : ℕ} (D : DFA α (Fin n)) (s : Fin n)
    (u : List α) : evalFinDFA D.step s u = D.evalFrom s u := by
  induction u generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (D.step s a)

/-- Exact language characterization of `nbwOfDFAs`: it recognizes
`langAppendOmega {u | accU (eval u) = true} (omegaPowerLang {v | accV (eval v) = true})`. -/
theorem nbwOfDFAs_lang {α : Type} {nU nV : ℕ}
    (stepU : Fin nU → α → Fin nU) (startU : Fin nU) (accU : Fin nU → Bool)
    (stepV : Fin nV → α → Fin nV) (startV : Fin nV) (accV : Fin nV → Bool) :
    (nbwOfDFAs stepU startU accU stepV startV accV).lang =
      langAppendOmega { u | accU (evalFinDFA stepU startU u) = true }
        (omegaPowerLang { v | accV (evalFinDFA stepV startV v) = true }) := by
  let A := nbwOfDFAs stepU startU accU stepV startV accV
  let hub : Fin A.states := ⟨nU + nV, by dsimp [A, nbwOfDFAs]; omega⟩
  ext w
  constructor
  · rintro ⟨r, ⟨hstart, hstep⟩, hacc⟩
    have hinf : InfOften (fun k => r k = hub) := by
      intro N
      obtain ⟨k, hk, hka⟩ := hacc N
      refine ⟨k, hk, Fin.ext ?_⟩
      simpa [A, nbwOfDFAs, hub] using hka
    let g := leastWitnessSeq (fun k => r k = hub) hinf
    have hg_mono : StrictMono g := leastWitnessSeq_strictMono _ hinf
    have hg_hub : ∀ k, r (g k) = hub := leastWitnessSeq_spec _ hinf
    have hmin0 : ∀ t < g 0, r t ≠ hub := fun t ht => leastWitnessSeq_zero_min _ hinf ht
    have hminS : ∀ k t, g k < t → t < g (k + 1) → r t ≠ hub :=
      fun k t h1 h2 => leastWitnessSeq_succ_min _ hinf k h1 h2
    have hu_acc : accU (evalFinDFA stepU startU (takeOmega (g 0) w)) = true := by
      by_cases hg0 : g 0 = 0
      · rw [hg0, takeOmega_zero, evalFinDFA]
        have hr0 : r 0 = hub := by rw [← hg0]; exact hg_hub 0
        have hnot : ¬ (r 0).val < nU := by rw [hr0]; dsimp [hub]; omega
        have heq : (r 0).val = nU + nV := by rw [hr0]
        simpa [A, nbwOfDFAs, hnot, heq] using hstart
      · have hr0_lt : (r 0).val < nU := by
          have hr0_ne : r 0 ≠ hub := hmin0 0 (by omega)
          by_contra hnot
          have hne : (r 0).val ≠ nU + nV := fun heq => hr0_ne (Fin.ext heq)
          simp [nbwOfDFAs, hnot, hne] at hstart
        have hr0_val : (r 0).val = startU.val := by
          simpa [nbwOfDFAs, hr0_lt] using hstart
        have hpref_inv : ∀ t < g 0,
            (r t).val = (evalFinDFA stepU startU (takeOmega t w)).val := by
          intro t ht
          induction t with
          | zero => simpa [takeOmega_zero, evalFinDFA] using hr0_val
          | succ t ih =>
            have hlt_t : t < g 0 := by omega
            have iht := ih hlt_t
            have hrt_lt : (r t).val < nU := by rw [iht]; exact (evalFinDFA _ _ _).isLt
            have hne_hub : r (t + 1) ≠ hub := hmin0 (t + 1) ht
            have hne_val : (r (t + 1)).val ≠ nU + nV := fun heq => hne_hub (Fin.ext heq)
            have hs := hstep t
            simp only [nbwOfDFAs, hrt_lt, ↓reduceDIte, hne_val, ↓reduceIte] at hs
            by_cases heq : (r (t + 1)).val = (stepU ⟨(r t).val, hrt_lt⟩ (w t)).val
            · rw [takeOmega_succ, evalFinDFA_append_singleton]
              have hfin : (⟨(r t).val, hrt_lt⟩ : Fin nU) =
                  evalFinDFA stepU startU (takeOmega t w) := Fin.ext iht
              rw [heq, hfin]
            · simp [heq] at hs
        have hlast_lt : g 0 - 1 < g 0 := by omega
        have hprev_eq := hpref_inv (g 0 - 1) hlast_lt
        have hprev_lt : (r (g 0 - 1)).val < nU := by rw [hprev_eq]; exact (evalFinDFA _ _ _).isLt
        have hs := hstep (g 0 - 1)
        have hsucc : g 0 - 1 + 1 = g 0 := by omega
        rw [hsucc, hg_hub 0] at hs
        have hne_p : ¬ (nU + nV = (stepU ⟨(r (g 0 - 1)).val, hprev_lt⟩ (w (g 0 - 1))).val) := by
          have := (stepU ⟨(r (g 0 - 1)).val, hprev_lt⟩ (w (g 0 - 1))).isLt; omega
        simp only [nbwOfDFAs, hprev_lt, ↓reduceDIte, hub, hne_p, ↓reduceIte] at hs
        have hfin : (⟨(r (g 0 - 1)).val, hprev_lt⟩ : Fin nU) =
            evalFinDFA stepU startU (takeOmega (g 0 - 1) w) := Fin.ext hprev_eq
        rw [hfin] at hs
        have htake : takeOmega (g 0) w = takeOmega (g 0 - 1) w ++ [w (g 0 - 1)] := by
          conv_lhs => rw [← hsucc]
          exact takeOmega_succ (g 0 - 1) w
        rw [htake, evalFinDFA_append_singleton]
        exact hs
    have hv_acc : ∀ k, accV (evalFinDFA stepV startV (sliceOmega (g k) (g (k + 1)) w)) = true := by
      intro k
      have hgk_lt : g k < g (k + 1) := hg_mono (Nat.lt_succ_self k)
      have hseg_inv : ∀ d, 0 < d → g k + d < g (k + 1) →
          (r (g k + d)).val = nU + (evalFinDFA stepV startV (sliceOmega (g k) (g k + d) w)).val := by
        intro d hd hlt
        induction d with
        | zero => omega
        | succ d ih =>
          by_cases hd0 : d = 0
          · subst hd0
            have hs := hstep (g k)
            have hnot1 : ¬ (r (g k)).val < nU := by rw [hg_hub k]; dsimp [hub]; omega
            have hnot2 : ¬ (r (g k)).val < nU + nV := by rw [hg_hub k]; dsimp [hub]; omega
            have hne_hub : r (g k + 1) ≠ hub := hminS k (g k + 1) (by omega) hlt
            have hne_val : (r (g k + 1)).val ≠ nU + nV := fun heq => hne_hub (Fin.ext heq)
            simp only [nbwOfDFAs, hnot1, hnot2, ↓reduceDIte, hne_val, ↓reduceIte] at hs
            by_cases heq : (r (g k + 1)).val = nU + (stepV startV (w (g k))).val
            · have hsl : sliceOmega (g k) (g k + 1) w = [w (g k)] := by
                rw [sliceOmega_succ (le_refl _), sliceOmega_self, List.nil_append]
              rw [heq, hsl]; rfl
            · simp [heq] at hs
          · have hd_pos : 0 < d := by omega
            have ihd := ih hd_pos (by omega)
            have hnot1 : ¬ (r (g k + d)).val < nU := by rw [ihd]; omega
            have hlt2 : (r (g k + d)).val < nU + nV := by
              rw [ihd]
              have := (evalFinDFA stepV startV (sliceOmega (g k) (g k + d) w)).isLt
              omega
            have hne_hub : r (g k + (d + 1)) ≠ hub := hminS k (g k + (d + 1)) (by omega) hlt
            have hne_val : (r (g k + (d + 1))).val ≠ nU + nV := fun heq => hne_hub (Fin.ext heq)
            have hs := hstep (g k + d)
            have hidx : g k + d + 1 = g k + (d + 1) := by omega
            rw [hidx] at hs
            simp only [nbwOfDFAs, hnot1, hlt2, ↓reduceDIte, hne_val, ↓reduceIte] at hs
            by_cases heq : (r (g k + (d + 1))).val =
                nU + (stepV ⟨(r (g k + d)).val - nU, by omega⟩ (w (g k + d))).val
            · have hfin : (⟨(r (g k + d)).val - nU, by omega⟩ : Fin nV) =
                  evalFinDFA stepV startV (sliceOmega (g k) (g k + d) w) := by
                apply Fin.ext; dsimp; omega
              rw [heq, hfin, ← hidx, sliceOmega_succ (by omega), evalFinDFA_append_singleton]
            · simp [heq] at hs
      by_cases h1 : g k + 1 = g (k + 1)
      · have hs := hstep (g k)
        rw [h1, hg_hub (k + 1)] at hs
        have hnot1 : ¬ (r (g k)).val < nU := by rw [hg_hub k]; dsimp [hub]; omega
        have hnot2 : ¬ (r (g k)).val < nU + nV := by rw [hg_hub k]; dsimp [hub]; omega
        have hne_v : ¬ (nU + nV = nU + (stepV startV (w (g k))).val) := by
          have := (stepV startV (w (g k))).isLt; omega
        simp only [A, nbwOfDFAs, hnot1, hnot2, ↓reduceDIte, hub, hne_v, ↓reduceIte] at hs
        have hsl : sliceOmega (g k) (g (k + 1)) w = [w (g k)] := by
          rw [← h1, sliceOmega_succ (le_refl _), sliceOmega_self, List.nil_append]
        rw [hsl]; exact hs
      · let d := g (k + 1) - g k - 1
        have hd_pos : 0 < d := by omega
        have hd_lt : g k + d < g (k + 1) := by omega
        have hprev := hseg_inv d hd_pos hd_lt
        have hnot1 : ¬ (r (g k + d)).val < nU := by rw [hprev]; omega
        have hlt2 : (r (g k + d)).val < nU + nV := by
          rw [hprev]
          have := (evalFinDFA stepV startV (sliceOmega (g k) (g k + d) w)).isLt
          omega
        have hs := hstep (g k + d)
        have hsucc : g k + d + 1 = g (k + 1) := by omega
        rw [hsucc, hg_hub (k + 1)] at hs
        have hfin : (⟨(r (g k + d)).val - nU, by omega⟩ : Fin nV) =
            evalFinDFA stepV startV (sliceOmega (g k) (g k + d) w) := by
          apply Fin.ext; dsimp; omega
        have hne_v : ¬ (nU + nV = nU + (stepV ⟨(r (g k + d)).val - nU, by omega⟩ (w (g k + d))).val) := by
          have := (stepV ⟨(r (g k + d)).val - nU, by omega⟩ (w (g k + d))).isLt; omega
        simp only [A, nbwOfDFAs, hnot1, hlt2, ↓reduceDIte, hub, hne_v, ↓reduceIte] at hs
        rw [hfin] at hs
        have hsl : sliceOmega (g k) (g (k + 1)) w = sliceOmega (g k) (g k + d) w ++ [w (g k + d)] := by
          rw [← hsucc]
          exact sliceOmega_succ (by omega) w
        rw [hsl, evalFinDFA_append_singleton]
        exact hs
    refine ⟨takeOmega (g 0) w, hu_acc, dropOmega (g 0) w, ?_,
      (takeOmega_appendOmega_dropOmega (g 0) w).symm⟩
    refine ⟨fun k => g k - g 0, by simp, ?_, fun k => ?_⟩
    · intro a b hab
      have hga : g 0 ≤ g a := hg_mono.monotone (Nat.zero_le a)
      have hgab : g a < g b := hg_mono hab
      dsimp only
      omega
    · rw [sliceOmega_dropOmega]
      have h1 : g 0 + (g k - g 0) = g k := by
        have := hg_mono.monotone (Nat.zero_le k); omega
      have h2 : g 0 + (g (k + 1) - g 0) = g (k + 1) := by
        have := hg_mono.monotone (Nat.zero_le (k + 1)); omega
      rw [h1, h2]
      exact hv_acc k
  · rintro ⟨u, hu, w', ⟨f, hf0, hf_mono, hfv⟩, rfl⟩
    change accU (evalFinDFA stepU startU u) = true at hu
    set w := u ++ω w'
    let g : ℕ → ℕ := fun k => u.length + f k
    have hg0 : g 0 = u.length := by simp [g, hf0]
    have hg_mono : StrictMono g := fun a b hab => Nat.add_lt_add_left (hf_mono hab) u.length
    have hex_blk : ∀ t, u.length ≤ t → ∃ k, g k ≤ t ∧ t < g (k + 1) := by
      intro t ht
      have hex_gt : ∃ m, t < g m := ⟨t + 1, by
        have := strictMono_id_le hf_mono (t + 1); dsimp [g]; omega⟩
      let m := Nat.find hex_gt
      have hm_gt : t < g m := Nat.find_spec hex_gt
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, hg0] at hm_gt; omega
      refine ⟨m - 1, ?_, ?_⟩
      · have hnot := Nat.find_min hex_gt (show m - 1 < m by omega); omega
      · have : m - 1 + 1 = m := by omega
        rwa [this]
    let blk (t : ℕ) (ht : u.length ≤ t) : ℕ := Nat.find (hex_blk t ht)
    have hblk_spec : ∀ t (ht : u.length ≤ t), g (blk t ht) ≤ t ∧ t < g (blk t ht + 1) :=
      fun t ht => Nat.find_spec (hex_blk t ht)
    have hblk_unique : ∀ t (ht : u.length ≤ t) k, g k ≤ t → t < g (k + 1) → blk t ht = k := by
      intro t ht k h1 h2
      have ⟨hb1, hb2⟩ := hblk_spec t ht
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : g (blk t ht + 1) ≤ g k := hg_mono.monotone (by omega); omega
      · have : g (k + 1) ≤ g (blk t ht) := hg_mono.monotone (by omega); omega
    let r : ℕ → Fin A.states := fun t =>
      if ht : t < u.length then
        ⟨(evalFinDFA stepU startU (takeOmega t w)).val, by
          have := (evalFinDFA stepU startU (takeOmega t w)).isLt; dsimp [A, nbwOfDFAs]; omega⟩
      else
        let ht' : u.length ≤ t := by omega
        let k := blk t ht'
        if t = g k then hub
        else
          ⟨nU + (evalFinDFA stepV startV (sliceOmega (g k) t w)).val, by
            have := (evalFinDFA stepV startV (sliceOmega (g k) t w)).isLt
            dsimp [A, nbwOfDFAs]; omega⟩
    have hr_at_g : ∀ k, r (g k) = hub := by
      intro k
      have hge : u.length ≤ g k := by dsimp [g]; omega
      have hnot : ¬ g k < u.length := by omega
      have hbk : blk (g k) hge = k := hblk_unique (g k) hge k (le_refl _) (hg_mono (Nat.lt_succ_self k))
      simp only [r, hnot, ↓reduceDIte, hbk, ↓reduceIte]
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · by_cases hu0 : 0 < u.length
      · simp [nbwOfDFAs, r, hu0, takeOmega_zero, evalFinDFA, startU.isLt]
      · have hul : u.length = 0 := by omega
        have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hul
        have h0 : g 0 = 0 := by simp [hg0, hul]
        have hr0 : r 0 = hub := by rw [← h0]; exact hr_at_g 0
        rw [hr0]
        have hnot : ¬ hub.val < nU := by dsimp [hub]; omega
        simp only [nbwOfDFAs, hnot, ↓reduceDIte, hub, ↓reduceIte]
        simpa [hu_nil, evalFinDFA] using hu
    · intro t
      by_cases ht1 : t + 1 < u.length
      · have ht0 : t < u.length := by omega
        have hrt_val : (r t).val = (evalFinDFA stepU startU (takeOmega t w)).val := by
          simp only [r, ht0, ↓reduceDIte]
        have hltU : (r t).val < nU := by rw [hrt_val]; exact (evalFinDFA _ _ _).isLt
        simp only [nbwOfDFAs, hltU, ↓reduceDIte]
        have hfin : (⟨(r t).val, hltU⟩ : Fin nU) = evalFinDFA stepU startU (takeOmega t w) :=
          Fin.ext hrt_val
        have hEq : (r (t + 1)).val = (stepU ⟨(r t).val, hltU⟩ (w t)).val := by
          simp only [r, ht1, ↓reduceDIte]
          rw [hfin, takeOmega_succ, evalFinDFA_append_singleton]
        simp [hEq]
      · by_cases ht0 : t < u.length
        · have hteq : t + 1 = u.length := by omega
          have hrt1 : r (t + 1) = hub := by rw [hteq, ← hg0]; exact hr_at_g 0
          have hrt_val : (r t).val = (evalFinDFA stepU startU (takeOmega t w)).val := by
            simp only [r, ht0, ↓reduceDIte]
          have hltU : (r t).val < nU := by rw [hrt_val]; exact (evalFinDFA _ _ _).isLt
          rw [hrt1]
          simp only [nbwOfDFAs, hltU, ↓reduceDIte, hub]
          have hne_p : ¬ (nU + nV = (stepU ⟨(r t).val, hltU⟩ (w t)).val) := by
            have := (stepU ⟨(r t).val, hltU⟩ (w t)).isLt; omega
          have hfin : (⟨(r t).val, hltU⟩ : Fin nU) = evalFinDFA stepU startU (takeOmega t w) :=
            Fin.ext hrt_val
          have heval : stepU ⟨(r t).val, hltU⟩ (w t) = evalFinDFA stepU startU u := by
            rw [hfin, ← evalFinDFA_append_singleton stepU startU (takeOmega t w) (w t),
              ← takeOmega_succ t w, hteq]
            simp [w, takeOmega_appendOmega]
          simp only [hne_p, ↓reduceIte]
          rw [heval]
          exact hu
        · have hge : u.length ≤ t := by omega
          have hge1 : u.length ≤ t + 1 := by omega
          set k := blk t hge with hk_def
          have hk_spec : g k ≤ t ∧ t < g (k + 1) := by
            rw [hk_def]; exact hblk_spec t hge
          by_cases htg : t = g k
          · have hrt : r t = hub := by rw [htg]; exact hr_at_g k
            rw [hrt]
            have hnot1 : ¬ hub.val < nU := by dsimp [hub]; omega
            have hnot2 : ¬ hub.val < nU + nV := by dsimp [hub]; omega
            simp only [nbwOfDFAs, hnot1, hnot2, ↓reduceDIte]
            by_cases h1 : t + 1 < g (k + 1)
            · have hbk1 : blk (t + 1) hge1 = k := hblk_unique (t + 1) hge1 k (by omega) h1
              have hne : t + 1 ≠ g k := by omega
              have hrt1 : (r (t + 1)).val = nU + (stepV startV (w t)).val := by
                have hsl : sliceOmega (g k) (t + 1) w = [w t] := by
                  rw [← htg, sliceOmega_succ (le_refl _), sliceOmega_self, List.nil_append]
                simp only [r, ht1, ↓reduceDIte, hbk1, hne, ↓reduceIte, hsl]
                rfl
              simp [hrt1]
            · have hteq : t + 1 = g (k + 1) := by omega
              have hrt1 : r (t + 1) = hub := by rw [hteq]; exact hr_at_g (k + 1)
              rw [hrt1]
              have hne_v : ¬ (nU + nV = nU + (stepV startV (w t)).val) := by
                have := (stepV startV (w t)).isLt; omega
              simp only [hub, hne_v, ↓reduceIte]
              have hsl : sliceOmega (f k) (f (k + 1)) w' = [w t] := by
                have hdrop : w' = dropOmega u.length w := (dropOmega_appendOmega u w').symm
                rw [hdrop, sliceOmega_dropOmega]
                change sliceOmega (g k) (g (k + 1)) w = [w t]
                rw [← htg, ← hteq, sliceOmega_succ (le_refl _), sliceOmega_self, List.nil_append]
              have hv : accV (evalFinDFA stepV startV (sliceOmega (f k) (f (k + 1)) w')) = true :=
                hfv k
              simpa [hsl, evalFinDFA] using hv
          · have hgt : g k < t := by omega
            have hrt_val : (r t).val = nU + (evalFinDFA stepV startV (sliceOmega (g k) t w)).val := by
              simp only [r, ht0, ↓reduceDIte, ← hk_def, htg, ↓reduceIte]
            have hnot1 : ¬ (r t).val < nU := by rw [hrt_val]; omega
            have hlt2 : (r t).val < nU + nV := by
              rw [hrt_val]
              have := (evalFinDFA stepV startV (sliceOmega (g k) t w)).isLt; omega
            have hfin : (⟨(r t).val - nU, by omega⟩ : Fin nV) =
                evalFinDFA stepV startV (sliceOmega (g k) t w) := by
              apply Fin.ext; dsimp; omega
            simp only [nbwOfDFAs, hnot1, hlt2, ↓reduceDIte]
            by_cases h1 : t + 1 < g (k + 1)
            · have hbk1 : blk (t + 1) hge1 = k := hblk_unique (t + 1) hge1 k (by omega) h1
              have hne : t + 1 ≠ g k := by omega
              have hrt1 : (r (t + 1)).val =
                  nU + (stepV ⟨(r t).val - nU, by omega⟩ (w t)).val := by
                simp only [r, ht1, ↓reduceDIte, hbk1, hne, ↓reduceIte]
                rw [hfin, sliceOmega_succ (by omega), evalFinDFA_append_singleton]
              simp [hrt1]
            · have hteq : t + 1 = g (k + 1) := by omega
              have hrt1 : r (t + 1) = hub := by rw [hteq]; exact hr_at_g (k + 1)
              rw [hrt1]
              have hne_v : ¬ (nU + nV = nU + (stepV ⟨(r t).val - nU, by omega⟩ (w t)).val) := by
                have := (stepV ⟨(r t).val - nU, by omega⟩ (w t)).isLt; omega
              simp only [hub, hne_v, ↓reduceIte]
              rw [hfin]
              have hsl : sliceOmega (f k) (f (k + 1)) w' = sliceOmega (g k) t w ++ [w t] := by
                have hdrop : w' = dropOmega u.length w := (dropOmega_appendOmega u w').symm
                rw [hdrop, sliceOmega_dropOmega]
                change sliceOmega (g k) (g (k + 1)) w = _
                rw [← hteq]
                exact sliceOmega_succ (by omega) w
              have hv : accV (evalFinDFA stepV startV (sliceOmega (f k) (f (k + 1)) w')) = true :=
                hfv k
              simpa [hsl, evalFinDFA_append_singleton] using hv
    · refine infOften_of_strictMono hg_mono fun k => ?_
      rw [hr_at_g k]
      simp [nbwOfDFAs, hub]

/-- Every product `U · V^ω` of regular finite-word languages `U, V` is `NBW`-recognizable. -/
theorem isNBWRecognizable_appendOmega_omegaPower {α : Type} {U V : Language α}
    (hU : U.IsRegular) (hV : V.IsRegular) :
    IsNBWRecognizable (langAppendOmega U (omegaPowerLang V)) := by
  classical
  obtain ⟨QU, hQU, DU, rfl⟩ := hU
  obtain ⟨QV, hQV, DV, rfl⟩ := hV
  let eU : QU ≃ Fin (Fintype.card QU) := Fintype.equivFin QU
  let eV : QV ≃ Fin (Fintype.card QV) := Fintype.equivFin QV
  let DU' : DFA α (Fin (Fintype.card QU)) := DFA.reindex eU DU
  let DV' : DFA α (Fin (Fintype.card QV)) := DFA.reindex eV DV
  refine ⟨nbwOfDFAs DU'.step DU'.start (fun q => decide (q ∈ DU'.accept))
    DV'.step DV'.start (fun q => decide (q ∈ DV'.accept)), ?_⟩
  rw [nbwOfDFAs_lang]
  have hUeq : { u | decide (evalFinDFA DU'.step DU'.start u ∈ DU'.accept) = true } = DU.accepts := by
    ext u
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, evalFinDFA_eq_dfa_evalFrom]
    change u ∈ DU'.accepts ↔ u ∈ DU.accepts
    rw [DFA.accepts_reindex]
  have hVeq : { v | decide (evalFinDFA DV'.step DV'.start v ∈ DV'.accept) = true } = DV.accepts := by
    ext v
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, evalFinDFA_eq_dfa_evalFrom]
    change v ∈ DV'.accepts ↔ v ∈ DV.accepts
    rw [DFA.accepts_reindex]
  rw [hUeq, hVeq]

/-- Every `ω`-regular language is recognized by an `NBW`. -/
theorem isNBWRecognizable_of_isOmegaRegular {α : Type} {L : OmegaLang α}
    (hL : IsOmegaRegular L) : IsNBWRecognizable L := by
  obtain ⟨m, U, V, hreg, rfl⟩ := hL
  induction m with
  | zero =>
    refine ⟨nbwEmpty α, ?_⟩
    ext w
    simp
  | succ m ih =>
    obtain ⟨A₀, hA₀⟩ := isNBWRecognizable_appendOmega_omegaPower (hreg 0).1 (hreg 0).2
    obtain ⟨Arest, hArest⟩ := ih (fun i => U i.succ) (fun i => V i.succ) (fun i => hreg i.succ)
    refine ⟨nbwUnion A₀ Arest, ?_⟩
    rw [nbwUnion_lang, hA₀, hArest]
    ext w
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨0, h0⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      refine Fin.cases ?_ ?_ i hi
      · exact Or.inl
      · intro j hj; exact Or.inr ⟨j, hj⟩

/-- NFA induced by an `NBW` `A` with start set `S` and accepting set `F`, used to show finite-run
languages are regular. -/
def NBW.toNFA {α : Type} (A : NBW α) (S F : Set (Fin A.states)) : NFA α (Fin A.states) where
  step := fun q a => { q' | A.step q a q' = true }
  start := S
  accept := F

/-- `q' ∈ (A.toNFA S F).evalFrom S u` iff some `s ∈ S` has a `FinRun` on `u` to `q'`. -/
theorem NBW.toNFA_evalFrom_iff {α : Type} (A : NBW α) (S F : Set (Fin A.states))
    (u : List α) (q' : Fin A.states) :
    q' ∈ (A.toNFA S F).evalFrom S u ↔ ∃ s ∈ S, A.FinRun u s q' := by
  induction u using List.reverseRecOn generalizing q' with
  | nil =>
    simp [NBW.toNFA, NFA.evalFrom_nil]
  | append_singleton u a ih =>
    rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    constructor
    · rintro ⟨q₁, hq₁, hstep⟩
      obtain ⟨s, hs, hrun⟩ := (ih q₁).mp hq₁
      refine ⟨s, hs, (A.finRun_append u [a] s q').mpr ⟨q₁, hrun, ?_⟩⟩
      simpa [NBW.toNFA] using hstep
    · rintro ⟨s, hs, hrun⟩
      obtain ⟨q₁, hrun1, hrun2⟩ := (A.finRun_append u [a] s q').mp hrun
      refine ⟨q₁, (ih q₁).mpr ⟨s, hs, hrun1⟩, ?_⟩
      simpa [NBW.toNFA] using hrun2

/-- For any `S, F : Set (Fin A.states)`, the finite-run language
`{ u | ∃ s ∈ S, ∃ q ∈ F, A.FinRun u s q }` is regular. -/
theorem NBW.finRun_language_isRegular {α : Type} (A : NBW α) (S F : Set (Fin A.states)) :
    Language.IsRegular ({ u | ∃ s ∈ S, ∃ q ∈ F, A.FinRun u s q } : Language α) := by
  refine ⟨Set (Fin A.states), inferInstance, (A.toNFA S F).toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  ext u
  change (∃ q ∈ F, q ∈ (A.toNFA S F).evalFrom S u) ↔ ∃ s ∈ S, ∃ q ∈ F, A.FinRun u s q
  constructor
  · rintro ⟨q, hqF, hq⟩
    obtain ⟨s, hsS, hrun⟩ := (A.toNFA_evalFrom_iff S F u q).mp hq
    exact ⟨s, hsS, q, hqF, hrun⟩
  · rintro ⟨s, hsS, q, hqF, hrun⟩
    exact ⟨q, hqF, (A.toNFA_evalFrom_iff S F u q).mpr ⟨s, hsS, hrun⟩⟩

/-- Every `NBW`-recognizable `ω`-language is `ω`-regular (`⋃_{q ∈ F} U_q · V_q^ω`). -/
theorem isOmegaRegular_of_isNBWRecognizable {α : Type} {L : OmegaLang α}
    (hL : IsNBWRecognizable L) : IsOmegaRegular L := by
  obtain ⟨A, rfl⟩ := hL
  let accList : List (Fin A.states) := (List.finRange A.states).filter (fun q => A.accept q)
  let U : Fin accList.length → Language α := fun i =>
    { u | ∃ s, A.start s = true ∧ A.FinRun u s accList[i] }
  let V : Fin accList.length → Language α := fun i =>
    { v | A.FinRun v accList[i] accList[i] }
  refine ⟨accList.length, U, V, ?_, ?_⟩
  · intro i
    constructor
    · have hreg := A.finRun_language_isRegular { s | A.start s = true } { accList[i] }
      have hEq : U i = { u | ∃ s ∈ ({ s | A.start s = true } : Set (Fin A.states)),
          ∃ q ∈ ({ accList[i] } : Set (Fin A.states)), A.FinRun u s q } := by
        ext u; simp [U]
      rw [hEq]; exact hreg
    · have hreg := A.finRun_language_isRegular { accList[i] } { accList[i] }
      have hEq : V i = { v | ∃ s ∈ ({ accList[i] } : Set (Fin A.states)),
          ∃ q ∈ ({ accList[i] } : Set (Fin A.states)), A.FinRun v s q } := by
        ext v; simp [V]
      rw [hEq]; exact hreg
  · ext w
    simp only [NBW.mem_lang, Set.mem_iUnion]
    constructor
    · rintro ⟨r, hrun, hacc⟩
      obtain ⟨q, hqInf⟩ := exists_infOften_eq_of_fintype hacc r
      have hq_acc : A.accept q = true := by
        obtain ⟨k, _, hka, hkq⟩ := hqInf 0
        rwa [← hkq]
      have hq_mem : q ∈ accList := by
        simp [accList, hq_acc]
      obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem hq_mem
      have hinf_q : InfOften (fun k => r k = q) := fun N =>
        let ⟨k, hk, _, hkq⟩ := hqInf N; ⟨k, hk, hkq⟩
      let g := leastWitnessSeq (fun k => r k = q) hinf_q
      have hg_mono : StrictMono g := leastWitnessSeq_strictMono _ hinf_q
      have hg_eq : ∀ k, r (g k) = q := leastWitnessSeq_spec _ hinf_q
      refine ⟨⟨i, hi_lt⟩, takeOmega (g 0) w, ?_, dropOmega (g 0) w, ?_,
        (takeOmega_appendOmega_dropOmega (g 0) w).symm⟩
      · refine ⟨r 0, hrun.1, ?_⟩
        change A.FinRun (takeOmega (g 0) w) (r 0) accList[i]
        rw [hi, ← hg_eq 0, ← sliceOmega_zero]
        exact hrun.finRun_slice (Nat.zero_le _)
      · refine ⟨fun k => g k - g 0, by simp, ?_, fun k => ?_⟩
        · intro a b hab
          have h1 := hg_mono.monotone (Nat.zero_le a)
          have h2 := hg_mono hab
          dsimp only
          omega
        · rw [sliceOmega_dropOmega]
          have h1 : g 0 + (g k - g 0) = g k := by
            have := hg_mono.monotone (Nat.zero_le k); omega
          have h2 : g 0 + (g (k + 1) - g 0) = g (k + 1) := by
            have := hg_mono.monotone (Nat.zero_le (k + 1)); omega
          rw [h1, h2]
          change A.FinRun (sliceOmega (g k) (g (k + 1)) w) accList[i] accList[i]
          rw [hi]
          have hrun_seg := hrun.finRun_slice (hg_mono (Nat.lt_succ_self k)).le
          rwa [hg_eq k, hg_eq (k + 1)] at hrun_seg
    · rintro ⟨i, u, ⟨s₀, hs₀, hpref⟩, w', ⟨f, hf0, hf_mono, hfv⟩, rfl⟩
      let q := accList[i]
      have hq_acc : A.accept q = true := by
        have hmem : q ∈ accList := List.getElem_mem _
        simpa [accList] using hmem
      let g : ℕ → ℕ := fun k => u.length + f k
      have hg_mono : StrictMono g := fun a b hab => Nat.add_lt_add_left (hf_mono hab) u.length
      have hg0 : g 0 = u.length := by simp [g, hf0]
      have hseg : ∀ k, A.FinRun (sliceOmega (g k) (g (k + 1)) (u ++ω w')) q q := by
        intro k
        have hdrop : sliceOmega (f k) (f (k + 1)) w' = sliceOmega (g k) (g (k + 1)) (u ++ω w') := by
          conv_lhs => rw [← dropOmega_appendOmega u w']
          rw [sliceOmega_dropOmega]
        rw [← hdrop]
        exact hfv k
      refine A.accepts_of_slice_runs g hg_mono (fun _ => q) s₀ hs₀ ?_ hseg ?_
      · rw [hg0, takeOmega_appendOmega]; exact hpref
      · intro N
        exact ⟨N, le_refl _, (hseg N).toFinRunHit_of_accept_start hq_acc⟩

/-- **Büchi (`1962`) Equivalence Theorem (`NBW = ω-Reg`):** An `ω`-language is recognized by a
nondeterministic Büchi automaton iff it is `ω`-regular. -/
theorem buchi62_nbw_iff_omega_regular {α : Type} (L : OmegaLang α) :
    IsNBWRecognizable L ↔ IsOmegaRegular L :=
  ⟨isOmegaRegular_of_isNBWRecognizable, isNBWRecognizable_of_isOmegaRegular⟩

end PNP.Buchi62OmegaAutomataCore
