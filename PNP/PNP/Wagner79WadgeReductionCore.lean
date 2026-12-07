/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Basic
import PNP.Wagner79MullerChainCore

/-!
# Wagner (`1979`) Continuous Wadge Reductions, Chain Invariance, and Canonical Hard Languages

This module establishes the topological invariance of Wagner alternating loop chains under
continuous Wadge reductions on Cantor space `α^ω`, together with concrete finite-state Mealy
transducer reductions and canonical Wadge-complete binary languages `W_{m, 0}` and `W_{m, 1}`
for every parity-index level `(m, s)`.

## Main Contents

1. **Continuity on Cantor Space, Mealy Transducers, and Wadge Reducibility:**
   - Prefix-determined continuity (`ContinuousOmega`) and 1-Lipschitz maps (`LipschitzOmega`)
     on `OmegaWord α = ℕ → α`, concrete finite-state Mealy transducers (`MealyTransducer`),
     Mealy reducibility (`MealyRed`), and continuous Wadge reducibility (`WadgeRed`,
     `StrictWadgeRed`).
2. **Topological Preservation of Alternating Loop Chains (`wadgeRed_mono_wagnerChain`):**
   - Prefix-forcing predicate (`Forces f u x`) and finite-state reachability minimization over
     nested cycle-generator extensions (`reachB`, `exists_min_reachB`), lifting any alternating
     loop chain of length `k` in `A` along an arbitrary continuous Wadge reduction
     `L(A) ≤_W L(B)` to an alternating loop chain of length `k` and identical starting polarity
     in `B` (`wadgeRed_mono_altChain`).
   - Immediate corollary: `d⁺(A)`, `d⁻(A)`, and `wagnerIndex A` are **Wadge-monotone language
     invariants** independent of the recognizing deterministic Muller automaton.
3. **Canonical Hard Binary Languages `W_{m, 0}` and `W_{m, 1}`:**
   - Explicit `m`-state binary reset-counter parity automata (`canonWDPA m hm s`) recognizing
     `canonLang m hm s : OmegaLang Bool`, with exact alternating chain indices `d⁺ = m, d⁻ = m - 1`
     for `s = 0` and `d⁻ = m, d⁺ = m - 1` for `s = 1`.
   - Constructive 1-Lipschitz block-encoding reduction proving **Wadge completeness** of
     `canonLang m hm s` for all deterministic parity automata of index `(m, s)`
     (`canonLang_wadgeComplete`).
   - Strict Wadge incomparability of dual canonical languages (`canonLang_incomparable_left`,
     `canonLang_incomparable_right`) and strict ascension `W_{m, s} <_W W_{m + 1, t}` for all
     `s, t ∈ {0, 1}` (`canonLang_strictWadgeRed_succ`).
-/

namespace PNP.Wagner79WadgeReductionCore

open PNP.Wagner79MullerChainCore

/-! ## Section 1: Continuous Maps, Mealy Transducers, and Wadge Reducibility -/

/-- Continuity of a map `f : α^ω → β^ω` in the Cantor (product discrete) topology: every finite
output prefix of length `n` is determined by a finite input prefix of some length `m`. -/
def ContinuousOmega {α β : Type} (f : OmegaWord α → OmegaWord β) : Prop :=
  ∀ (w : OmegaWord α) (n : ℕ), ∃ m : ℕ,
    ∀ w' : OmegaWord α, (∀ i < m, w' i = w i) → (∀ j < n, f w' j = f w j)

/-- A map `f : α^ω → β^ω` is 1-Lipschitz (causal / online) if the first `n` output symbols
depend only on the first `n` input symbols. -/
def LipschitzOmega {α β : Type} (f : OmegaWord α → OmegaWord β) : Prop :=
  ∀ (w w' : OmegaWord α) (n : ℕ), (∀ i < n, w' i = w i) → (∀ j < n, f w' j = f w j)

/-- Every 1-Lipschitz map on `ω`-words is continuous in the Cantor topology. -/
theorem ContinuousOmega.of_lipschitz {α β : Type} {f : OmegaWord α → OmegaWord β}
    (hf : LipschitzOmega f) : ContinuousOmega f :=
  fun w n => ⟨n, fun w' => hf w w' n⟩

/-- The identity map on `ω`-words is continuous. -/
theorem ContinuousOmega.id {α : Type} : ContinuousOmega (fun w : OmegaWord α => w) :=
  fun _ n => ⟨n, fun _ h => h⟩

/-- Composition of continuous maps on `ω`-words is continuous. -/
theorem ContinuousOmega.comp {α β γ : Type} {f : OmegaWord α → OmegaWord β}
    {g : OmegaWord β → OmegaWord γ} (hg : ContinuousOmega g) (hf : ContinuousOmega f) :
    ContinuousOmega (fun w => g (f w)) := by
  intro w n
  obtain ⟨k, hk⟩ := hg (f w) n
  obtain ⟨m, hm⟩ := hf w k
  exact ⟨m, fun w' hw' => hk (f w') (hm w' hw')⟩

/-- A finite-state deterministic Mealy transducer mapping `α^ω → β^ω` symbol by symbol. -/
structure MealyTransducer (α β S : Type) where
  -- Initial transducer state.
  start : S
  -- State transition function.
  step : S → α → S
  -- Output symbol emitted on each transition.
  out : S → α → β

/-- State trajectory of a Mealy transducer on an `ω`-word `w`. -/
def MealyTransducer.run {α β S : Type} (M : MealyTransducer α β S) (w : OmegaWord α) : ℕ → S
  | 0 => M.start
  | t + 1 => M.step (M.run w t) (w t)

/-- Output `ω`-word produced by a Mealy transducer on `w`. -/
def MealyTransducer.eval {α β S : Type} (M : MealyTransducer α β S) (w : OmegaWord α) :
    OmegaWord β :=
  fun t => M.out (M.run w t) (w t)

/-- The state `M.run w t` depends only on the first `t` input symbols `w 0, ..., w (t - 1)`. -/
theorem MealyTransducer.run_congr {α β S : Type} (M : MealyTransducer α β S)
    {w w' : OmegaWord α} {t : ℕ} (h : ∀ i < t, w' i = w i) :
    M.run w' t = M.run w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [MealyTransducer.run]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]

/-- Every Mealy transducer induces a 1-Lipschitz map on `ω`-words. -/
theorem MealyTransducer.lipschitz_eval {α β S : Type} (M : MealyTransducer α β S) :
    LipschitzOmega M.eval := by
  intro w w' n h j hj
  simp only [MealyTransducer.eval]
  rw [M.run_congr (fun i hi => h i (Nat.lt_trans hi hj)), h j hj]

/-- Every Mealy transducer induces a continuous map on `ω`-words. -/
theorem MealyTransducer.continuous_eval {α β S : Type} (M : MealyTransducer α β S) :
    ContinuousOmega M.eval :=
  ContinuousOmega.of_lipschitz M.lipschitz_eval

/-- Continuous Wadge reducibility `L₁ ≤_W L₂` on Cantor spaces `α^ω` and `β^ω`. -/
def WadgeRed {α β : Type} (L₁ : OmegaLang α) (L₂ : OmegaLang β) : Prop :=
  ∃ f : OmegaWord α → OmegaWord β, ContinuousOmega f ∧ ∀ w, w ∈ L₁ ↔ f w ∈ L₂

/-- Strict Wadge reducibility `L₁ <_W L₂`. -/
def StrictWadgeRed {α β : Type} (L₁ : OmegaLang α) (L₂ : OmegaLang β) : Prop :=
  WadgeRed L₁ L₂ ∧ ¬ WadgeRed L₂ L₁

/-- Finite-state Mealy-transducer reducibility `L₁ ≤_M L₂`. -/
def MealyRed {α β : Type} (L₁ : OmegaLang α) (L₂ : OmegaLang β) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (M : MealyTransducer α β S), ∀ w, w ∈ L₁ ↔ M.eval w ∈ L₂

/-- Wadge reducibility is reflexive. -/
theorem WadgeRed.refl {α : Type} (L : OmegaLang α) : WadgeRed L L :=
  ⟨id, ContinuousOmega.id, fun _ => Iff.rfl⟩

/-- Wadge reducibility is transitive. -/
theorem WadgeRed.trans {α β γ : Type} {L₁ : OmegaLang α} {L₂ : OmegaLang β} {L₃ : OmegaLang γ}
    (h₁₂ : WadgeRed L₁ L₂) (h₂₃ : WadgeRed L₂ L₃) : WadgeRed L₁ L₃ := by
  obtain ⟨f, hf, hfEq⟩ := h₁₂
  obtain ⟨g, hg, hgEq⟩ := h₂₃
  exact ⟨fun w => g (f w), hg.comp hf, fun w => (hfEq w).trans (hgEq (f w))⟩

/-- Every Mealy-transducer reduction is a continuous Wadge reduction. -/
theorem WadgeRed.of_mealyRed {α β : Type} {L₁ : OmegaLang α} {L₂ : OmegaLang β}
    (h : MealyRed L₁ L₂) : WadgeRed L₁ L₂ := by
  obtain ⟨S, _, M, hM⟩ := h
  exact ⟨M.eval, M.continuous_eval, hM⟩

/-- Wadge reducibility is preserved under complementation. -/
theorem WadgeRed.compl {α β : Type} {L₁ : OmegaLang α} {L₂ : OmegaLang β}
    (h : WadgeRed L₁ L₂) : WadgeRed L₁ᶜ L₂ᶜ := by
  obtain ⟨f, hf, hfEq⟩ := h
  exact ⟨f, hf, fun w => not_congr (hfEq w)⟩

/-! ## Section 2: Topological Preservation of Alternating Loop Chains -/

/-- Repeats a finite word `v` exactly `r` times. -/
def repeatWord {α : Type} (v : List α) : ℕ → List α
  | 0 => []
  | r + 1 => v ++ repeatWord v r

/-- Length of `repeatWord v r` is `r * v.length`. -/
@[simp] theorem repeatWord_length {α : Type} (v : List α) (r : ℕ) :
    (repeatWord v r).length = r * v.length := by
  induction r with
  | zero => simp [repeatWord]
  | succ r ih =>
    simp only [repeatWord, List.length_append, ih, Nat.succ_mul]
    omega

/-- If `v ∈ vs`, then `repeatWord v r` belongs to `WordConcat vs`. -/
theorem wordConcat_repeatWord {α : Type} {vs : List (List α)} {v : List α} (hv : v ∈ vs) (r : ℕ) :
    WordConcat vs (repeatWord v r) := by
  induction r with
  | zero => exact WordConcat.nil
  | succ r ih => exact WordConcat.cons hv ih

/-- Prepending one copy of `v` to `v^ω` leaves `v^ω` unchanged. -/
theorem appendOmega_omegaPow {α : Type} (v : List α) (hv : v ≠ []) :
    v ++ω omegaPow v hv = omegaPow v hv := by
  have hlen : 0 < v.length := List.length_pos_of_ne_nil hv
  funext i
  by_cases hi : i < v.length
  · rw [appendOmega_left v _ hi]
    simp only [omegaPow, Nat.mod_eq_of_lt hi]
  · have hge : v.length ≤ i := Nat.le_of_not_lt hi
    have heq : i = v.length + (i - v.length) := by omega
    conv_lhs => rw [heq]
    rw [appendOmega_right]
    simp only [omegaPow]
    congr 1
    conv_rhs => rw [heq]
    rw [Nat.add_mod_left]

/-- Prepending `repeatWord v r` to `v^ω` leaves `v^ω` unchanged. -/
theorem appendOmega_repeatWord_omegaPow {α : Type} (v : List α) (hv : v ≠ []) (r : ℕ) :
    repeatWord v r ++ω omegaPow v hv = omegaPow v hv := by
  induction r with
  | zero =>
    funext i
    simp [repeatWord, appendOmega]
  | succ r ih =>
    rw [repeatWord, appendOmega_assoc, ih, appendOmega_omegaPow]

/-- Finite input prefix `u` **forces** output prefix `x` under `f` when every infinite extension
of `u` maps under `f` to an `ω`-word beginning with `x`. -/
def Forces {α β : Type} (f : OmegaWord α → OmegaWord β) (u : List α) (x : List β) : Prop :=
  ∀ y : OmegaWord α, takeOmega x.length (f (u ++ω y)) = x

/-- Every input prefix forces the empty output prefix. -/
theorem forces_nil {α β : Type} (f : OmegaWord α → OmegaWord β) (u : List α) :
    Forces f u [] :=
  fun _ => rfl

/-- Extending the input prefix preserves a forced output prefix. -/
theorem forces_mono_input {α β : Type} {f : OmegaWord α → OmegaWord β} {u w : List α} {x : List β}
    (h : Forces f u x) : Forces f (u ++ w) x := by
  intro y
  rw [appendOmega_assoc]
  exact h (w ++ω y)

/-- Truncating a forced output prefix to a shorter prefix remains forced. -/
theorem forces_take_output {α β : Type} {f : OmegaWord α → OmegaWord β} {u : List α} {x : List β}
    (h : Forces f u x) {k : ℕ} (hk : k ≤ x.length) : Forces f u (x.take k) := by
  intro y
  have hlen : (x.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  rw [hlen, takeOmega_eq_take hk, h y]

/-- By continuity of `f`, any forced pair `(u, x)` can be extended along copies of a nonempty
word `v` to force an output prefix extending `x` of length at least `N`. -/
theorem forces_extend_output {α β : Type} {f : OmegaWord α → OmegaWord β}
    (hf : ContinuousOmega f) {u : List α} {x : List β} (hfx : Forces f u x)
    {v : List α} (hv : v ≠ []) (N : ℕ) :
    ∃ (r : ℕ) (z : List β),
      (x ++ z).length = max x.length N ∧ Forces f (u ++ repeatWord v r) (x ++ z) := by
  let w0 : OmegaWord α := u ++ω omegaPow v hv
  let M : ℕ := max x.length N
  obtain ⟨m, hm⟩ := hf w0 M
  have hvPos : 1 ≤ v.length := List.length_pos_of_ne_nil hv
  let u' := u ++ repeatWord v m
  let x' := takeOmega M (f w0)
  have htakeX : takeOmega x.length (f w0) = x := hfx (omegaPow v hv)
  have hxPre : x = x'.take x.length :=
    htakeX.symm.trans (takeOmega_eq_take (le_max_left x.length N) (f w0))
  let z := x'.drop x.length
  have hxz : x ++ z = x' := by
    rw [hxPre]
    exact List.take_append_drop x.length x'
  refine ⟨m, z, ?_, ?_⟩
  · rw [hxz, takeOmega_length]
  · intro y
    rw [hxz, takeOmega_length]
    apply List.ext_getElem
    · simp [x']
    · intro j hj1 hj2
      have hjM : j < M := by simpa using hj1
      rw [takeOmega_getElem, takeOmega_getElem]
      apply hm (u' ++ω y)
      · intro i hi
        have hlenU' : m ≤ u'.length := by
          have : m ≤ m * v.length := Nat.le_mul_of_pos_right m hvPos
          simp only [u', List.length_append, repeatWord_length]
          omega
        have hiU' : i < u'.length := Nat.lt_of_lt_of_le hi hlenU'
        have hw0Eq : w0 = u' ++ω omegaPow v hv := by
          simp only [w0, u', appendOmega_assoc, appendOmega_repeatWord_omegaPow]
        rw [hw0Eq, appendOmega_left u' y hiU', appendOmega_left u' _ hiU']
      · exact hjM

/-- An extension `(u', x')` of `(u, x)` using input words from `WordConcat vs` and maintaining
`Forces f u' x'`. -/
def IsExt {α β : Type} (f : OmegaWord α → OmegaWord β) (vs : List (List α))
    (u : List α) (x : List β) (u' : List α) (x' : List β) : Prop :=
  ∃ (w : List α) (z : List β),
    u' = u ++ w ∧ WordConcat vs w ∧ x' = x ++ z ∧ Forces f u' x'

/-- Reflexivity of `IsExt` on any forced pair. -/
theorem IsExt.refl {α β : Type} {f : OmegaWord α → OmegaWord β} {vs : List (List α)}
    {u : List α} {x : List β} (hf : Forces f u x) :
    IsExt f vs u x u x :=
  ⟨[], [], by simp, WordConcat.nil, by simp, hf⟩

/-- Transitivity of `IsExt`. -/
theorem IsExt.trans {α β : Type} {f : OmegaWord α → OmegaWord β} {vs : List (List α)}
    {u₁ u₂ u₃ : List α} {x₁ x₂ x₃ : List β}
    (h1 : IsExt f vs u₁ x₁ u₂ x₂) (h2 : IsExt f vs u₂ x₂ u₃ x₃) :
    IsExt f vs u₁ x₁ u₃ x₃ := by
  obtain ⟨w₁, z₁, rfl, hw₁, rfl, -⟩ := h1
  obtain ⟨w₂, z₂, rfl, hw₂, rfl, hf₃⟩ := h2
  exact ⟨w₁ ++ w₂, z₁ ++ z₂, by rw [List.append_assoc], hw₁.append hw₂,
    by rw [List.append_assoc], hf₃⟩

/-- Enlarging the generator list `vs` preserves `IsExt`. -/
theorem IsExt.mono_vs {α β : Type} {f : OmegaWord α → OmegaWord β} {vs₁ vs₂ : List (List α)}
    (hsub : ∀ v ∈ vs₁, v ∈ vs₂) {u u' : List α} {x x' : List β}
    (h : IsExt f vs₁ u x u' x') : IsExt f vs₂ u x u' x' := by
  obtain ⟨w, z, hu, hw, hx, hf⟩ := h
  exact ⟨w, z, hu, hw.mono hsub, hx, hf⟩

/-- The finite set of states of `B` reachable via forced `vs`-extensions of `(u, x)`. -/
noncomputable def reachB {α β Q₂ : Type} [Fintype Q₂]
    (f : OmegaWord α → OmegaWord β) (B : WDMA β Q₂) (vs : List (List α))
    (u : List α) (x : List β) : Finset Q₂ := by
  classical
  exact Finset.univ.filter (fun q => ∃ u' x', IsExt f vs u x u' x' ∧ B.eval x' = q)

/-- Every `vs`-extension `(u', x')` of `(u, x)` has `reachB ... u' x' ⊆ reachB ... u x`. -/
theorem reachB_subset_of_ext {α β Q₂ : Type} [Fintype Q₂]
    {f : OmegaWord α → OmegaWord β} {B : WDMA β Q₂} {vs : List (List α)}
    {u u' : List α} {x x' : List β} (hext : IsExt f vs u x u' x') :
    reachB f B vs u' x' ⊆ reachB f B vs u x := by
  classical
  intro q hq
  simp only [reachB, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨u'', x'', h2, hqEq⟩ := hq
  exact ⟨u'', x'', hext.trans h2, hqEq⟩

/-- Enlarging `vs` enlarges `reachB`. -/
theorem reachB_mono_vs {α β Q₂ : Type} [Fintype Q₂]
    {f : OmegaWord α → OmegaWord β} {B : WDMA β Q₂} {vs₁ vs₂ : List (List α)}
    (hsub : ∀ v ∈ vs₁, v ∈ vs₂) (u : List α) (x : List β) :
    reachB f B vs₁ u x ⊆ reachB f B vs₂ u x := by
  classical
  intro q hq
  simp only [reachB, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  obtain ⟨u', x', h1, hqEq⟩ := hq
  exact ⟨u', x', h1.mono_vs hsub, hqEq⟩

/-- Existence of a cardinality-minimal forced extension `(u*, x*)` of `(u, x)` whose `reachB`
set stabilizes across all further `vs`-extensions. -/
theorem exists_min_reachB {α β Q₂ : Type} [Fintype Q₂]
    (f : OmegaWord α → OmegaWord β) (B : WDMA β Q₂) (vs : List (List α))
    (u : List α) (x : List β) (hfx : Forces f u x) :
    ∃ (uStar : List α) (xStar : List β),
      IsExt f vs u x uStar xStar ∧
      ∀ u' x', IsExt f vs uStar xStar u' x' →
        reachB f B vs u' x' = reachB f B vs uStar xStar := by
  classical
  have hex : ∃ k : ℕ, ∃ u' x', IsExt f vs u x u' x' ∧ (reachB f B vs u' x').card = k :=
    ⟨(reachB f B vs u x).card, u, x, IsExt.refl hfx, rfl⟩
  let kMin := Nat.find hex
  obtain ⟨uStar, xStar, hExtStar, hCardStar⟩ := Nat.find_spec hex
  have hkEq : (reachB f B vs uStar xStar).card = kMin := hCardStar
  refine ⟨uStar, xStar, hExtStar, ?_⟩
  intro u' x' hExt'
  have hsub : reachB f B vs u' x' ⊆ reachB f B vs uStar xStar := reachB_subset_of_ext hExt'
  have hge : kMin ≤ (reachB f B vs u' x').card :=
    Nat.find_min' hex ⟨u', x', hExtStar.trans hExt', rfl⟩
  rw [← hkEq] at hge
  exact Finset.eq_of_subset_of_card_le hsub hge

/-- Extracting the `Forces` component from an `IsExt` witness. -/
theorem IsExt.forces {α β : Type} {f : OmegaWord α → OmegaWord β} {vs : List (List α)}
    {u u' : List α} {x x' : List β} (h : IsExt f vs u x u' x') : Forces f u' x' := by
  obtain ⟨-, -, -, -, -, hf⟩ := h
  exact hf

/-- Given a minimal forced pair `(uStar, xStar)` for `vs` containing a nonempty cycle `v`,
construct an `ω`-word extending `uStar` solely by `vs` that uses `v` infinitely often while
visiting every state of `reachB f B vs uStar xStar` infinitely often and never leaving it
after `xStar.length`. -/
theorem exists_realizing_word_of_min_reachB {α β Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA β Q₂)
    (f : OmegaWord α → OmegaWord β) (hf : ContinuousOmega f)
    (vs : List (List α)) (q₀ : Q₁) (L : Finset Q₁) (hq₀ : q₀ ∈ L)
    (v : List α) (hvMem : v ∈ vs) (hvNe : v ≠ [])
    (hvStates : pathStates A.step q₀ v = L)
    (hgen : ∀ g ∈ vs, A.evalFrom q₀ g = q₀ ∧ pathStates A.step q₀ g ⊆ L)
    (uStar : List α) (xStar : List β) (hAStar : A.eval uStar = q₀)
    (hfxStar : Forces f uStar xStar)
    (hMin : ∀ u' x', IsExt f vs uStar xStar u' x' →
      reachB f B vs u' x' = reachB f B vs uStar xStar) :
    ∃ w : OmegaWord α,
      infFinset (A.run w) = L ∧ infFinset (B.run (f w)) = reachB f B vs uStar xStar := by
  classical
  let S : Finset Q₂ := reachB f B vs uStar xStar
  have hSne : S.Nonempty := by
    refine ⟨B.eval xStar, ?_⟩
    simp only [S, reachB, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨uStar, xStar, IsExt.refl hfxStar, rfl⟩
  let qs : List Q₂ := S.toList
  have hqsPos : 0 < qs.length := by
    have hne : qs ≠ [] := by
      intro hnil
      obtain ⟨q, hq⟩ := hSne
      have hmem : q ∈ qs := Finset.mem_toList.mpr hq
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    exact List.length_pos_of_ne_nil hne
  have hvPos : 0 < v.length := List.length_pos_of_ne_nil hvNe
  -- One step extending `(u, x)` to append `v`, grow `x` strictly, and hit target `q ∈ S`.
  have hstep_ex : ∀ (u : List α) (x : List β) (n : ℕ),
      IsExt f vs uStar xStar u x →
      ∃ (u' : List α) (x' : List β),
        IsExt f vs u x u' x' ∧
        (∃ wRest, u' = u ++ v ++ wRest ∧ WordConcat vs wRest) ∧
        x.length < x'.length ∧
        B.eval x' = qs[n % qs.length]'(Nat.mod_lt n hqsPos) := by
    intro u x n hExt
    have hfx : Forces f u x := hExt.forces
    -- Step 1: append `v`.
    have hfx1 : Forces f (u ++ v) x := forces_mono_input hfx
    -- Step 2: extend output length strictly beyond `x.length`.
    obtain ⟨r, z1, hlen1, hfx2⟩ := forces_extend_output hf hfx1 hvNe (x.length + 1)
    let u2 := (u ++ v) ++ repeatWord v r
    let x2 := x ++ z1
    have hExt2 : IsExt f vs u x u2 x2 :=
      ⟨v ++ repeatWord v r, z1, by simp [u2, List.append_assoc],
        WordConcat.cons hvMem (wordConcat_repeatWord hvMem r), rfl, hfx2⟩
    have hReachEq : reachB f B vs u2 x2 = S := hMin u2 x2 (hExt.trans hExt2)
    let qTarget := qs[n % qs.length]'(Nat.mod_lt n hqsPos)
    have hqMem : qTarget ∈ reachB f B vs u2 x2 := by
      rw [hReachEq]
      exact Finset.mem_toList.mp (List.getElem_mem _)
    simp only [reachB, Finset.mem_filter, Finset.mem_univ, true_and] at hqMem
    obtain ⟨u3, x3, hExt3, hB3⟩ := hqMem
    obtain ⟨w3, z3, rfl, hw3, rfl, hfx3⟩ := hExt3
    refine ⟨u2 ++ w3, x2 ++ z3,
      hExt2.trans ⟨w3, z3, rfl, hw3, rfl, hfx3⟩,
      ⟨repeatWord v r ++ w3, by simp [u2, List.append_assoc],
        (wordConcat_repeatWord hvMem r).append hw3⟩,
      ?_, hB3⟩
    have hlt : x.length < x2.length := by
      change x2.length = max x.length (x.length + 1) at hlen1
      omega
    simp only [List.length_append]
    omega
  -- Recursively build the growing sequence of pairs `(U n, X n)`.
  let State := { p : List α × List β // IsExt f vs uStar xStar p.1 p.2 }
  let initSt : State := ⟨(uStar, xStar), IsExt.refl hfxStar⟩
  let nextSt : ℕ → State → State := fun n s =>
    let h := hstep_ex s.1.1 s.1.2 n s.2
    ⟨(h.choose, h.choose_spec.choose), s.2.trans h.choose_spec.choose_spec.1⟩
  let seq : ℕ → State := Nat.rec initSt nextSt
  let U : ℕ → List α := fun n => (seq n).1.1
  let X : ℕ → List β := fun n => (seq n).1.2
  have hSeqExt : ∀ n, IsExt f vs uStar xStar (U n) (X n) := fun n => (seq n).2
  have hStepProps : ∀ n,
      IsExt f vs (U n) (X n) (U (n + 1)) (X (n + 1)) ∧
      (∃ wRest, U (n + 1) = U n ++ v ++ wRest ∧ WordConcat vs wRest) ∧
      (X n).length < (X (n + 1)).length ∧
      B.eval (X (n + 1)) = qs[n % qs.length]'(Nat.mod_lt n hqsPos) := by
    intro n
    exact (hstep_ex (U n) (X n) n (hSeqExt n)).choose_spec.choose_spec
  have hULenGe : ∀ n, uStar.length + n ≤ (U n).length := by
    intro n
    induction n with
    | zero => simp [U, seq, initSt]
    | succ n ih =>
      obtain ⟨-, ⟨wRest, hUeq, -⟩, -, -⟩ := hStepProps n
      rw [hUeq, List.length_append, List.length_append]
      omega
  have hXLenGe : ∀ n, xStar.length + n ≤ (X n).length := by
    intro n
    induction n with
    | zero => simp [X, seq, initSt]
    | succ n ih =>
      obtain ⟨-, -, hXlt, -⟩ := hStepProps n
      omega
  have hUExtTrans : ∀ m n, m ≤ n → ∃ w, U n = U m ++ w ∧ WordConcat vs w := by
    intro m n hmn
    obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hmn
    clear hmn
    induction δ with
    | zero => exact ⟨[], by simp, WordConcat.nil⟩
    | succ δ ih =>
      obtain ⟨w1, h1, hw1⟩ := ih
      obtain ⟨⟨w2, -, h2, hw2, -, -⟩, -, -, -⟩ := hStepProps (m + δ)
      refine ⟨w1 ++ w2, ?_, hw1.append hw2⟩
      rw [← Nat.add_assoc, h2, h1, List.append_assoc]
  have hUGet : ∀ m n (hmn : m ≤ n) (i : ℕ) (hi : i < (U m).length),
      (U n)[i]'(Nat.lt_of_lt_of_le hi (by
        obtain ⟨w, hw, -⟩ := hUExtTrans m n hmn; rw [hw, List.length_append]; omega)) = (U m)[i] := by
    intro m n hmn i hi
    obtain ⟨w, hw, -⟩ := hUExtTrans m n hmn
    have hget : (U m ++ w)[i]'(by rw [List.length_append]; omega) = (U m)[i] :=
      List.getElem_append_left hi
    simp only [hw, hget]
  -- Define the limit `ω`-word `w`.
  let w : OmegaWord α := fun i => (U (i + 1))[i]'(by have := hULenGe (i + 1); omega)
  have hTakeU : ∀ n, takeOmega (U n).length w = U n := by
    intro n
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [takeOmega_getElem]
      dsimp only [w]
      by_cases hle : i + 1 ≤ n
      · exact (hUGet (i + 1) n hle i (by have := hULenGe (i + 1); omega)).symm
      · exact hUGet n (i + 1) (by omega) i hi2
  have hTakeX : ∀ n, takeOmega (X n).length (f w) = X n := by
    intro n
    have hfx := (hSeqExt n).forces
    have hwEq : U n ++ω dropOmega (U n).length w = w := by
      have h := takeOmega_append_dropOmega (U n).length w
      rwa [hTakeU n] at h
    rw [← hwEq]
    exact hfx (dropOmega (U n).length w)
  -- `A.eval (U n) = q₀` for every `n`.
  have hAEvalU : ∀ n, A.eval (U n) = q₀ := by
    intro n
    obtain ⟨wU, hUeq, hwU⟩ := hUExtTrans 0 n (Nat.zero_le n)
    have hU0 : U 0 = uStar := rfl
    rw [hUeq, hU0]
    simp only [WDMA.eval, WDMA.evalFrom_append]
    change A.evalFrom (A.eval uStar) wU = q₀
    rw [hAStar]
    exact (WordConcat.eval_and_states hq₀ hgen hwU).1
  refine ⟨w, ?_, ?_⟩
  · -- Prove `infFinset (A.run w) = L`.
    apply Finset.Subset.antisymm
    · -- Every state after `uStar.length` lies in `L`.
      apply infFinset_subset_of_tail (N := uStar.length)
      intro t ht
      obtain ⟨wU, hUeq, hwU⟩ := hUExtTrans 0 (t + 1) (Nat.zero_le _)
      have hU0 : U 0 = uStar := rfl
      rw [hU0] at hUeq
      have htLe : t ≤ (U (t + 1)).length := by have := hULenGe (t + 1); omega
      have htake : takeOmega t w = uStar ++ wU.take (t - uStar.length) := by
        rw [takeOmega_eq_take htLe, hTakeU (t + 1), hUeq, List.take_append]
        have h1 : uStar.take t = uStar := List.take_of_length_le ht
        rw [h1]
      rw [A.run_eq_eval_takeOmega, htake]
      simp only [WDMA.eval, WDMA.evalFrom_append]
      change A.evalFrom (A.eval uStar) (wU.take (t - uStar.length)) ∈ L
      rw [hAStar]
      have hsub := (WordConcat.eval_and_states hq₀ hgen hwU).2
      apply hsub
      rw [mem_pathStates_iff]
      have hleW : t - uStar.length ≤ wU.length := by
        have hlen := congrArg List.length hUeq
        rw [List.length_append] at hlen
        omega
      exact ⟨t - uStar.length, hleW, rfl⟩
    · -- Every state in `L` is visited during each `v` block after `U n`.
      intro q hqL
      rw [mem_infFinset]
      intro n
      have hqInV : q ∈ pathStates A.step q₀ v := by rw [hvStates]; exact hqL
      rw [mem_pathStates_iff] at hqInV
      obtain ⟨j, hjLe, hjEq⟩ := hqInV
      obtain ⟨-, ⟨wRest, hUeq, -⟩, -, -⟩ := hStepProps n
      refine ⟨(U n).length + j, by have := hULenGe n; omega, ?_⟩
      have hjLt : (U n).length + j ≤ (U (n + 1)).length := by
        rw [hUeq, List.length_append, List.length_append]; omega
      have htake : takeOmega ((U n).length + j) w = U n ++ v.take j := by
        rw [takeOmega_eq_take hjLt, hTakeU (n + 1), hUeq, List.append_assoc, List.take_append]
        have h1 : (U n).take ((U n).length + j) = U n :=
          List.take_of_length_le (Nat.le_add_right _ _)
        have h2 : (v ++ wRest).take j = v.take j := List.take_append_of_le_length hjLe
        rw [h1, Nat.add_sub_cancel_left, h2]
      rw [A.run_eq_eval_takeOmega, htake]
      simp only [WDMA.eval, WDMA.evalFrom_append]
      change A.evalFrom (A.eval (U n)) (v.take j) = q
      rw [hAEvalU n]
      exact hjEq
  · -- Prove `infFinset (B.run (f w)) = S`.
    apply Finset.Subset.antisymm
    · -- Every state of `B.run (f w)` at time `t ≥ xStar.length` lies in `S`.
      apply infFinset_subset_of_tail (N := xStar.length)
      intro t ht
      have hX0 : X 0 = xStar := rfl
      have htLe : t ≤ (X t).length := by have := hXLenGe t; omega
      have hxtake : takeOmega t (f w) = (X t).take t := by
        rw [takeOmega_eq_take htLe, hTakeX t]
      obtain ⟨wT, zT, hUt, hwT, hXt, hfxT⟩ := hSeqExt t
      have hfxSub : Forces f (U t) (takeOmega t (f w)) := by
        rw [hxtake]
        exact forces_take_output hfxT htLe
      have hpre : takeOmega t (f w) = xStar ++ zT.take (t - xStar.length) := by
        rw [hxtake, hXt, List.take_append, List.take_of_length_le ht]
      have hExtT : IsExt f vs uStar xStar (U t) (takeOmega t (f w)) :=
        ⟨wT, zT.take (t - xStar.length), hUt, hwT, hpre, hfxSub⟩
      simp only [reachB, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨U t, takeOmega t (f w), hExtT, (B.run_eq_eval_takeOmega (f w) t).symm⟩
    · -- Every state `q ∈ S` appears in `qs` and is hit at times `(X (k + 1)).length`.
      intro q hqS
      rw [mem_infFinset]
      intro n
      have hqMem : q ∈ qs := Finset.mem_toList.mpr hqS
      obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hqMem
      let k := n * qs.length + idx
      refine ⟨(X (k + 1)).length, ?_, ?_⟩
      · have h1 := hXLenGe (k + 1)
        have h2 : n ≤ n * qs.length := Nat.le_mul_of_pos_right n hqsPos
        omega
      · rw [B.run_eq_eval_takeOmega, hTakeX (k + 1), (hStepProps k).2.2.2]
        have hmod : k % qs.length = idx := by
          simp only [k]
          rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hidxLt]
        simp only [hmod, hidxEq]

/-- **Wagner's Topological Chain-Invariance Theorem (Chain Form):**
If `A.lang ≤_W B.lang` via a continuous Wadge reduction, then every alternating loop chain of
length `k` and starting polarity `b` in `A` forces an alternating loop chain of the exact same
length `k` and starting polarity `b` in `B`. -/
theorem wadgeRed_mono_altChain {α β Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA β Q₂) (hred : WadgeRed A.lang B.lang)
    {b : Bool} {c : List (Finset Q₁)} (hc : IsAltChain A b c) :
    ∃ c' : List (Finset Q₂), c'.length = c.length ∧ IsAltChain B b c' := by
  classical
  obtain ⟨f, hfCont, hfIff⟩ := hred
  cases c with
  | nil => exact ⟨[], rfl, isAltChain_nil B b⟩
  | cons L₀ cs =>
    let chain := L₀ :: cs
    have hL₀ : IsLoop A L₀ := hc.1 L₀ List.mem_cons_self
    obtain ⟨q₀, hq₀⟩ := hL₀.1
    obtain ⟨u₀, hu₀⟩ := hL₀.reachable_mem hq₀
    change A.eval u₀ = q₀ at hu₀
    have hq_mem : ∀ (i : ℕ) (hi : i < chain.length), q₀ ∈ chain[i] := by
      intro i hi
      cases i with
      | zero => exact hq₀
      | succ j =>
        exact (List.pairwise_iff_getElem.mp hc.2.1 0 (j + 1)
          (Nat.zero_lt_succ _) hi (Nat.zero_lt_succ j)).subset hq₀
    have hcyc_ex : ∀ i : Fin chain.length,
        ∃ v : List α, v ≠ [] ∧ A.evalFrom q₀ v = q₀ ∧ pathStates A.step q₀ v = chain[i.val] :=
      fun i => (hc.1 chain[i.val] (List.getElem_mem i.isLt)).exists_cycle (hq_mem i.val i.isLt)
    choose vGen hvNe hvEq hvStates using hcyc_ex
    let vs : List (List α) := List.ofFn vGen
    have hvsLen : vs.length = chain.length := List.length_ofFn
    have hgen_sub : ∀ (i : ℕ) (hi : i < chain.length) (g : List α),
        g ∈ vs.take (i + 1) → A.evalFrom q₀ g = q₀ ∧ pathStates A.step q₀ g ⊆ chain[i] := by
      intro i hi g hg
      obtain ⟨k, hkLen, hkEq⟩ := List.mem_iff_getElem.mp hg
      have hkLt : k < i + 1 := by
        have h1 : (vs.take (i + 1)).length ≤ i + 1 := List.length_take_le (i + 1) vs
        omega
      have hkChain : k < chain.length := by omega
      have hkVs : k < vs.length := by rw [hvsLen]; exact hkChain
      simp only [List.getElem_take] at hkEq
      have hgEq : g = vGen ⟨k, hkChain⟩ := by rw [← hkEq]; simp only [vs, List.getElem_ofFn]
      rw [hgEq]
      refine ⟨hvEq ⟨k, hkChain⟩, ?_⟩
      rw [hvStates ⟨k, hkChain⟩]
      by_cases hki : k = i
      · subst hki; exact Finset.Subset.refl _
      · exact (List.pairwise_iff_getElem.mp hc.2.1 k i hkChain hi (by omega)).subset
    have hvMemTake : ∀ (i : ℕ) (hi : i < chain.length), vGen ⟨i, hi⟩ ∈ vs.take (i + 1) := by
      intro i hi
      rw [List.mem_iff_getElem]
      have hlenTake : (vs.take (i + 1)).length = i + 1 := by
        rw [List.length_take, hvsLen, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
      refine ⟨i, by omega, ?_⟩
      simp only [List.getElem_take, vs, List.getElem_ofFn]
    -- Clean top-down induction recording `IsExt f (vs.take k) uTop xTop (uFam i) (xFam i)`.
    have hTopDownStrong : ∀ (k : ℕ) (hk : k ≤ chain.length),
        ∀ (uTop : List α) (xTop : List β), A.eval uTop = q₀ → Forces f uTop xTop →
        ∃ (uFam : Fin k → List α) (xFam : Fin k → List β),
          (∀ i : Fin k, IsExt f (vs.take k) uTop xTop (uFam i) (xFam i) ∧
            A.eval (uFam i) = q₀ ∧ Forces f (uFam i) (xFam i)) ∧
          (∀ i : Fin k, ∀ u' x',
            IsExt f (vs.take (i.val + 1)) (uFam i) (xFam i) u' x' →
            reachB f B (vs.take (i.val + 1)) u' x' =
              reachB f B (vs.take (i.val + 1)) (uFam i) (xFam i)) ∧
          (∀ (i j : Fin k), i.val ≤ j.val →
            reachB f B (vs.take (i.val + 1)) (uFam i) (xFam i) ⊆
              reachB f B (vs.take (j.val + 1)) (uFam j) (xFam j)) := by
      intro k
      induction k with
      | zero =>
        intro _ _ _ _ _
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ k ih =>
        intro hk uTop xTop hATop hfTop
        have hkLt : k < chain.length := Nat.lt_of_succ_le hk
        obtain ⟨uK, xK, hExtK, hMinK⟩ :=
          exists_min_reachB f B (vs.take (k + 1)) uTop xTop hfTop
        have hAK : A.eval uK = q₀ := by
          obtain ⟨wK, -, rfl, hwK, -, -⟩ := hExtK
          simp only [WDMA.eval, WDMA.evalFrom_append]
          change A.evalFrom (A.eval uTop) wK = q₀
          rw [hATop]
          exact (WordConcat.eval_and_states (hq_mem k hkLt) (hgen_sub k hkLt) hwK).1
        obtain ⟨uLow, xLow, hLowExt, hLowMin, hLowMono⟩ :=
          ih (Nat.le_of_lt hkLt) uK xK hAK hExtK.forces
        have hTakeSub : ∀ g, g ∈ vs.take k → g ∈ vs.take (k + 1) := by
          intro g hg
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
          have hlen1 : (vs.take k).length ≤ k := List.length_take_le k vs
          have hidxK : idx < k := by omega
          have hidxVs : idx < vs.length := by rw [hvsLen]; omega
          simp only [List.getElem_take]
          rw [List.mem_iff_getElem]
          have hlen2 : (vs.take (k + 1)).length = k + 1 := by
            rw [List.length_take, hvsLen, Nat.min_eq_left hk]
          refine ⟨idx, by omega, ?_⟩
          simp only [List.getElem_take]
        let uFam : Fin (k + 1) → List α := fun i =>
          if h : i.val < k then uLow ⟨i.val, h⟩ else uK
        let xFam : Fin (k + 1) → List β := fun i =>
          if h : i.val < k then xLow ⟨i.val, h⟩ else xK
        refine ⟨uFam, xFam, ?_, ?_, ?_⟩
        · intro i
          dsimp only [uFam, xFam]
          split_ifs with hi
          · obtain ⟨hE, hA, hF⟩ := hLowExt ⟨i.val, hi⟩
            exact ⟨hExtK.trans (hE.mono_vs hTakeSub), hA, hF⟩
          · exact ⟨hExtK, hAK, hExtK.forces⟩
        · intro i u' x' hExt'
          dsimp only [uFam, xFam] at hExt' ⊢
          by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte] at hExt' ⊢
            exact hLowMin ⟨i.val, hi⟩ u' x' hExt'
          · simp only [hi, ↓reduceDIte] at hExt' ⊢
            have hik : i.val = k := by omega
            rw [hik] at hExt' ⊢
            exact hMinK u' x' hExt'
        · intro i j hij
          dsimp only [uFam, xFam]
          by_cases hj : j.val < k
          · have hi : i.val < k := Nat.lt_of_le_of_lt hij hj
            simp only [hi, hj, ↓reduceDIte]
            exact hLowMono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · have hjk : j.val = k := by omega
            simp only [hj, ↓reduceDIte]
            by_cases hi : i.val < k
            · simp only [hi, ↓reduceDIte, hjk]
              have hSubVs : ∀ g ∈ vs.take (i.val + 1), g ∈ vs.take (k + 1) := by
                intro g hg
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
                have hlen1 : (vs.take (i.val + 1)).length ≤ i.val + 1 :=
                  List.length_take_le (i.val + 1) vs
                have hidxVs : idx < vs.length := by rw [hvsLen]; omega
                simp only [List.getElem_take]
                rw [List.mem_iff_getElem]
                have hlen2 : (vs.take (k + 1)).length = k + 1 := by
                  rw [List.length_take, hvsLen, Nat.min_eq_left hk]
                refine ⟨idx, by omega, ?_⟩
                simp only [List.getElem_take]
              have h1 := reachB_mono_vs (f := f) (B := B) hSubVs (uLow ⟨i.val, hi⟩) (xLow ⟨i.val, hi⟩)
              have h2 := reachB_subset_of_ext (B := B) ((hLowExt ⟨i.val, hi⟩).1.mono_vs hTakeSub)
              exact Finset.Subset.trans h1 h2
            · have hik : i.val = k := by omega
              simp only [hi, ↓reduceDIte]
              rw [hik, hjk]
    obtain ⟨uFam, xFam, hFamProps, hFamMin, hFamMono⟩ :=
      hTopDownStrong chain.length le_rfl u₀ [] hu₀ (forces_nil f u₀)
    -- Realize each `M_i = reachB f B (vs.take (i + 1)) (uFam i) (xFam i)` as a loop of `B`.
    let M : Fin chain.length → Finset Q₂ :=
      fun i => reachB f B (vs.take (i.val + 1)) (uFam i) (xFam i)
    have hMProps : ∀ i : Fin chain.length,
        IsLoop B (M i) ∧ B.accept (M i) = A.accept chain[i.val] := by
      intro i
      obtain ⟨-, hAi, hfAi⟩ := hFamProps i
      obtain ⟨w, hInfA, hInfB⟩ := exists_realizing_word_of_min_reachB A B f hfCont
        (vs.take (i.val + 1)) q₀ chain[i.val] (hq_mem i.val i.isLt)
        (vGen i) (hvMemTake i.val i.isLt) (hvNe i) (hvStates i)
        (hgen_sub i.val i.isLt) (uFam i) (xFam i) hAi hfAi (hFamMin i)
      have hLoop : IsLoop B (M i) := (isLoop_iff_exists_infFinset B (M i)).mpr ⟨f w, hInfB⟩
      have hiff : A.Accepts w ↔ B.Accepts (f w) := hfIff w
      simp only [WDMA.Accepts, hInfA, hInfB] at hiff
      exact ⟨hLoop, Bool.eq_iff_iff.mpr hiff.symm⟩
    let c' : List (Finset Q₂) := List.ofFn M
    have hc'Len : c'.length = chain.length := List.length_ofFn
    refine ⟨c', hc'Len, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hS
      have hi' : i < chain.length := by rwa [hc'Len] at hi
      simp only [c', List.getElem_ofFn]
      exact (hMProps ⟨i, hi'⟩).1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < chain.length := by rwa [hc'Len] at hi
      have hj' : j < chain.length := by rwa [hc'Len] at hj
      have hi1 : i + 1 < chain.length := by omega
      simp only [c', List.getElem_ofFn]
      have hsub1 : M ⟨i, hi'⟩ ⊆ M ⟨i + 1, hi1⟩ := hFamMono ⟨i, hi'⟩ ⟨i + 1, hi1⟩ (Nat.le_succ i)
      have hsub2 : M ⟨i + 1, hi1⟩ ⊆ M ⟨j, hj'⟩ := hFamMono ⟨i + 1, hi1⟩ ⟨j, hj'⟩ (Nat.succ_le_of_lt hij)
      have hne1 : M ⟨i, hi'⟩ ≠ M ⟨i + 1, hi1⟩ := by
        intro heq
        have ha1 := (hMProps ⟨i, hi'⟩).2
        have ha2 := (hMProps ⟨i + 1, hi1⟩).2
        rw [heq] at ha1
        have heqA : A.accept chain[i] = A.accept chain[i + 1] := ha1.symm.trans ha2
        rw [hc.2.2 i hi', hc.2.2 (i + 1) hi1] at heqA
        by_cases hev : i % 2 = 0
        · have hodd : (i + 1) % 2 ≠ 0 := by omega
          simp [hev, hodd] at heqA
        · have hev' : (i + 1) % 2 = 0 := by omega
          simp [hev, hev'] at heqA
      exact Finset.ssubset_of_ssubset_of_subset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne1⟩) hsub2
    · intro i hi
      have hi' : i < chain.length := by rwa [hc'Len] at hi
      simp only [c', List.getElem_ofFn]
      rw [(hMProps ⟨i, hi'⟩).2]
      exact hc.2.2 i hi'

/-- **Wagner's Chain-Invariance Theorem:** Continuous Wadge reductions are monotone on both the
positive and negative alternating loop-chain indices `d⁺`, `d⁻`, and `wagnerIndex`. -/
theorem wadgeRed_mono_wagnerChain {α β Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA β Q₂) (hred : WadgeRed A.lang B.lang) :
    posChainIdx A ≤ posChainIdx B ∧
    negChainIdx A ≤ negChainIdx B ∧
    wagnerIndex A ≤ wagnerIndex B := by
  have hmono : ∀ b, chainIdx A b ≤ chainIdx B b := by
    intro b
    obtain ⟨c, hlen, hc⟩ := exists_altChain_eq_chainIdx A b
    obtain ⟨c', hlen', hc'⟩ := wadgeRed_mono_altChain A B hred hc
    rw [← hlen, ← hlen']
    exact length_le_chainIdx hc'
  exact ⟨hmono true, hmono false, Nat.max_le.mpr
    ⟨le_trans (hmono true) (Nat.le_max_left _ _),
     le_trans (hmono false) (Nat.le_max_right _ _)⟩⟩

/-- Direct monotonicity of `chainIdx` under continuous Wadge reduction. -/
theorem wadgeRed_mono_chainIdx {α β Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA β Q₂) (hred : WadgeRed A.lang B.lang) (b : Bool) :
    chainIdx A b ≤ chainIdx B b := by
  cases b
  · exact (wadgeRed_mono_wagnerChain A B hred).2.1
  · exact (wadgeRed_mono_wagnerChain A B hred).1

/-- Language invariance corollary: any two `WDMA`s recognizing the same language (even via
mutual Wadge reducibility) have identical `d⁺`, `d⁻`, and `wagnerIndex`. -/
theorem wagnerChain_wadgeEquiv_invariant {α β Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA β Q₂)
    (h₁ : WadgeRed A.lang B.lang) (h₂ : WadgeRed B.lang A.lang) :
    posChainIdx A = posChainIdx B ∧
    negChainIdx A = negChainIdx B ∧
    wagnerIndex A = wagnerIndex B := by
  obtain ⟨hp1, hn1, hw1⟩ := wadgeRed_mono_wagnerChain A B h₁
  obtain ⟨hp2, hn2, hw2⟩ := wadgeRed_mono_wagnerChain B A h₂
  exact ⟨Nat.le_antisymm hp1 hp2, Nat.le_antisymm hn1 hn2, Nat.le_antisymm hw1 hw2⟩

/-! ## Section 3: Canonical Hard Binary Languages `W_{m, 0}` and `W_{m, 1}` -/

/-- Canonical `m`-state binary reset-counter parity automaton of index `(m, s)`: reading `false`
resets the counter to `0`, reading `true` increments up to `m - 1`, and state `q` carries
priority `s.val + q.val`. -/
def canonWDPA (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) : WDPA Bool (Fin m) where
  start := ⟨0, hm⟩
  step := fun q a =>
    if a then
      if h : q.val + 1 < m then ⟨q.val + 1, h⟩ else q
    else
      ⟨0, hm⟩
  prio := fun q => s.val + q.val

/-- The canonical hard `ω`-regular binary language `W_{m, s}` recognized by `canonWDPA m hm s`. -/
def canonLang (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) : OmegaLang Bool :=
  (canonWDPA m hm s).lang

/-- `canonWDPA m hm s` has exact parity index `(m, s)`. -/
theorem canonWDPA_hasIndex (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) :
    (canonWDPA m hm s).HasIndex m s :=
  fun q => ⟨Nat.le_add_right s.val q.val, Nat.add_lt_add_left q.isLt s.val⟩

/-- Initial segment `{q : Fin m | q.val ≤ k}` inside the canonical reset-counter automaton. -/
def initLoop (m k : ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun q : Fin m => q.val ≤ k)

/-- Reading `k` copies of `true` from state `0` reaches state `⟨k, hk⟩` while visiting `initLoop m k`. -/
theorem canonWDPA_eval_replicate_true (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) (k : ℕ) (hk : k < m) :
    (canonWDPA m hm s).toWDMA.evalFrom ⟨0, hm⟩ (List.replicate k true) = ⟨k, hk⟩ ∧
    pathStates (canonWDPA m hm s).toWDMA.step ⟨0, hm⟩ (List.replicate k true) = initLoop m k := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    ext q
    simp only [List.replicate_zero, pathStates, Finset.mem_singleton, initLoop, Finset.mem_filter,
      Finset.mem_univ, true_and, Nat.le_zero]
    exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    obtain ⟨hEval, hStates⟩ := ih hk'
    have hrep : List.replicate (k + 1) true = List.replicate k true ++ [true] :=
      List.replicate_succ'
    rw [hrep]
    refine ⟨?_, ?_⟩
    · rw [WDMA.evalFrom_append, hEval]
      simp [WDPA.toWDMA, canonWDPA, WDMA.evalFrom, hk]
    · rw [pathStates_append]
      change pathStates (canonWDPA m hm s).toWDMA.step ⟨0, hm⟩ (List.replicate k true) ∪
        pathStates (canonWDPA m hm s).toWDMA.step
          ((canonWDPA m hm s).toWDMA.evalFrom ⟨0, hm⟩ (List.replicate k true)) [true] =
        initLoop m (k + 1)
      rw [hStates, hEval]
      ext q
      simp only [Finset.mem_union, initLoop, Finset.mem_filter, Finset.mem_univ, true_and,
        pathStates, Finset.mem_insert, Finset.mem_singleton, WDPA.toWDMA, canonWDPA, hk,
        ↓reduceIte, ↓reduceDIte]
      constructor
      · rintro (hq | rfl | rfl)
        · omega
        · dsimp only; omega
        · exact le_rfl
      · intro hq
        by_cases hlt : q.val ≤ k
        · exact Or.inl hlt
        · right; right
          exact Fin.ext (by dsimp only; omega)

/-- Every initial segment `initLoop m k` (`k < m`) is a loop of `(canonWDPA m hm s).toWDMA`. -/
theorem canonWDPA_isLoop_initLoop (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) {k : ℕ} (hk : k < m) :
    IsLoop (canonWDPA m hm s).toWDMA (initLoop m k) := by
  let A := (canonWDPA m hm s).toWDMA
  let v := List.replicate k true ++ [false]
  have hvNe : v ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
  obtain ⟨hEval, hStates⟩ := canonWDPA_eval_replicate_true m hm s k hk
  have hcyc : A.evalFrom A.start v = A.start := by
    change A.evalFrom ⟨0, hm⟩ (List.replicate k true ++ [false]) = ⟨0, hm⟩
    rw [WDMA.evalFrom_append, hEval]
    rfl
  have hpath : pathStates A.step A.start v = initLoop m k := by
    change pathStates A.step ⟨0, hm⟩ (List.replicate k true ++ [false]) = initLoop m k
    rw [pathStates_append]
    change pathStates A.step ⟨0, hm⟩ (List.replicate k true) ∪
      pathStates A.step (A.evalFrom ⟨0, hm⟩ (List.replicate k true)) [false] = initLoop m k
    rw [hStates, hEval]
    ext q
    simp only [Finset.mem_union, initLoop, Finset.mem_filter, Finset.mem_univ, true_and,
      pathStates, Finset.mem_insert, Finset.mem_singleton, A, WDPA.toWDMA, canonWDPA,
      Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro (hq | rfl | rfl)
      · exact hq
      · exact le_rfl
      · exact Nat.zero_le k
    · exact Or.inl
  rw [isLoop_iff_exists_infFinset]
  refine ⟨[] ++ω omegaPow v hvNe, ?_⟩
  rw [A.infFinset_appendOmega_omegaPow [] v hvNe hcyc]
  exact hpath

/-- Exact maximum priority of `initLoop m k` in `canonWDPA m hm s` is `s.val + k`. -/
theorem canonWDPA_maxPrio_initLoop (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) {k : ℕ} (hk : k < m) :
    (canonWDPA m hm s).maxPrio (initLoop m k) = s.val + k := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro q hq
    simp only [initLoop, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [canonWDPA]
    omega
  · have hmem : (⟨k, hk⟩ : Fin m) ∈ initLoop m k := by
      simp [initLoop]
    exact Finset.le_sup (f := (canonWDPA m hm s).prio) hmem

/-- Exact positive and negative Wagner chain indices of `canonWDPA m hm s`. -/
theorem canonWDPA_chainIdx_exact (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) :
    chainIdx (canonWDPA m hm s).toWDMA (decide (s = 0)) = m ∧
    chainIdx (canonWDPA m hm s).toWDMA (decide (s = 1)) = m - 1 := by
  let A := (canonWDPA m hm s).toWDMA
  let c : List (Finset (Fin m)) := List.ofFn (fun k : Fin m => initLoop m k.val)
  have hcAlt : IsAltChain A (decide (s = 0)) c := by
    refine ⟨?_, ?_, ?_⟩
    · intro L hL
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hL
      have hk' : k < m := by simpa [c] using hk
      simp only [c, List.getElem_ofFn]
      exact canonWDPA_isLoop_initLoop m hm s hk'
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < m := by simpa [c] using hi
      have hj' : j < m := by simpa [c] using hj
      simp only [c, List.getElem_ofFn]
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [initLoop, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        omega
      · intro heq
        have hmem : (⟨j, hj'⟩ : Fin m) ∈ initLoop m j := by simp [initLoop]
        rw [← heq] at hmem
        simp only [initLoop, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        omega
    · intro i hi
      have hi' : i < m := by simpa [c] using hi
      simp only [c, List.getElem_ofFn, A, WDPA.toWDMA]
      have hne : (initLoop m i).Nonempty := ⟨⟨0, hm⟩, by simp [initLoop]⟩
      rw [canonWDPA_maxPrio_initLoop m hm s hi']
      simp only [hne, true_and]
      rcases s with ⟨_ | _ | sv, hsv⟩
      · have hdec : decide ((⟨0, hsv⟩ : Fin 2) = 0) = true := rfl
        rw [hdec]
        by_cases hev : i % 2 = 0 <;> simp [hev]
      · have hdec : decide ((⟨1, hsv⟩ : Fin 2) = 0) = false := rfl
        rw [hdec]
        by_cases hev : i % 2 = 0
        · have hodd : (1 + i) % 2 ≠ 0 := by omega
          simp [hev, hodd]
        · have hev' : (1 + i) % 2 = 0 := by omega
          simp [hev, hev']
      · omega
  have hgeM : m ≤ chainIdx A (decide (s = 0)) := by
    have := length_le_chainIdx hcAlt
    simpa [c] using this
  have hltM : chainIdx A (decide (s = 1)) < m :=
    (canonWDPA m hm s).chainIdx_lt_of_hasIndex (canonWDPA_hasIndex m hm s)
  have hnotEq : (!decide (s = 1)) = decide (s = 0) := by
    rcases s with ⟨_ | _ | sv, hsv⟩
    · rfl
    · rfl
    · omega
  have hleSucc : chainIdx A (decide (s = 0)) ≤ chainIdx A (decide (s = 1)) + 1 := by
    rw [← hnotEq]
    simpa using chainIdx_le_not_succ A (!decide (s = 1))
  have hEq0 : chainIdx A (decide (s = 0)) = m := by omega
  have hEq1 : chainIdx A (decide (s = 1)) = m - 1 := by omega
  exact ⟨hEq0, hEq1⟩

/-- Cumulative block offsets `cumLen g t = ∑_{i < t} (g i + 1)` for block-encoding reductions. -/
def cumLen (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cumLen g t + (g t + 1)

/-- `cumLen g` is strictly monotone (`cumLen g t + 1 ≤ cumLen g (t + 1)`). -/
theorem cumLen_strictMono (g : ℕ → ℕ) : StrictMono (cumLen g) :=
  strictMono_nat_of_lt_succ (fun t => by simp only [cumLen]; omega)

/-- `t ≤ cumLen g t` for every `t`. -/
theorem le_cumLen (g : ℕ → ℕ) (t : ℕ) : t ≤ cumLen g t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp only [cumLen]; omega

/-- Concatenates blocks `true^{g t} ++ [false]` into a single binary `ω`-word. -/
noncomputable def concatBlocks (g : ℕ → ℕ) : OmegaWord Bool :=
  fun j =>
    let hex : ∃ t, j < cumLen g (t + 1) := ⟨j, by have := le_cumLen g (j + 1); omega⟩
    let t := Nat.find hex
    decide (j - cumLen g t < g t)

/-- Exact value of `concatBlocks g` inside block `t` at offset `off < g t + 1`. -/
theorem concatBlocks_at (g : ℕ → ℕ) (t off : ℕ) (hoff : off < g t + 1) :
    concatBlocks g (cumLen g t + off) = decide (off < g t) := by
  have hlt : cumLen g t + off < cumLen g (t + 1) := by simp only [cumLen]; omega
  have hfind : Nat.find (⟨cumLen g t + off, by have := le_cumLen g (cumLen g t + off + 1); omega⟩ :
      ∃ k, cumLen g t + off < cumLen g (k + 1)) = t := by
    rw [Nat.find_eq_iff]
    refine ⟨hlt, ?_⟩
    intro k hk
    have hle : cumLen g (k + 1) ≤ cumLen g t :=
      (cumLen_strictMono g).monotone (Nat.succ_le_of_lt hk)
    omega
  simp only [concatBlocks]
  rw [hfind, Nat.add_sub_cancel_left]

/-- `concatBlocks g j` depends only on `g i` for `i ≤ j`. -/
theorem concatBlocks_congr {g g' : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, g' i = g i) :
    ∀ j < n, concatBlocks g' j = concatBlocks g j := by
  have hcum : ∀ t ≤ n, cumLen g' t = cumLen g t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [cumLen, ih (Nat.le_of_lt ht), h t ht]
  intro j hj
  have hex : ∃ t, j < cumLen g (t + 1) := ⟨j, by have := le_cumLen g (j + 1); omega⟩
  let t := Nat.find hex
  have htLt : j < cumLen g (t + 1) := Nat.find_spec hex
  have hge : cumLen g t ≤ j := by
    cases ht : t with
    | zero => exact Nat.zero_le j
    | succ k =>
      have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
      omega
  have htLeJ : t ≤ j := le_trans (le_cumLen g t) hge
  let off := j - cumLen g t
  have hoff : off < g t + 1 := by simp only [cumLen] at htLt; omega
  have hjeq : j = cumLen g t + off := by omega
  have hjeq' : j = cumLen g' t + off := by rw [hcum t (by omega), hjeq]
  have hgt : g' t = g t := h t (by omega)
  conv_lhs => rw [hjeq']
  conv_rhs => rw [hjeq]
  rw [concatBlocks_at g' t off (by rw [hgt]; exact hoff), concatBlocks_at g t off hoff, hgt]

/-- Running `canonWDPA m hm s` on `concatBlocks g` (when `∀ t, g t < m`) starts every block `t`
at state `0` and visits states `0, 1, ..., g t` across block `t`. -/
theorem canonWDPA_run_concatBlocks (m : ℕ) (hm : 1 ≤ m) (s : Fin 2)
    (g : ℕ → ℕ) (hg : ∀ t, g t < m) :
    ∀ t off (hoff : off ≤ g t),
      (canonWDPA m hm s).run (concatBlocks g) (cumLen g t + off) = ⟨off, by have := hg t; omega⟩ := by
  have hZero : ∀ t, (canonWDPA m hm s).run (concatBlocks g) (cumLen g t) = ⟨0, hm⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hstep : ∀ off (hoff : off ≤ g t),
          (canonWDPA m hm s).run (concatBlocks g) (cumLen g t + off) =
            ⟨off, by have := hg t; omega⟩ := by
        intro off hoff
        induction off with
        | zero => simpa using ih
        | succ off iho =>
          have hlt : off < g t := Nat.lt_of_succ_le hoff
          rw [← Nat.add_assoc]
          change (canonWDPA m hm s).step
            ((canonWDPA m hm s).run (concatBlocks g) (cumLen g t + off))
            (concatBlocks g (cumLen g t + off)) = _
          rw [iho (Nat.le_of_lt hlt), concatBlocks_at g t off (by omega)]
          have hdec : decide (off < g t) = true := decide_eq_true hlt
          have hltm : off + 1 < m := by have := hg t; omega
          simp [canonWDPA, hdec, hltm]
      have hEnd := hstep (g t) le_rfl
      have hcumEq : cumLen g (t + 1) = (cumLen g t + g t) + 1 := by simp only [cumLen]; omega
      rw [hcumEq]
      change (canonWDPA m hm s).step
        ((canonWDPA m hm s).run (concatBlocks g) (cumLen g t + g t))
        (concatBlocks g (cumLen g t + g t)) = ⟨0, hm⟩
      rw [hEnd, concatBlocks_at g t (g t) (Nat.lt_succ_self _)]
      simp [canonWDPA]
  intro t off hoff
  induction off with
  | zero => simpa using hZero t
  | succ off iho =>
    have hlt : off < g t := Nat.lt_of_succ_le hoff
    rw [← Nat.add_assoc]
    change (canonWDPA m hm s).step
      ((canonWDPA m hm s).run (concatBlocks g) (cumLen g t + off))
      (concatBlocks g (cumLen g t + off)) = _
    rw [iho (Nat.le_of_lt hlt), concatBlocks_at g t off (by omega)]
    have hdec : decide (off < g t) = true := decide_eq_true hlt
    have hltm : off + 1 < m := by have := hg t; omega
    simp [canonWDPA, hdec, hltm]

/-- **Wadge Completeness of `canonLang m hm s`:** Every `ω`-language recognized by a deterministic
parity automaton `P` of index `(m, s)` is Wadge-reducible (via a 1-Lipschitz block encoding) to
`canonLang m hm s`. -/
theorem canonLang_wadgeComplete {α Q : Type} [Fintype Q]
    (P : WDPA α Q) {m : ℕ} (hm : 1 ≤ m) (s : Fin 2) (hidx : P.HasIndex m s) :
    WadgeRed P.lang (canonLang m hm s) := by
  let enc : OmegaWord α → OmegaWord Bool :=
    fun w => concatBlocks (fun t => P.prio (P.run w t) - s.val)
  have hRunCongr : ∀ (w w' : OmegaWord α) (t : ℕ),
      (∀ i < t, w' i = w i) → P.run w' t = P.run w t := by
    intro w w' t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      change P.step (P.run w' t) (w' t) = P.step (P.run w t) (w t)
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]
  have hLip : LipschitzOmega enc := by
    intro w w' n h
    apply concatBlocks_congr
    intro i hi
    rw [hRunCongr w w' i (fun k hk => h k (Nat.lt_trans hk hi))]
  refine ⟨enc, ContinuousOmega.of_lipschitz hLip, ?_⟩
  intro w
  let g : ℕ → ℕ := fun t => P.prio (P.run w t) - s.val
  have hgLt : ∀ t, g t < m := fun t => by
    have := hidx (P.run w t)
    dsimp only [g]
    omega
  have hMaxEq : (canonWDPA m hm s).maxPrio (infFinset ((canonWDPA m hm s).run (enc w))) =
      P.maxPrio (infFinset (P.run w)) := by
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro q hq
      obtain ⟨N, hN⟩ := exists_tail_mem_infFinset (P.run w)
      obtain ⟨j, hj, hqj⟩ := (mem_infFinset.mp hq) (cumLen g N)
      have hex : ∃ t, j < cumLen g (t + 1) := ⟨j, by have := le_cumLen g (j + 1); omega⟩
      let t := Nat.find hex
      have htLt : j < cumLen g (t + 1) := Nat.find_spec hex
      have htGe : cumLen g t ≤ j := by
        cases ht : t with
        | zero => exact Nat.zero_le j
        | succ k =>
          have hnot := Nat.find_min hex (show k < Nat.find hex by omega)
          omega
      have htGeN : N ≤ t := by
        by_contra hltN
        have hle : cumLen g (t + 1) ≤ cumLen g N :=
          (cumLen_strictMono g).monotone (by omega)
        omega
      let off := j - cumLen g t
      have hoff : off ≤ g t := by simp only [cumLen] at htLt; omega
      have hrunJ : (canonWDPA m hm s).run (enc w) j = ⟨off, by have := hgLt t; omega⟩ := by
        have hjeq : j = cumLen g t + off := by omega
        conv_lhs => rw [hjeq]
        exact canonWDPA_run_concatBlocks m hm s g hgLt t off hoff
      rw [hqj] at hrunJ
      have hqVal : q.val = off := congrArg Fin.val hrunJ
      have hPrioGe : s.val + q.val ≤ P.prio (P.run w t) := by
        have := (hidx (P.run w t)).1
        dsimp only [g] at hoff
        omega
      exact le_trans hPrioGe (Finset.le_sup (f := P.prio) (hN t htGeN))
    · apply Finset.sup_le
      intro x hx
      let k := P.prio x - s.val
      have hkLt : k < m := by have := hidx x; omega
      have hqInf : (⟨k, hkLt⟩ : Fin m) ∈ infFinset ((canonWDPA m hm s).run (enc w)) := by
        rw [mem_infFinset]
        intro n
        obtain ⟨t, ht, hrt⟩ := (mem_infFinset.mp hx) n
        refine ⟨cumLen g t + k, by have := le_cumLen g t; omega, ?_⟩
        have hgt : g t = k := by simp only [g, k, hrt]
        exact canonWDPA_run_concatBlocks m hm s g hgLt t k (by rw [hgt])
      have hle := Finset.le_sup (f := (canonWDPA m hm s).prio) hqInf
      have hpx : P.prio x = s.val + k := by have := (hidx x).1; omega
      rw [hpx]
      exact hle
  simp only [WDPA.lang, WDPA.Accepts, canonLang, Set.mem_ofPred_eq, hMaxEq]

/-- Shifting a `WDPA` of index `(m, s)` into index `(m + 1, t)` (adding `2` when `s = 0, t = 1`
and `0` otherwise) preserves the recognized `ω`-language. -/
def liftIndexWDPA {α Q : Type} (P : WDPA α Q) (s t : Fin 2) : WDPA α Q where
  start := P.start
  step := P.step
  prio := fun q => if s = 0 ∧ t = 1 then P.prio q + 2 else P.prio q

/-- `liftIndexWDPA` lifts index `(m, s)` to `(m + 1, t)`. -/
theorem liftIndexWDPA_hasIndex {α Q : Type} (P : WDPA α Q) {m : ℕ} {s : Fin 2}
    (hidx : P.HasIndex m s) (t : Fin 2) :
    (liftIndexWDPA P s t).HasIndex (m + 1) t := by
  intro q
  obtain ⟨h1, h2⟩ := hidx q
  simp only [liftIndexWDPA]
  rcases s with ⟨_ | _ | sv, hsv⟩ <;> rcases t with ⟨_ | _ | tv, htv⟩
  · have hcond : ¬ ((⟨0, hsv⟩ : Fin 2) = 0 ∧ (⟨0, htv⟩ : Fin 2) = 1) := by simp
    simp only [hcond, ↓reduceIte]
    exact ⟨h1, by omega⟩
  · have hcond : (⟨0, hsv⟩ : Fin 2) = 0 ∧ (⟨1, htv⟩ : Fin 2) = 1 := ⟨rfl, rfl⟩
    simp only [hcond, and_self, ↓reduceIte]
    dsimp only at h1 h2 ⊢
    omega
  · omega
  · have hcond : ¬ ((⟨1, hsv⟩ : Fin 2) = 0 ∧ (⟨0, htv⟩ : Fin 2) = 1) := by simp
    simp only [hcond, ↓reduceIte]
    dsimp only at h1 h2 ⊢
    omega
  · have hcond : ¬ ((⟨1, hsv⟩ : Fin 2) = 0 ∧ (⟨1, htv⟩ : Fin 2) = 1) := by simp
    simp only [hcond, ↓reduceIte]
    dsimp only at h1 h2 ⊢
    omega
  · omega
  · omega
  · omega
  · omega

/-- `liftIndexWDPA` preserves the recognized `ω`-language. -/
theorem liftIndexWDPA_lang {α Q : Type} [Fintype Q] (P : WDPA α Q) (s t : Fin 2) :
    (liftIndexWDPA P s t).lang = P.lang := by
  have hrun : ∀ w, (liftIndexWDPA P s t).run w = P.run w := by
    intro w
    funext n
    induction n with
    | zero => rfl
    | succ n ih =>
      change P.step ((liftIndexWDPA P s t).run w n) (w n) = P.step (P.run w n) (w n)
      rw [ih]
  ext w
  simp only [WDPA.lang, WDPA.Accepts, Set.mem_ofPred_eq, hrun]
  by_cases hcond : s = 0 ∧ t = 1
  · have hprio : ∀ q, (liftIndexWDPA P s t).prio q = P.prio q + 2 := fun q => by
      simp [liftIndexWDPA, hcond]
    have hmax : (liftIndexWDPA P s t).maxPrio (infFinset (P.run w)) =
        P.maxPrio (infFinset (P.run w)) + 2 := by
      obtain ⟨q₀, hq₀⟩ := infFinset_nonempty (P.run w)
      apply Nat.le_antisymm
      · apply Finset.sup_le
        intro q hq
        rw [hprio q]
        exact Nat.add_le_add_right (Finset.le_sup (f := P.prio) hq) 2
      · obtain ⟨qMax, hqMaxMem, hqMaxEq⟩ :=
          Finset.exists_mem_eq_sup (infFinset (P.run w)) ⟨q₀, hq₀⟩ P.prio
        rw [WDPA.maxPrio, hqMaxEq, ← hprio qMax]
        exact Finset.le_sup (f := (liftIndexWDPA P s t).prio) hqMaxMem
    rw [hmax]
    omega
  · have hmax : (liftIndexWDPA P s t).maxPrio (infFinset (P.run w)) =
        P.maxPrio (infFinset (P.run w)) := by
      apply Finset.sup_congr rfl
      intro q _
      simp only [liftIndexWDPA, hcond, ↓reduceIte]
    rw [hmax]

/-- **Strict Wadge Incomparability (Left):** `W_{m, 0} ≰_W W_{m, 1}` for every `m ≥ 1`. -/
theorem canonLang_incomparable_left (m : ℕ) (hm : 1 ≤ m) :
    ¬ WadgeRed (canonLang m hm 0) (canonLang m hm 1) := by
  intro hred
  have hred' : WadgeRed (canonWDPA m hm 0).toWDMA.lang (canonWDPA m hm 1).toWDMA.lang := by
    rwa [WDPA.toWDMA_lang, WDPA.toWDMA_lang]
  have hle := wadgeRed_mono_chainIdx (canonWDPA m hm 0).toWDMA (canonWDPA m hm 1).toWDMA hred' true
  have h0 := (canonWDPA_chainIdx_exact m hm 0).1
  have h1 := (canonWDPA_chainIdx_exact m hm 1).2
  have hd0 : decide ((0 : Fin 2) = 0) = true := rfl
  have hd1 : decide ((1 : Fin 2) = 1) = true := rfl
  rw [hd0] at h0
  rw [hd1] at h1
  omega

/-- **Strict Wadge Incomparability (Right):** `W_{m, 1} ≰_W W_{m, 0}` for every `m ≥ 1`. -/
theorem canonLang_incomparable_right (m : ℕ) (hm : 1 ≤ m) :
    ¬ WadgeRed (canonLang m hm 1) (canonLang m hm 0) := by
  intro hred
  have hred' : WadgeRed (canonWDPA m hm 1).toWDMA.lang (canonWDPA m hm 0).toWDMA.lang := by
    rwa [WDPA.toWDMA_lang, WDPA.toWDMA_lang]
  have hle := wadgeRed_mono_chainIdx (canonWDPA m hm 1).toWDMA (canonWDPA m hm 0).toWDMA hred' false
  have h1 := (canonWDPA_chainIdx_exact m hm 1).1
  have h0 := (canonWDPA_chainIdx_exact m hm 0).2
  have hd1 : decide ((1 : Fin 2) = 0) = false := rfl
  have hd0 : decide ((0 : Fin 2) = 1) = false := rfl
  rw [hd1] at h1
  rw [hd0] at h0
  omega

/-- **Strict Ascension of Canonical Hard Languages:** `W_{m, s} <_W W_{m + 1, t}` for every
`m ≥ 1` and all `s, t ∈ {0, 1}`. -/
theorem canonLang_strictWadgeRed_succ (m : ℕ) (hm : 1 ≤ m) (s t : Fin 2) :
    StrictWadgeRed (canonLang m hm s) (canonLang (m + 1) (by omega) t) := by
  refine ⟨?_, ?_⟩
  · have hP := liftIndexWDPA_hasIndex (canonWDPA m hm s) (canonWDPA_hasIndex m hm s) t
    have hlang := liftIndexWDPA_lang (canonWDPA m hm s) s t
    have hred := canonLang_wadgeComplete (liftIndexWDPA (canonWDPA m hm s) s t) (by omega) t hP
    rwa [hlang] at hred
  · intro hrev
    have hrev' : WadgeRed (canonWDPA (m + 1) (by omega) t).toWDMA.lang
        (canonWDPA m hm s).toWDMA.lang := by
      rwa [WDPA.toWDMA_lang, WDPA.toWDMA_lang]
    have hle := wadgeRed_mono_chainIdx (canonWDPA (m + 1) (by omega) t).toWDMA
      (canonWDPA m hm s).toWDMA hrev' (decide (t = 0))
    have htExact := (canonWDPA_chainIdx_exact (m + 1) (by omega) t).1
    have hsBound : chainIdx (canonWDPA m hm s).toWDMA (decide (t = 0)) ≤ m := by
      have hs0 := (canonWDPA_chainIdx_exact m hm s).1
      have hs1 := (canonWDPA_chainIdx_exact m hm s).2
      rcases s with ⟨_ | _ | sv, hsv⟩ <;> rcases t with ⟨_ | _ | tv, htv⟩
      · exact le_of_eq hs0
      · have heq : decide ((⟨1, htv⟩ : Fin 2) = 0) = decide ((⟨0, hsv⟩ : Fin 2) = 1) := rfl
        rw [heq]; omega
      · omega
      · have heq : decide ((⟨0, htv⟩ : Fin 2) = 0) = decide ((⟨0 + 1, hsv⟩ : Fin 2) = 1) := rfl
        rw [heq]; omega
      · exact le_of_eq hs0
      · omega
      · omega
      · omega
      · omega
    omega

end PNP.Wagner79WadgeReductionCore
