/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HolubMT19SubsequenceLowerTheorem
import PNP.Ang87DFAMyhillNerodeCore
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Prefix Towers, Determinization, and NFA Bounds (Holub–Masopust–Thomazo 2019)

Formalizes the remaining main results from Holub, Masopust, and Thomazo (*Information and
Computation* 265:77–93, 2019, `doi:10.1016/j.ic.2019.01.004`; `arXiv:1705.02813v1`):

- **Section 1 (`Theorems 13 & 14`)**: Determinizing arbitrary NFAs into total DFAs while
  preserving every finite subsequence tower height and infinite tower existence (`O(n^2)` states,
  `O(m + n)` letters; and `O(mn)` states, `O(mn)` letters).
- **Section 2 (`Theorem 15 & Corollary 16`, `[E4]`)**: Repaired fixed-alphabet DFA exponential
  subsequence tower lower bound and `Ω(n^k)` fixed-alphabet corollary.
- **Section 3 (`Theorem 9 & Corollaries 10–11`, `[E2]`)**: Repaired NFA exponential prefix and
  subsequence towers, plus an explicit raw-prefix collision counterexample.
- **Section 4 (`Theorem 17`, `Example 18`, `Lemma 19`, `Theorems 20–21`, `Corollaries 22–24`)**:
  Infinite prefix tower pattern characterization, regular vs non-regular prefix towers, exact
  `⌊n₁n₂ / 2⌋` (`RS59DFA`) / `⌊n₁n₂ / 2⌋ + 1` (`PartialDFA`) quadratic prefix bounds, tight
  binary witnesses, NFA prefix bounds, and superpolynomial binary NFA prefix towers.
-/

namespace PNP.HolubMT19

open PNP.RS59FiniteAutomataCore
open PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 0: Pure-`Nat` Helpers (`bitLen`, Sublists, Prefix Parity) -/

/-- Pure-`Nat` bit-length: `0` maps to `0`, and `n ≥ 1` maps to `n.log2 + 1`. -/
def bitLen (n : ℕ) : ℕ := if n = 0 then 0 else n.log2 + 1
/-- For every `n : ℕ`, `n < 2 ^ bitLen n`. -/
theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := by
  unfold bitLen; split_ifs with h; subst h; simp; exact ((Nat.log2_eq_iff h).mp rfl).2
/-- `bitLen n ≤ n` for all `n : ℕ`. -/
theorem bitLen_le_self (n : ℕ) : bitLen n ≤ n := by
  unfold bitLen; split_ifs with h; simp [h]
  have h2 := ((Nat.log2_eq_iff h).mp rfl).1; have hlt : n.log2 < 2 ^ n.log2 := Nat.lt_two_pow_self; omega
/-- Monotonicity of `bitLen`. -/
theorem bitLen_mono {a b : ℕ} (hab : a ≤ b) : bitLen a ≤ bitLen b := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · simp [bitLen, ha, hb]
  · simp [bitLen, ha]
  · omega
  · simp only [bitLen, ha, hb, ↓reduceIte]
    have h1 := (Nat.log2_eq_iff ha).mp rfl; have h2 := (Nat.log2_eq_iff hb).mp rfl
    by_contra hlt; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b.log2 + 1 ≤ a.log2); omega
private theorem sublist_lift_mask {α : Type*} : ∀ (u : List α) (mv : List (Option α)), u <+ mv.filterMap id →
    ∃ mu : List (Option α), mu.filterMap id = u ∧ List.Forall₂ (fun a b => a = none ∨ a = b) mu mv
  | _, [], h => by rw [List.filterMap_nil, List.sublist_nil] at h; subst h; exact ⟨[], rfl, .nil⟩
  | u, none :: mv, h =>
    let ⟨mu, hf, hp⟩ := sublist_lift_mask u mv (by simpa using h)
    ⟨none :: mu, by simpa using hf, .cons (.inl rfl) hp⟩
  | _, some a :: mv, h => by
    have hc : (some a :: mv).filterMap id = a :: mv.filterMap id := rfl; rw [hc] at h; cases h with
    | cons _ hr =>
      let ⟨mu, hf, hp⟩ := sublist_lift_mask _ mv hr; exact ⟨none :: mu, by simpa using hf, .cons (.inl rfl) hp⟩
    | cons_cons _ hr =>
      let ⟨mu, hf, hp⟩ := sublist_lift_mask _ mv hr
      exact ⟨some a :: mu, by rw [show (some a :: mu).filterMap id = a :: mu.filterMap id from rfl, hf],
        .cons (.inr rfl) hp⟩
private theorem isPrefix_take_le {α : Type*} {w : List α} {i j : ℕ} (h : i ≤ j) : w.take i <+: w.take j :=
  ⟨(w.take j).drop i, by
    rw [show w.take i = (w.take j).take i by rw [List.take_take, Nat.min_eq_left h], List.take_append_drop]⟩
private theorem inf_tower_pair_of_hasInf {α : Type*} {rel : List α → List α → Prop} {K L : List α → Prop}
    (h : HasInfTowerWith rel K L) :
    ∃ u v : ℕ → List α, (∀ t, rel (u t) (v t) ∧ rel (v t) (u (t + 1))) ∧ (∀ t, K (u t)) ∧ (∀ t, L (v t)) := by
  obtain ⟨w, h0, hw⟩ := h
  obtain ⟨s, hk0, hs⟩ : ∃ s : ℕ → List α, K (s 0) ∧
      ∀ i, rel (s i) (s (i + 1)) ∧ (K (s i) → L (s (i + 1))) ∧ (L (s i) → K (s (i + 1))) :=
    h0.elim (fun ha => ⟨w, ha, hw⟩) (fun hb => ⟨fun i => w (i + 1), (hw 0).2.2 hb, fun i => hw (i + 1)⟩)
  have halt : ∀ t, K (s (2 * t)) ∧ L (s (2 * t + 1)) := fun t => by
    induction t with
    | zero => exact ⟨hk0, (hs 0).2.1 hk0⟩
    | succ _ ih => exact ⟨(hs _).2.2 ih.2, (hs _).2.1 ((hs _).2.2 ih.2)⟩
  exact ⟨fun t => s (2 * t), fun t => s (2 * t + 1),
    fun _ => ⟨(hs _).1, (hs _).1⟩, fun t => (halt t).1, fun t => (halt t).2⟩
private theorem option_map_inl_eq {α β : Type} {o : Option α} {q : α}
    (h : Option.map (Sum.inl : α → α ⊕ β) o = some (.inl q)) : o = some q := by cases o <;> simp_all
private theorem ne_nil_head? {α : Type*} : ∀ {l : List α} (h : l ≠ []), l.head? = some (l.head h)
  | [], h => absurd rfl h | _ :: _, _ => rfl
private theorem ne_nil_getLast? {α : Type*} {l : List α} (h : l ≠ []) : l.getLast? = some (l.getLast h) := by
  induction l using List.reverseRecOn with | nil => exact absurd rfl h | append_singleton => simp
private theorem list_getLast_append_ne_nil {α : Type*} {xs ys : List α}
    (h : xs ++ ys ≠ []) (hy : ys ≠ []) : (xs ++ ys).getLast h = ys.getLast hy := by
  induction ys using List.reverseRecOn with | nil => exact absurd rfl hy | append_singleton _ _ _ => simp

/-! ## Section 1: Determinizing NFAs While Preserving Towers (`Theorems 13 & 14`) -/

/-- One-step reachability in `N` starting either from any `N.start` state (`none`) or `some s`. -/
def stepOptNFA {Q α : Type} [Fintype Q] (N : RS59NFA Q α) (o : Option Q) (a : α) (q' : Q) : Prop :=
  match o with | none => ∃ q₀ : Q, N.start q₀ = true ∧ N.step q₀ a q' = true | some s => N.step s a q' = true
instance decidableStepOptNFA {Q α : Type} [Fintype Q] (N : RS59NFA Q α) (o : Option Q) (a : α) (q' : Q) :
    Decidable (stepOptNFA N o a q') := by cases o <;> dsimp [stepOptNFA] <;> infer_instance
/-- Optional-start reachability in `N`: from `none`, starts at any `N.start` state; from `some s`, starts at `s`. -/
def reachesOptNFA {Q α : Type} (N : RS59NFA Q α) (o : Option Q) (w : List α) (q' : Q) : Prop :=
  match o with | none => ∃ q₀ : Q, N.start q₀ = true ∧ N.reaches q₀ w q' | some s => N.reaches s w q'
private theorem reachesOptNFA_step {Q α : Type} [Fintype Q] (N : RS59NFA Q α) {o : Option Q} {a : α} {q₁ q' : Q}
    {w : List α} (hs : stepOptNFA N o a q₁) (hr : N.reaches q₁ w q') : reachesOptNFA N o (a :: w) q' := by
  cases o with
  | none => obtain ⟨q₀, h0, hst⟩ := hs; exact ⟨q₀, h0, (RS59NFA.reaches_cons N q₀ a w q').mpr ⟨q₁, hst, hr⟩⟩
  | some s => exact (RS59NFA.reaches_cons N s a w q').mpr ⟨q₁, hs, hr⟩
/-- Unified parameterized determinization gadget for Theorems 13 and 14. -/
structure DetTagSpec {Q α : Type} [Fintype Q] (N : RS59NFA Q α) (OurTag OtherTag σ : Type) where
  into : Option Q → OurTag → Option σ
  out : σ → α → Option Q
  sound : ∀ o y z a q', into o y = some z → out z a = some q' → stepOptNFA N o a q'
  compl : ∀ o a q', stepOptNFA N o a q' → ∃ y z, into o y = some z ∧ out z a = some q'
/-- Partial DFA constructed from a `DetTagSpec` for automaton `N`. -/
def detTagPartialDFA {Q α OurTag OtherTag σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N OurTag OtherTag σ) : PartialDFA (Option Q ⊕ σ) (α ⊕ (OurTag ⊕ OtherTag)) where
  start := .inl none
  accept := fun
    | .inl none => decide (∃ q₀ : Q, N.start q₀ = true ∧ N.accept q₀ = true)
    | .inl (some q) => N.accept q | .inr _ => false
  step := fun st sym => match st, sym with
    | .inl _, .inl _ => none | .inl o, .inr (.inl y) => (S.into o y).map .inr
    | .inl o, .inr (.inr _) => some (.inl o) | .inr z, .inl a => (S.out z a).map (fun q' => .inl (some q'))
    | .inr z, .inr _ => some (.inr z)
/-- Totalized DFA associated to `detTagPartialDFA`. -/
def detTagDFA {Q α OurTag OtherTag σ : Type} [Fintype Q] (N : RS59NFA Q α) (S : DetTagSpec N OurTag OtherTag σ) :
    RS59DFA (Option (Option Q ⊕ σ)) (α ⊕ (OurTag ⊕ OtherTag)) := (detTagPartialDFA N S).toTotalRS59DFA
/-- Erasure projection dropping all auxiliary tags and keeping only `α` symbols. -/
def detTagProj {α OurTag OtherTag : Type} : α ⊕ (OurTag ⊕ OtherTag) → Option α | .inl a => some a | .inr _ => none
private theorem detTag_eval_tags_stay {Q α OurTag OtherTag σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N OurTag OtherTag σ) (z : σ) : ∀ tags : List (α ⊕ (OurTag ⊕ OtherTag)),
    (∀ t ∈ tags, detTagProj t = none) → (detTagPartialDFA N S).evalFrom? (some (.inr z)) tags = some (.inr z)
  | [], _ => rfl | .inl _ :: _, h => absurd (h _ List.mem_cons_self) (by simp [detTagProj])
  | .inr _ :: ts, h => by simp only [PartialDFA.evalFrom?_cons, detTagPartialDFA]
                          exact detTag_eval_tags_stay N S z ts fun t ht => h t (List.mem_cons_of_mem _ ht)
private theorem split_leading_tags {α T : Type} : ∀ u : List (α ⊕ T),
    ∃ tags : List (α ⊕ T), (∀ t ∈ tags, match t with | .inl _ => False | .inr _ => True) ∧
      (u = tags ∨ ∃ a v, u = tags ++ .inl a :: v)
  | [] => ⟨[], by simp, .inl rfl⟩ | .inl a :: vs => ⟨[], by simp, .inr ⟨a, vs, rfl⟩⟩
  | .inr t :: vs => let ⟨ts, hts, hor⟩ := split_leading_tags vs
      ⟨.inr t :: ts, fun _ hx => (List.mem_cons.mp hx).elim (fun e => e ▸ trivial) (hts _),
        hor.elim (fun e => .inl (congrArg _ e)) fun ⟨a, v, e⟩ => .inr ⟨a, v, congrArg _ e⟩⟩
private theorem detTag_sound {Q α OurTag OtherTag σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N OurTag OtherTag σ) : ∀ (w' : List (α ⊕ (OurTag ⊕ OtherTag))) (o o' : Option Q),
    (detTagPartialDFA N S).evalFrom? (some (.inl o)) w' = some (.inl o') →
    (o' = o ∧ w'.filterMap detTagProj = []) ∨ (∃ q', o' = some q' ∧ reachesOptNFA N o (w'.filterMap detTagProj) q')
  | [], _, _, hev => by simp at hev; exact .inl ⟨hev.symm, rfl⟩
  | .inl _ :: _, _, _, hev => by simp [detTagPartialDFA] at hev
  | .inr (.inr _) :: u, o, o', hev => detTag_sound N S u o o' (by rw [PartialDFA.evalFrom?_cons] at hev; exact hev)
  | .inr (.inl y) :: u, o, o', hev => by
      rw [PartialDFA.evalFrom?_cons] at hev; cases hint : S.into o y with
      | none => simp [detTagPartialDFA, hint] at hev | some z =>
        change (detTagPartialDFA N S).evalFrom? ((S.into o y).map .inr) u = _ at hev; rw [hint, Option.map_some] at hev
        obtain ⟨tags, htags, hor⟩ := split_leading_tags u
        have htp : ∀ t ∈ tags, detTagProj t = none := fun t ht => by
          have := htags t ht; cases t <;> simp_all [detTagProj]
        rcases hor with heq | ⟨a, v, heq⟩
        · rw [heq, detTag_eval_tags_stay N S z tags htp] at hev; cases hev
        · rw [heq, PartialDFA.evalFrom?_append, detTag_eval_tags_stay N S z tags htp, PartialDFA.evalFrom?_cons] at hev
          change (detTagPartialDFA N S).evalFrom? ((S.out z a).map (fun q' => .inl (some q'))) v = some (.inl o') at hev
          cases hout : S.out z a with | none => simp [hout] at hev | some q₁ =>
            rw [hout, Option.map_some] at hev; have hsnd := S.sound o y z a q₁ hint hout
            have hlen : v.length < (Sum.inr (Sum.inl y) :: u).length := by
              have := congrArg List.length heq; simp only [List.length_append, List.length_cons] at this ⊢; omega
            rw [show (.inr (.inl y) :: u).filterMap (detTagProj (α := α) (OurTag := OurTag) (OtherTag := OtherTag)) =
              a :: v.filterMap detTagProj by
                change u.filterMap detTagProj = _
                rw [heq, List.filterMap_append, List.filterMap_eq_nil_iff.mpr htp]; rfl]
            rcases detTag_sound N S v (some q₁) o' hev with ⟨rfl, hv⟩ | ⟨q', rfl, hrec⟩
            · exact .inr ⟨q₁, rfl, hv ▸ reachesOptNFA_step N hsnd ((RS59NFA.reaches_nil N _ _).mpr rfl)⟩
            · exact .inr ⟨q', rfl, reachesOptNFA_step N hsnd hrec⟩
termination_by w' => w'.length
private theorem detTag_accepts_proj {Q α OurTag OtherTag σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N OurTag OtherTag σ) {w' : List (α ⊕ (OurTag ⊕ OtherTag))} (hacc : (detTagDFA N S).accepts w') :
    N.accepts (w'.filterMap detTagProj) := by
  rw [detTagDFA, PartialDFA.toTotalRS59DFA_accepts] at hacc; obtain ⟨st, hev, ha⟩ := hacc
  cases st with | inr _ => simp [detTagPartialDFA] at ha | inl o' =>
  rcases detTag_sound N S w' none o' hev with ⟨rfl, hp⟩ | ⟨q', rfl, hr⟩
  · obtain ⟨q₀, hs0, ha0⟩ := by simpa [detTagPartialDFA] using ha
    exact hp ▸ ⟨q₀, q₀, hs0, (RS59NFA.reaches_nil N _ _).mpr rfl, ha0⟩
  · obtain ⟨q₀, hs0, hr0⟩ := hr; exact ⟨q₀, q', hs0, hr0, by simpa [detTagPartialDFA] using ha⟩
/-- Re-indexes the tag alphabet `(Tag₁ ⊕ Tag₀)` to `(Tag₀ ⊕ Tag₁)` on an `RS59DFA`. -/
def swapTagDFA {Q α Tag₀ Tag₁ : Type} (D : RS59DFA Q (α ⊕ (Tag₁ ⊕ Tag₀))) : RS59DFA Q (α ⊕ (Tag₀ ⊕ Tag₁)) where
  start := D.start; step q sym := D.step q (Sum.map id Sum.swap sym); accept := D.accept
private theorem swapTagDFA_accepts {Q α Tag₀ Tag₁ : Type} (D : RS59DFA Q (α ⊕ (Tag₁ ⊕ Tag₀)))
    (w : List (α ⊕ (Tag₀ ⊕ Tag₁))) : (swapTagDFA D).accepts w ↔ D.accepts (w.map (Sum.map id Sum.swap)) := by
  have h : ∀ q u, (swapTagDFA D).evalFrom q u = D.evalFrom q (u.map (Sum.map id Sum.swap)) :=
    fun q u => by induction u generalizing q <;> simp_all [RS59DFA.evalFrom_cons, swapTagDFA]
  change D.accept ((swapTagDFA D).evalFrom D.start w) = true ↔ _; rw [h]; rfl
private def OptWalkOk {Q α : Type} (N : RS59NFA Q α) : Option Q → List (α × Q) → Prop
  | none, s => ∃ q₀, N.start q₀ = true ∧ NFAWalk.stepsValid N q₀ s ∧ N.accept (NFAWalk.stepsFinish q₀ s) = true
  | some q, s => NFAWalk.stepsValid N q s ∧ N.accept (NFAWalk.stepsFinish q s) = true
private theorem optWalk_nil {Q α OurTag OtherTag σ : Type} [Fintype Q] {N : RS59NFA Q α}
    (S : DetTagSpec N OurTag OtherTag σ) :
    ∀ {o : Option Q}, OptWalkOk N o [] → (detTagPartialDFA N S).accept (.inl o) = true
  | none, ⟨q₀, hs0, _, ha⟩ => by simp only [detTagPartialDFA, decide_eq_true_eq]; exact ⟨q₀, hs0, ha⟩
  | some _, h => h.2
private theorem optWalk_cons {Q α : Type} [Fintype Q] {N : RS59NFA Q α} {o : Option Q} {a : α} {q₁ : Q}
    {steps : List (α × Q)} (h : OptWalkOk N o ((a, q₁) :: steps)) :
    stepOptNFA N o a q₁ ∧ OptWalkOk N (some q₁) steps := by
  have hf : ∀ q₀, NFAWalk.stepsFinish q₀ ((a, q₁) :: steps) = NFAWalk.stepsFinish q₁ steps :=
    fun _ => by cases steps <;> rfl
  cases o with
  | none => obtain ⟨q₀, hs0, hv, ha⟩ := h; exact ⟨⟨q₀, hs0, hv.1⟩, hv.2, (hf q₀).symm ▸ ha⟩
  | some s => exact ⟨h.1.1, h.1.2, (hf s).symm ▸ h.2⟩
private def tagSlot {α Tag₀ Tag₁ : Type} (m : Option α) (t : Option (Tag₀ ⊕ Tag₁)) (h : List (Tag₀ ⊕ Tag₁)) :
    List (α ⊕ (Tag₀ ⊕ Tag₁)) := match m, t with | some a, some y => .inr y :: (h.map .inr ++ [.inl a]) | _, _ => []
private def tagSlotList {α Tag₀ Tag₁ : Type} :
    List (Option α) → List (Option (Tag₀ ⊕ Tag₁)) → List (List (Tag₀ ⊕ Tag₁)) → List (α ⊕ (Tag₀ ⊕ Tag₁))
  | m :: ms, t :: ts', h :: hs => tagSlot m t h ++ tagSlotList ms ts' hs | _, _, _ => []
private theorem detTag_eval_tagSlot {Q α TagA TagB σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N TagA TagB σ) (o : Option Q) (a : α) (q' : Q) (y : TagA) (z : σ) (hint : S.into o y = some z)
    (hout : S.out z a = some q') (hist : List (TagA ⊕ TagB)) :
    (detTagPartialDFA N S).evalFrom? (some (.inl o)) (.inr (.inl y) :: (hist.map .inr ++ [.inl a])) =
      some (.inl (some q')) := by
  rw [PartialDFA.evalFrom?_cons]
  change (detTagPartialDFA N S).evalFrom? ((S.into o y).map .inr) (hist.map .inr ++ [.inl a]) = _
  rw [hint, Option.map_some, PartialDFA.evalFrom?_append, detTag_eval_tags_stay N S z (hist.map .inr)
    (fun _ ht => let ⟨_, _, h⟩ := List.mem_map.mp ht; h ▸ rfl), PartialDFA.evalFrom?_cons]
  change (detTagPartialDFA N S).evalFrom? ((S.out z a).map (fun q' => .inl (some q'))) [] = _
  rw [hout, Option.map_some, PartialDFA.evalFrom?_nil]
private theorem walk_tags_exists {Q α TagA TagB σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N TagA TagB σ) : ∀ (steps : List (α × Q)) (mu : List (Option α)) (o : Option Q),
    mu.filterMap id = steps.map Prod.fst → OptWalkOk N o steps →
    ∃ ts : List (Option TagA), ts.map Option.isNone = mu.map Option.isNone ∧
      ∀ hists : List (List (TagA ⊕ TagB)), hists.length = mu.length → ∃ qfin : Option Q,
        (detTagPartialDFA N S).evalFrom? (some (.inl o)) (tagSlotList mu (ts.map (Option.map .inl)) hists) =
          some (.inl qfin) ∧ (detTagPartialDFA N S).accept (.inl qfin) = true
  | [], [], o, _, hval => ⟨[], rfl, fun _ _ => ⟨o, by simp [tagSlotList], optWalk_nil S hval⟩⟩
  | _ :: _, [], _, hf, _ => by simp at hf | [], some _ :: _, _, hf, _ => by simp at hf
  | steps, none :: mu, o, hf, hval => by
      obtain ⟨ts, hn, hev⟩ := walk_tags_exists N S steps mu o (by simpa using hf) hval
      refine ⟨none :: ts, by simpa using hn, fun hists hh => ?_⟩
      cases hists with | nil => simp at hh | cons _ hs => simpa [tagSlotList, tagSlot] using hev hs (by simpa using hh)
  | (_, q₁) :: steps', some a :: mu, o, hf, hval => by
      rw [show (some a :: mu).filterMap id = a :: mu.filterMap id from rfl] at hf
      simp only [List.map_cons, List.cons.injEq] at hf; rcases hf with ⟨rfl, hf'⟩
      obtain ⟨hstep, hval'⟩ := optWalk_cons hval; obtain ⟨y, z, hint, hout⟩ := S.compl o a q₁ hstep
      obtain ⟨ts, hn, hev⟩ := walk_tags_exists N S steps' mu (some q₁) hf' hval'
      refine ⟨some y :: ts, by simpa using hn, fun hists hh => ?_⟩
      cases hists with | nil => simp at hh | cons h hs =>
        obtain ⟨qf, hq, ha⟩ := hev hs (by simpa using hh)
        exact ⟨qf, by simp only [List.map_cons, Option.map_some, tagSlotList, tagSlot]
                      rw [PartialDFA.evalFrom?_append, detTag_eval_tagSlot N S o a q₁ y z hint hout h, hq], ha⟩
private theorem tagSlotList_map_swap {α Tag₀ Tag₁ : Type} :
    ∀ (mu : List (Option α)) (ts : List (Option Tag₁)) (hists : List (List (Tag₀ ⊕ Tag₁))),
      (tagSlotList mu (ts.map (Option.map .inr)) hists).map (Sum.map id Sum.swap) =
        tagSlotList mu (ts.map (Option.map .inl)) (hists.map (List.map Sum.swap))
  | [], _, _ | _ :: _, [], _ | _ :: _, _ :: _, [] => rfl
  | m :: ms, t :: ts, h :: hs => by
    have := tagSlotList_map_swap ms ts hs; cases m <;> cases t <;> simp [tagSlotList, tagSlot, this, Function.comp_def]
private def stepHist {T : Type} : List (Option T) → List (List T) → List (List T)
  | t :: ts, h :: hs => (match t with | none => h | some y => y :: h) :: stepHist ts hs | _, _ => []
private theorem stepHist_length {T : Type} : ∀ (ts : List (Option T)) (hs : List (List T)),
    hs.length = ts.length → (stepHist ts hs).length = ts.length
  | [], _, _ => rfl | _ :: _, [], h => by simp at h
  | _ :: ts, _ :: hs, h => by simp [stepHist, stepHist_length ts hs (by simpa using h)]
private theorem tagSlotList_sublist_next {α Tag₀ Tag₁ : Type} :
    ∀ {mu mv : List (Option α)} {tu tv : List (Option (Tag₀ ⊕ Tag₁))} {hists : List (List (Tag₀ ⊕ Tag₁))},
      List.Forall₂ (fun a b => a = none ∨ a = b) mu mv → tu.map Option.isNone = mu.map Option.isNone →
      tv.map Option.isNone = mv.map Option.isNone → hists.length = mu.length →
      tagSlotList mu tu hists <+ tagSlotList mv tv (stepHist tu hists)
  | [], _, tu, tv, _, hmu, _, _, _ => by cases hmu; cases tu <;> cases tv <;> simp_all [tagSlotList]
  | _ :: _, [], _, _, _, hmu, _, _, _ => by cases hmu
  | m₀ :: ms, _ :: vs, tu, tv, hists, .cons hm hmu', hnu, hnv, hhl => by
      cases tu with | nil => simp at hnu | cons t₀ tu => cases tv with | nil => simp at hnv | cons t₁ tv =>
      cases hists with | nil => simp at hhl | cons h hs =>
      simp only [List.map_cons, List.cons.injEq] at hnu hnv; simp only [tagSlotList, stepHist]
      refine .append ?_ (tagSlotList_sublist_next hmu' hnu.2 hnv.2 (by simpa using hhl))
      rcases hm with rfl | rfl; simp [tagSlot]
      cases m₀ with | none => simp [tagSlot] | some _ => cases t₀ with
        | none => simp at hnu | some _ => cases t₁ with | none => simp at hnv | some _ => exact .cons _ (.refl _)
private theorem detTag_swap_accepts_proj {Q α Tag₀ Tag₁ σ : Type} [Fintype Q] (N : RS59NFA Q α)
    (S : DetTagSpec N Tag₁ Tag₀ σ) {w : List (α ⊕ (Tag₀ ⊕ Tag₁))} (hacc : (swapTagDFA (detTagDFA N S)).accepts w) :
    N.accepts (w.filterMap detTagProj) := by
  have hfm : ∀ u : List (α ⊕ (Tag₀ ⊕ Tag₁)),
      (u.map (Sum.map id Sum.swap)).filterMap (detTagProj (α := α) (OurTag := Tag₁) (OtherTag := Tag₀)) =
      u.filterMap (detTagProj (α := α) (OurTag := Tag₀) (OtherTag := Tag₁)) := fun u => by
    induction u with | nil => rfl | cons x _ ih => cases x <;> [exact congrArg (_ :: ·) ih; exact ih]
  rw [swapTagDFA_accepts] at hacc; exact (hfm w) ▸ detTag_accepts_proj N S hacc
section DetTag
variable {Q₀ Q₁ α Tag₀ Tag₁ σ₀ σ₁ : Type} [Fintype Q₀] [Fintype Q₁]
  (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) (S₀ : DetTagSpec N₀ Tag₀ Tag₁ σ₀) (S₁ : DetTagSpec N₁ Tag₁ Tag₀ σ₁)
private theorem detTag_overlap_lift {v : List α} (h0 : N₀.accepts v) (h1 : N₁.accepts v) :
    ∃ w' : List (α ⊕ (Tag₀ ⊕ Tag₁)), (detTagDFA N₀ S₀).accepts w' ∧ (swapTagDFA (detTagDFA N₁ S₁)).accepts w' := by
  obtain ⟨wk0, ⟨hs0, hv0, ha0⟩, hw0⟩ := (NFAWalk.accepts_iff_exists_walk N₀ v).mp h0
  obtain ⟨wk1, ⟨hs1, hv1, ha1⟩, hw1⟩ := (NFAWalk.accepts_iff_exists_walk N₁ v).mp h1
  have hbuild : ∀ (o₀ : Option Q₀) (o₁ : Option Q₁) (s₀ : List (α × Q₀)) (s₁ : List (α × Q₁)),
      s₀.map Prod.fst = s₁.map Prod.fst → OptWalkOk N₀ o₀ s₀ → OptWalkOk N₁ o₁ s₁ →
      ∃ w' : List (α ⊕ (Tag₀ ⊕ Tag₁)), (∃ qf0, (detTagPartialDFA N₀ S₀).evalFrom? (some (.inl o₀)) w' =
          some (.inl qf0) ∧ (detTagPartialDFA N₀ S₀).accept (.inl qf0) = true) ∧
        (∃ qf1, (detTagPartialDFA N₁ S₁).evalFrom? (some (.inl o₁)) (w'.map (Sum.map id Sum.swap)) =
          some (.inl qf1) ∧ (detTagPartialDFA N₁ S₁).accept (.inl qf1) = true) := by
    intro o₀ o₁ s₀; induction s₀ generalizing o₀ o₁ with
    | nil => intro s₁ hw hv0 hv1; cases s₁ <;>
        [exact ⟨[], ⟨o₀, rfl, optWalk_nil S₀ hv0⟩, ⟨o₁, rfl, optWalk_nil S₁ hv1⟩⟩; simp at hw]
    | cons aq₀ s₀' ih =>
      intro s₁ hw hv0 hv1; cases s₁ with | nil => simp at hw | cons aq₁ s₁' =>
      rcases aq₀ with ⟨a, q₀'⟩; rcases aq₁ with ⟨_, q₁'⟩; simp only [List.map_cons, List.cons.injEq] at hw
      rcases hw with ⟨rfl, hw'⟩; obtain ⟨hs0, hv0'⟩ := optWalk_cons hv0; obtain ⟨hs1, hv1'⟩ := optWalk_cons hv1
      obtain ⟨y₀, z₀, hi0, ho0⟩ := S₀.compl o₀ a q₀' hs0; obtain ⟨y₁, z₁, hi1, ho1⟩ := S₁.compl o₁ a q₁' hs1
      obtain ⟨wr, ⟨qf0, hq0, ha0'⟩, ⟨qf1, hq1, ha1'⟩⟩ := ih (some q₀') (some q₁') s₁' hw' hv0' hv1'
      refine ⟨[.inr (.inl y₀), .inr (.inr y₁), .inl a] ++ wr, ⟨qf0, ?_, ha0'⟩, ⟨qf1, ?_, ha1'⟩⟩
      · have h := detTag_eval_tagSlot N₀ S₀ o₀ a q₀' y₀ z₀ hi0 ho0 [.inr y₁]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h
        rw [PartialDFA.evalFrom?_append, h, hq0]
      · simp only [List.map_append, List.map_cons, List.map_nil, Sum.map_inr, Sum.swap_inl, Sum.swap_inr, Sum.map_inl,
          id_eq, PartialDFA.evalFrom?_append]
        rw [show (detTagPartialDFA N₁ S₁).evalFrom? (some (.inl o₁)) [.inr (.inr y₀), .inr (.inl y₁), .inl a] =
          some (.inl (some q₁')) by
            rw [PartialDFA.evalFrom?_cons]; exact detTag_eval_tagSlot N₁ S₁ o₁ a q₁' y₁ z₁ hi1 ho1 [], hq1]
  obtain ⟨w', ⟨qf0, hq0, ha0'⟩, ⟨qf1, hq1, ha1'⟩⟩ :=
    hbuild none none wk0.steps wk1.steps (hw0.trans hw1.symm) ⟨wk0.start, hs0, hv0, ha0⟩ ⟨wk1.start, hs1, hv1, ha1⟩
  exact ⟨w', (PartialDFA.toTotalRS59DFA_accepts _ _).mpr ⟨.inl qf0, hq0, ha0'⟩,
    (swapTagDFA_accepts _ _).mpr ((PartialDFA.toTotalRS59DFA_accepts _ _).mpr ⟨.inl qf1, hq1, ha1'⟩)⟩
private abbrev DetEncRow (α Tag₀ Tag₁ : Type) := List (Option α) × List (Option (Tag₀ ⊕ Tag₁)) × Bool
private def DetEncRowOk (M : ℕ) (w : List α) (r : DetEncRow α Tag₀ Tag₁) : Prop :=
  r.1.filterMap id = w ∧ r.1.length = M ∧ r.2.1.map Option.isNone = r.1.map Option.isNone ∧
  (r.2.2 = false → N₀.accepts w ∧ ∀ hs : List (List (Tag₀ ⊕ Tag₁)), hs.length = M →
    (detTagDFA N₀ S₀).accepts (tagSlotList r.1 r.2.1 hs)) ∧
  (r.2.2 = true → N₁.accepts w ∧ ∀ hs : List (List (Tag₀ ⊕ Tag₁)), hs.length = M →
    (swapTagDFA (detTagDFA N₁ S₁)).accepts (tagSlotList r.1 r.2.1 hs))
private theorem build_det_row {w : List α} {mv : List (Option α)} (hsub : w <+ mv.filterMap id)
    (hw : N₀.accepts w ∨ N₁.accepts w) :
    ∃ r : DetEncRow α Tag₀ Tag₁,
      List.Forall₂ (fun a b => a = none ∨ a = b) r.1 mv ∧ DetEncRowOk N₀ N₁ S₀ S₁ mv.length w r := by
  obtain ⟨mu, hf, hpt⟩ := sublist_lift_mask w mv hsub; have hlen : mu.length = mv.length := hpt.length_eq
  rcases hw with h0 | h1
  · obtain ⟨wk, ⟨hs, hv, ha⟩, hwk⟩ := (NFAWalk.accepts_iff_exists_walk N₀ w).mp h0
    obtain ⟨ts, hn, hev⟩ := walk_tags_exists N₀ S₀ wk.steps mu none (hf.trans (hwk ▸ rfl)) ⟨wk.start, hs, hv, ha⟩
    exact ⟨(mu, ts.map (Option.map .inl), false), hpt, hf, hlen, by simpa [Function.comp_def] using hn,
      fun _ => ⟨h0, fun hs' hh => let ⟨qf, hq, ha'⟩ := hev hs' (hh.trans hlen.symm)
        (PartialDFA.toTotalRS59DFA_accepts _ _).mpr ⟨.inl qf, hq, ha'⟩⟩, fun h => by simp at h⟩
  · obtain ⟨wk, ⟨hs, hv, ha⟩, hwk⟩ := (NFAWalk.accepts_iff_exists_walk N₁ w).mp h1
    obtain ⟨ts, hn, hev⟩ := walk_tags_exists N₁ S₁ wk.steps mu none (hf.trans (hwk ▸ rfl)) ⟨wk.start, hs, hv, ha⟩
    exact ⟨(mu, ts.map (Option.map .inr), true), hpt, hf, hlen, by simpa [Function.comp_def] using hn,
      fun h => by simp at h, fun _ => ⟨h1, fun hs' hh =>
        let ⟨qf, hq, ha'⟩ := hev (hs'.map (List.map Sum.swap)) (by simpa using hh.trans hlen.symm)
        (swapTagDFA_accepts _ _).mpr ((PartialDFA.toTotalRS59DFA_accepts _ _).mpr
          ⟨.inl qf, tagSlotList_map_swap mu ts hs' ▸ hq, ha'⟩)⟩⟩
private theorem build_det_rows : ∀ ws : List (List α), ws ≠ [] → IsSubseqTower N₀.accepts N₁.accepts ws →
    ∃ (M : ℕ) (rows : List (DetEncRow α Tag₀ Tag₁)) (hlen : rows.length = ws.length),
      (∀ (i : ℕ) (hi : i < ws.length), DetEncRowOk N₀ N₁ S₀ S₁ M ws[i] (rows[i]'(hlen ▸ hi))) ∧
      (∀ (i : ℕ) (hi : i + 1 < ws.length), List.Forall₂ (fun a b => a = none ∨ a = b)
        (rows[i]'(hlen ▸ Nat.lt_of_succ_lt hi)).1 (rows[i + 1]'(hlen ▸ hi)).1)
  | [], hne, _ => absurd rfl hne
  | [w], _, htow => by
      have hfm : (w.map (some : α → Option α)).filterMap id = w := by induction w <;> simp_all
      obtain ⟨r, _, hok⟩ := build_det_row N₀ N₁ S₀ S₁ (mv := w.map some) (by rw [hfm]) (by simpa using htow.1 (by simp))
      exact ⟨(w.map (some : α → Option α)).length, [r], rfl, fun i hi => by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp (by simpa using hi); exact hok, fun _ hi => by simp at hi⟩
  | w :: w₁ :: rest, _, htow => by
      obtain ⟨M, rows', hlen, hok', hstep'⟩ :=
        build_det_rows (w₁ :: rest) (by simp) (by simpa using isTowerWith_drop 1 htow)
      cases rows' with | nil => simp at hlen | cons r₁ rs =>
        have hok1 := hok' 0 (by simp); dsimp only [DetEncRowOk, List.getElem_cons_zero] at hok1
        obtain ⟨r₀, hpt0, hok0⟩ :=
          build_det_row N₀ N₁ S₀ S₁ (mv := r₁.1) (hok1.1 ▸ (htow.2 0 (by simp)).1) (htow.1 (by simp))
        exact ⟨M, r₀ :: r₁ :: rs, by simpa using hlen,
          fun | 0, _ => by simpa [hok1.2.1] using hok0 | i + 1, hi => hok' i (by simp at hi ⊢; omega),
          fun | 0, _ => hpt0 | i + 1, hi => hstep' i (by simp at hi ⊢; omega)⟩
private def encDetRows {α Tag₀ Tag₁ : Type} (hists : List (List (Tag₀ ⊕ Tag₁))) :
    List (DetEncRow α Tag₀ Tag₁) → List (List (α ⊕ (Tag₀ ⊕ Tag₁)))
  | [] => [] | r :: rs => tagSlotList r.1 r.2.1 hists :: encDetRows (stepHist r.2.1 hists) rs
private theorem encDetRows_length {α Tag₀ Tag₁ : Type} (hists : List (List (Tag₀ ⊕ Tag₁))) :
    ∀ rows : List (DetEncRow α Tag₀ Tag₁), (encDetRows hists rows).length = rows.length
  | [] => rfl | _ :: _ => by simp [encDetRows, encDetRows_length]
private theorem encDetRows_props :
    ∀ (M : ℕ) (rows : List (DetEncRow α Tag₀ Tag₁)) (ws : List (List α)) (hists : List (List (Tag₀ ⊕ Tag₁)))
      (hlen : rows.length = ws.length), hists.length = M →
      (∀ (i : ℕ) (hi : i < ws.length), DetEncRowOk N₀ N₁ S₀ S₁ M ws[i] (rows[i]'(by omega))) →
      (∀ (i : ℕ) (hi : i + 1 < ws.length), List.Forall₂ (fun a b => a = none ∨ a = b)
        (rows[i]'(by omega)).1 (rows[i + 1]'(by omega)).1) →
      (∀ (i : ℕ) (hi : i < rows.length), ((rows[i]).2.2 = false → N₀.accepts (ws[i]'(by omega)) ∧
          (detTagDFA N₀ S₀).accepts ((encDetRows hists rows)[i]'(by rw [encDetRows_length]; exact hi))) ∧
        ((rows[i]).2.2 = true → N₁.accepts (ws[i]'(by omega)) ∧
          (swapTagDFA (detTagDFA N₁ S₁)).accepts ((encDetRows hists rows)[i]'(by rw [encDetRows_length]; exact hi)))) ∧
      (∀ (i : ℕ) (hi : i + 1 < rows.length), (encDetRows hists rows)[i]'(by rw [encDetRows_length]; omega) <+
          (encDetRows hists rows)[i + 1]'(by rw [encDetRows_length]; exact hi))
  | _, [], _, _, _, _, _, _ => ⟨fun _ hi => by simp at hi, fun _ hi => by simp at hi⟩
  | _, _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | M, r :: rs, _ :: ws', hists, hlen, hhm, hok, hstep => by
      have hok0 := hok 0 (by simp); dsimp only [DetEncRowOk, List.getElem_cons_zero] at hok0
      have htslen : r.2.1.length = r.1.length := by simpa using congrArg List.length hok0.2.2.1
      have ih' := encDetRows_props M rs ws' (stepHist r.2.1 hists) (by simpa using hlen)
        (by rw [stepHist_length r.2.1 hists (by omega), htslen, hok0.2.1])
        (fun i hi => hok (i + 1) (by simp at hi ⊢; omega)) (fun i hi => hstep (i + 1) (by simp at hi ⊢; omega))
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => exact ⟨fun hf => let ⟨ha, h⟩ := hok0.2.2.2.1 hf; ⟨ha, h hists hhm⟩,
            fun ht => let ⟨ha, h⟩ := hok0.2.2.2.2 ht; ⟨ha, h hists hhm⟩⟩
        | succ i => exact ih'.1 i (by simp at hi ⊢; omega)
      · cases i with
        | zero => cases rs with | nil => simp at hi | cons _ _ =>
            dsimp only [encDetRows, List.getElem_cons_zero, List.getElem_cons_succ]
            exact tagSlotList_sublist_next (hstep 0 (by simp at hlen ⊢; omega)) hok0.2.2.1
              (hok 1 (by simp at hlen ⊢; omega)).2.2.1 (hhm.trans hok0.2.1.symm)
        | succ i => dsimp only [encDetRows, List.getElem_cons_succ]; exact ih'.2 i (by simp at hi ⊢; omega)
private theorem tower_parity_of_head {α : Type*} {rel : List α → List α → Prop} {K L : List α → Prop}
    {ws : List (List α)} (htow : IsTowerWith rel K L ws) (hne : ws ≠ [])
    (h0 : K (ws[0]'(List.length_pos_of_ne_nil hne))) :
    ∀ (i : ℕ) (hi : i < ws.length), (i % 2 = 0 → K ws[i]) ∧ (i % 2 = 1 → L ws[i])
  | 0, _ => ⟨fun _ => h0, fun h => by omega⟩
  | i + 1, hi => by
      obtain ⟨ihk, ihl⟩ := tower_parity_of_head htow hne h0 i (Nat.lt_of_succ_lt hi)
      rcases Nat.mod_two_eq_zero_or_one i with he | ho
      · exact ⟨fun h => by omega, fun _ => (htow.2 i hi).2.1 (ihk he)⟩
      · exact ⟨fun _ => (htow.2 i hi).2.2 (ihl ho), fun h => by omega⟩
private theorem detTag_encode_disj (hdisj : ∀ v, ¬ (N₀.accepts v ∧ N₁.accepts v)) {ws : List (List α)}
    (htow : IsSubseqTower N₀.accepts N₁.accepts ws) : ∃ ws' : List (List (α ⊕ (Tag₀ ⊕ Tag₁))),
      IsSubseqTower (detTagDFA N₀ S₀).accepts (swapTagDFA (detTagDFA N₁ S₁)).accepts ws' ∧ ws'.length = ws.length := by
  let D₀ := detTagDFA N₀ S₀; let D₁ := swapTagDFA (detTagDFA N₁ S₁)
  have hdisjD : ∀ w', ¬ (D₀.accepts w' ∧ D₁.accepts w') :=
    fun w' ⟨h0, h1⟩ => hdisj _ ⟨detTag_accepts_proj N₀ S₀ h0, detTag_swap_accepts_proj N₁ S₁ h1⟩
  cases ws with | nil => exact ⟨[], ⟨fun h => absurd rfl h, fun _ hi => by simp at hi⟩, rfl⟩ | cons w₀ rest =>
  obtain ⟨M, rows, hlen, hok, hstep⟩ := build_det_rows N₀ N₁ S₀ S₁ (w₀ :: rest) (by simp) htow
  let hists0 : List (List (Tag₀ ⊕ Tag₁)) := List.replicate M []; let ws' := encDetRows hists0 rows
  have hlen' : ws'.length = (w₀ :: rest).length := (encDetRows_length hists0 rows).trans hlen
  obtain ⟨hacc, hsub⟩ := encDetRows_props N₀ N₁ S₀ S₁ M rows (w₀ :: rest) hists0 hlen List.length_replicate hok hstep
  have hpar : ∀ (i : ℕ) (hi : i < (w₀ :: rest).length),
      (N₀.accepts (w₀ :: rest)[i] → D₀.accepts (ws'[i]'(by omega))) ∧
      (N₁.accepts (w₀ :: rest)[i] → D₁.accepts (ws'[i]'(by omega))) := fun i hi => by
    obtain ⟨hf, ht⟩ := hacc i (by omega)
    exact ⟨fun ha0 => by
        cases hs : (rows[i]'(by omega)).2.2 <;> [exact (hf hs).2; exact absurd ⟨ha0, (ht hs).1⟩ (hdisj _)],
      fun ha1 => by
        cases hs : (rows[i]'(by omega)).2.2 <;> [exact absurd ⟨(hf hs).1, ha1⟩ (hdisj _); exact (ht hs).2]⟩
  refine ⟨ws', ?_, hlen'⟩; rcases htow.1 (by simp) with hw0 | hw1
  · have htp := tower_parity_of_head htow (by simp) hw0
    exact isTowerWith_of_parity hdisjD (fun i hi => hsub i (by omega)) fun i hi =>
      ⟨fun he => (hpar i (by omega)).1 ((htp i (by omega)).1 he),
       fun ho => (hpar i (by omega)).2 ((htp i (by omega)).2 ho)⟩
  · have htp := tower_parity_of_head (isTowerWith_symm htow) (by simp) hw1
    exact isTowerWith_symm (isTowerWith_of_parity (fun w ⟨h1, h0⟩ => hdisjD w ⟨h0, h1⟩)
      (fun i hi => hsub i (by omega)) fun i hi =>
        ⟨fun he => (hpar i (by omega)).2 ((htp i (by omega)).1 he),
         fun ho => (hpar i (by omega)).1 ((htp i (by omega)).2 ho)⟩)
private theorem detTag_tower_iff [DecidableEq Q₀] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    [Fintype Tag₀] [DecidableEq Tag₀] [Fintype Tag₁] [DecidableEq Tag₁] [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] :
    (∀ k : ℕ, (∃ ws, IsSubseqTower N₀.accepts N₁.accepts ws ∧ ws.length = k) ↔
      (∃ ws', IsSubseqTower (detTagDFA N₀ S₀).accepts (swapTagDFA (detTagDFA N₁ S₁)).accepts ws' ∧ ws'.length = k)) ∧
    (HasInfSubseqTower N₀.accepts N₁.accepts ↔
      HasInfSubseqTower (detTagDFA N₀ S₀).accepts (swapTagDFA (detTagDFA N₁ S₁)).accepts) := by
  let D₀ := detTagDFA N₀ S₀; let D₁ := swapTagDFA (detTagDFA N₁ S₁)
  have hrep : ∀ {β : Type} {K L : List β → Prop} (k : ℕ) (w : List β),
      K w → L w → IsSubseqTower K L (List.replicate k w) := fun k w h0 h1 =>
    ⟨fun _ => .inl (by simp [List.head_eq_getElem_zero, h0]),
     fun _ _ => ⟨by simp, fun _ => by simp [h1], fun _ => by simp [h0]⟩⟩
  by_cases hov : ∃ v, N₀.accepts v ∧ N₁.accepts v
  · obtain ⟨v, hv0, hv1⟩ := hov; obtain ⟨w', hw0, hw1⟩ := detTag_overlap_lift N₀ N₁ S₀ S₁ hv0 hv1
    exact ⟨fun k => ⟨fun _ => ⟨List.replicate k w', hrep k w' hw0 hw1, List.length_replicate⟩,
        fun _ => ⟨List.replicate k v, hrep k v hv0 hv1, List.length_replicate⟩⟩,
      ⟨fun _ => ⟨fun _ => w', .inl hw0, fun _ => ⟨.refl _, fun _ => hw1, fun _ => hw0⟩⟩,
       fun _ => ⟨fun _ => v, .inl hv0, fun _ => ⟨.refl _, fun _ => hv1, fun _ => hv0⟩⟩⟩⟩
  · have hdisj : ∀ v, ¬ (N₀.accepts v ∧ N₁.accepts v) := fun v h => hov ⟨v, h⟩
    have hdisjD : ∀ w', ¬ (D₀.accepts w' ∧ D₁.accepts w') :=
      fun w' ⟨h0, h1⟩ => hov ⟨_, detTag_accepts_proj N₀ S₀ h0, detTag_swap_accepts_proj N₁ S₁ h1⟩
    have hfin : ∀ k : ℕ, (∃ ws, IsSubseqTower N₀.accepts N₁.accepts ws ∧ ws.length = k) ↔
        (∃ ws', IsSubseqTower D₀.accepts D₁.accepts ws' ∧ ws'.length = k) := fun k =>
      ⟨fun ⟨_, htow, hlen⟩ => hlen ▸ detTag_encode_disj N₀ N₁ S₀ S₁ hdisj htow,
       fun ⟨ws', htow', hlen⟩ => ⟨ws'.map (List.filterMap detTagProj),
         isTowerWith_map_of_disj (List.filterMap detTagProj) (fun {u v} h => List.Sublist.filterMap _ h)
         (detTag_accepts_proj N₀ S₀) (detTag_swap_accepts_proj N₁ S₁) hdisj htow', by simp [hlen]⟩⟩
    have hdisjNFA : ∀ w', ¬ ((RS59NFA.dfaToNFA D₀).accepts w' ∧ (RS59NFA.dfaToNFA D₁).accepts w') :=
      fun w' ⟨h0, h1⟩ => hdisjD w' ⟨(RS59NFA.dfaToNFA_accepts D₀ w').mp h0, (RS59NFA.dfaToNFA_accepts D₁ w').mp h1⟩
    have hmp : HasInfSubseqTower N₀.accepts N₁.accepts → HasInfSubseqTower D₀.accepts D₁.accepts :=
      fun ⟨w, h0, hw⟩ => hasInfTowerWith_map_of_disj id (fun h => h)
        (fun {u} h => (RS59NFA.dfaToNFA_accepts D₀ u).mp h) (fun {u} h => (RS59NFA.dfaToNFA_accepts D₁ u).mp h)
        hdisjD (holubMT19_arb_height_imp_inf_tower (RS59NFA.dfaToNFA D₀) (RS59NFA.dfaToNFA D₁) fun B => by
          let ws := List.ofFn (fun i : Fin B => w i.val)
          obtain ⟨ws', htow', hlen'⟩ := (hfin B).mp ⟨ws, ⟨fun hne => by
            have : 0 < B := by by_contra hle; simp [ws, show B = 0 by omega] at hne
            simpa [ws, List.head_eq_getElem_zero] using h0,
            fun i hi => by simp only [ws, List.getElem_ofFn]; exact hw i⟩, by simp [ws]⟩
          exact ⟨ws', by simpa using (isTowerWith_map_of_disj id (fun h => h)
            (fun {u} h => (RS59NFA.dfaToNFA_accepts D₀ u).mpr h)
            (fun {u} h => (RS59NFA.dfaToNFA_accepts D₁ u).mpr h) hdisjNFA htow'), by omega⟩)
    exact ⟨hfin, ⟨hmp, hasInfTowerWith_map_of_disj (List.filterMap detTagProj) (List.Sublist.filterMap detTagProj)
      (detTag_accepts_proj N₀ S₀) (detTag_swap_accepts_proj N₁ S₁) hdisj⟩⟩
end DetTag
/-- Determinization specification for Theorem 13 (`O(n^2)` states, `O(m + n)` alphabet). -/
def spec13 {Q α : Type} [Fintype Q] (N : RS59NFA Q α) (OtherTag : Type) : DetTagSpec N Q OtherTag (Option Q × Q) where
  into o y := some (o, y); out z a := if stepOptNFA N z.1 a z.2 then some z.2 else none
  sound o y z a q' hint hout := by
    simp only [Option.some.injEq] at hint; subst hint; by_cases hs : stepOptNFA N o a y <;> simp_all
  compl o a q' h := ⟨q', (o, q'), rfl, by simp [h]⟩
/-- Total DFA for `N₀` in Theorem 13 (`(n₀ + 1)^2 + 1` states, `α ⊕ (Q₀ ⊕ Q₁)` alphabet). -/
def detDFA13Left {Q₀ Q₁ α : Type} [Fintype Q₀] (N₀ : RS59NFA Q₀ α) :
    RS59DFA (Option (Option Q₀ ⊕ (Option Q₀ × Q₀))) (α ⊕ (Q₀ ⊕ Q₁)) := detTagDFA N₀ (spec13 N₀ Q₁)
/-- Total DFA for `N₁` in Theorem 13 (`(n₁ + 1)^2 + 1` states, `α ⊕ (Q₀ ⊕ Q₁)` alphabet). -/
def detDFA13Right {Q₀ Q₁ α : Type} [Fintype Q₁] (N₁ : RS59NFA Q₁ α) :
    RS59DFA (Option (Option Q₁ ⊕ (Option Q₁ × Q₁))) (α ⊕ (Q₀ ⊕ Q₁)) := swapTagDFA (detTagDFA N₁ (spec13 N₁ Q₀))
/-- **Holub–Masopust–Thomazo (2019), Theorem 13 (`O(n^2)` States, `O(m + n)` Alphabet):**
Arbitrary NFAs `N₀, N₁` determinize into total DFAs `detDFA13Left N₀, detDFA13Right N₁` with `(n + 1)^2 + 1` states and
`|α| + n₀ + n₁` letters preserving every finite subsequence tower height and infinite subsequence tower existence. -/
theorem holubMT19_theorem13 {Q₀ Q₁ α : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) :
    Fintype.card (Option (Option Q₀ ⊕ (Option Q₀ × Q₀))) = (Fintype.card Q₀ + 1) ^ 2 + 1 ∧
    Fintype.card (Option (Option Q₁ ⊕ (Option Q₁ × Q₁))) = (Fintype.card Q₁ + 1) ^ 2 + 1 ∧
    Fintype.card (α ⊕ (Q₀ ⊕ Q₁)) = Fintype.card α + Fintype.card Q₀ + Fintype.card Q₁ ∧
    (∀ k : ℕ, (∃ ws, IsSubseqTower N₀.accepts N₁.accepts ws ∧ ws.length = k) ↔
      (∃ ws', IsSubseqTower (detDFA13Left (Q₁ := Q₁) N₀).accepts
        (detDFA13Right (Q₀ := Q₀) N₁).accepts ws' ∧ ws'.length = k)) ∧
    (HasInfSubseqTower N₀.accepts N₁.accepts ↔
      HasInfSubseqTower (detDFA13Left (Q₁ := Q₁) N₀).accepts (detDFA13Right (Q₀ := Q₀) N₁).accepts) := by
  have heq := detTag_tower_iff N₀ N₁ (spec13 N₀ Q₁) (spec13 N₁ Q₀)
  refine ⟨?_, ?_, ?_, heq.1, heq.2⟩ <;> · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]; ring
/-- Determinization specification for Theorem 14 (`O(mn)` states, `O(mn)` alphabet). -/
def spec14 {Q α : Type} [Fintype Q] [DecidableEq α] (N : RS59NFA Q α) (OtherTag : Type) :
    DetTagSpec N (α × Q) OtherTag (α × Q) where
  into o y := if stepOptNFA N o y.1 y.2 then some y else none; out z a := if a = z.1 then some z.2 else none
  sound o y z a q' hint hout := by by_cases hs : stepOptNFA N o y.1 y.2 <;> by_cases ha : a = y.1 <;> simp_all
  compl o a q' h := ⟨(a, q'), (a, q'), by simp [h], by simp⟩
/-- Total DFA for `N₀` in Theorem 14 (`(|α| + 1)n₀ + 2` states, `α ⊕ ((α × Q₀) ⊕ (α × Q₁))` alphabet). -/
def detDFA14Left {Q₀ Q₁ α : Type} [Fintype Q₀] [DecidableEq α] (N₀ : RS59NFA Q₀ α) :
    RS59DFA (Option (Option Q₀ ⊕ (α × Q₀))) (α ⊕ ((α × Q₀) ⊕ (α × Q₁))) := detTagDFA N₀ (spec14 N₀ (α × Q₁))
/-- Total DFA for `N₁` in Theorem 14 (`(|α| + 1)n₁ + 2` states, `α ⊕ ((α × Q₀) ⊕ (α × Q₁))` alphabet). -/
def detDFA14Right {Q₀ Q₁ α : Type} [Fintype Q₁] [DecidableEq α] (N₁ : RS59NFA Q₁ α) :
    RS59DFA (Option (Option Q₁ ⊕ (α × Q₁))) (α ⊕ ((α × Q₀) ⊕ (α × Q₁))) :=
  swapTagDFA (detTagDFA N₁ (spec14 N₁ (α × Q₀)))
/-- **Holub–Masopust–Thomazo (2019), Theorem 14 (`O(mn)` States, `O(mn)` Alphabet):**
Arbitrary NFAs `N₀, N₁` determinize into total DFAs `detDFA14Left N₀, detDFA14Right N₁` with `|α|·n + n + 2` states and
`|α|·(1 + n₀ + n₁)` letters, preserving finite subsequence tower height and infinite subsequence towers. -/
theorem holubMT19_theorem14 {Q₀ Q₁ α : Type}
    [Fintype Q₀] [DecidableEq Q₀] [Fintype Q₁] [DecidableEq Q₁] [Fintype α] [DecidableEq α]
    (N₀ : RS59NFA Q₀ α) (N₁ : RS59NFA Q₁ α) :
    Fintype.card (Option (Option Q₀ ⊕ (α × Q₀))) = Fintype.card α * Fintype.card Q₀ + Fintype.card Q₀ + 2 ∧
    Fintype.card (Option (Option Q₁ ⊕ (α × Q₁))) = Fintype.card α * Fintype.card Q₁ + Fintype.card Q₁ + 2 ∧
    Fintype.card (α ⊕ ((α × Q₀) ⊕ (α × Q₁))) =
      Fintype.card α + Fintype.card α * Fintype.card Q₀ + Fintype.card α * Fintype.card Q₁ ∧
    (∀ k : ℕ, (∃ ws, IsSubseqTower N₀.accepts N₁.accepts ws ∧ ws.length = k) ↔
      (∃ ws', IsSubseqTower (detDFA14Left (Q₁ := Q₁) N₀).accepts
        (detDFA14Right (Q₀ := Q₀) N₁).accepts ws' ∧ ws'.length = k)) ∧
    (HasInfSubseqTower N₀.accepts N₁.accepts ↔
      HasInfSubseqTower (detDFA14Left (Q₁ := Q₁) N₀).accepts (detDFA14Right (Q₀ := Q₀) N₁).accepts) := by
  have heq := detTag_tower_iff N₀ N₁ (spec14 N₀ (α × Q₁)) (spec14 N₁ (α × Q₀))
  refine ⟨?_, ?_, ?_, heq.1, heq.2⟩ <;> · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]; ring

/-! ## Section 2: Fixed-Alphabet Exponential DFA Lower Bounds (`Theorem 15 & Corollary 16`) -/
/-- Fixed `(m + 1)`-letter alphabet `Sym15 m` (`none` = `b`, `some i` = `a_{i+1}`). -/
abbrev Sym15 (m : ℕ) : Type := Option (Fin m)
/-- Cardinality of `Sym15 m` is `m + 1`. -/
theorem sym15_card (m : ℕ) : Fintype.card (Sym15 m) = m + 1 := by simp [Sym15]
private def sym15Embed {m : ℕ} : Sym15 m → Sym15 (m + 1)
  | none => none | some i => some ⟨i.1, Nat.lt_succ_of_lt i.2⟩

/-- State type for the inductive fixed-alphabet DFA `dfa15A d₁ rest`: `2 * d₁ + ∑(d_i + 1)`. -/
def State15A (d₁ : ℕ) : List ℕ → Type
  | [] => Bool × Fin d₁ | d :: rest => State15A d₁ rest ⊕ (Fin d ⊕ Unit)

instance decidableEqState15A (d₁ : ℕ) : ∀ rest, DecidableEq (State15A d₁ rest)
  | [] => inferInstanceAs (DecidableEq (Bool × Fin d₁))
  | _ :: rest => letI := decidableEqState15A d₁ rest; inferInstanceAs (DecidableEq (State15A d₁ rest ⊕ _))

instance fintypeState15A (d₁ : ℕ) : ∀ rest, Fintype (State15A d₁ rest)
  | [] => inferInstanceAs (Fintype (Bool × Fin d₁))
  | _ :: rest => letI := fintypeState15A d₁ rest; inferInstanceAs (Fintype (State15A d₁ rest ⊕ _))

/-- Exact state cardinality of `State15A d₁ rest` is `2 * d₁ + natSum rest + rest.length`. -/
theorem state15A_card (d₁ : ℕ) : ∀ rest : List ℕ, Fintype.card (State15A d₁ rest) = 2 * d₁ + natSum rest + rest.length
  | [] => by
    have h := @Fintype.card_congr _ _ (fintypeState15A d₁ []) _ (Equiv.refl (Bool × Fin d₁))
    simp only [h, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, natSum, List.length_nil]; ring
  | d :: rest => by
    have ih := state15A_card d₁ rest
    have h := @Fintype.card_congr _ _ (fintypeState15A d₁ (d :: rest)) _
      (Equiv.refl (State15A d₁ rest ⊕ (Fin d ⊕ Unit)))
    simp only [h, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, ih, natSum, List.length_cons]; ring

private def start15A (d₁ : ℕ) (hd1 : 2 ≤ d₁) : ∀ rest, (∀ d ∈ rest, 2 ≤ d) → State15A d₁ rest
  | [], _ => (false, ⟨d₁ - 1, by omega⟩)
  | d :: _, hrest => have _ : 2 ≤ d := hrest d List.mem_cons_self; .inr (.inl ⟨d - 1, by omega⟩)

/-- Fixed-alphabet partial DFA `A_{m, ds}` of Theorem 15 (`[E4]`: `b`-flip for `0 ≤ j < d₁`). -/
def dfa15A (d₁ : ℕ) (hd1 : 2 ≤ d₁) :
    ∀ (rest : List ℕ), (∀ d ∈ rest, 2 ≤ d) → PartialDFA (State15A d₁ rest) (Sym15 (rest.length + 1))
  | [], _ =>
    { start := start15A d₁ hd1 [] (fun _ h => absurd h (List.not_mem_nil)), accept := fun (p, _) => !p
      step := fun (p, j) sym => match sym with
        | none => some (!p, j)
        | some _ => if p then if _ : 0 < j.1 then some (false, ⟨j.1 - 1, by omega⟩) else none else none }
  | d :: rest, hrest =>
    have hd : 2 ≤ d := hrest d List.mem_cons_self
    let sub := dfa15A d₁ hd1 rest fun d' hd' => hrest d' (List.mem_cons_of_mem _ hd')
    { start := start15A d₁ hd1 (d :: rest) hrest, accept := fun | .inl q => sub.accept q | .inr _ => false
      step := fun st sym => match st, sym with
        | .inl q, none => (sub.step q none).map .inl
        | .inl q, some i => if hi : i.1 < rest.length + 1 then (sub.step q (some ⟨i.1, hi⟩)).map .inl else none
        | .inr (.inl j), none => if j.1 < d - 1 then some (.inr (.inl j)) else none
        | .inr (.inl j), some i => if _ : i.1 = rest.length + 1 then
            if _ : j.1 = 0 then some (.inl sub.start) else some (.inr (.inl ⟨j.1 - 1, by omega⟩))
          else if j.1 < d - 1 then some (.inr (.inl j)) else if i.1 = 0 then some (.inr (.inr ())) else none
        | .inr (.inr ()), none => none
        | .inr (.inr ()), some i => if i.1 = 0 then some (.inr (.inl ⟨d - 1, by omega⟩))
            else if i.1 = rest.length + 1 then some (.inr (.inr ())) else none }

/-- Fixed-alphabet partial DFA `B_e` of Theorem 15 (`e + 1` states, accepting odd `1 ≤ q ≤ e`). -/
def dfa15B (m e : ℕ) : PartialDFA (Fin (e + 1)) (Sym15 m) where
  start := ⟨0, Nat.succ_pos e⟩; accept q := decide (q.1 % 2 = 1)
  step q sym := match sym with
    | none => if h : q.1 < e then some ⟨q.1 + 1, by omega⟩ else none
    | some _ => if q.1 = 0 ∨ q.1 = e then some ⟨0, Nat.succ_pos e⟩ else none

private theorem dfa15A_eval_inl {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ}
    (hrest : ∀ x ∈ d :: rest, 2 ≤ x) (q : State15A d₁ rest) (w : List (Sym15 (rest.length + 1))) :
    (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inl q)) (w.map sym15Embed) =
      ((dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))).evalFrom? (some q) w).map Sum.inl := by
  let hrest' := fun x hx => hrest x (List.mem_cons_of_mem _ hx)
  induction w generalizing q with | nil => rfl | cons x w ih =>
    have hL := PartialDFA.evalFrom?_cons (dfa15A d₁ hd1 (d :: rest) hrest) (.inl q) (sym15Embed x) (w.map sym15Embed)
    have hR := congrArg (Option.map (Sum.inl : State15A d₁ rest → State15A d₁ (d :: rest)))
      (PartialDFA.evalFrom?_cons (dfa15A d₁ hd1 rest hrest') q x w)
    have hst : (dfa15A d₁ hd1 (d :: rest) hrest).step (.inl q) (sym15Embed x) =
        ((dfa15A d₁ hd1 rest hrest').step q x).map Sum.inl := by
      cases x with | none => rfl | some i => dsimp only [dfa15A, sym15Embed]; simp only [i.2, ↓reduceDIte]; cases i; rfl
    rw [List.map_cons]; refine Eq.trans hL (Eq.trans ?_ hR.symm); rw [hst]
    cases (dfa15A d₁ hd1 rest hrest').step q x with
    | none => exact (PartialDFA.evalFrom?_none _ _).trans (by rw [PartialDFA.evalFrom?_none]; rfl)
    | some q' => exact ih q'
private theorem dfa15B_eval_embed {m e : ℕ} (q : Fin (e + 1)) (w : List (Sym15 m)) :
    (dfa15B (m + 1) e).evalFrom? (some q) (w.map sym15Embed) = (dfa15B m e).evalFrom? (some q) w := by
  induction w generalizing q with | nil => rfl | cons x _ ih =>
    simp only [List.map_cons, PartialDFA.evalFrom?_cons]
    cases x <;> dsimp only [sym15Embed, dfa15B] <;> split_ifs <;> first | exact ih _ | simp
private def trailingNoneRev {m : ℕ} : List (Sym15 m) → ℕ
  | [] => 0 | none :: xs => trailingNoneRev xs + 1 | some _ :: _ => 0
private def trailingNone {m : ℕ} (w : List (Sym15 m)) : ℕ := trailingNoneRev w.reverse
@[simp] private theorem trailingNone_nil {m : ℕ} : trailingNone ([] : List (Sym15 m)) = 0 := rfl
@[simp] private theorem trailingNone_append_none {m : ℕ} (w : List (Sym15 m)) :
    trailingNone (w ++ [none]) = trailingNone w + 1 := by simp [trailingNone, trailingNoneRev]
@[simp] private theorem trailingNone_append_some {m : ℕ} (w : List (Sym15 m)) (i : Fin m) :
    trailingNone (w ++ [some i]) = 0 := by simp [trailingNone, trailingNoneRev]
@[simp] private theorem trailingNone_map_embed {m : ℕ} (w : List (Sym15 m)) :
    trailingNone (w.map sym15Embed) = trailingNone w := by
  have h : ∀ xs : List (Sym15 m), trailingNoneRev (xs.map sym15Embed) = trailingNoneRev xs := fun xs => by
    induction xs with | nil => rfl | cons x _ ih => cases x <;> simp [sym15Embed, trailingNoneRev, ih]
  simpa [trailingNone, List.map_reverse] using h w.reverse
private theorem partialDFA_snoc_some {Q α : Type} (D : PartialDFA Q α) {u : List α} {s : α} {q : Q}
    (h : D.eval? (u ++ [s]) = some q) : ∃ q₀, D.eval? u = some q₀ ∧ D.step q₀ s = some q := by
  rw [PartialDFA.eval?, PartialDFA.evalFrom?_append] at h
  cases hu : D.evalFrom? (some D.start) u with | none => rw [hu, PartialDFA.evalFrom?_none] at h; cases h | some q₀ =>
    rw [hu, PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil] at h; exact ⟨q₀, hu, h⟩
private theorem dfa15A_base_props {d₁ : ℕ} (hd1 : 2 ≤ d₁) (w : List (Sym15 1))
    (hacc : (dfa15A d₁ hd1 [] (fun _ h => absurd h (List.not_mem_nil))).accepts w) :
    w.count (some 0) ≤ d₁ - 1 ∧ trailingNone w % 2 = 0 := by
  let A0 := dfa15A d₁ hd1 [] (fun _ h => absurd h (List.not_mem_nil))
  have hinv : ∀ (u : List (Sym15 1)) (p : Bool) (j : Fin d₁), A0.eval? u = some (p, j) →
      j.1 + u.count (some 0) = d₁ - 1 ∧ trailingNone u % 2 = (if p then 1 else 0) := fun u => by
    induction u using List.reverseRecOn with
    | nil => intro _ _ h; rw [PartialDFA.eval?, PartialDFA.evalFrom?_nil] at h; cases h; simp
    | append_singleton u s ih =>
      intro p j h; obtain ⟨⟨p₀, j₀⟩, hu, hst⟩ := partialDFA_snoc_some A0 h; obtain ⟨_, _⟩ := ih p₀ j₀ hu
      cases s with
      | none => dsimp only [A0, dfa15A] at hst; cases hst; cases p₀ <;> simp_all <;> omega
      | some i =>
        dsimp only [A0, dfa15A] at hst; cases p₀ with | false => simp at hst | true =>
        by_cases hpos : 0 < j₀.1 <;> [simp [hpos] at hst; simp [hpos] at hst]; cases hst
        obtain rfl : i = 0 := Fin.eq_zero i
        simp only [List.count_append, List.count_singleton, beq_self_eq_true, ↓reduceIte, trailingNone_append_some]
        exact ⟨by omega, rfl⟩
  obtain ⟨⟨p, j⟩, hev, ha⟩ := hacc; obtain ⟨_, htb⟩ := hinv w p j hev
  obtain rfl : p = false := by simpa [dfa15A] using ha
  exact ⟨by omega, by simpa using htb⟩
private theorem dfa15B_one_len_le {e : ℕ} (w : List (Sym15 1)) (q : Fin (e + 1)) (hev : (dfa15B 1 e).eval? w = some q) :
    w.length ≤ w.count (some 0) * (e + 1) + q.1 := by
  induction w using List.reverseRecOn generalizing q with | nil => cases hev; simp [dfa15B] | append_singleton _ s ih =>
    obtain ⟨q₀, hu, hst⟩ := partialDFA_snoc_some _ hev; have := ih q₀ hu; cases s with
    | none => dsimp only [dfa15B] at hst; split_ifs at hst; obtain rfl := Option.some.inj hst; simp; omega
    | some i => dsimp only [dfa15B] at hst; split_ifs at hst; obtain rfl := Option.some.inj hst
                obtain rfl : i = 0 := Fin.eq_zero i; simp [Nat.succ_mul]; have := q₀.isLt; omega
private theorem dfa15B_accepts_trailingNone {m e : ℕ} (w : List (Sym15 m)) (hacc : (dfa15B m e).accepts w) :
    trailingNone w % 2 = 1 := by
  have hinv : ∀ u q, (dfa15B m e).eval? u = some q → trailingNone u % 2 = q.1 % 2 := fun u => by
    induction u using List.reverseRecOn with | nil => intro _ h; cases h; simp [dfa15B] | append_singleton _ s ih =>
      intro q h; obtain ⟨q₀, hu, hst⟩ := partialDFA_snoc_some _ h; have := ih q₀ hu
      cases s <;> (dsimp only [dfa15B] at hst; split_ifs at hst; obtain rfl := Option.some.inj hst; simp; try omega)
  obtain ⟨q, hq, ha⟩ := hacc; exact (hinv w q hq).trans (by simpa [dfa15B] using ha)
private theorem dfa15B_eval_repNone {m e j : ℕ} (hj : j ≤ e) :
    (dfa15B m e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) (repWord j [none]) = some ⟨j, by omega⟩ := by
  induction j with | zero => simp [repWord] | succ _ ih =>
    rw [← repWord_succ_right, PartialDFA.evalFrom?_append, ih (by omega), PartialDFA.evalFrom?_cons,
      PartialDFA.evalFrom?_nil]; dsimp only [dfa15B]; split_ifs <;> [rfl; omega]
private theorem dfa15B_zero_rep_cycle {m e : ℕ} (cyc : List (Sym15 m))
    (hcyc : (dfa15B m e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) cyc = some ⟨0, Nat.succ_pos e⟩) :
    ∀ k, (dfa15B m e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) (repWord k cyc) = some ⟨0, Nat.succ_pos e⟩
  | 0 => rfl | k + 1 => by rw [repWord, PartialDFA.evalFrom?_append, hcyc, dfa15B_zero_rep_cycle cyc hcyc k]
private theorem dfa15B_eval_block {m e : ℕ} (k : ℕ) (a : Fin m) :
    (dfa15B m e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) (repWord k (repWord e [none] ++ [some a])) =
      some ⟨0, Nat.succ_pos e⟩ :=
  dfa15B_zero_rep_cycle _ (by rw [PartialDFA.evalFrom?_append, dfa15B_eval_repNone (le_refl e),
    PartialDFA.evalFrom?_cons]; simp [dfa15B]) k
private theorem dfa15B_zero_eval_allSome {m e : ℕ} : ∀ xs : List (Sym15 m), (∀ x ∈ xs, ∃ a, x = some a) →
    (dfa15B m e).evalFrom? (some ⟨0, Nat.succ_pos e⟩) xs = some ⟨0, Nat.succ_pos e⟩
  | [], _ => rfl | x :: xs, hxs => by
    obtain ⟨_, rfl⟩ := hxs x List.mem_cons_self; rw [PartialDFA.evalFrom?_cons]
    rw [show (dfa15B m e).step ⟨0, Nat.succ_pos e⟩ (some _) = some ⟨0, Nat.succ_pos e⟩ by simp [dfa15B]]
    exact dfa15B_zero_eval_allSome xs fun y hy => hxs y (List.mem_cons_of_mem _ hy)
private def sym15Drop {m : ℕ} : Sym15 (m + 1) → Option (Sym15 m)
  | none => some none | some i => if hi : i.1 < m then some (some ⟨i.1, hi⟩) else none
private def sym15Proj {m : ℕ} (w : List (Sym15 (m + 1))) : List (Sym15 m) := w.filterMap sym15Drop
private theorem sym15Embed_map_proj {m : ℕ} : ∀ w : List (Sym15 (m + 1)),
    (∀ x ∈ w, x ≠ some ⟨m, Nat.lt_succ_self m⟩) → (sym15Proj w).map sym15Embed = w
  | [], _ => rfl | x :: w, hno => by
    have ih' := sym15Embed_map_proj w fun y hy => hno y (List.mem_cons_of_mem _ hy)
    cases x with | none => simpa [sym15Proj, sym15Drop, sym15Embed] using ih' | some i =>
      have hlt : i.1 < m := by
        have hne := hno (some i) List.mem_cons_self; by_contra hge
        exact hne (congrArg some (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hge))))
      simpa [sym15Proj, sym15Drop, hlt, sym15Embed] using ih'
private def accepts15OrPrime (d₁ : ℕ) (hd1 : 2 ≤ d₁) :
    ∀ (rest : List ℕ), (∀ d ∈ rest, 2 ≤ d) → List (Sym15 (rest.length + 1)) → Prop
  | [], hrest => (dfa15A d₁ hd1 [] hrest).accepts
  | d :: rest, hrest => fun w => (dfa15A d₁ hd1 (d :: rest) hrest).accepts w ∨
      ∃ q, (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr (.inr ()))) w = some q ∧
        (dfa15A d₁ hd1 (d :: rest) hrest).accept q = true
private theorem accepts15A_imp_orPrime {d₁ : ℕ} {hd1 : 2 ≤ d₁} :
    ∀ (rest : List ℕ) (hrest : ∀ d ∈ rest, 2 ≤ d) (w : List (Sym15 (rest.length + 1))),
      (dfa15A d₁ hd1 rest hrest).accepts w → accepts15OrPrime d₁ hd1 rest hrest w
  | [], _, _, h => h | _ :: _, _, _, h => .inl h
private theorem accepts15OrPrime_dest {d₁ : ℕ} {hd1 : 2 ≤ d₁} {d : ℕ} {rest : List ℕ}
    {hrest : ∀ x ∈ d :: rest, 2 ≤ x} {w : List (Sym15 (rest.length + 2))}
    (hacc : accepts15OrPrime d₁ hd1 (d :: rest) hrest w) : ∃ (st : Fin d ⊕ Unit) (q : State15A d₁ rest),
    (st = .inl ⟨d - 1, by have := hrest d List.mem_cons_self; omega⟩ ∨ st = .inr ()) ∧
    (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr st)) w = some (.inl q) ∧
    (dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))).accept q = true := by
  have hd : 2 ≤ d := hrest d List.mem_cons_self
  rcases hacc with ⟨st', hev, ha⟩ | ⟨st', hev, ha⟩ <;> cases st' with
  | inr _ => simp [dfa15A] at ha | inl q => exact ⟨_, q, by simp, hev, ha⟩
private theorem dfa15A_inl_no_am {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ} (hrest : ∀ x ∈ d :: rest, 2 ≤ x) :
    ∀ (q₀ : State15A d₁ rest) (u : List (Sym15 (rest.length + 2))) (q : State15A d₁ rest),
      (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inl q₀)) u = some (.inl q) →
      ∀ y ∈ u, y ≠ some ⟨rest.length + 1, Nat.lt_succ_self _⟩ := by
  let A := dfa15A d₁ hd1 (d :: rest) hrest
  let sub := dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
  intro q₀ u q hu; induction u generalizing q₀ with | nil => intro _ hy; cases hy | cons y u ihu =>
  intro z hz; erw [PartialDFA.evalFrom?_cons] at hu; cases hy_eq : A.step (.inl q₀) y with
  | none => rw [hy_eq, PartialDFA.evalFrom?_none] at hu; cases hu | some ny =>
    rw [hy_eq] at hu
    have hyam : y ≠ some ⟨rest.length + 1, Nat.lt_succ_self _⟩ := fun hya => by subst hya; simp [A, dfa15A] at hy_eq
    obtain ⟨q₁, rfl⟩ : ∃ q₁, ny = .inl q₁ := by
      cases y with
      | none =>
        dsimp only [A, dfa15A] at hy_eq
        cases h0 : sub.step q₀ none <;> rw [h0] at hy_eq <;> cases hy_eq; exact ⟨_, rfl⟩
      | some i =>
        dsimp only [A, dfa15A] at hy_eq; split_ifs at hy_eq with hi
        cases h0 : sub.step q₀ (some ⟨i.1, hi⟩) <;> rw [h0] at hy_eq <;> cases hy_eq; exact ⟨_, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz; exact hyam; exact ihu q₁ hu z hz
private theorem dfa15A_inr_enter_inl {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ} (hrest : ∀ x ∈ d :: rest, 2 ≤ x) :
    ∀ (w : List (Sym15 (rest.length + 2))) (st : Fin d ⊕ Unit) (q : State15A d₁ rest),
      (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr st)) w = some (.inl q) →
      ∃ p s, w = p ++ some ⟨rest.length + 1, Nat.lt_succ_self _⟩ :: s ∧
        (∀ x ∈ s, x ≠ some ⟨rest.length + 1, Nat.lt_succ_self _⟩) ∧
        (dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))).eval? (sym15Proj s) = some q := by
  let A := dfa15A d₁ hd1 (d :: rest) hrest
  let sub := dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))
  let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
  intro w; induction w with | nil => intro _ _ h; rw [PartialDFA.evalFrom?_nil] at h; cases h | cons x w ih =>
  intro st q h; erw [PartialDFA.evalFrom?_cons] at h; cases hst : A.step (.inr st) x with
  | none => rw [hst, PartialDFA.evalFrom?_none] at h; cases h | some nx =>
    rw [hst] at h; cases nx with
    | inr st' => obtain ⟨p, s, rfl, hno, hs⟩ := ih st' q h; exact ⟨x :: p, s, rfl, hno, hs⟩
    | inl q' =>
      obtain ⟨rfl, rfl⟩ : x = am ∧ q' = sub.start := by cases st with
        | inr _ => cases x <;> simp [A, dfa15A] at hst; split_ifs at hst <;> cases hst
        | inl _ => cases x with
          | none => simp [A, dfa15A] at hst; split_ifs at hst; cases hst
          | some i =>
            simp only [A, dfa15A] at hst
            split_ifs at hst with hi _ <;> (cases hst; try exact ⟨congrArg some (Fin.ext hi), rfl⟩)
      have hno_w := dfa15A_inl_no_am hd1 hrest sub.start w q h; refine ⟨[], w, rfl, hno_w, ?_⟩
      rw [← sym15Embed_map_proj w hno_w, dfa15A_eval_inl hd1 hrest] at h; exact option_map_inl_eq h
private theorem last_occ_tail_eq {α : Type*} {a : α} : ∀ {p₁ s₁ p₂ s₂ : List α},
    (∀ x ∈ s₁, x ≠ a) → (∀ x ∈ s₂, x ≠ a) → p₁ ++ a :: s₁ = p₂ ++ a :: s₂ → s₁ = s₂
  | [], _, [], _, _, _, h => by cases h; rfl
  | [], _, _ :: _, _, hs1, _, h => by cases h; exact absurd rfl (hs1 _ (List.mem_append_right _ List.mem_cons_self))
  | _ :: _, _, [], _, _, hs2, h => by cases h; exact absurd rfl (hs2 _ (List.mem_append_right _ List.mem_cons_self))
  | _ :: _, _, _ :: _, _, hs1, hs2, h => last_occ_tail_eq hs1 hs2 (List.cons.inj h).2
private theorem dfa15A_after_am_eval {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ} (hrest : ∀ x ∈ d :: rest, 2 ≤ x)
    {st : Fin d ⊕ Unit} {q : State15A d₁ rest} {pre su : List (Sym15 (rest.length + 2))}
    (hno : ∀ x ∈ su, x ≠ some ⟨rest.length + 1, Nat.lt_succ_self _⟩)
    (hev : (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr st))
      (pre ++ some ⟨rest.length + 1, Nat.lt_succ_self _⟩ :: su) = some (.inl q)) :
    (dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))).eval? (sym15Proj su) = some q :=
  let ⟨_, _, heq, hno', hs⟩ := dfa15A_inr_enter_inl hd1 hrest (pre ++ _ :: su) st q hev
  (last_occ_tail_eq hno hno' heq) ▸ hs
private theorem dfa15B_after_am_eval {e : ℕ} {rest : List ℕ} {q : Fin (e + 1)}
    {pre sv : List (Sym15 (rest.length + 2))} (hno : ∀ x ∈ sv, x ≠ some ⟨rest.length + 1, Nat.lt_succ_self _⟩)
    (hev : (dfa15B (rest.length + 2) e).eval? (pre ++ some ⟨rest.length + 1, Nat.lt_succ_self _⟩ :: sv) = some q) :
    (dfa15B (rest.length + 1) e).eval? (sym15Proj sv) = some q := by
  let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
  rw [PartialDFA.eval?, PartialDFA.evalFrom?_append] at hev
  cases hp : (dfa15B (rest.length + 2) e).evalFrom? (some (dfa15B (rest.length + 2) e).start) pre with
  | none => rw [hp, PartialDFA.evalFrom?_none] at hev; cases hev
  | some qm =>
    rw [hp, PartialDFA.evalFrom?_cons] at hev
    have hst : (dfa15B (rest.length + 2) e).step qm am = some (dfa15B (rest.length + 2) e).start ∨
        (dfa15B (rest.length + 2) e).step qm am = none := by dsimp [dfa15B, am]; split_ifs <;> simp
    rcases hst with h | h <;> rw [h] at hev
    · rwa [← sym15Embed_map_proj sv hno, dfa15B_eval_embed] at hev
    · rw [PartialDFA.evalFrom?_none] at hev; cases hev
private theorem accepts15OrPrime_trailingNone (d₁ : ℕ) (hd1 : 2 ≤ d₁) :
    ∀ (rest : List ℕ) (hrest : ∀ d ∈ rest, 2 ≤ d) (w : List (Sym15 (rest.length + 1))),
      accepts15OrPrime d₁ hd1 rest hrest w → trailingNone w % 2 = 0
  | [], _, w, hacc => (dfa15A_base_props hd1 w hacc).2
  | d :: rest, hrest, w, hacc => by
      have hrest' := fun d' hd' => hrest d' (List.mem_cons_of_mem _ hd')
      obtain ⟨st, q, _, hev, ha⟩ := accepts15OrPrime_dest hacc
      obtain ⟨p, s, rfl, hno, hs⟩ := dfa15A_inr_enter_inl hd1 hrest w st q hev
      have htn := accepts15OrPrime_trailingNone d₁ hd1 rest hrest' (sym15Proj s)
        (accepts15A_imp_orPrime rest hrest' (sym15Proj s) ⟨q, hs, ha⟩)
      have hlen : ∀ (pre suf : List (Sym15 (rest.length + 2))) a,
          trailingNone ((pre ++ [some a]) ++ suf) = trailingNone suf := fun _ suf a => by
        induction suf using List.reverseRecOn with | nil => simp | append_singleton _ x ihs =>
          cases x <;> simp [← List.append_assoc, ihs]
      rwa [show p ++ some ⟨rest.length + 1, Nat.lt_succ_self _⟩ :: s =
          (p ++ [some ⟨rest.length + 1, Nat.lt_succ_self _⟩]) ++ s by simp [List.append_assoc],
        hlen, ← sym15Embed_map_proj s hno, trailingNone_map_embed]
private def tower15Pair (d₁ e : ℕ) :
    ∀ (rest : List ℕ), List (Sym15 (rest.length + 1)) × List (List (Sym15 (rest.length + 1)))
  | [] => let u := repWord (d₁ - 1) (repWord e [none] ++ [some 0]) ++ repWord e [none]
      let wLast := u ++ [some 0] ++ repWord e [none]
      (wLast, (List.range (d₁ * (e + 1) + 1)).map (fun i => (u ++ [none]).take i) ++ [wLast])
  | d :: rest => let (wL, ws') := tower15Pair d₁ e rest
      let a1 : Sym15 (rest.length + 2) := some ⟨0, Nat.zero_lt_succ _⟩
      let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
      let um := fun j => repWord j [a1, am, a1] ++ repWord (d - j) [am] ++ repWord j (wL.map sym15Embed ++ [am])
      (um (d - 1) ++ wL.map sym15Embed, (List.range d).flatMap fun j => ws'.map fun w => um j ++ w.map sym15Embed)
private theorem tower15Pair_len (d₁ e : ℕ) :
    ∀ rest : List ℕ, (tower15Pair d₁ e rest).2.length = ((e + 1) * d₁ + 2) * natProd rest
  | [] => by simp [tower15Pair, natProd]; ring
  | d :: rest => by
    have ih := tower15Pair_len d₁ e rest
    have hsum : ∀ (l : List ℕ) (c : ℕ), (l.map fun _ => c).sum = l.length * c := fun l c => by
      induction l with
      | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
    dsimp only [tower15Pair]; rw [List.length_flatMap]; simp only [List.length_map, ih, hsum, List.length_range]
    simp [natProd]; ring
private theorem isTowerWith_append_even {α : Type*} {rel : List α → List α → Prop} {K L : List α → Prop}
    (hdisj : ∀ v, ¬ (K v ∧ L v)) {xs ys : List (List α)} (hx_ne : xs ≠ []) (hy_ne : ys ≠ []) (_ : xs.length % 2 = 0)
    (hx_head : K (xs.head hx_ne)) (hx_last : L (xs.getLast hx_ne)) (hy_head : K (ys.head hy_ne))
    (hcross : rel (xs.getLast hx_ne) (ys.head hy_ne)) (htx : IsTowerWith rel K L xs) (hty : IsTowerWith rel K L ys) :
    IsTowerWith rel K L (xs ++ ys) := by
  refine ⟨fun _ => .inl (by simpa [List.head_append_of_ne_nil hx_ne] using hx_head), fun i hi => ?_⟩
  rw [List.length_append] at hi; by_cases hi1 : i + 1 < xs.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]; exact htx.2 i hi1
  · by_cases hi_eq : i + 1 = xs.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simp only [show i + 1 - xs.length = 0 by omega]; obtain rfl : i = xs.length - 1 := by omega
      rw [← List.getLast_eq_getElem hx_ne, ← List.head_eq_getElem_zero hy_ne]
      exact ⟨hcross, fun hK => absurd ⟨hK, hx_last⟩ (hdisj _), fun _ => hy_head⟩
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simpa only [show i - xs.length + 1 = i + 1 - xs.length by omega] using hty.2 (i - xs.length) (by omega)
private theorem isTowerWith_flatMap_range {α : Type*} {rel : List α → List α → Prop} {K L : List α → Prop}
    (hdisj : ∀ v, ¬ (K v ∧ L v)) (n : ℕ) (f : ℕ → List (List α)) (hne : ∀ j < n, f j ≠ [])
    (heven : ∀ j < n, (f j).length % 2 = 0) (hhead : ∀ j (hj : j < n), K ((f j).head (hne j hj)))
    (hlast : ∀ j (hj : j < n), L ((f j).getLast (hne j hj)))
    (hcross : ∀ j (hj : j + 1 < n),
      rel ((f j).getLast (hne j (Nat.lt_of_succ_lt hj))) ((f (j + 1)).head (hne (j + 1) hj)))
    (htow : ∀ j < n, IsTowerWith rel K L (f j)) :
    ∀ (k : ℕ) (_ : k ≤ n) (_ : 1 ≤ k), ∃ (hne_b : (List.range k).flatMap f ≠ []),
      ((List.range k).flatMap f).head hne_b = (f 0).head (hne 0 (by omega)) ∧
      ((List.range k).flatMap f).getLast hne_b = (f (k - 1)).getLast (hne (k - 1) (by omega)) ∧
      ((List.range k).flatMap f).length % 2 = 0 ∧ IsTowerWith rel K L ((List.range k).flatMap f)
  | 0, _, hk1 => absurd hk1 (by omega)
  | 1, hn, _ => ⟨by simpa [List.range_one] using hne 0 hn, by simp [List.range_one],
      by simp [List.range_one], by simp [heven 0 hn], by simpa [List.range_one] using htow 0 hn⟩
  | k + 2, hn, _ => by
    obtain ⟨hxne, hxh, hxl, hxev, hxt⟩ :=
      isTowerWith_flatMap_range hdisj n f hne heven hhead hlast hcross htow (k + 1) (by omega) (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]; set xs := (List.range (k + 1)).flatMap f
    have hne_out : xs ++ f (k + 1) ≠ [] := List.append_ne_nil_of_right_ne_nil xs (hne (k + 1) hn)
    refine ⟨hne_out, by rwa [List.head_append_of_ne_nil hxne], list_getLast_append_ne_nil hne_out (hne (k + 1) hn),
      by rw [List.length_append]; have := heven (k + 1) hn; omega,
      isTowerWith_append_even hdisj hxne (hne (k + 1) hn) hxev (hxh ▸ hhead 0 (by omega))
        (hxl ▸ hlast k (by omega)) (hhead (k + 1) hn) (hxl ▸ hcross k hn) hxt (htow (k + 1) hn)⟩
private theorem tower15_base_take_eval {e : ℕ} (heo : e % 2 = 1) :
    let blk : List (Sym15 1) := repWord e [none] ++ [some 0]
    ∀ m i, i ≤ (m + 1) * (e + 1) → ∃ k r, k ≤ m ∧ r ≤ e + 1 ∧ (r = e + 1 → k = m) ∧ r % 2 = i % 2 ∧
      (repWord m blk ++ repWord (e + 1) [none]).take i = repWord k blk ++ repWord r [none] := by
  intro blk m; have hblk_len : blk.length = e + 1 := by simp [blk]
  have htake_repNone : ∀ n t, t ≤ n → (repWord n [none] : List (Sym15 1)).take t = repWord t [none] := fun n => by
    induction n with | zero => intro t ht; cases t <;> [simp [repWord]; omega] | succ _ ih =>
      intro t ht; cases t with | zero => simp [repWord] | succ t' =>
        rw [repWord, List.singleton_append, List.take_succ_cons, ih t' (by omega), repWord]; rfl
  induction m with
  | zero => intro i hi; exact ⟨0, i, le_refl _, by omega, fun _ => rfl, rfl,
      by simpa [repWord] using htake_repNone (e + 1) i (by omega)⟩
  | succ m ih =>
    intro i hi; have hsplit : repWord (m + 1) blk ++ repWord (e + 1) [none] =
        blk ++ (repWord m blk ++ repWord (e + 1) [none]) := by simp [repWord, List.append_assoc]
    rw [hsplit]; by_cases hi1 : i < e + 1
    · refine ⟨0, i, Nat.zero_le _, by omega, fun _ => by omega, rfl, ?_⟩
      rw [List.take_append_of_le_length (by rw [hblk_len]; omega)]; simp only [blk]
      rw [List.take_append_of_le_length (by simp [repWord_length]; omega), htake_repNone e i (by omega)]; simp [repWord]
    · obtain ⟨k, r, hk, hre, hkeq, hrmod, htk⟩ := ih (i - (e + 1)) (by rw [Nat.succ_mul] at hi; omega)
      refine ⟨k + 1, r, Nat.succ_le_succ hk, hre, fun h => congrArg (· + 1) (hkeq h), ?_, ?_⟩
      · conv_rhs => rw [show i = (e + 1) + (i - (e + 1)) by omega, Nat.add_mod, show (e + 1) % 2 = 0 by omega]
        simpa using hrmod
      · rw [List.take_append, hblk_len, List.take_of_length_le (by rw [hblk_len]; omega), htk]
        simp [repWord, List.append_assoc]
private theorem tower15_eval_props {d₁ e : ℕ} (hd1 : 2 ≤ d₁) (he1 : 1 ≤ e) (heo : e % 2 = 1) :
    ∀ (rest : List ℕ) (hrest : ∀ d ∈ rest, 2 ≤ d), (tower15Pair d₁ e rest).2 ≠ [] ∧
      (∃ w₀, (tower15Pair d₁ e rest).2.head? = some w₀ ∧ (dfa15A d₁ hd1 rest hrest).accepts w₀) ∧
      (tower15Pair d₁ e rest).2.getLast? = some (tower15Pair d₁ e rest).1 ∧
      (dfa15B (rest.length + 1) e).eval? (tower15Pair d₁ e rest).1 = some ⟨e, by omega⟩ ∧
      IsSubseqTower (dfa15A d₁ hd1 rest hrest).accepts (dfa15B (rest.length + 1) e).accepts (tower15Pair d₁ e rest).2
  | [], hrest0 => by
    dsimp only [tower15Pair]; let blk : List (Sym15 1) := repWord e [none] ++ [some 0]
    let u := repWord (d₁ - 1) blk ++ repWord e [none]; let wLast := u ++ [some 0] ++ repWord e [none]
    let A0 := dfa15A d₁ hd1 [] hrest0
    have hA_repN : ∀ r p (s : Fin d₁), A0.evalFrom? (some (p, s)) (repWord r [none]) =
        some ((if r % 2 = 1 then !p else p), s) := fun r => by
      induction r with | zero => intro _ _; rfl | succ r ihr =>
        intro p s; rw [← repWord_succ_right, PartialDFA.evalFrom?_append, ihr]
        erw [PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil]; simp only [A0, dfa15A]
        cases p <;> by_cases hr : r % 2 = 1 <;> simp [hr, show (r + 1) % 2 = 1 ↔ r % 2 ≠ 1 by omega] <;> rfl
    have hblks_A : ∀ k ≤ d₁ - 1, A0.evalFrom? (some (false, ⟨d₁ - 1, by omega⟩)) (repWord k blk) =
        some (false, ⟨d₁ - 1 - k, by omega⟩) := fun k => by
      induction k with | zero => intro _; rfl | succ k ihk =>
        intro hk; rw [← repWord_succ_right, PartialDFA.evalFrom?_append, ihk (by omega)]
        dsimp only [blk]; erw [PartialDFA.evalFrom?_append, hA_repN, PartialDFA.evalFrom?_cons,
          PartialDFA.evalFrom?_nil]
        simp only [heo, ↓reduceIte, Bool.not_false, A0, dfa15A, show 0 < d₁ - 1 - k by omega, ↓reduceDIte]; rfl
    have hwL_B : (dfa15B 1 e).eval? wLast = some ⟨e, by omega⟩ := by
      rw [PartialDFA.eval?, show (dfa15B 1 e).start = ⟨0, Nat.succ_pos e⟩ from rfl]
      simp only [wLast, u, blk, PartialDFA.evalFrom?_append, dfa15B_eval_block, dfa15B_eval_repNone (le_refl e)]
      rw [PartialDFA.evalFrom?_cons, show (dfa15B 1 e).step ⟨e, by omega⟩ (some 0) =
        some ⟨0, Nat.succ_pos e⟩ by simp [dfa15B], PartialDFA.evalFrom?_nil, dfa15B_eval_repNone (le_refl e)]
    refine ⟨by simp, ⟨[], by simp [List.range_succ_eq_map], ⟨(false, ⟨d₁ - 1, by omega⟩), rfl, rfl⟩⟩, by simp, hwL_B,
      isTowerWith_of_parity (fun v ⟨hA, hB⟩ => by
        have := (dfa15A_base_props hd1 v hA).2; have := dfa15B_accepts_trailingNone v hB; omega)
      (fun i hi => by
        simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi
        by_cases hil : i + 1 < d₁ * (e + 1) + 1
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_map, List.getElem_range]; exact (isPrefix_take_le (Nat.le_succ i)).sublist
        · obtain rfl : i = d₁ * (e + 1) := by omega
          have hmul : d₁ * (e + 1) = (d₁ - 1) * (e + 1) + (e + 1) := by
            cases d₁ with | zero => omega | succ _ => simp [Nat.succ_mul]
          rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero,
            List.getElem_map, List.getElem_range]
          rw [List.take_of_length_le (le_of_eq (by simp [repWord_length, hmul]))]; simp only [List.append_assoc]
          refine .append_left (.append_left ?_ _) _
          rw [← show repWord (e - 1 + 1) [none] = repWord e [none] by rw [Nat.sub_add_cancel he1],
            repWord, List.singleton_append]
          exact .cons _ (.cons_cons _ (List.nil_sublist _)))
      (fun i hi => by
        simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi
        by_cases hil : i < d₁ * (e + 1) + 1
        · rw [List.getElem_append_left (by simp; omega)]; simp only [List.getElem_map, List.getElem_range]
          obtain ⟨k, r, hk, _, _, _, htk⟩ :=
            tower15_base_take_eval heo (d₁ - 1) i (by rw [Nat.sub_add_cancel (by omega)]; omega)
          rw [show u ++ [none] = repWord (d₁ - 1) blk ++ repWord (e + 1) [none] by
            simp [u, ← repWord_succ_right, List.append_assoc], htk]
          refine ⟨fun _ => ⟨(false, ⟨d₁ - 1 - k, by omega⟩), ?_, rfl⟩,
            fun _ => ⟨⟨r, by omega⟩, ?_, by simp [dfa15B, show r % 2 = 1 by omega]⟩⟩
          · erw [PartialDFA.eval?, show A0.start = (false, ⟨d₁ - 1, by omega⟩) from rfl,
              PartialDFA.evalFrom?_append, hblks_A k hk, hA_repN]
            simp [show r % 2 ≠ 1 by omega]; rfl
          · rw [PartialDFA.eval?, show (dfa15B ([].length + 1) e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
              PartialDFA.evalFrom?_append, dfa15B_eval_block, dfa15B_eval_repNone (by omega : r ≤ e)]
        · obtain rfl : i = d₁ * (e + 1) + 1 := by omega
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero]
          have : (d₁ * (e + 1) + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod, show (e + 1) % 2 = 0 by omega]; simp
          exact ⟨fun h => absurd h (by omega), fun _ => ⟨⟨e, by omega⟩, hwL_B, by simpa [dfa15B] using heo⟩⟩)⟩
  | d :: rest, hrest => by
    have hd : 2 ≤ d := hrest d List.mem_cons_self; have hrest' := fun d' hd' => hrest d' (List.mem_cons_of_mem _ hd')
    obtain ⟨hne', ⟨w0', hhead', hw0A'⟩, hlast', hwLB', htow'⟩ := tower15_eval_props hd1 he1 heo rest hrest'
    dsimp only [tower15Pair]; set wL := (tower15Pair d₁ e rest).1; set ws' := (tower15Pair d₁ e rest).2
    let A := dfa15A d₁ hd1 (d :: rest) hrest; let sub := dfa15A d₁ hd1 rest hrest'
    let B := dfa15B (rest.length + 2) e; let a1 : Sym15 (rest.length + 2) := some ⟨0, Nat.zero_lt_succ _⟩
    let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
    let blk1m : List (Sym15 (rest.length + 2)) := [a1, am, a1]
    let um := fun j => repWord j blk1m ++ repWord (d - j) [am] ++ repWord j (wL.map sym15Embed ++ [am])
    have hA_top1 : A.evalFrom? (some (.inr (.inl ⟨d - 1, by omega⟩))) blk1m = some (.inr (.inl ⟨d - 1, by omega⟩)) := by
      dsimp only [blk1m]; erw [PartialDFA.evalFrom?_cons, show A.step (.inr (.inl ⟨d - 1, by omega⟩)) a1 =
        some (.inr (.inr ())) by simp [A, dfa15A, a1], PartialDFA.evalFrom?_cons, show A.step (.inr (.inr ())) am =
        some (.inr (.inr ())) by simp [A, dfa15A, am], PartialDFA.evalFrom?_cons, show A.step (.inr (.inr ())) a1 =
        some (.inr (.inl ⟨d - 1, by omega⟩)) by simp [A, dfa15A, a1], PartialDFA.evalFrom?_nil]
    have hA_top : ∀ k, A.evalFrom? (some (.inr (.inl ⟨d - 1, by omega⟩))) (repWord k blk1m) =
        some (.inr (.inl ⟨d - 1, by omega⟩)) := fun k => by
      induction k with | zero => rfl | succ _ ihk => rw [repWord, PartialDFA.evalFrom?_append, hA_top1, ihk]
    have hA_down : ∀ t k (hk : k < d), t ≤ k + 1 → A.evalFrom? (some (.inr (.inl ⟨k, hk⟩))) (repWord t [am]) =
        if t = k + 1 then some (.inl sub.start) else some (.inr (.inl ⟨k - t, by omega⟩)) := fun t => by
      induction t with | zero => intro _ _ _; rfl | succ t iht =>
        intro k hk ht; rw [repWord, List.singleton_append]; erw [PartialDFA.evalFrom?_cons]
        rw [show A.step (.inr (.inl ⟨k, hk⟩)) am = if hk0 : k = 0 then some (.inl sub.start) else
          some (.inr (.inl ⟨k - 1, by omega⟩)) by simp [A, dfa15A, am, sub]]
        by_cases hk0 : k = 0
        · cases t <;> [simp [hk0, repWord]; omega]
        · simp only [hk0, ↓reduceDIte]; rw [iht (k - 1) (by omega) (by omega)]
          split_ifs <;> first | omega | rfl | simp [Nat.sub_sub, Nat.add_comm]
    have hA_loop : ∀ (k : ℕ) (hk : k < d - 1) (w : List (Sym15 (rest.length + 1))),
        A.evalFrom? (some (.inr (.inl ⟨k, by omega⟩))) (w.map sym15Embed) =
          some (.inr (.inl ⟨k, by omega⟩)) := fun k hk w => by
      induction w with | nil => rfl | cons x _ ihw =>
        have hst : A.step (.inr (.inl ⟨k, by omega⟩)) (sym15Embed x) = some (.inr (.inl ⟨k, by omega⟩)) := by
          cases x with
          | none => simp [A, dfa15A, sym15Embed, hk]
          | some i => simp [A, dfa15A, sym15Embed, hk, show i.1 ≠ rest.length + 1 by omega]
        rw [List.map_cons]; erw [PartialDFA.evalFrom?_cons, hst]; exact ihw
    have hA_wL_tail : ∀ (j : ℕ) (hj : j < d - 1),
        A.evalFrom? (some (.inr (.inl ⟨j, by omega⟩))) (repWord (j + 1) (wL.map sym15Embed ++ [am])) =
          some (.inl sub.start) := fun j => by
      induction j with
      | zero => intro _; simp only [repWord, List.append_nil, PartialDFA.evalFrom?_append, hA_loop 0 (by omega)]
                erw [PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil]; simp [A, dfa15A, am, sub]
      | succ j ihj =>
        intro hj; rw [repWord, PartialDFA.evalFrom?_append, PartialDFA.evalFrom?_append, hA_loop (j + 1) (by omega)]
        erw [PartialDFA.evalFrom?_cons, show A.step (.inr (.inl ⟨j + 1, by omega⟩)) am =
          some (.inr (.inl ⟨j, by omega⟩)) by simp [A, dfa15A, am], PartialDFA.evalFrom?_nil]; exact ihj (by omega)
    have hA_um : ∀ j < d, A.eval? (um j) = some (.inl sub.start) := fun j hj => by
      rw [PartialDFA.eval?, show A.start = .inr (.inl ⟨d - 1, by omega⟩) from rfl]
      simp only [um, PartialDFA.evalFrom?_append, hA_top, hA_down (d - j) (d - 1) (by omega) (by omega)]
      cases j with
      | zero => simp only [show d - 0 = d - 1 + 1 by omega, ↓reduceIte, repWord, PartialDFA.evalFrom?_nil]
      | succ j => simp only [show d - (j + 1) ≠ d - 1 + 1 by omega, ↓reduceIte]
                  rw [show (⟨d - 1 - (d - (j + 1)), by omega⟩ : Fin d) = ⟨j, by omega⟩ from
                    Fin.ext (show d - 1 - (d - (j + 1)) = j by omega)]; exact hA_wL_tail j (by omega)
    have hB_um : ∀ j, B.eval? (um j) = some ⟨0, Nat.succ_pos e⟩ := fun j => by
      let B0 : Fin (e + 1) := ⟨0, Nat.succ_pos e⟩; have hc := @dfa15B_zero_rep_cycle (rest.length + 2) e
      rw [PartialDFA.eval?, show B.start = B0 from rfl]; dsimp only [um]
      rw [PartialDFA.evalFrom?_append, PartialDFA.evalFrom?_append,
        hc blk1m (dfa15B_zero_eval_allSome _ fun x hx => by
          simp [blk1m] at hx; rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩) j,
        hc [am] (dfa15B_zero_eval_allSome _ fun x hx => by simp at hx; exact ⟨_, hx⟩) (d - j),
        hc _ (by rw [PartialDFA.evalFrom?_append, dfa15B_eval_embed B0 wL,
          show (dfa15B (rest.length + 1) e).evalFrom? (some B0) wL = (dfa15B (rest.length + 1) e).eval? wL from rfl,
          hwLB', PartialDFA.evalFrom?_cons, PartialDFA.evalFrom?_nil]; simp [dfa15B, am]) j]
    have hsubA : ∀ j < d, ∀ w, sub.accepts w → A.accepts (um j ++ w.map sym15Embed) := fun j hj w ⟨q, hq, ha⟩ =>
      ⟨.inl q, by erw [PartialDFA.eval?, PartialDFA.evalFrom?_append, ← PartialDFA.eval?, hA_um j hj,
        dfa15A_eval_inl hd1 hrest]; exact congrArg (Option.map Sum.inl) hq, by simpa [A, dfa15A, sub] using ha⟩
    have hsubB : ∀ j w, (dfa15B (rest.length + 1) e).accepts w → B.accepts (um j ++ w.map sym15Embed) :=
      fun j w ⟨q, hq, ha⟩ => ⟨q, by rw [PartialDFA.eval?, PartialDFA.evalFrom?_append, ← PartialDFA.eval?,
        hB_um j, dfa15B_eval_embed]; exact hq, ha⟩
    have hdisj : ∀ v, ¬ (A.accepts v ∧ B.accepts v) := fun v ⟨hA, hB⟩ => by
      have := accepts15OrPrime_trailingNone d₁ hd1 (d :: rest) hrest v (.inl hA)
      have := dfa15B_accepts_trailingNone v hB; omega
    have hws_even : ws'.length % 2 = 0 := by
      rw [show ws'.length = ((e + 1) * d₁ + 2) * natProd rest from tower15Pair_len d₁ e rest,
        Nat.mul_mod, Nat.add_mod, Nat.mul_mod (e + 1), show (e + 1) % 2 = 0 by omega]; simp
    let f : ℕ → List (List (Sym15 (rest.length + 2))) := fun j => ws'.map fun w => um j ++ w.map sym15Embed
    have hfne : ∀ j < d, f j ≠ [] := fun _ _ => by simpa [f] using hne'
    have hf_head : ∀ j (hj : j < d), (f j).head (hfne j hj) = um j ++ w0'.map sym15Embed := fun j hj =>
      Option.some.inj ((ne_nil_head? _).symm.trans (by rw [List.head?_map, hhead']; rfl))
    have hf_last : ∀ j (hj : j < d), (f j).getLast (hfne j hj) = um j ++ wL.map sym15Embed := fun j hj =>
      Option.some.inj ((ne_nil_getLast? _).symm.trans (by rw [List.getLast?_map, hlast']; rfl))
    have hcross : ∀ j (hj : j + 1 < d), (f j).getLast (hfne j (Nat.lt_of_succ_lt hj)) <+
        (f (j + 1)).head (hfne (j + 1) hj) := fun j hj => by
      rw [hf_last j (Nat.lt_of_succ_lt hj), hf_head (j + 1) hj]; dsimp only [um]
      rw [show d - j = (d - (j + 1)) + 1 by omega, repWord, List.singleton_append]
      have h2 := (show repWord j blk1m ++ [am] <+ repWord (j + 1) blk1m by
        rw [← repWord_succ_right]; exact .append_left (by simp [blk1m]) _).append
        ((List.Sublist.refl (repWord (d - (j + 1)) [am])).append (show repWord j (wL.map sym15Embed ++ [am]) ++
            wL.map sym15Embed <+ repWord (j + 1) (wL.map sym15Embed ++ [am]) ++ w0'.map sym15Embed by
            rw [← repWord_succ_right, List.append_assoc]
            exact .append_left ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)) _))
      simp only [List.append_assoc] at h2 ⊢; exact h2
    obtain ⟨hne_out, hh_out, hl_out, _, htow_out⟩ := isTowerWith_flatMap_range hdisj d f hfne
      (fun _ _ => by simp [f, hws_even]) (fun j hj => by rw [hf_head j hj]; exact hsubA j hj w0' hw0A')
      (fun j hj => by rw [hf_last j hj]; exact hsubB j _ ⟨⟨e, by omega⟩, hwLB', by simpa [dfa15B] using heo⟩)
      hcross (fun j hj => isTowerWith_map_of_disj (fun w => um j ++ w.map sym15Embed)
        (fun {u v} h => .append_left (h.map _) _) (fun {u} h => hsubA j hj u h)
        (fun {u} h => hsubB j u h) hdisj htow') d (le_refl d) (by omega)
    refine ⟨hne_out, ⟨um 0 ++ w0'.map sym15Embed, by rw [ne_nil_head? hne_out, hh_out, hf_head 0 (by omega)],
        hsubA 0 (by omega) w0' hw0A'⟩, by rw [ne_nil_getLast? hne_out, hl_out, hf_last (d - 1) (by omega)],
      ?_, htow_out⟩
    erw [PartialDFA.eval?, PartialDFA.evalFrom?_append, ← PartialDFA.eval?, hB_um (d - 1), dfa15B_eval_embed]
    exact hwLB'
private theorem dropWhile_sublist {α : Type*} (p : α → Bool) :
    ∀ {u v : List α}, u <+ v → u.dropWhile p <+ v.dropWhile p
  | _, _, .slnil => .slnil
  | _, _, .cons a h => by
      have hdrop : ∀ w : List α, w.dropWhile p <+ w := fun w => by induction w with
        | nil => exact .slnil | cons x _ ihw =>
          rw [List.dropWhile_cons]
          cases p x <;> [exact .cons_cons x (.refl _); exact ihw.trans (List.sublist_cons_self _ _)]
      rw [List.dropWhile_cons]; cases p a with
      | true => exact dropWhile_sublist p h
      | false => exact (dropWhile_sublist p h).trans ((hdrop _).trans (List.sublist_cons_self _ _))
  | _, _, .cons_cons a h => by
      rw [List.dropWhile_cons, List.dropWhile_cons]; cases p a <;> [exact .cons_cons a h; exact dropWhile_sublist p h]
private theorem dropWhile_eq_cons_not {α : Type*} (p : α → Bool) :
    ∀ {w : List α} {c : α} {s : List α}, w.dropWhile p = c :: s → p c = false
  | [], _, _, h => by simp at h
  | x :: _, _, _, h => by
      dsimp only [List.dropWhile] at h
      cases hx : p x <;> simp [hx] at h <;> [exact h.1 ▸ hx; exact dropWhile_eq_cons_not p h]
private theorem takeWhile_mem_pos {α : Type*} (p : α → Bool) : ∀ (w : List α) x, x ∈ w.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: ys, x, h => by
      dsimp only [List.takeWhile] at h; cases hy : p y <;> simp [hy] at h
      exact h.elim (fun he => he ▸ hy) (takeWhile_mem_pos p ys x)
private theorem dfa15A_step_count_am {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ}
    (hrest : ∀ x ∈ d :: rest, 2 ≤ x) : ∀ (u : List (Sym15 (rest.length + 2))) (j : Fin d) (q : State15A d₁ rest),
    j.1 < d - 1 → (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr (.inl j))) u = some (.inl q) →
    u.count (some ⟨rest.length + 1, Nat.lt_succ_self _⟩) ≤ j.1 + 1 := by
  let A := dfa15A d₁ hd1 (d :: rest) hrest; let am : Sym15 _ := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
  intro u; induction u with | nil => intro _ _ _ h; rw [PartialDFA.evalFrom?_nil] at h; cases h | cons x u ih =>
  intro j q hj h; erw [PartialDFA.evalFrom?_cons] at h; cases hst : A.step (.inr (.inl j)) x with
  | none => rw [hst, PartialDFA.evalFrom?_none] at h; cases h | some nx =>
    rw [hst] at h; by_cases hx : x = am
    · subst hx; rw [List.count_cons_self]; by_cases hj0 : j.1 = 0
      · obtain rfl : nx = .inl (dfa15A d₁ hd1 rest fun x hx => hrest x (List.mem_cons_of_mem _ hx)).start := by
          simp only [A, dfa15A, am, ↓reduceDIte, hj0] at hst; cases hst; rfl
        have hu0 : u.count am = 0 := by
          convert List.count_eq_zero.mpr (fun hm => dfa15A_inl_no_am hd1 hrest _ u q h am hm rfl)
        dsimp only [am] at hu0; omega
      · obtain rfl : nx = .inr (.inl ⟨j.1 - 1, by omega⟩) := by
          simp only [A, dfa15A, am, ↓reduceDIte, hj0] at hst; cases hst; rfl
        have hih := ih ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ q (by dsimp; omega) h
        dsimp only at hih; omega
    · obtain rfl : nx = .inr (.inl j) := by cases x with
        | none => simp [A, dfa15A, hj] at hst; cases hst; rfl
        | some i =>
          simp [A, dfa15A, show i.1 ≠ rest.length + 1 from fun hi => hx (congrArg some (Fin.ext hi)),
            hj] at hst; cases hst; rfl
      rw [List.count_cons_of_ne hx]; exact ih j q hj h
private theorem dfa15A_after_not1m_count {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ}
    (hrest : ∀ x ∈ d :: rest, 2 ≤ x) (w : List (Sym15 (rest.length + 2)))
    (hacc : accepts15OrPrime d₁ hd1 (d :: rest) hrest w) :
    let a1 : Sym15 (rest.length + 2) := some ⟨0, Nat.zero_lt_succ _⟩
    let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
    (w.dropWhile (fun x => decide (x = a1 ∨ x = am))).count am ≤ d - 1 := by
  dsimp only; let A := dfa15A d₁ hd1 (d :: rest) hrest; let a1 : Sym15 (rest.length + 2) := some ⟨0, Nat.zero_lt_succ _⟩
  let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
  let p := fun x : Sym15 (rest.length + 2) => decide (x = a1 ∨ x = am); have hd : 2 ≤ d := hrest d List.mem_cons_self
  obtain ⟨st0, q, _, hev, _⟩ := accepts15OrPrime_dest hacc
  rw [← List.takeWhile_append_dropWhile (p := p) (l := w), PartialDFA.evalFrom?_append] at hev
  cases hpre : A.evalFrom? (some (.inr st0)) (w.takeWhile p) with
  | none => rw [hpre, PartialDFA.evalFrom?_none] at hev; cases hev | some qm =>
    rw [hpre] at hev; cases hdw : w.dropWhile p with | nil => simp | cons c s' =>
    have hnc := dropWhile_eq_cons_not p hdw
    have hdead : ∀ (st : Fin d ⊕ Unit), (∀ j : Fin d, st = .inl j → ¬ j.1 < d - 1) →
        A.step (.inr st) c = none := fun st hst => by
      cases c with
      | none => cases st with | inr _ => rfl | inl j => simp [A, dfa15A, hst j rfl]
      | some i =>
        have h1 : i ≠ 0 := fun hi => by simp [p, a1, Fin.ext_iff, congrArg Fin.val hi] at hnc
        have hm : i.1 ≠ rest.length + 1 := fun hi => by
          simp [p, show some i = am from congrArg some (Fin.ext hi)] at hnc
        cases st with | inr _ => simp [A, dfa15A, h1, hm] | inl j => simp [A, dfa15A, h1, hm, hst j rfl]
    cases qm with
    | inl q₀ =>
      have hc0 : (c :: s').count am = 0 := by
        convert List.count_eq_zero.mpr (fun hm => dfa15A_inl_no_am hd1 hrest q₀ (c :: s') q (hdw ▸ hev) am hm rfl)
      change (c :: s').count am ≤ d - 1; rw [hc0]; exact Nat.zero_le _
    | inr st' => cases st' with
      | inr _ =>
        erw [hdw, PartialDFA.evalFrom?_cons, hdead _ (fun _ h => by cases h),
          PartialDFA.evalFrom?_none] at hev; cases hev
      | inl j =>
        by_cases hj : j.1 < d - 1
        · rw [← hdw]; exact le_trans (dfa15A_step_count_am hd1 hrest (w.dropWhile p) j q hj hev) (by omega)
        · exfalso; erw [hdw, PartialDFA.evalFrom?_cons, hdead _ (fun _ h => by cases h; exact hj),
            PartialDFA.evalFrom?_none] at hev; cases hev
private theorem dfa15A_1m_q_ok {d₁ : ℕ} (hd1 : 2 ≤ d₁) {d : ℕ} {rest : List ℕ} (hrest : ∀ x ∈ d :: rest, 2 ≤ x) :
    ∀ (pre : List (Sym15 (rest.length + 2))) (st : Fin d ⊕ Unit) (q₀ : State15A d₁ rest),
      (∀ x ∈ pre, x = some ⟨0, Nat.zero_lt_succ _⟩ ∨ x = some ⟨rest.length + 1, Nat.lt_succ_self _⟩) →
      (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr st)) pre = some (.inl q₀) →
      ∀ suf : List (Sym15 (rest.length + 1)),
        (∃ qf, (dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))).evalFrom? (some q₀) suf =
            some qf ∧ (dfa15A d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx))).accept qf = true) →
        accepts15OrPrime d₁ hd1 rest (fun x hx => hrest x (List.mem_cons_of_mem _ hx)) suf := by
  intro pre st q₀ hpre hev suf ⟨qf, hsf, ha⟩
  obtain ⟨_, s, rfl, hno, hs⟩ := dfa15A_inr_enter_inl hd1 hrest pre st q₀ hev
  let hrest' := fun x hx => hrest x (List.mem_cons_of_mem _ hx); let sub := dfa15A d₁ hd1 rest hrest'
  have hs_a1 : ∀ x ∈ sym15Proj s, x = some ⟨0, Nat.zero_lt_succ _⟩ := fun x hx => by
    have hm : sym15Embed x ∈ s := (sym15Embed_map_proj s hno) ▸ List.mem_map.mpr ⟨x, hx, rfl⟩
    rcases hpre _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) with h1 | hm'
    · cases x with | none => simp [sym15Embed] at h1 | some i =>
        exact congrArg some (Fin.ext (by simpa [sym15Embed] using h1))
    · exact absurd hm' (hno _ hm)
  cases rest with
  | nil => cases hxs : sym15Proj s with
    | nil => rw [PartialDFA.eval?, hxs, PartialDFA.evalFrom?_nil] at hs; cases hs; exact ⟨qf, hsf, ha⟩
    | cons x _ =>
      obtain rfl := hs_a1 x (hxs ▸ List.mem_cons_self)
      rw [PartialDFA.eval?, hxs, PartialDFA.evalFrom?_cons] at hs; simp [dfa15A, start15A] at hs
  | cons d' rest'' =>
    have hd' : 2 ≤ d' := hrest' d' List.mem_cons_self
    have hreach : ∀ q xs, (q = sub.start ∨ q = .inr (.inr ())) → (∀ x ∈ xs, x = some ⟨0, Nat.zero_lt_succ _⟩) →
        ∀ q', sub.evalFrom? (some q) xs = some q' → q' = sub.start ∨ q' = .inr (.inr ()) := by
      intro q xs hq hxs; induction xs generalizing q with
      | nil => intro q' h; rw [PartialDFA.evalFrom?_nil] at h; cases h; exact hq
      | cons x xs ihx =>
        intro q' h; rw [PartialDFA.evalFrom?_cons] at h; obtain rfl := hxs x List.mem_cons_self
        obtain ⟨q₁, hst, hq1⟩ : ∃ q₁, sub.step q (some ⟨0, Nat.zero_lt_succ _⟩) = some q₁ ∧
            (q₁ = sub.start ∨ q₁ = .inr (.inr ())) := by
          rcases hq with rfl | rfl
          · exact ⟨.inr (.inr ()), by simp [sub, dfa15A, start15A], .inr rfl⟩
          · exact ⟨sub.start, by simp [sub, dfa15A, start15A], .inl rfl⟩
        rw [hst] at h; exact ihx q₁ hq1 (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) q' h
    rcases hreach sub.start (sym15Proj s) (.inl rfl) hs_a1 q₀ hs with rfl | rfl
    · exact .inl ⟨qf, hsf, ha⟩
    · exact .inr ⟨qf, hsf, ha⟩
private theorem k15_no_inf_tower (d₁ e : ℕ) (hd1 : 2 ≤ d₁) (he1 : 1 ≤ e) (heo : e % 2 = 1) :
    ∀ (rest : List ℕ) (hrest : ∀ d ∈ rest, 2 ≤ d),
      ¬ HasInfSubseqTower (accepts15OrPrime d₁ hd1 rest hrest) (dfa15B (rest.length + 1) e).accepts
  | [], _, ⟨w, h0, ht⟩ => by
      let A0 := dfa15A d₁ hd1 [] (fun _ h => absurd h (List.not_mem_nil))
      have hdisj : ∀ u, ¬ (A0.accepts u ∧ (dfa15B 1 e).accepts u) := fun u ⟨hA, hB⟩ => by
        have := (dfa15A_base_props hd1 u hA).2; have := dfa15B_accepts_trailingNone u hB; omega
      have hchk : ∀ t, d₁ * (e + 1) ≤ (w t).length →
          (dfa15B 1 e).accepts (w t) → A0.accepts (w (t + 1)) → False := fun t hl ⟨q, hq, _⟩ hA => by
        have := dfa15B_one_len_le (w t) q hq; have := q.isLt
        have := Nat.mul_le_mul_right (e + 1) (le_trans ((ht t).1.count_le _) (dfa15A_base_props hd1 (w (t + 1)) hA).1)
        have : d₁ * (e + 1) = (d₁ - 1) * (e + 1) + (e + 1) := by
          cases d₁ with | zero => omega | succ _ => simp [Nat.succ_mul]
        omega
      have hstrict := (inf_tower_strict_len hdisj h0 ht).2
      rcases tower_even_or_odd_from h0 ht (d₁ * (e + 1)) with ⟨_, hB⟩ | ⟨hB, hA⟩
      · exact hchk _ (by have := hstrict (d₁ * (e + 1) + 1); omega) hB ((ht _).2.2 hB)
      · exact hchk _ (hstrict _) hB hA
  | d :: rest, hrest, hinf => by
      have hrest' := fun d' hd' => hrest d' (List.mem_cons_of_mem _ hd')
      obtain ⟨u, v, huv, hu, hv⟩ := inf_tower_pair_of_hasInf hinf
      let Bs := dfa15B (rest.length + 1) e; let a1 : Sym15 (rest.length + 2) := some ⟨0, Nat.zero_lt_succ _⟩
      let am : Sym15 (rest.length + 2) := some ⟨rest.length + 1, Nat.lt_succ_self _⟩
      let p : Sym15 (rest.length + 2) → Bool := fun x => decide (x = a1 ∨ x = am)
      obtain ⟨t₀, ht0⟩ := monotone_bounded_eventually_const
        (fun t => (dropWhile_sublist p ((huv t).2.trans (huv (t + 1)).1)).count_le am)
        (fun t => le_trans ((dropWhile_sublist p (huv t).2).count_le am)
          (dfa15A_after_not1m_count hd1 hrest (u (t + 1)) (hu (t + 1))))
      let c0 := ((v t₀).dropWhile p).count am
      have hdisj' : ∀ w', ¬ (accepts15OrPrime d₁ hd1 rest hrest' w' ∧ Bs.accepts w') := fun w' ⟨ha, hb⟩ => by
        have := accepts15OrPrime_trailingNone d₁ hd1 rest hrest' w' ha; have := dfa15B_accepts_trailingNone w' hb; omega
      have hno_of_cnt : ∀ {l : List (Sym15 (rest.length + 2))}, l.count am = 0 → ∀ x ∈ l, x ≠ am :=
        fun hc x hx hxa => absurd (List.count_pos_iff.mpr (hxa ▸ hx)) (by omega)
      let su₀ : ℕ → List (Sym15 (rest.length + 2)) := fun k => (u (t₀ + 1 + k)).dropWhile p
      let sv₀ : ℕ → List (Sym15 (rest.length + 2)) := fun k => (v (t₀ + 1 + k)).dropWhile p
      have hsu_sub : ∀ k, su₀ k <+ sv₀ k := fun k => dropWhile_sublist p (huv _).1
      have hsv_sub : ∀ k, sv₀ k <+ su₀ (k + 1) := fun k => dropWhile_sublist p (huv _).2
      have hsu_cnt : ∀ k, (su₀ k).count am = c0 := fun k => by
        have h1 := (dropWhile_sublist p (huv (t₀ + k)).2).count_le am
        have h2 := (dropWhile_sublist p (huv (t₀ + k + 1)).1).count_le am
        have := ht0 (t₀ + k) (by omega); have := ht0 (t₀ + k + 1) (by omega)
        dsimp only [su₀, c0]; rw [show t₀ + 1 + k = t₀ + k + 1 by omega]; omega
      have hsv_cnt : ∀ k, (sv₀ k).count am = c0 := fun k => ht0 _ (by omega)
      have hpair : ∃ su sv : ℕ → List (Sym15 (rest.length + 2)),
          (∀ k, accepts15OrPrime d₁ hd1 rest hrest' (sym15Proj (su k))) ∧
          (∀ k, Bs.accepts (sym15Proj (sv k))) ∧ (∀ k, su k <+ sv k ∧ sv k <+ su (k + 1)) := by
        by_cases hc : 0 < c0
        · have hsp : ∀ w : List (Sym15 (rest.length + 2)), w.count am = c0 →
              ∃ pi si, w = pi ++ am :: si ∧ si.count am = 0 := fun w hw => by
            obtain ⟨pi, si, heq, hcnt⟩ := exists_last_occ_decomp (by convert (hw.symm ▸ hc))
            exact ⟨pi, si, heq, by convert hcnt⟩
          let sOf := fun w hw => (hsp w hw).choose_spec.choose
          let hsOf := fun w hw => (hsp w hw).choose_spec.choose_spec
          have hsl : ∀ {w₁ w₂} (hw₁ : w₁.count am = c0) (hw₂ : w₂.count am = c0), w₁ <+ w₂ →
              sOf w₁ hw₁ <+ sOf w₂ hw₂ := fun hw₁ hw₂ hs1 => by
            have hcc := hw₁.trans hw₂.symm; rw [(hsOf _ hw₁).1, (hsOf _ hw₂).1] at hs1 hcc
            exact sublist_after_last_eq hs1 (by convert (hsOf _ hw₁).2) (by convert (hsOf _ hw₂).2) (by convert hcc)
          refine ⟨fun k => sOf _ (hsu_cnt k), fun k => sOf _ (hsv_cnt k), fun k => ?_, fun k => ?_,
            fun k => ⟨hsl (hsu_cnt k) (hsv_cnt k) (hsu_sub k), hsl (hsv_cnt k) (hsu_cnt (k + 1)) (hsv_sub k)⟩⟩
          · obtain ⟨st, q, _, hev, ha⟩ := accepts15OrPrime_dest (hu (t₀ + 1 + k))
            rw [← List.takeWhile_append_dropWhile (p := p) (l := u (t₀ + 1 + k)), show (u (t₀ + 1 + k)).dropWhile p =
              su₀ k from rfl, (hsOf _ (hsu_cnt k)).1, ← List.append_assoc] at hev
            exact accepts15A_imp_orPrime rest hrest' _
              ⟨q, dfa15A_after_am_eval hd1 hrest (hno_of_cnt (hsOf _ (hsu_cnt k)).2) hev, ha⟩
          · obtain ⟨q, hqv, ha⟩ := hv (t₀ + 1 + k)
            rw [← List.takeWhile_append_dropWhile (p := p) (l := v (t₀ + 1 + k)), show (v (t₀ + 1 + k)).dropWhile p =
              sv₀ k from rfl, (hsOf _ (hsv_cnt k)).1, ← List.append_assoc] at hqv
            exact ⟨q, dfa15B_after_am_eval (hno_of_cnt (hsOf _ (hsv_cnt k)).2) hqv, ha⟩
        · have hc0 : c0 = 0 := Nat.eq_zero_of_not_pos hc
          refine ⟨su₀, sv₀, fun k => ?_, fun k => ?_, fun k => ⟨hsu_sub k, hsv_sub k⟩⟩
          · have hno := hno_of_cnt ((hsu_cnt k).trans hc0)
            obtain ⟨st, q, _, hev, ha⟩ := accepts15OrPrime_dest (hu (t₀ + 1 + k))
            rw [← List.takeWhile_append_dropWhile (p := p) (l := u (t₀ + 1 + k)), PartialDFA.evalFrom?_append] at hev
            cases hpre : (dfa15A d₁ hd1 (d :: rest) hrest).evalFrom? (some (.inr st))
                ((u (t₀ + 1 + k)).takeWhile p) with
            | none => rw [hpre, PartialDFA.evalFrom?_none] at hev; cases hev
            | some qm =>
              rw [hpre] at hev; cases qm with
              | inr st'' => exfalso; obtain ⟨pre', _, hpe, _⟩ := dfa15A_inr_enter_inl hd1 hrest (su₀ k) st'' q hev
                            have hdw0 := (hsu_cnt k).trans hc0; dsimp only [am] at hdw0; rw [hpe] at hdw0; simp at hdw0
              | inl q₀ =>
                erw [show (u (t₀ + 1 + k)).dropWhile p = su₀ k from rfl, ← sym15Embed_map_proj _ hno,
                  dfa15A_eval_inl hd1 hrest] at hev
                exact dfa15A_1m_q_ok hd1 hrest _ st q₀ (fun x hx => by
                  have ht := takeWhile_mem_pos p _ x hx; simp only [p, decide_eq_true_eq] at ht; exact ht)
                  hpre _ ⟨q, option_map_inl_eq hev, ha⟩
          · have hno := hno_of_cnt ((hsv_cnt k).trans hc0); obtain ⟨q, hqv, ha⟩ := hv (t₀ + 1 + k)
            rw [PartialDFA.eval?, ← List.takeWhile_append_dropWhile (p := p) (l := v (t₀ + 1 + k)),
              PartialDFA.evalFrom?_append] at hqv
            erw [show (dfa15B (rest.length + 2) e).start = ⟨0, Nat.succ_pos e⟩ from rfl,
              dfa15B_zero_eval_allSome _ fun x hx => by
                rcases (by simpa [p] using takeWhile_mem_pos p _ x hx : x = a1 ∨ x = am) with h | h <;> exact ⟨_, h⟩,
              show (v (t₀ + 1 + k)).dropWhile p = sv₀ k from rfl, ← sym15Embed_map_proj _ hno, dfa15B_eval_embed] at hqv
            exact ⟨q, hqv, ha⟩
      obtain ⟨su, sv, hU, hV, hsub⟩ := hpair
      refine k15_no_inf_tower d₁ e hd1 he1 heo rest hrest' (inf_subseq_tower_extract hdisj'
        (fun i => if i % 2 = 0 then sym15Proj (su (i / 2)) else sym15Proj (sv (i / 2)))
        (fun k => by simp [Nat.mul_mod_right, show (2 * k + 1) % 2 = 1 by omega, show 2 * k / 2 = k by omega,
          show (2 * k + 1) / 2 = k by omega]; exact ⟨hU k, (hsub k).1.filterMap _⟩)
        (fun k => by simp [show (2 * k + 1) % 2 = 1 by omega, show (2 * (k + 1)) % 2 = 0 by omega,
          show (2 * k + 1) / 2 = k by omega, show (2 * (k + 1)) / 2 = k + 1 by omega]
                     exact ⟨hV k, (hsub k).2.filterMap _⟩))

/-- **Holub–Masopust–Thomazo (2019), Theorem 15 (Repaired `[E4]`):**
For `m = rest.length + 1`, `d₁ ≥ 2`, `∀ d ∈ rest, 2 ≤ d`, and odd `e ≥ 1`, fixed-alphabet partial DFAs
`dfa15A d₁ hd1 rest hrest` (`2d₁ + ∑(d_i + 1)` states) and `dfa15B (rest.length + 1) e` (`e + 1` states) over `m + 1`
letters admit a subsequence tower of height `((e + 1) * d₁ + 2) * ∏ d_i` and no infinite subsequence tower. -/
theorem holubMT19_theorem15 {d₁ e : ℕ} (hd1 : 2 ≤ d₁) (he1 : 1 ≤ e) (heo : e % 2 = 1)
    (rest : List ℕ) (hrest : ∀ d ∈ rest, 2 ≤ d) :
    Fintype.card (State15A d₁ rest) = 2 * d₁ + natSum rest + rest.length ∧
    Fintype.card (Fin (e + 1)) = e + 1 ∧ Fintype.card (Sym15 (rest.length + 1)) = rest.length + 2 ∧
    (∃ ws : List (List (Sym15 (rest.length + 1))),
      IsSubseqTower (dfa15A d₁ hd1 rest hrest).accepts (dfa15B (rest.length + 1) e).accepts ws ∧
      ws.length = ((e + 1) * d₁ + 2) * natProd rest) ∧
    ¬ HasInfSubseqTower (dfa15A d₁ hd1 rest hrest).accepts (dfa15B (rest.length + 1) e).accepts := by
  refine ⟨state15A_card d₁ rest, Fintype.card_fin _, sym15_card _,
    ⟨(tower15Pair d₁ e rest).2, (tower15_eval_props hd1 he1 heo rest hrest).2.2.2.2, tower15Pair_len d₁ e rest⟩,
    fun hinf => k15_no_inf_tower d₁ e hd1 he1 heo rest hrest ?_⟩
  cases rest with | nil => exact hinf | cons _ _ =>
    exact hasInfTowerWith_map_of_disj id (fun h => h) .inl (fun h => h) (fun w ⟨ha, hb⟩ => by
      have := accepts15OrPrime_trailingNone d₁ hd1 _ hrest w ha; have := dfa15B_accepts_trailingNone w hb; omega) hinf

/-- **Holub–Masopust–Thomazo (2019), Corollary 16 (`Ω(n^k)` Fixed-Alphabet DFAs):**
For constant alphabet size `k ≥ 2` and `n ≥ 4 * k`, total `RS59DFA`s with at most `n` states over `k` letters admit a
subsequence tower of height at least `n ^ k / (4 * k) ^ k` (`n ^ k ≤ (4 * k) ^ k * ws.length`) and no infinite tower. -/
theorem holubMT19_corollary16 {k n : ℕ} (hk : 2 ≤ k) (hn : 4 * k ≤ n) :
    ∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
      (A : RS59DFA Q₀ α) (B : RS59DFA Q₁ α) (ws : List (List α)),
      Fintype.card Q₀ ≤ n ∧ Fintype.card Q₁ ≤ n ∧ Fintype.card α = k ∧
      IsSubseqTower A.accepts B.accepts ws ∧ n ^ k ≤ (4 * k) ^ k * ws.length ∧
      ¬ HasInfSubseqTower A.accepts B.accepts := by
  let d := n / (2 * k); let rest := List.replicate (k - 2) d
  have hd2 : 2 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => (List.mem_replicate.mp hx).2 ▸ hd2
  let e := if (n - 2) % 2 = 1 then n - 2 else n - 3
  have he_p : 1 ≤ e ∧ e % 2 = 1 ∧ e + 2 ≤ n ∧ n ≤ 2 * (e + 1) := by dsimp only [e]; split_ifs <;> omega
  have hd_lb : n ≤ 4 * k * d := by
    have := Nat.div_add_mod n (2 * k); have := Nat.mod_lt n (by omega : 0 < 2 * k)
    have : 2 * k ≤ 2 * k * d := Nat.le_mul_of_pos_right _ (by omega); dsimp only [d] at *; nlinarith
  obtain ⟨hc0, hc1, hca, ⟨ws, htow, hlen⟩, hno⟩ := holubMT19_theorem15 hd2 he_p.1 he_p.2.1 rest hrest
  let A := (dfa15A d hd2 rest hrest).toTotalRS59DFA; let B := (dfa15B (rest.length + 1) e).toTotalRS59DFA
  have hrep : natSum rest = (k - 2) * d ∧ natProd rest = d ^ (k - 2) := by
    dsimp only [rest]; induction (k - 2) with | zero => simp [natSum, natProd] | succ _ ihm =>
      simp only [List.replicate_succ, natSum, natProd, ihm.1, ihm.2, Nat.pow_succ]; exact ⟨by ring, by ring⟩
  have htow' := isTowerWith_map_of_disj id (fun h => h) (fun {u} => (PartialDFA.toTotalRS59DFA_accepts _ u).mpr)
    (fun {u} => (PartialDFA.toTotalRS59DFA_accepts _ u).mpr) (fun u ⟨h0, h1⟩ => by
      rw [PartialDFA.toTotalRS59DFA_accepts] at h0 h1
      have := accepts15OrPrime_trailingNone d hd2 rest hrest u
        (match rest, hrest, u, h0 with | [], _, _, h => h | _ :: _, _, _, h => .inl h)
      have := dfa15B_accepts_trailingNone u h1; omega) htow
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, A, B, ws, ?_, ?_,
    (by simp [rest]; omega : rest.length + 2 = k) ▸ hca, by simpa using htow', ?_, ?_⟩
  · have hkd : 2 * k * d ≤ n := Nat.mul_div_le n (2 * k)
    have hkm : k - 1 ≤ k * d := le_trans (Nat.sub_le k 1) (Nat.le_mul_of_pos_right k (by omega))
    rw [Fintype.card_option, hc0, hrep.1, show rest.length = k - 2 by simp [rest]]
    nlinarith [show (k - 2) + 2 = k by omega, show (k - 2) + 1 = k - 1 by omega]
  · rw [Fintype.card_option, hc1]; exact he_p.2.2.1
  · have hpow_le : (e + 1) * d ^ (k - 1) ≤ ws.length := by
      rw [hlen, hrep.2, show k - 1 = (k - 2) + 1 by omega, Nat.pow_succ]; nlinarith
    have hpow : ∀ a : ℕ, a ^ k = a * a ^ (k - 1) := fun a => by
      cases k with | zero => omega | succ _ => simp [Nat.pow_succ, Nat.mul_comm]
    calc n ^ k = n * n ^ (k - 1) := hpow n
      _ ≤ 2 * (e + 1) * (4 * k * d) ^ (k - 1) := Nat.mul_le_mul he_p.2.2.2 (Nat.pow_le_pow_left hd_lb _)
      _ = 2 * (4 * k) ^ (k - 1) * ((e + 1) * d ^ (k - 1)) := by rw [Nat.mul_pow]; ring
      _ ≤ (4 * k) ^ k * ((e + 1) * d ^ (k - 1)) := by
        rw [hpow (4 * k)]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ (4 * k) ^ k * ws.length := Nat.mul_le_mul_left _ hpow_le
  · exact fun hinf => hno (hasInfTowerWith_map_of_disj id (fun h => h)
      (fun {u} => (PartialDFA.toTotalRS59DFA_accepts _ u).mp) (fun {u} => (PartialDFA.toTotalRS59DFA_accepts _ u).mp)
      (disjoint_of_not_hasInfTower List.Sublist.refl hno) hinf)

/-! ## Section 3: Repaired NFA Prefix Towers (`Theorem 9 [E2]`, Counterexample, `Corollaries 10–11`) -/
/-- State space of the Theorem 9 NFA `nfa9A`: `(0, 0)` and `{(k+1, j)}` of size `natSum ds + 1`. -/
inductive A9State (ds : List ℕ) : Type
  | pair0 | step (i : Fin ds.length) (j : Fin ds[i]) deriving DecidableEq, Repr
/-- Explicit equivalence establishing `Fintype.card (A9State ds) = natSum ds + 1`. -/
def a9StateEquiv (ds : List ℕ) : A9State ds ≃ Unit ⊕ ((i : Fin ds.length) × Fin ds[i]) where
  toFun | .pair0 => Sum.inl () | .step i j => Sum.inr ⟨i, j⟩
  invFun | Sum.inl () => .pair0 | Sum.inr ⟨i, j⟩ => .step i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨_, _⟩ <;> rfl
instance instFintypeA9State (ds : List ℕ) : Fintype (A9State ds) := Fintype.ofEquiv _ (a9StateEquiv ds).symm
/-- State count of `A9State ds` is `natSum ds + 1`. -/
@[simp] theorem card_a9State (ds : List ℕ) : Fintype.card (A9State ds) = natSum ds + 1 := by
  rw [Fintype.card_congr (a9StateEquiv ds), Fintype.card_sum, card_sigma_fin]; simp; omega
/-- State space of the Theorem 9 NFA `nfa9B`: `{(0, 0), (0, 1)}` and `{(k+1, j)}` (`natSum es + 2`). -/
inductive B9State (es : List ℕ) : Type
  | zero (acc : Bool) | step (i : Fin es.length) (j : Fin es[i]) deriving DecidableEq, Repr
/-- Explicit equivalence establishing `Fintype.card (B9State es) = natSum es + 2`. -/
def b9StateEquiv (es : List ℕ) : B9State es ≃ Bool ⊕ ((i : Fin es.length) × Fin es[i]) where
  toFun | .zero b => Sum.inl b | .step i j => Sum.inr ⟨i, j⟩
  invFun | Sum.inl b => .zero b | Sum.inr ⟨i, j⟩ => .step i j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl
instance instFintypeB9State (es : List ℕ) : Fintype (B9State es) := Fintype.ofEquiv _ (b9StateEquiv es).symm
/-- State count of `B9State es` is `natSum es + 2`. -/
@[simp] theorem card_b9State (es : List ℕ) : Fintype.card (B9State es) = natSum es + 2 := by
  rw [Fintype.card_congr (b9StateEquiv es), Fintype.card_sum, Fintype.card_bool, card_sigma_fin]; omega
/-- First NFA `A'_{m_A, m_B, d}` of Theorem 9 (`natSum ds + 1` states over `TowerSym ds.length m_B`). -/
def nfa9A (ds : List ℕ) (m_B : ℕ) : RS59NFA (A9State ds) (TowerSym ds.length m_B) where
  start := fun _ => true
  accept := fun | .pair0 => true | _ => false
  step := fun q s q' => match q, s, q' with
    | .pair0, .c _, .step _ _ => true
    | .step i j, .b, .step i' j' => decide (i' = i ∧ j'.1 = j.1)
    | .step i j, .a k, .step i' j' => decide ((k.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
        (k = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1))))
    | .step i j, .a k, .pair0 => decide (k = i ∧ j.1 = 0)
    | _, _, _ => false
/-- Second NFA `B'_{m_A, m_B, e}` of Theorem 9 (`natSum es + 2` states over `TowerSym m_A es.length`). -/
def nfa9B (m_A : ℕ) (es : List ℕ) : RS59NFA (B9State es) (TowerSym m_A es.length) where
  start := fun | .zero b => !b | .step _ _ => true
  accept := fun | .zero b => b | .step _ _ => false
  step := fun q s q' => match q, s, q' with
    | .zero false, .b, .zero _ | .zero false, .a _, .zero false | .zero false, .c _, .zero true => true
    | .step i j, .b, .step i' j' | .step i j, .a _, .step i' j' => decide (i' = i ∧ j'.1 = j.1)
    | .step i j, .c l, .step i' j' => decide ((l.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
        (l = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1))))
    | .step i j, .c l, .zero _ => decide (l = i ∧ j.1 = 0)
    | _, _, _ => false
/-- Deterministic `2`-state `RS59DFA` counterpart of `nfa9B m_A []` for `Corollary 11`. -/
def dfa9B (m_A : ℕ) : RS59DFA Bool (TowerSym m_A 0) where
  start := false
  step := fun _ s => match s with | .b => true | .a _ => false | .c j => Fin.elim0 j
  accept := id
private theorem nfa9A_accepts_last {ds : List ℕ} {m_B : ℕ} {w : List (TowerSym ds.length m_B)}
    (ha : (nfa9A ds m_B).accepts w) : w = [] ∨ ∃ i, w.reverse.head? = some (.a i) := by
  rcases ha with ⟨_, q₁, _, hr, hacc⟩; cases q₁ with
  | step _ _ => simp [nfa9A] at hacc
  | pair0 => induction w using List.reverseRecOn with
    | nil => exact .inl rfl
    | append_singleton _ x _ =>
      right; obtain ⟨qm, _, hs⟩ := (nfa_reaches_append _).mp hr
      rcases (RS59NFA.reaches_cons _ _ _ _ _).mp hs with ⟨_, hst, hn⟩; rw [RS59NFA.reaches_nil] at hn; subst hn
      cases x with | a i => exact ⟨i, by simp⟩ | b | c _ => cases qm <;> simp [nfa9A] at hst
private theorem nfa9B_accepts_last {m_A : ℕ} {es : List ℕ} {w : List (TowerSym m_A es.length)}
    (ha : (nfa9B m_A es).accepts w) : w.reverse.head? = some .b ∨ ∃ j, w.reverse.head? = some (.c j) := by
  rcases ha with ⟨_, q₁, hs0, hr, hacc⟩; cases q₁ with
  | step _ _ => simp [nfa9B] at hacc
  | zero acc =>
    obtain rfl : acc = true := by simpa [nfa9B] using hacc
    induction w using List.reverseRecOn with
    | nil => rw [RS59NFA.reaches_nil] at hr; subst hr; simp [nfa9B] at hs0
    | append_singleton _ x _ =>
      obtain ⟨qm, _, hs⟩ := (nfa_reaches_append _).mp hr
      rcases (RS59NFA.reaches_cons _ _ _ _ _).mp hs with ⟨_, hst, hn⟩; rw [RS59NFA.reaches_nil] at hn; subst hn
      cases x with
      | b => exact .inl (by simp) | c j => exact .inr ⟨j, by simp⟩ | a _ => cases qm <;> simp [nfa9B] at hst
private theorem nfa9_disjoint {ds es : List ℕ} {m_B : ℕ} (hm : m_B = es.length)
    (w : List (TowerSym ds.length m_B)) :
    ¬((nfa9A ds m_B).accepts w ∧ (nfa9B ds.length es).accepts (hm ▸ w)) := by
  subst hm; rintro ⟨hA, hB⟩
  rcases nfa9A_accepts_last hA with rfl | _ <;> rcases nfa9B_accepts_last hB with _ | ⟨_, _⟩ <;> simp_all
/-- `dfa9B m_A` recognizes the exact same language as `nfa9B m_A []`. -/
theorem dfa9B_accepts_iff (m_A : ℕ) (w : List (TowerSym m_A 0)) :
    (dfa9B m_A).accepts w ↔ (nfa9B m_A []).accepts w := by
  have hzero : ∀ u : List (TowerSym m_A 0), (nfa9B m_A []).reaches (.zero false) u (.zero false) := fun u => by
    induction u using List.reverseRecOn with
    | nil => exact (RS59NFA.reaches_nil _ _ _).mpr rfl
    | append_singleton _ x ih =>
      rw [nfa_reaches_append]; refine ⟨.zero false, ih, (RS59NFA.reaches_cons _ _ _ _ _).mpr ⟨.zero false, ?_,
        (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩; cases x with | b | a _ => rfl | c j => exact Fin.elim0 j
  have hdfa : ∀ (st : Bool) (u : List (TowerSym m_A 0)), (dfa9B m_A).evalFrom st u = match u.reverse.head? with
      | none => st | some .b => true | some (.a _) => false | some (.c j) => Fin.elim0 j := fun st u => by
    induction u using List.reverseRecOn generalizing st with
    | nil => rfl
    | append_singleton _ x _ =>
      simp only [RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append]; cases x with | b | a _ => rfl | c j => exact Fin.elim0 j
  constructor
  · intro ha
    have hlast : w.reverse.head? = some .b := by
      rw [RS59DFA.accepts, RS59DFA.eval, show (dfa9B m_A).start = false from rfl, hdfa false w] at ha
      cases hw : w.reverse.head? with | none => simp [hw, dfa9B] at ha | some x =>
        cases x with | b => rfl | a _ => simp [hw, dfa9B] at ha | c j => exact Fin.elim0 j
    obtain ⟨u, hu⟩ : ∃ u, w = u ++ [.b] := by cases hrev : w.reverse with
      | nil => simp [hrev] at hlast | cons _ xs =>
        simp only [hrev, List.head?_cons, Option.some.injEq] at hlast; subst hlast
        exact ⟨xs.reverse, by simpa using congrArg List.reverse hrev⟩
    refine ⟨.zero false, .zero true, rfl, ?_, rfl⟩; rw [hu, nfa_reaches_append]
    exact ⟨.zero false, hzero u, (RS59NFA.reaches_cons _ _ _ _ _).mpr ⟨.zero true, rfl,
      (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩
  · intro hB; rcases nfa9B_accepts_last hB with hb | ⟨j, _⟩
    · rw [RS59DFA.accepts, RS59DFA.eval, show (dfa9B m_A).start = false from rfl, hdfa false w, hb]; rfl
    · exact Fin.elim0 j
private def a9Rank {ds : List ℕ} : A9State ds → ℕ | .pair0 => 0 | .step i _ => i.1 + 1
private def b9Rank {es : List ℕ} : B9State es → ℕ | .zero _ => 0 | .step i _ => i.1 + 1
private theorem nfa9A_step_loop {ds : List ℕ} (m_B : ℕ) (u : List (TowerSym ds.length m_B)) (k : ℕ)
    (hu : InSigma5 k u) (q : A9State ds) (hk : k + 1 ≤ a9Rank q) : (nfa9A ds m_B).reaches q u q := by
  cases q with | pair0 => simp [a9Rank] at hk | step i j => induction u with
    | nil => exact (RS59NFA.reaches_nil _ _ _).mpr rfl | cons x _ ih =>
      rw [RS59NFA.reaches_cons]; refine ⟨.step i j, ?_, ih fun s hs => hu s (List.mem_cons_of_mem _ hs)⟩
      have hx := hu x List.mem_cons_self; cases x with | b => simp [nfa9A] | c _ => exact False.elim hx | a r =>
        simp only [a9Rank] at hk; have hlt : r < i := Fin.lt_def.mpr (by omega); simp [nfa9A, hlt]
private theorem nfa9B_step_loop {ds es : List ℕ} (w : List (TowerSym ds.length es.length)) (k : ℕ)
    (hw : InGamma5 k w) (q : B9State es) (hk : k + 1 ≤ b9Rank q) : (nfa9B ds.length es).reaches q w q := by
  cases q with | zero _ => simp [b9Rank] at hk | step i j => induction w with
    | nil => exact (RS59NFA.reaches_nil _ _ _).mpr rfl | cons x _ ih =>
      rw [RS59NFA.reaches_cons]; refine ⟨.step i j, ?_, ih fun s hs => hw s (List.mem_cons_of_mem _ hs)⟩
      have hx := hw x List.mem_cons_self; cases x with | b | a _ => simp [nfa9B] | c l =>
        simp only [b9Rank] at hk; have hlt : l < i := Fin.lt_def.mpr (by omega); simp [nfa9B, hlt]
private theorem mem_repWord {α : Type*} : ∀ (m : ℕ) {blk : List α} {s : α}, s ∈ repWord m blk → s ∈ blk
  | 0, _, _, hs => by cases hs | m + 1, blk, _, hs => (List.mem_append.mp hs).elim id (mem_repWord m)
private theorem isPrefixTower_shift_seg {α : Type*} {K L : List α → Prop} (hdisj : ∀ v, ¬ (K v ∧ L v))
    (n : ℕ) (hn : 1 ≤ n) (blk : List α) (ws tail : List (List α)) (hne : ws ≠ []) (heven : ws.length % 2 = 0)
    (hhead : ∀ m < n, K (repWord m blk ++ ws.head hne)) (hlast : ∀ m < n, L (repWord m blk ++ ws.getLast hne))
    (hlast_pre : ws.getLast hne <+: blk) (htow_m : ∀ m < n, IsPrefixTower K L (ws.map (repWord m blk ++ ·)))
    (htail : tail = [] ∨ ∃ (htne : tail ≠ []), tail.length % 2 = 0 ∧
      K (repWord n blk ++ tail.head htne) ∧ IsPrefixTower K L (tail.map (repWord n blk ++ ·))) :
    ∃ (ws' : List (List α)) (hne' : ws' ≠ []),
      ws' = ((List.range n).flatMap fun m => ws.map (repWord m blk ++ ·)) ++ tail.map (repWord n blk ++ ·) ∧
      ws'.length = n * ws.length + tail.length ∧ ws'.length % 2 = 0 ∧ ws'.head hne' = ws.head hne ∧
      ws'.getLast hne' = (if h : tail = [] then repWord (n - 1) blk ++ ws.getLast hne
        else repWord n blk ++ tail.getLast h) ∧ IsPrefixTower K L ws' := by
  let f : ℕ → List (List α) := fun m => ws.map (repWord m blk ++ ·)
  have hfne : ∀ j < n, f j ≠ [] := fun _ _ => by simpa [f] using hne
  have hmh : ∀ (p : List α) (l : List (List α)) (hnl : l ≠ []) (hm : l.map (p ++ ·) ≠ []),
      (l.map (p ++ ·)).head hm = p ++ l.head hnl := fun _ _ hnl _ =>
    Option.some.inj ((ne_nil_head? _).symm.trans (by rw [List.head?_map, ne_nil_head? hnl]; rfl))
  have hmg : ∀ (p : List α) (l : List (List α)) (hnl : l ≠ []) (hm : l.map (p ++ ·) ≠ []),
      (l.map (p ++ ·)).getLast hm = p ++ l.getLast hnl := fun _ _ hnl _ =>
    Option.some.inj ((ne_nil_getLast? _).symm.trans (by rw [List.getLast?_map, ne_nil_getLast? hnl]; rfl))
  have hfh : ∀ j (hj : j < n), (f j).head (hfne j hj) = repWord j blk ++ ws.head hne := fun _ _ => hmh _ _ _ _
  have hfl : ∀ j (hj : j < n), (f j).getLast (hfne j hj) = repWord j blk ++ ws.getLast hne := fun _ _ => hmg _ _ _ _
  have hcross : ∀ j (hj : j + 1 < n),
      (f j).getLast (hfne j (Nat.lt_of_succ_lt hj)) <+: (f (j + 1)).head (hfne (j + 1) hj) := fun j hj => by
    rw [hfl j (Nat.lt_of_succ_lt hj), hfh (j + 1) hj, ← repWord_succ_right]
    rcases hlast_pre with ⟨t, ht⟩; exact ⟨t ++ ws.head hne, by rw [← ht]; simp only [List.append_assoc]⟩
  obtain ⟨hne_b, hh_b, hl_b, hev_b, htow_b⟩ := isTowerWith_flatMap_range hdisj n f hfne (fun _ _ => by simp [f, heven])
    (fun j hj => hfh j hj ▸ hhead j hj) (fun j hj => hfl j hj ▸ hlast j hj) hcross htow_m n (le_refl n) hn
  have hblen : ((List.range n).flatMap f).length = n * ws.length := by
    rw [List.length_flatMap]; simp only [List.length_map, f]
    suffices ∀ m, ((List.range m).map fun _ => ws.length).sum = m * ws.length from this n
    intro m; induction m with | zero => simp | succ m ihm =>
      rw [List.range_succ, List.map_append, List.sum_append, ihm]; simp [Nat.succ_mul]
  rcases htail with rfl | ⟨htne, _, hth, htt⟩
  · exact ⟨_, hne_b, by simp [f], by simp [hblen], hev_b, by rw [hh_b, hfh 0 hn]; rfl,
      by simp [hl_b, hfl (n - 1) (by omega)], htow_b⟩
  · let t' := tail.map (repWord n blk ++ ·); have htne' : t' ≠ [] := by simpa [t'] using htne
    have hth' := hmh (repWord n blk) tail htne htne'; have htl' := hmg (repWord n blk) tail htne htne'
    have hne_out : (List.range n).flatMap f ++ t' ≠ [] := List.append_ne_nil_of_right_ne_nil _ htne'
    have hcross' : ((List.range n).flatMap f).getLast hne_b <+: t'.head htne' := by
      rw [hl_b, hfl (n - 1) (by omega), hth', show repWord n blk = repWord (n - 1) blk ++ blk by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, ← repWord_succ_right]]
      rcases hlast_pre with ⟨t, ht⟩; exact ⟨t ++ tail.head htne, by rw [← ht]; simp only [List.append_assoc]⟩
    refine ⟨_, hne_out, rfl, by simp [hblen, t'], by rw [List.length_append, List.length_map]; omega,
      by rw [List.head_append_of_ne_nil hne_b, hh_b, hfh 0 hn]; rfl,
      by simp [htne, list_getLast_append_ne_nil hne_out htne']; exact htl',
      isTowerWith_append_even hdisj hne_b htne' hev_b (hh_b ▸ hfh 0 hn ▸ hhead 0 hn)
        (hl_b ▸ hfl (n - 1) (by omega) ▸ hlast (n - 1) (by omega)) (hth' ▸ hth) hcross' htow_b htt⟩
private def tower9A (ds : List ℕ) (m_B : ℕ) :
    ℕ → List (TowerSym ds.length m_B) × List (List (TowerSym ds.length m_B))
  | 0 => ([], [])
  | k + 1 => if hk : k < ds.length then
      let p := tower9A ds m_B k; let blk := p.1 ++ [.b, .a ⟨k, hk⟩]; let bws := p.2 ++ [p.1 ++ [.b], blk]
      (repWord ds[k] blk ++ p.1,
       ((List.range ds[k]).flatMap fun m => bws.map (repWord m blk ++ ·)) ++ p.2.map (repWord ds[k] blk ++ ·))
    else tower9A ds m_B k
private def tower9B (ds es : List ℕ) :
    ℕ → List (TowerSym ds.length es.length) × List (List (TowerSym ds.length es.length))
  | 0 => tower9A ds es.length ds.length
  | k + 1 => if hk : k < es.length then
      let p := tower9B ds es k; let blk := p.1 ++ [.c ⟨k, hk⟩]
      (repWord es[k] blk ++ p.1,
       ((List.range es[k]).flatMap fun m => p.2.map (repWord m blk ++ ·)) ++ p.2.map (repWord es[k] blk ++ ·))
    else tower9B ds es k
private theorem head?_append_of_some {α : Type*} {u v : List α} {x : α} (h : u.head? = some x) :
    (u ++ v).head? = some x := by cases u with | nil => cases h | cons _ _ => exact h

private abbrev A9B0 {m_A m_B : ℕ} (j : ℕ) (w : List (TowerSym m_A m_B)) : Prop :=
  w ≠ [] ∧ w.head? = some .b ∧ InSigma5 j w ∧ w.reverse.head? = some .b
private abbrev A9A0 (ds : List ℕ) (m_B j : ℕ) (w : List (TowerSym ds.length m_B)) : Prop :=
  w ≠ [] ∧ w.head? = some .b ∧ InSigma5 j w ∧ ∃ q : A9State ds, a9Rank q ≤ j ∧ (nfa9A ds m_B).reaches q w .pair0
private theorem tower9A_props (ds : List ℕ) (m_B : ℕ) (hds : ∀ d ∈ ds, 1 ≤ d) : ∀ k ≤ ds.length,
    let u := (tower9A ds m_B k).1; let ws := (tower9A ds m_B k).2
    ws.length = 2 * natProd ((ds.take k).map (· + 1)) - 2 ∧ InSigma5 k u ∧
    (0 < k → ∃ hne : ws ≠ [], ws.length % 2 = 0 ∧ A9B0 k (ws.head hne) ∧ A9A0 ds m_B k u ∧
      ws.getLast hne = u ∧ IsPrefixTower (A9B0 k) (A9A0 ds m_B k) ws) := by
  intro k hk; induction k with
  | zero => exact ⟨rfl, (fun _ h => by cases h), fun h => by omega⟩
  | succ k ih =>
    obtain ⟨ihlen, ihsig, ihblk⟩ := ih (Nat.le_of_lt hk)
    set p := tower9A ds m_B k; let u := p.1; let ws := p.2; let blk := u ++ [.b, .a ⟨k, hk⟩]
    let bws := ws ++ [u ++ [.b], blk]; have hdk : 1 ≤ ds[k] := hds ds[k] (List.getElem_mem hk)
    have ht_eq : tower9A ds m_B (k + 1) = (repWord ds[k] blk ++ u,
        ((List.range ds[k]).flatMap fun m => bws.map (repWord m blk ++ ·)) ++ ws.map (repWord ds[k] blk ++ ·)) := by
      rw [tower9A]; split_ifs <;> [rfl; omega]
    have hdisj : ∀ j w, ¬ (A9B0 j w ∧ A9A0 ds m_B j w) := fun _ w ⟨hB, _, _, _, q, _, hr⟩ => by
      rcases nfa9A_accepts_last ⟨q, .pair0, rfl, hr, rfl⟩ with rfl | ⟨_, ha⟩
      · exact hB.1 rfl
      · rw [hB.2.2.2] at ha; cases ha
    have hsig_up : ∀ {w : List (TowerSym ds.length m_B)}, InSigma5 k w → InSigma5 (k + 1) w := fun h s hs => by
      have := h s hs; cases s with | b => trivial | c _ => exact this | a r => exact Nat.lt_succ_of_lt this
    have hblk_sig : InSigma5 (k + 1) blk := fun s hs => by
      simp only [blk, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with hs | rfl | rfl; exact hsig_up ihsig s hs; trivial; exact Nat.lt_succ_self _
    have hblk_hd : blk.head? = some .b := by cases k with | zero => rfl | succ k' =>
      obtain ⟨_, _, _, hAu, _, _⟩ := ihblk (Nat.zero_lt_succ k'); exact head?_append_of_some hAu.2.1
    have hloop1 : ∀ j : Fin ds[k], (nfa9A ds m_B).reaches (.step ⟨k, hk⟩ j) (u ++ [.b]) (.step ⟨k, hk⟩ j) := fun j =>
      nfa9A_step_loop m_B _ k (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact ihsig x hx; trivial) _ (by simp [a9Rank])
    have hrep_loop : ∀ (m : ℕ) (hm : m < ds[k]) (s : A9State ds), a9Rank s ≤ k →
        (nfa9A ds m_B).reaches (.step ⟨k, hk⟩ ⟨m, hm⟩) (repWord (m + 1) blk) s := fun m => by
      induction m with
      | zero =>
        intro hm s hs; simp only [repWord, List.append_nil]
        rw [show blk = (u ++ [.b]) ++ [.a ⟨k, hk⟩] by simp [blk], nfa_reaches_append]
        refine ⟨_, hloop1 ⟨0, hm⟩, (RS59NFA.reaches_cons _ _ _ _ _).mpr ⟨s, ?_, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩
        cases s with | pair0 => simp [nfa9A] | step i _ =>
          simp only [a9Rank] at hs
          have hlt : i < ⟨k, hk⟩ := Fin.lt_def.mpr (by change i.1 < k; omega); simp [nfa9A, hlt]
      | succ m ihm =>
        intro hm s hs; rw [repWord, nfa_reaches_append]
        refine ⟨.step ⟨k, hk⟩ ⟨m, Nat.lt_of_succ_lt hm⟩, ?_, ihm (Nat.lt_of_succ_lt hm) s hs⟩
        rw [show blk = (u ++ [.b]) ++ [.a ⟨k, hk⟩] by simp [blk], nfa_reaches_append]
        exact ⟨_, hloop1 ⟨m + 1, hm⟩, (RS59NFA.reaches_cons _ _ _ _ _).mpr
          ⟨_, by simp [nfa9A], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩
    have hpre_hd : ∀ m {w : List (TowerSym ds.length m_B)}, (0 < m ∨ w.head? = some .b) →
        (repWord m blk ++ w).head? = some .b := fun m w hw => by
      cases m with | zero => exact hw.resolve_left (Nat.not_lt_zero _) | succ _ =>
        rw [repWord, List.append_assoc]; exact head?_append_of_some hblk_hd
    have hB_lift : ∀ m {w}, A9B0 (k + 1) w → A9B0 (k + 1) (repWord m blk ++ w) := fun m w hw =>
      ⟨fun h => hw.1 (List.append_eq_nil_iff.mp h).2, hpre_hd m (.inr hw.2.1), fun s hs =>
        (List.mem_append.mp hs).elim (fun h => hblk_sig s (mem_repWord m h)) (hw.2.2.1 s),
        by simp [List.reverse_append, hw.2.2.2]⟩
    have hA_k : ∀ (m : ℕ) (hm : m ≤ ds[k]) {w : List (TowerSym ds.length m_B)},
        A9A0 ds m_B k w → A9A0 ds m_B (k + 1) (repWord m blk ++ w) := fun m hm w h =>
      ⟨fun h0 => h.1 (List.append_eq_nil_iff.mp h0).2, hpre_hd m (.inr h.2.1), fun s hs =>
        (List.mem_append.mp hs).elim (fun h1 => hblk_sig s (mem_repWord m h1)) (fun h1 => hsig_up h.2.2.1 s h1),
        by obtain ⟨q, hq, hr⟩ := h.2.2.2
           cases m with
           | zero => exact ⟨q, Nat.le_succ_of_le hq, hr⟩
           | succ m => exact ⟨.step ⟨k, hk⟩ ⟨m, hm⟩, by simp [a9Rank],
               (nfa_reaches_append _).mpr ⟨q, hrep_loop m hm q hq, hr⟩⟩⟩
    have hA_blk : ∀ (m : ℕ) (hm : m < ds[k]), A9A0 ds m_B (k + 1) (repWord m blk ++ blk) := fun m hm =>
      ⟨by simp [blk], hpre_hd m (.inr hblk_hd), fun s hs =>
        (List.mem_append.mp hs).elim (fun h1 => hblk_sig s (mem_repWord m h1)) (hblk_sig s),
        .step ⟨k, hk⟩ ⟨m, hm⟩, by simp [a9Rank],
        by rw [repWord_succ_right]; exact hrep_loop m hm .pair0 (Nat.zero_le _)⟩
    let Asub := fun w : List (TowerSym ds.length m_B) => A9A0 ds m_B k w ∨ w = blk
    have hdisj_sub : ∀ w, ¬ (A9B0 (k + 1) w ∧ Asub w) := fun w ⟨hB, hA⟩ => by
      rcases hA with ⟨_, _, _, q, _, hr⟩ | rfl
      · rcases nfa9A_accepts_last ⟨q, .pair0, rfl, hr, rfl⟩ with h0 | ⟨_, ha⟩
        · exact hB.1 h0
        · rw [hB.2.2.2] at ha; cases ha
      · rcases hB with ⟨_, _, _, hb⟩; simp [blk] at hb
    have hbws_ne : bws ≠ [] := by simp [bws]
    have hB_ub : A9B0 (k + 1) (u ++ [.b]) := ⟨by simp, by
      cases k with | zero => rfl | succ k' =>
        obtain ⟨_, _, _, hAu, _, _⟩ := ihblk (Nat.zero_lt_succ k'); exact head?_append_of_some hAu.2.1,
      fun s hs => by rcases List.mem_append.mp hs with h1 | h1; exact hsig_up ihsig s h1
                     cases List.mem_singleton.mp h1; trivial, by simp⟩
    have hbws_pair : IsPrefixTower (A9B0 (k + 1)) Asub [u ++ [.b], blk] := ⟨fun _ => .inl hB_ub, fun i hi => by
      obtain rfl : i = 0 := by simp at hi; omega
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact ⟨by rw [show blk = (u ++ [.b]) ++ [.a ⟨k, hk⟩] by simp [blk]]; exact List.prefix_append _ _,
        fun _ => .inr rfl, fun h => absurd ⟨hB_ub, h⟩ (hdisj_sub _)⟩⟩
    have htail : ws = [] ∨ ∃ (hne : ws ≠ []), ws.length % 2 = 0 ∧ A9B0 (k + 1) (ws.head hne) ∧
        A9A0 ds m_B k u ∧ ws.getLast hne = u ∧ IsPrefixTower (A9B0 (k + 1)) Asub ws ∧
        IsPrefixTower (A9B0 (k + 1)) (A9A0 ds m_B (k + 1)) (ws.map (repWord ds[k] blk ++ ·)) := by
      cases k with
      | zero => exact .inl (by cases h : p.2 with | nil => rfl | cons _ _ => simp [p, tower9A] at h)
      | succ k' =>
        obtain ⟨hne_ws, hev_ws, hB_hd, hAu, hl_ws, htow_ws⟩ := ihblk (Nat.zero_lt_succ k')
        have htow_sub' : IsPrefixTower (A9B0 (k' + 1 + 1)) Asub ws := by
          have h := isTowerWith_map_of_disj id (fun h => h) (fun {w} h => ⟨h.1, h.2.1, hsig_up h.2.2.1, h.2.2.2⟩)
            (fun {w} h => .inl h) hdisj_sub htow_ws; rw [List.map_id] at h; exact h
        exact .inr ⟨hne_ws, hev_ws, ⟨hB_hd.1, hB_hd.2.1, hsig_up hB_hd.2.2.1, hB_hd.2.2.2⟩, hAu, hl_ws, htow_sub',
          isTowerWith_map_of_disj (repWord ds[k' + 1] blk ++ ·) (fun ⟨t, ht⟩ => ⟨t, by rw [← ht, List.append_assoc]⟩)
            (fun {w} h => hB_lift ds[k' + 1] ⟨h.1, h.2.1, hsig_up h.2.2.1, h.2.2.2⟩)
            (fun {w} h => hA_k ds[k' + 1] (le_refl _) h) (hdisj _) htow_ws⟩
    have hbws_props : bws.length = ws.length + 2 ∧ bws.length % 2 = 0 ∧ A9B0 (k + 1) (bws.head hbws_ne) ∧
        bws.getLast hbws_ne = blk ∧ IsPrefixTower (A9B0 (k + 1)) Asub bws := by
      rcases htail with hw0 | ⟨hne_ws, hev_ws, hB_hd, hAu, hl_ws, htow_sub, _⟩
      · refine ⟨by simp [bws, hw0], by simp [bws, hw0], by simpa [bws, hw0] using hB_ub,
          by simp [bws], by simpa [bws, hw0] using hbws_pair⟩
      · refine ⟨by simp [bws], by simp [bws]; omega, by simpa [bws, List.head_append_of_ne_nil hne_ws] using hB_hd,
          by simp [bws], isTowerWith_append_even hdisj_sub hne_ws (by simp) hev_ws hB_hd (hl_ws ▸ .inl hAu)
            hB_ub (by rw [hl_ws]; exact List.prefix_append _ _) htow_sub hbws_pair⟩
    obtain ⟨hbws_len, hbws_ev, hbws_hd, hbws_last, hbws_tow⟩ := hbws_props
    obtain ⟨ws', hne', hws'_eq, hlen', hev', hhd', hlast', htow'⟩ := isPrefixTower_shift_seg (hdisj (k + 1)) ds[k]
      hdk blk bws ws hbws_ne hbws_ev (fun m _ => hB_lift m hbws_hd) (fun m hm => hbws_last ▸ hA_blk m hm)
      (hbws_last ▸ List.prefix_refl _) (fun m hm => isTowerWith_map_of_disj (repWord m blk ++ ·)
        (fun ⟨t, ht⟩ => ⟨t, by rw [← ht, List.append_assoc]⟩) (fun {w} => hB_lift m)
        (fun {w} hw => hw.elim (hA_k m (Nat.le_of_lt hm)) (fun he => he ▸ hA_blk m hm)) (hdisj (k + 1)) hbws_tow)
      (htail.elim .inl fun ⟨hne_ws, hev_ws, hB_hd, _, _, _, htow_tail⟩ =>
        .inr ⟨hne_ws, hev_ws, hB_lift ds[k] hB_hd, htow_tail⟩)
    have hlen_fin : ws'.length = 2 * natProd ((ds.take (k + 1)).map (· + 1)) - 2 := by
      rw [hlen', hbws_len, ihlen, take_add_one_eq hk, List.map_append, List.map_singleton, natProd_append,
        show natProd [ds[k] + 1] = ds[k] + 1 by simp [natProd]]
      set P := natProd ((ds.take k).map (· + 1)); have hge : 2 ≤ 2 * P := Nat.mul_le_mul_left 2 (natProd_succ_pos _)
      rw [Nat.sub_add_cancel hge, show ds[k] * (2 * P) + (2 * P - 2) = ds[k] * (2 * P) + 2 * P - 2 by omega,
        show ds[k] * (2 * P) + 2 * P = (ds[k] + 1) * (2 * P) by ring]; congr 1; ring
    have hu0_of : ws = [] → u = [] := fun hw0 => by
      cases k with | zero => rfl | succ k' => exact absurd hw0 (ihblk (Nat.zero_lt_succ k')).choose
    have hAu' : A9A0 ds m_B (k + 1) (repWord ds[k] blk ++ u) := by
      rcases htail with hw0 | ⟨_, _, _, hAu, _, _, _⟩
      · rw [hu0_of hw0, List.append_nil]; have h0 := hA_blk (ds[k] - 1) (by omega)
        rwa [repWord_succ_right, Nat.sub_add_cancel hdk] at h0
      · exact hA_k ds[k] (le_refl _) hAu
    have hl_fin : ws'.getLast hne' = repWord ds[k] blk ++ u := by
      rw [hlast']; split_ifs with hw0
      · rw [hbws_last, hu0_of hw0, List.append_nil, repWord_succ_right, Nat.sub_add_cancel hdk]
      · rcases htail with h0 | ⟨_, _, _, _, hl_ws, _, _⟩; exact absurd h0 hw0; rw [hl_ws]
    rw [ht_eq.trans (congrArg (Prod.mk _) hws'_eq.symm)]
    exact ⟨hlen_fin, hAu'.2.2.1, fun _ => ⟨hne', hev', by rw [hhd']; exact hbws_hd, hAu', hl_fin, htow'⟩⟩

private abbrev B9B9 (ds es : List ℕ) (j : ℕ) (w : List (TowerSym ds.length es.length)) : Prop :=
  w ≠ [] ∧ w.head? = some .b ∧ InGamma5 j w ∧
  ∃ q : B9State es, b9Rank q ≤ j ∧ (nfa9B ds.length es).start q = true ∧ (nfa9B ds.length es).reaches q w (.zero true)
private abbrev B9A9 (ds es : List ℕ) (j : ℕ) (w : List (TowerSym ds.length es.length)) : Prop :=
  w ≠ [] ∧ w.head? = some .b ∧ InGamma5 j w ∧ (nfa9A ds es.length).accepts w
private theorem tower9B_props (ds es : List ℕ) (hmA : 1 ≤ ds.length) (hds : ∀ d ∈ ds, 1 ≤ d) (hes : ∀ e ∈ es, 1 ≤ e) :
    ∀ k ≤ es.length, let u := (tower9B ds es k).1; let ws := (tower9B ds es k).2
    ws.length = natProd ((es.take k).map (· + 1)) * (2 * natProd (ds.map (· + 1)) - 2) ∧
    ∃ hne : ws ≠ [], ws.length % 2 = 0 ∧ u.head? = some .b ∧ InGamma5 k u ∧ ws.getLast hne = u ∧
      B9B9 ds es k (ws.head hne) ∧ (nfa9A ds es.length).accepts u ∧
      (∃ q : B9State es, b9Rank q ≤ k ∧ (nfa9B ds.length es).start q = true ∧
        (nfa9B ds.length es).reaches q (u ++ [.b]) (.zero true)) ∧ IsPrefixTower (B9B9 ds es k) (B9A9 ds es k) ws := by
  have hdisj : ∀ j w, ¬ (B9B9 ds es j w ∧ B9A9 ds es j w) := fun _ w ⟨⟨_, _, _, q, _, hs, hr⟩, _, _, _, ha⟩ =>
    nfa9_disjoint rfl w ⟨ha, ⟨q, .zero true, hs, hr, rfl⟩⟩
  have hA_b_start : ∀ {v : List (TowerSym ds.length es.length)}, v.head? = some .b →
      (nfa9A ds es.length).accepts v → ∃ i j, (nfa9A ds es.length).reaches (.step i j) v .pair0 := by
    rintro v hhd ⟨q, qf, _, hr, ha⟩; cases qf with | step _ _ => simp [nfa9A] at ha | pair0 => cases q with
      | step i j => exact ⟨i, j, hr⟩ | pair0 => cases v with | nil => cases hhd | cons x _ =>
        obtain rfl : x = .b := by simpa using hhd
        rw [RS59NFA.reaches_cons] at hr; rcases hr with ⟨_, hst, _⟩; simp [nfa9A] at hst
  intro k hk; induction k with
  | zero =>
    obtain ⟨hlen, _, hblk⟩ := tower9A_props ds es.length hds ds.length (le_refl _)
    obtain ⟨hne0, hev0, hB0, hAu0, hl0, htow0⟩ := hblk hmA; simp only [List.take_length] at hlen
    have hB0_reach : ∀ {w : List (TowerSym ds.length es.length)}, InSigma5 ds.length w →
        w.reverse.head? = some .b → ∃ q : B9State es, b9Rank q ≤ 0 ∧ (nfa9B ds.length es).start q = true ∧
          (nfa9B ds.length es).reaches q w (.zero true) := fun {w} hsig hb => by
      obtain ⟨p, rfl⟩ : ∃ p, w = p ++ [.b] := by cases hrev : w.reverse with | nil => simp [hrev] at hb | cons _ ys =>
        simp [hrev] at hb; subst hb; exact ⟨ys.reverse, by simpa using congrArg List.reverse hrev⟩
      have hpre : ∀ q : List (TowerSym ds.length es.length), (∀ s ∈ q, match s with | .c _ => False | _ => True) →
          (nfa9B ds.length es).reaches (.zero false) q (.zero false) := fun q hq => by
        induction q with | nil => exact (RS59NFA.reaches_nil _ _ _).mpr rfl | cons x _ ihq =>
          rw [RS59NFA.reaches_cons]; refine ⟨.zero false, ?_, ihq fun s hs => hq s (List.mem_cons_of_mem _ hs)⟩
          have hx := hq x List.mem_cons_self; cases x with | b | a _ => rfl | c _ => cases hx
      refine ⟨.zero false, Nat.zero_le _, rfl, (nfa_reaches_append _).mpr ⟨.zero false,
        hpre p (fun s hs => by
          have := hsig s (List.mem_append_left _ hs); cases s with | b | a _ => trivial | c _ => cases this),
        (RS59NFA.reaches_cons _ _ _ _ _).mpr ⟨.zero true, rfl, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩⟩
    have hsig_gam : ∀ {w : List (TowerSym ds.length es.length)}, InSigma5 ds.length w → InGamma5 0 w :=
      fun h s hs => by have := h s hs; cases s with | b | a _ => trivial | c _ => cases this
    refine ⟨by simpa [tower9B, natProd] using hlen, hne0, hev0, hAu0.2.1, hsig_gam hAu0.2.2.1, hl0,
      ⟨hB0.1, hB0.2.1, hsig_gam hB0.2.2.1, hB0_reach hB0.2.2.1 hB0.2.2.2⟩,
      ⟨_, .pair0, rfl, hAu0.2.2.2.choose_spec.2, rfl⟩,
      hB0_reach (fun s hs => (List.mem_append.mp hs).elim (hAu0.2.2.1 s)
        (fun h => by rw [List.mem_singleton.mp h]; trivial)) (by simp),
      (by have h := isTowerWith_map_of_disj id (fun h => h)
            (fun {w} h => ⟨h.1, h.2.1, hsig_gam h.2.2.1, hB0_reach h.2.2.1 h.2.2.2⟩)
            (fun {w} h => ⟨h.1, h.2.1, hsig_gam h.2.2.1, ⟨_, .pair0, rfl, h.2.2.2.choose_spec.2, rfl⟩⟩) (hdisj 0) htow0
          rw [List.map_id] at h; exact h)⟩
  | succ k ih =>
    obtain ⟨ihlen, hne, hev, ihhd, ihgam, ihlast, ihBhd, ihA, ihBb, ihtow⟩ := ih (Nat.le_of_lt hk)
    set p := tower9B ds es k; let u := p.1; let ws := p.2; let blk := u ++ [TowerSym.c ⟨k, hk⟩]
    have hek : 1 ≤ es[k] := hes es[k] (List.getElem_mem hk)
    have ht_eq : tower9B ds es (k + 1) = (repWord es[k] blk ++ u,
        ((List.range es[k]).flatMap fun m => ws.map (repWord m blk ++ ·)) ++ ws.map (repWord es[k] blk ++ ·)) := by
      rw [tower9B]; split_ifs <;> [rfl; omega]
    have hgam_up : ∀ {w : List (TowerSym ds.length es.length)}, InGamma5 k w → InGamma5 (k + 1) w := fun h s hs => by
      have := h s hs; cases s with | b => trivial | a _ => exact this | c r => exact Nat.lt_succ_of_lt this
    have hblk_gam : InGamma5 (k + 1) blk := fun s hs => by
      rcases List.mem_append.mp hs with h1 | h1; exact hgam_up ihgam s h1
      cases List.mem_singleton.mp h1; exact Nat.lt_succ_self _
    have hpre_hd : ∀ m {w : List (TowerSym ds.length es.length)}, (0 < m ∨ w.head? = some .b) →
        (repWord m blk ++ w).head? = some .b := fun m w hw => by
      cases m with | zero => exact hw.resolve_left (Nat.not_lt_zero _) | succ _ =>
        rw [repWord, List.append_assoc]; exact head?_append_of_some (head?_append_of_some ihhd)
    obtain ⟨ti, tj, htu⟩ := hA_b_start ihhd ihA
    have hA_blk : ∀ i j, (nfa9A ds es.length).reaches (.step ti tj) blk (.step i j) := fun i j => by
      rw [show blk = u ++ [.c ⟨k, hk⟩] from rfl, nfa_reaches_append]
      exact ⟨.pair0, htu, (RS59NFA.reaches_cons _ _ _ _ _).mpr ⟨.step i j, rfl, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩
    have hA_rep0 : ∀ m i j, 1 ≤ m → (nfa9A ds es.length).reaches (.step ti tj) (repWord m blk) (.step i j) := by
      intro m i j hm; induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hm0 : m = 0
        · subst hm0; simpa [repWord, List.append_nil] using hA_blk i j
        · rw [repWord, nfa_reaches_append]; exact ⟨.step ti tj, hA_blk ti tj, ihm (Nat.pos_of_ne_zero hm0)⟩
    have hB_self1 : ∀ j : Fin es[k], (nfa9B ds.length es).reaches (.step ⟨k, hk⟩ j) u (.step ⟨k, hk⟩ j) :=
      fun j => nfa9B_step_loop u k ihgam _ (by simp [b9Rank])
    have hB_loop : ∀ (m : ℕ) (hm : m < es[k]) (s : B9State es), b9Rank s ≤ k →
        (nfa9B ds.length es).reaches (.step ⟨k, hk⟩ ⟨m, hm⟩) (repWord (m + 1) blk) s := fun m => by
      induction m with
      | zero =>
        intro hm s hs; simp only [repWord, List.append_nil]
        rw [show blk = u ++ [.c ⟨k, hk⟩] from rfl, nfa_reaches_append]
        refine ⟨_, hB_self1 ⟨0, hm⟩, (RS59NFA.reaches_cons _ _ _ _ _).mpr ⟨s, ?_, (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩
        cases s with | zero _ => simp [nfa9B] | step i _ =>
          simp only [b9Rank] at hs
          have hlt : i < ⟨k, hk⟩ := Fin.lt_def.mpr (by change i.1 < k; omega); simp [nfa9B, hlt]
      | succ m ihm =>
        intro hm s hs; rw [repWord, nfa_reaches_append]
        refine ⟨.step ⟨k, hk⟩ ⟨m, Nat.lt_of_succ_lt hm⟩, ?_, ihm (Nat.lt_of_succ_lt hm) s hs⟩
        rw [show blk = u ++ [.c ⟨k, hk⟩] from rfl, nfa_reaches_append]
        exact ⟨_, hB_self1 ⟨m + 1, hm⟩, (RS59NFA.reaches_cons _ _ _ _ _).mpr
          ⟨_, by simp [nfa9B], (RS59NFA.reaches_nil _ _ _).mpr rfl⟩⟩
    have hB_lift : ∀ m (hm : m ≤ es[k]) {w}, B9B9 ds es k w → B9B9 ds es (k + 1) (repWord m blk ++ w) := by
      intro m hm w ⟨hw0, hwhd, hwgam, q, hq, hqs, hqr⟩
      refine ⟨fun h => hw0 (List.append_eq_nil_iff.mp h).2, hpre_hd m (.inr hwhd), fun s hs =>
        (List.mem_append.mp hs).elim (fun h => hblk_gam s (mem_repWord m h)) (fun h => hgam_up hwgam s h), ?_⟩
      cases m with | zero => exact ⟨q, Nat.le_succ_of_le hq, hqs, hqr⟩ | succ m =>
        exact ⟨.step ⟨k, hk⟩ ⟨m, hm⟩, by simp [b9Rank], rfl, (nfa_reaches_append _).mpr ⟨q, hB_loop m hm q hq, hqr⟩⟩
    have hA_lift : ∀ m (hm : m ≤ es[k]) {w}, B9A9 ds es k w → B9A9 ds es (k + 1) (repWord m blk ++ w) := by
      intro m _ w ⟨hw0, hwhd, hwgam, hwa⟩
      refine ⟨fun h => hw0 (List.append_eq_nil_iff.mp h).2, hpre_hd m (.inr hwhd), fun s hs =>
        (List.mem_append.mp hs).elim (fun h => hblk_gam s (mem_repWord m h)) (fun h => hgam_up hwgam s h), ?_⟩
      by_cases hm0 : m = 0; · subst hm0; exact hwa
      · obtain ⟨si, sj, hsi⟩ := hA_b_start hwhd hwa
        exact ⟨.step ti tj, .pair0, rfl,
          (nfa_reaches_append _).mpr ⟨.step si sj, hA_rep0 m si sj (Nat.pos_of_ne_zero hm0), hsi⟩, rfl⟩
    have hAu : B9A9 ds es k u := ⟨(by intro h; rw [show p.1 = [] from h] at ihhd; cases ihhd), ihhd, ihgam, ihA⟩
    obtain ⟨ws', hne', hws'_eq, hlen', hev', hhd', hlast', htow'⟩ := isPrefixTower_shift_seg (hdisj (k + 1)) es[k]
      hek blk ws ws hne hev (fun m hm => hB_lift m (Nat.le_of_lt hm) ihBhd)
      (fun m hm => ihlast ▸ hA_lift m (Nat.le_of_lt hm) hAu) (by rw [ihlast]; exact List.prefix_append _ _)
      (fun m hm => isTowerWith_map_of_disj (repWord m blk ++ ·) (fun ⟨t, ht⟩ => ⟨t, by rw [← ht, List.append_assoc]⟩)
        (fun {w} => hB_lift m (Nat.le_of_lt hm)) (fun {w} => hA_lift m (Nat.le_of_lt hm)) (hdisj (k + 1)) ihtow)
      (.inr ⟨hne, hev, hB_lift es[k] (le_refl _) ihBhd,
        isTowerWith_map_of_disj (repWord es[k] blk ++ ·) (fun ⟨t, ht⟩ => ⟨t, by rw [← ht, List.append_assoc]⟩)
          (fun {w} => hB_lift es[k] (le_refl _)) (fun {w} => hA_lift es[k] (le_refl _)) (hdisj (k + 1)) ihtow⟩)
    have hAu' := hA_lift es[k] (le_refl _) hAu
    have hBub' := hB_lift es[k] (le_refl _) ⟨by simp, head?_append_of_some ihhd, fun s hs => by
      rcases List.mem_append.mp hs with h1 | h1; exact ihgam s h1; cases List.mem_singleton.mp h1; trivial, ihBb⟩
    rw [ht_eq.trans (congrArg (Prod.mk _) hws'_eq.symm)]
    refine ⟨?_, hne', hev', hAu'.2.1, hAu'.2.2.1, ?_, by rw [hhd']; exact hB_lift 0 (Nat.zero_le _) ihBhd, hAu'.2.2.2,
      (by simpa only [List.append_assoc] using hBub'.2.2.2), htow'⟩
    · rw [hlen', ihlen, take_add_one_eq hk, List.map_append, List.map_singleton, natProd_append,
        show natProd [es[k] + 1] = es[k] + 1 by simp [natProd]]; ring
    · rw [hlast']; split_ifs with h0; exact absurd h0 hne; exact congrArg (repWord es[k] blk ++ ·) ihlast

private theorem nfa9A_count_a_le {ds : List ℕ} {m_B : ℕ} (k : Fin ds.length)
    {w : List (TowerSym ds.length m_B)} (hw : InSigma5 (k.1 + 1) w) {q : A9State ds}
    (hr : (nfa9A ds m_B).reaches q w .pair0) : w.count (.a k) ≤ ds[k] := by
  let P : TowerSym ds.length m_B → Prop := fun | .a r => r.1 < k.1 + 1 | .b => True | .c _ => False
  let hgood : A9State ds → Prop := fun | .pair0 => True | .step i _ => i.1 ≤ k.1
  let rank : A9State ds → ℕ := fun | .pair0 => 0 | .step i j => if i.1 = k.1 then j.1 + 1 else 0
  have hrk := nfa_count_le_of_rank (nfa9A ds m_B) (.a k) P hgood rank (fun q q' a haP hq' hst => by
    cases a with
    | c _ => exact False.elim haP
    | b => cases q with | pair0 => simp [nfa9A] at hst | step i j => cases q' with
      | pair0 => simp [nfa9A] at hst
      | step i' j' => rcases (by simpa [nfa9A] using hst : i' = i ∧ j'.1 = j.1) with ⟨hi', hj⟩
                      exact ⟨hi' ▸ hq', fun _ => by simp [rank, hi', hj], fun h => by cases h⟩
    | a r =>
      have hrle : r.1 ≤ k.1 := Nat.lt_succ_iff.mp haP
      cases q with | pair0 => simp [nfa9A] at hst | step i j => cases q' with
        | pair0 =>
          rcases (by simpa [nfa9A] using hst : r = i ∧ j.1 = 0) with ⟨rfl, _⟩
          exact ⟨hrle, fun _ => by simp [rank], fun heq => by simp [rank, congrArg Fin.val (TowerSym.a.inj heq)]⟩
        | step i' j' =>
          rcases (by simpa [nfa9A] using hst : (r.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
              (r = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1)))) with
            ⟨_, hi'eq, hj⟩ | ⟨rfl, hbr⟩
          · refine ⟨hi'eq ▸ hq', fun _ => by simp [rank, hi'eq, hj], fun heq => ?_⟩
            obtain rfl := TowerSym.a.inj heq; omega
          · refine ⟨hrle, fun hne => ?_, fun heq => ?_⟩
            · have hrk' : r.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h])
              rcases hbr with ⟨_, hi'eq, _⟩ | ⟨_, _⟩
              · simp [rank, hrk', hi'eq]
              · simp [rank, hrk', show i'.1 ≠ k.1 by omega]
            · obtain rfl := TowerSym.a.inj heq
              rcases hbr with ⟨_, hi'eq, _⟩ | ⟨_, _⟩
              · simp only [rank, hi'eq, ↓reduceIte]; omega
              · simp [rank, show i'.1 ≠ r.1 by omega])
    (fun a ha => by dsimp only [P]; cases a with | b => trivial | a _ | c _ => exact hw _ ha) trivial hr
  have hrm : rank q ≤ ds[k] := by cases q with | pair0 => exact Nat.zero_le _ | step i j =>
    simp only [rank]; split_ifs with h; exact congrArg (ds[·]) (Fin.ext h) ▸ j.isLt; exact Nat.zero_le _
  omega

private theorem nfa9B_count_c_le {m_A : ℕ} {es : List ℕ} (k : Fin es.length)
    {w : List (TowerSym m_A es.length)} (hw : InGamma5 (k.1 + 1) w) {q : B9State es}
    (hr : (nfa9B m_A es).reaches q w (.zero true)) : w.count (.c k) ≤ es[k] + 1 := by
  let P : TowerSym m_A es.length → Prop := fun | .c l => l.1 < k.1 + 1 | _ => True
  let hgood : B9State es → Prop := fun | .zero _ => True | .step i _ => i.1 ≤ k.1
  let rank : B9State es → ℕ := fun | .zero b => if b then 0 else 1 | .step i j => if i.1 = k.1 then j.1 + 2 else 1
  have hrk := nfa_count_le_of_rank (nfa9B m_A es) (.c k) P hgood rank (fun q q' a haP hq' hst => by
    cases a with
    | b | a _ => cases q with
      | zero b => cases b with
        | true => simp [nfa9B] at hst
        | false => cases q' with
          | step _ _ => simp [nfa9B] at hst
          | zero b' => exact ⟨trivial, fun _ => by cases b' <;> simp [rank], fun h => by cases h⟩
      | step i j => cases q' with
        | zero _ => simp [nfa9B] at hst
        | step i' j' =>
          have hst' : i' = i ∧ j'.1 = j.1 := by simpa [nfa9B] using hst
          exact ⟨hst'.1 ▸ hq', fun _ => by simp [rank, hst'.1, hst'.2], fun h => by cases h⟩
    | c l =>
      have hlle : l.1 ≤ k.1 := Nat.lt_succ_iff.mp haP
      cases q with
      | zero b => cases b with
        | true => simp [nfa9B] at hst
        | false => cases q' with
          | step _ _ => simp [nfa9B] at hst
          | zero b' => cases b' with
            | false => simp [nfa9B] at hst
            | true => exact ⟨trivial, fun _ => by simp [rank], fun _ => by simp [rank]⟩
      | step i j => cases q' with
        | zero b' =>
          rcases (by simpa [nfa9B] using hst : l = i ∧ j.1 = 0) with ⟨rfl, _⟩
          refine ⟨hlle, fun hne => ?_, fun heq => ?_⟩
          · have : l.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h]); cases b' <;> simp [rank, this]
          · have : l.1 = k.1 := congrArg Fin.val (TowerSym.c.inj heq); cases b' <;> simp [rank, this]
        | step i' j' =>
          rcases (by simpa [nfa9B] using hst : (l.1 < i.1 ∧ i' = i ∧ j'.1 = j.1) ∨
              (l = i ∧ ((0 < j.1 ∧ i' = i ∧ j'.1 + 1 = j.1) ∨ (j.1 = 0 ∧ i'.1 < i.1)))) with
            ⟨_, hi'eq, hj⟩ | ⟨rfl, hbr⟩
          · refine ⟨hi'eq ▸ hq', fun _ => by simp [rank, hi'eq, hj], fun heq => ?_⟩
            obtain rfl := TowerSym.c.inj heq; omega
          · refine ⟨hlle, fun hne => ?_, fun heq => ?_⟩
            · have hlk : l.1 ≠ k.1 := fun h => hne (by rw [Fin.ext h])
              rcases hbr with ⟨_, hi'eq, _⟩ | ⟨_, _⟩
              · simp [rank, hlk, hi'eq]
              · simp [rank, hlk, show i'.1 ≠ k.1 by omega]
            · obtain rfl := TowerSym.c.inj heq; rcases hbr with ⟨_, hi'eq, _⟩ | ⟨_, _⟩
              · simp only [rank, hi'eq, ↓reduceIte]; omega
              · simp [rank, show i'.1 ≠ l.1 by omega])
    (fun a ha => by cases a <;> [trivial; trivial; exact hw _ ha]) trivial hr
  have hrm : rank q ≤ es[k] + 1 := by cases q with | zero b => cases b <;> simp [rank] | step i j =>
    simp only [rank]; split_ifs with h; have : j.1 < es[k] := (Fin.ext h) ▸ j.isLt; omega; omega
  omega

private theorem noInfTower9 (ds es : List ℕ) (w : ℕ → List (TowerSym ds.length es.length))
    (h0 : (nfa9A ds es.length).accepts (w 0) ∨ (nfa9B ds.length es).accepts (w 0))
    (ht : ∀ i, w i <+ w (i + 1) ∧ ((nfa9A ds es.length).accepts (w i) → (nfa9B ds.length es).accepts (w (i + 1))) ∧
      ((nfa9B ds.length es).accepts (w i) → (nfa9A ds es.length).accepts (w (i + 1)))) : False := by
  have hdisj : ∀ u, ¬((nfa9A ds es.length).accepts u ∧ (nfa9B ds.length es).accepts u) := nfa9_disjoint rfl
  have h_sig : ∀ k ≤ ds.length, ∀ u : ℕ → List (TowerSym ds.length es.length),
      ((nfa9A ds es.length).accepts (u 0) ∨ (nfa9B ds.length es).accepts (u 0)) →
      (∀ i, u i <+ u (i + 1) ∧ ((nfa9A ds es.length).accepts (u i) → (nfa9B ds.length es).accepts (u (i + 1))) ∧
        ((nfa9B ds.length es).accepts (u i) → (nfa9A ds es.length).accepts (u (i + 1)))) →
      (∀ i, InSigma5 k (u i)) → False := by
    intro k hk; induction k with
    | zero =>
      intro u hu0 hut hsig
      have hA0 : ∀ v, InSigma5 0 v → (nfa9A ds es.length).accepts v → v = [] := fun v hv ha => by
        rcases nfa9A_accepts_last ha with rfl | ⟨i, _⟩; rfl
        exact absurd (hv (.a i) (List.mem_reverse.mp (by cases h : v.reverse <;> simp_all))) (Nat.not_lt_zero _)
      have hst := (inf_tower_strict_len hdisj hu0 hut).1
      rcases tower_even_or_odd_from hu0 hut 1 with ⟨hA, _⟩ | ⟨_, hA⟩
      · have := hst 0; rw [hA0 _ (hsig 1) hA] at this; simp at this
      · have := hst 1; rw [show (1 + 1 : ℕ) = 2 from rfl] at hA; rw [hA0 _ (hsig 2) hA] at this; simp at this
    | succ k ih =>
      intro u hu0 hut hsig
      have hlt_d : ∀ {v : List (TowerSym ds.length es.length)}, InSigma5 (k + 1) v →
          ∀ {s}, s ∈ v → s ≠ .a ⟨k, hk⟩ → InSigma5 k [s] := fun hv x hx hne s ht' => by
        rw [List.mem_singleton.mp ht']; have hlt := hv _ hx
        cases x with | b => trivial | c _ => exact hlt | a r =>
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun h => hne (congrArg TowerSym.a (Fin.ext h))
      obtain ⟨u', hu'0, hu't, hu'Q⟩ := tower_elim_sym hdisj (P := InSigma5 (k + 1)) (Q := InSigma5 k) (.a ⟨k, hk⟩) ds[k]
        (fun v hv ⟨_, qf, _, hr, ha⟩ => by
          cases qf with | step _ _ => simp [nfa9A] at ha | pair0 => exact nfa9A_count_a_le ⟨k, hk⟩ hv hr)
        (fun v hv _ s hs => hlt_d hv hs (fun h => by
          have := List.count_pos_iff.mpr hs; rw [h] at this; omega) _ List.mem_cons_self)
        (fun _ _ _ => nfa_suffix_after_start_step _ _ (fun _ _ _ => rfl))
        (fun _ _ _ => nfa_suffix_after_start_step _ _ fun q₁ q₂ hst => by cases q₂ with
          | step _ _ => rfl | zero b => cases b with | false => rfl | true => cases q₁ <;> simp [nfa9B] at hst)
        (fun _ _ hp _ _ hs => hlt_d hp (by simp [hs]) (fun h => by
          have := List.count_pos_iff.mpr hs; rw [h] at this; omega) _ List.mem_cons_self) hu0 hut hsig
      exact ih (Nat.le_of_lt hk) u' hu'0 hu't hu'Q
  have h_gam : ∀ k ≤ es.length, ∀ u : ℕ → List (TowerSym ds.length es.length),
      ((nfa9A ds es.length).accepts (u 0) ∨ (nfa9B ds.length es).accepts (u 0)) →
      (∀ i, u i <+ u (i + 1) ∧ ((nfa9A ds es.length).accepts (u i) → (nfa9B ds.length es).accepts (u (i + 1))) ∧
        ((nfa9B ds.length es).accepts (u i) → (nfa9A ds es.length).accepts (u (i + 1)))) →
      (∀ i, InGamma5 k (u i)) → False := by
    intro k hk; induction k with
    | zero =>
      intro u hu0 hut hgam; exact h_sig ds.length (le_refl _) u hu0 hut fun i sym hs => by
        have := hgam i sym hs; cases sym with | b => trivial | a r => exact r.isLt | c _ => omega
    | succ k ih =>
      intro u hu0 hut hgam; let sym : TowerSym ds.length es.length := .c ⟨k, hk⟩
      have hB_le : ∀ v, InGamma5 (k + 1) v → (nfa9B ds.length es).accepts v → v.count sym ≤ es[k] + 1 :=
        fun v hv ⟨_, qf, _, hr, ha⟩ => by
          cases qf with
          | step _ _ => simp [nfa9B] at ha
          | zero b => obtain rfl : b = true := by simpa [nfa9B] using ha
                      exact nfa9B_count_c_le ⟨k, hk⟩ hv hr
      have hbd : ∀ i, (u i).count sym ≤ es[k] + 1 := fun i => by
        rcases tower_even_or_odd_from hu0 hut i with ⟨_, hB⟩ | ⟨hB, _⟩
        · exact le_trans ((hut i).1.count_le sym) (hB_le _ (hgam (i + 1)) hB)
        · exact hB_le _ (hgam i) hB
      obtain ⟨T₀, hT₀⟩ := monotone_bounded_eventually_const (fun t => (hut t).1.count_le sym) hbd
      by_cases hc0 : (u T₀).count sym = 0
      · refine ih (Nat.le_of_lt hk) (fun i => u (T₀ + i))
          (by rcases tower_even_or_odd_from hu0 hut T₀ with ⟨hA, _⟩ | ⟨hB, _⟩ <;> [exact .inl hA; exact .inr hB])
          (fun i => hut (T₀ + i)) (fun i sym' hs => ?_)
        have h1 := hgam (T₀ + i) sym' hs; cases sym' with | b | a _ => exact h1 | c r =>
          exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => by
            have hc := hT₀ (T₀ + i) (by omega); rw [hc0] at hc; have := List.count_pos_iff.mpr hs
            dsimp only [sym] at hc; rw [show r = ⟨k, hk⟩ from Fin.ext h] at this; omega
      · obtain ⟨T₁, _, hT₁_A⟩ : ∃ T₁, T₀ ≤ T₁ ∧ (nfa9A ds es.length).accepts (u T₁) := by
          rcases tower_even_or_odd_from hu0 hut T₀ with ⟨hA, _⟩ | ⟨_, hA⟩
          · exact ⟨T₀, le_refl _, hA⟩
          · exact ⟨T₀ + 1, Nat.le_succ _, hA⟩
        have hpos : ∀ i, 0 < (u (T₁ + i)).count sym := fun i => by
          rw [hT₀ (T₁ + i) (by omega)]; exact Nat.pos_of_ne_zero hc0
        let dec := fun i => (Classical.choose (exists_last_occ_decomp (hpos i)),
          Classical.choose (Classical.choose_spec (exists_last_occ_decomp (hpos i))))
        have hdec : ∀ i, u (T₁ + i) = (dec i).1 ++ sym :: (dec i).2 ∧ (dec i).2.count sym = 0 :=
          fun i => Classical.choose_spec (Classical.choose_spec (exists_last_occ_decomp (hpos i)))
        have hs0_ne : (dec 0).2 ≠ [] := fun hn => by
          have h0eq := (hdec 0).1; rw [hn] at h0eq
          rcases nfa9A_accepts_last (h0eq ▸ hT₁_A) with hnil | ⟨_, ha⟩; cases (dec 0).1 <;> simp at hnil; simp at ha
        have hsub_dec : ∀ i, (dec i).2 <+ (dec (i + 1)).2 := fun i =>
          sublist_after_last_eq (p₀ := (dec i).1) (p₁ := (dec (i + 1)).1)
            (by rw [← (hdec i).1, ← (hdec (i + 1)).1]; exact (hut (T₁ + i)).1) (hdec i).2 (hdec (i + 1)).2
            (by rw [← (hdec i).1, ← (hdec (i + 1)).1, hT₀ (T₁ + i) (by omega), hT₀ (T₁ + (i + 1)) (by omega)])
        have hs_ne : ∀ i, (dec i).2 ≠ [] := fun i => by
          have : (dec 0).2 <+ (dec i).2 := by
            induction i with | zero => exact .refl _ | succ _ ihn => exact ihn.trans (hsub_dec _)
          intro hn; rw [hn] at this; exact hs0_ne (List.sublist_nil.mp this)
        have hdropA : ∀ p s, (nfa9A ds es.length).accepts (p ++ sym :: s) → (nfa9A ds es.length).accepts s :=
          fun _ _ => nfa_suffix_after_start_step _ _ (fun _ _ _ => rfl)
        have hdropB : ∀ p s, s ≠ [] → (nfa9B ds.length es).accepts (p ++ sym :: s) → (nfa9B ds.length es).accepts s :=
          fun p s hsne ⟨_, qf, _, hr, ha⟩ => by
            obtain ⟨_, _, hr2⟩ := (nfa_reaches_append _).mp hr
            rcases (RS59NFA.reaches_cons _ _ _ _ _).mp hr2 with ⟨q₂, _, hrs⟩; refine ⟨q₂, qf, ?_, hrs, ha⟩
            cases q₂ with | step _ _ => rfl | zero b => cases b with | false => rfl | true => cases s with
              | nil => exact absurd rfl hsne
              | cons _ _ => rw [RS59NFA.reaches_cons] at hrs; rcases hrs with ⟨_, hst, _⟩; simp [nfa9B] at hst
        refine ih (Nat.le_of_lt hk) (fun i => (dec i).2) (.inl (hdropA _ _ ((hdec 0).1 ▸ hT₁_A)))
          (fun i => ⟨hsub_dec i, fun hA => ?_, fun hB => ?_⟩) (fun i sym' hs => ?_)
        · rcases tower_even_or_odd_from hu0 hut (T₁ + i) with ⟨_, hB'⟩ | ⟨hB', _⟩
          · exact hdropB _ _ (hs_ne (i + 1)) ((hdec (i + 1)).1 ▸ hB')
          · exact absurd ⟨hA, hdropB _ _ (hs_ne i) ((hdec i).1 ▸ hB')⟩ (hdisj _)
        · rcases tower_even_or_odd_from hu0 hut (T₁ + i) with ⟨hA', _⟩ | ⟨_, hA'⟩
          · exact absurd ⟨hdropA _ _ ((hdec i).1 ▸ hA'), hB⟩ (hdisj _)
          · exact hdropA _ _ ((hdec (i + 1)).1 ▸ hA')
        · have h1 := hgam (T₁ + i) sym' (by
            rw [(hdec i).1]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs))
          cases sym' with | b | a _ => exact h1 | c r =>
            have hc : (dec i).2.count sym = 0 := (hdec i).2
            exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => by
              dsimp only [sym] at hc; have := List.count_pos_iff.mpr hs
              rw [show r = ⟨k, hk⟩ from Fin.ext h] at this; omega
  exact h_gam es.length (le_refl _) w h0 ht fun _ sym _ => by cases sym with | c r => exact r.isLt | _ => trivial

/-- **Raw-Prefix Counterexample (`[HolubMT19-E2]`):**
On `nfa9A [1, 1] 1` and `nfa9B 2 [1]`, prefixes of length `7` (`...c₁`) and `8` (`...c₁ b`) are both accepted
by `nfa9B 2 [1]`, refuting raw-prefix alternation before filtering out `Γ_{m_B}`. -/
theorem rawPrefixCE_thm9 :
    ∃ u : List (TowerSym 2 1), (nfa9B 2 [1]).accepts (u.take 7) ∧ (nfa9B 2 [1]).accepts (u.take 8) ∧
      ¬ IsPrefixTower (nfa9A [1, 1] 1).accepts (nfa9B 2 [1]).accepts ((List.range (u.length + 1)).map u.take) := by
  let a0 : TowerSym 2 1 := .a ⟨0, by decide⟩; let a1 : TowerSym 2 1 := .a ⟨1, by decide⟩
  let c0 : TowerSym 2 1 := .c ⟨0, by decide⟩
  let u : List (TowerSym 2 1) := [.b, a0, .b, a1, .b, a0, c0, .b, a0, .b, a1, .b, a0, .b]
  let q0 : B9State [1] := .step ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 : (nfa9B 2 [1]).accepts (u.take 7) := ⟨q0, .zero true, rfl, by
    dsimp [u, a0, a1, c0]; simp; exact ⟨q0, rfl, q0, rfl, q0, rfl, q0, rfl, q0, rfl, q0, rfl, rfl⟩, rfl⟩
  have h2 : (nfa9B 2 [1]).accepts (u.take 8) := ⟨q0, .zero true, rfl, by
    dsimp [u, a0, a1, c0]; simp
    exact ⟨q0, rfl, q0, rfl, q0, rfl, q0, rfl, q0, rfl, q0, rfl, .zero false, rfl, rfl⟩, rfl⟩
  refine ⟨u, h1, h2, fun htow => ?_⟩
  have h7 := htow.2 7 (by decide); simp only [List.getElem_map, List.getElem_range] at h7
  exact nfa9_disjoint (ds := [1, 1]) (es := [1]) rfl (u.take 8) ⟨h7.2.2 h1, h2⟩

/-- **Holub–Masopust–Thomazo (2019), Theorem 9 (Repaired `[E2]`):**
For `m_A = ds.length ≥ 1`, `m_B = es.length`, `d_i, e_j ≥ 1`, filtering `Γ_{m_B}`-ending prefixes gives a strict
prefix tower of height `2 * ∏(e_j + 1) * (∏(d_i + 1) - 1) + 2` and no infinite subsequence or prefix tower. -/
theorem holubMT19_theorem9 (ds es : List ℕ) (hmA : 1 ≤ ds.length) (hds : ∀ d ∈ ds, 1 ≤ d)
    (hes : ∀ e ∈ es, 1 ≤ e) :
    Fintype.card (A9State ds) = natSum ds + 1 ∧ Fintype.card (B9State es) = natSum es + 2 ∧
    Fintype.card (TowerSym ds.length es.length) = ds.length + es.length + 1 ∧
    (∃ ws : List (List (TowerSym ds.length es.length)),
      IsPrefixTower (nfa9A ds es.length).accepts (nfa9B ds.length es).accepts ws ∧
      ws.length = 2 * natProd (es.map (· + 1)) * (natProd (ds.map (· + 1)) - 1) + 2) ∧
    ¬ HasInfSubseqTower (nfa9A ds es.length).accepts (nfa9B ds.length es).accepts ∧
    ¬ HasInfPrefixTower (nfa9A ds es.length).accepts (nfa9B ds.length es).accepts := by
  obtain ⟨hlen, hne9, _, _, _, hlast9, hBhd9, hAu9, hBub9, htow9⟩ :=
    tower9B_props ds es hmA hds hes es.length (le_refl _)
  simp only [List.take_length] at hlen
  let u9 := (tower9B ds es es.length).1; let ws9 := (tower9B ds es es.length).2; let ws := [] :: (ws9 ++ [u9 ++ [.b]])
  have hA_nil : (nfa9A ds es.length).accepts ([] : List (TowerSym ds.length es.length)) :=
    ⟨.pair0, .pair0, rfl, (RS59NFA.reaches_nil _ _ _).mpr rfl, rfl⟩
  have hB_ws0 : (nfa9B ds.length es).accepts (ws9.head hne9) :=
    ⟨hBhd9.2.2.2.choose, .zero true, hBhd9.2.2.2.choose_spec.2.1, hBhd9.2.2.2.choose_spec.2.2, rfl⟩
  have hB_u9b : (nfa9B ds.length es).accepts (u9 ++ [.b]) :=
    ⟨hBub9.choose, .zero true, hBub9.choose_spec.2.1, hBub9.choose_spec.2.2, rfl⟩
  have hdisj9 : ∀ u, ¬((nfa9B ds.length es).accepts u ∧ (nfa9A ds es.length).accepts u) :=
    fun u ⟨hb, ha⟩ => nfa9_disjoint (ds := ds) (es := es) rfl u ⟨ha, hb⟩
  have htow9' : IsPrefixTower (nfa9B ds.length es).accepts (nfa9A ds es.length).accepts ws9 := by
    simpa only [List.map_id] using isTowerWith_map_of_disj id (fun h => h)
      (fun {w} h => ⟨h.2.2.2.choose, .zero true, h.2.2.2.choose_spec.2.1, h.2.2.2.choose_spec.2.2, rfl⟩)
      (fun {w} h => h.2.2.2) hdisj9 htow9
  have htow : IsPrefixTower (nfa9A ds es.length).accepts (nfa9B ds.length es).accepts ws := by
    refine ⟨fun _ => .inl hA_nil, fun i hi => ?_⟩
    dsimp only [ws] at hi; rw [List.length_cons, List.length_append, List.length_singleton] at hi
    cases i with
    | zero =>
      dsimp only [ws]; rw [List.getElem_cons_zero, List.getElem_cons_succ,
        List.getElem_append_left (List.length_pos_of_ne_nil hne9), ← List.head_eq_getElem_zero hne9]
      exact ⟨List.nil_prefix, fun _ => hB_ws0, fun h => absurd ⟨hA_nil, h⟩ (nfa9_disjoint (ds := ds) (es := es) rfl [])⟩
    | succ i =>
      by_cases hil : i + 1 < ws9.length
      · simp only [ws, List.getElem_cons_succ, List.getElem_append_left (by omega : i < ws9.length),
          List.getElem_append_left hil]
        have h2 := htow9'.2 i hil; exact ⟨h2.1, h2.2.2, h2.2.1⟩
      · obtain rfl : i = ws9.length - 1 := by omega
        have hlt1 : ws9.length - 1 < ws9.length := Nat.sub_lt (List.length_pos_of_ne_nil hne9) one_pos
        have hl_ws : ws9[ws9.length - 1] = u9 := by simpa [List.getLast_eq_getElem] using hlast9
        have hlen_app : ws9.length - 1 + 1 < (ws9 ++ [u9 ++ [TowerSym.b]]).length := by simp; omega
        have hr_ws : (ws9 ++ [u9 ++ [TowerSym.b]])[ws9.length - 1 + 1]'hlen_app = u9 ++ [.b] := by
          simp [List.getElem_append_right (by omega : ws9.length ≤ ws9.length - 1 + 1),
            Nat.sub_eq_zero_of_le (by omega : ws9.length - 1 + 1 ≤ ws9.length)]
        simp only [ws, List.getElem_cons_succ, List.getElem_append_left hlt1, hl_ws, hr_ws]
        exact ⟨List.prefix_append _ _, fun _ => hB_u9b,
          fun hB => absurd ⟨hAu9, hB⟩ (nfa9_disjoint (ds := ds) (es := es) rfl u9)⟩
  have hPpos : 1 ≤ natProd (ds.map (· + 1)) := natProd_succ_pos ds
  have hcalc : ws.length = 2 * natProd (es.map (· + 1)) * (natProd (ds.map (· + 1)) - 1) + 2 := by
    dsimp only [ws, ws9]; rw [List.length_cons, List.length_append, List.length_singleton, hlen,
      show 2 * natProd (ds.map (· + 1)) - 2 = 2 * (natProd (ds.map (· + 1)) - 1) by omega]; ring
  exact ⟨card_a9State ds, card_b9State es, card_towerSym _ _, ⟨ws, htow, hcalc⟩,
    fun ⟨w, h0, ht⟩ => noInfTower9 ds es w h0 ht,
    fun hinf => noInfTower9 ds es _ (hasInfPrefixTower_to_subseqTower hinf).choose_spec.1
      (hasInfPrefixTower_to_subseqTower hinf).choose_spec.2⟩

private theorem rep_ones_props (m : ℕ) :
    natSum (List.replicate m 1) = m ∧ natProd ((List.replicate m 1).map (· + 1)) = 2 ^ m := by
  induction m with
  | zero => simp [natSum, natProd]
  | succ _ ihm => simp only [List.replicate_succ, natSum, List.map_cons, natProd, ihm.1, ihm.2, Nat.pow_succ]
                  exact ⟨by omega, by ring⟩

/-- **Holub–Masopust–Thomazo (2019), Corollary 10 (`[E2]`):**
For `n₁, n₂ ≥ 2`, `n₁`- and `n₂`-state NFAs over `n₁ + n₂ - 2` letters have a prefix tower of height
`2 ^ (n₁ + n₂ - 2) - 2 ^ (n₂ - 1) + 2` and no infinite tower. -/
theorem holubMT19_corollary10 {n₁ n₂ : ℕ} (hn1 : 2 ≤ n₁) (hn2 : 2 ≤ n₂) :
    ∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
      (A : RS59NFA Q₀ α) (B : RS59NFA Q₁ α) (ws : List (List α)),
      Fintype.card Q₀ = n₁ ∧ Fintype.card Q₁ = n₂ ∧ Fintype.card α = n₁ + n₂ - 2 ∧
      IsPrefixTower A.accepts B.accepts ws ∧ ws.length = 2 ^ (n₁ + n₂ - 2) - 2 ^ (n₂ - 1) + 2 ∧
      ¬ HasInfSubseqTower A.accepts B.accepts ∧ ¬ HasInfPrefixTower A.accepts B.accepts := by
  let ds := List.replicate (n₁ - 1) 1; let es := List.replicate (n₂ - 2) 1
  obtain ⟨hca, hcb, hcs, ⟨ws, htow, hlen⟩, hno1, hno2⟩ := holubMT19_theorem9 ds es (by simp [ds]; omega)
    (fun d hd => by rw [(List.mem_replicate.mp hd).2]) (fun e he => by rw [(List.mem_replicate.mp he).2])
  refine ⟨A9State ds, B9State es, TowerSym ds.length es.length, inferInstance, inferInstance, inferInstance,
    nfa9A ds es.length, nfa9B ds.length es, ws, by rw [hca, (rep_ones_props _).1]; omega,
    by rw [hcb, (rep_ones_props _).1]; omega, by rw [hcs]; simp [ds, es]; omega, htow, ?_, hno1, hno2⟩
  rw [hlen, (rep_ones_props (n₂ - 2)).2, (rep_ones_props (n₁ - 1)).2]
  have hpow1 : 1 ≤ 2 ^ (n₁ - 1) := Nat.one_le_pow _ _ (by omega)
  have hpow2 : 2 ^ (n₂ - 1) = 2 * 2 ^ (n₂ - 2) := by
    rw [show n₂ - 1 = (n₂ - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [show n₁ + n₂ - 2 = (n₁ - 1) + (n₂ - 2) + 1 by omega, Nat.pow_succ, Nat.pow_add, hpow2, Nat.mul_sub_left_distrib,
    show 2 * 2 ^ (n₂ - 2) * 2 ^ (n₁ - 1) = 2 ^ (n₁ - 1) * 2 ^ (n₂ - 2) * 2 by ring]
  have : 2 ^ (n₂ - 2) * 2 ≤ 2 ^ (n₁ - 1) * 2 ^ (n₂ - 2) * 2 :=
    Nat.mul_le_mul_right 2 (Nat.le_mul_of_pos_left _ hpow1); omega

/-- **Holub–Masopust–Thomazo (2019), Corollary 11 (`2^n` Prefix Tower vs 2-State DFA):**
For `n ≥ 2`, an `n`-state NFA and a `2`-state total `RS59DFA` over `n` letters admit a prefix tower of height
`2 ^ n` and no infinite subsequence or prefix tower. -/
theorem holubMT19_corollary11 {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Q₀ Q₁ α : Type) (_ : Fintype Q₀) (_ : Fintype Q₁) (_ : Fintype α)
      (A : RS59NFA Q₀ α) (B : RS59DFA Q₁ α) (ws : List (List α)),
      Fintype.card Q₀ = n ∧ Fintype.card Q₁ = 2 ∧ Fintype.card α = n ∧
      IsPrefixTower A.accepts B.accepts ws ∧ ws.length = 2 ^ n ∧
      ¬ HasInfSubseqTower A.accepts B.accepts ∧ ¬ HasInfPrefixTower A.accepts B.accepts := by
  let ds := List.replicate (n - 1) 1
  obtain ⟨hca, _, hcs, ⟨ws, htow, hlen⟩, hno1, hno2⟩ := holubMT19_theorem9 ds [] (by simp [ds]; omega)
    (fun d hd => by rw [(List.mem_replicate.mp hd).2]) (fun _ h => by cases h)
  let A' := nfa9A ds 0; let B' := dfa9B ds.length
  have hiff : ∀ w, B'.accepts w ↔ (nfa9B ds.length []).accepts w := dfa9B_accepts_iff _
  have htow' := isTowerWith_map_of_disj id (fun h => h) (fun {u} h => h) (fun {u} => (hiff u).mpr)
    (fun u ⟨ha, hb⟩ => nfa9_disjoint (ds := ds) (es := []) rfl u ⟨ha, (hiff u).mp hb⟩) htow
  refine ⟨A9State ds, Bool, TowerSym ds.length 0, inferInstance, inferInstance, inferInstance,
    A', B', ws, by rw [hca, (rep_ones_props _).1]; omega, Fintype.card_bool,
    by rw [show (0 : ℕ) = ([] : List ℕ).length from rfl, hcs]; simp [ds]; omega, by simpa using htow', ?_,
    fun hinf => hno1 (hasInfTowerWith_map_of_disj id (fun h => h) (fun {u} h => h) (fun {u} => (hiff u).mp)
      (fun u ⟨ha, hb⟩ => nfa9_disjoint (ds := ds) (es := []) rfl u ⟨ha, hb⟩) hinf),
    fun hinf => hno2 (hasInfTowerWith_map_of_disj id (fun h => h) (fun {u} h => h) (fun {u} => (hiff u).mp)
      (fun u ⟨ha, hb⟩ => nfa9_disjoint (ds := ds) (es := []) rfl u ⟨ha, hb⟩) hinf)⟩
  rw [hlen, (rep_ones_props (n - 1)).2]; simp only [List.map_nil, natProd, Nat.mul_one]
  have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have hn2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]; rw [Nat.pow_succ, Nat.mul_comm]
  omega

end PNP.HolubMT19

