/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GJL18SlidingWindowModelCore
import PNP.GJL18SubLogSpaceRegularityTheorem
import PNP.GJL18CFLSpectrumAndOneCounterTheorem

/-!
# Sliding Windows over Context-Free Languages: Complete Spectrum, One-Counter Languages, and Atlas

This module completes the formalization of:

- Moses Ganardi, Artur Jeż, and Markus Lohrey, *"Sliding Windows over Context-Free Languages"*,
  in *43rd International Symposium on Mathematical Foundations of Computer Science (MFCS 2018)*,
  *LIPIcs* Vol. 117, Art. 15, pp. 15:1–15:15 (2018), `doi:10.4230/LIPIcs.MFCS.2018.15`.

## Main Definitions and Results

1. **One-Counter LBA Spectrum (`Section 1`, `Theorem 9`):** Local 5-cell transition mismatch
   recognizer (`localMismatchOCA`), non-palindrome suffix recognizer (`nonPalSuffixOCA`), full
   10-case one-counter recognition of `lbaComplLang M t` (`lbaComplLang_isOCALang`), unique-suffix
   streaming congruence, and **Theorem 9** (`gjl18_theorem9_lba_spectrum`).
2. **Odometer LBA Hierarchy (`Section 2`, `Theorem 10`):** Explicit `c = 1`, `c = 2`, and
   `(c - 2)`-track unary odometer LBAs running in exact monotone time `Θ(k^{c-1})`, establishing
   one-counter languages with `FL(n) ∈ O(n^{1/c}) \ o(n^{1/c})` and `VL(n) ∈ Θ(n^{1/c})` for
   every `c ≥ 1` (`gjl18_theorem10_one_counter_hierarchy`).
3. **Deterministic Finite-Turn One-Counter Languages (`Section 3`, `Lemmas 11 & 14`, `Cor 13`,
   `Theorems 15–16`):** Real-time 1-turn `DetOCA` for `L5` and `K5`, real-time 3-turn `DetOCA`
   for `rev(L')`, relevant-block exponential doubling (**Lemma 11**, **Corollary 13**), fixed-size
   `O(log n)` streaming with full-window expiration and dual-block promotion guards (**Lemma 14**),
   fixed-size `Θ((log n)^2)` for `K5 = L5 c^*` (**Theorem 15**), and variable-size `O((log n)^2)`
   with `$`-reset handling plus fixed-size `∉ o((log n)^2)` for `L'` (**Theorem 16**).
4. **Unified Paper Atlas and Concrete Witnesses (`Section 4`):** Single-entry package
   `GJL18SlidingWindowCFLPackage` and theorem `gjl18_sliding_window_cfl_atlas` bundling 100% of
   GJL18 (`Lemmas 1, 5–8, 11–12, 14`, `Corollary 13`, `Theorems 2–4, 9–10, 15–16`), together with
   kernel-checked concrete witnesses for arrangements, dual-block promotion, full-window
   expiration, relevant-block pruning, `$`-reset, non-monotonicity, and `Theorem 4` sharpness.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace PNP.GJL18SlidingWindowCFLAtlas

open PNP.CS63DyckAndCFGCore
open PNP.GJL18SlidingWindowModelCore
open PNP.GJL18SubLogSpaceRegularityTheorem
open PNP.GJL18CFLSpectrumAndOneCounterTheorem
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Local-Mismatch / Non-Palindrome Recognizers and `Theorem 9` -/

section LBAOneCounterAndTheorem9

/-- Local 5-cell mirrored mismatch predicate between adjacent blocks `u` and `v`. -/
def LocalBad {α β : Type} (getA getB : α → Option β)
    (bad : Option β → Option β → β → Option β → Option β → β → Bool)
    (u v : List α) : Prop :=
  ∃ (p : ℕ) (hp : p < u.length) (hv : u.length - 1 - p < v.length) (m y : β),
    getA (u[p]'hp) = some m ∧ getB (v[u.length - 1 - p]'hv) = some y ∧
    bad ((if 2 ≤ p then u[p - 2]? else none).bind getA)
        ((if 1 ≤ p then u[p - 1]? else none).bind getA)
        m (u[p + 1]?.bind getA) (u[p + 2]?.bind getA) y = true

/-- Control states for the zero-`ε` local 5-cell mismatch one-counter automaton (Errors 8 & 9). -/
inductive LocalErrState (β : Type) : Type
  -- Skipping prefix at counter `0`, tracking whether previous symbol satisfied `isA`.
  | skip (prevIsA : Bool)
  -- Inside maximal `isA`-block at counter `0`, tracking 2-symbol lookbehind `(ll, l)`.
  | inA (ll l : Option β)
  -- Froze `m` at counter `0`; `0` symbols of `u` read after `m`.
  | after0 (ll l : Option β) (m : β)
  -- Froze `m` and read `r` at counter `1`; `rr` not yet read.
  | after1 (ll l : Option β) (m r : β)
  -- Counting remaining symbols of `u` after `(r, rr)` at counter `≥ 2`.
  | after2 (ll l : Option β) (m r : β) (rr : Option β)
  -- Decrementing through `v` until counter reaches `0` to inspect `v[u.length - 1 - p]`.
  | inB (ll l : Option β) (m : β) (r rr : Option β)
  -- Mismatch detected; skip remaining input to EOF at counter `0` and accept.
  | acc
  deriving DecidableEq

/-- `Fintype` instance on `LocalErrState β` via explicit surjection from a finite sum type. -/
instance localErrStateFintype {β : Type} [Fintype β] [DecidableEq β] :
    Fintype (LocalErrState β) := by
  let S :=
    Bool ⊕ (Option β × Option β) ⊕ (Option β × Option β × β) ⊕
    (Option β × Option β × β × β) ⊕ (Option β × Option β × β × β × Option β) ⊕
    (Option β × Option β × β × Option β × Option β) ⊕ Unit
  let f : S → LocalErrState β := fun x =>
    match x with
    | .inl b => .skip b
    | .inr (.inl (ll, l)) => .inA ll l
    | .inr (.inr (.inl (ll, l, m))) => .after0 ll l m
    | .inr (.inr (.inr (.inl (ll, l, m, r)))) => .after1 ll l m r
    | .inr (.inr (.inr (.inr (.inl (ll, l, m, r, rr))))) => .after2 ll l m r rr
    | .inr (.inr (.inr (.inr (.inr (.inl (ll, l, m, r, rr)))))) => .inB ll l m r rr
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .acc
  exact Fintype.ofSurjective f (by
    intro y; cases y with
    | skip b => exact ⟨.inl b, rfl⟩
    | inA ll l => exact ⟨.inr (.inl (ll, l)), rfl⟩
    | after0 ll l m => exact ⟨.inr (.inr (.inl (ll, l, m))), rfl⟩
    | after1 ll l m r => exact ⟨.inr (.inr (.inr (.inl (ll, l, m, r)))), rfl⟩
    | after2 ll l m r rr => exact ⟨.inr (.inr (.inr (.inr (.inl (ll, l, m, r, rr))))), rfl⟩
    | inB ll l m r rr => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (ll, l, m, r, rr)))))), rfl⟩
    | acc => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr ()))))), rfl⟩)

/-- Zero-`ε` one-counter automaton recognizing `HasMaximalBlockPair isA isB (LocalBad ...)`
(handles both Error 8 and Error 9 of GJL18 Theorem 9). -/
noncomputable def localMismatchOCA {α β : Type} [Fintype α] [Fintype β]
    (isA isB : α → Bool) (getA getB : α → Option β)
    (bad : Option β → Option β → β → Option β → Option β → β → Bool) :
    OCA (LocalErrState β) α where
  start := .skip false
  accept := fun s => match s with | .acc => true | _ => false
  rules :=
    let as : List α := Finset.univ.toList; let bs : List β := Finset.univ.toList
    let obs : List (Option β) := Finset.univ.toList
    as.flatMap fun a =>
      [{ src := .skip false, onPos := false, sym := some a, op := .stay, dst := .skip (isA a) },
       { src := .skip true, onPos := false, sym := some a, op := .stay, dst := .skip (isA a) },
       { src := .acc, onPos := false, sym := some a, op := .stay, dst := .acc }] ++
      (if isA a = true then
        (match getA a with
         | none => []
         | some x =>
            [{ src := .skip false, onPos := false, sym := some a, op := .stay, dst := .inA none (some x) },
             { src := .skip false, onPos := false, sym := some a, op := .stay, dst := .after0 none none x }] ++
            (obs.flatMap fun ll => obs.flatMap fun l =>
              [{ src := .inA ll l, onPos := false, sym := some a, op := .stay, dst := .inA l (some x) },
               { src := .inA ll l, onPos := false, sym := some a, op := .stay, dst := .after0 ll l x }] ++
              (bs.flatMap fun m =>
                [{ src := .after0 ll l m, onPos := false, sym := some a, op := .inc, dst := .after1 ll l m x }] ++
                (bs.flatMap fun r =>
                  [{ src := .after1 ll l m r, onPos := true, sym := some a, op := .inc,
                     dst := .after2 ll l m r (some x) }] ++
                  (obs.map fun rr =>
                    { src := .after2 ll l m r rr, onPos := true, sym := some a, op := .inc,
                      dst := .after2 ll l m r rr })))))
       else []) ++
      (if isB a = true then
        obs.flatMap fun ll => obs.flatMap fun l => bs.flatMap fun m =>
          (match getB a with
           | some y =>
              if bad ll l m none none y = true then
                [{ src := .after0 ll l m, onPos := false, sym := some a, op := .stay, dst := .acc }]
              else []
           | none => []) ++
          (bs.flatMap fun r =>
            [{ src := .after1 ll l m r, onPos := true, sym := some a, op := .dec,
               dst := .inB ll l m (some r) none }] ++
            (obs.map fun rr =>
              { src := .after2 ll l m r rr, onPos := true, sym := some a, op := .dec,
                dst := .inB ll l m (some r) rr })) ++
          (obs.flatMap fun r => obs.flatMap fun rr =>
            { src := .inB ll l m r rr, onPos := true, sym := some a, op := .dec, dst := .inB ll l m r rr } ::
            (match getB a with
             | some y =>
                if bad ll l m r rr y = true then
                  [{ src := .inB ll l m r rr, onPos := false, sym := some a, op := .stay, dst := .acc }]
                else []
             | none => []))
       else [])

/-- Soundness & completeness of `localMismatchOCA` (Errors 8 & 9): recognizes exactly
`HasMaximalBlockPair isA isB (LocalBad getA getB bad)`. -/
theorem localMismatchOCA_lang {α β : Type} [Fintype α] [Fintype β]
    (isA isB : α → Bool) (getA getB : α → Option β)
    (hdisj : ∀ x, isB x = true → isA x = false)
    (hgetA : ∀ x, isA x = true → (getA x).isSome)
    (bad : Option β → Option β → β → Option β → Option β → β → Bool) :
    (localMismatchOCA isA isB getA getB bad).lang =
      HasMaximalBlockPair isA isB (LocalBad getA getB bad) := by
  let A := localMismatchOCA isA isB getA getB bad
  have hmemA : ∀ a : α, a ∈ (Finset.univ : Finset α).toList :=
    fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have hmemB : ∀ b : β, b ∈ (Finset.univ : Finset β).toList :=
    fun b => Finset.mem_toList.mpr (Finset.mem_univ b)
  have hmemO : ∀ o : Option β, o ∈ (Finset.univ : Finset (Option β)).toList :=
    fun o => Finset.mem_toList.mpr (Finset.mem_univ o)
  have hsound : ∀ {k q₁ c₁ w q₂ c₂}, OCAReachFloor A 0 k q₁ c₁ w q₂ c₂ →
      q₂ = .acc → c₂ = 0 →
      match q₁ with
      | .acc => True
      | .inB ll l m r rr =>
          let v := w.takeWhile isB
          ∃ (hv : c₁ < v.length) (y : β), getB (v[c₁]'hv) = some y ∧ bad ll l m r rr y = true
      | .after2 ll l m r rr =>
          1 ≤ c₁ ∧
          let u₂ := w.takeWhile isA; let v := (w.dropWhile isA).takeWhile isB
          ∃ (hv : c₁ + u₂.length < v.length) (y : β),
            getB (v[c₁ + u₂.length]'hv) = some y ∧ bad ll l m (some r) rr y = true
      | .after1 ll l m r =>
          1 ≤ c₁ ∧
          let u₂ := w.takeWhile isA; let v := (w.dropWhile isA).takeWhile isB
          ∃ (hv : c₁ + u₂.length < v.length) (y : β), getB (v[c₁ + u₂.length]'hv) = some y ∧
            bad ll l m (some r) (u₂[0]?.bind getA) y = true
      | .after0 ll l m =>
          c₁ = 0 ∧
          let u₂ := w.takeWhile isA; let v := (w.dropWhile isA).takeWhile isB
          ∃ (hv : u₂.length < v.length) (y : β), getB (v[u₂.length]'hv) = some y ∧
            bad ll l m (u₂[0]?.bind getA) (u₂[1]?.bind getA) y = true
      | .inA ll l =>
          c₁ = 0 ∧
          let u₁ := w.takeWhile isA; let v := (w.dropWhile isA).takeWhile isB
          ∃ (p : ℕ) (hp : p < u₁.length) (hv : u₁.length - 1 - p < v.length) (m y : β),
            getA (u₁[p]'hp) = some m ∧ getB (v[u₁.length - 1 - p]'hv) = some y ∧
            bad (if p = 0 then ll else if p = 1 then l else (u₁[p - 2]?).bind getA)
                (if p = 0 then l else (u₁[p - 1]?).bind getA)
                m (u₁[p + 1]?.bind getA) (u₁[p + 2]?.bind getA) y = true
      | .skip prev =>
          c₁ = 0 ∧
          ∃ pre u v suf, w = pre ++ u ++ v ++ suf ∧
            1 ≤ u.length ∧ (∀ x ∈ u, isA x = true) ∧
            (∀ x, pre.getLast? = some x → isA x = false) ∧
            (pre = [] → prev = false) ∧
            1 ≤ v.length ∧ (∀ x ∈ v, isB x = true) ∧
            (∀ x, suf.head? = some x → isB x = false) ∧
            LocalBad getA getB bad u v := by
    intro k q₁ c₁ w q₂ c₂ hrun hq₂ hc₂
    induction hrun with
    | @refl q c _ => subst hq₂; trivial
    | @step k' q₁ q₂' q₃ c₁ c₂' c₃ w₁ w₂ _ hs _ ih =>
        have hih := ih hq₂ hc₂; obtain ⟨r, hr, hsrc, hdst, hguard, hop, hsym⟩ := hs
        have getPos : r.onPos = true → 1 ≤ c₁ := fun h1 => by
          rcases hguard with ⟨h0, _⟩ | ⟨_, hc⟩ <;> first | exact hc | (rw [h1] at h0; cases h0)
        have getZero : r.onPos = false → c₁ = 0 := fun h0 => by
          rcases hguard with ⟨_, hc⟩ | ⟨h1, _⟩ <;> first | exact hc | (rw [h0] at h1; cases h1)
        have getInc : r.op = .inc → c₂' = c₁ + 1 := fun hi => by
          rcases hop with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | (rw [hi] at h; cases h)
        have getStay : r.op = .stay → c₂' = c₁ := fun hs' => by
          rcases hop with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | (rw [hs'] at h; cases h)
        have getDec : r.op = .dec → c₁ = c₂' + 1 := fun hd => by
          rcases hop with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | (rw [hd] at h; cases h)
        simp only [A, localMismatchOCA, List.mem_flatMap, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hr
        obtain ⟨a, _, hr1⟩ := hr; rcases hr1 with ((rfl | rfl | rfl) | hA) | hB
        · -- `skip false → skip (isA a)`
          dsimp only at hsrc hdst; subst hsrc; subst hdst
          rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
          obtain ⟨_, pre, u, v, suf, hw2, hu1, huA, hpreLast, hpreNil, hv1, hvB, hsuf, hbad⟩ := hih
          refine ⟨rfl, a :: pre, u, v, suf, by simp [hw2], hu1, huA, ?_, by simp, hv1, hvB, hsuf, hbad⟩
          intro x hx; cases pre with
          | nil => simp at hx; subst hx; exact hpreNil rfl
          | cons b pre' => rw [List.getLast?_cons_cons] at hx; exact hpreLast x hx
        · -- `skip true → skip (isA a)`
          dsimp only at hsrc hdst; subst hsrc; subst hdst
          rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
          obtain ⟨_, pre, u, v, suf, hw2, hu1, huA, hpreLast, hpreNil, hv1, hvB, hsuf, hbad⟩ := hih
          refine ⟨rfl, a :: pre, u, v, suf, by simp [hw2], hu1, huA, ?_, by simp, hv1, hvB, hsuf, hbad⟩
          intro x hx; cases pre with
          | nil => simp at hx; subst hx; exact hpreNil rfl
          | cons b pre' => rw [List.getLast?_cons_cons] at hx; exact hpreLast x hx
        · -- `acc → acc`
          dsimp only at hsrc; subst hsrc; trivial
        · -- `isA a = true` rules
          split_ifs at hA with haA
          · cases hga : getA a with
            | none => rw [hga] at hA; simp at hA
            | some x =>
                rw [hga] at hA
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                  List.mem_flatMap, List.mem_map] at hA
                rcases hA with (rfl | rfl) | ⟨ll, _, l, _, (rfl | rfl) |
                    ⟨m, _, rfl | ⟨rv, _, rfl | ⟨rr, _, rfl⟩⟩⟩⟩
                · -- `skip false → inA none (some x)`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                  obtain ⟨_, p, hp, hv, m, y, hm, hy, hbad⟩ := hih
                  let u := a :: w₂.takeWhile isA; let v := (w₂.dropWhile isA).takeWhile isB
                  refine ⟨rfl, [], u, v, (w₂.dropWhile isA).dropWhile isB,
                    by simp [u, v, List.append_assoc, List.takeWhile_append_dropWhile],
                    by simp [u], ?_, by simp, fun _ => rfl, by dsimp only [v]; omega,
                    fun z hz => mem_takeWhile_true hz, fun z hz => head?_dropWhile_false isB _ hz, ?_⟩
                  · intro z hz; simp only [u, List.mem_cons] at hz
                    rcases hz with rfl | hz'; exact haA; exact mem_takeWhile_true hz'
                  · refine ⟨p + 1, by simp [u]; omega, by simp [u, v]; omega, m, y, by simpa [u] using hm,
                      by simpa [u, v, Nat.sub_sub, Nat.add_comm 1] using hy, ?_⟩
                    have hll : (if 2 ≤ p + 1 then u[p + 1 - 2]? else none).bind getA =
                        (if p = 0 then none else if p = 1 then some x else
                          (w₂.takeWhile isA)[p - 2]?.bind getA) := by
                      cases p with
                      | zero => simp
                      | succ p' =>
                          cases p' with
                          | zero => simp [u, hga]
                          | succ p'' => simp [u]
                    have hl : (if 1 ≤ p + 1 then u[p + 1 - 1]? else none).bind getA =
                        (if p = 0 then some x else (w₂.takeWhile isA)[p - 1]?.bind getA) := by
                      cases p with
                      | zero => simp [u, hga]
                      | succ p' => simp [u]
                    rw [hll, hl]; simpa [u] using hbad
                · -- `skip false → after0 none none x`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                  obtain ⟨_, hv, y, hy, hbad⟩ := hih
                  let u := a :: w₂.takeWhile isA; let v := (w₂.dropWhile isA).takeWhile isB
                  refine ⟨rfl, [], u, v, (w₂.dropWhile isA).dropWhile isB,
                    by simp [u, v, List.append_assoc, List.takeWhile_append_dropWhile],
                    by simp [u], ?_, by simp, fun _ => rfl, by dsimp only [v]; omega,
                    fun z hz => mem_takeWhile_true hz, fun z hz => head?_dropWhile_false isB _ hz,
                    ⟨0, by simp [u], by simpa [u, v] using hv, x, y, by simp [u, hga],
                      by simpa [u, v] using hy, by simpa [u] using hbad⟩⟩
                  intro z hz; simp only [u, List.mem_cons] at hz
                  rcases hz with rfl | hz'; exact haA; exact mem_takeWhile_true hz'
                · -- `inA ll l → inA l (some x)`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                  obtain ⟨_, p, hp, hv, m, y, hm, hy, hbad⟩ := hih
                  refine ⟨rfl, p + 1, by simp [takeWhile_cons_of_true haA]; omega,
                    by simp [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA]; omega,
                    m, y, by simpa [takeWhile_cons_of_true haA] using hm,
                    by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA,
                      Nat.sub_sub, Nat.add_comm 1] using hy, ?_⟩
                  simp only [List.singleton_append, takeWhile_cons_of_true haA]
                  cases p with
                  | zero => simpa [hga] using hbad
                  | succ p' =>
                      cases p' with
                      | zero => simpa [hga] using hbad
                      | succ p'' => simpa using hbad
                · -- `inA ll l → after0 ll l x`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  rw [ocaStep_elim_some rfl hsym, getZero rfl, getStay rfl] at *
                  obtain ⟨_, hv, y, hy, hbad⟩ := hih; refine ⟨rfl, 0, by simp [takeWhile_cons_of_true haA],
                    by simp [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA]; exact hv,
                    x, y, by simp [takeWhile_cons_of_true haA, hga],
                    by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA] using hy,
                    by simpa [takeWhile_cons_of_true haA] using hbad⟩
                · -- `after0 ll l m → after1 ll l m x`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  rw [ocaStep_elim_some rfl hsym, getZero rfl, getInc rfl] at *
                  obtain ⟨_, hv, y, hy, hbad⟩ := hih
                  refine ⟨rfl, by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA,
                      Nat.add_comm] using hv, y,
                    by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA, Nat.add_comm] using hy,
                    by simp only [List.singleton_append, takeWhile_cons_of_true haA,
                      List.getElem?_cons_zero, Option.bind_some, hga]; exact hbad⟩
                · -- `after1 ll l m rv → after2 ll l m rv (some x)`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getInc rfl] at *
                  obtain ⟨_, hv, y, hy, hbad⟩ := hih
                  refine ⟨hc1, by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA,
                      Nat.add_assoc, Nat.add_comm 1] using hv, y,
                    by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA,
                      Nat.add_assoc, Nat.add_comm 1] using hy,
                    by simp only [List.singleton_append, takeWhile_cons_of_true haA,
                      List.getElem?_cons_zero, Option.bind_some, hga]; exact hbad⟩
                · -- `after2 ll l m rv rr → after2 ll l m rv rr`
                  dsimp only at hsrc hdst; subst hsrc; subst hdst
                  have hc1 := getPos rfl; rw [ocaStep_elim_some rfl hsym, getInc rfl] at *
                  obtain ⟨_, hv, y, hy, hbad⟩ := hih
                  refine ⟨hc1, by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA,
                      Nat.add_assoc, Nat.add_comm 1] using hv, y,
                    by simpa [takeWhile_cons_of_true haA, dropWhile_cons_of_true haA,
                      Nat.add_assoc, Nat.add_comm 1] using hy, hbad⟩
          · simp at hA
        · -- `isB a = true` rules
          split_ifs at hB with haB
          · have haNA := hdisj a haB
            simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil,
              or_false, List.mem_map] at hB
            obtain ⟨ll, _, l, _, m, _, (hB0 | ⟨rv, _, rfl | ⟨rr, _, rfl⟩⟩) | ⟨rv, _, rr, _, rfl | hBEnd⟩⟩ := hB
            · -- `after0 ll l m → acc` (mismatch at `v[0]`)
              cases hgb : getB a with
              | none => rw [hgb] at hB0; simp at hB0
              | some y =>
                  rw [hgb] at hB0; dsimp only at hB0
                  split_ifs at hB0 with hbad
                  · simp only [List.mem_singleton] at hB0; subst hB0
                    dsimp only at hsrc hdst; subst hsrc; rw [ocaStep_elim_some rfl hsym, getZero rfl]
                    refine ⟨rfl, by simp [takeWhile_cons_of_false haNA, dropWhile_cons_of_false haNA,
                      takeWhile_cons_of_true haB], y,
                      by simp [takeWhile_cons_of_false haNA, dropWhile_cons_of_false haNA,
                        takeWhile_cons_of_true haB, hgb],
                      by simpa [takeWhile_cons_of_false haNA] using hbad⟩
                  · simp at hB0
            · -- `after1 ll l m rv → inB ll l m (some rv) none`
              dsimp only at hsrc hdst; subst hsrc; subst hdst; have hc1 := getPos rfl; have hdec := getDec rfl
              rw [ocaStep_elim_some rfl hsym] at *
              obtain ⟨hv, y, hy, hbad⟩ := hih
              refine ⟨hc1, by simp [takeWhile_cons_of_false haNA, dropWhile_cons_of_false haNA,
                takeWhile_cons_of_true haB]; omega, y, ?_, by simpa [takeWhile_cons_of_false haNA] using hbad⟩
              simp only [List.singleton_append, takeWhile_cons_of_false haNA,
                dropWhile_cons_of_false haNA, takeWhile_cons_of_true haB, List.length_nil,
                Nat.add_zero, hdec, List.getElem_cons_succ]
              exact hy
            · -- `after2 ll l m rv rr → inB ll l m (some rv) rr`
              dsimp only at hsrc hdst; subst hsrc; subst hdst; have hc1 := getPos rfl; have hdec := getDec rfl
              rw [ocaStep_elim_some rfl hsym] at *
              obtain ⟨hv, y, hy, hbad⟩ := hih
              refine ⟨hc1, by simp [takeWhile_cons_of_false haNA, dropWhile_cons_of_false haNA,
                takeWhile_cons_of_true haB]; omega, y, ?_, hbad⟩
              simp only [List.singleton_append, takeWhile_cons_of_false haNA,
                dropWhile_cons_of_false haNA, takeWhile_cons_of_true haB, List.length_nil,
                Nat.add_zero, hdec, List.getElem_cons_succ]
              exact hy
            · -- `inB → inB` (decrement)
              dsimp only at hsrc hdst; subst hsrc; subst hdst; have hc1 := getPos rfl; have hdec := getDec rfl
              rw [ocaStep_elim_some rfl hsym] at *
              obtain ⟨hv, y, hy, hbad⟩ := hih; refine ⟨by simp [takeWhile_cons_of_true haB]; omega, y, ?_, hbad⟩
              simp only [List.singleton_append, takeWhile_cons_of_true haB, hdec, List.getElem_cons_succ]; exact hy
            · -- `inB → acc` (mismatch at `c = 0`)
              cases hgb : getB a with
              | none => rw [hgb] at hBEnd; simp at hBEnd
              | some y =>
                  rw [hgb] at hBEnd; dsimp only at hBEnd
                  split_ifs at hBEnd with hbad
                  · simp only [List.mem_singleton] at hBEnd; subst hBEnd
                    dsimp only at hsrc; subst hsrc; rw [ocaStep_elim_some rfl hsym, getZero rfl]
                    refine ⟨by simp [takeWhile_cons_of_true haB], y,
                      by simp [takeWhile_cons_of_true haB, hgb], hbad⟩
                  · simp at hBEnd
          · simp at hB
  let bsL : List β := Finset.univ.toList; let obsL : List (Option β) := Finset.univ.toList
  have ruleBase : ∀ {r : OCARule (LocalErrState β) α} (a : α),
      r ∈ [OCARule.mk (.skip false) false (some a) .stay (.skip (isA a)),
           OCARule.mk (.skip true) false (some a) .stay (.skip (isA a)),
           OCARule.mk .acc false (some a) .stay .acc] → r ∈ A.rules := fun a hr =>
    List.mem_flatMap.mpr ⟨a, hmemA a, List.mem_append_left _ (List.mem_append_left _ hr)⟩
  have ruleInA : ∀ {r : OCARule (LocalErrState β) α} (a : α) (x : β), isA a = true → getA a = some x →
      r ∈ ([OCARule.mk (.skip false) false (some a) .stay (.inA none (some x)),
            OCARule.mk (.skip false) false (some a) .stay (.after0 none none x)] ++
           (obsL.flatMap fun ll => obsL.flatMap fun l =>
             [OCARule.mk (.inA ll l) false (some a) .stay (.inA l (some x)),
              OCARule.mk (.inA ll l) false (some a) .stay (.after0 ll l x)] ++
             (bsL.flatMap fun m =>
               [OCARule.mk (.after0 ll l m) false (some a) .inc (.after1 ll l m x)] ++
               (bsL.flatMap fun rv =>
                 [OCARule.mk (.after1 ll l m rv) true (some a) .inc (.after2 ll l m rv (some x))] ++
                 (obsL.map fun rr =>
                   OCARule.mk (.after2 ll l m rv rr) true (some a) .inc
                     (.after2 ll l m rv rr)))))) → r ∈ A.rules := fun a x haA hga hr => by
    refine List.mem_flatMap.mpr ⟨a, hmemA a, List.mem_append_left _ (List.mem_append_right _ ?_)⟩
    simpa [haA, hga, bsL, obsL] using hr
  have ruleInB : ∀ {r : OCARule (LocalErrState β) α} (a : α) (ll l : Option β) (m : β), isB a = true →
      r ∈ ((match getB a with
            | some y => if bad ll l m none none y = true then
                [OCARule.mk (.after0 ll l m) false (some a) .stay .acc] else []
            | none => []) ++
           (bsL.flatMap fun rv =>
             [OCARule.mk (.after1 ll l m rv) true (some a) .dec (.inB ll l m (some rv) none)] ++
             (obsL.map fun rr =>
               OCARule.mk (.after2 ll l m rv rr) true (some a) .dec (.inB ll l m (some rv) rr))) ++
           (obsL.flatMap fun rv => obsL.flatMap fun rr =>
             OCARule.mk (.inB ll l m rv rr) true (some a) .dec (.inB ll l m rv rr) ::
             (match getB a with
              | some y => if bad ll l m rv rr y = true then
                  [OCARule.mk (.inB ll l m rv rr) false (some a) .stay .acc] else []
              | none => []))) → r ∈ A.rules := fun a ll l m haB hr => by
    refine List.mem_flatMap.mpr ⟨a, hmemA a, List.mem_append_right _ ?_⟩
    rw [ite_eq_left_iff.mpr (fun hc => absurd haB hc)]
    exact List.mem_flatMap.mpr ⟨ll, hmemO ll, List.mem_flatMap.mpr ⟨l, hmemO l,
      List.mem_flatMap.mpr ⟨m, hmemB m, hr⟩⟩⟩
  have hskip : ∀ (pre : List α) (prev : Bool), OCAReach A (.skip prev) 0 pre
        (.skip (match pre.getLast? with | none => prev | some x => isA x)) 0 := by
    intro pre; induction pre with
    | nil => intro prev; exact OCAReach.refl _ 0
    | cons a rest ih =>
        intro prev
        have h1 := (ocaReach_stay0 (.skip prev) (.skip (isA a)) a
          (ruleBase a (by cases prev <;> simp))).trans (ih (isA a))
        cases rest with
        | nil => simpa using h1
        | cons b rest' =>
            cases hg : (b :: rest').getLast? with
            | none => simp at hg
            | some x => rw [hg] at h1; simpa [List.getLast?_cons_cons, hg] using h1
  have hacc : ∀ w : List α, OCAReach A .acc 0 w .acc 0 := by
    intro w; induction w with
    | nil => exact OCAReach.refl _ 0
    | cons a w ih => exact (ocaReach_stay0 .acc .acc a (ruleBase a (by simp))).trans ih
  have hinA : ∀ (xs : List α) (ll l : Option β), (∀ a ∈ xs, isA a = true) →
      OCAReach A (.inA ll l) 0 xs
        (.inA (if xs.length = 0 then ll else if xs.length = 1 then l
               else (xs[xs.length - 2]?).bind getA)
              (if xs.length = 0 then l else (xs[xs.length - 1]?).bind getA)) 0 := by
    intro xs; induction xs using List.reverseRecOn with
    | nil => intro ll l _; simpa using OCAReach.refl (A := A) (LocalErrState.inA ll l) 0
    | append_singleton xs a ih =>
        intro ll l hxs
        have haA : isA a = true := hxs a (by simp)
        obtain ⟨x, hga⟩ := Option.isSome_iff_exists.mp (hgetA a haA)
        have h1 := ih ll l fun z hz => hxs z (List.mem_append_left _ hz)
        let l' := if xs.length = 0 then l else (xs[xs.length - 1]?).bind getA
        let ll' := if xs.length = 0 then ll else if xs.length = 1 then l
          else (xs[xs.length - 2]?).bind getA
        have hstep := ocaReach_stay0 (.inA ll' l') (.inA l' (some x)) a (ruleInA a x haA hga
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ll', hmemO ll',
            List.mem_flatMap.mpr ⟨l', hmemO l', by simp⟩⟩)))
        have heq1 : (if (xs ++ [a]).length = 0 then ll else if (xs ++ [a]).length = 1 then l
            else (xs ++ [a])[(xs ++ [a]).length - 2]?.bind getA) = l' := by
          cases xs with
          | nil => simp [l']
          | cons b xs' =>
              simp only [l', show (b :: xs').length ≠ 0 by simp, show ((b :: xs') ++ [a]).length ≠ 0 by simp,
                show ((b :: xs') ++ [a]).length ≠ 1 by simp, ↓reduceIte,
                show ((b :: xs') ++ [a]).length - 2 = (b :: xs').length - 1 by simp,
                List.getElem?_append_left (show (b :: xs').length - 1 < (b :: xs').length by simp)]
        rw [heq1, show (if (xs ++ [a]).length = 0 then l
            else (xs ++ [a])[(xs ++ [a]).length - 1]?.bind getA) = some x by simp [hga]]
        exact h1.trans hstep
  have hafter2 : ∀ (xs : List α) (ll l : Option β) (m r : β) (rr : Option β) (c : ℕ),
      1 ≤ c → (∀ a ∈ xs, isA a = true) →
      OCAReach A (.after2 ll l m r rr) c xs (.after2 ll l m r rr) (c + xs.length) := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ c _ _; simpa using OCAReach.refl (A := A) _ c
    | cons a xs ih =>
        intro ll l m r rr c hc hxs; have haA : isA a = true := hxs a List.mem_cons_self
        obtain ⟨x, hga⟩ := Option.isSome_iff_exists.mp (hgetA a haA)
        have hst := ocaReach_incPos (.after2 ll l m r rr) (.after2 ll l m r rr) (c := c) a hc
          (ruleInA a x haA hga (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ll, hmemO ll,
            List.mem_flatMap.mpr ⟨l, hmemO l, List.mem_append_right _
              (List.mem_flatMap.mpr ⟨m, hmemB m, List.mem_append_right _
                (List.mem_flatMap.mpr ⟨r, hmemB r, List.mem_append_right _
                  (List.mem_map.mpr ⟨rr, hmemO rr, rfl⟩)⟩)⟩)⟩⟩)))
        simpa [Nat.add_assoc, Nat.add_comm 1] using
          hst.trans (ih ll l m r rr (c + 1) (by omega) fun z hz => hxs z (List.mem_cons_of_mem _ hz))
  have hinB : ∀ (xs : List α) (ll l : Option β) (m : β) (r rr : Option β) (c : ℕ),
      xs.length = c → (∀ a ∈ xs, isB a = true) →
      OCAReach A (.inB ll l m r rr) c xs (.inB ll l m r rr) 0 := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ c hc _; subst hc; exact OCAReach.refl _ 0
    | cons a xs ih =>
        intro ll l m r rr c hc hxs; have haB : isB a = true := hxs a List.mem_cons_self
        have hst := ocaReach_dec (.inB ll l m r rr) (.inB ll l m r rr) (c := c) a
          (by simp at hc; omega) (ruleInB a ll l m haB (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨r, hmemO r, List.mem_flatMap.mpr ⟨rr, hmemO rr, by simp⟩⟩)))
        exact hst.trans (ih ll l m r rr (c - 1) (by simp at hc; omega)
          fun z hz => hxs z (List.mem_cons_of_mem _ hz))
  ext w; constructor
  · rintro ⟨q, haccQ, k, hrun⟩
    have hqAcc : q = .acc := by cases q <;> simp [localMismatchOCA] at haccQ ⊢
    obtain ⟨_, pre, u, v, suf, hw, hu1, huA, hpre, _, hv1, hvB, hsuf, hbad⟩ := hsound hrun hqAcc rfl
    exact ⟨pre, u, v, suf, hw, hu1, huA, hpre, hv1, hvB, hsuf, hbad⟩
  · rintro ⟨pre, u, v, suf, rfl, hu1, huA, hpre, hv1, hvB, _, p, hp, hv, m, y, hm, hy, hbad⟩
    have hpreRun : OCAReach A (.skip false) 0 pre (.skip false) 0 := by
      have h := hskip pre false
      cases hg : pre.getLast? with
      | none => simpa [hg] using h
      | some x => simpa [hg, hpre x hg] using h
    let uPre := u.take p; let aM := u[p]'hp; let uPost := u.drop (p + 1)
    have husplit : u = uPre ++ [aM] ++ uPost := by
      conv_lhs => rw [← List.take_append_drop p u, List.drop_eq_getElem_cons hp]
      simp [uPre, aM, uPost]
    let ll := (if 2 ≤ p then u[p - 2]? else none).bind getA; let l := (if 1 ≤ p then u[p - 1]? else none).bind getA
    have hupreRun : OCAReach A (.skip false) 0 (uPre ++ [aM]) (.after0 ll l m) 0 := by
      cases hp0 : p with
      | zero =>
          have haMA : isA aM = true := huA aM (List.getElem_mem hp)
          rw [show ll = none by simp [ll, hp0], show l = none by simp [l, hp0]]
          simpa [uPre, hp0] using ocaReach_stay0 (.skip false) (.after0 none none m) aM
            (ruleInA aM m haMA hm (by simp))
      | succ p' =>
          cases huPre : uPre with
          | nil =>
              have := List.length_take_of_le (l := u) (Nat.le_of_lt hp)
              rw [show u.take p = uPre from rfl, huPre, hp0] at this; simp at this
          | cons a0 uPre' =>
              have ha0A : isA a0 = true := huA a0 (by rw [husplit, huPre]; simp)
              obtain ⟨x0, hga0⟩ := Option.isSome_iff_exists.mp (hgetA a0 ha0A)
              have hst0 := ocaReach_stay0 (.skip false) (.inA none (some x0)) a0
                (ruleInA a0 x0 ha0A hga0 (by simp))
              have hmid := hinA uPre' none (some x0)
                (fun z hz => huA z (by rw [husplit, huPre]; simp [hz]))
              have hlenPre' : uPre'.length = p' := by
                have hlen : uPre.length = p := List.length_take_of_le (Nat.le_of_lt hp)
                rw [huPre, hp0] at hlen; simp at hlen; exact hlen
              have hllEq : (if uPre'.length = 0 then none else if uPre'.length = 1 then some x0
                  else uPre'[uPre'.length - 2]?.bind getA) = ll := by
                cases p' with
                | zero => simp [ll, hp0, hlenPre']
                | succ p'' =>
                    cases p'' with
                    | zero =>
                        have hget0 : u[0]? = some a0 := by rw [husplit, huPre]; simp
                        simp [ll, hp0, hlenPre', hget0, hga0]
                    | succ p''' =>
                        have hget : u[p''' + 1]? = uPre'[p''']? := by
                          have : u[p''' + 1]? = uPre[p''' + 1]? := (List.getElem?_take_of_lt (by omega)).symm
                          rw [this, huPre]; rfl
                        simp [ll, hp0, hlenPre', hget]
              have hlEq : (if uPre'.length = 0 then some x0
                  else uPre'[uPre'.length - 1]?.bind getA) = l := by
                cases p' with
                | zero =>
                    have hget0 : u[0]? = some a0 := by rw [husplit, huPre]; simp
                    simp [l, hp0, hlenPre', hget0, hga0]
                | succ p'' =>
                    have hget : u[p'' + 1]? = uPre'[p'']? := by
                      have : u[p'' + 1]? = uPre[p'' + 1]? := (List.getElem?_take_of_lt (by omega)).symm
                      rw [this, huPre]; rfl
                    simp [l, hp0, hlenPre', hget]
              rw [hllEq, hlEq] at hmid
              have hstM := ocaReach_stay0 (.inA ll l) (.after0 ll l m) aM
                (ruleInA aM m (huA aM (List.getElem_mem hp)) hm
                  (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ll, hmemO ll,
                    List.mem_flatMap.mpr ⟨l, hmemO l, by simp⟩⟩)))
              simpa [List.append_assoc] using (hst0.trans hmid).trans hstM
    let d := u.length - 1 - p
    have hdLen : uPost.length = d := by simp [uPost, d]; omega
    let vPre := v.take d; let bY := v[d]'hv; let vPost := v.drop (d + 1)
    have hvsplit : v = vPre ++ [bY] ++ vPost := by
      change v = v.take d ++ [v[d]'hv] ++ v.drop (d + 1)
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hv, List.take_append_drop]
    have hvPreLen : vPre.length = d := List.length_take_of_le (Nat.le_of_lt hv)
    have hbYB : isB bY = true := hvB bY (List.getElem_mem hv); have hbY : getB bY = some y := hy
    have hrest : OCAReach A (.after0 ll l m) 0 (uPost ++ vPre ++ [bY]) .acc 0 := by
      cases huPost : uPost with
      | nil =>
          have hplen : u.length ≤ p + 1 := List.drop_eq_nil_iff.mp huPost
          have hvPre0 : vPre = [] := List.eq_nil_of_length_eq_zero
            (by rw [hvPreLen, show d = 0 by rw [← hdLen, huPost]; rfl])
          have hbad' : bad ll l m none none y = true := by
            simpa [ll, l, List.getElem?_eq_none hplen,
              List.getElem?_eq_none (by omega : u.length ≤ p + 2)] using hbad
          simpa [hvPre0] using ocaReach_stay0 (.after0 ll l m) .acc bY
            (ruleInB bY ll l m hbYB (List.mem_append_left _ (List.mem_append_left _
              (by simp [hbY, hbad']))))
      | cons aR uPost' =>
          have haRA : isA aR = true := huA aR (by rw [husplit, huPost]; simp)
          obtain ⟨rVal, hgaR⟩ := Option.isSome_iff_exists.mp (hgetA aR haRA)
          have hr1 : u[p + 1]? = some aR := by
            have hlt1 : p + 1 < u.length := by rw [huPost] at hdLen; simp [d] at hdLen; omega
            rw [List.getElem?_eq_getElem hlt1]; have hdrop2 := List.drop_eq_getElem_cons hlt1
            rw [show u.drop (p + 1) = uPost from rfl, huPost] at hdrop2
            exact congrArg some (List.cons.inj hdrop2).1.symm
          have hstR := ocaReach_inc0 (.after0 ll l m) (.after1 ll l m rVal) aR
            (ruleInA aR rVal haRA hgaR (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ll, hmemO ll,
              List.mem_flatMap.mpr ⟨l, hmemO l, List.mem_append_right _
                (List.mem_flatMap.mpr ⟨m, hmemB m, by simp⟩)⟩⟩)))
          cases hvPre : vPre with
          | nil => rw [hvPre] at hvPreLen; rw [huPost] at hdLen; simp at hvPreLen hdLen; omega
          | cons b0 vPre' =>
              have hb0B : isB b0 = true := hvB b0 (by rw [hvsplit, hvPre]; simp)
              cases huPost' : uPost' with
              | nil =>
                  have hvPre'0 : vPre' = [] := List.eq_nil_of_length_eq_zero
                    (by rw [hvPre] at hvPreLen; rw [huPost, huPost'] at hdLen
                        simp at hvPreLen hdLen; omega)
                  have hr2 : u[p + 2]? = none := List.getElem?_eq_none
                    (by rw [huPost, huPost'] at hdLen; simp [d] at hdLen; omega)
                  have hbad' : bad ll l m (some rVal) none y = true := by simpa [ll, l, hr1, hr2, hgaR] using hbad
                  have hstB0 := ocaReach_dec (.after1 ll l m rVal) (.inB ll l m (some rVal) none)
                    (c := 1) b0 (le_refl 1) (ruleInB b0 ll l m hb0B (List.mem_append_left _
                      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨rVal, hmemB rVal, by simp⟩))))
                  have hstAcc := ocaReach_stay0 (.inB ll l m (some rVal) none) .acc bY
                    (ruleInB bY ll l m hbYB (List.mem_append_right _ (List.mem_flatMap.mpr ⟨some rVal, hmemO _,
                        List.mem_flatMap.mpr ⟨none, hmemO _, by simp [hbY, hbad']⟩⟩)))
                  simpa [hvPre'0, List.append_assoc] using (hstR.trans hstB0).trans hstAcc
              | cons aRR uPost'' =>
                  have haRRA : isA aRR = true := huA aRR (by rw [husplit, huPost, huPost']; simp)
                  obtain ⟨rrVal, hgaRR⟩ := Option.isSome_iff_exists.mp (hgetA aRR haRRA)
                  have hr2 : u[p + 2]? = some aRR := by
                    have hlt2 : p + 2 < u.length := by rw [huPost, huPost'] at hdLen; simp [d] at hdLen; omega
                    rw [List.getElem?_eq_getElem hlt2]; have hdrop2 := List.drop_eq_getElem_cons hlt2
                    have hdrop_eq : u.drop (p + 2) = aRR :: uPost'' := by
                      have h1 : u.drop (p + 1) = aR :: aRR :: uPost'' := by change uPost = _; rw [huPost, huPost']
                      simpa [List.tail_drop] using congrArg List.tail h1
                    rw [hdrop_eq] at hdrop2; exact congrArg some (List.cons.inj hdrop2).1.symm
                  have hbad' : bad ll l m (some rVal) (some rrVal) y = true := by
                    simpa [ll, l, hr1, hr2, hgaR, hgaRR] using hbad
                  have hstRR := ocaReach_incPos (.after1 ll l m rVal)
                    (.after2 ll l m rVal (some rrVal)) (c := 1) aRR (le_refl 1)
                    (ruleInA aRR rrVal haRRA hgaRR (List.mem_append_right _
                      (List.mem_flatMap.mpr ⟨ll, hmemO ll, List.mem_flatMap.mpr ⟨l, hmemO l,
                        List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hmemB m,
                          List.mem_append_right _ (List.mem_flatMap.mpr ⟨rVal, hmemB rVal, by simp⟩)⟩)⟩⟩)))
                  have hremA := hafter2 uPost'' ll l m rVal (some rrVal) 2 (by omega)
                    (fun z hz => huA z (by rw [husplit, huPost, huPost']; simp [hz]))
                  have hstB0 := ocaReach_dec (.after2 ll l m rVal (some rrVal))
                    (.inB ll l m (some rVal) (some rrVal)) (c := 2 + uPost''.length) b0 (by omega)
                    (ruleInB b0 ll l m hb0B (List.mem_append_left _ (List.mem_append_right _
                      (List.mem_flatMap.mpr ⟨rVal, hmemB rVal, List.mem_append_right _
                        (List.mem_map.mpr ⟨some rrVal, hmemO _, rfl⟩)⟩))))
                  have hvPre'Len : vPre'.length = 2 + uPost''.length - 1 := by
                    rw [hvPre] at hvPreLen; rw [huPost, huPost'] at hdLen; simp at hvPreLen hdLen; omega
                  have hremB := hinB vPre' ll l m (some rVal) (some rrVal) (2 + uPost''.length - 1)
                    hvPre'Len (fun z hz => hvB z (by rw [hvsplit, hvPre]; simp [hz]))
                  have hstAcc := ocaReach_stay0 (.inB ll l m (some rVal) (some rrVal)) .acc bY
                    (ruleInB bY ll l m hbYB (List.mem_append_right _ (List.mem_flatMap.mpr ⟨some rVal, hmemO _,
                        List.mem_flatMap.mpr ⟨some rrVal, hmemO _, by simp [hbY, hbad']⟩⟩)))
                  simpa [List.append_assoc] using
                    ((((hstR.trans hstRR).trans hremA).trans hstB0).trans hremB).trans hstAcc
    refine ⟨.acc, by simp [localMismatchOCA], ?_⟩
    rw [show pre ++ u ++ v ++ suf =
        pre ++ (uPre ++ [aM]) ++ (uPost ++ vPre ++ [bY]) ++ (vPost ++ suf) by
          rw [husplit, hvsplit]; simp [List.append_assoc]]
    simpa [A, localMismatchOCA, List.append_assoc] using
      ((hpreRun.trans hupreRun).trans hrest).trans (hacc (vPost ++ suf))

/-- Structural decomposition of `encodeTraceBlocks cs b` into disjoint maximal runs of `Δ`, `Δ'`,
and bit symbols: any adjacent maximal pair `(u, v)` of kinds `(isA, isB)` inside
`encodeTraceBlocks cs b` corresponds to a consecutive pair of blocks! -/
theorem encodeTraceBlocks_blocks_spec {Q Γ : Type} (cs : List (List (Delta Q Γ))) (b : List Bool)
    (hcsNonempty : ∀ c ∈ cs, 1 ≤ c.length) (_hb : 1 ≤ b.length) :
    (∀ (i : ℕ) (hi : i < cs.length),
      let blk := encodeConfigStep i (cs[i]'hi)
      1 ≤ blk.length ∧
      (∀ x ∈ blk, isDeltaSym x = decide (i % 2 = 0) ∧ isPrimeSym x = decide (i % 2 = 1) ∧ isBitSym x = false)) ∧
    (∀ x ∈ b.map (Sum.inr : Bool → TraceSym Q Γ),
      isDeltaSym x = false ∧ isPrimeSym x = false ∧ isBitSym x = true) := by
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · refine ⟨by simp [encodeConfigStep_length]; exact hcsNonempty _ (List.getElem_mem hi), ?_⟩
    intro x hx
    unfold encodeConfigStep at hx
    split_ifs at hx with hev
    · simp only [List.mem_map] at hx; obtain ⟨d, _, rfl⟩ := hx
      simp [isDeltaSym, isPrimeSym, isBitSym, hev]
    · simp only [List.mem_map] at hx; obtain ⟨d, _, rfl⟩ := hx
      have hodd : i % 2 = 1 := by omega
      simp [isDeltaSym, isPrimeSym, isBitSym, hodd]
  · simp only [List.mem_map] at hx; obtain ⟨bit, _, rfl⟩ := hx
    simp [isDeltaSym, isPrimeSym, isBitSym]

/-- Helper: splitting `encodeTraceBlocks cs b` at a maximal block pair of two distinct kinds in
`{Δ, Δ', Bool}` identifies the exact adjacent block boundary. -/
theorem maximal_pair_in_encodeTraceBlocks {Q Γ : Type}
    (cs : List (List (Delta Q Γ))) (b : List Bool)
    (hcsNonempty : ∀ c ∈ cs, 1 ≤ c.length) (hb : 1 ≤ b.length)
    {kA kB : Fin 3} (hne : kA ≠ kB)
    {pre u v suf : List (TraceSym Q Γ)}
    (hw : encodeTraceBlocks cs b = pre ++ u ++ v ++ suf)
    (hu1 : 1 ≤ u.length) (huK : ∀ x ∈ u, traceKind x = kA)
    (hpre : ∀ x, pre.getLast? = some x → traceKind x ≠ kA)
    (hv1 : 1 ≤ v.length) (hvK : ∀ x ∈ v, traceKind x = kB)
    (hsuf : ∀ x, suf.head? = some x → traceKind x ≠ kB) :
    (∃ (i : ℕ) (hi : i + 1 < cs.length), kA = (if i % 2 = 0 then 0 else 1) ∧
      kB = (if (i + 1) % 2 = 0 then 0 else 1) ∧
      u = encodeConfigStep i (cs[i]'(by omega)) ∧
      v = encodeConfigStep (i + 1) (cs[i + 1]'hi)) ∨
    (∃ hpos : 1 ≤ cs.length, kA = (if (cs.length - 1) % 2 = 0 then 0 else 1) ∧
      kB = 2 ∧
      u = encodeConfigStep (cs.length - 1) (cs[cs.length - 1]'(by omega)) ∧
      v = b.map Sum.inr) := by
  let blocks : List (List (TraceSym Q Γ)) := (cs.zipIdx.map fun p => encodeConfigStep p.2 p.1) ++ [b.map Sum.inr]
  let bKind : ℕ → Fin 3 := fun j => if j < cs.length then (if j % 2 = 0 then 0 else 1) else 2
  have hblen : blocks.length = cs.length + 1 := by simp [blocks]
  have hflat : blocks.flatten = encodeTraceBlocks cs b := by
    simp [blocks, encodeTraceBlocks, List.flatten_append, List.flatMap_def]
  have hbNonempty : ∀ j (hj : j < blocks.length), 1 ≤ (blocks[j]'hj).length := by
    intro j hj
    by_cases hlt : j < cs.length
    · have hget : blocks[j]'hj = encodeConfigStep j (cs[j]'hlt) := by
        simp [blocks, List.getElem_append_left (by simp [hlt] : j < (cs.zipIdx.map _).length)]
      rw [hget, encodeConfigStep_length]; exact hcsNonempty _ (List.getElem_mem hlt)
    · have heq : j = cs.length := by omega
      subst heq
      have hget : blocks[cs.length]'hj = b.map Sum.inr := by simp [blocks, List.getElem_append_right]
      rw [hget]; simpa using hb
  have hbKind : ∀ j (hj : j < blocks.length) x, x ∈ blocks[j]'hj → traceKind x = bKind j := by
    intro j hj x hx
    by_cases hlt : j < cs.length
    · have hget : blocks[j]'hj = encodeConfigStep j (cs[j]'hlt) := by
        simp [blocks, List.getElem_append_left (by simp [hlt] : j < (cs.zipIdx.map _).length)]
      rw [hget] at hx; simp only [bKind, hlt, ↓reduceIte]
      unfold encodeConfigStep at hx
      split_ifs at hx with hev
      · simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; simp [hev, traceKind]
      · simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; simp [hev, traceKind]
    · have heq : j = cs.length := by omega
      subst heq
      have hget : blocks[cs.length]'hj = b.map Sum.inr := by simp [blocks, List.getElem_append_right]
      rw [hget] at hx; simp only [bKind, lt_irrefl, ↓reduceIte]
      simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; rfl
  have hbAdjNe : ∀ j, j + 1 < blocks.length → bKind j ≠ bKind (j + 1) := by
    intro j hj
    by_cases hlt : j + 1 < cs.length
    · have hlt' : j < cs.length := by omega
      simp only [bKind, hlt, hlt', ↓reduceIte]
      by_cases hev : j % 2 = 0
      · have : (j + 1) % 2 ≠ 0 := by omega
        simp [hev, this]
      · have : (j + 1) % 2 = 0 := by omega
        simp [hev, this]
    · have heq : j + 1 = cs.length := by omega
      have hlt' : j < cs.length := by omega
      simp only [bKind, hlt', lt_irrefl, heq, ↓reduceIte]
      split_ifs <;> decide
  have hprefix_pos : ∀ (ls : List (List (TraceSym Q Γ))) (pos : ℕ), pos < ls.flatten.length →
      ∃ (j : ℕ) (hj : j < ls.length),
        (ls.take j).flatten.length ≤ pos ∧ pos < (ls.take (j + 1)).flatten.length := by
    intro ls
    induction ls with
    | nil => intro pos h; simp at h
    | cons hd tl ih =>
        intro pos h
        by_cases h1 : pos < hd.length
        · exact ⟨0, by simp, by simp, by simpa using h1⟩
        · obtain ⟨j, hj, hlo, hhi⟩ := ih (pos - hd.length)
            (by simp only [List.flatten_cons, List.length_append] at h; omega)
          refine ⟨j + 1, by simp; omega, ?_, ?_⟩
          · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
            omega
          · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
            omega
  have hpreLt : pre.length < blocks.flatten.length := by rw [hflat, hw]; simp; omega
  obtain ⟨j, hj, hlo, hhi⟩ := hprefix_pos blocks pre.length hpreLt
  have htake_succ : ∀ m (hm : m < blocks.length),
      (blocks.take (m + 1)).flatten = (blocks.take m).flatten ++ blocks[m]'hm := by
    intro m hm; rw [List.take_succ_eq_append_getElem hm, List.flatten_append, List.flatten_singleton]
  have hsplit_blocks : ∀ m (hm : m < blocks.length),
      blocks.flatten = (blocks.take m).flatten ++ blocks[m]'hm ++ (blocks.drop (m + 1)).flatten := by
    intro m hm
    have h1 : blocks = blocks.take (m + 1) ++ blocks.drop (m + 1) := (List.take_append_drop (m + 1) blocks).symm
    conv_lhs => rw [h1, List.flatten_append, htake_succ m hm]
  have hkindJ : bKind j = kA := by
    have hget1 : blocks.flatten[pre.length]'hpreLt = u[0]'(by omega) := by
      have h1 : blocks.flatten = pre ++ (u ++ v ++ suf) := by rw [hflat, hw]; simp [List.append_assoc]
      have hget' : blocks.flatten[pre.length]'hpreLt =
          (pre ++ (u ++ v ++ suf))[pre.length]'(by rw [← h1]; exact hpreLt) := by simp [h1]
      rw [hget', List.getElem_append_right (le_refl pre.length)]
      simp only [Nat.sub_self, List.append_assoc, List.getElem_append_left (by omega : 0 < u.length)]
    have hget2 : blocks.flatten[pre.length]'hpreLt ∈ blocks[j]'hj := by
      have hsp := hsplit_blocks j hj; have hlen1 : (blocks.take j).flatten.length ≤ pre.length := hlo
      have hlen2 : pre.length < ((blocks.take j).flatten ++ blocks[j]'hj).length := by
        rw [← htake_succ j hj]; exact hhi
      have hget' : blocks.flatten[pre.length]'hpreLt =
          ((blocks.take j).flatten ++ blocks[j]'hj ++ (blocks.drop (j + 1)).flatten)[pre.length]'(by
            rw [← hsp]; exact hpreLt) := by simp [hsp]
      rw [hget', List.getElem_append_left hlen2, List.getElem_append_right hlen1]; exact List.getElem_mem _
    rw [← hbKind j hj _ hget2, hget1]; exact huK _ (List.getElem_mem _)
  have hpreEq : pre.length = (blocks.take j).flatten.length := by
    by_contra hneLen
    have hgt : (blocks.take j).flatten.length < pre.length := by omega
    have hprevMem : blocks.flatten[pre.length - 1]'(by omega) ∈ blocks[j]'hj := by
      have hsp := hsplit_blocks j hj
      have hlen2 : pre.length - 1 < ((blocks.take j).flatten ++ blocks[j]'hj).length := by
        rw [← htake_succ j hj]; omega
      have hget' : blocks.flatten[pre.length - 1]'(by omega) =
          ((blocks.take j).flatten ++ blocks[j]'hj ++ (blocks.drop (j + 1)).flatten)[pre.length - 1]'(by
            rw [← hsp]; omega) := by simp [hsp]
      rw [hget']
      have hge1 : (blocks.take j).flatten.length ≤ pre.length - 1 := by omega
      simp only [List.getElem_append_left hlen2, List.getElem_append_right hge1]; exact List.getElem_mem _
    have hlast : pre.getLast? = some (blocks.flatten[pre.length - 1]'(by omega)) := by
      have hneP : pre ≠ [] := by intro h; simp [h] at hgt
      rw [List.getLast?_eq_some_getLast hneP, List.getLast_eq_getElem]; congr 1
      have h1 : blocks.flatten = pre ++ (u ++ v ++ suf) := by rw [hflat, hw]; simp [List.append_assoc]
      have hget' : blocks.flatten[pre.length - 1]'(by omega) =
          (pre ++ (u ++ v ++ suf))[pre.length - 1]'(by rw [← h1]; omega) := by simp [h1]
      rw [hget', List.getElem_append_left (by omega)]
    exact hpre _ hlast (by rw [hbKind j hj _ hprevMem, hkindJ])
  have hrest1 : u ++ v ++ suf = blocks[j]'hj ++ (blocks.drop (j + 1)).flatten := by
    have h1 : pre ++ (u ++ v ++ suf) = (blocks.take j).flatten ++ (blocks[j]'hj ++ (blocks.drop (j + 1)).flatten) := by
      have hsp := hsplit_blocks j hj; rw [hflat, hw] at hsp; simpa [List.append_assoc] using hsp
    have hpre_eq : pre = (blocks.take j).flatten := by
      have := congrArg (List.take pre.length) h1; simpa [hpreEq] using this
    rw [hpre_eq] at h1; exact List.append_cancel_left h1
  have hj1 : j + 1 < blocks.length := by
    by_contra hge
    have hdropNil : blocks.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hdropNil, List.flatten_nil, List.append_nil] at hrest1
    have hv0 : v[0]'(by omega) ∈ blocks[j]'hj := by rw [← hrest1]; simp
    have := hbKind j hj _ hv0; rw [hkindJ, hvK _ (List.getElem_mem _)] at this; exact hne this.symm
  have hdropSplit : (blocks.drop (j + 1)).flatten =
      blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten := by
    rw [List.drop_eq_getElem_cons hj1, List.flatten_cons]
  rw [hdropSplit] at hrest1
  have huEqLen : u.length = (blocks[j]'hj).length := by
    by_contra hneU; rcases lt_or_gt_of_ne hneU with hlt | hgt
    · have hv0 : (u ++ v ++ suf)[u.length]'(by simp; omega) = v[0]'(by omega) := by
        simp only [List.append_assoc, List.getElem_append_right (le_refl u.length),
          Nat.sub_self, List.getElem_append_left (by omega : 0 < v.length)]
      have hmem : (u ++ v ++ suf)[u.length]'(by simp; omega) ∈ blocks[j]'hj := by
        have hget' : (u ++ v ++ suf)[u.length]'(by simp; omega) =
            (blocks[j]'hj ++ (blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten))[u.length]'(by
              rw [← hrest1]; simp; omega) := by simp [hrest1]
        rw [hget', List.getElem_append_left hlt]; exact List.getElem_mem _
      rw [hv0] at hmem; have := hbKind j hj _ hmem; rw [hkindJ, hvK _ (List.getElem_mem _)] at this
      exact hne this.symm
    · have hmem : (u ++ v ++ suf)[(blocks[j]'hj).length]'(by simp; omega) ∈ blocks[j + 1]'hj1 := by
        have hlenB1 : 0 < (blocks[j + 1]'hj1).length := by have := hbNonempty (j + 1) hj1; omega
        have hget' : (u ++ v ++ suf)[(blocks[j]'hj).length]'(by simp; omega) =
            (blocks[j]'hj ++ (blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten))[(blocks[j]'hj).length]'(by
              rw [← hrest1]; simp; omega) := by simp [hrest1]
        rw [hget']; simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_append_left hlenB1]
        exact List.getElem_mem _
      have huElem : (u ++ v ++ suf)[(blocks[j]'hj).length]'(by simp; omega) = u[(blocks[j]'hj).length]'hgt := by
        simp only [List.append_assoc, List.getElem_append_left hgt]
      rw [huElem] at hmem; have h1 := hbKind (j + 1) hj1 _ hmem; rw [huK _ (List.getElem_mem _)] at h1
      exact hbAdjNe j hj1 (by rw [hkindJ, h1])
  have huEq : u = blocks[j]'hj := by
    have := congrArg (List.take u.length) hrest1; simpa [huEqLen, List.append_assoc] using this
  have hrest2 : v ++ suf = blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten := by
    rw [huEq, List.append_assoc] at hrest1; exact List.append_cancel_left hrest1
  have hkindJ1 : bKind (j + 1) = kB := by
    have hv0 : v[0]'(by omega) ∈ blocks[j + 1]'hj1 := by
      have hlenB1 : 0 < (blocks[j + 1]'hj1).length := by have := hbNonempty (j + 1) hj1; omega
      have hget' : (v ++ suf)[0]'(by simp; omega) =
          (blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten)[0]'(by rw [← hrest2]; simp; omega) := by
        simp [hrest2]
      rw [List.getElem_append_left (by omega : 0 < v.length), List.getElem_append_left hlenB1] at hget'; rw [hget']
      exact List.getElem_mem _
    rw [← hbKind (j + 1) hj1 _ hv0, hvK _ (List.getElem_mem _)]
  have hvEqLen : v.length = (blocks[j + 1]'hj1).length := by
    by_contra hneV; rcases lt_or_gt_of_ne hneV with hlt | hgt
    · cases hsufCases : suf with
      | nil =>
          have := congrArg List.length hrest2; simp [hsufCases] at this; omega
      | cons s₀ suf' =>
          have hs0Mem : s₀ ∈ blocks[j + 1]'hj1 := by
            have hrest2' : v ++ s₀ :: suf' = blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten := by
              rw [← hsufCases]; exact hrest2
            have hget' : (v ++ s₀ :: suf')[v.length]'(by simp) =
                (blocks[j + 1]'hj1 ++ (blocks.drop (j + 2)).flatten)[v.length]'(by
                  rw [← hrest2']; simp) := by simp [hrest2']
            simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
              List.getElem_append_left hlt] at hget'
            rw [hget']; exact List.getElem_mem _
          exact hsuf s₀ (by simp [hsufCases]) (by rw [hbKind (j + 1) hj1 _ hs0Mem, hkindJ1])
    · have hj2 : j + 2 < blocks.length := by
        by_contra hge
        have hdropNil : blocks.drop (j + 2) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdropNil, List.flatten_nil, List.append_nil] at hrest2; have := congrArg List.length hrest2
        simp at this; omega
      have hdrop2 : (blocks.drop (j + 2)).flatten =
          blocks[j + 2]'hj2 ++ (blocks.drop (j + 3)).flatten := by
        rw [List.drop_eq_getElem_cons hj2, List.flatten_cons]
      rw [hdrop2] at hrest2
      have hlenB2 : 0 < (blocks[j + 2]'hj2).length := by have := hbNonempty (j + 2) hj2; omega
      have hmem : v[(blocks[j + 1]'hj1).length]'hgt ∈ blocks[j + 2]'hj2 := by
        have hget' : (v ++ suf)[(blocks[j + 1]'hj1).length]'(by simp; omega) =
            (blocks[j + 1]'hj1 ++ (blocks[j + 2]'hj2 ++ (blocks.drop (j + 3)).flatten))[(blocks[j + 1]'hj1).length]'(by
              rw [← hrest2]; simp; omega) := by simp [hrest2]
        simp only [List.getElem_append_left hgt, List.getElem_append_right (le_refl _),
          Nat.sub_self, List.getElem_append_left hlenB2] at hget'
        rw [hget']; exact List.getElem_mem _
      have h1 := hbKind (j + 2) hj2 _ hmem; rw [hvK _ (List.getElem_mem _)] at h1
      exact hbAdjNe (j + 1) hj2 (by rw [hkindJ1, h1])
  have hvEq : v = blocks[j + 1]'hj1 := by
    have := congrArg (List.take v.length) hrest2; simpa [hvEqLen] using this
  by_cases hltCS : j + 1 < cs.length
  · left
    have hltJ : j < cs.length := by omega
    have huB : blocks[j]'hj = encodeConfigStep j (cs[j]'hltJ) := by
      simp [blocks, List.getElem_append_left (by simp [hltJ] : j < (cs.zipIdx.map _).length)]
    have hvB : blocks[j + 1]'hj1 = encodeConfigStep (j + 1) (cs[j + 1]'hltCS) := by
      simp [blocks, List.getElem_append_left (by simp [hltCS] : j + 1 < (cs.zipIdx.map _).length)]
    refine ⟨j, hltCS, ?_, ?_, by rw [huEq, huB], by rw [hvEq, hvB]⟩
    · rw [← hkindJ]; simp [bKind, hltJ]
    · rw [← hkindJ1]; simp [bKind, hltCS]
  · right
    have heqCS : j + 1 = cs.length := by omega
    have hpos : 1 ≤ cs.length := by omega
    have hjEq : j = cs.length - 1 := by omega
    have hltJ : j < cs.length := by omega
    have huB : blocks[j]'hj = encodeConfigStep j (cs[j]'hltJ) := by
      simp [blocks, List.getElem_append_left (by simp [hltJ] : j < (cs.zipIdx.map _).length)]
    have hvB : blocks[j + 1]'hj1 = b.map Sum.inr := by simp [blocks, heqCS]
    refine ⟨hpos, ?_, ?_, ?_, by rw [hvEq, hvB]⟩
    · rw [← hkindJ]; dsimp only [bKind]; rw [ite_eq_left_iff.mpr (fun hc => absurd hltJ hc), hjEq]
    · rw [← hkindJ1]; simp [bKind, heqCS]
    · rw [huEq, huB]; simp [hjEq]

/-- Local mismatch predicate for even-to-odd configuration step (`c_i ⊢ c_{i+1}`, `i` even). -/
def badEven {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : DetLBA Q Γ)
    (ll l : Option (Delta Q Γ)) (m : Delta Q Γ)
    (r rr : Option (Delta Q Γ)) (y : Delta Q Γ) : Bool :=
  decide (localExpected M ll l m r rr ≠ some y)

/-- Local mismatch predicate for odd-to-even configuration step (`c_i ⊢ c_{i+1}`, `i` odd,
reversing the 5-cell window because `encodeConfigStep i` stores `rev(c_i)'`). -/
def badOdd {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ] (M : DetLBA Q Γ)
    (ll l : Option (Delta Q Γ)) (m : Delta Q Γ)
    (r rr : Option (Delta Q Γ)) (y : Delta Q Γ) : Bool :=
  decide (localExpected M rr r m l ll ≠ some y)

/-- **GJL18 Theorem 9 (One-Counter Recognition):** For any halting deterministic LBA `M` running
in time `t`, the complement language `lbaComplLang M t` is a one-counter language (hence a CFL). -/
theorem lbaComplLang_isOCALang {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : DetLBA Q Γ) (t : ℕ → ℕ) (hH : HaltsIn M t) :
    IsOCALang (lbaComplLang M t) := by
  let L0 : Set (List (TraceSym Q Γ)) := (GoodShape M)ᶜ
  let L1 := (lenMismatchOCA (α := TraceSym Q Γ) isDeltaSym isPrimeSym false).lang
  let L2 := (lenMismatchOCA (α := TraceSym Q Γ) isPrimeSym isDeltaSym false).lang
  let L3 := (lenMismatchOCA (α := TraceSym Q Γ) isDeltaSym isBitSym true).lang
  let L4 := (lenMismatchOCA (α := TraceSym Q Γ) isPrimeSym isBitSym true).lang
  let L5 := (localMismatchOCA isDeltaSym isPrimeSym getDeltaSym getPrimeSym (badEven M)).lang
  let L6 := (localMismatchOCA isPrimeSym isDeltaSym getPrimeSym getDeltaSym (badOdd M)).lang
  let L7 := (nonPalSuffixOCA (Q := Q) (Γ := Γ)).lang
  have hOCA : IsOCALang (L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5 ∪ L6 ∪ L7) := by
    repeat apply isOCALang_union
    exacts [goodShape_compl_isOCALang M, ⟨LenErrState, inferInstance, inferInstance, _, rfl⟩,
      ⟨LenErrState, inferInstance, inferInstance, _, rfl⟩, ⟨LenErrState, inferInstance, inferInstance, _, rfl⟩,
      ⟨LenErrState, inferInstance, inferInstance, _, rfl⟩,
      ⟨LocalErrState (Delta Q Γ), inferInstance, inferInstance, _, rfl⟩,
      ⟨LocalErrState (Delta Q Γ), inferInstance, inferInstance, _, rfl⟩,
      ⟨NonPalState, inferInstance, inferInstance, _, rfl⟩]
  have hdisjDP : ∀ x : TraceSym Q Γ, isDeltaSym x = true → isPrimeSym x = false := fun x hx => by
    cases x with | inl y => cases y <;> simp [isPrimeSym, isDeltaSym] at hx ⊢ | inr _ => simp [isDeltaSym] at hx
  have hdisjPD : ∀ x : TraceSym Q Γ, isPrimeSym x = true → isDeltaSym x = false := fun x hx => by
    cases x with | inl y => cases y <;> simp [isPrimeSym, isDeltaSym] at hx ⊢ | inr _ => simp [isPrimeSym] at hx
  have hL1 : L1 = HasMaximalBlockPair (α := TraceSym Q Γ) isDeltaSym isPrimeSym (fun u v => u.length ≠ v.length) := by
    simpa [L1] using lenMismatchOCA_lang (α := TraceSym Q Γ) isDeltaSym isPrimeSym hdisjPD false
  have hL2 : L2 = HasMaximalBlockPair (α := TraceSym Q Γ) isPrimeSym isDeltaSym (fun u v => u.length ≠ v.length) := by
    simpa [L2] using lenMismatchOCA_lang (α := TraceSym Q Γ) isPrimeSym isDeltaSym hdisjDP false
  have hL3 : L3 = HasMaximalBlockPair (α := TraceSym Q Γ) isDeltaSym isBitSym (fun u v => 2 * u.length ≠ v.length) := by
    simpa [L3] using lenMismatchOCA_lang (α := TraceSym Q Γ) isDeltaSym isBitSym
      (fun x hx => by cases x with | inl y => cases y <;> simp [isBitSym] at hx | inr _ => simp [isDeltaSym]) true
  have hL4 : L4 = HasMaximalBlockPair (α := TraceSym Q Γ) isPrimeSym isBitSym (fun u v => 2 * u.length ≠ v.length) := by
    simpa [L4] using lenMismatchOCA_lang (α := TraceSym Q Γ) isPrimeSym isBitSym
      (fun x hx => by cases x with | inl y => cases y <;> simp [isBitSym] at hx | inr _ => simp [isPrimeSym]) true
  have hL5 : L5 = HasMaximalBlockPair isDeltaSym isPrimeSym (LocalBad getDeltaSym getPrimeSym (badEven M)) :=
    localMismatchOCA_lang isDeltaSym isPrimeSym getDeltaSym getPrimeSym hdisjPD
      (fun x hx => by
        cases x with | inl y => cases y <;> simp [isDeltaSym, getDeltaSym] at hx ⊢ | inr _ => simp [isDeltaSym] at hx)
      (badEven M)
  have hL6 : L6 = HasMaximalBlockPair isPrimeSym isDeltaSym (LocalBad getPrimeSym getDeltaSym (badOdd M)) :=
    localMismatchOCA_lang isPrimeSym isDeltaSym getPrimeSym getDeltaSym hdisjDP
      (fun x hx => by
        cases x with | inl y => cases y <;> simp [isPrimeSym, getPrimeSym] at hx ⊢ | inr _ => simp [isPrimeSym] at hx)
      (badOdd M)
  have hL7 : L7 = HasNonPalBitSuffix := nonPalSuffixOCA_lang
  have hblk_kind : ∀ (cs : List (List (Delta Q Γ))) (b : List Bool),
      (∀ c ∈ cs, 1 ≤ c.length) → 1 ≤ b.length → ∀ (j : ℕ) (hj : j < cs.length),
      encodeConfigStep j (cs[j]'hj) ≠ [] ∧
      ∀ x ∈ encodeConfigStep j (cs[j]'hj), ∀ (k' : Fin 3),
        (k' = 0 → j % 2 ≠ 0) → (k' = 1 → j % 2 = 0) → k' ≠ 2 → traceKind x ≠ k' := by
    intro cs b hcsNE hb1 j hj
    refine ⟨fun hnil => ?_, fun x hx k' h0 h1 h2 => ?_⟩
    · have hlen := congrArg List.length hnil
      simp only [encodeConfigStep_length, List.length_nil] at hlen
      have := hcsNE _ (List.getElem_mem hj); omega
    · have hxd := ((encodeTraceBlocks_blocks_spec cs b hcsNE hb1).1 j hj).2 x hx
      rcases x with (y | y) | _
      · simp [isDeltaSym] at hxd; intro hk; exact h0 hk.symm hxd.1
      · simp [isPrimeSym] at hxd; intro hk; have := h1 hk.symm; omega
      · simp [isBitSym] at hxd
  have hexPair : ∀ (cs : List (List (Delta Q Γ))) (b : List Bool) (i : ℕ) (hi : i + 1 < cs.length),
      (∀ c ∈ cs, 1 ≤ c.length) → 1 ≤ b.length →
      ∃ pre suf, encodeTraceBlocks cs b =
        pre ++ encodeConfigStep i (cs[i]'(by omega)) ++ encodeConfigStep (i + 1) (cs[i + 1]'hi) ++ suf ∧
        (∀ x, pre.getLast? = some x → traceKind x ≠ (if i % 2 = 0 then 0 else 1)) ∧
        (∀ x, suf.head? = some x → traceKind x ≠ (if (i + 1) % 2 = 0 then 0 else 1)) := by
    intro cs b i hi hcsNE hb1
    let bs := cs.zipIdx.map fun p => encodeConfigStep p.2 p.1
    have hflat : encodeTraceBlocks cs b = bs.flatten ++ b.map Sum.inr := by
      simp [encodeTraceBlocks, bs, List.flatMap_def]
    have hsplit : bs = bs.take i ++ [bs[i]'(by simp [bs]; omega), bs[i + 1]'(by simp [bs]; omega)] ++
        bs.drop (i + 2) := by
      conv_lhs => rw [← List.take_append_drop i bs, List.drop_eq_getElem_cons (by simp [bs]; omega),
        List.drop_eq_getElem_cons (by simp [bs]; omega)]
      simp [List.append_assoc]
    refine ⟨(bs.take i).flatten, (bs.drop (i + 2)).flatten ++ b.map Sum.inr, ?_, ?_, ?_⟩
    · rw [hflat]; conv_lhs => rw [hsplit]
      simp [bs, List.flatten_append, List.append_assoc]
    · intro x hx; cases i with
      | zero => simp at hx
      | succ i' =>
          obtain ⟨hne, hk⟩ := hblk_kind cs b hcsNE hb1 i' (by omega)
          rw [List.take_succ_eq_append_getElem (by simp [bs]; omega), List.flatten_append,
            List.flatten_singleton, List.getLast?_append_of_ne_nil _ (by simpa [bs] using hne)] at hx
          exact hk x (by simpa [bs] using List.mem_of_getLast? hx) _
            (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> decide)
    · intro x hx
      by_cases hlt2 : i + 2 < cs.length
      · obtain ⟨hne, hk⟩ := hblk_kind cs b hcsNE hb1 (i + 2) hlt2
        rw [List.drop_eq_getElem_cons (by simp [bs]; omega), List.flatten_cons, List.append_assoc] at hx
        cases hhd : bs[i + 2]'(by simp [bs]; omega) with
        | nil => exact absurd (by simpa [bs] using hhd) hne
        | cons z zs =>
            rw [hhd] at hx; simp at hx; subst hx
            have hz : z ∈ bs[i + 2]'(by simp [bs]; omega) := by rw [hhd]; simp
            exact hk z (by simpa [bs] using hz) _
              (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> decide)
      · rw [List.drop_eq_nil_of_le (by simp [bs]; omega), List.flatten_nil, List.nil_append] at hx
        cases b with | nil => simp at hb1 | cons _ _ => simp at hx; subst hx; simp [traceKind]; split_ifs <;> decide
  have hexLast : ∀ (cs : List (List (Delta Q Γ))) (b : List Bool) (hpos : 1 ≤ cs.length),
      (∀ c ∈ cs, 1 ≤ c.length) → 1 ≤ b.length →
      ∃ pre, encodeTraceBlocks cs b =
        pre ++ encodeConfigStep (cs.length - 1) (cs[cs.length - 1]'(by omega)) ++ b.map Sum.inr ∧
        (∀ x, pre.getLast? = some x → traceKind x ≠ (if (cs.length - 1) % 2 = 0 then 0 else 1)) := by
    intro cs b hpos hcsNE hb1
    let bs := cs.zipIdx.map fun p => encodeConfigStep p.2 p.1
    have hsplit : bs = bs.take (cs.length - 1) ++ [bs[cs.length - 1]'(by simp [bs]; omega)] := by
      have h1 := List.take_succ_eq_append_getElem (l := bs) (i := cs.length - 1) (by simp [bs]; omega)
      rwa [show cs.length - 1 + 1 = bs.length by simp [bs]; omega, List.take_length] at h1
    refine ⟨(bs.take (cs.length - 1)).flatten, ?_, ?_⟩
    · simp only [encodeTraceBlocks, List.flatMap_def]; change bs.flatten ++ _ = _
      conv_lhs => rw [hsplit]
      simp [bs, List.flatten_append]
    · intro x hx; cases hcl : cs.length - 1 with
      | zero => rw [hcl] at hx; simp at hx
      | succ j' =>
          obtain ⟨hne, hk⟩ := hblk_kind cs b hcsNE hb1 j' (by omega)
          rw [hcl, List.take_succ_eq_append_getElem (by simp [bs]; omega), List.flatten_append,
            List.flatten_singleton, List.getLast?_append_of_ne_nil _ (by simpa [bs] using hne)] at hx
          exact hk x (by simpa [bs] using List.mem_of_getLast? hx) _
            (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> decide)
  have hbadEven_eval : ∀ {k i : ℕ} (c₁ : LBACfg Q Γ k) (hev : i % 2 = 0) (p : ℕ) (m y : Delta Q Γ),
      let u := encodeConfigStep i c₁.toList
      badEven M ((if 2 ≤ p then u[p - 2]? else none).bind getDeltaSym)
        ((if 1 ≤ p then u[p - 1]? else none).bind getDeltaSym) m
        (u[p + 1]?.bind getDeltaSym) (u[p + 2]?.bind getDeltaSym) y =
      badEven M (if 2 ≤ p then c₁.toList[p - 2]? else none)
        (if 1 ≤ p then c₁.toList[p - 1]? else none) m c₁.toList[p + 1]? c₁.toList[p + 2]? y := by
    intro k i c₁ hev p m y
    have hgetU : ∀ j, (encodeConfigStep i c₁.toList)[j]?.bind getDeltaSym = c₁.toList[j]? := fun j => by
      simp only [encodeConfigStep, hev, ↓reduceIte]; rw [List.getElem?_map]; cases c₁.toList[j]? <;> rfl
    dsimp only; congr 1
    · split_ifs <;> simp [hgetU]
    · split_ifs <;> simp [hgetU]
    · exact hgetU _
    · exact hgetU _
  have hbadOdd_eval : ∀ {k i : ℕ} (c₁ : LBACfg Q Γ k) (hodd : i % 2 = 1) (p : ℕ) (_ : p < k) (m y : Delta Q Γ),
      let u := encodeConfigStep i c₁.toList
      let q := k - 1 - p
      badOdd M ((if 2 ≤ p then u[p - 2]? else none).bind getPrimeSym)
        ((if 1 ≤ p then u[p - 1]? else none).bind getPrimeSym) m
        (u[p + 1]?.bind getPrimeSym) (u[p + 2]?.bind getPrimeSym) y =
      decide (localExpected M (if 2 ≤ q then c₁.toList[q - 2]? else none)
        (if 1 ≤ q then c₁.toList[q - 1]? else none) m c₁.toList[q + 1]? c₁.toList[q + 2]? ≠ some y) := by
    intro k i c₁ hodd p hp m y
    have hgetU : ∀ j, (encodeConfigStep i c₁.toList)[j]?.bind getPrimeSym =
        if j < k then c₁.toList[k - 1 - j]? else none := fun j => by
      simp only [encodeConfigStep, hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, List.getElem?_map]
      by_cases hj : j < k
      · rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_reverse,
          List.getElem?_eq_getElem (by simp; omega)]; simp [hj, getPrimeSym]
      · rw [List.getElem?_eq_none (by simp; omega)]; simp [hj]
    have hll : (if 2 ≤ p then (encodeConfigStep i c₁.toList)[p - 2]? else none).bind getPrimeSym =
        c₁.toList[(k - 1 - p) + 2]? := by
      by_cases h2 : 2 ≤ p
      · simp only [h2, ↓reduceIte, hgetU, show p - 2 < k by omega, show k - 1 - (p - 2) = k - 1 - p + 2 by omega]
      · simp only [h2, ↓reduceIte, Option.bind_none]; exact (List.getElem?_eq_none (by simp; omega)).symm
    have hl : (if 1 ≤ p then (encodeConfigStep i c₁.toList)[p - 1]? else none).bind getPrimeSym =
        c₁.toList[(k - 1 - p) + 1]? := by
      by_cases h1 : 1 ≤ p
      · simp only [h1, ↓reduceIte, hgetU, show p - 1 < k by omega, show k - 1 - (p - 1) = k - 1 - p + 1 by omega]
      · simp only [h1, ↓reduceIte, Option.bind_none]; exact (List.getElem?_eq_none (by simp; omega)).symm
    have hr : (encodeConfigStep i c₁.toList)[p + 1]?.bind getPrimeSym =
        if 1 ≤ k - 1 - p then c₁.toList[k - 1 - p - 1]? else none := by
      rw [hgetU]; by_cases h1 : 1 ≤ k - 1 - p
      · simp only [h1, ↓reduceIte, show p + 1 < k by omega, show k - 1 - (p + 1) = k - 1 - p - 1 by omega]
      · simp only [h1, ↓reduceIte, show ¬ p + 1 < k by omega]
    have hrr : (encodeConfigStep i c₁.toList)[p + 2]?.bind getPrimeSym =
        if 2 ≤ k - 1 - p then c₁.toList[k - 1 - p - 2]? else none := by
      rw [hgetU]; by_cases h2 : 2 ≤ k - 1 - p
      · simp only [h2, ↓reduceIte, show p + 2 < k by omega, show k - 1 - (p + 2) = k - 1 - p - 2 by omega]
      · simp only [h2, ↓reduceIte, show ¬ p + 2 < k by omega]
    dsimp only [badOdd]; rw [hll, hl, hr, hrr]
  have hstate_eq : ∀ {k : ℕ} {c : LBACfg Q Γ k} {pre suf : List Γ} {q' : Q} {γ' : Γ},
      c.toList = pre.map Sum.inl ++ [Sum.inr (q', γ')] ++ suf.map Sum.inl → c.state = q' := by
    intro k c pre suf q' γ' heq
    have hhd := congrArg (fun l => l[c.head.val]?) heq
    have hlt : c.head.val < (pre.map Sum.inl ++ [Sum.inr (q', γ')] ++ suf.map Sum.inl).length := by
      rw [← heq]; simp [c.head.isLt]
    rw [show c.toList[c.head.val]? = some (Sum.inr (c.state, c.tape c.head)) by simp [LBACfg.toList, c.head.isLt],
      List.getElem?_eq_getElem hlt] at hhd
    have hmem : Sum.inr (c.state, c.tape c.head) ∈ pre.map Sum.inl ++ [Sum.inr (q', γ')] ++ suf.map Sum.inl := by
      rw [Option.some.inj hhd]; exact List.getElem_mem hlt
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hmem
    rcases hmem with (⟨_, _, h⟩ | h) | ⟨_, _, h⟩
    · cases h
    · exact (Prod.mk.inj (Sum.inr.inj h)).1
    · cases h
  have hD_of_ne0 : ∀ x : TraceSym Q Γ, traceKind x ≠ 0 → isDeltaSym x = false := by
    intro x h; rcases x with (y | _) | _
    · exact absurd rfl h
    · rfl
    · rfl
  have hP_of_ne1 : ∀ x : TraceSym Q Γ, traceKind x ≠ 1 → isPrimeSym x = false := by
    intro x h; rcases x with (_ | y) | _
    · rfl
    · exact absurd rfl h
    · rfl
  have hK0_of_D : ∀ x : TraceSym Q Γ, isDeltaSym x = true → traceKind x = 0 := by
    intro x h; rcases x with (_ | _) | _ <;> simp [isDeltaSym, traceKind] at h ⊢
  have hK1_of_P : ∀ x : TraceSym Q Γ, isPrimeSym x = true → traceKind x = 1 := by
    intro x h; rcases x with (_ | _) | _ <;> simp [isPrimeSym, traceKind] at h ⊢
  have hK2_of_B : ∀ x : TraceSym Q Γ, isBitSym x = true → traceKind x = 2 := by
    intro x h; rcases x with (_ | _) | _ <;> simp [isBitSym, traceKind] at h ⊢
  have hne0_of_DF : ∀ x : TraceSym Q Γ, isDeltaSym x = false → traceKind x ≠ 0 := by
    intro x h h0; rcases x with (_ | _) | _ <;> simp [isDeltaSym, traceKind] at h h0
  have hne1_of_PF : ∀ x : TraceSym Q Γ, isPrimeSym x = false → traceKind x ≠ 1 := by
    intro x h h1; rcases x with (_ | _) | _ <;> simp [isPrimeSym, traceKind] at h h1
  have hne2_of_BF : ∀ x : TraceSym Q Γ, isBitSym x = false → traceKind x ≠ 2 := by
    intro x h h2; rcases x with (_ | _) | _ <;> simp [isBitSym, traceKind] at h h2
  suffices hEq : lbaComplLang M t = L0 ∪ L1 ∪ L2 ∪ L3 ∪ L4 ∪ L5 ∪ L6 ∪ L7 by
    rw [hEq]; exact hOCA
  ext w
  constructor
  · -- If `w ∉ lbaTraceLang M t`, then one of `L0..L7` contains `w`.
    intro hnotTrace
    by_contra hnotUnion; simp only [Set.mem_union, not_or] at hnotUnion
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hnotUnion; apply hnotTrace
    have hGS : GoodShape M w := by change ¬ ¬ GoodShape M w at h0; exact not_not.mp h0
    obtain ⟨cs, b, h2len, hvalid, haccLast, hb1, rfl⟩ := hGS; obtain ⟨_, ⟨k, hk, hcs0⟩, hcsCfg⟩ := hvalid
    have hcsNE : ∀ c ∈ cs, 1 ≤ c.length := by
      intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; obtain ⟨pre, suf, q, γ, heq⟩ := hcsCfg i hi
      rw [heq]; simp; omega
    have hlenAll : ∀ (i : ℕ) (hi : i < cs.length), (cs[i]'hi).length = k := by
      intro i
      induction i with
      | zero => intro hi; rw [hcs0, initConfig_length M hk]
      | succ i ih =>
          intro hi
          have hprev := ih (by omega)
          by_contra hneLen; obtain ⟨pre, suf, hwEq, hpreK, hsufK⟩ := hexPair cs b i hi hcsNE hb1
          have hsp := (encodeTraceBlocks_blocks_spec cs b hcsNE hb1).1
          by_cases hev : i % 2 = 0
          · apply h1; rw [hL1]
            have hodd : (i + 1) % 2 = 1 := by omega
            refine ⟨pre, encodeConfigStep i (cs[i]'(by omega)), encodeConfigStep (i + 1) (cs[i + 1]'hi), suf, hwEq,
              (hsp i (by omega)).1, fun x hx => by have := (hsp i (by omega)).2 x hx; simpa [hev] using this.1,
              fun x hx => hD_of_ne0 x (by have hk0 := hpreK x hx; simpa [hev] using hk0),
              (hsp (i + 1) hi).1, fun x hx => by have := (hsp (i + 1) hi).2 x hx; simpa [hodd] using this.2.1,
              fun x hx => hP_of_ne1 x (by have hk1 := hsufK x hx; simpa [show (i + 1) % 2 ≠ 0 by omega] using hk1),
              by simp [encodeConfigStep_length]; omega⟩
          · apply h2; rw [hL2]
            have hodd : i % 2 = 1 := by omega
            have hev1 : (i + 1) % 2 = 0 := by omega
            refine ⟨pre, encodeConfigStep i (cs[i]'(by omega)), encodeConfigStep (i + 1) (cs[i + 1]'hi), suf, hwEq,
              (hsp i (by omega)).1, fun x hx => by have := (hsp i (by omega)).2 x hx; simpa [hodd] using this.2.1,
              fun x hx => hP_of_ne1 x (by have hk0 := hpreK x hx; simpa [hev] using hk0),
              (hsp (i + 1) hi).1, fun x hx => by have := (hsp (i + 1) hi).2 x hx; simpa [hev1] using this.1,
              fun x hx => hD_of_ne0 x (by have hk1 := hsufK x hx; simpa [hev1] using hk1),
              by simp [encodeConfigStep_length]; omega⟩
    have hbLen : b.length = 2 * k := by
      by_contra hneB; obtain ⟨pre, hwEq, hpreK⟩ := hexLast cs b (by omega) hcsNE hb1
      have hsp := (encodeTraceBlocks_blocks_spec cs b hcsNE hb1).1 (cs.length - 1) (by omega)
      have hlastLen : (cs[cs.length - 1]'(by omega)).length = k := hlenAll _ (by omega)
      by_cases hev : (cs.length - 1) % 2 = 0
      · apply h3; rw [hL3]
        refine ⟨pre, encodeConfigStep (cs.length - 1) (cs[cs.length - 1]'(by omega)),
          b.map Sum.inr, [], by simpa using hwEq,
          hsp.1, fun x hx => by have := hsp.2 x hx; simpa [hev] using this.1,
          fun x hx => hD_of_ne0 x (by have hk0 := hpreK x hx; simpa [hev] using hk0),
          by simpa using hb1, fun x hx => (encodeTraceBlocks_blocks_spec cs b hcsNE hb1).2 x hx |>.2.2,
          by simp, by simp [encodeConfigStep_length, hlastLen]; omega⟩
      · apply h4; rw [hL4]
        have hodd : (cs.length - 1) % 2 = 1 := by omega
        refine ⟨pre, encodeConfigStep (cs.length - 1) (cs[cs.length - 1]'(by omega)),
          b.map Sum.inr, [], by simpa using hwEq,
          hsp.1, fun x hx => by have := hsp.2 x hx; simpa [hodd] using this.2.1,
          fun x hx => hP_of_ne1 x (by have hk0 := hpreK x hx; simpa [hev] using hk0),
          by simpa using hb1, fun x hx => (encodeTraceBlocks_blocks_spec cs b hcsNE hb1).2 x hx |>.2.2,
          by simp, by simp [encodeConfigStep_length, hlastLen]; omega⟩
    have hbPal : b = b.reverse := by
      by_contra hneP; obtain ⟨u, v, r, x, hbEq, hlenUR⟩ := (bool_ne_reverse_iff b).mp hneP; apply h7; rw [hL7]
      refine ⟨encodeTraceBlocks cs [], u, v, r, x, ?_, ?_, hlenUR⟩
      · simp [encodeTraceBlocks, hbEq]
      · intro a ha
        have hmem : a ∈ encodeTraceBlocks cs [] := List.mem_of_getLast? ha
        simp only [encodeTraceBlocks, List.map_nil, List.append_nil, List.mem_flatMap] at hmem
        obtain ⟨⟨c, idx⟩, hmemZ, hmemE⟩ := hmem
        unfold encodeConfigStep at hmemE
        split_ifs at hmemE <;> (simp only [List.mem_map] at hmemE; obtain ⟨_, _, rfl⟩ := hmemE; rfl)
    let s := b.take k
    have hsLen : s.length = k := List.length_take_of_le (by omega)
    have hbEqS : b = s ++ s.reverse := by
      apply List.ext_getElem (by simp [hsLen, hbLen]; omega)
      intro i hi1 hi2
      by_cases hlt : i < k
      · rw [List.getElem_append_left (by omega : i < s.length)]
        simp [s]
      · rw [List.getElem_append_right (by omega : s.length ≤ i)]
        rw [List.getElem_reverse]
        have hidx : s.length - 1 - (i - s.length) = b.length - 1 - i := by omega
        simp only [s, List.getElem_take, hidx]; have h1 := congrArg (fun l => l[i]?) hbPal
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by simp [hi1]), List.getElem_reverse] at h1
        exact Option.some.inj h1
    have hcfgEx : ∀ (i : ℕ) (hi : i < cs.length), ∃ cfg : LBACfg Q Γ k, cfg.toList = cs[i]'hi := by
      intro i hi; obtain ⟨cfg, hcfg⟩ := isConfig_exists_lbaCfg (hcsCfg i hi)
      have hlen : (cs[i]'hi).length = k := hlenAll i hi; exact ⟨hlen ▸ cfg, by cases hlen; exact hcfg⟩
    have hstepAll : ∀ (i : ℕ) (hi : i + 1 < cs.length) (c₁ c₂ : LBACfg Q Γ k),
        c₁.toList = cs[i]'(by omega) → c₂.toList = cs[i + 1]'hi → lbaStep M c₁ = some c₂ := by
      intro i hi c₁ c₂ hc₁ hc₂; apply lbaStep_of_localExpected; intro p
      by_contra hneLoc; obtain ⟨pre, suf, hwEq, hpreK, hsufK⟩ := hexPair cs b i hi hcsNE hb1
      have hsp := (encodeTraceBlocks_blocks_spec cs b hcsNE hb1).1
      by_cases hev : i % 2 = 0
      · apply h5; rw [hL5]
        have hodd : (i + 1) % 2 = 1 := by omega
        let u := encodeConfigStep i (cs[i]'(by omega)); let v := encodeConfigStep (i + 1) (cs[i + 1]'hi)
        have huLen : u.length = k := by simp [u, encodeConfigStep_length, hlenAll i (by omega)]
        have hvLen : v.length = k := by simp [v, encodeConfigStep_length, hlenAll (i + 1) hi]
        refine ⟨pre, u, v, suf, hwEq,
          (hsp i (by omega)).1, fun x hx => by have := (hsp i (by omega)).2 x hx; simpa [hev] using this.1,
          fun x hx => hD_of_ne0 x (by have hk0 := hpreK x hx; simpa [hev] using hk0),
          (hsp (i + 1) hi).1, fun x hx => by have := (hsp (i + 1) hi).2 x hx; simpa [hodd] using this.2.1,
          fun x hx => hP_of_ne1 x (by have hk1 := hsufK x hx; simpa [show (i + 1) % 2 ≠ 0 by omega] using hk1),
          p.val, by omega, by omega, c₁.toList[p.val]'(by simp [p.isLt]),
          c₂.toList[p.val]'(by simp [p.isLt]), ?_, ?_, ?_⟩
        · simp [u, encodeConfigStep, hev, ← hc₁, getDeltaSym]
        · have hidx : k - 1 - (k - 1 - p.val) = p.val := by omega
          simp [v, encodeConfigStep, hodd, List.getElem_reverse, ← hc₂, huLen, hidx, getPrimeSym]
        · dsimp only [u]; rw [← hc₁, hbadEven_eval c₁ hev p.val]
          simp [badEven, hneLoc]
      · apply h6; rw [hL6]
        have hodd : i % 2 = 1 := by omega
        have hev1 : (i + 1) % 2 = 0 := by omega
        let u := encodeConfigStep i (cs[i]'(by omega)); let v := encodeConfigStep (i + 1) (cs[i + 1]'hi)
        have huLen : u.length = k := by simp [u, encodeConfigStep_length, hlenAll i (by omega)]
        have hvLen : v.length = k := by simp [v, encodeConfigStep_length, hlenAll (i + 1) hi]
        let qIdx := k - 1 - p.val
        refine ⟨pre, u, v, suf, hwEq,
          (hsp i (by omega)).1, fun x hx => by have := (hsp i (by omega)).2 x hx; simpa [hodd] using this.2.1,
          fun x hx => hP_of_ne1 x (by have hk0 := hpreK x hx; simpa [hev] using hk0),
          (hsp (i + 1) hi).1, fun x hx => by have := (hsp (i + 1) hi).2 x hx; simpa [hev1] using this.1,
          fun x hx => hD_of_ne0 x (by have hk1 := hsufK x hx; simpa [hev1] using hk1),
          qIdx, by omega, by omega, c₁.toList[p.val]'(by simp [p.isLt]),
          c₂.toList[p.val]'(by simp [p.isLt]), ?_, ?_, ?_⟩
        · have hidx : k - 1 - qIdx = p.val := by omega
          simp [u, encodeConfigStep, hodd, List.getElem_reverse, ← hc₁, hidx, getPrimeSym]
        · have hidx : u.length - 1 - qIdx = p.val := by rw [huLen]; omega
          simp [v, encodeConfigStep, hev1, hidx, ← hc₂, getDeltaSym]
        · dsimp only [u]; rw [← hc₁, hbadOdd_eval c₁ hodd qIdx (by omega)]
          have hq : k - 1 - qIdx = p.val := by omega
          simp [hq, hneLoc]
    have hrunAll : ∀ (i : ℕ) (hi : i < cs.length),
        ∃ c : LBACfg Q Γ k, lbaStepN M i (initLBACfg M hk) = some c ∧ c.toList = cs[i]'hi := by
      intro i; induction i with
      | zero => intro hi; exact ⟨initLBACfg M hk, rfl, by rw [initLBACfg_toList, hcs0]⟩
      | succ i ih =>
          intro hi; obtain ⟨c₁, hrun1, hc₁⟩ := ih (by omega); obtain ⟨c₂, hc₂⟩ := hcfgEx (i + 1) hi
          have hst := hstepAll i hi c₁ c₂ hc₁ hc₂; refine ⟨c₂, ?_, hc₂⟩
          rw [show i + 1 = i + 1 from rfl, lbaStepN_add, hrun1, Option.bind_some, lbaStepN, hst]; rfl
    obtain ⟨ht1, cAcc, hrunT, haccT⟩ := hH k hk
    obtain ⟨cLast, hrunLast, hcLast⟩ := hrunAll (cs.length - 1) (by omega)
    have hLastAcc : cLast.state = M.qAcc := by
      obtain ⟨pre, suf, γ, haccEq⟩ := haccLast; rw [← hcLast] at haccEq; exact hstate_eq haccEq
    have hcsLenEq : cs.length = t k + 1 := by
      by_contra hneL; rcases lt_or_gt_of_ne hneL with hlt | hgt
      · have hsplit : t k = (cs.length - 1) + 1 + (t k - cs.length) := by omega
        rw [hsplit, lbaStepN_add, lbaStepN_add, hrunLast, Option.bind_some,
          lbaStepN, lbaStep_of_acc M hLastAcc] at hrunT
        simp at hrunT
      · have hsplit : cs.length - 1 = t k + 1 + (cs.length - 2 - t k) := by omega
        rw [hsplit, lbaStepN_add, lbaStepN_add, hrunT, Option.bind_some,
          lbaStepN, lbaStep_of_acc M haccT] at hrunLast
        simp at hrunLast
    refine ⟨k, s, hk, hsLen, ?_⟩
    rw [hbEqS]; simp only [encodeTraceBlocks, traceWord, hk, ↓reduceDIte]; congr 1
    have hzip : cs.zipIdx = (List.range (t k + 1)).map fun i =>
        match lbaStepN M i (initLBACfg M hk) with
        | some c => (c.toList, i)
        | none => ([], i) := by
      apply List.ext_getElem (by simp [hcsLenEq])
      intro i hi1 hi2
      have hilt : i < cs.length := by simpa using hi1
      obtain ⟨c, hrun, hc⟩ := hrunAll i hilt; simp [List.getElem_zipIdx, hrun, hc]
    rw [hzip, List.flatMap_map]; apply List.flatMap_congr; intro i hi; simp only [List.mem_range] at hi
    obtain ⟨c, hrun, _⟩ := hrunAll i (by omega); simp [hrun]
  · -- Conversely, if `w ∈ L0 ∪ ... ∪ L7`, then `w ∉ lbaTraceLang M t`.
    intro hU hTrace; obtain ⟨k, s, hk, hsLen, rfl⟩ := hTrace; obtain ⟨ht1, cAcc, hrunT, haccT⟩ := hH k hk
    have hcfgEx : ∀ i, i < t k + 1 → ∃ c : LBACfg Q Γ k, lbaStepN M i (initLBACfg M hk) = some c := by
      intro i hi
      have hsplit : t k = i + (t k - i) := by omega
      rw [hsplit, lbaStepN_add] at hrunT
      cases h : lbaStepN M i (initLBACfg M hk) with
      | none => simp [h] at hrunT
      | some c => exact ⟨c, rfl⟩
    let cs : List (List (Delta Q Γ)) := (List.range (t k + 1)).map fun i =>
      match lbaStepN M i (initLBACfg M hk) with
      | some c => c.toList
      | none => []
    let b : List Bool := s ++ s.reverse
    have hcsLen : cs.length = t k + 1 := by simp [cs]
    have hcsGet : ∀ (i : ℕ) (hi : i < cs.length) (c : LBACfg Q Γ k),
        lbaStepN M i (initLBACfg M hk) = some c → cs[i]'hi = c.toList := by
      intro i hi c hc; simp [cs, hc]
    have hcsNE : ∀ c ∈ cs, 1 ≤ c.length := by
      intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc; obtain ⟨cfg, hcfg⟩ := hcfgEx i (by omega)
      rw [hcsGet i hi cfg hcfg, LBACfg.toList_length]; exact hk
    have hb1 : 1 ≤ b.length := by simp [b, hsLen]; omega
    have hwEq : traceWord M t k ++ b.map Sum.inr = encodeTraceBlocks cs b := by
      simp only [traceWord, hk, ↓reduceDIte, encodeTraceBlocks]; congr 1
      have hzip : cs.zipIdx = (List.range (t k + 1)).map fun i =>
          ((match lbaStepN M i (initLBACfg M hk) with | some c => c.toList | none => []), i) := by
        apply List.ext_getElem (by simp [cs])
        intro i hi1 hi2; simp [cs, List.getElem_zipIdx]
      rw [hzip, List.flatMap_map]; apply List.flatMap_congr; intro i hi; simp only [List.mem_range] at hi
      obtain ⟨cfg, hcfg⟩ := hcfgEx i hi; simp [hcfg]
    rw [hwEq] at hU; simp only [Set.mem_union] at hU
    have htoListCfg : ∀ cfg : LBACfg Q Γ k, IsConfig cfg.toList := by
      intro cfg
      let pre' : List Γ := (List.finRange k).take cfg.head.val |>.map cfg.tape
      let suf' : List Γ := (List.finRange k).drop (cfg.head.val + 1) |>.map cfg.tape
      refine ⟨pre', suf', cfg.state, cfg.tape cfg.head, ?_⟩
      apply List.ext_getElem
      · simp [pre', suf']; omega
      · intro i hi1 hi2
        have hik : i < k := by simpa using hi1
        simp only [LBACfg.toList, List.getElem_ofFn]
        have hplen : (pre'.map (Sum.inl (β := Q × Γ))).length = cfg.head.val := by simp [pre']
        by_cases h1 : i < cfg.head.val
        · have hne : (⟨i, hik⟩ : Fin k) ≠ cfg.head := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          simp only [hne, ↓reduceIte, List.append_assoc,
            List.getElem_append_left (by omega : i < (pre'.map (Sum.inl (β := Q × Γ))).length)]
          simp [pre', List.getElem_take]
        · by_cases h2 : i = cfg.head.val
          · subst h2
            simp only [Fin.eta, ↓reduceIte, List.append_assoc, List.singleton_append]
            rw [List.getElem_append_right (by omega : (pre'.map (Sum.inl (β := Q × Γ))).length ≤ cfg.head.val)]
            simp [hplen]
          · have hne : (⟨i, hik⟩ : Fin k) ≠ cfg.head := by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega
            have hidx : i - (pre'.map (Sum.inl (β := Q × Γ))).length = (i - cfg.head.val - 1) + 1 := by omega
            simp only [hne, ↓reduceIte, List.append_assoc,
              List.getElem_append_right (by omega : (pre'.map (Sum.inl (β := Q × Γ))).length ≤ i),
              List.singleton_append, hidx, List.getElem_cons_succ, List.getElem_map,
              suf', List.getElem_drop, List.getElem_finRange]
            congr 2; ext; simp only [Fin.val_cast]; omega
    rcases hU with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · -- `L0 = (GoodShape M)ᶜ`
      apply h0
      refine ⟨cs, b, by omega, ⟨by omega, ⟨k, hk, ?_⟩, ?_⟩, ?_, hb1, rfl⟩
      · rw [hcsGet 0 (by omega) (initLBACfg M hk) rfl, initLBACfg_toList]
      · intro i hi
        obtain ⟨cfg, hcfg⟩ := hcfgEx i (by omega); rw [hcsGet i hi cfg hcfg]; exact htoListCfg cfg
      · rw [hcsGet (cs.length - 1) (by omega) cAcc (by simpa [hcsLen] using hrunT)]
        obtain ⟨pre', suf', q', γ', heq⟩ := htoListCfg cAcc
        have hqEq := hstate_eq heq; rw [haccT] at hqEq; subst hqEq; exact ⟨pre', suf', γ', heq⟩
    · -- `L1`: `Δ` followed by `Δ'` with unequal length
      rw [hL1] at h1; obtain ⟨pre, u, v, suf, hw', hu1, huA, hpre, hv1, hvB, hsuf, hne⟩ := h1
      have hmp := maximal_pair_in_encodeTraceBlocks cs b hcsNE hb1 (kA := 0) (kB := 1) (by decide)
        hw' hu1 (fun x hx => hK0_of_D x (huA x hx)) (fun x hx => hne0_of_DF x (hpre x hx))
        hv1 (fun x hx => hK1_of_P x (hvB x hx)) (fun x hx => hne1_of_PF x (hsuf x hx))
      rcases hmp with ⟨i, hi, _, _, huEq, hvEq⟩ | ⟨_, _, h2ne, _, _⟩
      · obtain ⟨c₁, hc₁⟩ := hcfgEx i (by omega)
        obtain ⟨c₂, hc₂⟩ := hcfgEx (i + 1) (by omega); rw [huEq, hvEq] at hne
        simp [encodeConfigStep_length, hcsGet i (by omega) c₁ hc₁, hcsGet (i + 1) hi c₂ hc₂] at hne
      · cases h2ne
    · -- `L2`: `Δ'` followed by `Δ` with unequal length
      rw [hL2] at h2; obtain ⟨pre, u, v, suf, hw', hu1, huA, hpre, hv1, hvB, hsuf, hne⟩ := h2
      have hmp := maximal_pair_in_encodeTraceBlocks cs b hcsNE hb1 (kA := 1) (kB := 0) (by decide)
        hw' hu1 (fun x hx => hK1_of_P x (huA x hx)) (fun x hx => hne1_of_PF x (hpre x hx))
        hv1 (fun x hx => hK0_of_D x (hvB x hx)) (fun x hx => hne0_of_DF x (hsuf x hx))
      rcases hmp with ⟨i, hi, _, _, huEq, hvEq⟩ | ⟨_, _, h2ne, _, _⟩
      · obtain ⟨c₁, hc₁⟩ := hcfgEx i (by omega)
        obtain ⟨c₂, hc₂⟩ := hcfgEx (i + 1) (by omega); rw [huEq, hvEq] at hne
        simp [encodeConfigStep_length, hcsGet i (by omega) c₁ hc₁, hcsGet (i + 1) hi c₂ hc₂] at hne
      · cases h2ne
    · -- `L3`: `Δ` followed by bit block with `2 * |u| ≠ |v|`
      rw [hL3] at h3; obtain ⟨pre, u, v, suf, hw', hu1, huA, hpre, hv1, hvB, hsuf, hne⟩ := h3
      have hmp := maximal_pair_in_encodeTraceBlocks cs b hcsNE hb1 (kA := 0) (kB := 2) (by decide)
        hw' hu1 (fun x hx => hK0_of_D x (huA x hx)) (fun x hx => hne0_of_DF x (hpre x hx))
        hv1 (fun x hx => hK2_of_B x (hvB x hx)) (fun x hx => hne2_of_BF x (hsuf x hx))
      rcases hmp with ⟨i, hi, _, hbad, _, _⟩ | ⟨hpos, _, _, huEq, hvEq⟩
      · split_ifs at hbad <;> cases hbad
      · obtain ⟨c, hc⟩ := hcfgEx (cs.length - 1) (by omega)
        rw [huEq, hvEq] at hne
        simp [encodeConfigStep_length, hcsGet (cs.length - 1) (by omega) c hc, b, hsLen] at hne; omega
    · -- `L4`: `Δ'` followed by bit block with `2 * |u| ≠ |v|`
      rw [hL4] at h4; obtain ⟨pre, u, v, suf, hw', hu1, huA, hpre, hv1, hvB, hsuf, hne⟩ := h4
      have hmp := maximal_pair_in_encodeTraceBlocks cs b hcsNE hb1 (kA := 1) (kB := 2) (by decide)
        hw' hu1 (fun x hx => hK1_of_P x (huA x hx)) (fun x hx => hne1_of_PF x (hpre x hx))
        hv1 (fun x hx => hK2_of_B x (hvB x hx)) (fun x hx => hne2_of_BF x (hsuf x hx))
      rcases hmp with ⟨i, hi, _, hbad, _, _⟩ | ⟨hpos, _, _, huEq, hvEq⟩
      · split_ifs at hbad <;> cases hbad
      · obtain ⟨c, hc⟩ := hcfgEx (cs.length - 1) (by omega)
        rw [huEq, hvEq] at hne
        simp [encodeConfigStep_length, hcsGet (cs.length - 1) (by omega) c hc, b, hsLen] at hne; omega
    · -- `L5`: local mismatch on even → odd pair
      rw [hL5] at h5
      obtain ⟨pre, u, v, suf, hw', hu1, huA, hpre, hv1, hvB, hsuf, p, hp, hv, m, y, hm, hy, hbad⟩ := h5
      have hmp := maximal_pair_in_encodeTraceBlocks cs b hcsNE hb1 (kA := 0) (kB := 1) (by decide)
        hw' hu1 (fun x hx => hK0_of_D x (huA x hx)) (fun x hx => hne0_of_DF x (hpre x hx))
        hv1 (fun x hx => hK1_of_P x (hvB x hx)) (fun x hx => hne1_of_PF x (hsuf x hx))
      rcases hmp with ⟨i, hi, hkA, _, huEq, hvEq⟩ | ⟨_, _, h2ne, _, _⟩
      · simp only [huEq] at hp hm hbad
        simp only [huEq, hvEq] at hv hy
        have hev : i % 2 = 0 := by by_contra h; simp [h] at hkA
        have hodd : (i + 1) % 2 = 1 := by omega
        obtain ⟨c₁, hc₁⟩ := hcfgEx i (by omega); obtain ⟨c₂, hc₂⟩ := hcfgEx (i + 1) (by omega)
        have hstep : lbaStep M c₁ = some c₂ := by
          rw [show i + 1 = i + 1 from rfl, lbaStepN_add, hc₁, Option.bind_some, lbaStepN] at hc₂
          cases hs : lbaStep M c₁ with
          | none => simp [hs] at hc₂
          | some c' => simp [hs] at hc₂; exact hc₂
        have hpk : p < k := by simpa [encodeConfigStep_length, hcsGet i (by omega) c₁ hc₁] using hp
        have hloc := localExpected_of_lbaStep M hstep ⟨p, hpk⟩
        have hmEq : m = c₁.toList[p]'(by simp [hpk]) := by
          simp [encodeConfigStep, hev, hcsGet i (by omega) c₁ hc₁, getDeltaSym] at hm; exact hm.symm
        have hyEq : y = c₂.toList[p]'(by simp [hpk]) := by
          have hlen1 : (encodeConfigStep i (cs[i]'(by omega))).length = k := by
            simp [encodeConfigStep_length, hcsGet i (by omega) c₁ hc₁]
          simp only [hlen1] at hy
          simp [encodeConfigStep, hodd, hcsGet (i + 1) hi c₂ hc₂, List.getElem_reverse, getPrimeSym] at hy
          have hidx : k - 1 - (k - 1 - p) = p := by omega
          simp only [hidx] at hy; exact hy.symm
        rw [hcsGet i (by omega) c₁ hc₁, hbadEven_eval c₁ hev p, hmEq, hyEq] at hbad
        simp [badEven, hloc] at hbad
      · cases h2ne
    · -- `L6`: local mismatch on odd → even pair
      rw [hL6] at h6
      obtain ⟨pre, u, v, suf, hw', hu1, huA, hpre, hv1, hvB, hsuf, p, hp, hv, m, y, hm, hy, hbad⟩ := h6
      have hmp := maximal_pair_in_encodeTraceBlocks cs b hcsNE hb1 (kA := 1) (kB := 0) (by decide)
        hw' hu1 (fun x hx => hK1_of_P x (huA x hx)) (fun x hx => hne1_of_PF x (hpre x hx))
        hv1 (fun x hx => hK0_of_D x (hvB x hx)) (fun x hx => hne0_of_DF x (hsuf x hx))
      rcases hmp with ⟨i, hi, hkA, _, huEq, hvEq⟩ | ⟨_, _, h2ne, _, _⟩
      · simp only [huEq] at hp hm hbad; simp only [huEq, hvEq] at hv hy
        have hodd : i % 2 = 1 := by by_contra h; simp [show i % 2 = 0 by omega] at hkA
        have hev1 : (i + 1) % 2 = 0 := by omega
        obtain ⟨c₁, hc₁⟩ := hcfgEx i (by omega); obtain ⟨c₂, hc₂⟩ := hcfgEx (i + 1) (by omega)
        have hstep : lbaStep M c₁ = some c₂ := by
          rw [show i + 1 = i + 1 from rfl, lbaStepN_add, hc₁, Option.bind_some, lbaStepN] at hc₂
          cases hs : lbaStep M c₁ with
          | none => simp [hs] at hc₂
          | some c' => simp [hs] at hc₂; exact hc₂
        have hpk : p < k := by simpa [encodeConfigStep_length, hcsGet i (by omega) c₁ hc₁] using hp
        let qIdx := k - 1 - p; have hqk : qIdx < k := by omega
        have hloc := localExpected_of_lbaStep M hstep ⟨qIdx, hqk⟩
        have hmEq : m = c₁.toList[qIdx]'(by simp [hqk]) := by
          simp [encodeConfigStep, hodd, hcsGet i (by omega) c₁ hc₁, List.getElem_reverse, getPrimeSym] at hm
          exact hm.symm
        have hyEq : y = c₂.toList[qIdx]'(by simp [hqk]) := by
          have hlen1 : (encodeConfigStep i (cs[i]'(by omega))).length = k := by
            simp [encodeConfigStep_length, hcsGet i (by omega) c₁ hc₁]
          simp only [hlen1] at hy; simp [encodeConfigStep, hev1, hcsGet (i + 1) hi c₂ hc₂, getDeltaSym] at hy
          exact hy.symm
        rw [hcsGet i (by omega) c₁ hc₁, hbadOdd_eval c₁ hodd p hpk, hmEq, hyEq] at hbad
        simp [qIdx, hloc] at hbad
      · cases h2ne
    · -- `L7`: non-palindrome trailing bit suffix
      rw [hL7] at h7; obtain ⟨pre, u, v, r, x, hw', hpreB, hlenUR⟩ := h7
      have hlenPre : pre.length = (encodeTraceBlocks cs []).length := by
        have hEq0 : encodeTraceBlocks cs [] ++ b.map Sum.inr =
            pre ++ (u ++ [x] ++ v ++ [!x] ++ r).map Sum.inr := by
          simpa [encodeTraceBlocks] using hw'
        by_contra hneP; rcases lt_or_gt_of_ne hneP with hlt | hgt
        · have hmem : (encodeTraceBlocks cs [])[pre.length]'hlt ∈
              (u ++ [x] ++ v ++ [!x] ++ r).map (Sum.inr : Bool → TraceSym Q Γ) := by
            have hget' : (encodeTraceBlocks cs [] ++ b.map Sum.inr)[pre.length]'(by simp; omega) =
                (pre ++ (u ++ [x] ++ v ++ [!x] ++ r).map Sum.inr)[pre.length]'(by
                  rw [← hEq0]; simp; omega) := by simp [hEq0]
            simp only [List.getElem_append_left hlt, List.getElem_append_right (le_refl _), Nat.sub_self] at hget'
            rw [hget']; exact List.getElem_mem _
          simp only [List.mem_map] at hmem; obtain ⟨bit, _, hbit⟩ := hmem
          have hmem2 : Sum.inr bit ∈ encodeTraceBlocks cs [] := by rw [hbit]; exact List.getElem_mem hlt
          simp only [encodeTraceBlocks, List.map_nil, List.append_nil, List.mem_flatMap] at hmem2
          obtain ⟨⟨c, idx⟩, _, hmemE⟩ := hmem2
          unfold encodeConfigStep at hmemE
          split_ifs at hmemE <;> (simp only [List.mem_map] at hmemE; obtain ⟨_, _, hc⟩ := hmemE; cases hc)
        · have hnePre : pre ≠ [] := by intro h; simp [h] at hgt
          have hlast : pre.getLast? = some (pre[pre.length - 1]'(by omega)) := by
            rw [List.getLast?_eq_some_getLast hnePre, List.getLast_eq_getElem]
          have hmem : pre[pre.length - 1]'(by omega) ∈ b.map (Sum.inr : Bool → TraceSym Q Γ) := by
            have hget' : (pre ++ (u ++ [x] ++ v ++ [!x] ++ r).map Sum.inr)[pre.length - 1]'(by simp; omega) =
                (encodeTraceBlocks cs [] ++ b.map Sum.inr)[pre.length - 1]'(by
                  rw [hEq0]; simp; omega) := by simp [hEq0]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hget'
            rw [hget']; exact List.getElem_mem _
          have hbitT : isBitSym (pre[pre.length - 1]'(by omega)) = true :=
            (encodeTraceBlocks_blocks_spec cs b hcsNE hb1).2 _ hmem |>.2.2
          have hbitF := hpreB _ hlast; rw [hbitT] at hbitF; cases hbitF
      have hbEq : b = u ++ [x] ++ v ++ [!x] ++ r := by
        have hEq0 : encodeTraceBlocks cs [] ++ b.map Sum.inr =
            pre ++ (u ++ [x] ++ v ++ [!x] ++ r).map Sum.inr := by
          simpa [encodeTraceBlocks] using hw'
        have hpreEq : encodeTraceBlocks cs [] = pre := by
          have := congrArg (List.take pre.length) hEq0; simpa [hlenPre] using this
        rw [hpreEq] at hEq0; have hmapEq := List.append_cancel_left hEq0
        exact List.map_injective_iff.mpr Sum.inr_injective hmapEq
      have hneRev := (bool_ne_reverse_iff b).mpr ⟨u, v, r, x, hbEq, hlenUR⟩; apply hneRev; simp [b]

/-- Length-dependent decomposition of `v.foldl wndStep w`: for fixed `m = w.length` and stream `v`,
`wnd (w.map some ++ v) = w.drop d ++ z` for `(d, z)` independent of `w`'s letters. -/
theorem foldl_wndStep_decomp {α : Type} (m : ℕ) (v : List (Option α)) :
    ∃ (d : ℕ) (z : List α), ∀ w : List α, w.length = m → v.foldl wndStep w = w.drop d ++ z := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨0, [], fun w _ => by simp⟩
  | append_singleton v op ih =>
      obtain ⟨d, z, h⟩ := ih
      cases op with
      | some a =>
          refine ⟨d, z ++ [a], fun w hw => ?_⟩
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h w hw, wndStep, List.append_assoc]
      | none =>
          by_cases hlt : d < m
          · refine ⟨d + 1, z, fun w hw => ?_⟩
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h w hw, wndStep]
            have hne : w.drop d ≠ [] := by intro hnil; have := congrArg List.length hnil; simp [hw] at this; omega
            cases hwd : w.drop d with
            | nil => exact absurd hwd hne
            | cons c rest =>
                have hdrop1 : w.drop (d + 1) = rest := by rw [← List.drop_drop, hwd]; rfl
                simp [hdrop1]
          · refine ⟨m, z.tail, fun w hw => ?_⟩
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h w hw, wndStep,
              List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
            simp

/-- Theorem 9 sparse target function `f(n)` (`k` if `n = k * (t k + 3)` for some `k ≥ 1`, else `0`). -/
def lbaF (t : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => 1 ≤ k ∧ k * (t k + 3) = n) n

/-- Theorem 9 monotone envelope `g(n) = max { k ≥ 1 | k * (t k + 3) ≤ n }` (`0` if none). -/
def lbaG (t : ℕ → ℕ) (n : ℕ) : ℕ := Nat.findGreatest (fun k => 1 ≤ k ∧ k * (t k + 3) ≤ n) n

/-- Specification of nonzero `lbaF t n`. -/
theorem lbaF_spec {t : ℕ → ℕ} {n : ℕ} (h0 : lbaF t n ≠ 0) :
    1 ≤ lbaF t n ∧ lbaF t n * (t (lbaF t n) + 3) = n :=
  Nat.findGreatest_of_ne_zero (m := lbaF t n) rfl h0

/-- Specification of nonzero `lbaG t n`. -/
theorem lbaG_spec {t : ℕ → ℕ} {n : ℕ} (h0 : lbaG t n ≠ 0) :
    1 ≤ lbaG t n ∧ lbaG t n * (t (lbaG t n) + 3) ≤ n :=
  Nat.findGreatest_of_ne_zero (m := lbaG t n) rfl h0

/-- Exact evaluation `lbaF t (k * (t k + 3)) = k` for monotone `t` and `k ≥ 1`. -/
theorem lbaF_at_traceLen {t : ℕ → ℕ} (ht : Monotone t) {k : ℕ} (hk : 1 ≤ k) :
    lbaF t (k * (t k + 3)) = k := by
  have hle : k ≤ lbaF t (k * (t k + 3)) :=
    Nat.le_findGreatest (by have : k * 1 ≤ k * (t k + 3) := Nat.mul_le_mul_left k (by omega); omega)
      ⟨hk, rfl⟩
  obtain ⟨hk', heq⟩ := lbaF_spec (t := t) (n := k * (t k + 3)) (by omega)
  by_contra hne
  have hlt : k < lbaF t (k * (t k + 3)) := by omega
  have htle : t k ≤ t (lbaF t (k * (t k + 3))) := ht (Nat.le_of_lt hlt)
  have hstrict : k * (t k + 3) < lbaF t (k * (t k + 3)) * (t (lbaF t (k * (t k + 3))) + 3) :=
    calc k * (t k + 3) < lbaF t (k * (t k + 3)) * (t k + 3) :=
          Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ ≤ lbaF t (k * (t k + 3)) * (t (lbaF t (k * (t k + 3))) + 3) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Pointwise dominance `lbaF t m ≤ lbaG t n` whenever `m ≤ n`. -/
theorem lbaF_le_lbaG (t : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) : lbaF t m ≤ lbaG t n := by
  by_cases h0 : lbaF t m = 0
  · omega
  · obtain ⟨hk1, heq⟩ := lbaF_spec h0
    exact Nat.le_findGreatest (le_trans (Nat.findGreatest_le m) hmn) ⟨hk1, by rw [heq]; exact hmn⟩

/-- `lbaG t` is monotone. -/
theorem lbaG_mono (t : ℕ → ℕ) : Monotone (lbaG t) := by
  intro m n hmn
  by_cases h0 : lbaG t m = 0
  · omega
  · obtain ⟨hk1, hle⟩ := lbaG_spec h0
    exact Nat.le_findGreatest (le_trans (Nat.findGreatest_le m) hmn) ⟨hk1, le_trans hle hmn⟩

/-- At exact trace lengths `n = k * (t k + 3)` (`k ≥ 1`, `Monotone t`), `lbaG t n = k = lbaF t n`. -/
theorem lbaG_at_traceLen {t : ℕ → ℕ} (ht : Monotone t) {k : ℕ} (hk : 1 ≤ k) :
    lbaG t (k * (t k + 3)) = k := by
  apply le_antisymm
  · by_cases h0 : lbaG t (k * (t k + 3)) = 0
    · omega
    · obtain ⟨_, hle⟩ := lbaG_spec h0
      by_contra hgt; push Not at hgt; have htle : t k ≤ t (lbaG t (k * (t k + 3))) := ht (Nat.le_of_lt hgt)
      have hstrict : k * (t k + 3) < lbaG t (k * (t k + 3)) * (t (lbaG t (k * (t k + 3))) + 3) :=
        calc k * (t k + 3) < lbaG t (k * (t k + 3)) * (t k + 3) :=
              Nat.mul_lt_mul_of_pos_right hgt (by omega)
          _ ≤ lbaG t (k * (t k + 3)) * (t (lbaG t (k * (t k + 3))) + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
  · calc k = lbaF t (k * (t k + 3)) := (lbaF_at_traceLen ht hk).symm
      _ ≤ lbaG t (k * (t k + 3)) := lbaF_le_lbaG t le_rfl

/-- Unique start-head trace symbol `(q₀, blank)` in `TraceSym Q Γ`. -/
def q0Sym {Q Γ : Type} (M : DetLBA Q Γ) : TraceSym Q Γ := Sum.inl (Sum.inl (Sum.inr (M.q₀, M.blank)))

/-- Unprimed blank cell trace symbol in `TraceSym Q Γ`. -/
def blankSym {Q Γ : Type} (M : DetLBA Q Γ) : TraceSym Q Γ := Sum.inl (Sum.inl (Sum.inl M.blank))

/-- Decomposition of `traceWord M t k` (`k ≥ 1`) into its initial configuration block and tail. -/
theorem traceWord_eq_init_append {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    traceWord M t k =
      (q0Sym M :: List.replicate (k - 1) (blankSym M)) ++
      ((List.range (t k)).flatMap fun j =>
        match lbaStepN M (j + 1) (initLBACfg M hk) with
        | some c => encodeConfigStep (j + 1) c.toList
        | none => []) := by
  unfold traceWord; simp only [hk, ↓reduceDIte]; rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 1; simp [lbaStepN, initLBACfg_toList M hk, encodeConfigStep, initConfig, q0Sym, blankSym]

/-- In every word `y ∈ lbaTraceLang M t`, `q0Sym M` occurs at index `0` and nowhere else. -/
theorem q0Sym_only_at_zero {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ)
    {y : List (TraceSym Q Γ)} (hy : y ∈ lbaTraceLang M t) :
    y[0]? = some (q0Sym M) ∧ ∀ p : ℕ, 0 < p → y[p]? ≠ some (q0Sym M) := by
  obtain ⟨k, s, hk, _, rfl⟩ := hy; rw [traceWord_eq_init_append M t hk]
  simp only [List.cons_append, List.getElem?_cons_zero, true_and]; intro p hp
  cases p with
  | zero => omega
  | succ p' =>
      simp only [List.getElem?_cons_succ]; intro hbad
      have hmem : q0Sym M ∈ List.replicate (k - 1) (blankSym M) ++
          ((List.range (t k)).flatMap fun j =>
            match lbaStepN M (j + 1) (initLBACfg M hk) with
            | some c => encodeConfigStep (j + 1) c.toList
            | none => []) ++ (s ++ s.reverse).map Sum.inr := List.mem_of_getElem? hbad
      simp only [List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range, List.mem_map] at hmem
      rcases hmem with ((⟨_, hEq⟩ | ⟨j, _, hstepMem⟩) | ⟨b, _, hEq⟩)
      · simp [q0Sym, blankSym] at hEq
      · cases hst : lbaStepN M (j + 1) (initLBACfg M hk) with
        | none => rw [hst] at hstepMem; simp at hstepMem
        | some c =>
            rw [hst] at hstepMem
            have hprev : ∃ cPrev, lbaStep M cPrev = some c := by
              have h1 := hst; rw [lbaStepN_add] at h1
              cases hp0 : lbaStepN M j (initLBACfg M hk) with
              | none => rw [hp0] at h1; simp at h1
              | some cp => rw [hp0] at h1; exact ⟨cp, by simpa [lbaStepN] using h1⟩
            obtain ⟨cPrev, hcStep⟩ := hprev; have hneQ0 : c.state ≠ M.q₀ := lbaStep_state_ne_q₀ M hcStep
            unfold encodeConfigStep at hstepMem
            split_ifs at hstepMem with heven
            · simp only [List.mem_map] at hstepMem
              obtain ⟨d, hdMem, hdEq⟩ := hstepMem; simp only [q0Sym, Sum.inl.injEq] at hdEq
              simp only [LBACfg.toList, List.mem_ofFn] at hdMem; obtain ⟨idx, hidx⟩ := hdMem; rw [hdEq] at hidx
              by_cases hhead : idx = c.head
              · simp [hhead] at hidx; exact hneQ0 hidx.1
              · simp [hhead] at hidx
            · simp only [List.mem_map] at hstepMem
              obtain ⟨d, _, hdEq⟩ := hstepMem
              cases hdEq
      · cases hEq

/-- Reconstructs the unique active suffix of a window `w` of length `len` starting at `d₀`. -/
def reconstructTraceSuffix {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ)
    (len d₀ k bLen : ℕ) (bits : List Bool) : List (TraceSym Q Γ) :=
  if k = 0 then
    q0Sym M :: List.replicate (len - d₀ - 1) (blankSym M)
  else if len - d₀ ≤ k * (t k + 1) then
    (traceWord M t k).take (len - d₀)
  else
    let sPref := bits.take (min k bLen)
    traceWord M t k ++ (sPref ++ (bits.take k).reverse.take (bLen - k)).map Sum.inr

/-- Finite code space bounding `varReachCard (lbaTraceLang M t) n`. -/
abbrev Thm9Code (n G : ℕ) : Type := Fin (n + 1) × Option (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × (Fin G → Bool))

/-- Relational code invariant for active windows `w` of length `≤ n`. -/
def HasThm9Code {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) {n G : ℕ}
    (w : List (TraceSym Q Γ)) (code : Thm9Code n G) : Prop :=
  w.length = code.1.val ∧
  match code.2 with
  | none => ∀ d < w.length, ∀ z, w.drop d ++ z ∉ lbaTraceLang M t
  | some (d₀, k, bLen, f) =>
      (∀ d < w.length, d ≠ d₀.val → ∀ z, w.drop d ++ z ∉ lbaTraceLang M t) ∧
      w.drop d₀.val =
        reconstructTraceSuffix M t code.1.val d₀.val k.val bLen.val (List.ofFn f)

/-- Equal `Thm9Code` implies `VarMN (lbaTraceLang M t)` equivalence on `map some` streams. -/
theorem varMN_of_hasThm9Code {Q Γ : Type} (M : DetLBA Q Γ) (t : ℕ → ℕ) {n G : ℕ}
    {w₁ w₂ : List (TraceSym Q Γ)} {code : Thm9Code n G}
    (h₁ : HasThm9Code M t w₁ code) (h₂ : HasThm9Code M t w₂ code) :
    VarMN (lbaTraceLang M t) (w₁.map some) (w₂.map some) := by
  intro v; change wnd (w₁.map some ++ v) ∈ lbaTraceLang M t ↔ wnd (w₂.map some ++ v) ∈ lbaTraceLang M t
  rw [wnd_append, wnd_append, wnd_map_some, wnd_map_some]
  obtain ⟨d, z, hdecomp⟩ := foldl_wndStep_decomp code.1.val v; rw [hdecomp w₁ h₁.1, hdecomp w₂ h₂.1]
  by_cases hd : d < code.1.val
  · cases hc : code.2 with
    | none =>
        have hn1 := h₁.2; have hn2 := h₂.2; rw [hc] at hn1 hn2
        exact ⟨fun h => absurd h (hn1 d (h₁.1 ▸ hd) z), fun h => absurd h (hn2 d (h₂.1 ▸ hd) z)⟩
    | some tup =>
        rcases tup with ⟨d₀, k, bLen, f⟩
        have hs1 := h₁.2; have hs2 := h₂.2; rw [hc] at hs1 hs2
        by_cases heq : d = d₀.val
        · subst heq; rw [hs1.2, hs2.2]
        · exact ⟨fun h => absurd h (hs1.1 d (h₁.1 ▸ hd) heq z), fun h => absurd h (hs2.1 d (h₂.1 ▸ hd) heq z)⟩
  · rw [List.drop_eq_nil_of_le (by have := h₁.1; omega), List.drop_eq_nil_of_le (by have := h₂.1; omega)]

/-- Every active window `w` with `w.length ≤ n` admits a `Thm9Code n (3 * lbaG t n + 2)`. -/
theorem exists_hasThm9Code {Q Γ : Type} (M : DetLBA Q Γ) {t : ℕ → ℕ}
    (hH : HaltsIn M t) (ht : Monotone t) (n : ℕ)
    (w : List (TraceSym Q Γ)) (hw : w.length ≤ n) :
    ∃ code : Thm9Code n (3 * lbaG t n + 2), HasThm9Code M t w code := by
  classical
  let G := 3 * lbaG t n + 2
  by_cases hex : ∃ d < w.length, ∃ z, w.drop d ++ z ∈ lbaTraceLang M t
  · obtain ⟨d₀, hd₀, z₀, hz₀⟩ := hex
    have huniq : ∀ d < w.length, d ≠ d₀ → ∀ z, w.drop d ++ z ∉ lbaTraceLang M t := by
      intro d hd hne z hz; have hq0_d0 := q0Sym_only_at_zero M t hz₀; have hq0_d := q0Sym_only_at_zero M t hz
      have hget_at : ∀ {p : ℕ} {zz}, p < w.length →
          (w.drop p ++ zz)[0]? = w[p]? := fun {p zz} hp => by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, Nat.add_zero]
      have hw_d0 : w[d₀]? = some (q0Sym M) := by rw [← hget_at hd₀]; exact hq0_d0.1
      have hw_d : w[d]? = some (q0Sym M) := by rw [← hget_at hd]; exact hq0_d.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hbad := hq0_d.2 (d₀ - d) (by omega)
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, show d + (d₀ - d) = d₀ by omega] at hbad
        exact hbad hw_d0
      · have hbad := hq0_d0.2 (d - d₀) (by omega)
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, show d₀ + (d - d₀) = d by omega] at hbad
        exact hbad hw_d
    obtain ⟨k, s, hk1, hsLen, hyEq⟩ := hz₀
    let m := w.length - d₀
    have hm1 : 1 ≤ m := by omega
    have htwLen : (traceWord M t k).length = k * (t k + 1) := traceWord_length hH hk1
    have hsufTake : w.drop d₀ =
        (traceWord M t k ++ (s ++ s.reverse).map Sum.inr).take m := by
      have h := congrArg (List.take m) hyEq
      rwa [List.take_append_of_le_length (by simp [m]), List.take_of_length_le (by simp [m])] at h
    by_cases hmk : m ≤ k
    · refine ⟨(⟨w.length, by omega⟩,
        some (⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, fun _ => false)), rfl, huniq, ?_⟩
      rw [hsufTake]; have htw1 : 1 ≤ t k := (hH k hk1).1
      have hmk_tw : m ≤ (traceWord M t k).length := by
        rw [htwLen]; have : k * 1 ≤ k * (t k + 1) := Nat.mul_le_mul_left k (by omega); omega
      rw [List.take_append_of_le_length hmk_tw, traceWord_eq_init_append M t hk1]
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm', List.cons_append, List.take_succ_cons,
        List.take_append_of_le_length (by simp; omega), List.take_replicate, Nat.min_eq_left (by omega)]
      simp [reconstructTraceSuffix, m, hm']
    · by_cases hmtw : m ≤ k * (t k + 1)
      · have hk_le_n : k ≤ n := by omega
        refine ⟨(⟨w.length, by omega⟩,
          some (⟨d₀, by omega⟩, ⟨k, by omega⟩, ⟨0, by omega⟩, fun _ => false)), rfl, huniq, ?_⟩
        rw [hsufTake, List.take_append_of_le_length (by omega)]
        have hkne : k ≠ 0 := by omega
        simp [reconstructTraceSuffix, hkne, show w.length - d₀ ≤ k * (t k + 1) from hmtw, m]
      · have hk_le_n : k ≤ n := by
          have : k * 1 ≤ k * (t k + 1) := Nat.mul_le_mul_left k (by omega); omega
        have hk_le_G : k ≤ G := by
          by_cases hk3 : k < 3
          · dsimp only [G]; omega
          · have hkdiv1 : 1 ≤ k / 3 := by omega
            have htle : t (k / 3) ≤ t k := ht (Nat.div_le_self k 3)
            have hmul3 : (k / 3) * (t (k / 3) + 3) ≤ k * (t k + 1) := by
              have h1 : (k / 3) * (t (k / 3) + 3) ≤ (k / 3) * (3 * (t k + 1)) :=
                Nat.mul_le_mul_left _ (by have := (hH k hk1).1; omega)
              have h2 : (k / 3) * 3 ≤ k := Nat.div_mul_le_self k 3
              calc (k / 3) * (t (k / 3) + 3) ≤ ((k / 3) * 3) * (t k + 1) := by
                    simpa [Nat.mul_assoc] using h1
                _ ≤ k * (t k + 1) := Nat.mul_le_mul_right _ h2
            have hfg : k / 3 ≤ lbaG t n := Nat.le_findGreatest (by omega) ⟨hkdiv1, by omega⟩
            dsimp only [G]; omega
        let bLen := m - k * (t k + 1)
        have hbLen_le : bLen ≤ n := by omega
        let f : Fin G → Bool := fun i => s.getD i.val false
        have hof_take : ∀ r ≤ k, (List.ofFn f).take r = s.take r := fun r hr => by
          apply List.ext_getElem
          · simp [hsLen]; dsimp only [G] at hk_le_G; omega
          · intro i hi1 hi2
            simp only [List.getElem_take, List.getElem_ofFn, f, List.getD_eq_getElem?_getD]
            have his : i < s.length := by simp [hsLen] at hi2; omega
            simp [List.getElem?_eq_getElem his]
        refine ⟨(⟨w.length, by omega⟩, some (⟨d₀, by omega⟩, ⟨k, by omega⟩, ⟨bLen, by omega⟩, f)), rfl, huniq, ?_⟩
        rw [hsufTake, List.take_append, htwLen, List.take_of_length_le (by rw [htwLen]; omega), ← List.map_take]
        have hkne : k ≠ 0 := by omega
        have hnotLe : ¬ (w.length - d₀ ≤ k * (t k + 1)) := hmtw
        simp only [reconstructTraceSuffix, hkne, hnotLe, ↓reduceIte]; congr 2; change (s ++ s.reverse).take bLen = _
        have hsk : s.take k = s := List.take_of_length_le (le_of_eq hsLen)
        rw [List.take_append, hsLen, hof_take (min k bLen) (Nat.min_le_left _ _), hof_take k le_rfl, hsk]
        by_cases hbk : bLen ≤ k
        · rw [Nat.min_eq_right hbk]
        · rw [Nat.min_eq_left (by omega), hsk, List.take_of_length_le (by rw [hsLen]; omega)]
  · refine ⟨(⟨w.length, by omega⟩, none), rfl, ?_⟩
    intro d hd z hz; exact hex ⟨d, hd, z, hz⟩

/-- **Theorem 9 (GJL18, Complete LBA Sliding-Window Spectrum):**
For any deterministic LBA `M` halting on `a^k` in exact monotone time `t(k)`, the complement
language `L := lbaComplLang M t` is a one-counter language (hence context-free) satisfying
`FL a₀ L ∈ Θ(lbaF t)` (for every padding letter `a₀`) and `VL L ∈ Θ(lbaG t)`. -/
theorem gjl18_theorem9_lba_spectrum {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : DetLBA Q Γ) {t : ℕ → ℕ}
    (hH : HaltsIn M t) (ht : Monotone t) :
    let L := lbaComplLang M t
    IsOCALang L ∧ IsCFL L ∧
    (∀ (a₀ : TraceSym Q Γ) (n : ℕ), lbaF t n ≤ FL a₀ L n) ∧
    (∀ n : ℕ, lbaG t n ≤ VL L n) ∧
    (∀ a₀ : TraceSym Q Γ, IsTheta (FL a₀ L) (lbaF t)) ∧
    IsTheta (VL L) (lbaG t) := by
  classical
  dsimp only; have hOCA : IsOCALang (lbaComplLang M t) := lbaComplLang_isOCALang M t hH
  have hCFL : IsCFL (lbaComplLang M t) := oca_lang_isCFL hOCA
  have hFL_lb : ∀ (a₀ : TraceSym Q Γ) (n : ℕ), lbaF t n ≤ FL a₀ (lbaComplLang M t) n := by
    intro a₀ n
    by_cases h0 : lbaF t n = 0
    · omega
    · obtain ⟨hk1, hnEq⟩ := lbaF_spec h0
      let k := lbaF t n
      change 1 ≤ k at hk1; change k * (t k + 3) = n at hnEq; change k ≤ FL a₀ (lbaComplLang M t) n
      rw [lbaComplLang, FL_compl]
      let u : (Fin k → Bool) → List (TraceSym Q Γ) := fun f => traceWord M t k ++ (List.ofFn f).map Sum.inr
      have hdist : ∀ f₁ f₂ : Fin k → Bool, f₁ ≠ f₂ →
          ∃ z : List (TraceSym Q Γ), (u f₁ ++ z ∈ fixedLang a₀ (lbaTraceLang M t) n) ≠
            (u f₂ ++ z ∈ fixedLang a₀ (lbaTraceLang M t) n) := by
        intro f₁ f₂ hne; refine ⟨(List.ofFn f₁).reverse.map Sum.inr, ?_⟩
        have hlast_eq : ∀ f : Fin k → Bool, lastN a₀ n (u f ++ (List.ofFn f₁).reverse.map Sum.inr) =
              traceWord M t k ++ ((List.ofFn f) ++ (List.ofFn f₁).reverse).map Sum.inr := by
          intro f
          have hlen : (u f ++ (List.ofFn f₁).reverse.map Sum.inr).length = n := by
            simp only [u, List.length_append, traceWord_length hH hk1, List.length_map,
              List.length_ofFn, List.length_reverse]
            rw [← hnEq]; ring
          unfold lastN
          rw [ite_eq_left_iff.mpr (fun hc => absurd (le_of_eq hlen.symm) hc), hlen, Nat.sub_self, List.drop_zero]
          simp [u, List.append_assoc]
        have hm1 : u f₁ ++ (List.ofFn f₁).reverse.map Sum.inr ∈
            fixedLang a₀ (lbaTraceLang M t) n := by
          change lastN a₀ n _ ∈ lbaTraceLang M t; rw [hlast_eq f₁]; exact ⟨k, List.ofFn f₁, hk1, by simp, rfl⟩
        have hm2 : u f₂ ++ (List.ofFn f₁).reverse.map Sum.inr ∉
            fixedLang a₀ (lbaTraceLang M t) n := by
          change lastN a₀ n _ ∉ lbaTraceLang M t; rw [hlast_eq f₂]
          rintro ⟨k', s', hk1', hsLen', heqWord⟩
          have hlenEq : k' * (t k' + 3) = n := by
            have hc := congrArg List.length heqWord
            simp only [List.length_append, traceWord_length hH hk1, traceWord_length hH hk1',
              List.length_map, List.length_ofFn, List.length_reverse, hsLen'] at hc
            have h1 : k * (t k + 1) + (k + k) = n := by rw [← hnEq]; ring
            have h2 : k' * (t k' + 1) + (k' + k') = k' * (t k' + 3) := by ring
            omega
          have hkEq : k' = k := by
            have := lbaF_at_traceLen ht hk1'; rw [hlenEq] at this; exact this.symm
          subst hkEq; have htail := List.append_cancel_left heqWord
          have hbits := List.map_injective_iff.mpr Sum.inr_injective htail
          have hs1 : List.ofFn f₂ = s' := by
            have := congrArg (List.take k) hbits; simpa [hsLen'] using this
          rw [← hs1] at hbits; have hrevEq := List.append_cancel_left hbits
          have hfEq : List.ofFn f₁ = List.ofFn f₂ := List.reverse_injective hrevEq
          exact hne (funext fun i => by
            have := congrArg (fun l => l[i.val]?) hfEq; simpa using this)
        intro hiff; exact hm2 (Eq.mp hiff hm1)
      have hcard := card_le_fixedMinStates_of_dist a₀ (lbaTraceLang M t) n u hdist
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
      have hlog := Nat.log_mono_right (b := 2) hcard; rw [Nat.log_pow (by omega : 1 < 2)] at hlog
      exact hlog
  have hVL_lb : ∀ n : ℕ, lbaG t n ≤ VL (lbaComplLang M t) n := by
    intro n
    by_cases h0 : lbaG t n = 0
    · omega
    · obtain ⟨hk1, hleN⟩ := lbaG_spec h0
      let k := lbaG t n; let m := k * (t k + 3)
      have h1 : k = lbaF t m := (lbaF_at_traceLen ht hk1).symm
      calc lbaG t n = lbaF t m := h1
        _ ≤ FL (q0Sym M) (lbaComplLang M t) m := hFL_lb (q0Sym M) m
        _ ≤ VL (lbaComplLang M t) m := FL_le_VL (q0Sym M) (lbaComplLang M t) m
        _ ≤ VL (lbaComplLang M t) n := VL_mono (lbaComplLang M t) hleN
  have hVL_ub : IsBigO (VL (lbaComplLang M t)) (lbaG t) := by
    let B := (Fintype.card Q + 2) * (Fintype.card Γ + 2) * 4; let b := Nat.log 2 B + 1
    have hb1 : 1 ≤ b := by dsimp only [b]; omega
    have hB_pow : ∀ k : ℕ, 1 ≤ k → k * (t k + 3) ≤ 2 ^ (b * k) := by
      intro k hk; have htb := haltsIn_time_bound hH hk
      have hk2 : k ≤ k * k := by simpa using Nat.mul_le_mul_right k hk
      have hk_pow : k * k ≤ 4 ^ k := by
        have h1 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
        calc k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 h1
          _ = 4 ^ k := by rw [← Nat.mul_pow]
      have hG1 : 1 ≤ (Fintype.card Γ + 2) ^ k := Nat.one_le_pow k _ (by omega)
      have hQG : Fintype.card Q * (Fintype.card Γ) ^ k + 2 ≤
          (Fintype.card Q + 2) ^ k * (Fintype.card Γ + 2) ^ k := by
        have h1 : (Fintype.card Γ) ^ k ≤ (Fintype.card Γ + 2) ^ k := Nat.pow_le_pow_left (by omega) k
        have h2 : Fintype.card Q + 2 ≤ (Fintype.card Q + 2) ^ k := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ Fintype.card Q + 2) hk
        nlinarith
      have hBk : k * (t k + 3) ≤ B ^ k := by
        have hlin : k * (t k + 3) ≤ (Fintype.card Q * (Fintype.card Γ) ^ k + 2) * (k * k) := by nlinarith
        calc k * (t k + 3) ≤ (Fintype.card Q * (Fintype.card Γ) ^ k + 2) * (k * k) := hlin
          _ ≤ ((Fintype.card Q + 2) ^ k * (Fintype.card Γ + 2) ^ k) * 4 ^ k := Nat.mul_le_mul hQG hk_pow
          _ = B ^ k := by dsimp only [B]; rw [Nat.mul_pow, Nat.mul_pow]
      have hB2b : B ≤ 2 ^ b := Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) B)
      calc k * (t k + 3) ≤ (2 ^ b) ^ k := le_trans hBk (Nat.pow_le_pow_left hB2b k)
        _ = 2 ^ (b * k) := (Nat.pow_mul 2 b k).symm
    refine ⟨10 * b + 12, 2 ^ b, fun n hn => ?_⟩
    have hlog_ge_b : b ≤ Nat.log 2 n := by
      have h := Nat.log_mono_right (b := 2) hn; rw [Nat.log_pow (by omega : 1 < 2)] at h; exact h
    let k₀ := Nat.log 2 n / b
    have hk0_pos : 1 ≤ k₀ := Nat.div_pos hlog_ge_b (by omega)
    have hbk0 : b * k₀ ≤ Nat.log 2 n := Nat.mul_div_le (Nat.log 2 n) b
    have hk0_trace : k₀ * (t k₀ + 3) ≤ n :=
      le_trans (hB_pow k₀ hk0_pos)
        (le_trans (Nat.pow_le_pow_right (by omega) hbk0) (Nat.pow_log_le_self 2 (by
          have := Nat.one_le_pow b 2 (by omega); omega)))
    have hk0_le_g : k₀ ≤ lbaG t n :=
      Nat.le_findGreatest (by
        have : k₀ * 1 ≤ k₀ * (t k₀ + 3) := Nat.mul_le_mul_left k₀ (by omega); omega)
        ⟨hk0_pos, hk0_trace⟩
    have hg_pos : 1 ≤ lbaG t n := le_trans hk0_pos hk0_le_g
    have hlog_le_g : Nat.log 2 n ≤ 2 * b * lbaG t n := by
      have hdiv := Nat.lt_div_mul_add (a := Nat.log 2 n) (by omega : 0 < b)
      have hk0_p : 1 ≤ Nat.log 2 n / b := hk0_pos
      have h1 : (Nat.log 2 n / b) * b + b ≤ 2 * b * k₀ := by dsimp only [k₀]; nlinarith
      nlinarith
    rw [lbaComplLang, VL_compl]
    let G := 3 * lbaG t n + 2; let R := varReachFinset (lbaTraceLang M t) n
    have hexW : ∀ x : { q // q ∈ R }, ∃ w : List (TraceSym Q Γ), w.length ≤ n ∧
          Quotient.mk (varMNSetoid (lbaTraceLang M t)) (w.map some) = x.1 := by
      intro x; obtain ⟨u, hu, hq⟩ := (mem_varReachFinset_iff (lbaTraceLang M t) n x.1).mp x.2
      refine ⟨wnd u, hu u (List.prefix_refl u), ?_⟩
      rw [← hq]; exact Quotient.sound (fun v => (varMN_wnd_map_some _ u v).symm)
    let wOf : { q // q ∈ R } → List (TraceSym Q Γ) := fun x => Classical.choose (hexW x)
    have hwOf : ∀ x, (wOf x).length ≤ n ∧
        Quotient.mk (varMNSetoid (lbaTraceLang M t)) ((wOf x).map some) = x.1 :=
      fun x => Classical.choose_spec (hexW x)
    let cOf : { q // q ∈ R } → Thm9Code n G := fun x =>
      Classical.choose (exists_hasThm9Code M hH ht n (wOf x) (hwOf x).1)
    have hcOf : ∀ x, HasThm9Code M t (wOf x) (cOf x) := fun x =>
      Classical.choose_spec (exists_hasThm9Code M hH ht n (wOf x) (hwOf x).1)
    have hinj : Function.Injective cOf := by
      intro x y hxy; apply Subtype.ext; rw [← (hwOf x).2, ← (hwOf y).2]
      exact Quotient.sound (varMN_of_hasThm9Code M t (hcOf x) (hxy ▸ hcOf y))
    have hRcard : varReachCard (lbaTraceLang M t) n ≤ Fintype.card (Thm9Code n G) := by
      have := Fintype.card_le_of_injective cOf hinj; simpa [varReachCard, R] using this
    have hCodeLe : Fintype.card (Thm9Code n G) ≤ (n + 1) ^ 5 * 2 ^ (G + 1) := by
      simp only [Thm9Code, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool]
      let X := (n + 1) * ((n + 1) * ((n + 1) * 2 ^ G))
      have hX : 1 ≤ X := Nat.mul_pos (Nat.succ_pos n) (Nat.mul_pos (Nat.succ_pos n)
        (Nat.mul_pos (Nat.succ_pos n) (Nat.one_le_pow G 2 (by omega))))
      let Y := (n + 1) * X
      have hY : n + 1 ≤ Y := Nat.le_mul_of_pos_right (n + 1) hX
      have hlhs : (n + 1) * (X + 1) = Y + (n + 1) := by dsimp only [Y]; ring
      have hrhs : (n + 1) ^ 5 * (2 ^ G * 2) = Y * (2 * n + 2) := by dsimp only [Y, X]; ring
      rw [Nat.pow_succ 2 G]; change (n + 1) * (X + 1) ≤ _; rw [hlhs, hrhs]; nlinarith
    have hVL : VL (lbaTraceLang M t) n ≤ Nat.log 2 ((n + 1) ^ 5 * 2 ^ (G + 1)) :=
      Nat.log_mono_right (le_trans hRcard hCodeLe)
    have hm1 := log2_mul_le ((n + 1) ^ 5) (2 ^ (G + 1)); have hm2 := log2_pow_le (n + 1) 5
    have hm3 := log2_succ_le n
    have hm4 : Nat.log 2 (2 ^ (G + 1)) = G + 1 := Nat.log_pow (by omega : 1 < 2) (G + 1)
    dsimp only [G] at hm4 hVL ⊢; nlinarith
  have hFL_theta : ∀ a₀ : TraceSym Q Γ, IsTheta (FL a₀ (lbaComplLang M t)) (lbaF t) := by
    intro a₀; refine ⟨?_, ⟨1, by omega, 0, fun n _ => by simpa using hFL_lb a₀ n⟩⟩; obtain ⟨C, N, hCN⟩ := hVL_ub
    refine ⟨C, N, fun n hnN => ?_⟩
    by_cases h0 : lbaF t n = 0
    · have hempty : ∀ u : List (TraceSym Q Γ), u ∉ fixedLang a₀ (lbaTraceLang M t) n := by
        intro u hu; obtain ⟨k, s, hk1, hsLen, hwEq⟩ := hu
        have hlenN : k * (t k + 3) = n := by
          have hc := congrArg List.length hwEq
          simp only [lastN_length, List.length_append, traceWord_length hH hk1,
            List.length_map, List.length_reverse, hsLen] at hc
          nlinarith
        have hfk := lbaF_at_traceLen ht hk1; rw [hlenN, h0] at hfk; omega
      let D0 : RS59DFA Unit (TraceSym Q Γ) := { start := (), step := fun _ _ => (), accept := fun _ => false }
      have hcard1 : fixedMinStates a₀ (lbaTraceLang M t) n ≤ 1 := by
        simpa using fixedMinStates_le_of_dfa a₀ (lbaTraceLang M t) n D0
          (fun u => ⟨fun h => (by cases h), fun h => absurd h (hempty u)⟩)
      have hFL0 : FL a₀ (lbaComplLang M t) n = 0 := by
        rw [lbaComplLang, FL_compl]; have : FL a₀ (lbaTraceLang M t) n ≤ Nat.log 2 1 := Nat.log_mono_right hcard1
        simpa using this
      simp [hFL0]
    · obtain ⟨hk1, hnEq⟩ := lbaF_spec h0
      have hfgEq : lbaG t n = lbaF t n := by rw [← hnEq, lbaG_at_traceLen ht hk1, lbaF_at_traceLen ht hk1]
      have h1 := hCN n hnN; rw [hfgEq] at h1; exact le_trans (FL_le_VL a₀ (lbaComplLang M t) n) h1
  exact ⟨hOCA, hCFL, hFL_lb, hVL_lb, hFL_theta, ⟨hVL_ub, ⟨1, by omega, 0, fun n _ => by simpa using hVL_lb n⟩⟩⟩

end LBAOneCounterAndTheorem9

/-! ## Section 2: Polynomial-Time Odometer LBAs and `Theorem 10` (`Θ(n^{1/c})` Hierarchy) -/

section OdometerHierarchyTheorem10

/-- Pure-`ℕ` integer `c`-th root `⌊n^{1/c}⌋ := max { r ≤ n | r^c ≤ n }`. -/
def nthRootNat (c n : ℕ) : ℕ := Nat.findGreatest (fun r => r ^ c ≤ n) n

/-- `(nthRootNat c n) ^ c ≤ n` for all `c ≥ 1` and `n : ℕ`. -/
theorem nthRootNat_pow_le {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : (nthRootNat c n) ^ c ≤ n := by
  by_cases h0 : nthRootNat c n = 0
  · rw [h0, Nat.zero_pow (by omega)]; exact Nat.zero_le n
  · exact Nat.findGreatest_of_ne_zero (m := nthRootNat c n) rfl h0

/-- `n < (nthRootNat c n + 1) ^ c` for all `c ≥ 1` and `n : ℕ`. -/
theorem lt_succ_nthRootNat_pow {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    n < (nthRootNat c n + 1) ^ c := by
  by_cases hle : nthRootNat c n + 1 ≤ n
  · by_contra hge; push Not at hge
    have := Nat.le_findGreatest (P := fun r => r ^ c ≤ n) hle hge
    change nthRootNat c n + 1 ≤ nthRootNat c n at this; omega
  · have hnEq : nthRootNat c n = n := by
      have := Nat.findGreatest_le (P := fun r => r ^ c ≤ n) n; change nthRootNat c n ≤ n at this; omega
    rw [hnEq]
    calc n < n + 1 := Nat.lt_succ_self n
      _ = (n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 1) ^ c := Nat.pow_le_pow_right (by omega) hc

/-- General reduction from a `Θ(k^{c-1})`-time monotone `DetLBA` to GJL18 Theorem 10. -/
theorem theorem10_of_polyTime_lba {c A : ℕ} (hc : 1 ≤ c) (hA : 1 ≤ A)
    {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (M : DetLBA Q Γ) {t : ℕ → ℕ} (hH : HaltsIn M t) (ht : Monotone t)
    (hBnd : ∀ k : ℕ, 1 ≤ k → k ^ (c - 1) ≤ t k ∧ t k + 3 ≤ A * k ^ (c - 1)) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (a₀ : α) (L : Set (List α)), IsOCALang L ∧ IsCFL L ∧
      IsBigO (FL a₀ L) (nthRootNat c) ∧
      ¬ IsLittleOOf (FL a₀ L) (nthRootNat c) ∧
      IsTheta (VL L) (nthRootNat c) := by
  obtain ⟨hOCA, hCFL, hFL_lb, hVL_lb, _, ⟨hVL_ub, _⟩⟩ := gjl18_theorem9_lba_spectrum M hH ht
  let L := lbaComplLang M t; let a₀ : TraceSym Q Γ := q0Sym M
  have hg_le_root : ∀ n : ℕ, lbaG t n ≤ nthRootNat c n := by
    intro n
    by_cases h0 : lbaG t n = 0
    · omega
    · obtain ⟨hk1, hleN⟩ := lbaG_spec h0
      let g := lbaG t n
      change 1 ≤ g at hk1; change g * (t g + 3) ≤ n at hleN
      have hpow : g ^ c ≤ n := by
        have h1 : g ^ c = g * g ^ (c - 1) := by
          conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        have h2 : g * g ^ (c - 1) ≤ g * (t g + 3) := Nat.mul_le_mul_left g (by have := (hBnd g hk1).1; omega)
        omega
      exact Nat.le_findGreatest (by
        have : g * 1 ≤ g * (t g + 3) := Nat.mul_le_mul_left g (by omega); omega) hpow
  let B := A + 1
  have hBc_gt_A : A < B ^ c := by
    calc A < A + 1 := Nat.lt_succ_self A
      _ = B ^ 1 := (Nat.pow_one B).symm
      _ ≤ B ^ c := Nat.pow_le_pow_right (by dsimp only [B]; omega) hc
  have hroot_le_g : ∀ n ≥ B ^ c, nthRootNat c n ≤ 2 * B * lbaG t n := by
    intro n hn
    have hr_ge_B : B ≤ nthRootNat c n :=
      Nat.le_findGreatest (le_trans (by
        calc B = B ^ 1 := (Nat.pow_one B).symm
          _ ≤ B ^ c := Nat.pow_le_pow_right (by dsimp only [B]; omega) hc) hn) hn
    let k := nthRootNat c n / B
    have hk1 : 1 ≤ k := Nat.div_pos hr_ge_B (by dsimp only [B]; omega)
    have hBk : B * k ≤ nthRootNat c n := Nat.mul_div_le _ B
    have hk_trace : k * (t k + 3) ≤ n := by
      have h1 : k * (t k + 3) ≤ A * (k * k ^ (c - 1)) := by
        have := Nat.mul_le_mul_left k (hBnd k hk1).2; nlinarith
      have h2 : k * k ^ (c - 1) = k ^ c := by
        conv_rhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [h2] at h1
      have h3 : A * k ^ c ≤ (B * k) ^ c := by rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hBc_gt_A)
      exact le_trans h1 (le_trans h3 (le_trans (Nat.pow_le_pow_left hBk c) (nthRootNat_pow_le hc n)))
    have hk_le_g : k ≤ lbaG t n :=
      Nat.le_findGreatest (by
        have : k * 1 ≤ k * (t k + 3) := Nat.mul_le_mul_left k (by omega); omega) ⟨hk1, hk_trace⟩
    have hdiv := Nat.lt_div_mul_add (a := nthRootNat c n) (by dsimp only [B]; omega : 0 < B)
    have hk_pos' : 1 ≤ nthRootNat c n / B := hk1
    have hmul : (nthRootNat c n / B) * B + B ≤ 2 * B * k := by dsimp only [k]; nlinarith
    nlinarith
  have hVL_bigO : IsBigO (VL L) (nthRootNat c) := by
    obtain ⟨C, N, hCN⟩ := hVL_ub; refine ⟨C, N, fun n hn => le_trans (hCN n hn) ?_⟩
    have := Nat.mul_le_mul_left C (hg_le_root n); omega
  have hFL_bigO : IsBigO (FL a₀ L) (nthRootNat c) := by
    obtain ⟨C, N, hCN⟩ := hVL_bigO; exact ⟨C, N, fun n hn => le_trans (FL_le_VL a₀ L n) (hCN n hn)⟩
  have hVL_bigOmega : IsBigOmega (VL L) (nthRootNat c) := by
    refine ⟨2 * B, by dsimp only [B]; omega, B ^ c, fun n hn => ?_⟩
    exact le_trans (hroot_le_g n hn) (Nat.mul_le_mul_left (2 * B) (hVL_lb n))
  have hFL_not_littleO : ¬ IsLittleOOf (FL a₀ L) (nthRootNat c) := by
    intro ho; obtain ⟨N, hN⟩ := ho B (by dsimp only [B]; omega)
    let k := max 1 N
    have hk1 : 1 ≤ k := le_max_left 1 N
    let nk := k * (t k + 3)
    have hnk_ge : N ≤ nk := by
      have h1 : N ≤ k := le_max_right 1 N
      have h2 : k * 1 ≤ k * (t k + 3) := Nat.mul_le_mul_left k (by omega)
      omega
    have hFL_ge_k : k ≤ FL a₀ L nk := by
      have := hFL_lb a₀ nk; rwa [lbaF_at_traceLen ht hk1] at this
    have hroot_lt : nthRootNat c nk < B * k := by
      by_contra hge; push Not at hge
      have hpow1 : (B * k) ^ c ≤ nk := le_trans (Nat.pow_le_pow_left hge c) (nthRootNat_pow_le hc nk)
      have hpow2 : nk < (B * k) ^ c := by
        have h1 : nk ≤ A * (k * k ^ (c - 1)) := by
          have := Nat.mul_le_mul_left k (hBnd k hk1).2; dsimp only [nk]; nlinarith
        have h2 : k * k ^ (c - 1) = k ^ c := by
          conv_rhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [h2] at h1
        have hkc_pos : 0 < k ^ c := Nat.pow_pos (by omega)
        calc nk ≤ A * k ^ c := h1
          _ < B ^ c * k ^ c := Nat.mul_lt_mul_of_pos_right hBc_gt_A hkc_pos
          _ = (B * k) ^ c := (Nat.mul_pow B k c).symm
      omega
    have hsmall := hN nk hnk_ge; nlinarith
  exact ⟨TraceSym Q Γ, inferInstance, inferInstance, a₀, L, hOCA, hCFL,
    hFL_bigO, hFL_not_littleO, ⟨hVL_bigO, hVL_bigOmega⟩⟩

/-- Control states of the `d`-track unary odometer LBA (`d = c - 2 ≥ 1`). -/
inductive OdoQ (d : ℕ) : Type
  -- Initial control state `q₀`.
  | start
  -- Rightward scan on track `m`, with `carry = true` until a `false` cell is flipped to `true`.
  | right (m : Fin d) (carry : Bool)
  -- Leftward return to cell `0` after absorbing carry, then entering `right 0 true`.
  | leftKeep
  -- Leftward clearing sweep on track `m` after overflow, then advancing to `m + 1` or `acc`.
  | leftClr (m : Fin d)
  -- Halting accepting control state `qAcc`.
  | acc
  deriving DecidableEq

-- `Fintype` instance on `OdoQ d`.
noncomputable instance odoQFintype (d : ℕ) : Fintype (OdoQ d) :=
  Fintype.ofList
    ([OdoQ.start, OdoQ.leftKeep, OdoQ.acc] ++
     ((Finset.univ : Finset (Fin d)).toList.flatMap fun m =>
       [OdoQ.right m false, OdoQ.right m true, OdoQ.leftClr m]))
    (by
      intro q
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
        Finset.mem_toList, Finset.mem_univ, true_and]
      cases q with
      | start => exact Or.inl (Or.inl rfl)
      | leftKeep => exact Or.inl (Or.inr (Or.inl rfl))
      | acc => exact Or.inl (Or.inr (Or.inr rfl))
      | right m c => right; refine ⟨m, ?_⟩; cases c <;> simp
      | leftClr m => right; exact ⟨m, by simp⟩)

/-- Explicit `d`-track unary odometer deterministic LBA (`d ≥ 1`). -/
def odoLBA (d : ℕ) (hd : 1 ≤ d) : DetLBA (OdoQ d) (Fin d → Bool) where
  q₀ := .start
  qAcc := .acc
  blank := fun _ => false
  step q γ atL atR :=
    match q with
    | .start => some (.right ⟨0, hd⟩ true, γ, .stay)
    | .right m false => if atR then some (.leftKeep, γ, .stay) else some (.right m false, γ, .right)
    | .right m true =>
        if γ m = false then
          let γ' : Fin d → Bool := fun j => if j = m then true else γ j
          if atR then some (.leftKeep, γ', .stay) else some (.right m false, γ', .right)
        else
          if atR then some (.leftClr m, γ, .stay) else some (.right m true, γ, .right)
    | .leftKeep => if atL then some (.right ⟨0, hd⟩ true, γ, .stay) else some (.leftKeep, γ, .left)
    | .leftClr m =>
        let γ' : Fin d → Bool := fun j => if j = m then false else γ j
        if atL then
          some (if hm : m.val + 1 < d then .right ⟨m.val + 1, hm⟩ true else .acc, γ', .stay)
        else
          some (.leftClr m, γ', .left)
    | .acc => none
  no_left_fall q γ r _ _ dir := by
    rintro h rfl
    rcases q with _ | ⟨m, _ | _⟩ | _ | m | _ <;> dsimp only at h
    all_goals repeat (split_ifs at h)
    all_goals simp_all
  no_right_fall q γ l _ _ dir := by
    rintro h rfl
    rcases q with _ | ⟨m, _ | _⟩ | _ | m | _ <;> dsimp only at h
    all_goals repeat (split_ifs at h)
    all_goals simp_all
  no_return_q₀ q γ l r q' _ _ := by
    rintro h rfl
    rcases q with _ | ⟨m, _ | _⟩ | _ | m | _ <;> dsimp only at h
    all_goals repeat (split_ifs at h)
    all_goals simp at h
  acc_halts _ _ _ := rfl

/-- Exact cycle step count `odoS r k` to overflow the lowest `r` unary tracks on tape length `k`. -/
def odoS : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, k => (k + 1) * (odoS r k + 2 * k)

/-- `odoS r` is monotone in `k` for every `r : ℕ`. -/
theorem odoS_mono (r : ℕ) : Monotone (odoS r) := by
  induction r with
  | zero => intro _ _ _; simp [odoS]
  | succ r ih =>
      intro k₁ k₂ hk; simp only [odoS]; exact Nat.mul_le_mul (by omega) (Nat.add_le_add (ih hk) (by omega))

/-- Polynomial lower & upper bounds on `odoS r k` for `r ≥ 1, k ≥ 1`:
`k ^ (r + 1) ≤ odoS r k ≤ 6 ^ r * k ^ (r + 1)`. -/
theorem odoS_poly_bounds {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    k ^ (r + 1) ≤ odoS r k ∧ odoS r k ≤ 6 ^ r * k ^ (r + 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
      cases r with
      | zero =>
          simp only [odoS, Nat.zero_add, pow_one, show k ^ (1 + 1) = k * k by ring]
          constructor <;> nlinarith
      | succ r' =>
          obtain ⟨hlo, hhi⟩ := ih (by omega)
          change k ^ (r' + 1 + 1 + 1) ≤ (k + 1) * (odoS (r' + 1) k + 2 * k) ∧
            (k + 1) * (odoS (r' + 1) k + 2 * k) ≤ 6 ^ (r' + 1 + 1) * k ^ (r' + 1 + 1 + 1)
          have hpow : k ^ (r' + 1 + 1 + 1) = k * k ^ (r' + 1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          have h1 : k ≤ k ^ (r' + 1 + 1) := by
            calc k = k ^ 1 := (Nat.pow_one k).symm
              _ ≤ k ^ (r' + 1 + 1) := Nat.pow_le_pow_right hk (by omega)
          constructor
          · rw [hpow]
            have : k * k ^ (r' + 1 + 1) ≤ (k + 1) * (k ^ (r' + 1 + 1) + 2 * k) := by nlinarith
            exact le_trans this (Nat.mul_le_mul_left (k + 1) (by omega))
          · rw [hpow, show 6 ^ (r' + 1 + 1) = 6 * 6 ^ (r' + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
            have h6 : 1 ≤ 6 ^ (r' + 1) := Nat.one_le_pow _ 6 (by omega)
            have hstep1 : (k + 1) * (odoS (r' + 1) k + 2 * k) ≤
                (2 * k) * (6 ^ (r' + 1) * k ^ (r' + 1 + 1) + 2 * k ^ (r' + 1 + 1)) :=
              Nat.mul_le_mul (by omega) (by omega)
            nlinarith

/-- Exact `2 * k`-step execution of one rightward-and-return pass of `odoLBA d hd`. -/
theorem odoLBA_single_pass {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (m : Fin d)
    (tape : Fin k → Fin d → Bool) :
    (∀ p : ℕ, (hp : p < k) → (∀ i : Fin k, i.val < p → tape i m = true) → tape ⟨p, hp⟩ m = false →
      lbaStepN (odoLBA d hd) (2 * k)
        ({ state := .right m true, head := ⟨0, hk⟩, tape := tape } : LBACfg (OdoQ d) (Fin d → Bool) k) =
      some { state := .right ⟨0, hd⟩ true, head := ⟨0, hk⟩,
             tape := fun i j => if i = ⟨p, hp⟩ ∧ j = m then true else tape i j }) ∧
    ((∀ i : Fin k, tape i m = true) →
      lbaStepN (odoLBA d hd) (2 * k)
        ({ state := .right m true, head := ⟨0, hk⟩, tape := tape } : LBACfg (OdoQ d) (Fin d → Bool) k) =
      some { state := if hm : m.val + 1 < d then .right ⟨m.val + 1, hm⟩ true else .acc, head := ⟨0, hk⟩,
             tape := fun i j => if j = m then false else tape i j }) := by
  let mkC (q : OdoQ d) (p : ℕ) (hp : p < k) (tp : Fin k → Fin d → Bool) :
      LBACfg (OdoQ d) (Fin d → Bool) k :=
    { state := q, head := ⟨p, hp⟩, tape := tp }
  have hleftKeep : ∀ (pos : ℕ) (hpos : pos < k) (tp : Fin k → Fin d → Bool),
      lbaStepN (odoLBA d hd) (pos + 1) (mkC .leftKeep pos hpos tp) =
        some (mkC (.right ⟨0, hd⟩ true) 0 hk tp) := by
    intro pos; induction pos with
    | zero =>
        intro hpos tp; rw [Nat.zero_add, lbaStepN_one]
        exact lbaStep_stay (by simp [mkC, odoLBA]) rfl (fun _ _ => rfl)
    | succ pos ih =>
        intro hpos tp; rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, lbaStepN_add, lbaStepN_one]
        have h1 : lbaStep (odoLBA d hd) (mkC .leftKeep (pos + 1) hpos tp) =
            some (mkC .leftKeep pos (by omega) tp) :=
          lbaStep_left (by simp [mkC, odoLBA]) rfl (fun _ _ => rfl)
        rw [h1, Option.bind_some]; exact ih (by omega) tp
  have hrightFalse : ∀ (rem pos : ℕ) (hsum : pos + rem = k - 1) (tp : Fin k → Fin d → Bool),
      lbaStepN (odoLBA d hd) (rem + 1) (mkC (.right m false) pos (by omega) tp) =
        some (mkC .leftKeep (k - 1) (by omega) tp) := by
    intro rem; induction rem with
    | zero =>
        intro pos hsum tp
        have hpos : pos = k - 1 := by omega
        subst hpos
        have hatR : decide (k - 1 + 1 = k) = true := decide_eq_true (by omega)
        rw [Nat.zero_add, lbaStepN_one]; exact lbaStep_stay (by simp [mkC, odoLBA, hatR]) rfl (fun _ _ => rfl)
    | succ rem ih =>
        intro pos hsum tp; rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, lbaStepN_add, lbaStepN_one]
        have hatR : decide (pos + 1 = k) = false := decide_eq_false (by omega)
        have h1 : lbaStep (odoLBA d hd) (mkC (.right m false) pos (by omega) tp) =
            some (mkC (.right m false) (pos + 1) (by omega) tp) :=
          lbaStep_right (by simp [mkC, odoLBA, hatR]) rfl (fun _ _ => rfl)
        rw [h1, Option.bind_some]; exact ih (pos + 1) (by omega) tp
  have hrightTruePre : ∀ (steps : ℕ) (hsteps : steps < k), (∀ i : Fin k, i.val < steps → tape i m = true) →
      lbaStepN (odoLBA d hd) steps (mkC (.right m true) 0 hk tape) =
        some (mkC (.right m true) steps hsteps tape) := by
    intro steps; induction steps with
    | zero => intro _ _; rfl
    | succ steps ih =>
        intro hsteps htrue
        rw [lbaStepN_add, ih (by omega) (fun i hi => htrue i (by omega)), Option.bind_some, lbaStepN_one]
        have hatR : decide (steps + 1 = k) = false := decide_eq_false (by omega)
        have htm : tape ⟨steps, by omega⟩ m = true := htrue ⟨steps, by omega⟩ (Nat.lt_succ_self _)
        exact lbaStep_right (by simp [mkC, odoLBA, htm, hatR]) rfl (fun _ _ => rfl)
  constructor
  · intro p hp hpre hfalse
    let tp' : Fin k → Fin d → Bool := fun i j => if i = ⟨p, hp⟩ ∧ j = m then true else tape i j
    have htp'_at : tp' ⟨p, hp⟩ = (fun j => if j = m then true else tape ⟨p, hp⟩ j) := by funext j; simp [tp']
    change lbaStepN (odoLBA d hd) (2 * k) (mkC (.right m true) 0 hk tape) =
      some (mkC (.right ⟨0, hd⟩ true) 0 hk tp')
    rw [show 2 * k = p + 1 + (2 * k - p - 1) by omega, lbaStepN_add, lbaStepN_add,
      hrightTruePre p hp hpre, Option.bind_some, lbaStepN_one]
    by_cases hlast : p + 1 = k
    · have hatR : decide (p + 1 = k) = true := decide_eq_true hlast
      have h1 : lbaStep (odoLBA d hd) (mkC (.right m true) p hp tape) =
          some (mkC .leftKeep p hp tp') :=
        lbaStep_stay (by simp [mkC, odoLBA, hfalse, hatR, htp'_at]) rfl
          (fun i hi => by funext j; simp [mkC, tp', hi])
      rw [h1, Option.bind_some, show 2 * k - p - 1 = p + 1 by omega]; exact hleftKeep p hp tp'
    · have hatR : decide (p + 1 = k) = false := decide_eq_false hlast
      have h1 : lbaStep (odoLBA d hd) (mkC (.right m true) p hp tape) =
          some (mkC (.right m false) (p + 1) (by omega) tp') :=
        lbaStep_right (by simp [mkC, odoLBA, hfalse, hatR, htp'_at]) rfl
          (fun i hi => by funext j; simp [mkC, tp', hi])
      rw [h1, Option.bind_some, show 2 * k - p - 1 = ((k - 2 - p) + 1) + ((k - 1) + 1) by omega, lbaStepN_add,
        hrightFalse (k - 2 - p) (p + 1) (by omega) tp', Option.bind_some]
      exact hleftKeep (k - 1) (by omega) tp'
  · intro hall
    change lbaStepN (odoLBA d hd) (2 * k) (mkC (.right m true) 0 hk tape) = _
    rw [show 2 * k = (k - 1) + 1 + ((k - 1) + 1) by omega, lbaStepN_add, lbaStepN_add,
      hrightTruePre (k - 1) (by omega) (fun i _ => hall i), Option.bind_some, lbaStepN_one]
    have hatR : decide (k - 1 + 1 = k) = true := decide_eq_true (by omega)
    have htm : tape ⟨k - 1, by omega⟩ m = true := hall _
    have h1 : lbaStep (odoLBA d hd) (mkC (.right m true) (k - 1) (by omega) tape) =
        some (mkC (.leftClr m) (k - 1) (by omega) tape) :=
      lbaStep_stay (by simp [mkC, odoLBA, htm, hatR]) rfl (fun _ _ => rfl)
    rw [h1, Option.bind_some]
    have hclr : ∀ (pos : ℕ) (hpos : pos < k) (tp : Fin k → Fin d → Bool),
        lbaStepN (odoLBA d hd) (pos + 1) (mkC (.leftClr m) pos hpos tp) =
          some (mkC (if hm : m.val + 1 < d then .right ⟨m.val + 1, hm⟩ true else .acc) 0 hk
            (fun i j => if i.val ≤ pos ∧ j = m then false else tp i j)) := by
      intro pos; induction pos with
      | zero =>
          intro hpos tp; rw [Nat.zero_add, lbaStepN_one]
          refine lbaStep_stay (by simp [mkC, odoLBA]) rfl fun i hi => ?_
          funext j
          have hnotLe : ¬ i.val ≤ 0 := fun hle => hi (Fin.ext (Nat.le_zero.mp hle)); simp [mkC, hnotLe]
      | succ pos ih =>
          intro hpos tp; rw [show pos + 1 + 1 = 1 + (pos + 1) by omega, lbaStepN_add, lbaStepN_one]
          let tp1 : Fin k → Fin d → Bool := fun i =>
            if i = ⟨pos + 1, hpos⟩ then (fun j => if j = m then false else tp ⟨pos + 1, hpos⟩ j)
            else tp i
          have hst : lbaStep (odoLBA d hd) (mkC (.leftClr m) (pos + 1) hpos tp) =
              some (mkC (.leftClr m) pos (by omega) tp1) :=
            lbaStep_left (by simp [mkC, odoLBA, tp1]) rfl
              (fun i hi => by simp [mkC, tp1, hi])
          rw [hst, Option.bind_some, ih (by omega) tp1]; congr 1; simp only [mkC, LBACfg.mk.injEq, true_and]
          funext i j
          by_cases hj : j = m
          · subst hj
            by_cases hleP : i.val ≤ pos
            · have hle1 : i.val ≤ pos + 1 := by omega
              simp [hleP, hle1]
            · by_cases heq1 : i.val = pos + 1
              · have hiEq : i = ⟨pos + 1, hpos⟩ := Fin.ext heq1
                simp [tp1, hiEq]
              · have hnot1 : ¬ i.val ≤ pos + 1 := by omega
                have hiNe : i ≠ ⟨pos + 1, hpos⟩ := fun h => heq1 (congrArg Fin.val h); simp [hleP, hnot1, tp1, hiNe]
          · by_cases hiEq : i = ⟨pos + 1, hpos⟩ <;> simp [hj, tp1, hiEq]
    rw [hclr (k - 1) (by omega) tape]; congr 1; simp only [mkC, LBACfg.mk.injEq, true_and]
    funext i j
    have hle : i.val ≤ k - 1 := by have := i.isLt; omega
    simp [hle]

/-- `odoLBA d hd` halts on `a^k` in exact time `t(k) = 1 + odoS d k`. -/
theorem odoLBA_haltsIn (d : ℕ) (hd : 1 ≤ d) :
    HaltsIn (odoLBA d hd) (fun k => 1 + odoS d k) := by
  intro k hk
  let mkC (q : OdoQ d) (tp : Fin k → Fin d → Bool) : LBACfg (OdoQ d) (Fin d → Bool) k :=
    { state := q, head := ⟨0, hk⟩, tape := tp }
  have hcycle : ∀ (r : ℕ) (hr : r ≤ d) (tape : Fin k → Fin d → Bool),
      (∀ (i : Fin k) (j : Fin d), j.val < r → tape i j = false) →
      lbaStepN (odoLBA d hd) (odoS r k) (mkC (.right ⟨0, hd⟩ true) tape) =
        some (mkC (if hlt : r < d then .right ⟨r, hlt⟩ true else .acc) tape) := by
    intro r; induction r with
    | zero =>
        intro _ tape _; have hd0 : 0 < d := hd; simp [mkC, odoS, hd0, lbaStepN]
    | succ r ih =>
        intro hr tape hzero
        have hr_lt : r < d := by omega
        let m : Fin d := ⟨r, hr_lt⟩
        let tpAt : ℕ → Fin k → Fin d → Bool := fun p i j => if i.val < p ∧ j = m then true else tape i j
        have htpAt0 : tpAt 0 = tape := by funext i j; simp [tpAt]
        have hloop : ∀ (cnt p : ℕ) (hsum : p + cnt = k), lbaStepN (odoLBA d hd) (cnt * (odoS r k + 2 * k))
              (mkC (.right ⟨0, hd⟩ true) (tpAt p)) =
            some (mkC (.right ⟨0, hd⟩ true) (tpAt k)) := by
          intro cnt; induction cnt with
          | zero => intro p hsum; rw [show p = k by omega, Nat.zero_mul]; rfl
          | succ cnt ihC =>
              intro p hsum
              have hp : p < k := by omega
              rw [show (cnt + 1) * (odoS r k + 2 * k) =
                odoS r k + 2 * k + cnt * (odoS r k + 2 * k) by ring, lbaStepN_add, lbaStepN_add]
              have hzP : ∀ (i : Fin k) (j : Fin d), j.val < r → tpAt p i j = false := by
                intro i j hj
                have hne : j ≠ m := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
                simp [tpAt, hne, hzero i j (Nat.lt_succ_of_lt hj)]
              rw [ih (Nat.le_of_lt hr_lt) (tpAt p) hzP, Option.bind_some]; simp only [hr_lt, ↓reduceDIte]
              have habs := (odoLBA_single_pass hd hk m (tpAt p)).1 p hp
                (fun i hi => by simp [tpAt, hi])
                (by simp [tpAt, hzero ⟨p, hp⟩ m (Nat.lt_succ_self r)])
              change (lbaStepN (odoLBA d hd) (2 * k) (mkC (.right m true) (tpAt p))).bind _ = _
              rw [habs, Option.bind_some]
              have htpNext : (fun (i : Fin k) (j : Fin d) =>
                  if i = ⟨p, hp⟩ ∧ j = m then true else tpAt p i j) = tpAt (p + 1) := by
                funext i j
                by_cases hj : j = m
                · subst hj
                  by_cases hiEq : i = ⟨p, hp⟩
                  · subst hiEq; simp [tpAt]
                  · have hneV : i.val ≠ p := fun h => hiEq (Fin.ext h)
                    have hiff : (i.val < p + 1) ↔ (i.val < p) := by omega
                    simp [hiEq, tpAt, hiff]
                · simp [hj, tpAt]
              change lbaStepN (odoLBA d hd) _ (mkC (.right ⟨0, hd⟩ true) _) = _; rw [htpNext]
              exact ihC (p + 1) (by omega)
        simp only [odoS]
        rw [show (k + 1) * (odoS r k + 2 * k) =
            k * (odoS r k + 2 * k) + odoS r k + 2 * k by ring,
          lbaStepN_add, lbaStepN_add, ← htpAt0, hloop k 0 (by omega), Option.bind_some]
        have hzK : ∀ (i : Fin k) (j : Fin d), j.val < r → tpAt k i j = false := by
          intro i j hj
          have hne : j ≠ m := fun h => by have := congrArg Fin.val h; dsimp only [m] at this; omega
          simp [tpAt, hne, hzero i j (Nat.lt_succ_of_lt hj)]
        rw [ih (Nat.le_of_lt hr_lt) (tpAt k) hzK, Option.bind_some]; simp only [hr_lt, ↓reduceDIte]
        have hov := (odoLBA_single_pass hd hk m (tpAt k)).2 (fun i => by simp [tpAt, i.isLt])
        change lbaStepN (odoLBA d hd) (2 * k) (mkC (.right m true) (tpAt k)) = _; rw [hov]; congr 1
        simp only [mkC, LBACfg.mk.injEq, true_and]; refine ⟨rfl, ?_⟩
        funext i j
        by_cases hj : j = m
        · subst hj
          rw [htpAt0]; simpa using (hzero i m (Nat.lt_succ_self r)).symm
        · simp [hj, tpAt]
  refine ⟨by dsimp only; omega, mkC .acc (fun _ _ => false), ?_, rfl⟩
  dsimp only; rw [lbaStepN_add, lbaStepN_one]
  have h0 : lbaStep (odoLBA d hd) (initLBACfg (odoLBA d hd) hk) =
      some (mkC (.right ⟨0, hd⟩ true) (fun _ _ => false)) :=
    lbaStep_stay rfl rfl (fun _ _ => rfl)
  rw [h0, Option.bind_some]; simpa [mkC] using hcycle d le_rfl (fun _ _ => false) (fun _ _ _ => rfl)

/-- **Theorem 10 (GJL18, Complete `Θ(n^{1/c})` One-Counter Space Hierarchy):**
For every `c ≥ 1`, there exists a one-counter language `L_c` (hence context-free) over a finite
alphabet with padding letter `a₀` such that `FL a₀ L_c ∈ O(n^{1/c}) \ o(n^{1/c})` and
`VL L_c ∈ Θ(n^{1/c})` (where `n^{1/c}` is `nthRootNat c n = ⌊n^{1/c}⌋`). -/
theorem gjl18_theorem10_one_counter_hierarchy (c : ℕ) (hc : 1 ≤ c) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (a₀ : α) (L : Set (List α)), IsOCALang L ∧ IsCFL L ∧
      IsBigO (FL a₀ L) (nthRootNat c) ∧
      ¬ IsLittleOOf (FL a₀ L) (nthRootNat c) ∧
      IsTheta (VL L) (nthRootNat c) := by
  by_cases hc1 : c = 1
  · subst hc1
    exact theorem10_of_polyTime_lba le_rfl (A := 4) (by omega) constTimeLBA
      constTimeLBA_haltsIn (fun _ _ _ => le_rfl) (fun k _ => by simp)
  · by_cases hc2 : c = 2
    · subst hc2
      exact theorem10_of_polyTime_lba (by omega) (A := 4) (by omega) linearTimeLBA
        linearTimeLBA_haltsIn (fun _ _ h => h) (fun k hk => by simp; omega)
    · have hd : 1 ≤ c - 2 := by omega
      have hcd : c - 1 = (c - 2) + 1 := by omega
      exact theorem10_of_polyTime_lba hc (A := 6 ^ (c - 2) + 4) (by
          have := Nat.one_le_pow (c - 2) 6 (by omega); omega)
        (odoLBA (c - 2) hd) (odoLBA_haltsIn (c - 2) hd)
        (fun k₁ k₂ hk => Nat.add_le_add_left (odoS_mono (c - 2) hk) 1)
        (fun k hk => by
          obtain ⟨hlo, hhi⟩ := odoS_poly_bounds hd hk; rw [hcd]
          have hpow1 : 1 ≤ k ^ ((c - 2) + 1) := Nat.one_le_pow _ k hk
          constructor
          · omega
          · rw [Nat.add_mul]; omega)

end OdometerHierarchyTheorem10

/-! ## Section 3: Deterministic Finite-Turn One-Counter Recognizers (`Cor 13`, `Thms 15–16`) -/

section DetOCAAndLogSquaredTheorems

/-- Helper: sliding a length-`n` word `w` by a suffix `z` of length `≤ n` drops `z.length` symbols. -/
theorem lastN_eq_drop_append {α : Type} (a₀ : α) {n : ℕ} {w z : List α}
    (hw : w.length = n) (hz : z.length ≤ n) :
    lastN a₀ n (w ++ z) = w.drop z.length ++ z := by
  unfold lastN
  have hge : n ≤ (w ++ z).length := by simp [hw]
  rw [ite_eq_left_iff.mpr (fun h => absurd hge h),
    show (w ++ z).length - n = z.length by simp [hw], List.drop_append,
    Nat.sub_eq_zero_of_le (by rw [hw]; exact hz), List.drop_zero]

/-- `boolToTri` is injective (`true ↦ .a`, `false ↦ .b`). -/
theorem boolToTri_injective : Function.Injective boolToTri := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

/-- `boolToQuad` is injective (`true ↦ .a`, `false ↦ .b`). -/
theorem boolToQuad_injective : Function.Injective boolToQuad := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

/-- One-step `.stay` reduction for `DetOCA.runFrom`. -/
theorem runFrom_stay {Q α : Type} {D : DetOCA Q α} {q q' : Q} (c : ℕ) (a : α) (w : List α)
    (h : D.step q (decide (1 ≤ c)) a = (q', .stay)) :
    (D.runFrom q c (a :: w)).1 = (D.runFrom q' c w).1 ∧
    ∀ p, countTurnsAux p (D.runFrom q c (a :: w)).2.2 =
      countTurnsAux p (D.runFrom q' c w).2.2 := by
  simp [DetOCA.runFrom, h, applyCounterOp, countTurnsAux]

/-- One-step `.inc` reduction for `DetOCA.runFrom`. -/
theorem runFrom_inc {Q α : Type} {D : DetOCA Q α} {q q' : Q} (c : ℕ) (a : α) (w : List α)
    (h : D.step q (decide (1 ≤ c)) a = (q', .inc)) :
    (D.runFrom q c (a :: w)).1 = (D.runFrom q' (c + 1) w).1 ∧
    countTurnsAux none (D.runFrom q c (a :: w)).2.2 =
      countTurnsAux (some true) (D.runFrom q' (c + 1) w).2.2 ∧
    countTurnsAux (some true) (D.runFrom q c (a :: w)).2.2 =
      countTurnsAux (some true) (D.runFrom q' (c + 1) w).2.2 ∧
    countTurnsAux (some false) (D.runFrom q c (a :: w)).2.2 =
      1 + countTurnsAux (some true) (D.runFrom q' (c + 1) w).2.2 := by
  simp [DetOCA.runFrom, h, applyCounterOp, countTurnsAux]

/-- One-step `.dec` reduction for `DetOCA.runFrom`. -/
theorem runFrom_dec {Q α : Type} {D : DetOCA Q α} {q q' : Q} (c : ℕ) (a : α) (w : List α)
    (h : D.step q (decide (1 ≤ c)) a = (q', .dec)) :
    (D.runFrom q c (a :: w)).1 = (D.runFrom q' (c - 1) w).1 ∧
    countTurnsAux none (D.runFrom q c (a :: w)).2.2 =
      countTurnsAux (some false) (D.runFrom q' (c - 1) w).2.2 ∧
    countTurnsAux (some false) (D.runFrom q c (a :: w)).2.2 =
      countTurnsAux (some false) (D.runFrom q' (c - 1) w).2.2 ∧
    countTurnsAux (some true) (D.runFrom q c (a :: w)).2.2 =
      1 + countTurnsAux (some false) (D.runFrom q' (c - 1) w).2.2 := by
  simp [DetOCA.runFrom, h, applyCounterOp, countTurnsAux]

/-- Absorbing sink-state evaluation for `DetOCA.runFrom`. -/
theorem runFrom_sink {Q α : Type} {D : DetOCA Q α} {q : Q}
    (hsink : ∀ p a, D.step q p a = (q, .stay)) (c : ℕ) (w : List α) :
    (D.runFrom q c w).1 = q ∧ ∀ p, countTurnsAux p (D.runFrom q c w).2.2 = 0 := by
  induction w generalizing c with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons a w ih =>
      obtain ⟨hf, ht⟩ := runFrom_stay c a w (hsink _ a)
      exact ⟨hf.trans (ih c).1, fun p => (ht p).trans ((ih c).2 p)⟩

/-- Splitting `s :: w = v.map f ++ List.replicate j endSym` at the head symbol. -/
theorem split_map_replicate {α : Type} {f : Bool → α} {endSym s : α}
    {w : List α} {v : List Bool} {j : ℕ}
    (h : s :: w = v.map f ++ List.replicate j endSym) :
    (s = endSym ∧ v = [] ∧ 1 ≤ j ∧ w = List.replicate (j - 1) endSym) ∨
    ∃ b v', s = f b ∧ v = b :: v' ∧ w = v'.map f ++ List.replicate j endSym := by
  cases v with
  | nil => cases j with
    | zero => simp at h
    | succ j' =>
        simp only [List.map_nil, List.nil_append, List.replicate_succ, List.cons.injEq] at h
        exact Or.inl ⟨h.1, rfl, by omega, by simpa using h.2⟩
  | cons b v' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h; exact Or.inr ⟨b, v', h.1, rfl, h.2⟩

/-- Tail-repeat characterization for a `0`-turn accepting loop on `endSym` with rejecting sink. -/
theorem runFrom_tail_rep {Q α : Type} [DecidableEq α] {D : DetOCA Q α} {qAcc qSink : Q}
    {endSym : α} (haccT : D.accept qAcc = true) (haccF : D.accept qSink = false)
    (hsink : ∀ p a, D.step qSink p a = (qSink, .stay))
    (hloop : ∀ p a, D.step qAcc p a = if a = endSym then (qAcc, .stay) else (qSink, .stay))
    (c : ℕ) (w : List α) :
    (D.accept (D.runFrom qAcc c w).1 = true ↔ ∃ j, w = List.replicate j endSym) ∧
    ∀ p, countTurnsAux p (D.runFrom qAcc c w).2.2 = 0 := by
  induction w generalizing c with
  | nil => exact ⟨⟨fun _ => ⟨0, rfl⟩, fun _ => haccT⟩, fun _ => rfl⟩
  | cons a w ih =>
      by_cases ha : a = endSym
      · subst ha
        obtain ⟨hf, ht⟩ := runFrom_stay (D := D) (q := qAcc) (q' := qAcc) c a w (by simp [hloop])
        refine ⟨?_, fun p => (ht p).trans ((ih c).2 p)⟩
        rw [hf, (ih c).1]
        exact ⟨fun ⟨j, hj⟩ => ⟨j + 1, by simp [List.replicate_succ, hj]⟩, fun ⟨j, hj⟩ => by
          cases j with | zero => simp at hj | succ j' => exact ⟨j', (List.cons.inj hj).2⟩⟩
      · obtain ⟨hf, ht⟩ := runFrom_stay (D := D) (q := qAcc) (q' := qSink) c a w
          (by rw [hloop]; exact ite_eq_right_iff.mpr fun hc => absurd hc ha)
        obtain ⟨hsF, hsT⟩ := runFrom_sink hsink c w; refine ⟨?_, fun p => (ht p).trans (hsT p)⟩; rw [hf, hsF, haccF]
        refine ⟨fun h => Bool.noConfusion h, fun ⟨j, hj⟩ => False.elim ?_⟩
        cases j with | zero => cases hj | succ _ => exact ha (List.cons.inj hj).1

/-- Real-time deterministic `1`-turn one-counter automaton recognizing `L5` (`Section 5`). -/
def l5DetOCA : DetOCA (Fin 4) Bool where
  start := 0
  accept q := decide (q = 1 ∨ q = 2)
  step q onPos b :=
    if q = 0 then if b then (1, .stay) else (3, .stay)
    else if q = 1 then if b then (2, .stay) else (1, .inc)
    else if q = 2 then if onPos then (2, .dec) else (3, .stay) else (3, .stay)
  zero_no_dec q b := by split_ifs <;> intro h <;> cases h; assumption

/-- Exact language and `1`-turn certificate for `l5DetOCA`. -/
theorem l5DetOCA_spec : l5DetOCA.lang = L5 ∧ l5DetOCA.IsKTurn 1 := by
  have h3 := runFrom_sink (D := l5DetOCA) (q := 3) (fun _ _ => rfl)
  have h2 : ∀ (c : ℕ) (w : List Bool), (l5DetOCA.accept (l5DetOCA.runFrom 2 c w).1 = true ↔ w.length ≤ c) ∧
      countTurnsAux (some false) (l5DetOCA.runFrom 2 c w).2.2 = 0 ∧
      countTurnsAux none (l5DetOCA.runFrom 2 c w).2.2 = 0 ∧
      countTurnsAux (some true) (l5DetOCA.runFrom 2 c w).2.2 ≤ 1 := by
    intro c w; induction w generalizing c with
    | nil => exact ⟨⟨fun _ => Nat.zero_le c, fun _ => rfl⟩, rfl, rfl, Nat.zero_le 1⟩
    | cons b w ih =>
        by_cases hc : 1 ≤ c
        · obtain ⟨hf, hN, hF, hT⟩ := runFrom_dec (D := l5DetOCA) (q := 2) (q' := 2) c b w
            (by change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_true hc]; rfl)
          obtain ⟨ihA, ihF, _, _⟩ := ih (c - 1); rw [hf, ihA, hF, hN, hT, ihF]
          exact ⟨by simp; omega, rfl, rfl, le_refl 1⟩
        · obtain ⟨hf, ht⟩ := runFrom_stay (D := l5DetOCA) (q := 2) (q' := 3) c b w
            (by change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_false hc]; rfl)
          obtain ⟨h3s, h3t⟩ := h3 c w; rw [hf, h3s, ht, ht, ht, h3t, h3t, h3t]
          exact ⟨⟨fun h => Bool.noConfusion h, fun h => by simp at h; omega⟩, rfl, rfl, Nat.zero_le 1⟩
  have h1 : ∀ (c : ℕ) (w : List Bool),
      (l5DetOCA.accept (l5DetOCA.runFrom 1 c w).1 = true ↔ w.length ≤ c + 1 + 2 * leadingBs w) ∧
      countTurnsAux (some true) (l5DetOCA.runFrom 1 c w).2.2 ≤ 1 ∧
      countTurnsAux none (l5DetOCA.runFrom 1 c w).2.2 ≤ 1 := by
    intro c w; induction w generalizing c with
    | nil => exact ⟨⟨fun _ => by simp, fun _ => rfl⟩, Nat.zero_le 1, Nat.zero_le 1⟩
    | cons b w ih =>
        cases b with
        | false =>
            obtain ⟨hf, hN, hT, _⟩ := runFrom_inc (D := l5DetOCA) (q := 1) (q' := 1) c false w rfl
            obtain ⟨ihA, ihT, _⟩ := ih (c + 1); rw [hf, ihA, hT, hN]; exact ⟨by simp [leadingBs]; omega, ihT, ihT⟩
        | true =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := l5DetOCA) (q := 1) (q' := 2) c true w rfl
            obtain ⟨h2A, _, _, h2T⟩ := h2 c w; rw [hf, h2A, ht, ht]; exact ⟨by simp [leadingBs], h2T, by omega⟩
  constructor
  · ext w; rw [mem_L5_iff]; dsimp only [DetOCA.lang]
    cases w with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => by simp at h⟩
    | cons b rest =>
        cases b with
        | false =>
            obtain ⟨hf, _⟩ := runFrom_stay (D := l5DetOCA) (q := 0) (q' := 3) 0 false rest rfl
            change l5DetOCA.accept (l5DetOCA.runFrom 0 0 (false :: rest)).1 = true ↔ _
            rw [hf, (h3 0 rest).1]; exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h, _⟩ => by simp at h⟩
        | true =>
            obtain ⟨hf, _⟩ := runFrom_stay (D := l5DetOCA) (q := 0) (q' := 1) 0 true rest rfl
            change l5DetOCA.accept (l5DetOCA.runFrom 0 0 (true :: rest)).1 = true ↔ _; rw [hf, (h1 0 rest).1]
            simp only [List.cons.injEq, true_and, exists_eq_left', List.length_cons]; omega
  · intro w _; cases w with
    | nil => exact Nat.zero_le 1
    | cons b rest =>
        change countTurnsAux none (l5DetOCA.runFrom 0 0 (b :: rest)).2.2 ≤ 1
        cases b with
        | false =>
            obtain ⟨_, ht⟩ := runFrom_stay (D := l5DetOCA) (q := 0) (q' := 3) 0 false rest rfl
            rw [ht, (h3 0 rest).2]; exact Nat.zero_le 1
        | true =>
            obtain ⟨_, ht⟩ := runFrom_stay (D := l5DetOCA) (q := 0) (q' := 1) 0 true rest rfl
            rw [ht]; exact (h1 0 rest).2.2

/-- **Corollary 13 (GJL18):** There exists a deterministic `1`-turn one-counter language (`L5`,
hence context-free) with variable-size sliding-window space complexity `VL(n) ∈ Θ((log₂ n)^2)`. -/
theorem gjl18_corollary13_det_one_counter_theta_log2 :
    l5DetOCA.lang = L5 ∧ l5DetOCA.IsKTurn 1 ∧ IsOCALang L5 ∧ IsCFL L5 ∧
    IsTheta (VL L5) (fun n => (Nat.log 2 n) ^ 2) := by
  obtain ⟨hL, hT⟩ := l5DetOCA_spec; have hOCA : IsOCALang L5 := hL ▸ l5DetOCA.lang_isOCALang
  exact ⟨hL, hT, hOCA, oca_lang_isCFL hOCA, ⟨gjl18_lemma11_VL_upper_bound, gjl18_lemma12_VL_lower_bound⟩⟩

/-- Real-time deterministic `1`-turn one-counter automaton recognizing `K5 = L5 c^*`. -/
def k5DetOCA : DetOCA (Fin 5) TriSym where
  start := 0
  accept q := decide (q = 1 ∨ q = 2 ∨ q = 4)
  step q onPos s :=
    if q = 0 then match s with | .a => (1, .stay) | _ => (3, .stay)
    else if q = 1 then match s with | .a => (2, .stay) | .b => (1, .inc) | .c => (4, .stay)
    else if q = 2 then match s with | .c => (4, .stay) | _ => if onPos then (2, .dec) else (3, .stay)
    else if q = 4 then match s with | .c => (4, .stay) | _ => (3, .stay)
    else (3, .stay)
  zero_no_dec q s := by cases s <;> split_ifs <;> intro h <;> cases h <;> assumption

/-- Exact language and `1`-turn certificate for `k5DetOCA`. -/
theorem k5DetOCA_spec : k5DetOCA.lang = K5 ∧ k5DetOCA.IsKTurn 1 := by
  have h3 := runFrom_sink (D := k5DetOCA) (q := 3) (fun _ s => by cases s <;> rfl)
  have h4 := runFrom_tail_rep (D := k5DetOCA) (qAcc := 4) (qSink := 3) (endSym := .c)
    rfl rfl (fun _ s => by cases s <;> rfl) (fun _ s => by cases s <;> rfl)
  have h2 : ∀ (c : ℕ) (w : List TriSym), (k5DetOCA.accept (k5DetOCA.runFrom 2 c w).1 = true ↔
        ∃ (v : List Bool) (i : ℕ), w = v.map boolToTri ++ List.replicate i .c ∧ v.length ≤ c) ∧
      countTurnsAux (some false) (k5DetOCA.runFrom 2 c w).2.2 = 0 ∧
      countTurnsAux none (k5DetOCA.runFrom 2 c w).2.2 = 0 ∧
      countTurnsAux (some true) (k5DetOCA.runFrom 2 c w).2.2 ≤ 1 := by
    intro c w; induction w generalizing c with
    | nil => exact ⟨⟨fun _ => ⟨[], 0, rfl, Nat.zero_le c⟩, fun _ => rfl⟩, rfl, rfl, Nat.zero_le 1⟩
    | cons s w ih =>
        have hab : ∀ b0 : Bool, (k5DetOCA.accept (k5DetOCA.runFrom 2 c (boolToTri b0 :: w)).1 = true ↔
              ∃ (v : List Bool) (i : ℕ), boolToTri b0 :: w = v.map boolToTri ++ List.replicate i .c ∧
                v.length ≤ c) ∧
            countTurnsAux (some false) (k5DetOCA.runFrom 2 c (boolToTri b0 :: w)).2.2 = 0 ∧
            countTurnsAux none (k5DetOCA.runFrom 2 c (boolToTri b0 :: w)).2.2 = 0 ∧
            countTurnsAux (some true) (k5DetOCA.runFrom 2 c (boolToTri b0 :: w)).2.2 ≤ 1 := fun b0 => by
          by_cases hc : 1 ≤ c
          · obtain ⟨hf, hN, hF, hT⟩ := runFrom_dec (D := k5DetOCA) (q := 2) (q' := 2) c (boolToTri b0) w
              (by cases b0 <;> (change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_true hc]; rfl))
            obtain ⟨ihA, ihF, _, _⟩ := ih (c - 1); rw [hf, ihA, hF, hN, hT, ihF]
            refine ⟨⟨fun ⟨v', i, hw, hle⟩ => ⟨b0 :: v', i, by simp [hw], by simp; omega⟩, ?_⟩, rfl, rfl, le_refl 1⟩
            rintro ⟨v, i, hEq, hle⟩; rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, v', hb, rfl, hw⟩
            · cases b0 <;> cases hs
            · cases boolToTri_injective hb; exact ⟨v', i, hw, by simp at hle; omega⟩
          · obtain ⟨hf, ht⟩ := runFrom_stay (D := k5DetOCA) (q := 2) (q' := 3) c (boolToTri b0) w
              (by cases b0 <;> (change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_false hc]; rfl))
            obtain ⟨h3s, h3t⟩ := h3 c w; rw [hf, h3s, ht, ht, ht, h3t, h3t, h3t]
            refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨v, _, hEq, hle⟩ => ?_⟩, rfl, rfl, Nat.zero_le 1⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨_, _, _, rfl, _⟩
            · cases b0 <;> cases hs
            · simp at hle; omega
        cases s with
        | a => exact hab true
        | b => exact hab false
        | c =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := k5DetOCA) (q := 2) (q' := 4) c .c w rfl
            obtain ⟨h4A, h4T⟩ := h4 c w; rw [hf, h4A, ht, ht, ht, h4T, h4T, h4T]
            refine ⟨⟨fun ⟨i, hi⟩ => ⟨[], i + 1, by simp [List.replicate_succ, hi], Nat.zero_le c⟩,
              fun ⟨v, i, hEq, _⟩ => ?_⟩, rfl, rfl, Nat.zero_le 1⟩
            rcases split_map_replicate hEq with ⟨_, _, _, hw⟩ | ⟨b, _, hb, _, _⟩
            · exact ⟨i - 1, hw⟩
            · cases b <;> cases hb
  have h1 : ∀ (c : ℕ) (w : List TriSym), (k5DetOCA.accept (k5DetOCA.runFrom 1 c w).1 = true ↔
        ∃ (v : List Bool) (i : ℕ), w = v.map boolToTri ++ List.replicate i .c ∧
          v.length ≤ c + 1 + 2 * leadingBs v) ∧
      countTurnsAux (some true) (k5DetOCA.runFrom 1 c w).2.2 ≤ 1 ∧
      countTurnsAux none (k5DetOCA.runFrom 1 c w).2.2 ≤ 1 := by
    intro c w; induction w generalizing c with
    | nil => exact ⟨⟨fun _ => ⟨[], 0, rfl, Nat.zero_le _⟩, fun _ => rfl⟩, Nat.zero_le 1, Nat.zero_le 1⟩
    | cons s w ih =>
        cases s with
        | c =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := k5DetOCA) (q := 1) (q' := 4) c .c w rfl
            obtain ⟨h4A, h4T⟩ := h4 c w; rw [hf, h4A, ht, ht, h4T, h4T]
            refine ⟨⟨fun ⟨i, hi⟩ => ⟨[], i + 1, by simp [List.replicate_succ, hi], Nat.zero_le _⟩,
              fun ⟨v, i, hEq, _⟩ => ?_⟩, Nat.zero_le 1, Nat.zero_le 1⟩
            rcases split_map_replicate hEq with ⟨_, _, _, hw⟩ | ⟨b, _, hb, _, _⟩
            · exact ⟨i - 1, hw⟩
            · cases b <;> cases hb
        | b =>
            obtain ⟨hf, hN, hT, _⟩ := runFrom_inc (D := k5DetOCA) (q := 1) (q' := 1) c .b w rfl
            obtain ⟨ihA, ihT, _⟩ := ih (c + 1); rw [hf, ihA, hT, hN]
            refine ⟨⟨fun ⟨v', i, hw, hle⟩ => ⟨false :: v', i, by simp [boolToTri, hw],
                by simp [leadingBs]; omega⟩, fun ⟨v, i, hEq, hle⟩ => ?_⟩, ihT, ihT⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, v', hb, rfl, hw⟩; · cases hs
            cases b; · exact ⟨v', i, hw, by simp [leadingBs] at hle; omega⟩
            · cases hb
        | a =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := k5DetOCA) (q := 1) (q' := 2) c .a w rfl
            obtain ⟨h2A, _, _, h2T⟩ := h2 c w; rw [hf, h2A, ht, ht]
            refine ⟨⟨fun ⟨v', i, hw, hle⟩ => ⟨true :: v', i, by simp [boolToTri, hw],
                by simp [leadingBs]; omega⟩, fun ⟨v, i, hEq, hle⟩ => ?_⟩, h2T, by omega⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, v', hb, rfl, hw⟩; · cases hs
            cases b; · cases hb
            exact ⟨v', i, hw, by simp [leadingBs] at hle; omega⟩
  constructor
  · ext w; dsimp only [DetOCA.lang, K5]
    cases w with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun ⟨v, _, hv, hw⟩ => by
        obtain ⟨_, rfl, _⟩ := (mem_L5_iff v).mp hv; simp at hw⟩
    | cons s rest =>
        change k5DetOCA.accept (k5DetOCA.runFrom 0 0 (s :: rest)).1 = true ↔ _
        by_cases hsa : s = .a
        · subst hsa; obtain ⟨hf, _⟩ := runFrom_stay (D := k5DetOCA) (q := 0) (q' := 1) 0 .a rest rfl
          rw [hf, (h1 0 rest).1]; refine ⟨fun ⟨v', i, hw, hle⟩ => ⟨true :: v', i,
            (mem_L5_iff _).mpr ⟨v', rfl, by simp; omega⟩, by simp [boolToTri, hw]⟩, fun ⟨v, i, hv, hEq⟩ => ?_⟩
          obtain ⟨v', rfl, hle⟩ := (mem_L5_iff v).mp hv
          simp only [List.map_cons, boolToTri, List.cons_append, List.cons.injEq, true_and] at hEq
          exact ⟨v', i, hEq, by simp at hle; omega⟩
        · obtain ⟨hf, _⟩ := runFrom_stay (D := k5DetOCA) (q := 0) (q' := 3) 0 s rest
            (by cases s <;> first | exact absurd rfl hsa | rfl)
          rw [hf, (h3 0 rest).1]; refine ⟨fun h => Bool.noConfusion h, fun ⟨v, _, hv, hEq⟩ => False.elim ?_⟩
          obtain ⟨_, rfl, _⟩ := (mem_L5_iff v).mp hv; exact hsa (List.cons.inj hEq).1
  · intro w _; cases w with
    | nil => exact Nat.zero_le 1
    | cons s rest =>
        change countTurnsAux none (k5DetOCA.runFrom 0 0 (s :: rest)).2.2 ≤ 1
        by_cases hsa : s = .a
        · subst hsa; obtain ⟨_, ht⟩ := runFrom_stay (D := k5DetOCA) (q := 0) (q' := 1) 0 .a rest rfl
          rw [ht]; exact (h1 0 rest).2.2
        · obtain ⟨_, ht⟩ := runFrom_stay (D := k5DetOCA) (q := 0) (q' := 3) 0 s rest
            (by cases s <;> first | exact absurd rfl hsa | rfl)
          rw [ht, (h3 0 rest).2]; exact Nat.zero_le 1

/-- **Theorem 15 (GJL18, Complete Fixed-Size `Θ((log₂ n)^2)` for `1`-Turn DetOCA `K5`):**
`K5 = L5 c^*` is recognized by the deterministic `1`-turn one-counter automaton `k5DetOCA`, and for
every padding symbol `a₀ : TriSym`, `FL a₀ K5 n ∈ Θ((log₂ n)^2)` (whereas `FL a₀ L5 n ∈ O(log₂ n)`
by `gjl18_lemma14_FL_log_upper_bound`). -/
theorem gjl18_theorem15_fixed_theta_log2 (a₀ : TriSym) :
    k5DetOCA.lang = K5 ∧ k5DetOCA.IsKTurn 1 ∧ IsOCALang K5 ∧ IsCFL K5 ∧
    IsTheta (FL a₀ K5) (fun n => (Nat.log 2 n) ^ 2) := by
  obtain ⟨hL, hT⟩ := k5DetOCA_spec; have hOCA : IsOCALang K5 := hL ▸ k5DetOCA.lang_isOCALang
  refine ⟨hL, hT, hOCA, oca_lang_isCFL hOCA, gjl18_theorem15_FL_upper_bound a₀, ?_⟩
  refine ⟨32, by omega, 27, fun n hn => ?_⟩
  let k := Nat.log 3 n
  have hk3 : 3 ≤ k := by
    have hlog := Nat.log_mono_right (b := 3) (by omega : 3 ^ 3 ≤ n)
    rwa [Nat.log_pow (by omega : 1 < 3)] at hlog
  have hpow : 3 ^ k ≤ n := Nat.pow_log_le_self 3 (by omega)
  let u : Arr k → List TriSym := fun α => (arrToWord α).map boolToTri ++ List.replicate (n - 3 ^ k) TriSym.c
  have huLen : ∀ α, (u α).length = n := fun α => by simp [u]; omega
  have hmemK5 : ∀ (v : List Bool) (m : ℕ),
      v.map boolToTri ++ List.replicate m TriSym.c ∈ K5 ↔ v ∈ L5 := fun v m => by
    constructor
    · rintro ⟨v', m', hv', hEq⟩
      have h1 : maxTri ([] ++ (v.map boolToTri ++ List.replicate m TriSym.c)) = (v, m) := by
        simpa using maxTri_eval (pre := []) (v := v) (i := m) (by simp) (fun _ => rfl)
      have h2 : maxTri ([] ++ (v'.map boolToTri ++ List.replicate m' TriSym.c)) = (v', m') := by
        simpa using maxTri_eval (pre := []) (v := v') (i := m') (by simp) (fun _ => rfl)
      simp only [List.nil_append] at h1 h2; rw [hEq, h2] at h1; exact (Prod.mk.inj h1).1 ▸ hv'
    · intro hv; exact ⟨v, m, hv, rfl⟩
  have hdist : ∀ α₁ α₂ : Arr k, α₁ ≠ α₂ →
      ∃ z : List TriSym, (u α₁ ++ z ∈ fixedLang a₀ K5 n) ≠ (u α₂ ++ z ∈ fixedLang a₀ K5 n) := by
    intro α₁ α₂ hne; obtain ⟨r, hr, hdiff⟩ := arr_distinguish α₁ α₂ hne; refine ⟨List.replicate r TriSym.c, ?_⟩
    have hsl : ∀ α : Arr k, (u α ++ List.replicate r TriSym.c ∈ fixedLang a₀ K5 n) ↔
        (arrToWord α).drop r ∈ L5 := fun α => by
      change lastN a₀ n (u α ++ List.replicate r TriSym.c) ∈ K5 ↔ _
      rw [lastN_eq_drop_append a₀ (huLen α) (by simp; omega)]
      simp only [u, List.length_replicate, List.drop_append, List.length_map, arrToWord_length,
        Nat.sub_eq_zero_of_le (Nat.le_of_lt hr), List.drop_zero, ← List.map_drop,
        List.append_assoc, ← List.replicate_add]
      exact hmemK5 _ _
    rw [propext (hsl α₁), propext (hsl α₂)]; exact hdiff
  have hcard := card_le_fixedMinStates_of_dist a₀ K5 n u hdist; rw [card_arr] at hcard
  have hFL : k * (k - 1) / 2 ≤ FL a₀ K5 n := by
    have hlog := Nat.log_mono_right (b := 2)
      (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 3) _) hcard)
    rwa [Nat.log_pow (by omega : 1 < 2)] at hlog
  have hsq : (Nat.log 2 n) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left (log2_le_two_mul_log3_add_one n) 2
  have hdiv : 2 ∣ k * (k - 1) := by
    cases hk : k with
    | zero => omega
    | succ m => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m |>.two_dvd
  have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hdiv
  have hkm : k * (k - 1) + k = k * k := by
    have hk2 : k ≤ k * k := by nlinarith
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
  have h2 : k ^ 2 ≤ 3 * (k * (k - 1) / 2) := by rw [sq k]; nlinarith
  have h1 : (2 * k + 1) ^ 2 ≤ 9 * k ^ 2 := by nlinarith
  nlinarith

/-- Real-time deterministic `3`-turn one-counter automaton recognizing `revLang LPrime`
(`= { $^i w u #^j | |w| = i, u ∈ L5, j ≥ 1 }`, `Theorem 16`). -/
def revLPrimeDetOCA : DetOCA (Fin 6) QuadSym where
  start := 0
  accept q := decide (q = 4)
  step q onPos s :=
    if q = 0 then
      match s with
      | .dollar => (0, .inc)
      | .a => if onPos then (1, .dec) else (2, .stay)
      | .b => if onPos then (1, .dec) else (5, .stay)
      | .hash => (5, .stay)
    else if q = 1 then
      match s with
      | .a => if onPos then (1, .dec) else (2, .stay)
      | .b => if onPos then (1, .dec) else (5, .stay)
      | _ => (5, .stay)
    else if q = 2 then
      match s with
      | .b => (2, .inc)
      | .a => (3, .stay)
      | .hash => (4, .stay)
      | .dollar => (5, .stay)
    else if q = 3 then
      match s with
      | .a | .b => if onPos then (3, .dec) else (5, .stay)
      | .hash => (4, .stay)
      | .dollar => (5, .stay)
    else if q = 4 then
      match s with | .hash => (4, .stay) | _ => (5, .stay)
    else (5, .stay)
  zero_no_dec q s := by cases s <;> split_ifs <;> intro h <;> cases h <;> assumption

/-- Exact language (`revLang LPrime`) and `3`-turn certificate for `revLPrimeDetOCA`. -/
theorem revLPrimeDetOCA_spec : revLPrimeDetOCA.lang = revLang LPrime ∧ revLPrimeDetOCA.IsKTurn 3 := by
  have h5 := runFrom_sink (D := revLPrimeDetOCA) (q := 5) (fun _ s => by cases s <;> rfl)
  have h4 := runFrom_tail_rep (D := revLPrimeDetOCA) (qAcc := 4) (qSink := 5) (endSym := .hash)
    rfl rfl (fun _ s => by cases s <;> rfl) (fun _ s => by cases s <;> rfl)
  have h3 : ∀ (c : ℕ) (w : List QuadSym), (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 3 c w).1 = true ↔
        ∃ (v : List Bool) (j : ℕ), 1 ≤ j ∧
          w = v.map boolToQuad ++ List.replicate j .hash ∧ v.length ≤ c) ∧
      countTurnsAux (some false) (revLPrimeDetOCA.runFrom 3 c w).2.2 = 0 ∧
      countTurnsAux none (revLPrimeDetOCA.runFrom 3 c w).2.2 = 0 ∧
      countTurnsAux (some true) (revLPrimeDetOCA.runFrom 3 c w).2.2 ≤ 1 := by
    intro c w; induction w generalizing c with
    | nil =>
        refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨_, j, hj, hEq, _⟩ => ?_⟩, rfl, rfl, Nat.zero_le 1⟩
        have := congrArg List.length hEq; simp at this; omega
    | cons s w ih =>
        have hab : ∀ b0 : Bool,
            (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 3 c (boolToQuad b0 :: w)).1 = true ↔
              ∃ (v : List Bool) (j : ℕ), 1 ≤ j ∧
                boolToQuad b0 :: w = v.map boolToQuad ++ List.replicate j .hash ∧ v.length ≤ c) ∧
            countTurnsAux (some false) (revLPrimeDetOCA.runFrom 3 c (boolToQuad b0 :: w)).2.2 = 0 ∧
            countTurnsAux none (revLPrimeDetOCA.runFrom 3 c (boolToQuad b0 :: w)).2.2 = 0 ∧
            countTurnsAux (some true) (revLPrimeDetOCA.runFrom 3 c (boolToQuad b0 :: w)).2.2 ≤ 1 := fun b0 => by
          by_cases hc : 1 ≤ c
          · obtain ⟨hf, hN, hF, hT⟩ := runFrom_dec (D := revLPrimeDetOCA) (q := 3) (q' := 3) c
              (boolToQuad b0) w
              (by cases b0 <;> (change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_true hc]; rfl))
            obtain ⟨ihA, ihF, _, _⟩ := ih (c - 1); rw [hf, ihA, hF, hN, hT, ihF]
            refine ⟨⟨fun ⟨v', j, hj, hw, hle⟩ => ⟨b0 :: v', j, hj, by simp [hw], by simp; omega⟩, ?_⟩,
              rfl, rfl, le_refl 1⟩
            rintro ⟨v, j, hj, hEq, hle⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, v', hb, rfl, hw⟩
            · cases b0 <;> cases hs
            · cases boolToQuad_injective hb; exact ⟨v', j, hj, hw, by simp at hle; omega⟩
          · obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 3) (q' := 5) c
              (boolToQuad b0) w
              (by cases b0 <;> (change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_false hc]; rfl))
            obtain ⟨h5s, h5t⟩ := h5 c w; rw [hf, h5s, ht, ht, ht, h5t, h5t, h5t]
            refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨v, _, _, hEq, hle⟩ => ?_⟩, rfl, rfl, Nat.zero_le 1⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨_, _, _, rfl, _⟩
            · cases b0 <;> cases hs
            · simp at hle; omega
        cases s with
        | a => exact hab true
        | b => exact hab false
        | hash =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 3) (q' := 4) c .hash w rfl
            obtain ⟨h4A, h4T⟩ := h4 c w; rw [hf, h4A, ht, ht, ht, h4T, h4T, h4T]
            refine ⟨⟨fun ⟨j, hj⟩ => ⟨[], j + 1, by omega, by simp [List.replicate_succ, hj],
              Nat.zero_le c⟩, fun ⟨v, j, _, hEq, _⟩ => ?_⟩, rfl, rfl, Nat.zero_le 1⟩
            rcases split_map_replicate hEq with ⟨_, _, _, hw⟩ | ⟨b, _, hb, _, _⟩
            · exact ⟨j - 1, hw⟩
            · cases b <;> cases hb
        | dollar =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 3) (q' := 5) c .dollar w rfl
            obtain ⟨h5s, h5t⟩ := h5 c w; rw [hf, h5s, ht, ht, ht, h5t, h5t, h5t]
            refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨v, j, _, hEq, _⟩ => ?_⟩, rfl, rfl, Nat.zero_le 1⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, _, hb, _, _⟩
            · cases hs
            · cases b <;> cases hb
  have h2 : ∀ (c : ℕ) (w : List QuadSym), (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 2 c w).1 = true ↔
        ∃ (v : List Bool) (j : ℕ), 1 ≤ j ∧
          w = v.map boolToQuad ++ List.replicate j .hash ∧ v.length ≤ c + 1 + 2 * leadingBs v) ∧
      countTurnsAux (some true) (revLPrimeDetOCA.runFrom 2 c w).2.2 ≤ 1 ∧
      countTurnsAux none (revLPrimeDetOCA.runFrom 2 c w).2.2 ≤ 1 ∧
      countTurnsAux (some false) (revLPrimeDetOCA.runFrom 2 c w).2.2 ≤ 2 := by
    intro c w; induction w generalizing c with
    | nil =>
        refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨_, j, hj, hEq, _⟩ => ?_⟩,
          Nat.zero_le 1, Nat.zero_le 1, Nat.zero_le 2⟩
        have := congrArg List.length hEq; simp at this; omega
    | cons s w ih =>
        cases s with
        | hash =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 2) (q' := 4) c .hash w rfl
            obtain ⟨h4A, h4T⟩ := h4 c w; rw [hf, h4A, ht, ht, ht, h4T, h4T, h4T]
            refine ⟨⟨fun ⟨j, hj⟩ => ⟨[], j + 1, by omega, by simp [List.replicate_succ, hj],
              Nat.zero_le _⟩, fun ⟨v, j, _, hEq, _⟩ => ?_⟩, Nat.zero_le 1, Nat.zero_le 1, Nat.zero_le 2⟩
            rcases split_map_replicate hEq with ⟨_, _, _, hw⟩ | ⟨b, _, hb, _, _⟩
            · exact ⟨j - 1, hw⟩
            · cases b <;> cases hb
        | dollar =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 2) (q' := 5) c .dollar w rfl
            obtain ⟨h5s, h5t⟩ := h5 c w; rw [hf, h5s, ht, ht, ht, h5t, h5t, h5t]
            refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨v, j, _, hEq, _⟩ => ?_⟩,
              Nat.zero_le 1, Nat.zero_le 1, Nat.zero_le 2⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, _, hb, _, _⟩
            · cases hs
            · cases b <;> cases hb
        | b =>
            obtain ⟨hf, hN, hT, hF⟩ := runFrom_inc (D := revLPrimeDetOCA) (q := 2) (q' := 2) c .b w rfl
            obtain ⟨ihA, ihT, _, _⟩ := ih (c + 1); rw [hf, ihA, hT, hN, hF]
            refine ⟨⟨fun ⟨v', j, hj, hw, hle⟩ => ⟨false :: v', j, hj, by simp [boolToQuad, hw],
                by simp [leadingBs]; omega⟩, fun ⟨v, j, hj, hEq, hle⟩ => ?_⟩, ihT, ihT, by omega⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, v', hb, rfl, hw⟩; · cases hs
            cases b; · exact ⟨v', j, hj, hw, by simp [leadingBs] at hle; omega⟩
            · cases hb
        | a =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 2) (q' := 3) c .a w rfl
            obtain ⟨h3A, h3F, h3N, h3T⟩ := h3 c w; rw [hf, h3A, ht, ht, ht]
            refine ⟨⟨fun ⟨v', j, hj, hw, hle⟩ => ⟨true :: v', j, hj, by simp [boolToQuad, hw],
                by simp [leadingBs]; omega⟩, fun ⟨v, j, hj, hEq, hle⟩ => ?_⟩, h3T, by omega, by omega⟩
            rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, v', hb, rfl, hw⟩; · cases hs
            cases b; · cases hb
            exact ⟨v', j, hj, hw, by simp [leadingBs] at hle; omega⟩
  have h1 : ∀ (c : ℕ) (w : List QuadSym), (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 1 c w).1 = true ↔
        ∃ (wr u : List Bool) (j : ℕ), 1 ≤ j ∧ wr.length = c ∧ u ∈ L5 ∧
          w = (wr ++ u).map boolToQuad ++ List.replicate j .hash) ∧
      countTurnsAux (some false) (revLPrimeDetOCA.runFrom 1 c w).2.2 ≤ 2 ∧
      countTurnsAux none (revLPrimeDetOCA.runFrom 1 c w).2.2 ≤ 2 := by
    intro c w; induction w generalizing c with
    | nil =>
        refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨_, _, j, hj, _, _, hEq⟩ => ?_⟩, Nat.zero_le 2, Nat.zero_le 2⟩
        have := congrArg List.length hEq; simp at this; omega
    | cons s w ih =>
        by_cases hc : 1 ≤ c
        · have hab : ∀ b0 : Bool,
              (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 1 c (boolToQuad b0 :: w)).1 = true ↔
                ∃ (wr u : List Bool) (j : ℕ), 1 ≤ j ∧ wr.length = c ∧ u ∈ L5 ∧
                  boolToQuad b0 :: w = (wr ++ u).map boolToQuad ++ List.replicate j .hash) ∧
              countTurnsAux (some false) (revLPrimeDetOCA.runFrom 1 c (boolToQuad b0 :: w)).2.2 ≤ 2 ∧
              countTurnsAux none (revLPrimeDetOCA.runFrom 1 c (boolToQuad b0 :: w)).2.2 ≤ 2 := fun b0 => by
            obtain ⟨hf, hN, hF, _⟩ := runFrom_dec (D := revLPrimeDetOCA) (q := 1) (q' := 1) c
              (boolToQuad b0) w
              (by cases b0 <;> (change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_true hc]; rfl))
            obtain ⟨ihA, ihF, _⟩ := ih (c - 1); rw [hf, ihA, hF, hN]
            refine ⟨⟨fun ⟨wr', u, j, hj, hlen, hu, hw⟩ => ⟨b0 :: wr', u, j, hj, by simp; omega, hu,
                by simp [hw]⟩, fun ⟨wr, u, j, hj, hlen, hu, hEq⟩ => ?_⟩, ihF, ihF⟩
            cases wr with
            | nil => simp at hlen; omega
            | cons b wr' =>
                simp only [List.cons_append, List.map_cons, List.cons.injEq] at hEq
                cases boolToQuad_injective hEq.1
                exact ⟨wr', u, j, hj, by simp at hlen; omega, hu, hEq.2⟩
          cases s with
          | a => exact hab true
          | b => exact hab false
          | hash =>
              obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 1) (q' := 5) c .hash w rfl
              obtain ⟨h5s, h5t⟩ := h5 c w; rw [hf, h5s, ht, ht, h5t, h5t]
              refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨wr, _, _, _, hlen, _, hEq⟩ => ?_⟩,
                Nat.zero_le 2, Nat.zero_le 2⟩
              cases wr with | nil => simp at hlen; omega | cons b _ => cases b <;> cases hEq
          | dollar =>
              obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 1) (q' := 5) c .dollar w rfl
              obtain ⟨h5s, h5t⟩ := h5 c w; rw [hf, h5s, ht, ht, h5t, h5t]
              refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨wr, _, _, _, hlen, _, hEq⟩ => ?_⟩,
                Nat.zero_le 2, Nat.zero_le 2⟩
              cases wr with | nil => simp at hlen; omega | cons b _ => cases b <;> cases hEq
        · have hc0 : c = 0 := by omega
          subst hc0
          by_cases hsa : s = .a
          · subst hsa
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 1) (q' := 2) 0 .a w rfl
            obtain ⟨h2A, _, h2N, h2F⟩ := h2 0 w; rw [hf, h2A, ht, ht]
            refine ⟨⟨fun ⟨ur, j, hj, hw, hle⟩ => ⟨[], true :: ur, j, hj, rfl,
                (mem_L5_iff _).mpr ⟨ur, rfl, by simp; omega⟩, by simp [boolToQuad, hw]⟩,
              fun ⟨wr, u, j, hj, hlen, hu, hEq⟩ => ?_⟩, h2F, by omega⟩
            rw [List.eq_nil_of_length_eq_zero hlen, List.nil_append] at hEq
            obtain ⟨ur, rfl, hle⟩ := (mem_L5_iff u).mp hu
            simp only [List.map_cons, boolToQuad, List.cons_append, List.cons.injEq, true_and] at hEq
            exact ⟨ur, j, hj, hEq, by simp at hle; omega⟩
          · obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 1) (q' := 5) 0 s w
              (by cases s <;> first | exact absurd rfl hsa | rfl)
            obtain ⟨h5s, h5t⟩ := h5 0 w; rw [hf, h5s, ht, ht, h5t, h5t]
            refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨wr, u, _, _, hlen, hu, hEq⟩ => False.elim ?_⟩,
              Nat.zero_le 2, Nat.zero_le 2⟩
            rw [List.eq_nil_of_length_eq_zero hlen, List.nil_append] at hEq
            obtain ⟨_, rfl, _⟩ := (mem_L5_iff u).mp hu; exact hsa (List.cons.inj hEq).1
  have h0 : ∀ (c : ℕ) (w : List QuadSym), (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 0 c w).1 = true ↔
        ∃ (d j : ℕ) (wr u : List Bool), 1 ≤ j ∧ wr.length = c + d ∧ u ∈ L5 ∧
          w = List.replicate d .dollar ++ (wr ++ u).map boolToQuad ++ List.replicate j .hash) ∧
      countTurnsAux (some true) (revLPrimeDetOCA.runFrom 0 c w).2.2 ≤ 3 ∧
      countTurnsAux none (revLPrimeDetOCA.runFrom 0 c w).2.2 ≤ 3 := by
    intro c w; induction w generalizing c with
    | nil =>
        refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨_, j, _, _, hj, _, _, hEq⟩ => ?_⟩, Nat.zero_le 3, Nat.zero_le 3⟩
        have := congrArg List.length hEq; simp at this; omega
    | cons s w ih =>
        have hab_pos : ∀ (hc : 1 ≤ c) (b0 : Bool),
            (revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 0 c (boolToQuad b0 :: w)).1 = true ↔
              ∃ (d j : ℕ) (wr u : List Bool), 1 ≤ j ∧ wr.length = c + d ∧ u ∈ L5 ∧
                boolToQuad b0 :: w =
                  List.replicate d .dollar ++ (wr ++ u).map boolToQuad ++ List.replicate j .hash) ∧
            countTurnsAux (some true) (revLPrimeDetOCA.runFrom 0 c (boolToQuad b0 :: w)).2.2 ≤ 3 ∧
            countTurnsAux none (revLPrimeDetOCA.runFrom 0 c (boolToQuad b0 :: w)).2.2 ≤ 3 := fun hc b0 => by
          obtain ⟨hf, hN, _, hT⟩ := runFrom_dec (D := revLPrimeDetOCA) (q := 0) (q' := 1) c
            (boolToQuad b0) w
            (by cases b0 <;> (change (if decide (1 ≤ c) then _ else _) = _; rw [decide_eq_true hc]; rfl))
          obtain ⟨h1A, h1F, _⟩ := h1 (c - 1) w; rw [hf, h1A, hT, hN]
          refine ⟨⟨fun ⟨wr', u, j, hj, hlen, hu, hw⟩ => ⟨0, j, b0 :: wr', u, hj, by simp; omega, hu,
              by simp [hw]⟩, fun ⟨d, j, wr, u, hj, hlen, hu, hEq⟩ => ?_⟩, by omega, by omega⟩
          cases d with | succ _ => cases b0 <;> cases hEq | zero =>
          cases wr with | nil => simp at hlen; omega | cons b wr' =>
          simp only [List.replicate_zero, List.nil_append, List.cons_append, List.map_cons, List.cons.injEq] at hEq
          cases boolToQuad_injective hEq.1
          exact ⟨wr', u, j, hj, by simp at hlen; omega, hu, hEq.2⟩
        cases s with
        | dollar =>
            obtain ⟨hf, hN, hT, _⟩ := runFrom_inc (D := revLPrimeDetOCA) (q := 0) (q' := 0) c .dollar w rfl
            obtain ⟨ihA, ihT, _⟩ := ih (c + 1); rw [hf, ihA, hT, hN]
            refine ⟨⟨fun ⟨d', j, wr, u, hj, hlen, hu, hw⟩ => ⟨d' + 1, j, wr, u, hj, by omega, hu,
                by simp [List.replicate_succ, hw]⟩, fun ⟨d, j, wr, u, hj, hlen, hu, hEq⟩ => ?_⟩, ihT, ihT⟩
            cases d with
            | zero =>
                simp only [List.replicate_zero, List.nil_append] at hEq
                rcases split_map_replicate hEq with ⟨hs, _⟩ | ⟨b, _, hb, _, _⟩
                · cases hs
                · cases b <;> cases hb
            | succ d' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hEq
                exact ⟨d', j, wr, u, hj, by omega, hu, hEq⟩
        | hash =>
            obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 0) (q' := 5) c .hash w rfl
            obtain ⟨h5s, h5t⟩ := h5 c w; rw [hf, h5s, ht, ht, h5t, h5t]
            refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨d, _, wr, u, _, _, hu, hEq⟩ => ?_⟩,
              Nat.zero_le 3, Nat.zero_le 3⟩
            cases d with
            | succ _ => cases hEq
            | zero =>
                obtain ⟨_, rfl, _⟩ := (mem_L5_iff u).mp hu
                cases wr with | nil => cases hEq | cons b _ => cases b <;> cases hEq
        | a =>
            by_cases hc : 1 ≤ c
            · exact hab_pos hc true
            · have hc0 : c = 0 := by omega
              subst hc0; obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 0) (q' := 2) 0 .a w rfl
              obtain ⟨h2A, _, h2N, _⟩ := h2 0 w; rw [hf, h2A, ht, ht]
              refine ⟨⟨fun ⟨ur, j, hj, hw, hle⟩ => ⟨0, j, [], true :: ur, hj, rfl,
                  (mem_L5_iff _).mpr ⟨ur, rfl, by simp; omega⟩, by simp [boolToQuad, hw]⟩,
                fun ⟨d, j, wr, u, hj, hlen, hu, hEq⟩ => ?_⟩, by omega, by omega⟩
              cases d with | succ _ => cases hEq | zero =>
              rw [List.eq_nil_of_length_eq_zero hlen] at hEq; obtain ⟨ur, rfl, hle⟩ := (mem_L5_iff u).mp hu
              simp only [List.replicate_zero, List.nil_append, List.map_cons, boolToQuad,
                List.cons_append, List.cons.injEq, true_and] at hEq
              exact ⟨ur, j, hj, hEq, by simp at hle; omega⟩
        | b =>
            by_cases hc : 1 ≤ c
            · exact hab_pos hc false
            · have hc0 : c = 0 := by omega
              subst hc0; obtain ⟨hf, ht⟩ := runFrom_stay (D := revLPrimeDetOCA) (q := 0) (q' := 5) 0 .b w rfl
              obtain ⟨h5s, h5t⟩ := h5 0 w; rw [hf, h5s, ht, ht, h5t, h5t]
              refine ⟨⟨fun h => Bool.noConfusion h, fun ⟨d, _, wr, u, _, hlen, hu, hEq⟩ => ?_⟩,
                Nat.zero_le 3, Nat.zero_le 3⟩
              cases d with | succ _ => cases hEq | zero =>
              rw [List.eq_nil_of_length_eq_zero hlen] at hEq; obtain ⟨_, rfl, _⟩ := (mem_L5_iff u).mp hu; cases hEq
  refine ⟨?_, fun w _ => (h0 0 w).2.2⟩
  ext y
  change revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 0 0 y).1 = true ↔ y ∈ revLang LPrime
  rw [(h0 0 y).1]; simp only [Nat.zero_add]; dsimp only [revLang, LPrime]
  constructor
  · rintro ⟨i, j, wr, u, hj, hlen, hu, rfl⟩
    refine ⟨j, i, u, wr.reverse, hj, hu, by simp [hlen], ?_⟩
    simp [List.reverse_append, ← List.map_reverse, List.append_assoc]
  · rintro ⟨j, i, u, v, hj, hu, hv, hyEq⟩
    refine ⟨i, j, v.reverse, u, hj, by simp [hv], hu, ?_⟩
    simpa [List.reverse_append, ← List.map_reverse, List.append_assoc] using congrArg List.reverse hyEq

/-- **Theorem 16 (GJL18, Reversal-Sensitive `3`-Turn DetOCA Separation):**
`LPrime` is context-free with `revLang LPrime` recognized by the deterministic `3`-turn
one-counter automaton `revLPrimeDetOCA`, satisfies `VL LPrime n ∈ O((log₂ n)^2)` (with `$`-reset
`[GJL18-E9]`), yet for every padding letter `a₀ : QuadSym`, `FL a₀ LPrime n ∉ o((log₂ n)^2)`. -/
theorem gjl18_theorem16_reversal_language (a₀ : QuadSym) :
    revLPrimeDetOCA.lang = revLang LPrime ∧ revLPrimeDetOCA.IsKTurn 3 ∧
    IsOCALang (revLang LPrime) ∧ IsCFL LPrime ∧
    IsBigO (VL LPrime) (fun n => (Nat.log 2 n) ^ 2) ∧
    ¬ IsLittleOOf (FL a₀ LPrime) (fun n => (Nat.log 2 n) ^ 2) := by
  obtain ⟨hRevL, hT3⟩ := revLPrimeDetOCA_spec
  have hOCARev : IsOCALang (revLang LPrime) := hRevL ▸ revLPrimeDetOCA.lang_isOCALang
  have hCFLLPrime : IsCFL LPrime := by
    have h1 := isCFL_rev (oca_lang_isCFL hOCARev)
    have hrev2 : revLang (revLang LPrime) = LPrime := by ext x; simp [revLang]
    rwa [hrev2] at h1
  refine ⟨hRevL, hT3, hOCARev, hCFLLPrime, gjl18_theorem16_VL_upper_bound, ?_⟩
  intro hlittle; obtain ⟨N, hN⟩ := hlittle 32 (by omega)
  let k := Nat.log 2 N + 3
  have hk3 : 3 ≤ k := by omega
  let m := 3 ^ k; let n := 2 * m
  have hn_ge_N : N ≤ n := by
    have hNlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by omega) N
    have h2le3 : 2 ^ (Nat.log 2 N + 1) ≤ 3 ^ k :=
      le_trans (Nat.pow_le_pow_right (by omega) (by dsimp only [k]; omega))
        (Nat.pow_le_pow_left (by omega : 2 ≤ 3) k)
    dsimp only [n, m]; omega
  let u : Arr k → List QuadSym := fun α => List.replicate m QuadSym.hash ++ (arrToWord α).reverse.map boolToQuad
  have huLen : ∀ α, (u α).length = n := fun α => by simp [u, n, m]; omega
  have hmemLP : ∀ (w : List Bool) (r : ℕ), r < m → w.length = m →
      (List.replicate (m - r) QuadSym.hash ++ w.reverse.map boolToQuad ++
        List.replicate r QuadSym.dollar ∈ LPrime ↔ w.drop r ∈ L5) := by
    intro w r hr hwL
    constructor
    · rintro ⟨j, i, u', v', _, hu', hv', hEq⟩
      have h1 : maxQuad ([] ++ List.replicate (m - r) QuadSym.hash ++
          w.reverse.map boolToQuad ++ List.replicate r QuadSym.dollar) =
          (m - r, w.reverse, r) :=
        maxQuad_eval (fun h0 _ => by omega) (by simp)
      have h2 : maxQuad ([] ++ List.replicate j QuadSym.hash ++
          (u'.reverse ++ v').map boolToQuad ++ List.replicate i QuadSym.dollar) =
          (j, u'.reverse ++ v', i) :=
        maxQuad_eval (fun _ _ => rfl) (by simp)
      simp only [List.nil_append] at h1 h2; rw [hEq, h2] at h1; rcases Prod.mk.inj h1 with ⟨_, hwi⟩
      rcases Prod.mk.inj hwi with ⟨hwRev, rfl⟩
      have hwEq : v'.reverse ++ u' = w := by simpa [List.reverse_append] using congrArg List.reverse hwRev
      have hdrop := congrArg (List.drop v'.reverse.length) hwEq; simp [hv'] at hdrop; rwa [← hdrop]
    · intro hL5
      refine ⟨m - r, r, w.drop r, (w.take r).reverse, by omega, hL5,
        by simp [List.length_take_of_le (by omega : r ≤ w.length)], ?_⟩
      rw [← List.reverse_append, List.take_append_drop]
  have hdist : ∀ α₁ α₂ : Arr k, α₁ ≠ α₂ →
      ∃ z : List QuadSym, (u α₁ ++ z ∈ fixedLang a₀ LPrime n) ≠
        (u α₂ ++ z ∈ fixedLang a₀ LPrime n) := by
    intro α₁ α₂ hne; obtain ⟨r, hr, hdiff⟩ := arr_distinguish α₁ α₂ hne
    refine ⟨List.replicate r QuadSym.dollar, ?_⟩
    have hsl : ∀ α : Arr k, (u α ++ List.replicate r QuadSym.dollar ∈ fixedLang a₀ LPrime n) ↔
        (arrToWord α).drop r ∈ L5 := fun α => by
      change lastN a₀ n (u α ++ List.replicate r QuadSym.dollar) ∈ LPrime ↔ _
      rw [lastN_eq_drop_append a₀ (huLen α) (by simp [n, m]; omega)]
      have hdr : (u α).drop r =
          List.replicate (m - r) QuadSym.hash ++ (arrToWord α).reverse.map boolToQuad := by
        dsimp only [u]
        rw [List.drop_append, List.length_replicate, List.drop_replicate,
          Nat.sub_eq_zero_of_le (Nat.le_of_lt hr), List.drop_zero]
      simp only [List.length_replicate, hdr]; exact hmemLP (arrToWord α) r hr (arrToWord_length α)
    rw [propext (hsl α₁), propext (hsl α₂)]; exact hdiff
  have hcard := card_le_fixedMinStates_of_dist a₀ LPrime n u hdist; rw [card_arr] at hcard
  have hFL : k * (k - 1) / 2 ≤ FL a₀ LPrime n := by
    have hlog := Nat.log_mono_right (b := 2)
      (le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ 3) _) hcard)
    rwa [Nat.log_pow (by omega : 1 < 2)] at hlog
  have hlog_n : k ≤ Nat.log 2 n := by
    have h2pow : 2 ^ k ≤ n := by
      have := Nat.pow_le_pow_left (by omega : 2 ≤ 3) k
      dsimp only [n, m]; omega
    have hlog := Nat.log_mono_right (b := 2) h2pow; rwa [Nat.log_pow (by omega : 1 < 2)] at hlog
  have hlog_ub : Nat.log 2 n ≤ 2 * k + 1 := by
    have hn_lt : n < 2 ^ (2 * k + 2) := by
      have h3le4 : 3 ^ k ≤ 2 ^ (2 * k) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by omega : 3 ≤ 2 ^ 2) k
      have hpow2 : 2 ^ (2 * k + 2) = 4 * 2 ^ (2 * k) := by ring
      have hpos : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by omega)
      dsimp only [n, m]; omega
    have hne0 : n ≠ 0 := by have := Nat.one_le_pow k 3 (by omega); dsimp only [n, m]; omega
    have := (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) hne0).mpr hn_lt
    omega
  have hdiv : 2 ∣ k * (k - 1) := by
    cases hk : k with
    | zero => omega
    | succ m' => simpa [Nat.mul_comm] using Nat.even_mul_succ_self m' |>.two_dvd
  have hmul : 2 * (k * (k - 1) / 2) = k * (k - 1) := Nat.mul_div_cancel' hdiv
  have hkm : k * (k - 1) + k = k * k := by
    have hk2 : k ≤ k * k := by nlinarith
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]; omega
  have hsq_ub : (Nat.log 2 n) ^ 2 ≤ (2 * k + 1) ^ 2 := Nat.pow_le_pow_left hlog_ub 2; have hsmall := hN n hn_ge_N
  have hkpos : 1 ≤ k * (k - 1) / 2 := by nlinarith
  nlinarith

end DetOCAAndLogSquaredTheorems

/-! ## Section 4: Unified Paper Atlas and Concrete Witnesses -/

section GJL18UnifiedAtlasAndWitnesses

/-- Concrete witness (`Lemma 12`): `|Arr 3| = 3^(3 * 2 / 2) = 27` order-`3` arrangements. -/
theorem gjl18_witness_arr3_card : Fintype.card (Arr 3) = 27 := by rw [card_arr]; decide

/-- Concrete witness (`Lemma 11` + `[GJL18-E7]`): on `(ab)^4` of length `8`, appending symbols
prunes the two expired left blocks `(0, 2)` and `(2, 2)` and retains `[(4, 2), (6, 2)]`. -/
theorem gjl18_witness_relBlocks_pruning :
    relBlocks [true, false, true, false, true, false, true, false] = [(4, 2), (6, 2)] := by
  decide

/-- Concrete witness (`Lemma 14` + `[GJL18-E8]`): dual-block promotion on `"abab" + 'a'` at
window size `n = 4` promotes the trailing block of length `2 ≥ n / 2` to `some 1` while opening a
new trailing block `s = 1`. -/
theorem gjl18_witness_lem14_dual_promotion :
    lem14Step 4 (internalLongPos 4 [true, false, true, false],
      trailingAB [true, false, true, false]) true = (some 1, 1) := by
  decide

/-- Concrete witness (`Lemma 14` + `[GJL18-P2-1]`): full-window expiration guard `s == n` on
`"abbb" + 'b'` at window size `n = 4` expires `s = 4` to `(none, 0)` when the leading `'a'`
slides out of the window. -/
theorem gjl18_witness_lem14_full_window_expire :
    lem14Step 4 (internalLongPos 4 [true, false, false, false],
      trailingAB [true, false, false, false]) false = (none, 0) := by
  decide

/-- Concrete witness (`Theorem 16` + `[GJL18-E9]`): `$`-reset in `t16Summary` clears `j` to `0`
on `[#, a, $, a]`. -/
theorem gjl18_witness_t16_dollar_reset :
    t16Summary [.hash, .a, .dollar, .a] = (4, 0, 1, 0, 0, []) := rfl

/-- Concrete witness (`Section 5` `DetOCA` recognizers): kernel-checked positive and negative runs
of `l5DetOCA`, `k5DetOCA`, and `revLPrimeDetOCA`. -/
theorem gjl18_witness_detoca_runs :
    l5DetOCA.accept (l5DetOCA.runFrom 0 0 [true, false, false, true, false, true]).1 = true ∧
    l5DetOCA.accept (l5DetOCA.runFrom 0 0 [true, false, true, false, true]).1 = false ∧
    k5DetOCA.accept (k5DetOCA.runFrom 0 0 [.a, .b, .a, .b, .c, .c]).1 = true ∧
    revLPrimeDetOCA.accept (revLPrimeDetOCA.runFrom 0 0 [.dollar, .b, .a, .b, .a, .b, .hash]).1 =
      true := by
  decide

/-- Complete bundle packaging 100% of Ganardi–Jeż–Lohrey (MFCS 2018), *Sliding Windows over
Context-Free Languages* (`Lemmas 1, 5–8, 11–12, 14`, `Corollary 13`, `Theorems 2–4, 9–10, 15–16`). -/
structure GJL18SlidingWindowCFLPackage : Prop where
  -- Lemma 1: optimal single variable-size streaming algorithm `varOptAlg L` achieving `VL L n`.
  lemma1 : ∀ {α : Type} [Fintype α] (L : Set (List α)), (varOptAlg L).lang = varLang L ∧
    (∀ n u, BoundedStream n u → (varOptAlg L).space u ≤ VL L n) ∧
    (∀ (B : StreamAlg (Option α)), B.lang = varLang L →
      ∀ n b, (∀ u, BoundedStream n u → B.space u ≤ b) → VL L n ≤ b)
  -- Lemma 5: inline `0`-BB `(|Q| - 1)` suffix-testability bound for reachable minimal DFAs.
  lemma5 : ∀ {α Q : Type} [Fintype Q] (A : RS59DFA Q α), (∀ q : Q, ∃ w : List α, A.eval w = q) →
    (∀ p q : Q, (∀ z : List α, A.accept (A.evalFrom p z) = A.accept (A.evalFrom q z)) → p = q) →
    (∀ p q k, stateDistLe A p q k ↔ stateConvAt A k p q) ∧
    (∀ k, IsSuffixTestable k { w | A.accepts w } ↔ ∀ p q, stateDistLe A p q k) ∧
    (∀ k, IsSuffixTestable k { w | A.accepts w } → IsSuffixTestable (Fintype.card Q - 1) { w | A.accepts w } ∧
      IsSuffixTestable (Fintype.card Q) { w | A.accepts w })
  -- Theorem 3: `(2^(FL(n) + 1) - 1)`-suffix definability of every language `L`.
  theorem3 : ∀ {α : Type} [Fintype α] (a₀ : α) (L : Set (List α)),
    IsSuffixDefinable (fun n => 2 ^ (FL a₀ L n + 1) - 1) L
  -- Lemma 6: step-aligned monotone plateau majorant (`[GJL18-E1]`).
  lemma6 : ∀ {f : ℕ → ℕ}, IsLittleO f →
    ∃ g : ℕ → ℕ, Monotone g ∧ IncreasingPlateau g ∧ (∀ n, f n ≤ g n) ∧ IsLittleO g
  -- Lemma 7: prefix-preserving GNF pumping lemma (`[GJL18-E2..E4]`).
  lemma7 : ∀ {α : Type} [DecidableEq α] {L : Language α} {f : ℕ → ℕ},
    IsCFL L → Monotone f → (∀ n, 1 ≤ f n) → IsLittleO f →
      ∃ (n₀ c : ℕ), 0 < c ∧ ∀ n ≥ n₀, f n + c ≤ n ∧
        ∀ u v : List α, u ++ v ∈ L → (u ++ v).length = n → u.length = f n →
          (∃ v' : List α, v'.length + c = v.length ∧ u ++ v' ∈ L) ∧
          (∃ v'' : List α, v''.length = v.length + c ∧ u ++ v'' ∈ L)
  -- Lemma 8: constant-prefix length indistinguishability for `o(n)`-prefix-definable CFLs.
  lemma8 : ∀ {α : Type} [DecidableEq α] {L : Language α} {f : ℕ → ℕ},
    IsCFL L → IsLittleO f → IsPrefixDefinable f L →
      ∃ p : ℕ, ∀ u v w : List α, u.length = p → v.length = w.length → (u ++ v ∈ L ↔ u ++ w ∈ L)
  -- Theorem 4 (prefix & suffix): Boolean-combination structure for `o(n)`-definable CFLs.
  theorem4 : ∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α} {f : ℕ → ℕ}, IsCFL L → IsLittleO f →
      (IsPrefixDefinable f L → BoolComb (fun M => PrefixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L) ∧
      (IsSuffixDefinable f L → BoolComb (fun M => SuffixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L)
  -- Theorem 2: sublogarithmic (`log₂ n - ω(1)`) `FL` forces regularity & constant fixed space.
  theorem2 : ∀ {α : Type} [Fintype α] [DecidableEq α] {L : Language α} (a₀ : α),
    IsCFL L → Log2MinusOmega1 (FL a₀ L) →
      Language.IsRegular L ∧ (∃ C : ℕ, ∀ n : ℕ, FL a₀ L n ≤ C) ∧
      BoolComb (fun M => SuffixTestable M ∨ (Language.IsRegular M ∧ IsLengthLang M)) L
  -- Theorem 9: deterministic LBA halting-time spectrum for one-counter languages (`FL` and `VL`).
  theorem9 : ∀ {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] {t : ℕ → ℕ}
    (M : DetLBA Q Γ), HaltsIn M t → Monotone t →
    IsOCALang (lbaComplLang M t) ∧ IsCFL (lbaComplLang M t) ∧
    (∀ (a₀ : TraceSym Q Γ) (n : ℕ), lbaF t n ≤ FL a₀ (lbaComplLang M t) n) ∧
    (∀ n : ℕ, lbaG t n ≤ VL (lbaComplLang M t) n) ∧
    (∀ a₀ : TraceSym Q Γ, IsTheta (FL a₀ (lbaComplLang M t)) (lbaF t)) ∧
    IsTheta (VL (lbaComplLang M t)) (lbaG t)
  -- Theorem 10: `Θ(n^{1/c})` one-counter hierarchy for every `c ≥ 1`.
  theorem10 : ∀ c ≥ 1, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (a₀ : α)
    (L : Set (List α)), IsOCALang L ∧ IsCFL L ∧ IsBigO (FL a₀ L) (nthRootNat c) ∧
      ¬ IsLittleOOf (FL a₀ L) (nthRootNat c) ∧ IsTheta (VL L) (nthRootNat c)
  -- Lemmas 11–12 & Corollary 13: `1`-turn `DetOCA` `L5` with `VL L5 ∈ Θ((log₂ n)^2)`.
  corollary13 : l5DetOCA.lang = L5 ∧ l5DetOCA.IsKTurn 1 ∧ IsOCALang L5 ∧ IsCFL L5 ∧
    IsTheta (VL L5) (fun n => (Nat.log 2 n) ^ 2)
  -- Lemma 14: fixed-size `FL a₀ L5 ∈ O(log₂ n)` (`[GJL18-E8]` + `[GJL18-P2-1]`).
  lemma14 : ∀ a₀ : Bool, IsBigO (FL a₀ L5) (fun n => Nat.log 2 n)
  -- Theorem 15: `1`-turn `DetOCA` `K5 = L5 c^*` with `FL a₀ K5 ∈ Θ((log₂ n)^2)`.
  theorem15 : ∀ a₀ : TriSym, k5DetOCA.lang = K5 ∧ k5DetOCA.IsKTurn 1 ∧ IsOCALang K5 ∧ IsCFL K5 ∧
    IsTheta (FL a₀ K5) (fun n => (Nat.log 2 n) ^ 2)
  -- Theorem 16: `3`-turn `DetOCA` for `rev(L')`, `VL L' ∈ O((log₂ n)^2)`, `FL L' ∉ o((log₂ n)^2)`.
  theorem16 : ∀ a₀ : QuadSym, revLPrimeDetOCA.lang = revLang LPrime ∧ revLPrimeDetOCA.IsKTurn 3 ∧
    IsOCALang (revLang LPrime) ∧ IsCFL LPrime ∧
    IsBigO (VL LPrime) (fun n => (Nat.log 2 n) ^ 2) ∧
    ¬ IsLittleOOf (FL a₀ LPrime) (fun n => (Nat.log 2 n) ^ 2)

/-- Master atlas theorem establishing `GJL18SlidingWindowCFLPackage` (`100%` of GJL18). -/
theorem gjl18_sliding_window_cfl_atlas : GJL18SlidingWindowCFLPackage where
  lemma1 := fun L => gjl18_lemma1_optimal_var_alg L
  lemma5 := fun A hr hm => gjl18_lemma5 A hr hm
  theorem3 := fun a₀ L => gjl18_theorem3_suffix_definable a₀ L
  lemma6 := fun hf => gjl18_lemma6_plateau_majorant hf
  lemma7 := fun hL hm hp ho => gjl18_lemma7_prefix_preserving_pump hL hm hp ho
  lemma8 := fun hL ho hd => gjl18_lemma8_prefix_indistinguishable hL ho hd
  theorem4 := fun hL ho => ⟨gjl18_theorem4_prefix hL ho, gjl18_theorem4_suffix hL ho⟩
  theorem2 := fun a₀ hL hsub => gjl18_theorem2_sublog_regular_and_const_space a₀ hL hsub
  theorem9 := fun M hH ht => gjl18_theorem9_lba_spectrum M hH ht
  theorem10 := fun c hc => gjl18_theorem10_one_counter_hierarchy c hc
  corollary13 := gjl18_corollary13_det_one_counter_theta_log2
  lemma14 := fun a₀ => gjl18_lemma14_FL_log_upper_bound a₀
  theorem15 := fun a₀ => gjl18_theorem15_fixed_theta_log2 a₀
  theorem16 := fun a₀ => gjl18_theorem16_reversal_language a₀

end GJL18UnifiedAtlasAndWitnesses

end PNP.GJL18SlidingWindowCFLAtlas
