/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.KutribMW24UnaryXNFACore

/-!
# Quasipolynomial Complementation of Unary Unambiguous Automata (Czerwiński et al. 2023)

This module formalizes Theorem 3 and Claim 4 of

- Wojciech Czerwiński, Maciej Dębski, Tomasz Gogasz, Gordon Hoi, Sanjay Jain, Michał Skrzypczak,
  Frank Stephan, and Christopher Tan, *"Languages Given by Finite Automata over the Unary
  Alphabet"*, FSTTCS 2023, LIPIcs Vol. 284, Art. 22, pp. 22:1-22:20
  (`doi:10.4230/LIPIcs.FSTTCS.2023.22`); journal version in *J. Comput. Syst. Sci.* (2025,
  `doi:10.1016/j.jcss.2025.103634`); full version `arXiv:2302.06435v3`. (The FSTTCS version
  prints the third author's surname as "Gogasz"; the arXiv metadata spells it "Gogacz".)

The automata model is the unary Chrobak normal form `ChrobakNormalFormXNFA` of
`PNP.KutribMW24UnaryXNFACore`, with path-counting semantics: an automaton is unambiguous (a
UFA) iff every length has at most one accepting path, and it accepts a length iff that length
has at least one accepting path.

## Main results

1. **Cycle systems (`Section 1`).** A list of cycles is read as a stemless unary automaton:
   `cycCount cs t` counts the cycles accepting offset `t`, and the closed form
   `acceptPathCount_eq_cycCount` identifies it with the path count of a Chrobak normal form
   beyond its tail.
2. **The recursive algorithm `UFAcomplement(k, d)` (`Sections 2-3`).** `compTree` is the tree of
   different modulo residua: step 1 (some cycle accepts the whole class `k mod d`) returns
   nothing, step 2 (no cycle accepts anything in the class) returns the leaf `(k, d)`, and step 3
   refines along the first cycle accepting some but not all of the class.
3. **Claim 4, as a pure-`ℕ` depth and modulus cap (`Section 3`).** Along every branch, the cycle
   chosen at depth `h` shares a factor of at least `2 ^ h` with the current modulus
   (`claim4_gcd_invariant`), so step 3 occurs only at depths `h ≤ Nat.log 2 n`
   (`claim4_depth_cap`) and every leaf modulus is at most
   `dMax n = ∏_{h ≤ Nat.log 2 n} (n / 2 ^ h)`.
4. **Theorem 3 (`Sections 4-5`).** `compCycles` (the leaves, merged into one cycle per length)
   is an unambiguous cycle system for the complement with exactly `dMax n * (dMax n + 1) / 2`
   states (`theorem3_cycle_complement`); `complementCNF` lifts this to Chrobak normal forms with
   a stem (`theorem3_ufa_complement`), and `dMax_size_le` proves
   `n ^ 2 + dMax n * (dMax n + 1) / 2 ≤ n ^ (Nat.log 2 n + 2)` for every `n ≥ 2`.
5. **Union (`Section 6`).** `L₁ ∪ L₂ = L₁ ⊎ (L₂ ∩ L₁ᶜ)` gives an unambiguous union of size at
   most `|U₁| + |U₂| · |U₁ᶜ|` (`ufa_union`), matching the bound `n + n · c(n)` of the paper's
   operations table.

## Notes on the published argument

- The paper assumes without loss of generality that the input UFA is in Chrobak normal form
  without stem. Here the stem is kept and complemented pointwise; the cycle part is handled by
  the recursion. Claim 4 is proved for any bound `n` on the individual cycle lengths, so it also
  applies to normal forms whose cycles have total length larger than `n`.
- The paper's Claim 4 argument compares the cycles chosen at two levels `g < h` of a branch.
  The formal proof uses the same idea in invariant form: every cycle that is still undecided at
  a node of depth `h` shares a factor of at least `2 ^ h` with the node's modulus. Two distinct
  undecided cycles must share a factor not dividing the current modulus, since otherwise the
  Chinese remainder theorem produces a length accepted by both, contradicting unambiguity.
- Only the state bound is formalized. The running time bound `n ^ O(log n)` is not.
-/

set_option autoImplicit false

namespace PNP.CzerwinskiDGHJSS23ComplementTheorem

open PNP.KutribMW24UnaryXNFACore

/-! ## Section 1: Cycle systems and their acceptance counts -/

/-- Acceptance of offset `t` by a cycle: the residue `t % len` is an accepting state. -/
def cycAcc (c : ChrobakCycle) (t : ℕ) : Bool :=
  c.accept ⟨t % c.len, Nat.mod_lt _ c.len_pos⟩

/-- Cycle acceptance depends only on the residue modulo the cycle length. -/
theorem cycAcc_congr (c : ChrobakCycle) {t u : ℕ} (h : t ≡ u [MOD c.len]) :
    cycAcc c t = cycAcc c u := by
  unfold cycAcc
  exact congrArg c.accept (Fin.ext h)

/-- Number of cycles of `cs` accepting offset `t` (the number of accepting paths). -/
def cycCount (cs : List ChrobakCycle) (t : ℕ) : ℕ :=
  (cs.map fun c => if cycAcc c t then 1 else 0).sum

/-- A cycle system is unambiguous iff every offset is accepted by at most one cycle. -/
def CycUnambiguous (cs : List ChrobakCycle) : Prop :=
  ∀ t, cycCount cs t ≤ 1

/-- Total number of states of a cycle system. -/
def cycSize (cs : List ChrobakCycle) : ℕ :=
  (cs.map (·.len)).sum

/-- `cycCount` of the empty system. -/
@[simp] theorem cycCount_nil (t : ℕ) : cycCount [] t = 0 := rfl

/-- `cycCount` unfolds over `cons`. -/
@[simp] theorem cycCount_cons (c : ChrobakCycle) (cs : List ChrobakCycle) (t : ℕ) :
    cycCount (c :: cs) t = (if cycAcc c t then 1 else 0) + cycCount cs t := by
  simp [cycCount]

/-- `cycCount` is additive over concatenation. -/
theorem cycCount_append (cs es : List ChrobakCycle) (t : ℕ) :
    cycCount (cs ++ es) t = cycCount cs t + cycCount es t := by
  simp [cycCount, List.map_append, List.sum_append]

/-- A cycle system accepts `t` iff some cycle accepts `t`. -/
theorem cycCount_pos_iff (cs : List ChrobakCycle) (t : ℕ) :
    0 < cycCount cs t ↔ ∃ c ∈ cs, cycAcc c t = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      rw [cycCount_cons]
      constructor
      · intro h
        by_cases hc : cycAcc c t = true
        · exact ⟨c, List.mem_cons_self, hc⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, zero_add] at h
          obtain ⟨e, he, het⟩ := ih.mp h
          exact ⟨e, List.mem_cons_of_mem _ he, het⟩
      · rintro ⟨e, he, het⟩
        rcases List.mem_cons.mp he with rfl | he'
        · simp [het]
        · have := ih.mpr ⟨e, he', het⟩
          omega

/-- Two distinct member cycles accepting the same offset force `cycCount ≥ 2`. -/
theorem two_le_cycCount_of_ne {cs : List ChrobakCycle} {c e : ChrobakCycle} {t : ℕ}
    (hc : c ∈ cs) (he : e ∈ cs) (hne : c ≠ e) (hct : cycAcc c t = true)
    (het : cycAcc e t = true) : 2 ≤ cycCount cs t := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
      rw [cycCount_cons]
      rcases List.mem_cons.mp hc with rfl | hc'
      · have he' : e ∈ xs := by
          rcases List.mem_cons.mp he with h | h
          · exact absurd h.symm hne
          · exact h
        have := (cycCount_pos_iff xs t).mpr ⟨e, he', het⟩
        simp only [hct, ↓reduceIte]
        omega
      · rcases List.mem_cons.mp he with rfl | he'
        · have := (cycCount_pos_iff xs t).mpr ⟨c, hc', hct⟩
          simp only [het, ↓reduceIte]
          omega
        · have := ih hc' he'
          omega

/-- In a duplicate-free system, `cycCount ≥ 2` yields two distinct accepting member cycles. -/
theorem exists_ne_of_two_le_cycCount {cs : List ChrobakCycle} (hnd : cs.Nodup) {t : ℕ}
    (h2 : 2 ≤ cycCount cs t) :
    ∃ c ∈ cs, ∃ e ∈ cs, c ≠ e ∧ cycAcc c t = true ∧ cycAcc e t = true := by
  induction cs with
  | nil => simp at h2
  | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rw [cycCount_cons] at h2
      by_cases hx : cycAcc x t = true
      · simp only [hx, ↓reduceIte] at h2
        obtain ⟨e, he, het⟩ := (cycCount_pos_iff xs t).mp (by omega)
        refine ⟨x, List.mem_cons_self, e, List.mem_cons_of_mem _ he, ?_, hx, het⟩
        rintro rfl
        exact hnd.1 he
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, zero_add] at h2
        obtain ⟨c, hc, e, he, hne, hct, het⟩ := ih hnd.2 h2
        exact ⟨c, List.mem_cons_of_mem _ hc, e, List.mem_cons_of_mem _ he, hne, hct, het⟩

/-- A `Fin`-indexed sum over a list equals the sum of the mapped list. -/
theorem sum_fin_getElem_eq (l : List ChrobakCycle) (g : ChrobakCycle → ℕ) :
    ∑ i : Fin l.length, g l[i] = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h := Fin.sum_univ_succ (n := l.length) (fun i : Fin (l.length + 1) => g (a :: l)[i.val])
      simp only [List.map_cons, List.sum_cons, ← ih]
      exact h

/-- Beyond the tail, the path count of a Chrobak normal form is the `cycCount` of its cycles at
offset `z - (tailLen + 1)`. -/
theorem acceptPathCount_eq_cycCount (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : C.tailLen < z) :
    C.toUnaryXNFA.acceptPathCount z = cycCount C.cycles (z - (C.tailLen + 1)) := by
  rw [ChrobakNormalFormXNFA.acceptPathCount_cycle C hz, cycCount,
    ← sum_fin_getElem_eq C.cycles (fun c => if cycAcc c (z - (C.tailLen + 1)) then 1 else 0)]
  rfl

/-- On the tail, the path count of a Chrobak normal form is the tail acceptance indicator. -/
theorem acceptPathCount_eq_tail (C : ChrobakNormalFormXNFA) {z : ℕ} (hz : z ≤ C.tailLen) :
    C.toUnaryXNFA.acceptPathCount z = if C.tailAccept ⟨z, by omega⟩ then 1 else 0 :=
  ChrobakNormalFormXNFA.acceptPathCount_tail C hz

/-- A unary Chrobak normal form is a UFA iff every length has at most one accepting path. -/
def IsUFA (C : ChrobakNormalFormXNFA) : Prop :=
  ∀ z, C.toUnaryXNFA.acceptPathCount z ≤ 1

/-- The cycle system of a UFA in Chrobak normal form is unambiguous. -/
theorem cycUnambiguous_of_isUFA {C : ChrobakNormalFormXNFA} (hC : IsUFA C) :
    CycUnambiguous C.cycles := by
  intro t
  have h := hC (t + (C.tailLen + 1))
  rw [acceptPathCount_eq_cycCount C (by omega), Nat.add_sub_cancel] at h
  exact h

/-! ## Section 2: Residue classes and the Chinese remainder argument -/

/-- For `t ≡ k [MOD d]` and `L > 0`, some `s < L` has `k + s * d ≡ t [MOD L]`. -/
theorem exists_shift_modEq {k t d L : ℕ} (hL : 0 < L) (h : t ≡ k [MOD d]) :
    ∃ s < L, k + s * d ≡ t [MOD L] := by
  set t' := t + k * d * L with ht'
  have hkt' : k ≤ t' := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t ≡ k [MOD 0] := h
      rw [Nat.modEq_zero_iff] at this
      omega
    · have : k ≤ k * d * L := Nat.le_mul_of_pos_right _ hL |>.trans' (Nat.le_mul_of_pos_right _ hd)
      omega
  have ht't : t' ≡ t [MOD L] := by
    have : t' = t + (k * d) * L := rfl
    rw [this]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨k * d, by rw [Nat.add_sub_cancel_left]; ring⟩ |>.symm
  have hdvd : d ∣ t' - k := by
    have h1 : t' ≡ k [MOD d] := by
      have : t' ≡ t [MOD d] := by
        rw [ht']
        exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨k * L, by rw [Nat.add_sub_cancel_left]; ring⟩
          |>.symm
      exact this.trans h
    exact (Nat.modEq_iff_dvd' hkt').mp h1.symm
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨m % L, Nat.mod_lt _ hL, ?_⟩
  have hkey : k + m % L * d ≡ k + m * d [MOD L] :=
    Nat.ModEq.add_left _ (Nat.ModEq.mul_right _ (Nat.mod_modEq m L))
  have heq : k + m * d = t' := by
    have : t' = k + (t' - k) := by omega
    rw [this, hm, mul_comm d m]
  rw [heq] at hkey
  exact hkey.trans ht't

/-- A cycle accepts all lengths of the class `k mod d`. -/
def AllIn (c : ChrobakCycle) (k d : ℕ) : Prop :=
  ∀ s < c.len, cycAcc c (k + s * d) = true

/-- A cycle accepts no length of the class `k mod d`. -/
def NoneIn (c : ChrobakCycle) (k d : ℕ) : Prop :=
  ∀ s < c.len, cycAcc c (k + s * d) = false

/-- Decidability of `AllIn`. -/
instance (c : ChrobakCycle) (k d : ℕ) : Decidable (AllIn c k d) := by
  unfold AllIn; infer_instance

/-- Decidability of `NoneIn`. -/
instance (c : ChrobakCycle) (k d : ℕ) : Decidable (NoneIn c k d) := by
  unfold NoneIn; infer_instance

/-- If some `t ≡ k [MOD d]` has acceptance value `b`, then so does some `k + s * d`, `s < len`. -/
theorem exists_rep_of_mem_class (c : ChrobakCycle) {k d t : ℕ} (h : t ≡ k [MOD d]) (b : Bool)
    (hb : cycAcc c t = b) : ∃ s < c.len, cycAcc c (k + s * d) = b := by
  obtain ⟨s, hs, hmod⟩ := exists_shift_modEq c.len_pos h
  exact ⟨s, hs, (cycAcc_congr c hmod).trans hb⟩

/-- `AllIn` means every member of the class is accepted. -/
theorem AllIn.acc {c : ChrobakCycle} {k d t : ℕ} (hall : AllIn c k d) (h : t ≡ k [MOD d]) :
    cycAcc c t = true := by
  by_contra hne
  obtain ⟨s, hs, hfs⟩ := exists_rep_of_mem_class c h false (by simpa using hne)
  have := hall s hs
  rw [hfs] at this
  exact absurd this (by decide)

/-- `NoneIn` means no member of the class is accepted. -/
theorem NoneIn.not_acc {c : ChrobakCycle} {k d t : ℕ} (hnone : NoneIn c k d)
    (h : t ≡ k [MOD d]) : cycAcc c t = false := by
  by_contra hne
  obtain ⟨s, hs, hfs⟩ := exists_rep_of_mem_class c h true (by simpa using hne)
  have := hnone s hs
  rw [hfs] at this
  exact absurd this (by decide)

/-- The class representatives `k + s * d` are all congruent to `k` modulo `d`. -/
theorem rep_modEq (k s d : ℕ) : k + s * d ≡ k [MOD d] := by
  have : k + s * d = k + d * s := by ring
  rw [this]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr ⟨s, by omega⟩ |>.symm

/-- A cycle whose length divides `d` decides the whole class `k mod d`. -/
theorem allIn_or_noneIn_of_dvd (c : ChrobakCycle) (k : ℕ) {d : ℕ} (hd : c.len ∣ d) :
    AllIn c k d ∨ NoneIn c k d := by
  have hconst : ∀ s, cycAcc c (k + s * d) = cycAcc c k := fun s =>
    cycAcc_congr c ((rep_modEq k s d).of_dvd hd)
  cases hk : cycAcc c k
  · exact Or.inr fun s _ => (hconst s).trans hk
  · exact Or.inl fun s _ => (hconst s).trans hk

/-- A cycle is undecided on the class `k mod d`: it accepts some but not all of it. -/
def SomeNotAll (c : ChrobakCycle) (k d : ℕ) : Prop :=
  ¬ AllIn c k d ∧ ¬ NoneIn c k d

/-- Decidability of `SomeNotAll`. -/
instance (c : ChrobakCycle) (k d : ℕ) : Decidable (SomeNotAll c k d) := by
  unfold SomeNotAll; infer_instance

/-- Undecidedness on a subclass `k' mod d'` (`k' ≡ k [MOD d]`, `d ∣ d'`) implies undecidedness on
`k mod d`. -/
theorem SomeNotAll.of_subclass {c : ChrobakCycle} {k d k' d' : ℕ} (hk : k' ≡ k [MOD d])
    (hdd : d ∣ d') (h : SomeNotAll c k' d') : SomeNotAll c k d := by
  obtain ⟨hna, hnn⟩ := h
  have hmem : ∀ s, k' + s * d' ≡ k [MOD d] := fun s =>
    ((rep_modEq k' s d').of_dvd hdd).trans hk
  constructor
  · intro hall
    apply hna
    intro s _
    exact hall.acc (hmem s)
  · intro hnone
    apply hnn
    intro s _
    exact hnone.not_acc (hmem s)

/-- **Chinese remainder step of Claim 4.** In an unambiguous system, two distinct cycles that
both accept something in the class `k mod d` have a common factor not dividing `d`. -/
theorem gcd_not_dvd_of_both_accept {cs : List ChrobakCycle} (hU : CycUnambiguous cs)
    {c e : ChrobakCycle} (hc : c ∈ cs) (he : e ∈ cs) (hne : c ≠ e) {k d : ℕ}
    (hcn : ¬ NoneIn c k d) (hen : ¬ NoneIn e k d) : ¬ Nat.gcd c.len e.len ∣ d := by
  intro hg
  simp only [NoneIn, not_forall, Bool.not_eq_false, exists_prop] at hcn hen
  obtain ⟨s₁, -, hx⟩ := hcn
  obtain ⟨s₂, -, hy⟩ := hen
  have hxy : k + s₁ * d ≡ k + s₂ * d [MOD Nat.gcd c.len e.len] :=
    ((rep_modEq k s₁ d).trans (rep_modEq k s₂ d).symm).of_dvd hg
  obtain ⟨z, hzc, hze⟩ := Nat.chineseRemainder' hxy
  have hcz : cycAcc c z = true := (cycAcc_congr c hzc).trans hx
  have hez : cycAcc e z = true := (cycAcc_congr e hze).trans hy
  have := two_le_cycCount_of_ne hc he hne hcz hez
  have := hU z
  omega

/-- If `a ∣ b`, `a ≠ b` and `0 < b`, then `2 * a ≤ b`. -/
theorem two_mul_le_of_dvd_ne {a b : ℕ} (hab : a ∣ b) (hne : a ≠ b) (hb : 0 < b) : 2 * a ≤ b := by
  obtain ⟨m, rfl⟩ := hab
  rcases m with _ | _ | m
  · simp at hb
  · simp at hne
  · nlinarith

/-- For `d ≥ 1`, `D ≥ 1` and `t ≡ k [MOD d]`, exactly one `s < D` has
`t ≡ k + d * s [MOD d * D]`. -/
theorem existsUnique_child {k t d D : ℕ} (hd : 0 < d) (hD : 0 < D) (h : t ≡ k [MOD d]) :
    ∃ s < D, t ≡ k + d * s [MOD d * D] ∧
      ∀ s' < D, t ≡ k + d * s' [MOD d * D] → s' = s := by
  obtain ⟨s, hs, hmod⟩ := exists_shift_modEq (L := d * D) (Nat.mul_pos hd hD) h
  have hsmod : k + d * (s % D) ≡ k + s * d [MOD d * D] := by
    rw [mul_comm s d]
    exact Nat.ModEq.add_left _ (Nat.ModEq.mul_left' d (Nat.mod_modEq s D))
  refine ⟨s % D, Nat.mod_lt _ hD, (hsmod.trans hmod).symm, ?_⟩
  intro s' hs' h'
  have h2 : k + d * s' ≡ k + d * (s % D) [MOD d * D] := h'.symm.trans (hsmod.trans hmod).symm
  have h3 : d * s' ≡ d * (s % D) [MOD d * D] := Nat.ModEq.add_left_cancel' k h2
  have h4 : s' ≡ s % D [MOD D] := Nat.ModEq.mul_left_cancel' (Nat.pos_iff_ne_zero.mp hd) h3
  have h5 : s' % D = s % D % D := h4
  rwa [Nat.mod_eq_of_lt hs', Nat.mod_mod] at h5

/-! ## Section 3: The recursion `UFAcomplement(k, d)` and Claim 4 -/

/-- The cycle chosen in step 3: the first cycle undecided on the class `k mod d`. -/
def pick (cs : List ChrobakCycle) (k d : ℕ) : Option ChrobakCycle :=
  cs.find? fun c => decide (SomeNotAll c k d)

/-- The tree of different modulo residua, flattened to its leaves `(k, d)` (each leaf stands for
the cycle of length `d` accepting exactly residue `k mod d`). `fuel` bounds the depth; Claim 4
shows that fuel `Nat.log 2 n + 2` is never exhausted. -/
def compTree (cs : List ChrobakCycle) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, k, d =>
      if cs.any (fun c => decide (AllIn c k d)) then []
      else
        match pick cs k d with
        | none => [(k, d)]
        | some e =>
            (List.range (Nat.lcm d e.len / d)).flatMap fun s =>
              compTree cs fuel (k + d * s) (Nat.lcm d e.len)

/-- Number of leaves `(k', d')` whose class contains `t`. -/
def leafCount (ls : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  ls.countP fun kd => decide (t % kd.2 = kd.1 % kd.2)

/-- The leaf bound `dMax n = ∏_{h ≤ Nat.log 2 n} (n / 2 ^ h)` of Claim 4. -/
def dMax (n : ℕ) : ℕ :=
  ∏ h ∈ Finset.range (Nat.log 2 n + 1), (n / 2 ^ h)

/-- `leafCount` over `flatMap` is the sum of the children's counts. -/
theorem leafCount_flatMap (l : List ℕ) (f : ℕ → List (ℕ × ℕ)) (t : ℕ) :
    leafCount (l.flatMap f) t = (l.map fun s => leafCount (f s) t).sum := by
  induction l with
  | nil => simp [leafCount]
  | cons a l ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [← ih]
      simp [leafCount, List.countP_append]

/-- A sum over `List.range D` that vanishes away from `s₀ < D` equals its value at `s₀`. -/
theorem sum_range_single (g : ℕ → ℕ) {D s₀ : ℕ} (hs₀ : s₀ < D)
    (hz : ∀ s < D, s ≠ s₀ → g s = 0) : ((List.range D).map g).sum = g s₀ := by
  induction D with
  | zero => omega
  | succ D ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      by_cases hD : s₀ = D
      · subst hD
        have : ((List.range s₀).map g).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          exact hz s (by simp at hs; omega) (by simp at hs; omega)
        omega
      · rw [ih (by omega) (fun s hs hne => hz s (by omega) hne), hz D (by omega) (Ne.symm hD),
          add_zero]

/-- A sum over `List.range D` of a function vanishing on `[0, D)` is zero. -/
theorem sum_range_zero (g : ℕ → ℕ) {D : ℕ} (hz : ∀ s < D, g s = 0) :
    ((List.range D).map g).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  exact hz s (List.mem_range.mp hs)

/-- `pick` returns a member cycle undecided on the class. -/
theorem pick_spec {cs : List ChrobakCycle} {k d : ℕ} {e : ChrobakCycle}
    (h : pick cs k d = some e) : e ∈ cs ∧ SomeNotAll e k d := by
  unfold pick at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- If `pick` fails, every member cycle is decided on the class. -/
theorem pick_none {cs : List ChrobakCycle} {k d : ℕ} (h : pick cs k d = none) :
    ∀ c ∈ cs, ¬ SomeNotAll c k d := by
  unfold pick at h
  intro c hc
  simpa using List.find?_eq_none.mp h c hc

/-- Factors `n / 2 ^ i` with `i ≤ Nat.log 2 n` are positive (`n ≥ 1`). -/
theorem one_le_div_pow {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ Nat.log 2 n) : 1 ≤ n / 2 ^ i := by
  have h1 : 2 ^ i ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)

/-- Partial products `∏_{i < h} (n / 2 ^ i)` with `h ≤ Nat.log 2 n + 1` are at most `dMax n`. -/
theorem prod_le_dMax {n h : ℕ} (hn : 1 ≤ n) (hh : h ≤ Nat.log 2 n + 1) :
    ∏ i ∈ Finset.range h, (n / 2 ^ i) ≤ dMax n := by
  unfold dMax
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  · intro i hi _
    exact one_le_div_pow hn (by simp at hi; omega)

/-- `n < 2 ^ (Nat.log 2 n + 1)`. -/
theorem lt_two_pow_log_succ (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

/-- **Claim 4, depth cap.** If the cycle chosen at depth `h` shares a factor of at least `2 ^ h`
with the modulus `d` and its length `len ≤ n` does not divide `d`, then `2 ^ h < n`, hence
`h ≤ Nat.log 2 n`. -/
theorem claim4_depth_cap {n h d len : ℕ} (hlen : len ≤ n) (hpos : 0 < len)
    (hndvd : ¬ len ∣ d) (hg : 2 ^ h ≤ Nat.gcd d len) : 2 ^ h < n ∧ h ≤ Nat.log 2 n := by
  have hgle : Nat.gcd d len ≤ len := Nat.le_of_dvd hpos (Nat.gcd_dvd_right d len)
  have hgne : Nat.gcd d len ≠ len := fun heq => hndvd (heq ▸ Nat.gcd_dvd_left d len)
  have hlt : 2 ^ h < n := by omega
  exact ⟨hlt, Nat.le_log_of_pow_le (by norm_num) hlt.le⟩

/-- **Claim 4, invariant step.** Let `e` (undecided on `k mod d`) be chosen in step 3 and
`d' = lcm d |e|`. Every cycle `c` undecided on a child class `k + d * s mod d'` was undecided on
`k mod d`, and its common factor with the modulus at least doubles:
`2 * gcd d |c| ≤ gcd d' |c|`. -/
theorem claim4_gcd_invariant {cs : List ChrobakCycle} (hU : CycUnambiguous cs)
    {c e : ChrobakCycle} (hc : c ∈ cs) (he : e ∈ cs) {k d s : ℕ}
    (heS : SomeNotAll e k d) (hcS : SomeNotAll c (k + d * s) (Nat.lcm d e.len)) :
    SomeNotAll c k d ∧ 2 * Nat.gcd d c.len ≤ Nat.gcd (Nat.lcm d e.len) c.len := by
  have hdd : d ∣ Nat.lcm d e.len := Nat.dvd_lcm_left d e.len
  have hk : k + d * s ≡ k [MOD d] := by rw [mul_comm]; exact rep_modEq k s d
  have hcS' := hcS.of_subclass hk hdd
  refine ⟨hcS', ?_⟩
  have hne : c ≠ e := by
    rintro rfl
    rcases allIn_or_noneIn_of_dvd c (k + d * s) (Nat.dvd_lcm_right d c.len) with h | h
    · exact hcS.1 h
    · exact hcS.2 h
  have hng := gcd_not_dvd_of_both_accept hU hc he hne hcS'.2 heS.2
  have h1 : Nat.gcd d c.len ∣ Nat.gcd (Nat.lcm d e.len) c.len :=
    Nat.gcd_dvd_gcd_of_dvd_left _ hdd
  have h2 : Nat.gcd c.len e.len ∣ Nat.gcd (Nat.lcm d e.len) c.len :=
    Nat.dvd_gcd ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_lcm_right d e.len)) (Nat.gcd_dvd_left _ _)
  have hneq : Nat.gcd d c.len ≠ Nat.gcd (Nat.lcm d e.len) c.len := by
    intro heq
    apply hng
    rw [← heq] at h2
    exact h2.trans (Nat.gcd_dvd_left _ _)
  have hpos : 0 < Nat.gcd (Nat.lcm d e.len) c.len := Nat.gcd_pos_of_pos_right _ c.len_pos
  exact two_mul_le_of_dvd_ne h1 hneq hpos

/-- `lcm d m = d * (m / gcd d m)`. -/
theorem lcm_eq_mul_div (d m : ℕ) : Nat.lcm d m = d * (m / Nat.gcd d m) := by
  unfold Nat.lcm
  exact Nat.mul_div_assoc d (Nat.gcd_dvd_right d m)

/-- **Main invariant of `UFAcomplement`.** At a node `(k, d)` of depth `h` satisfying the Claim 4
invariants, the leaves below the node partition exactly the complement within the class
`k mod d`, and every leaf modulus lies in `[1, dMax n]`. -/
theorem compTree_spec {cs : List ChrobakCycle} (hU : CycUnambiguous cs) {n : ℕ} (hn : 1 ≤ n)
    (hlen : ∀ c ∈ cs, c.len ≤ n) :
    ∀ fuel k d h, 0 < d → 2 ^ h < 2 * n → Nat.log 2 n + 2 ≤ fuel + h →
      (∀ c ∈ cs, SomeNotAll c k d → 2 ^ h ≤ Nat.gcd d c.len) →
      d ≤ ∏ i ∈ Finset.range h, (n / 2 ^ i) →
      (∀ t, leafCount (compTree cs fuel k d) t =
        if t ≡ k [MOD d] ∧ cycCount cs t = 0 then 1 else 0) ∧
      (∀ kd ∈ compTree cs fuel k d, 0 < kd.2 ∧ kd.2 ≤ dMax n) := by
  intro fuel
  induction fuel with
  | zero =>
      intro k d h _ hh hfuel _ _
      exfalso
      have h1 : 2 ^ (Nat.log 2 n + 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := lt_two_pow_log_succ n
      rw [pow_succ] at h1
      omega
  | succ fuel ih =>
      intro k d h hd hh hfuel hinv hdle
      have hhle : h ≤ Nat.log 2 n + 1 := by
        by_contra hgt
        have h1 : 2 ^ (Nat.log 2 n + 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 := lt_two_pow_log_succ n
        rw [pow_succ] at h1
        omega
      unfold compTree
      split_ifs with hany
      · -- Step 1: some cycle accepts the whole class.
        obtain ⟨c, hc, hcall⟩ := List.any_eq_true.mp hany
        refine ⟨fun t => ?_, fun kd hkd => by simp at hkd⟩
        simp only [leafCount, List.countP_nil]
        split_ifs with ht
        · exfalso
          have hpos := (cycCount_pos_iff cs t).mpr ⟨c, hc, (of_decide_eq_true hcall).acc ht.1⟩
          omega
        · rfl
      · have hnoall : ∀ c ∈ cs, ¬ AllIn c k d := by
          intro c hc hcall
          exact hany (List.any_eq_true.mpr ⟨c, hc, decide_eq_true hcall⟩)
        split
        · -- Step 2: no cycle accepts anything in the class.
          rename_i hpick
          have hnone : ∀ c ∈ cs, NoneIn c k d := by
            intro c hc
            by_contra hcn
            exact pick_none hpick c hc ⟨hnoall c hc, hcn⟩
          refine ⟨fun t => ?_, fun kd hkd => ?_⟩
          · simp only [leafCount, List.countP_cons, List.countP_nil, zero_add]
            by_cases ht : t ≡ k [MOD d]
            · have hzero : cycCount cs t = 0 := by
                by_contra hne
                obtain ⟨c, hc, hct⟩ := (cycCount_pos_iff cs t).mp (Nat.pos_of_ne_zero hne)
                rw [(hnone c hc).not_acc ht] at hct
                exact Bool.false_ne_true hct
              have ht' : t % d = k % d := ht
              simp [ht', ht, hzero]
            · have ht' : ¬ t % d = k % d := ht
              simp [ht', ht]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkd
            subst hkd
            exact ⟨hd, hdle.trans (prod_le_dMax hn hhle)⟩
        · -- Step 3: refine along the chosen undecided cycle `e`.
          rename_i e hpick
          obtain ⟨he, heS⟩ := pick_spec hpick
          have hepos := e.len_pos
          have hg := hinv e he heS
          have hndvd : ¬ e.len ∣ d := by
            intro hdvd
            rcases allIn_or_noneIn_of_dvd e k hdvd with h' | h'
            · exact heS.1 h'
            · exact heS.2 h'
          obtain ⟨hlt, -⟩ := claim4_depth_cap (hlen e he) hepos hndvd hg
          set g := Nat.gcd d e.len with hgdef
          set d' := Nat.lcm d e.len with hd'def
          have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
          have hd'eq : d' = d * (e.len / g) := lcm_eq_mul_div d e.len
          have hDpos : 0 < e.len / g :=
            Nat.div_pos (Nat.le_of_dvd hepos (Nat.gcd_dvd_right d e.len)) hgpos
          have hD : d' / d = e.len / g := by rw [hd'eq, Nat.mul_div_cancel_left _ hd]
          have hd'pos : 0 < d' := by rw [hd'eq]; exact Nat.mul_pos hd hDpos
          have hratio : e.len / g ≤ n / 2 ^ h :=
            (Nat.div_le_div_left hg (by positivity)).trans (Nat.div_le_div_right (hlen e he))
          have hchild : ∀ s, (∀ t, leafCount (compTree cs fuel (k + d * s) d') t =
                if t ≡ k + d * s [MOD d'] ∧ cycCount cs t = 0 then 1 else 0) ∧
              (∀ kd ∈ compTree cs fuel (k + d * s) d', 0 < kd.2 ∧ kd.2 ≤ dMax n) := by
            intro s
            apply ih (k + d * s) d' (h + 1) hd'pos
            · rw [pow_succ]; omega
            · omega
            · intro c hc hcS
              obtain ⟨hcS', hdouble⟩ := claim4_gcd_invariant hU hc he heS hcS
              have hdouble' : 2 * Nat.gcd d c.len ≤ Nat.gcd d' c.len := hdouble
              have := hinv c hc hcS'
              rw [pow_succ]
              omega
            · rw [Finset.prod_range_succ, hd'eq]
              exact Nat.mul_le_mul hdle hratio
          rw [hD]
          refine ⟨fun t => ?_, fun kd hkd => ?_⟩
          · rw [leafCount_flatMap]
            simp only [(hchild _).1]
            by_cases ht : t ≡ k [MOD d]
            · have hd'eq' : d' = d * (e.len / g) := hd'eq
              obtain ⟨s₀, hs₀, hts₀, huniq⟩ := existsUnique_child (D := e.len / g) hd hDpos ht
              rw [← hd'eq'] at hts₀
              rw [sum_range_single _ hs₀ (fun s hs hne => by
                have : ¬ t ≡ k + d * s [MOD d'] := fun h' =>
                  hne (huniq s hs (by rw [← hd'eq']; exact h'))
                simp [this])]
              simp [hts₀, ht]
            · rw [sum_range_zero _ (fun s _ => by
                have : ¬ t ≡ k + d * s [MOD d'] := fun h' => ht (by
                  have h1 : t ≡ k + d * s [MOD d] := h'.of_dvd (Nat.dvd_lcm_left d e.len)
                  have h2 : k + d * s ≡ k [MOD d] := by rw [mul_comm]; exact rep_modEq k s d
                  exact h1.trans h2)
                simp [this])]
              simp [ht]
          · obtain ⟨s, -, hks⟩ := List.mem_flatMap.mp hkd
            exact (hchild s).2 kd hks

/-- **Correctness of `UFAcomplement(0, 1)`.** For an unambiguous cycle system whose cycle lengths
are bounded by `n ≥ 1`, the leaves of `compTree cs (Nat.log 2 n + 2) 0 1` cover each complement
offset exactly once and no accepted offset, and all leaf moduli lie in `[1, dMax n]`. -/
theorem compTree_root_spec {cs : List ChrobakCycle} (hU : CycUnambiguous cs) {n : ℕ}
    (hn : 1 ≤ n) (hlen : ∀ c ∈ cs, c.len ≤ n) :
    (∀ t, leafCount (compTree cs (Nat.log 2 n + 2) 0 1) t =
      if cycCount cs t = 0 then 1 else 0) ∧
    (∀ kd ∈ compTree cs (Nat.log 2 n + 2) 0 1, 0 < kd.2 ∧ kd.2 ≤ dMax n) := by
  obtain ⟨h1, h2⟩ := compTree_spec hU hn hlen (Nat.log 2 n + 2) 0 1 0 (by norm_num)
    (by simp; omega) (by omega) (fun c _ _ => by simp) (by simp)
  refine ⟨fun t => ?_, h2⟩
  rw [h1 t]
  simp [Nat.modEq_one]

/-! ## Section 4: Merging leaves into one cycle per length (Theorem 3, cycle part) -/

/-- The cycle of length `d` accepting the residues of all leaves of modulus `d`. -/
def leafCycle (ls : List (ℕ × ℕ)) (d : ℕ) (hd : 0 < d) : ChrobakCycle where
  len := d
  len_pos := hd
  accept r := ls.any fun kd => decide (kd.2 = d ∧ kd.1 % d = r.val)

/-- The merged system: one cycle of each length `1, ..., D`. -/
def mergedCycles (ls : List (ℕ × ℕ)) (D : ℕ) : List ChrobakCycle :=
  (List.range D).map fun i => leafCycle ls (i + 1) (Nat.succ_pos i)

/-- Acceptance of a merged cycle. -/
theorem cycAcc_leafCycle (ls : List (ℕ × ℕ)) (d : ℕ) (hd : 0 < d) (t : ℕ) :
    cycAcc (leafCycle ls d hd) t = true ↔ ∃ kd ∈ ls, kd.2 = d ∧ t % d = kd.1 % d := by
  simp only [cycAcc, leafCycle, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨kd, hkd, h1, h2⟩
    exact ⟨kd, hkd, h1, h2.symm⟩
  · rintro ⟨kd, hkd, h1, h2⟩
    exact ⟨kd, hkd, h1, h2.symm⟩

/-- The merged cycles are pairwise distinct (their lengths differ). -/
theorem mergedCycles_nodup (ls : List (ℕ × ℕ)) (D : ℕ) : (mergedCycles ls D).Nodup := by
  unfold mergedCycles
  refine List.Nodup.map (fun i j hij => ?_) List.nodup_range
  have := congrArg ChrobakCycle.len hij
  simp only [leafCycle] at this
  omega

/-- Exact size of the merged system: `1 + 2 + ... + D = D * (D + 1) / 2`. -/
theorem cycSize_mergedCycles (ls : List (ℕ × ℕ)) (D : ℕ) :
    cycSize (mergedCycles ls D) = D * (D + 1) / 2 := by
  have h2 : 2 * cycSize (mergedCycles ls D) = D * (D + 1) := by
    induction D with
    | zero => simp [cycSize, mergedCycles]
    | succ D ih =>
        have : cycSize (mergedCycles ls (D + 1)) = cycSize (mergedCycles ls D) + (D + 1) := by
          simp [cycSize, mergedCycles, List.range_succ, List.map_append, List.sum_append,
            leafCycle]
        rw [this, mul_add, ih]
        ring
  omega

/-- Acceptance of the merged system matches the leaves, provided all leaf moduli are in `[1, D]`. -/
theorem cycCount_mergedCycles_pos_iff {ls : List (ℕ × ℕ)} {D : ℕ}
    (hls : ∀ kd ∈ ls, 0 < kd.2 ∧ kd.2 ≤ D) (t : ℕ) :
    0 < cycCount (mergedCycles ls D) t ↔ 0 < leafCount ls t := by
  rw [cycCount_pos_iff, leafCount, List.countP_pos_iff]
  constructor
  · rintro ⟨c, hc, hct⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
    obtain ⟨kd, hkd, h1, h2⟩ := (cycAcc_leafCycle ls (i + 1) _ t).mp hct
    exact ⟨kd, hkd, by rw [h1]; simpa using h2⟩
  · rintro ⟨kd, hkd, hmatch⟩
    obtain ⟨hpos, hle⟩ := hls kd hkd
    refine ⟨leafCycle ls (kd.2 - 1 + 1) (Nat.succ_pos _), List.mem_map.mpr
      ⟨kd.2 - 1, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [cycAcc_leafCycle]
    have he : kd.2 - 1 + 1 = kd.2 := by omega
    exact ⟨kd, hkd, he.symm, by rw [he]; simpa using hmatch⟩

/-- Two distinct leaves with the same class membership force `leafCount ≥ 2`. -/
theorem two_le_leafCount_of_ne {ls : List (ℕ × ℕ)} {a b : ℕ × ℕ} {t : ℕ} (ha : a ∈ ls)
    (hb : b ∈ ls) (hne : a ≠ b) (hat : t % a.2 = a.1 % a.2) (hbt : t % b.2 = b.1 % b.2) :
    2 ≤ leafCount ls t := by
  induction ls with
  | nil => simp at ha
  | cons x xs ih =>
      have hpos : ∀ y ∈ xs, t % y.2 = y.1 % y.2 → 0 < leafCount xs t := fun y hy hyt =>
        List.countP_pos_iff.mpr ⟨y, hy, by simpa using hyt⟩
      simp only [leafCount, List.countP_cons] at *
      rcases List.mem_cons.mp ha with rfl | ha'
      · have hb' : b ∈ xs := by
          rcases List.mem_cons.mp hb with h | h
          · exact absurd h.symm hne
          · exact h
        have := hpos b hb' hbt
        simp only [hat, decide_true, ↓reduceIte]
        omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := hpos a ha' hat
          simp only [hbt, decide_true, ↓reduceIte]
          omega
        · have := ih ha' hb'
          omega

/-- The merged system inherits unambiguity from a leaf list with `leafCount ≤ 1`. -/
theorem cycUnambiguous_mergedCycles {ls : List (ℕ × ℕ)} {D : ℕ}
    (hle : ∀ t, leafCount ls t ≤ 1) : CycUnambiguous (mergedCycles ls D) := by
  intro t
  by_contra h2
  obtain ⟨c, hc, e, he, hne, hct, het⟩ :=
    exists_ne_of_two_le_cycCount (mergedCycles_nodup ls D) (t := t) (by omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
  obtain ⟨a, ha, ha1, ha2⟩ := (cycAcc_leafCycle ls (i + 1) _ t).mp hct
  obtain ⟨b, hb, hb1, hb2⟩ := (cycAcc_leafCycle ls (j + 1) _ t).mp het
  have hij : i ≠ j := fun hij => hne (by subst hij; rfl)
  have hab : a ≠ b := fun hab => hij (by rw [hab] at ha1; omega)
  have := two_le_leafCount_of_ne (t := t) ha hb hab (by rw [ha1]; exact ha2)
    (by rw [hb1]; exact hb2)
  have := hle t
  omega

/-- The complement cycle system `U'` of Theorem 3: the leaves of `UFAcomplement(0, 1)`, merged
into one cycle of each length `1, ..., dMax n`. -/
def compCycles (cs : List ChrobakCycle) (n : ℕ) : List ChrobakCycle :=
  mergedCycles (compTree cs (Nat.log 2 n + 2) 0 1) (dMax n)

/-- **Theorem 3 (cycle part).** For an unambiguous cycle system with cycle lengths at most
`n ≥ 1`, `compCycles cs n` is unambiguous, accepts exactly the offsets rejected by `cs`, and has
exactly `dMax n * (dMax n + 1) / 2` states. -/
theorem theorem3_cycle_complement {cs : List ChrobakCycle} (hU : CycUnambiguous cs) {n : ℕ}
    (hn : 1 ≤ n) (hlen : ∀ c ∈ cs, c.len ≤ n) :
    CycUnambiguous (compCycles cs n) ∧
    (∀ t, 0 < cycCount (compCycles cs n) t ↔ cycCount cs t = 0) ∧
    cycSize (compCycles cs n) = dMax n * (dMax n + 1) / 2 := by
  obtain ⟨h1, h2⟩ := compTree_root_spec hU hn hlen
  refine ⟨cycUnambiguous_mergedCycles (fun t => by rw [h1 t]; split_ifs <;> omega),
    fun t => ?_, cycSize_mergedCycles _ _⟩
  rw [compCycles, cycCount_mergedCycles_pos_iff h2, h1 t]
  split_ifs with h <;> simp [h]

/-! ## Section 5: Theorem 3 for Chrobak normal forms with a stem, and the size bound -/

/-- The complement automaton of Theorem 3: same stem with flipped acceptance, followed by the
complement cycle system `compCycles`. -/
def complementCNF (C : ChrobakNormalFormXNFA) (n : ℕ) : ChrobakNormalFormXNFA where
  tailLen := C.tailLen
  tailAccept i := !C.tailAccept i
  cycles := compCycles C.cycles n

/-- **Theorem 3 (Czerwiński et al. 2023).** Let `C` be a unary UFA in Chrobak normal form whose
cycle lengths are at most `n ≥ 1`. Then `complementCNF C n` is a UFA recognizing exactly the
complement of `L(C)`, with exactly `tailLen + 1 + dMax n * (dMax n + 1) / 2` states. -/
theorem theorem3_ufa_complement {C : ChrobakNormalFormXNFA} (hC : IsUFA C) {n : ℕ} (hn : 1 ≤ n)
    (hlen : ∀ c ∈ C.cycles, c.len ≤ n) :
    IsUFA (complementCNF C n) ∧
    (∀ z, 0 < (complementCNF C n).toUnaryXNFA.acceptPathCount z ↔
      ¬ 0 < C.toUnaryXNFA.acceptPathCount z) ∧
    Fintype.card (ChrobakState (complementCNF C n).tailLen (complementCNF C n).cycles) =
      C.tailLen + 1 + dMax n * (dMax n + 1) / 2 := by
  obtain ⟨hU', hacc, hsize⟩ := theorem3_cycle_complement (cycUnambiguous_of_isUFA hC) hn hlen
  have htl : (complementCNF C n).tailLen = C.tailLen := rfl
  refine ⟨fun z => ?_, fun z => ?_, ?_⟩
  · by_cases hz : z ≤ C.tailLen
    · rw [acceptPathCount_eq_tail _ (by rw [htl]; exact hz)]
      split_ifs <;> omega
    · rw [acceptPathCount_eq_cycCount _ (by rw [htl]; omega)]
      exact hU' _
  · by_cases hz : z ≤ C.tailLen
    · rw [acceptPathCount_eq_tail _ (by rw [htl]; exact hz), acceptPathCount_eq_tail C hz]
      simp only [complementCNF]
      by_cases hb : C.tailAccept ⟨z, by omega⟩ = true <;> simp [hb]
    · rw [acceptPathCount_eq_cycCount _ (by rw [htl]; omega), acceptPathCount_eq_cycCount C
        (by omega)]
      simp only [complementCNF]
      rw [hacc]
      omega
  · rw [chrobakState_card]
    simp only [complementCNF]
    rw [← hsize]
    rfl

/-- Nat floor product inequality `(x / b) * (y / c) ≤ (x * y) / (b * c)`. -/
theorem div_mul_div_le_div_mul (x y b c : ℕ) : (x / b) * (y / c) ≤ (x * y) / (b * c) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos hb hc)]
  calc x / b * (y / c) * (b * c) = (x / b * b) * (y / c * c) := by ring
    _ ≤ x * y := Nat.mul_le_mul (Nat.div_mul_le_self x b) (Nat.div_mul_le_self y c)

/-- `dMax n ^ 2 ≤ n ^ (Nat.log 2 n + 2)`: pairing the factors `h` and `L - h` of `dMax n`
(`L = Nat.log 2 n`) gives at most `n * n / 2 ^ L` per pair, and `n < 2 ^ (L + 1)`. -/
theorem dMax_sq_le (n : ℕ) : dMax n ^ 2 ≤ n ^ (Nat.log 2 n + 2) := by
  set L := Nat.log 2 n with hL
  have hrefl : dMax n = ∏ h ∈ Finset.range (L + 1), (n / 2 ^ (L - h)) := by
    unfold dMax
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun h hh => ?_
    simp at hh
    congr 2
  have hpair : dMax n ^ 2 ≤ (n * n / 2 ^ L) ^ (L + 1) := by
    calc dMax n ^ 2 = dMax n * dMax n := sq _
      _ = ∏ h ∈ Finset.range (L + 1), ((n / 2 ^ h) * (n / 2 ^ (L - h))) := by
          rw [Finset.prod_mul_distrib, ← hrefl]
          rfl
      _ ≤ ∏ _h ∈ Finset.range (L + 1), (n * n / 2 ^ L) := by
          apply Finset.prod_le_prod (fun h hh => ?_)
          simp at hh
          calc n / 2 ^ h * (n / 2 ^ (L - h)) ≤ n * n / (2 ^ h * 2 ^ (L - h)) :=
                div_mul_div_le_div_mul _ _ _ _
            _ = n * n / 2 ^ L := by rw [← pow_add]; congr 2; omega
      _ = (n * n / 2 ^ L) ^ (L + 1) := by rw [Finset.prod_const, Finset.card_range]
  have hn2 : n < 2 ^ (L + 1) := lt_two_pow_log_succ n
  have hkey : (n * n / 2 ^ L) ^ (L + 1) * 2 ^ (L * (L + 1)) ≤ n ^ (L + 2) * 2 ^ (L * (L + 1)) := by
    calc (n * n / 2 ^ L) ^ (L + 1) * 2 ^ (L * (L + 1))
        = (n * n / 2 ^ L * 2 ^ L) ^ (L + 1) := by rw [mul_pow, ← pow_mul, mul_comm L]
      _ ≤ (n * n) ^ (L + 1) := Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _
      _ = n ^ (L + 2) * n ^ L := by rw [← sq, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ n ^ (L + 2) * 2 ^ (L * (L + 1)) := by
          apply Nat.mul_le_mul_left
          calc n ^ L ≤ (2 ^ (L + 1)) ^ L := Nat.pow_le_pow_left hn2.le _
            _ = 2 ^ (L * (L + 1)) := by rw [← pow_mul, mul_comm]
  exact hpair.trans (Nat.le_of_mul_le_mul_right hkey (by positivity))

/-- `dMax n ≤ n ^ (Nat.log 2 n + 1)`, since each factor is at most `n`. -/
theorem dMax_le_pow (n : ℕ) : dMax n ≤ n ^ (Nat.log 2 n + 1) := by
  unfold dMax
  calc ∏ h ∈ Finset.range (Nat.log 2 n + 1), (n / 2 ^ h)
      ≤ ∏ _h ∈ Finset.range (Nat.log 2 n + 1), n :=
        Finset.prod_le_prod fun h _ => Nat.div_le_self _ _
    _ = n ^ (Nat.log 2 n + 1) := by rw [Finset.prod_const, Finset.card_range]

/-- `dMax 2 = 2`. -/
theorem dMax_two : dMax 2 = 2 := by decide

/-- **Theorem 3, quasipolynomial size bound (pure `ℕ`).** For every `n ≥ 2`,
`n ^ 2 + dMax n * (dMax n + 1) / 2 ≤ n ^ (Nat.log 2 n + 2)`. -/
theorem dMax_size_le {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 + dMax n * (dMax n + 1) / 2 ≤ n ^ (Nat.log 2 n + 2) := by
  set L := Nat.log 2 n with hL
  have hL1 : 1 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have hsq := dMax_sq_le n
  have hle := dMax_le_pow n
  rw [← hL] at hsq hle
  set P := dMax n with hP
  have hhalf : P * (P + 1) / 2 ≤ (P ^ 2 + P) / 2 := by
    apply Nat.div_le_div_right; nlinarith
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have hn2 : n = 2 := by omega
    subst hn2
    have hL' : L = 1 := by rw [hL]; decide
    have hP2 : P = 2 := dMax_two
    rw [hP2, hL']
    norm_num
  · -- `P + 2 n ^ 2 ≤ n ^ (L + 2)` because `P ≤ n ^ (L + 1)` and `n ≥ 3`, `L ≥ 1`.
    have hpow : n ^ (L + 2) = n * n ^ (L + 1) := by ring
    have hn2le : n ^ 2 ≤ n ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3pow : 3 * n ^ (L + 1) ≤ n ^ (L + 2) := by rw [hpow]; exact Nat.mul_le_mul_right _ h3
    have : P + 2 * n ^ 2 ≤ n ^ (L + 2) := by omega
    omega

/-- **Theorem 3, size corollary.** If the stem has at most `n ^ 2` states (`n ≥ 2`), the
complement automaton has at most `n ^ (Nat.log 2 n + 2)` states. -/
theorem theorem3_complement_card_le {C : ChrobakNormalFormXNFA} (hC : IsUFA C) {n : ℕ}
    (hn : 2 ≤ n) (hlen : ∀ c ∈ C.cycles, c.len ≤ n) (htail : C.tailLen + 1 ≤ n ^ 2) :
    Fintype.card (ChrobakState (complementCNF C n).tailLen (complementCNF C n).cycles) ≤
      n ^ (Nat.log 2 n + 2) := by
  rw [(theorem3_ufa_complement hC (by omega) hlen).2.2]
  have := dMax_size_le hn
  omega

/-! ## Section 6: Unambiguous intersection and union -/

/-- Product cycle of length `lcm |c| |e|` accepting exactly the offsets accepted by both. -/
def interCycle (c e : ChrobakCycle) : ChrobakCycle where
  len := Nat.lcm c.len e.len
  len_pos := Nat.lcm_pos c.len_pos e.len_pos
  accept r := cycAcc c r.val && cycAcc e r.val

/-- Acceptance of a product cycle. -/
theorem cycAcc_interCycle (c e : ChrobakCycle) (t : ℕ) :
    cycAcc (interCycle c e) t = (cycAcc c t && cycAcc e t) := by
  simp only [cycAcc, interCycle]
  have h1 : t % Nat.lcm c.len e.len % c.len = t % c.len :=
    Nat.mod_mod_of_dvd t (Nat.dvd_lcm_left _ _)
  have h2 : t % Nat.lcm c.len e.len % e.len = t % e.len :=
    Nat.mod_mod_of_dvd t (Nat.dvd_lcm_right _ _)
  simp only [h1, h2]

/-- Pairwise product system of two cycle systems. -/
def interCycles (cs es : List ChrobakCycle) : List ChrobakCycle :=
  cs.flatMap fun c => es.map (interCycle c)

/-- Mapping `interCycle c` over `es` counts `[c accepts t] * cycCount es t` paths. -/
theorem cycCount_map_interCycle (c : ChrobakCycle) (es : List ChrobakCycle) (t : ℕ) :
    cycCount (es.map (interCycle c)) t = (if cycAcc c t then 1 else 0) * cycCount es t := by
  induction es with
  | nil => simp
  | cons e es ihe =>
      simp only [List.map_cons, cycCount_cons, cycAcc_interCycle, ihe]
      cases cycAcc c t <;> cases cycAcc e t <;> simp

/-- The product system counts `cycCount cs t * cycCount es t` accepting paths. -/
theorem cycCount_interCycles (cs es : List ChrobakCycle) (t : ℕ) :
    cycCount (interCycles cs es) t = cycCount cs t * cycCount es t := by
  induction cs with
  | nil => simp [interCycles]
  | cons c cs ih =>
      simp only [interCycles, List.flatMap_cons] at ih ⊢
      rw [cycCount_append, cycCount_map_interCycle, ih, cycCount_cons]
      ring

/-- Mapping `interCycle c` over `es` gives at most `|c| * cycSize es` states. -/
theorem cycSize_map_interCycle_le (c : ChrobakCycle) (es : List ChrobakCycle) :
    cycSize (es.map (interCycle c)) ≤ c.len * cycSize es := by
  induction es with
  | nil => simp [cycSize]
  | cons e es ihe =>
      have hl : Nat.lcm c.len e.len ≤ c.len * e.len := by
        unfold Nat.lcm; exact Nat.div_le_self _ _
      have h1 : cycSize ((e :: es).map (interCycle c)) =
          Nat.lcm c.len e.len + cycSize (es.map (interCycle c)) := by
        simp [cycSize, interCycle]
      have h2 : cycSize (e :: es) = e.len + cycSize es := by simp [cycSize]
      rw [h1, h2, mul_add]
      omega

/-- `cycSize` is additive over concatenation. -/
theorem cycSize_append (cs es : List ChrobakCycle) :
    cycSize (cs ++ es) = cycSize cs + cycSize es := by
  simp [cycSize, List.map_append, List.sum_append]

/-- The product system has at most `cycSize cs * cycSize es` states. -/
theorem cycSize_interCycles_le (cs es : List ChrobakCycle) :
    cycSize (interCycles cs es) ≤ cycSize cs * cycSize es := by
  induction cs with
  | nil => simp [interCycles, cycSize]
  | cons c cs ih =>
      simp only [interCycles, List.flatMap_cons] at ih ⊢
      rw [cycSize_append]
      have hmap := cycSize_map_interCycle_le c es
      have hcons : cycSize (c :: cs) = c.len + cycSize cs := by simp [cycSize]
      rw [hcons, add_mul]
      omega

/-- The unambiguous union `cs₁ ⊎ (cs₂ ∩ compCycles cs₁ n)`. -/
def unionCycles (cs₁ cs₂ : List ChrobakCycle) (n : ℕ) : List ChrobakCycle :=
  cs₁ ++ interCycles cs₂ (compCycles cs₁ n)

/-- **UFA union.** For unambiguous cycle systems with `cs₁`'s cycle lengths at most `n ≥ 1`,
`unionCycles cs₁ cs₂ n` is unambiguous, accepts exactly `L₁ ∪ L₂`, and has at most
`|cs₁| + |cs₂| * dMax n * (dMax n + 1) / 2` states (the `n + n * c(n)` bound). -/
theorem ufa_union {cs₁ cs₂ : List ChrobakCycle} (hU₁ : CycUnambiguous cs₁)
    (hU₂ : CycUnambiguous cs₂) {n : ℕ} (hn : 1 ≤ n) (hlen : ∀ c ∈ cs₁, c.len ≤ n) :
    CycUnambiguous (unionCycles cs₁ cs₂ n) ∧
    (∀ t, 0 < cycCount (unionCycles cs₁ cs₂ n) t ↔ 0 < cycCount cs₁ t ∨ 0 < cycCount cs₂ t) ∧
    cycSize (unionCycles cs₁ cs₂ n) ≤ cycSize cs₁ + cycSize cs₂ * (dMax n * (dMax n + 1) / 2) := by
  obtain ⟨hUc, hacc, hsize⟩ := theorem3_cycle_complement hU₁ hn hlen
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · rw [unionCycles, cycCount_append, cycCount_interCycles]
    have h1 := hU₁ t
    have h2 := hU₂ t
    have h3 := hUc t
    have h4 := hacc t
    rcases Nat.eq_zero_or_pos (cycCount cs₁ t) with h0 | h0
    · nlinarith
    · have : cycCount (compCycles cs₁ n) t = 0 := by
        by_contra hne; have := h4.mp (Nat.pos_of_ne_zero hne); omega
      rw [this]; omega
  · rw [unionCycles, cycCount_append, cycCount_interCycles]
    have h4 := hacc t
    constructor
    · intro hpos
      by_cases h1 : 0 < cycCount cs₁ t
      · exact Or.inl h1
      · right
        by_contra h2
        have : cycCount cs₂ t = 0 := by omega
        rw [this] at hpos
        omega
    · rintro (h1 | h2)
      · omega
      · by_cases h1 : 0 < cycCount cs₁ t
        · omega
        · have : 0 < cycCount (compCycles cs₁ n) t := h4.mpr (by omega)
          have := Nat.mul_pos h2 this
          omega
  · have hcyc : cycSize (unionCycles cs₁ cs₂ n) =
        cycSize cs₁ + cycSize (interCycles cs₂ (compCycles cs₁ n)) := by
      simp [unionCycles, cycSize, List.map_append, List.sum_append]
    rw [hcyc, ← hsize]
    have := cycSize_interCycles_le cs₂ (compCycles cs₁ n)
    omega

end PNP.CzerwinskiDGHJSS23ComplementTheorem
