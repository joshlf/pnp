/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import PNP.Duris12HeadHierarchyAndClosureCore

/-!
# Partially Blind Automata: Reversal, the Language `L₂`, and the Power of the Endmarker
(Ďuriš 2012)

Sections 3.2 (end), 3.3 and 3.4 of Pavol Ďuriš, *"On Computational Power of Partially Blind
Automata"* (ECCC TR11-107; *J. Appl. Math. Stat. Inform.* 8(1), 2012,
`doi:10.2478/v10294-012-0003-5`).

* **Lemma 1, Lemma 2, Theorem 8** (`L1_inDPBFA`, `L1_reverse_not_inDPBFA`, `duris_theorem8`):
  `L₁ = { b 0ʲ 1ˡ # x | 1 ≤ j ≤ |x|, l ≥ 1, the j-th bit of x from the right is b }` is accepted
  by a deterministic partially blind two-head automaton, but its reversal is accepted by no
  deterministic partially blind multihead automaton. The fooling family is
  `{ y # 1ᵐ 0 b }` with distinguishing suffixes `# 1^{m-i} 0^{i+1} c`, so that the block of `1`s
  is never empty.
* **Theorem 9** (`L2_not_inNPBFA`, `L2_twoHead`, `duris_theorem9`): the language
  `L₂ = { x # w₁ # … # w_k | x = w_{i₁} … w_{i_r} for some i₁ < … < i_r }` is accepted by no
  nondeterministic partially blind multihead automaton, although an ordinary one-way two-head
  nondeterministic automaton (both heads reading) accepts it.
* **Lemmas 3 and 4, Theorem 10** (`L3_inDPBFA`, `L3_not_endmarkerFree`, `duris_theorem10`):
  `L₃ = { x # y | j = ⌈|x # y| / 5⌉ ≤ |x|, |y|, xⱼ = yⱼ }` is accepted by a deterministic partially
  blind four-head automaton with endmarker, but by no deterministic partially blind multihead
  automaton without endmarker.
-/

namespace PNP.Duris12NLAndEndmarkerSepTheorem

open PNP.Duris12PartiallyBlindModelCore
open PNP.Duris12HeadHierarchyAndClosureCore

/-! ## Section 1: The Language `L₁` (Lemma 1) -/

/-- The word `b 0ʲ 1ˡ #` over `Option Bool` (`none` is the separator `#`). -/
def l1Pre (b : Bool) (j l : ℕ) : List (Option Bool) :=
  some b :: (List.replicate j (some false) ++ (List.replicate l (some true) ++ [none]))

/-- The word `b 0ʲ 1ˡ # x`. -/
def l1Word (b : Bool) (j l : ℕ) (x : List Bool) : List (Option Bool) :=
  l1Pre b j l ++ x.map some

/-- The language `L₁ = { b 0ʲ 1ˡ # x | x ∈ {0,1}*, 1 ≤ j ≤ |x|, l ≥ 1, the (|x| - j + 1)-st bit
of x is b }`. -/
def L1 : Language (Option Bool) :=
  {w | ∃ (b : Bool) (j l : ℕ) (x : List Bool), 1 ≤ j ∧ j ≤ x.length ∧ 1 ≤ l ∧
    x[x.length - j]? = some b ∧ w = l1Word b j l x}

/-- Length of `b 0ʲ 1ˡ #`. -/
theorem length_l1Pre (b : Bool) (j l : ℕ) : (l1Pre b j l).length = j + l + 2 := by
  simp only [l1Pre, List.length_cons, List.length_append, List.length_replicate, List.length_nil]
  omega

/-- Length of `b 0ʲ 1ˡ # x`. -/
theorem length_l1Word (b : Bool) (j l : ℕ) (x : List Bool) :
    (l1Word b j l x).length = j + l + 2 + x.length := by
  rw [l1Word, List.length_append, length_l1Pre, List.length_map]

/-- First symbol of `b 0ʲ 1ˡ # x`. -/
theorem l1Word_zero (b : Bool) (j l : ℕ) (x : List Bool) :
    (l1Word b j l x)[0]? = some (some b) := rfl

/-- The `0`-block of `b 0ʲ 1ˡ # x`. -/
theorem l1Word_zeros (b : Bool) (j l : ℕ) (x : List Bool) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ j) :
    (l1Word b j l x)[t]? = some (some false) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [l1Word, l1Pre, List.cons_append, List.getElem?_cons_succ, List.append_assoc,
    List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate,
    ite_eq_left (by omega)]

/-- The `1`-block of `b 0ʲ 1ˡ # x`. -/
theorem l1Word_ones (b : Bool) (j l : ℕ) (x : List Bool) (t : ℕ) (h1 : j < t) (h2 : t ≤ j + l) :
    (l1Word b j l x)[t]? = some (some true) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [l1Word, l1Pre, List.cons_append, List.getElem?_cons_succ, List.append_assoc,
    List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    List.append_assoc,
    List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate,
    ite_eq_left (by omega)]

/-- The separator of `b 0ʲ 1ˡ # x`. -/
theorem l1Word_sep (b : Bool) (j l : ℕ) (x : List Bool) :
    (l1Word b j l x)[j + l + 1]? = some none := by
  rw [l1Word, l1Pre, List.cons_append, List.getElem?_cons_succ, List.append_assoc,
    List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    List.append_assoc,
    List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    show j + l - j - l = 0 by omega]
  rfl

/-- The `x`-part of `b 0ʲ 1ˡ # x`. -/
theorem l1Word_tail (b : Bool) (j l : ℕ) (x : List Bool) (t : ℕ) :
    (l1Word b j l x)[j + l + 2 + t]? = (x[t]?).map some := by
  rw [l1Word, List.getElem?_append_right (by rw [length_l1Pre]; omega), length_l1Pre,
    List.getElem?_map, show j + l + 2 + t - (j + l + 2) = t by omega]

/-- Index form of `L₁`: the positions of the first symbol, the `0`-block, the `1`-block, the
separator and the bit block, together with the bit comparison `w[|w| - j] = b`. -/
def L1Idx (w : List (Option Bool)) (b : Bool) (j l : ℕ) : Prop :=
  1 ≤ j ∧ 1 ≤ l ∧ 2 + 2 * j + l ≤ w.length ∧ w[0]? = some (some b) ∧
    (∀ t, 1 ≤ t → t ≤ j → w[t]? = some (some false)) ∧
    (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧
    w[j + l + 1]? = some none ∧
    (∀ t, j + l + 1 < t → t < w.length → ∃ a, w[t]? = some (some a)) ∧
    w[w.length - j]? = some (some b)

/-- Bits of a word over `Option Bool` from position `k` on, when all of them are bits. -/
theorem exists_bits_drop (w : List (Option Bool)) (k : ℕ)
    (h : ∀ t, k ≤ t → t < w.length → ∃ a, w[t]? = some (some a)) :
    ∃ x : List Bool, x.length = w.length - k ∧ ∀ t, w[k + t]? = (x[t]?).map some := by
  refine ⟨(w.drop k).map fun o => o.getD false, by simp, fun t => ?_⟩
  rw [List.getElem?_map, List.getElem?_drop]
  by_cases ht : k + t < w.length
  · obtain ⟨a, ha⟩ := h (k + t) (Nat.le_add_right _ _) ht
    rw [ha]
    rfl
  · rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt ht)]
    rfl

/-- `L₁` is described by its index form. -/
theorem mem_L1_iff (w : List (Option Bool)) : w ∈ L1 ↔ ∃ b j l, L1Idx w b j l := by
  constructor
  · rintro ⟨b, j, l, x, hj, hjx, hl, hbit, rfl⟩
    have hlen := length_l1Word b j l x
    refine ⟨b, j, l, hj, hl, by omega, l1Word_zero b j l x, l1Word_zeros b j l x,
      l1Word_ones b j l x, l1Word_sep b j l x, fun t ht1 ht2 => ?_, ?_⟩
    · have h := l1Word_tail b j l x (t - (j + l + 2))
      rw [show j + l + 2 + (t - (j + l + 2)) = t by omega] at h
      have hlt : t - (j + l + 2) < x.length := by omega
      rw [h, List.getElem?_eq_getElem hlt]
      exact ⟨_, rfl⟩
    · have h := l1Word_tail b j l x (x.length - j)
      rw [show j + l + 2 + (x.length - j) = (l1Word b j l x).length - j by omega] at h
      rw [h, hbit]
      rfl
  · rintro ⟨b, j, l, hj, hl, hlen, h0, hz, ho, hs, hbits, hcmp⟩
    obtain ⟨x, hxlen, hx⟩ := exists_bits_drop w (j + l + 2) (fun t ht1 ht2 => hbits t (by omega) ht2)
    have hcmp' := hx (w.length - j - (j + l + 2))
    rw [show j + l + 2 + (w.length - j - (j + l + 2)) = w.length - j by omega, hcmp] at hcmp'
    refine ⟨b, j, l, x, hj, by omega, hl, ?_, ?_⟩
    · rw [show x.length - j = w.length - j - (j + l + 2) by omega]
      cases hxt : x[w.length - j - (j + l + 2)]? with
      | none =>
        rw [hxt] at hcmp'
        exact absurd hcmp' (by simp)
      | some a =>
        rw [hxt] at hcmp'
        exact congrArg some (Option.some.inj (Option.some.inj hcmp')).symm
    · refine List.ext_getElem? fun t => ?_
      rcases Nat.lt_or_ge t (j + l + 2) with hlt | hge
      · rcases Nat.eq_zero_or_pos t with rfl | hpos
        · rw [h0, l1Word_zero]
        · rcases Nat.lt_or_ge j t with hjt | hjt
          · rcases Nat.lt_or_ge (j + l) t with hjlt | hjlt
            · have ht : t = j + l + 1 := by omega
              rw [ht, hs, l1Word_sep]
            · rw [ho t hjt hjlt, l1Word_ones b j l x t hjt hjlt]
          · rw [hz t hpos hjt, l1Word_zeros b j l x t hpos hjt]
      · have h1 := hx (t - (j + l + 2))
        have h2 := l1Word_tail b j l x (t - (j + l + 2))
        rw [show j + l + 2 + (t - (j + l + 2)) = t by omega] at h1 h2
        rw [h1, h2]

/-- Control states of the two-head automaton for `L₁`. -/
inductive L1State where
  -- Before reading the first symbol.
  | init
  -- In the `0`-block (bit `b` stored); `seen` records whether a `0` has been read.
  | zeroA (b : Bool) (seen : Bool)
  -- Half-way through a `0`: the blind head has made the first of its two moves.
  | zeroB (b : Bool)
  -- In the `1`-block and on `#`: both heads move in lockstep.
  | ones (b : Bool)
  -- In the bit block: lockstep until the blind head reaches the endmarker.
  | xs (b : Bool)
  -- The comparison succeeded: the read head sweeps to the endmarker.
  | fin
  deriving DecidableEq, Fintype

/-- **The automaton of Lemma 1.** After storing `b`, the blind head moves two cells for every `0`
of `0ʲ`; then both heads move in lockstep until the blind head reaches the endmarker, at which
moment the read head scans the `(|x| - j + 1)`-st bit of `x`, which is compared with `b`. -/
def l1Machine : DPBFA L1State Unit (Option Bool) where
  start := .init
  accept := {.fin}
  step := fun q s f =>
    match q, s, f () with
    | .init, some (some b), _ => some (.zeroA b false, true, fun _ => true)
    | .zeroA b _, some (some false), false => some (.zeroB b, false, fun _ => true)
    | .zeroA b true, some (some true), false => some (.ones b, true, fun _ => true)
    | .zeroB b, some (some false), false => some (.zeroA b true, true, fun _ => true)
    | .ones b, some (some true), false => some (.ones b, true, fun _ => true)
    | .ones b, some none, false => some (.xs b, true, fun _ => true)
    | .xs b, some (some _), false => some (.xs b, true, fun _ => true)
    | .xs b, some (some a), true => if a = b then some (.fin, true, fun _ => false) else none
    | .fin, some (some _), _ => some (.fin, true, fun _ => false)
    | _, _, _ => none

/-- Inversion of the transition function of `l1Machine`. -/
theorem l1_step_cases {q : L1State} {s : Option (Option Bool)} {f : Unit → Bool}
    {x : L1State × Bool × (Unit → Bool)} (h : l1Machine.step q s f = some x) :
    (∃ b, q = .init ∧ s = some (some b) ∧ x = (.zeroA b false, true, fun _ => true)) ∨
    (∃ b sn, q = .zeroA b sn ∧ s = some (some false) ∧ f () = false ∧
      x = (.zeroB b, false, fun _ => true)) ∨
    (∃ b, q = .zeroA b true ∧ s = some (some true) ∧ f () = false ∧
      x = (.ones b, true, fun _ => true)) ∨
    (∃ b, q = .zeroB b ∧ s = some (some false) ∧ f () = false ∧
      x = (.zeroA b true, true, fun _ => true)) ∨
    (∃ b, q = .ones b ∧ s = some (some true) ∧ f () = false ∧
      x = (.ones b, true, fun _ => true)) ∨
    (∃ b, q = .ones b ∧ s = some none ∧ f () = false ∧ x = (.xs b, true, fun _ => true)) ∨
    (∃ b a, q = .xs b ∧ s = some (some a) ∧ f () = false ∧ x = (.xs b, true, fun _ => true)) ∨
    (∃ b, q = .xs b ∧ s = some (some b) ∧ f () = true ∧ x = (.fin, true, fun _ => false)) ∨
    (∃ a, q = .fin ∧ s = some (some a) ∧ x = (.fin, true, fun _ => false)) := by
  unfold l1Machine at h
  dsimp only at h
  generalize f () = fl at h ⊢
  rcases q with _ | ⟨b, sn⟩ | b | b | b | _ <;> rcases s with _ | _ | a <;>
    cases fl <;> (try cases a) <;> (try cases sn) <;> (try cases b) <;> simp_all

/-- The first symbol is `b` and positions `1, …, j` carry `0`. -/
def L1Zeros (w : List (Option Bool)) (b : Bool) (j : ℕ) : Prop :=
  w[0]? = some (some b) ∧ ∀ t, 1 ≤ t → t ≤ j → w[t]? = some (some false)

/-- Extending the `0`-block by one cell. -/
theorem L1Zeros.succ {w : List (Option Bool)} {b : Bool} {j : ℕ} (h : L1Zeros w b j)
    (hs : w[j + 1]? = some (some false)) : L1Zeros w b (j + 1) :=
  ⟨h.1, fun t h1 h2 => by
    rcases Nat.lt_or_ge j t with hlt | hge
    · have ht : t = j + 1 := by omega
      rw [ht]
      exact hs
    · exact h.2 t h1 hge⟩

/-- Soundness invariant of `l1Machine`: the control state determines the shape of the prefix
read so far and the exact position of the blind head. -/
def L1Inv (w : List (Option Bool)) (c : Cfg L1State Unit) : Prop :=
  c.Within w.length ∧
  match c.state with
  | .init => c.read = 0 ∧ c.blind () = 0
  | .zeroA b sn => ∃ i, c.read = 1 + i ∧ c.blind () = 1 + 2 * i ∧ (sn = true → 1 ≤ i) ∧
      L1Zeros w b i
  | .zeroB b => ∃ i, c.read = 1 + i ∧ c.blind () = 2 + 2 * i ∧ L1Zeros w b i
  | .ones b => ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ c.read = 1 + j + l ∧ c.blind () = c.read + j ∧
      L1Zeros w b j ∧ (∀ t, j < t → t ≤ j + l → w[t]? = some (some true))
  | .xs b => ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ c.read ∧ c.blind () = c.read + j ∧
      L1Zeros w b j ∧ (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧
      w[j + l + 1]? = some none ∧
      (∀ t, j + l + 1 < t → t < c.read → ∃ a, w[t]? = some (some a))
  | .fin => ∃ b j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ c.read ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
      (∀ t, j + l + 1 < t → t < c.read → ∃ a, w[t]? = some (some a)) ∧
      2 + 2 * j + l ≤ w.length ∧ w[w.length - j]? = some (some b)

/-- The soundness invariant is preserved by every step. -/
theorem l1_inv_step {w : List (Option Bool)} {c c' : Cfg L1State Unit} (hc : L1Inv w c)
    (hs : l1Machine.toNPBFA.Step w c c') : L1Inv w c' := by
  refine ⟨hs.within hc.1, ?_⟩
  obtain ⟨q, p, bl⟩ := c
  obtain ⟨hwi, hq⟩ := hc
  have hbn : bl () ≤ w.length := hwi.2 ()
  obtain ⟨x, hx, rfl⟩ := l1Machine.step_elim hs
  rcases l1_step_cases hx with ⟨b, rfl, hsym, rfl⟩ | ⟨b, sn, rfl, hsym, hf, rfl⟩ |
    ⟨b, rfl, hsym, hf, rfl⟩ | ⟨b, rfl, hsym, hf, rfl⟩ | ⟨b, rfl, hsym, hf, rfl⟩ |
    ⟨b, rfl, hsym, hf, rfl⟩ | ⟨b, a, rfl, hsym, hf, rfl⟩ | ⟨b, rfl, hsym, hf, rfl⟩ |
    ⟨a, rfl, hsym, rfl⟩
  · -- init → zeroA
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    obtain ⟨hp0, hb0⟩ : p = 0 ∧ bl () = 0 := hq
    subst hp0
    show ∃ i, advance w.length 0 true = 1 + i ∧ advance w.length (bl ()) true = 1 + 2 * i ∧
      (false = true → 1 ≤ i) ∧ L1Zeros w b i
    refine ⟨0, ?_, ?_, fun h => absurd h (by simp), hsym, fun t h1 h2 => by omega⟩
    · rw [advance_true_lt hp]
    · rw [advance_true_lt (by omega), hb0]
  · -- zeroA → zeroB
    have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
    obtain ⟨i, hpi, hbi, -, hz⟩ :
        ∃ i, p = 1 + i ∧ bl () = 1 + 2 * i ∧ (sn = true → 1 ≤ i) ∧ L1Zeros w b i := hq
    show ∃ i, advance w.length p false = 1 + i ∧ advance w.length (bl ()) true = 2 + 2 * i ∧
      L1Zeros w b i
    refine ⟨i, ?_, ?_, hz⟩
    · rw [advance_false, hpi]
    · rw [advance_true_lt hlt]
      omega
  · -- zeroA → ones
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
    obtain ⟨i, hpi, hbi, hsn, hz⟩ :
        ∃ i, p = 1 + i ∧ bl () = 1 + 2 * i ∧ (true = true → 1 ≤ i) ∧ L1Zeros w b i := hq
    have hi : 1 ≤ i := hsn rfl
    show ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ advance w.length p true = 1 + j + l ∧
      advance w.length (bl ()) true = advance w.length p true + j ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true))
    rw [advance_true_lt hp, advance_true_lt hlt]
    refine ⟨i, 1, hi, le_rfl, by omega, by omega, hz, fun t h1 h2 => ?_⟩
    have ht : t = p := by omega
    rw [ht]
    exact hsym
  · -- zeroB → zeroA
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
    obtain ⟨i, hpi, hbi, hz⟩ : ∃ i, p = 1 + i ∧ bl () = 2 + 2 * i ∧ L1Zeros w b i := hq
    show ∃ i, advance w.length p true = 1 + i ∧ advance w.length (bl ()) true = 1 + 2 * i ∧
      (true = true → 1 ≤ i) ∧ L1Zeros w b i
    rw [advance_true_lt hp, advance_true_lt hlt]
    refine ⟨i + 1, by omega, by omega, fun _ => Nat.succ_pos i, hz.succ ?_⟩
    rw [show i + 1 = p by omega]
    exact hsym
  · -- ones → ones
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
    obtain ⟨j, l, hj, hl, hpj, hbj, hz, ho⟩ :
        ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ p = 1 + j + l ∧ bl () = p + j ∧ L1Zeros w b j ∧
          (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) := hq
    show ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ advance w.length p true = 1 + j + l ∧
      advance w.length (bl ()) true = advance w.length p true + j ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true))
    rw [advance_true_lt hp, advance_true_lt hlt]
    refine ⟨j, l + 1, hj, Nat.succ_pos l, by omega, by omega, hz, fun t h1 h2 => ?_⟩
    rcases Nat.lt_or_ge (j + l) t with h3 | h3
    · have ht : t = p := by omega
      rw [ht]
      exact hsym
    · exact ho t h1 h3
  · -- ones → xs
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
    obtain ⟨j, l, hj, hl, hpj, hbj, hz, ho⟩ :
        ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ p = 1 + j + l ∧ bl () = p + j ∧ L1Zeros w b j ∧
          (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) := hq
    show ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ advance w.length p true ∧
      advance w.length (bl ()) true = advance w.length p true + j ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
      (∀ t, j + l + 1 < t → t < advance w.length p true → ∃ a, w[t]? = some (some a))
    rw [advance_true_lt hp, advance_true_lt hlt]
    refine ⟨j, l, hj, hl, by omega, by omega, hz, ho, ?_, fun t h1 h2 => by omega⟩
    rw [show j + l + 1 = p by omega]
    exact hsym
  · -- xs → xs
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
    obtain ⟨j, l, hj, hl, hpj, hbj, hz, ho, hsep, hbits⟩ :
        ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ p ∧ bl () = p + j ∧ L1Zeros w b j ∧
          (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
          (∀ t, j + l + 1 < t → t < p → ∃ a, w[t]? = some (some a)) := hq
    show ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ advance w.length p true ∧
      advance w.length (bl ()) true = advance w.length p true + j ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
      (∀ t, j + l + 1 < t → t < advance w.length p true → ∃ a, w[t]? = some (some a))
    rw [advance_true_lt hp, advance_true_lt hlt]
    refine ⟨j, l, hj, hl, by omega, by omega, hz, ho, hsep, fun t h1 h2 => ?_⟩
    rcases Nat.lt_or_ge t p with h3 | h3
    · exact hbits t h1 h3
    · have ht : t = p := by omega
      rw [ht]
      exact ⟨a, hsym⟩
  · -- xs → fin
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    have hge : w.length ≤ bl () := of_decide_eq_true hf
    obtain ⟨j, l, hj, hl, hpj, hbj, hz, ho, hsep, hbits⟩ :
        ∃ j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ p ∧ bl () = p + j ∧ L1Zeros w b j ∧
          (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
          (∀ t, j + l + 1 < t → t < p → ∃ a, w[t]? = some (some a)) := hq
    show ∃ b j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ advance w.length p true ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
      (∀ t, j + l + 1 < t → t < advance w.length p true → ∃ a, w[t]? = some (some a)) ∧
      2 + 2 * j + l ≤ w.length ∧ w[w.length - j]? = some (some b)
    rw [advance_true_lt hp]
    refine ⟨b, j, l, hj, hl, by omega, hz, ho, hsep, fun t h1 h2 => ?_, by omega, ?_⟩
    · rcases Nat.lt_or_ge t p with h3 | h3
      · exact hbits t h1 h3
      · have ht : t = p := by omega
        rw [ht]
        exact ⟨b, hsym⟩
    · rw [show w.length - j = p by omega]
      exact hsym
  · -- fin → fin
    have hp : p < w.length := (List.getElem?_eq_some_iff.mp hsym).1
    obtain ⟨b, j, l, hj, hl, hpj, hz, ho, hsep, hbits, hlen, hcmp⟩ :
        ∃ b j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ p ∧ L1Zeros w b j ∧
          (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
          (∀ t, j + l + 1 < t → t < p → ∃ a, w[t]? = some (some a)) ∧
          2 + 2 * j + l ≤ w.length ∧ w[w.length - j]? = some (some b) := hq
    show ∃ b j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ advance w.length p true ∧ L1Zeros w b j ∧
      (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
      (∀ t, j + l + 1 < t → t < advance w.length p true → ∃ a, w[t]? = some (some a)) ∧
      2 + 2 * j + l ≤ w.length ∧ w[w.length - j]? = some (some b)
    rw [advance_true_lt hp]
    refine ⟨b, j, l, hj, hl, by omega, hz, ho, hsep, fun t h1 h2 => ?_, hlen, hcmp⟩
    rcases Nat.lt_or_ge t p with h3 | h3
    · exact hbits t h1 h3
    · have ht : t = p := by omega
      rw [ht]
      exact ⟨a, hsym⟩

/-- Soundness of `l1Machine`. -/
theorem l1_sound {w : List (Option Bool)} (h : l1Machine.toNPBFA.Accepts w) : w ∈ L1 := by
  rw [mem_L1_iff]
  have h0 : L1Inv w l1Machine.toNPBFA.init := ⟨NPBFA.init_within _ _, rfl, rfl⟩
  refine NPBFA.Accepts.of_invariant (L1Inv w) h0 (fun c c' => l1_inv_step) ?_ h
  rintro ⟨q, p, bl⟩ ⟨hwi, hq⟩ hf
  have hd : q = L1State.fin := hf.1
  subst hd
  have hpn : p = w.length := le_antisymm hwi.1 hf.2.1
  obtain ⟨b, j, l, hj, hl, hpj, hz, ho, hsep, hbits, hlen, hcmp⟩ :
      ∃ b j l, 1 ≤ j ∧ 1 ≤ l ∧ j + l + 2 ≤ p ∧ L1Zeros w b j ∧
        (∀ t, j < t → t ≤ j + l → w[t]? = some (some true)) ∧ w[j + l + 1]? = some none ∧
        (∀ t, j + l + 1 < t → t < p → ∃ a, w[t]? = some (some a)) ∧
        2 + 2 * j + l ≤ w.length ∧ w[w.length - j]? = some (some b) := hq
  rw [hpn] at hbits
  exact ⟨b, j, l, hj, hl, hlen, hz.1, hz.2, ho, hsep, hbits, hcmp⟩

/-- Progress invariant of `l1Machine` on a word with index form `(b, j, l)`. -/
def L1Run (w : List (Option Bool)) (b : Bool) (j l : ℕ) (c : Cfg L1State Unit) : Prop :=
  match c.state with
  | .init => c.read = 0 ∧ c.blind () = 0
  | .zeroA b' sn => b' = b ∧ ∃ i, i ≤ j ∧ c.read = 1 + i ∧ c.blind () = 1 + 2 * i ∧
      (1 ≤ i → sn = true)
  | .zeroB b' => b' = b ∧ ∃ i, i < j ∧ c.read = 1 + i ∧ c.blind () = 2 + 2 * i
  | .ones b' => b' = b ∧ j + 2 ≤ c.read ∧ c.read ≤ j + l + 1 ∧ c.blind () = c.read + j
  | .xs b' => b' = b ∧ j + l + 2 ≤ c.read ∧ c.read + j ≤ w.length ∧ c.blind () = c.read + j
  | .fin => w.length < c.read + j ∧ c.read ≤ w.length ∧ c.blind () = w.length

/-- Progress measure of `l1Machine`. -/
def l1Measure (w : List (Option Bool)) (c : Cfg L1State Unit) : ℕ :=
  2 * (w.length - c.read) +
    match c.state with
    | .zeroA _ _ => 1
    | _ => 0

/-- Completeness of `l1Machine`. -/
theorem l1_complete {w : List (Option Bool)} (h : w ∈ L1) : l1Machine.toNPBFA.Accepts w := by
  obtain ⟨b, j, l, hj, hl, hlen, h0, hz, ho, hsep, hbits, hcmp⟩ := (mem_L1_iff w).mp h
  have hinit : L1Run w b j l l1Machine.toNPBFA.init := ⟨rfl, rfl⟩
  refine NPBFA.accepts_of_progress _ w (L1Run w b j l) (l1Measure w) hinit ?_
  rintro ⟨q, p, bl⟩ hc
  cases q with
  | init =>
    obtain ⟨hp0, hb0⟩ : p = 0 ∧ bl () = 0 := hc
    subst hp0
    right
    refine ⟨_, l1Machine.step_mk h0 (x := (L1State.zeroA b false, true, fun _ => true)) rfl,
      ?_, ?_⟩
    · show b = b ∧ ∃ i, i ≤ j ∧ advance w.length 0 true = 1 + i ∧
        advance w.length (bl ()) true = 1 + 2 * i ∧ (1 ≤ i → false = true)
      rw [advance_true_lt (by omega), advance_true_lt (by omega), hb0]
      exact ⟨rfl, 0, Nat.zero_le _, rfl, rfl, fun h => absurd h (by omega)⟩
    · show 2 * (w.length - advance w.length 0 true) + 1 < 2 * (w.length - 0) + 0
      rw [advance_true_lt (by omega)]
      omega
  | zeroA b' sn =>
    obtain ⟨rfl, i, hij, hpi, hbi, hsn⟩ :
        b' = b ∧ ∃ i, i ≤ j ∧ p = 1 + i ∧ bl () = 1 + 2 * i ∧ (1 ≤ i → sn = true) := hc
    right
    have hbn : bl () < w.length := by omega
    have hpn : p < w.length := by omega
    have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · have hsym : w[p]? = some (some false) := hz p (by omega) (by omega)
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.zeroB b', false, fun _ => true)) (by
        show l1Machine.step (L1State.zeroA b' sn) (some (some false)) _ = _
        unfold l1Machine
        dsimp only
        rw [hf]), ?_, ?_⟩
      · show b' = b' ∧ ∃ i, i < j ∧ advance w.length p false = 1 + i ∧
          advance w.length (bl ()) true = 2 + 2 * i
        rw [advance_false, advance_true_lt hbn]
        exact ⟨rfl, i, hlt, hpi, by omega⟩
      · show 2 * (w.length - advance w.length p false) + 0 < 2 * (w.length - p) + 1
        rw [advance_false]
        omega
    · have hsn' : sn = true := hsn (by omega)
      subst hsn'
      have hsym : w[p]? = some (some true) := ho p (by omega) (by omega)
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.ones b', true, fun _ => true)) (by
        show l1Machine.step (L1State.zeroA b' true) (some (some true)) _ = _
        unfold l1Machine
        dsimp only
        rw [hf]), ?_, ?_⟩
      · show b' = b' ∧ j + 2 ≤ advance w.length p true ∧ advance w.length p true ≤ j + l + 1 ∧
          advance w.length (bl ()) true = advance w.length p true + j
        rw [advance_true_lt hpn, advance_true_lt hbn]
        exact ⟨rfl, by omega, by omega, by omega⟩
      · show 2 * (w.length - advance w.length p true) + 0 < 2 * (w.length - p) + 1
        rw [advance_true_lt hpn]
        omega
  | zeroB b' =>
    obtain ⟨rfl, i, hij, hpi, hbi⟩ : b' = b ∧ ∃ i, i < j ∧ p = 1 + i ∧ bl () = 2 + 2 * i := hc
    right
    have hbn : bl () < w.length := by omega
    have hpn : p < w.length := by omega
    have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
    have hsym : w[p]? = some (some false) := hz p (by omega) (by omega)
    refine ⟨_, l1Machine.step_mk hsym (x := (L1State.zeroA b' true, true, fun _ => true)) (by
      show l1Machine.step (L1State.zeroB b') (some (some false)) _ = _
      unfold l1Machine
      dsimp only
      rw [hf]), ?_, ?_⟩
    · show b' = b' ∧ ∃ i, i ≤ j ∧ advance w.length p true = 1 + i ∧
        advance w.length (bl ()) true = 1 + 2 * i ∧ (1 ≤ i → true = true)
      rw [advance_true_lt hpn, advance_true_lt hbn]
      exact ⟨rfl, i + 1, hij, by omega, by omega, fun _ => rfl⟩
    · show 2 * (w.length - advance w.length p true) + 1 < 2 * (w.length - p) + 0
      rw [advance_true_lt hpn]
      omega
  | ones b' =>
    obtain ⟨rfl, hp1, hp2, hbp⟩ : b' = b ∧ j + 2 ≤ p ∧ p ≤ j + l + 1 ∧ bl () = p + j := hc
    right
    have hbn : bl () < w.length := by omega
    have hpn : p < w.length := by omega
    have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
    rcases Nat.lt_or_eq_of_le hp2 with hlt | heq
    · have hsym : w[p]? = some (some true) := ho p (by omega) (by omega)
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.ones b', true, fun _ => true)) (by
        show l1Machine.step (L1State.ones b') (some (some true)) _ = _
        unfold l1Machine
        dsimp only
        rw [hf]), ?_, ?_⟩
      · show b' = b' ∧ j + 2 ≤ advance w.length p true ∧ advance w.length p true ≤ j + l + 1 ∧
          advance w.length (bl ()) true = advance w.length p true + j
        rw [advance_true_lt hpn, advance_true_lt hbn]
        exact ⟨rfl, by omega, by omega, by omega⟩
      · show 2 * (w.length - advance w.length p true) + 0 < 2 * (w.length - p) + 0
        rw [advance_true_lt hpn]
        omega
    · have hsym : w[p]? = some none := by
        rw [heq]
        exact hsep
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.xs b', true, fun _ => true)) (by
        show l1Machine.step (L1State.ones b') (some none) _ = _
        unfold l1Machine
        dsimp only
        rw [hf]), ?_, ?_⟩
      · show b' = b' ∧ j + l + 2 ≤ advance w.length p true ∧
          advance w.length p true + j ≤ w.length ∧
          advance w.length (bl ()) true = advance w.length p true + j
        rw [advance_true_lt hpn, advance_true_lt hbn]
        exact ⟨rfl, by omega, by omega, by omega⟩
      · show 2 * (w.length - advance w.length p true) + 0 < 2 * (w.length - p) + 0
        rw [advance_true_lt hpn]
        omega
  | xs b' =>
    obtain ⟨rfl, hp1, hp2, hbp⟩ :
        b' = b ∧ j + l + 2 ≤ p ∧ p + j ≤ w.length ∧ bl () = p + j := hc
    right
    have hpn : p < w.length := by omega
    by_cases hbn : bl () < w.length
    · have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
      obtain ⟨a, hsym⟩ := hbits p (by omega) hpn
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.xs b', true, fun _ => true)) (by
        show l1Machine.step (L1State.xs b') (some (some a)) _ = _
        unfold l1Machine
        dsimp only
        rw [hf]), ?_, ?_⟩
      · show b' = b' ∧ j + l + 2 ≤ advance w.length p true ∧
          advance w.length p true + j ≤ w.length ∧
          advance w.length (bl ()) true = advance w.length p true + j
        rw [advance_true_lt hpn, advance_true_lt hbn]
        exact ⟨rfl, by omega, by omega, by omega⟩
      · show 2 * (w.length - advance w.length p true) + 0 < 2 * (w.length - p) + 0
        rw [advance_true_lt hpn]
        omega
    · have hf : decide (w.length ≤ bl ()) = true := decide_eq_true (Nat.le_of_not_lt hbn)
      have hsym : w[p]? = some (some b') := by
        rw [show p = w.length - j by omega]
        exact hcmp
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.fin, true, fun _ => false)) (by
        show l1Machine.step (L1State.xs b') (some (some b')) _ = _
        unfold l1Machine
        dsimp only
        rw [hf]
        exact ite_eq_left rfl), ?_, ?_⟩
      · show w.length < advance w.length p true + j ∧ advance w.length p true ≤ w.length ∧
          advance w.length (bl ()) false = w.length
        rw [advance_true_lt hpn, advance_false]
        exact ⟨by omega, by omega, by omega⟩
      · show 2 * (w.length - advance w.length p true) + 0 < 2 * (w.length - p) + 0
        rw [advance_true_lt hpn]
        omega
  | fin =>
    obtain ⟨hp1, hp2, hbp⟩ : w.length < p + j ∧ p ≤ w.length ∧ bl () = w.length := hc
    by_cases hpn : p < w.length
    · right
      obtain ⟨a, hsym⟩ := hbits p (by omega) hpn
      refine ⟨_, l1Machine.step_mk hsym (x := (L1State.fin, true, fun _ => false)) (by
        show l1Machine.step L1State.fin (some (some a)) _ = _
        unfold l1Machine
        dsimp only), ?_, ?_⟩
      · show w.length < advance w.length p true + j ∧ advance w.length p true ≤ w.length ∧
          advance w.length (bl ()) false = w.length
        rw [advance_true_lt hpn, advance_false]
        exact ⟨by omega, by omega, hbp⟩
      · show 2 * (w.length - advance w.length p true) + 0 < 2 * (w.length - p) + 0
        rw [advance_true_lt hpn]
        omega
    · left
      exact ⟨rfl, Nat.le_of_not_lt hpn, fun _ => le_of_eq hbp.symm⟩

/-- **Lemma 1 (Ďuriš).** `L₁` is accepted by a deterministic partially blind two-head
automaton. -/
theorem L1_inDPBFA : InDPBFA 1 L1 := by
  have h := l1Machine.inDPBFA
  have hL : l1Machine.toNPBFA.language = L1 := by
    ext w
    exact ⟨l1_sound, l1_complete⟩
  rw [hL, Fintype.card_unit] at h
  exact h

/-! ## Section 2: The Reversal of `L₁` (Lemma 2 and Theorem 8) -/

/-- The distinguishing suffix `# 1^{m-i} 0^{i+1} c` (the reversal of `c 0^{i+1} 1^{m-i} #`). -/
def revSuffix (m i : ℕ) (c : Bool) : List (Option Bool) := (l1Pre c (i + 1) (m - i)).reverse

/-- Length of the distinguishing suffix. -/
theorem length_revSuffix {m i : ℕ} (hi : i < m) (c : Bool) : (revSuffix m i c).length = m + 3 := by
  rw [revSuffix, List.length_reverse, length_l1Pre]
  omega

/-- The word `y # 1^{m-i} 0^{i+1} c` reversed is `c 0^{i+1} 1^{m-i} # yᴿ`. -/
theorem reverse_revWord (m i : ℕ) (c : Bool) (y : Fin m → Bool) :
    ((List.ofFn y).map some ++ revSuffix m i c).reverse =
      l1Word c (i + 1) (m - i) (List.ofFn y).reverse := by
  rw [List.reverse_append, revSuffix, List.reverse_reverse, l1Word, List.map_reverse]

/-- `y # 1^{m-i} 0^{i+1} c` lies in the reversal of `L₁` iff `c` is the `i`-th bit of `y`. -/
theorem revWord_mem_iff (m i : ℕ) (hi : i < m) (c : Bool) (y : Fin m → Bool) :
    (List.ofFn y).map some ++ revSuffix m i c ∈ L1.reverse ↔ c = y ⟨i, hi⟩ := by
  have hrev : (List.ofFn y).reverse[m - (i + 1)]? = some (y ⟨i, hi⟩) := by
    have h1 : m - (i + 1) < (List.ofFn y).length := by
      rw [List.length_ofFn]
      omega
    rw [List.getElem?_reverse h1, List.length_ofFn, show m - 1 - (m - (i + 1)) = i by omega,
      List.getElem?_ofFn]
    exact dite_eq_left hi
  rw [Language.mem_reverse, reverse_revWord]
  constructor
  · intro hmem
    obtain ⟨b, j, l, hj, hl, hlen, h0, hz, ho, hsep, hbits, hcmp⟩ := (mem_L1_iff _).mp hmem
    have hb : b = c := by
      rw [l1Word_zero] at h0
      exact (Option.some.inj (Option.some.inj h0)).symm
    have hjeq : j = i + 1 := by
      rcases Nat.lt_trichotomy j (i + 1) with hlt | heq | hgt
      · have h1 := ho (j + 1) (by omega) (by omega)
        rw [l1Word_zeros c (i + 1) (m - i) _ (j + 1) (by omega) (by omega)] at h1
        exact absurd h1 (by simp)
      · exact heq
      · have h1 := hz (i + 2) (by omega) (by omega)
        rw [l1Word_ones c (i + 1) (m - i) _ (i + 2) (by omega) (by omega)] at h1
        exact absurd h1 (by simp)
    have hlenw := length_l1Word c (i + 1) (m - i) (List.ofFn y).reverse
    rw [List.length_reverse, List.length_ofFn] at hlenw
    have htail := l1Word_tail c (i + 1) (m - i) (List.ofFn y).reverse (m - (i + 1))
    rw [show i + 1 + (m - i) + 2 + (m - (i + 1)) =
      (l1Word c (i + 1) (m - i) (List.ofFn y).reverse).length - j by omega, hcmp, hrev] at htail
    rw [← hb]
    exact Option.some.inj (Option.some.inj htail)
  · rintro rfl
    refine ⟨y ⟨i, hi⟩, i + 1, m - i, (List.ofFn y).reverse, Nat.succ_pos i, ?_, by omega, ?_, rfl⟩
    · rw [List.length_reverse, List.length_ofFn]
      omega
    · rw [List.length_reverse, List.length_ofFn]
      exact hrev

/-- **Lemma 2 (Ďuriš).** The reversal of `L₁` is accepted by no deterministic partially blind
multihead automaton. -/
theorem L1_reverse_not_inDPBFA (b : ℕ) : ¬ InDPBFA b L1.reverse := by
  rintro ⟨Q, ι, _, _, B, hι, hdet, hL⟩
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (Fintype.card Q) 6 b
  have hacc : ∀ y : Fin (m + 1) → Bool,
      B.Accepts ((List.ofFn y).map some ++ revSuffix (m + 1) 0 (y 0)) := fun y => by
    rw [← NPBFA.mem_language, hL]
    exact (revWord_mem_iff (m + 1) 0 (Nat.succ_pos m) (y 0) y).mpr rfl
  have hcard : Fintype.card Q * (2 * (m + 1) + 3 + 1) ^ Fintype.card ι <
      Fintype.card (Fin (m + 1) → Bool) := by
    rw [hι]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    calc Fintype.card Q * (2 * (m + 1) + 3 + 1) ^ b
        ≤ Fintype.card Q * (6 * (m + 1)) ^ b :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < 2 ^ m := hm
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
  obtain ⟨y, y', hne, hiff⟩ := B.crossing_fooling_det hdet
    (fun y : Fin (m + 1) → Bool => (List.ofFn y).map some)
    (fun y => revSuffix (m + 1) 0 (y 0)) (m + 1) (2 * (m + 1) + 3)
    (fun y => by simp) (fun y => by rw [length_revSuffix (Nat.succ_pos m)]; omega) hacc hcard
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ y' i := by
    by_contra hcon
    exact hne (funext fun i => not_not.mp fun h => hcon ⟨i, h⟩)
  have h1 : B.Accepts ((List.ofFn y).map some ++ revSuffix (m + 1) i.val (y i)) := by
    rw [← NPBFA.mem_language, hL]
    exact (revWord_mem_iff (m + 1) i.val i.isLt (y i) y).mpr rfl
  have h2 := (hiff (revSuffix (m + 1) i.val (y i))
    (by rw [length_revSuffix i.isLt]; omega)).mp h1
  rw [← NPBFA.mem_language, hL] at h2
  exact hi ((revWord_mem_iff (m + 1) i.val i.isLt (y i) y').mp h2)

/-- **Theorem 8 (Ďuriš).** For `k ≥ 2` heads (`b ≥ 1` blind heads), `L(k-DPBFA)` is not closed
under reversal: `L₁` lies in the class but its reversal does not. -/
theorem duris_theorem8 (b : ℕ) (hb : 1 ≤ b) :
    InDPBFA b L1 ∧ ¬ InDPBFA b L1.reverse ∧
      ¬ (∀ L : Language (Option Bool), InDPBFA b L → InDPBFA b L.reverse) :=
  ⟨L1_inDPBFA.mono_le hb, L1_reverse_not_inDPBFA b, fun h =>
    L1_reverse_not_inDPBFA b (h L1 (L1_inDPBFA.mono_le hb))⟩

/-! ## Section 3: The Language `L₂` (Theorem 9) -/

/-- The block list `# w₁ # w₂ … # w_k` over `Option Bool`. -/
def l2Blocks (ws : List (List Bool)) : List (Option Bool) :=
  ws.flatMap fun w => none :: w.map some

/-- The word `x # w₁ # … # w_k`. -/
def l2Word (x : List Bool) (ws : List (List Bool)) : List (Option Bool) :=
  x.map some ++ l2Blocks ws

/-- The language `L₂ = { x # w₁ # … # w_k | x = w_{i₁} w_{i₂} … w_{i_r} for some
i₁ < i₂ < … < i_r }` (with `k ≥ 1`); the chosen subsequence is a sublist `sub` of the blocks. -/
def L2 : Language (Option Bool) :=
  {u | ∃ (x : List Bool) (ws sub : List (List Bool)), ws ≠ [] ∧ sub.Sublist ws ∧
    x = sub.flatten ∧ u = l2Word x ws}

/-- Unfolding the first block. -/
theorem l2Blocks_cons (w : List Bool) (ws : List (List Bool)) :
    l2Blocks (w :: ws) = none :: (w.map some ++ l2Blocks ws) := by
  simp [l2Blocks]

/-- A word starting with `#` starts a new block. -/
theorem l2Word_nil_cons (w : List Bool) (ws : List (List Bool)) :
    l2Word [] (w :: ws) = none :: l2Word w ws := by
  simp [l2Word, l2Blocks_cons]

/-- A word starting with a bit continues the current block. -/
theorem l2Word_cons (c : Bool) (x : List Bool) (ws : List (List Bool)) :
    l2Word (c :: x) ws = some c :: l2Word x ws := rfl

/-- A block list is empty or starts with `#`. -/
theorem l2Blocks_head (ws : List (List Bool)) :
    ∀ z, (l2Blocks ws).head? = some z → z = none := by
  intro z hz
  cases ws with
  | nil => exact absurd hz (by simp [l2Blocks])
  | cons w ws =>
    rw [l2Blocks_cons] at hz
    exact (Option.some.inj hz).symm

/-- Bit prefixes followed by `#`-led rests decompose uniquely. -/
theorem l2_bits_inj : ∀ (x x' : List Bool) (R R' : List (Option Bool)),
    (∀ z, R.head? = some z → z = none) → (∀ z, R'.head? = some z → z = none) →
    x.map some ++ R = x'.map some ++ R' → x = x' ∧ R = R'
  | [], [], _, _, _, _, h => ⟨rfl, h⟩
  | [], c :: x', R, R', hR, _, h => by
    have h1 : R.head? = some (some c) := by
      rw [show R = some c :: (x'.map some ++ R') from h]
      rfl
    exact absurd (hR _ h1) (by simp)
  | c :: x, [], R, R', _, hR', h => by
    have h1 : R'.head? = some (some c) := by
      rw [show R' = some c :: (x.map some ++ R) from h.symm]
      rfl
    exact absurd (hR' _ h1) (by simp)
  | c :: x, c' :: x', R, R', hR, hR', h => by
    have h' : some c :: (x.map some ++ R) = some c' :: (x'.map some ++ R') := h
    obtain ⟨h1, h2⟩ := List.cons.inj h'
    obtain ⟨hx, hRR⟩ := l2_bits_inj x x' R R' hR hR' h2
    exact ⟨by rw [Option.some.inj h1, hx], hRR⟩

/-- Block lists are uniquely readable. -/
theorem l2Blocks_inj : ∀ ws ws' : List (List Bool), l2Blocks ws = l2Blocks ws' → ws = ws'
  | [], [], _ => rfl
  | [], w :: ws', h => by
    rw [l2Blocks_cons] at h
    exact absurd h (by simp [l2Blocks])
  | w :: ws, [], h => by
    rw [l2Blocks_cons] at h
    exact absurd h (by simp [l2Blocks])
  | w :: ws, w' :: ws', h => by
    rw [l2Blocks_cons, l2Blocks_cons] at h
    obtain ⟨hw, hrest⟩ := l2_bits_inj w w' _ _ (l2Blocks_head ws) (l2Blocks_head ws')
      (List.cons.inj h).2
    rw [hw, l2Blocks_inj ws ws' hrest]

/-- The encoding `x # w₁ # … # w_k` is uniquely readable. -/
theorem l2Word_inj {x x' : List Bool} {ws ws' : List (List Bool)}
    (h : l2Word x ws = l2Word x' ws') : x = x' ∧ ws = ws' := by
  obtain ⟨hx, hb⟩ := l2_bits_inj x x' _ _ (l2Blocks_head ws) (l2Blocks_head ws') h
  exact ⟨hx, l2Blocks_inj ws ws' hb⟩

/-- Every word over `Option Bool` is of the form `x # w₁ # … # w_k` (with `k ≥ 0`). -/
theorem exists_l2Word : ∀ u : List (Option Bool), ∃ x ws, u = l2Word x ws
  | [] => ⟨[], [], rfl⟩
  | a :: u => by
    obtain ⟨x, ws, rfl⟩ := exists_l2Word u
    cases a with
    | none => exact ⟨[], x :: ws, (l2Word_nil_cons x ws).symm⟩
    | some c => exact ⟨c :: x, ws, rfl⟩

/-- Membership of an encoded word in `L₂`. -/
theorem l2Word_mem_iff (x : List Bool) (ws : List (List Bool)) :
    l2Word x ws ∈ L2 ↔ ws ≠ [] ∧ ∃ sub : List (List Bool), sub.Sublist ws ∧ x = sub.flatten := by
  constructor
  · rintro ⟨x', ws', sub, hne, hsub, hx, hu⟩
    obtain ⟨rfl, rfl⟩ := l2Word_inj hu
    exact ⟨hne, sub, hsub, hx⟩
  · rintro ⟨hne, sub, hsub, hx⟩
    exact ⟨x, ws, sub, hne, hsub, hx, rfl⟩

/-- `v # v'` lies in `L₂` only if `v` is empty or `v = v'`. -/
theorem l2_single_block {v v' : List Bool} (h : l2Word v [v'] ∈ L2) : v = [] ∨ v = v' := by
  obtain ⟨-, sub, hsub, hx⟩ := (l2Word_mem_iff v [v']).mp h
  cases hsub with
  | cons _ h' =>
    rw [List.sublist_nil.mp h'] at hx
    exact Or.inl hx
  | cons_cons _ h' =>
    rw [List.sublist_nil.mp h'] at hx
    exact Or.inr (by rw [hx]; simp)

/-- **Theorem 9 (Ďuriš), lower bound.** `L₂` is accepted by no nondeterministic partially blind
multihead automaton (crossing lemma on the words `v # v`). -/
theorem L2_not_inNPBFA (b : ℕ) : ¬ InNPBFA b L2 := by
  rintro ⟨Q, ι, _, _, B, hι, hL⟩
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (Fintype.card Q) 2 b
  have hword : ∀ v v' : Fin m → Bool, (List.ofFn v).map some ++ none :: (List.ofFn v').map some =
      l2Word (List.ofFn v) [List.ofFn v'] := fun v v' => by
    simp [l2Word, l2Blocks]
  have hacc : ∀ v : Fin m → Bool,
      B.Accepts ((List.ofFn v).map some ++ none :: (List.ofFn v).map some) := fun v => by
    rw [← NPBFA.mem_language, hL, hword]
    exact (l2Word_mem_iff _ _).mpr ⟨by simp, [List.ofFn v], List.Sublist.refl _, by simp⟩
  have hcard : Fintype.card Q * (2 * m + 1 + 1) ^ Fintype.card ι <
      Fintype.card (Fin m → Bool) := by
    rw [hι]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    exact hm
  obtain ⟨v, v', hne, hmix⟩ := B.crossing_fooling
    (fun v : Fin m → Bool => (List.ofFn v).map some)
    (fun v => none :: (List.ofFn v).map some) m (2 * m + 1) (fun v => by simp)
    (fun v => by simp; omega) hacc hcard
  rw [← NPBFA.mem_language, hL, hword] at hmix
  have hvv : List.ofFn v = List.ofFn v' := by
    rcases l2_single_block hmix with h0 | h1
    · have hm0 : m = 0 := by simpa using congrArg List.length h0
      subst hm0
      exact congrArg List.ofFn (funext fun i => i.elim0)
    · exact h1
  exact hne (List.ofFn_injective hvv)

/-- A one-way two-head nondeterministic finite automaton in which *both* heads read the input
(an ordinary `2`-NFA). The transition relation sees the state and the symbols under the two heads
(`none` for the endmarker) and returns a new state and a `0/1` move for each head. -/
structure TwoHeadNFA (Q α : Type) where
  -- Initial control state.
  start : Q
  -- Accepting control states.
  accept : Set Q
  -- Transition relation.
  step : Q → Option α → Option α → Set (Q × Bool × Bool)

namespace TwoHeadNFA

variable {Q α : Type}

/-- One step of a two-head automaton. A configuration `(q, s₁, s₂)` consists of the state and,
for each head, the suffix of the input to the right of the head (including the scanned cell): a
head scans the endmarker iff its suffix is empty, and moving right drops the first symbol. -/
def Step (M : TwoHeadNFA Q α) (c c' : Q × List α × List α) : Prop :=
  ∃ x ∈ M.step c.1 c.2.1.head? c.2.2.head?,
    c' = (x.1, (if x.2.1 = true then c.2.1.tail else c.2.1),
      (if x.2.2 = true then c.2.2.tail else c.2.2))

/-- Acceptance from a configuration: an accepting state with both heads on the endmarker is
reachable. -/
def Acc (M : TwoHeadNFA Q α) (c : Q × List α × List α) : Prop :=
  ∃ c', Relation.ReflTransGen M.Step c c' ∧ c'.1 ∈ M.accept ∧ c'.2.1 = [] ∧ c'.2.2 = []

/-- The language of a two-head automaton: both heads start on the first cell. -/
def language (M : TwoHeadNFA Q α) : Language α := {u | M.Acc (M.start, u, u)}

/-- One-step unfolding of acceptance. -/
theorem acc_iff (M : TwoHeadNFA Q α) (c : Q × List α × List α) :
    M.Acc c ↔ (c.1 ∈ M.accept ∧ c.2.1 = [] ∧ c.2.2 = []) ∨ ∃ c', M.Step c c' ∧ M.Acc c' := by
  constructor
  · rintro ⟨c', hr, hf⟩
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c₁, hs, hr'⟩
    · exact Or.inl hf
    · exact Or.inr ⟨c₁, hs, c', hr', hf⟩
  · rintro (hf | ⟨c₁, hs, c', hr, hf⟩)
    · exact ⟨c, .refl, hf⟩
    · exact ⟨c', Relation.ReflTransGen.head hs hr, hf⟩

end TwoHeadNFA

/-- Control states of the two-head automaton for `L₂`. -/
inductive L2State where
  -- Head 2 searches for the first `#`.
  | seek
  -- Head 2 skips the current block.
  | skip
  -- Head 2 matches the current block against the next symbols of `x` under head 1.
  | mat
  -- Head 2 is done; head 1 sweeps to the endmarker.
  | sweep
  deriving DecidableEq

instance : Fintype L2State where
  elems := {.seek, .skip, .mat, .sweep}
  complete := fun s => by cases s <;> simp

/-- **A two-head automaton for `L₂`.** Head 2 walks through the blocks `w₁, …, w_k`, guessing for
each block whether to skip it or to match it symbol by symbol against the unread part of `x` under
head 1; when head 2 reaches the endmarker, head 1 must scan the first `#`. -/
def l2NFA : TwoHeadNFA L2State (Option Bool) where
  start := .seek
  accept := {.sweep}
  step := fun q s₁ s₂ =>
    match q, s₂ with
    | .seek, some (some _) => {x | x = (.seek, false, true)}
    | .seek, some none => {x | x = (.skip, false, true) ∨ x = (.mat, false, true)}
    | .seek, none => ∅
    | .skip, some (some _) => {x | x = (.skip, false, true)}
    | .skip, some none => {x | x = (.skip, false, true) ∨ x = (.mat, false, true)}
    | .skip, none => {x | s₁ = some none ∧ x = (.sweep, true, false)}
    | .mat, some (some c) => {x | s₁ = some (some c) ∧ x = (.mat, true, true)}
    | .mat, some none => {x | x = (.skip, false, true) ∨ x = (.mat, false, true)}
    | .mat, none => {x | s₁ = some none ∧ x = (.sweep, true, false)}
    | .sweep, _ => {x | s₁ ≠ none ∧ x = (.sweep, true, false)}

/-- In the sweep state the automaton accepts whatever is left under head 1. -/
theorem l2_sweep_acc : ∀ s₁ : List (Option Bool), l2NFA.Acc (L2State.sweep, s₁, [])
  | [] => ⟨_, .refl, rfl, rfl, rfl⟩
  | a :: s₁ => by
    rw [TwoHeadNFA.acc_iff]
    exact Or.inr ⟨(L2State.sweep, s₁, []), ⟨(L2State.sweep, true, false), ⟨by simp, rfl⟩, rfl⟩,
      l2_sweep_acc s₁⟩

/-- At the end of the block list, the automaton accepts iff head 1 has consumed all of `x`
(shared final step of the `skip` and `mat` states). -/
theorem l2_end_acc (q : L2State) (hq : q = .skip ∨ q = .mat) (y : List Bool)
    (B : List (Option Bool)) (hB : B.head? = some none) :
    l2NFA.Acc (q, y.map some ++ B, []) ↔ y = [] := by
  rw [TwoHeadNFA.acc_iff]
  constructor
  · rintro (⟨hacc, -⟩ | ⟨c', ⟨x, hx, rfl⟩, -⟩)
    · rcases hq with rfl | rfl <;> exact absurd hacc (by simp [l2NFA])
    · cases y with
      | nil => rfl
      | cons c y =>
        rcases hq with rfl | rfl
        · have hx' : some (some c) = some none ∧ x = (L2State.sweep, true, false) := hx
          exact absurd hx'.1 (by simp)
        · have hx' : some (some c) = some none ∧ x = (L2State.sweep, true, false) := hx
          exact absurd hx'.1 (by simp)
  · rintro rfl
    refine Or.inr ⟨(L2State.sweep, B.tail, []), ⟨(L2State.sweep, true, false), ?_, rfl⟩,
      l2_sweep_acc _⟩
    rcases hq with rfl | rfl
    · exact ⟨hB, rfl⟩
    · exact ⟨hB, rfl⟩

/-- One matching or skipping step on a bit of the current block. -/
theorem l2_bit_step (B : List (Option Bool)) (hB : B.head? = some none)
    (ws : List (List Bool)) (c : Bool) (v y : List Bool)
    (ih : ∀ y : List Bool,
      (l2NFA.Acc (L2State.skip, y.map some ++ B, l2Word v ws) ↔
        ∃ sub : List (List Bool), sub.Sublist ws ∧ y = sub.flatten) ∧
      (l2NFA.Acc (L2State.mat, y.map some ++ B, l2Word v ws) ↔
        ∃ sub : List (List Bool), sub.Sublist ws ∧ y = v ++ sub.flatten)) :
    (l2NFA.Acc (L2State.skip, y.map some ++ B, l2Word (c :: v) ws) ↔
      ∃ sub : List (List Bool), sub.Sublist ws ∧ y = sub.flatten) ∧
    (l2NFA.Acc (L2State.mat, y.map some ++ B, l2Word (c :: v) ws) ↔
      ∃ sub : List (List Bool), sub.Sublist ws ∧ y = (c :: v) ++ sub.flatten) := by
  constructor
  · rw [l2Word_cons, TwoHeadNFA.acc_iff, ← (ih y).1]
    constructor
    · rintro (⟨-, -, hnil⟩ | ⟨c', ⟨z, hz, rfl⟩, hacc⟩)
      · exact absurd hnil (by simp)
      · have hz' : z = (L2State.skip, false, true) := hz
        rw [hz'] at hacc
        exact hacc
    · intro hacc
      exact Or.inr ⟨(L2State.skip, y.map some ++ B, l2Word v ws),
        ⟨(L2State.skip, false, true), rfl, rfl⟩, hacc⟩
  · rw [l2Word_cons, TwoHeadNFA.acc_iff]
    constructor
    · rintro (⟨-, -, hnil⟩ | ⟨c', ⟨z, hz, rfl⟩, hacc⟩)
      · exact absurd hnil (by simp)
      · cases y with
        | nil =>
          have hz' : B.head? = some (some c) ∧ z = (L2State.mat, true, true) := hz
          rw [hB] at hz'
          exact absurd hz'.1 (by simp)
        | cons c₁ y =>
          have hz' : some (some c₁) = some (some c) ∧ z = (L2State.mat, true, true) := hz
          obtain ⟨hc, rfl⟩ := hz'
          have hc' : c₁ = c := Option.some.inj (Option.some.inj hc)
          subst hc'
          obtain ⟨sub, hsub, hy⟩ := ((ih y).2).mp hacc
          exact ⟨sub, hsub, by rw [hy]; rfl⟩
    · rintro ⟨sub, hsub, hy⟩
      cases y with
      | nil => exact absurd hy (by simp)
      | cons c₁ y =>
        have hy' : c₁ :: y = c :: (v ++ sub.flatten) := hy
        obtain ⟨hc, hyv⟩ := List.cons.inj hy'
        subst hc
        exact Or.inr ⟨(L2State.mat, y.map some ++ B, l2Word v ws),
          ⟨(L2State.mat, true, true), ⟨rfl, rfl⟩, rfl⟩, ((ih y).2).mpr ⟨sub, hsub, hyv⟩⟩

/-- Characterization of acceptance from the `skip` and `mat` states: with `y` the unread part of
`x` under head 1 and `v # w₁' # … ` the unread part under head 2 (`v` the rest of the current
block), skipping succeeds iff `y` is a concatenation of a subsequence of the later blocks, and
matching succeeds iff `y` is `v` followed by such a concatenation. -/
theorem l2_skip_mat_acc (B : List (Option Bool)) (hB : B.head? = some none) :
    ∀ (ws : List (List Bool)) (v y : List Bool),
      (l2NFA.Acc (L2State.skip, y.map some ++ B, l2Word v ws) ↔
        ∃ sub : List (List Bool), sub.Sublist ws ∧ y = sub.flatten) ∧
      (l2NFA.Acc (L2State.mat, y.map some ++ B, l2Word v ws) ↔
        ∃ sub : List (List Bool), sub.Sublist ws ∧ y = v ++ sub.flatten) := by
  intro ws
  induction ws with
  | nil =>
    intro v
    induction v with
    | nil =>
      intro y
      have hw : l2Word [] [] = [] := rfl
      rw [hw, l2_end_acc _ (Or.inl rfl) y B hB, l2_end_acc _ (Or.inr rfl) y B hB]
      constructor
      · exact ⟨fun h => ⟨[], List.Sublist.refl _, h⟩, fun ⟨sub, hsub, hy⟩ => by
          rw [hy, List.sublist_nil.mp hsub]
          rfl⟩
      · exact ⟨fun h => ⟨[], List.Sublist.refl _, h⟩, fun ⟨sub, hsub, hy⟩ => by
          rw [hy, List.sublist_nil.mp hsub]
          rfl⟩
    | cons c v ihv =>
      intro y
      exact l2_bit_step B hB [] c v y ihv
  | cons w ws ihw =>
    intro v
    induction v with
    | nil =>
      intro y
      have hstep : ∀ q : L2State, q = .skip ∨ q = .mat →
          (l2NFA.Acc (q, y.map some ++ B, l2Word [] (w :: ws)) ↔
            ∃ sub : List (List Bool), sub.Sublist (w :: ws) ∧ y = sub.flatten) := by
        intro q hq
        rw [l2Word_nil_cons, TwoHeadNFA.acc_iff]
        constructor
        · rintro (⟨-, -, hnil⟩ | ⟨c', ⟨x, hx, rfl⟩, hacc⟩)
          · exact absurd hnil (by simp)
          · have hx' : x = (L2State.skip, false, true) ∨ x = (L2State.mat, false, true) := by
              rcases hq with rfl | rfl <;> exact hx
            rcases hx' with rfl | rfl
            · obtain ⟨sub, hsub, hy⟩ := ((ihw w y).1).mp hacc
              exact ⟨sub, List.Sublist.cons _ hsub, hy⟩
            · obtain ⟨sub, hsub, hy⟩ := ((ihw w y).2).mp hacc
              exact ⟨w :: sub, List.Sublist.cons_cons _ hsub, by rw [hy, List.flatten_cons]⟩
        · rintro ⟨sub, hsub, hy⟩
          right
          cases hsub with
          | cons _ h' =>
            refine ⟨(L2State.skip, y.map some ++ B, l2Word w ws),
              ⟨(L2State.skip, false, true), ?_, rfl⟩, ((ihw w y).1).mpr ⟨sub, h', hy⟩⟩
            rcases hq with rfl | rfl <;> exact Or.inl rfl
          | cons_cons _ h' =>
            rename_i sub'
            refine ⟨(L2State.mat, y.map some ++ B, l2Word w ws),
              ⟨(L2State.mat, false, true), ?_, rfl⟩,
              ((ihw w y).2).mpr ⟨sub', h', by rw [hy, List.flatten_cons]⟩⟩
            rcases hq with rfl | rfl <;> exact Or.inr rfl
      refine ⟨hstep _ (Or.inl rfl), ?_⟩
      rw [hstep _ (Or.inr rfl)]
      simp
    | cons c v ihv =>
      intro y
      exact l2_bit_step B hB (w :: ws) c v y ihv

/-- **Exact language of the two-head automaton `l2NFA`.** -/
theorem l2NFA_language : l2NFA.language = L2 := by
  ext u
  obtain ⟨x, ws, rfl⟩ := exists_l2Word u
  rw [l2Word_mem_iff]
  show l2NFA.Acc (L2State.seek, l2Word x ws, l2Word x ws) ↔ _
  -- generalize the part of `x` still to be passed by head 2
  have key : ∀ v : List Bool,
      l2NFA.Acc (L2State.seek, l2Word x ws, l2Word v ws) ↔
        ws ≠ [] ∧ ∃ sub : List (List Bool), sub.Sublist ws ∧ x = sub.flatten := by
    intro v
    induction v with
    | nil =>
      cases ws with
      | nil =>
        rw [TwoHeadNFA.acc_iff]
        constructor
        · rintro (⟨hacc, -⟩ | ⟨c', ⟨z, hz, rfl⟩, -⟩)
          · exact absurd hacc (by simp [l2NFA])
          · exact False.elim hz
        · rintro ⟨hne, -⟩
          exact absurd rfl hne
      | cons w ws =>
        have hB : (l2Blocks (w :: ws)).head? = some none := by rw [l2Blocks_cons]; rfl
        have hsm := l2_skip_mat_acc (l2Blocks (w :: ws)) hB ws w x
        rw [l2Word_nil_cons, TwoHeadNFA.acc_iff]
        constructor
        · rintro (⟨-, -, hnil⟩ | ⟨c', ⟨z, hz, rfl⟩, hacc⟩)
          · exact absurd hnil (by simp)
          · have hz' : z = (L2State.skip, false, true) ∨ z = (L2State.mat, false, true) := hz
            rcases hz' with rfl | rfl
            · obtain ⟨sub, hsub, hy⟩ := hsm.1.mp hacc
              exact ⟨by simp, sub, List.Sublist.cons _ hsub, hy⟩
            · obtain ⟨sub, hsub, hy⟩ := hsm.2.mp hacc
              exact ⟨by simp, w :: sub, List.Sublist.cons_cons _ hsub, by
                rw [hy, List.flatten_cons]⟩
        · rintro ⟨-, sub, hsub, hy⟩
          right
          cases hsub with
          | cons _ h' =>
            exact ⟨(L2State.skip, l2Word x (w :: ws), l2Word w ws),
              ⟨(L2State.skip, false, true), Or.inl rfl, rfl⟩, hsm.1.mpr ⟨sub, h', hy⟩⟩
          | cons_cons _ h' =>
            rename_i sub'
            exact ⟨(L2State.mat, l2Word x (w :: ws), l2Word w ws),
              ⟨(L2State.mat, false, true), Or.inr rfl, rfl⟩,
              hsm.2.mpr ⟨sub', h', by rw [hy, List.flatten_cons]⟩⟩
    | cons c v ih =>
      rw [l2Word_cons, TwoHeadNFA.acc_iff, ← ih]
      constructor
      · rintro (⟨-, -, hnil⟩ | ⟨c', ⟨z, hz, rfl⟩, hacc⟩)
        · exact absurd hnil (by simp)
        · have hz' : z = (L2State.seek, false, true) := hz
          rw [hz'] at hacc
          exact hacc
      · intro hacc
        exact Or.inr ⟨(L2State.seek, l2Word x ws, l2Word v ws),
          ⟨(L2State.seek, false, true), rfl, rfl⟩, hacc⟩
  exact key x

/-- **Theorem 9 (Ďuriš), with an unconditional upper bound.** The language `L₂` is accepted by an
ordinary one-way two-head nondeterministic finite automaton, but by no nondeterministic partially
blind multihead automaton, whatever the number of heads. -/
theorem duris_theorem9 :
    (∃ M : TwoHeadNFA L2State (Option Bool), M.language = L2) ∧ ∀ b, ¬ InNPBFA b L2 :=
  ⟨⟨l2NFA, l2NFA_language⟩, L2_not_inNPBFA⟩

/-! ## Section 4: The Language `L₃` (Lemma 3) -/

/-- The language `L₃ = { x # y | x, y ∈ {0,1}*, j = ⌈|x # y| / 5⌉, |x| ≥ j, |y| ≥ j, the j-th bit
of x is the j-th bit of y }`. -/
def L3 : Language (Option Bool) :=
  {w | ∃ x y : List Bool, w = x.map some ++ none :: y.map some ∧
    (w.length + 4) / 5 ≤ x.length ∧ (w.length + 4) / 5 ≤ y.length ∧
    x[(w.length + 4) / 5 - 1]? = y[(w.length + 4) / 5 - 1]?}

/-- Left part of `x # y`. -/
theorem l3Word_left (x y : List Bool) (t : ℕ) (ht : t < x.length) :
    (x.map some ++ none :: y.map some)[t]? = (x[t]?).map some := by
  rw [List.getElem?_append_left (by rw [List.length_map]; exact ht), List.getElem?_map]

/-- Separator of `x # y`. -/
theorem l3Word_sep (x y : List Bool) :
    (x.map some ++ none :: y.map some)[x.length]? = some none := by
  rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]
  rfl

/-- Right part of `x # y`. -/
theorem l3Word_right (x y : List Bool) (t : ℕ) :
    (x.map some ++ none :: y.map some)[x.length + 1 + t]? = (y[t]?).map some := by
  rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
    show x.length + 1 + t - x.length = t + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_map]

/-- Length of `x # y`. -/
theorem length_l3Word (x y : List Bool) :
    (x.map some ++ none :: y.map some).length = x.length + 1 + y.length := by
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

/-- Index form of `L₃` with the separator at position `k`. -/
def L3Idx (w : List (Option Bool)) (k : ℕ) : Prop :=
  w[k]? = some none ∧ (∀ t, t < w.length → t ≠ k → ∃ a, w[t]? = some (some a)) ∧
    (w.length + 4) / 5 ≤ k ∧ k + (w.length + 4) / 5 < w.length ∧
    w[(w.length + 4) / 5 - 1]? = w[k + (w.length + 4) / 5]?

/-- Bits of a word over `Option Bool` before position `k`, when all of them are bits. -/
theorem exists_bits_take (w : List (Option Bool)) (k : ℕ) (hk : k ≤ w.length)
    (h : ∀ t, t < k → ∃ a, w[t]? = some (some a)) :
    ∃ x : List Bool, x.length = k ∧ ∀ t, t < k → w[t]? = (x[t]?).map some := by
  refine ⟨(w.take k).map fun o => o.getD false, by simp [hk], fun t ht => ?_⟩
  obtain ⟨a, ha⟩ := h t ht
  rw [List.getElem?_map, List.getElem?_take, ite_eq_left ht, ha]
  rfl

/-- `L₃` is described by its index form. -/
theorem mem_L3_iff (w : List (Option Bool)) : w ∈ L3 ↔ ∃ k, L3Idx w k := by
  constructor
  · rintro ⟨x, y, rfl, hjx, hjy, hbit⟩
    have hlen := length_l3Word x y
    refine ⟨x.length, l3Word_sep x y, fun t ht hne => ?_, hjx, by omega, ?_⟩
    · rcases Nat.lt_or_ge t x.length with hlt | hge
      · rw [l3Word_left x y t hlt, List.getElem?_eq_getElem hlt]
        exact ⟨_, rfl⟩
      · have h := l3Word_right x y (t - x.length - 1)
        rw [show x.length + 1 + (t - x.length - 1) = t by omega] at h
        have hlt : t - x.length - 1 < y.length := by omega
        rw [h, List.getElem?_eq_getElem hlt]
        exact ⟨_, rfl⟩
    · have h1 := l3Word_left x y (((x.map some ++ none :: y.map some).length + 4) / 5 - 1)
        (by omega)
      have h2 := l3Word_right x y (((x.map some ++ none :: y.map some).length + 4) / 5 - 1)
      rw [show x.length + 1 + (((x.map some ++ none :: y.map some).length + 4) / 5 - 1) =
        x.length + ((x.map some ++ none :: y.map some).length + 4) / 5 by omega] at h2
      rw [h1, h2, hbit]
  · rintro ⟨k, hsep, hbits, hjk, hkj, hcmp⟩
    have hkn : k < w.length := by omega
    obtain ⟨x, hxlen, hx⟩ := exists_bits_take w k (by omega)
      (fun t ht => hbits t (by omega) (by omega))
    obtain ⟨y, hylen, hy⟩ := exists_bits_drop w (k + 1)
      (fun t ht1 ht2 => hbits t ht2 (by omega))
    have hw : w = x.map some ++ none :: y.map some := by
      refine List.ext_getElem? fun t => ?_
      rcases Nat.lt_trichotomy t k with hlt | heq | hgt
      · rw [hx t hlt, l3Word_left x y t (by omega)]
      · rw [heq, hsep, ← hxlen, l3Word_sep]
      · have h1 := hy (t - (k + 1))
        have h2 := l3Word_right x y (t - (k + 1))
        rw [show k + 1 + (t - (k + 1)) = t by omega] at h1
        rw [show x.length + 1 + (t - (k + 1)) = t by omega] at h2
        rw [h1, h2]
    refine ⟨x, y, hw, by omega, by omega, ?_⟩
    have h1 := hx ((w.length + 4) / 5 - 1) (by omega)
    have h2 := hy ((w.length + 4) / 5 - 1)
    rw [show k + 1 + ((w.length + 4) / 5 - 1) = k + (w.length + 4) / 5 by omega] at h2
    rw [h1, h2] at hcmp
    exact Option.map_injective (Option.some_injective _) hcmp

/-- Control states of the four-head automaton for `L₃`. -/
inductive L3State where
  -- Phase 1: the first blind head runs five times faster than the read head; `r` counts its
  -- moves at the current cell.
  | p1 (r : Fin 6)
  -- Phase 2: the bit `c = x_j` is stored; blind heads 2 and 3 run to the endmarker together.
  | p2 (c : Bool)
  -- Phase 3: the read head runs to the cell after `#`.
  | p3 (c : Bool)
  -- Phase 4: the read head and blind head 3 run together until blind head 3 hits the endmarker.
  | p4 (c : Bool)
  -- Phase 5: the comparison succeeded; the read head sweeps to the endmarker.
  | p5
  deriving DecidableEq, Fintype

/-- Moves of the three blind heads. -/
def mv3 (a b c : Bool) : Fin 3 → Bool := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

/-- **The automaton of Lemma 3.** Blind head 1 finds `j = ⌈n/5⌉` (it reaches the endmarker while
the read head scans the `j`-th bit of `x`, which is stored); meanwhile blind head 2 follows the
read head and blind head 3 waits, so their distance is `j - 1`. Running blind heads 2 and 3
together to the endmarker leaves blind head 3 at distance `j - 1` from it; after the read head has
passed `#`, it runs together with blind head 3, so it scans the `j`-th bit of `y` exactly when
blind head 3 reaches the endmarker. -/
def l3Machine : DPBFA L3State (Fin 3) (Option Bool) where
  start := .p1 0
  accept := {.p5}
  step := fun q s f =>
    match q, s with
    | .p1 r, some (some a) =>
        if f 0 = true then some (.p2 a, false, mv3 false false false)
        else if r.val < 5 then some (.p1 (r + 1), false, mv3 true false false)
        else some (.p1 0, true, mv3 false true false)
    | .p2 c, some _ =>
        if f 1 = true then some (.p3 c, false, mv3 false false false)
        else some (.p2 c, false, mv3 false true true)
    | .p3 c, some (some _) => some (.p3 c, true, mv3 false false false)
    | .p3 c, some none => some (.p4 c, true, mv3 false false false)
    | .p4 c, some (some a) =>
        if f 2 = true then (if a = c then some (.p5, true, mv3 false false false) else none)
        else some (.p4 c, true, mv3 false false true)
    | .p5, some (some _) => some (.p5, true, mv3 false false false)
    | _, _ => none

/-- All positions `lo ≤ t < hi` of `w` carry bits. -/
def BitsOn (w : List (Option Bool)) (lo hi : ℕ) : Prop :=
  ∀ t, lo ≤ t → t < hi → ∃ a, w[t]? = some (some a)

/-- Extending a bit range by one cell. -/
theorem BitsOn.succ {w : List (Option Bool)} {lo hi : ℕ} (h : BitsOn w lo hi) {a : Bool}
    (hs : w[hi]? = some (some a)) : BitsOn w lo (hi + 1) := by
  intro t h1 h2
  rcases Nat.lt_or_ge t hi with hlt | hge
  · exact h t h1 hlt
  · have ht : t = hi := by omega
    rw [ht]
    exact ⟨a, hs⟩

/-- The successor of a phase-1 counter `r < 5`. -/
theorem fin6_succ_val (r : Fin 6) (h : r.val < 5) : (r + 1).val = r.val + 1 := by
  rcases r with ⟨r, hr⟩
  have h' : r < 5 := h
  interval_cases r <;> rfl

/-- Soundness invariant of `l3Machine`. -/
def L3Inv (w : List (Option Bool)) (c : Cfg L3State (Fin 3)) : Prop :=
  c.Within w.length ∧
  match c.state with
  | .p1 r => c.blind 0 = 5 * c.read + r.val ∧ c.blind 1 = c.read ∧ c.blind 2 = 0 ∧
      BitsOn w 0 c.read ∧ (r.val = 0 → c.read ≠ 0 → 5 * c.read < w.length)
  | .p2 a => 5 * c.read < w.length ∧ w.length ≤ 5 * c.read + 5 ∧ BitsOn w 0 c.read ∧
      w[c.read]? = some (some a) ∧ c.blind 0 = w.length ∧ c.blind 1 = c.blind 2 + c.read
  | .p3 a => ∃ j, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j - 1 ≤ c.read ∧
      BitsOn w 0 c.read ∧ w[j - 1]? = some (some a) ∧ c.blind 0 = w.length ∧
      c.blind 1 = w.length ∧ c.blind 2 + (j - 1) = w.length
  | .p4 a => ∃ j k, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧ k < c.read ∧
      BitsOn w 0 k ∧ w[k]? = some none ∧ BitsOn w (k + 1) c.read ∧
      w[j - 1]? = some (some a) ∧ c.blind 0 = w.length ∧ c.blind 1 = w.length ∧
      c.blind 2 + (j - 1) + (k + 1) = w.length + c.read
  | .p5 => ∃ j k, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧
      k + j < c.read ∧ BitsOn w 0 k ∧ w[k]? = some none ∧ BitsOn w (k + 1) c.read ∧
      w[j - 1]? = w[k + j]?

/-- The soundness invariant is preserved by every step. -/
theorem l3_inv_step {w : List (Option Bool)} {c c' : Cfg L3State (Fin 3)} (hc : L3Inv w c)
    (hs : l3Machine.toNPBFA.Step w c c') : L3Inv w c' := by
  refine ⟨hs.within hc.1, ?_⟩
  obtain ⟨q, p, bl⟩ := c
  obtain ⟨hwi, hq⟩ := hc
  have hb0 : bl 0 ≤ w.length := hwi.2 0
  have hb1 : bl 1 ≤ w.length := hwi.2 1
  have hb2 : bl 2 ≤ w.length := hwi.2 2
  obtain ⟨x, hx, rfl⟩ := l3Machine.step_elim hs
  cases q with
  | p1 r =>
    obtain ⟨h0, h1, h2, hbits, hr0⟩ : bl 0 = 5 * p + r.val ∧ bl 1 = p ∧ bl 2 = 0 ∧
        BitsOn w 0 p ∧ (r.val = 0 → p ≠ 0 → 5 * p < w.length) := hq
    rcases hw : w[p]? with _ | _ | a
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      have hp : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
      have hx' : (if decide (w.length ≤ bl 0) = true then
          some (L3State.p2 a, false, mv3 false false false)
        else if r.val < 5 then some (L3State.p1 (r + 1), false, mv3 true false false)
        else some (L3State.p1 0, true, mv3 false true false)) = some x := hx
      by_cases hf : decide (w.length ≤ bl 0) = true
      · rw [ite_eq_left hf] at hx'
        obtain rfl := Option.some.inj hx'
        have hge : w.length ≤ bl 0 := of_decide_eq_true hf
        have hrpos : 0 < r.val := by
          by_contra hr
          have hr' : r.val = 0 := by omega
          rcases Nat.eq_zero_or_pos p with hp0 | hp0
          · omega
          · have := hr0 hr' (by omega)
            omega
        have hr5 := r.isLt
        show 5 * advance w.length p false < w.length ∧
          w.length ≤ 5 * advance w.length p false + 5 ∧ BitsOn w 0 (advance w.length p false) ∧
          w[advance w.length p false]? = some (some a) ∧
          advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = advance w.length (bl 2) false + advance w.length p false
        simp only [advance_false]
        exact ⟨by omega, by omega, hbits, hw, by omega, by omega⟩
      · rw [ite_eq_right hf] at hx'
        have hlt : bl 0 < w.length := Nat.lt_of_not_le fun h => hf (decide_eq_true h)
        by_cases hr : r.val < 5
        · rw [ite_eq_left hr] at hx'
          obtain rfl := Option.some.inj hx'
          have hrs := fin6_succ_val r hr
          show advance w.length (bl 0) true = 5 * advance w.length p false + (r + 1).val ∧
            advance w.length (bl 1) false = advance w.length p false ∧
            advance w.length (bl 2) false = 0 ∧ BitsOn w 0 (advance w.length p false) ∧
            ((r + 1).val = 0 → advance w.length p false ≠ 0 →
              5 * advance w.length p false < w.length)
          simp only [advance_false]
          rw [advance_true_lt hlt, hrs]
          exact ⟨by omega, h1, h2, hbits, fun h => absurd h (by omega)⟩
        · rw [ite_eq_right hr] at hx'
          obtain rfl := Option.some.inj hx'
          have hr5 := r.isLt
          have hb1lt : bl 1 < w.length := by omega
          show advance w.length (bl 0) false = 5 * advance w.length p true + (0 : Fin 6).val ∧
            advance w.length (bl 1) true = advance w.length p true ∧
            advance w.length (bl 2) false = 0 ∧ BitsOn w 0 (advance w.length p true) ∧
            ((0 : Fin 6).val = 0 → advance w.length p true ≠ 0 →
              5 * advance w.length p true < w.length)
          simp only [advance_false]
          rw [advance_true_lt hp, advance_true_lt hb1lt]
          exact ⟨by show bl 0 = 5 * (p + 1) + 0; omega, by omega, h2, hbits.succ hw,
            fun _ _ => by omega⟩
  | p2 a =>
    obtain ⟨hlo, hhi, hbits, hsym, h0, h12⟩ : 5 * p < w.length ∧ w.length ≤ 5 * p + 5 ∧
        BitsOn w 0 p ∧ w[p]? = some (some a) ∧ bl 0 = w.length ∧ bl 1 = bl 2 + p := hq
    rw [hsym] at hx
    have hx' : (if decide (w.length ≤ bl 1) = true then
        some (L3State.p3 a, false, mv3 false false false)
      else some (L3State.p2 a, false, mv3 false true true)) = some x := hx
    by_cases hf : decide (w.length ≤ bl 1) = true
    · rw [ite_eq_left hf] at hx'
      obtain rfl := Option.some.inj hx'
      have hge : w.length ≤ bl 1 := of_decide_eq_true hf
      show ∃ j, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧
        j - 1 ≤ advance w.length p false ∧ BitsOn w 0 (advance w.length p false) ∧
        w[j - 1]? = some (some a) ∧ advance w.length (bl 0) false = w.length ∧
        advance w.length (bl 1) false = w.length ∧
        advance w.length (bl 2) false + (j - 1) = w.length
      simp only [advance_false]
      exact ⟨p + 1, by omega, by omega, by omega, by omega, hbits, hsym, h0, by omega, by omega⟩
    · rw [ite_eq_right hf] at hx'
      obtain rfl := Option.some.inj hx'
      have hlt : bl 1 < w.length := Nat.lt_of_not_le fun h => hf (decide_eq_true h)
      have hlt2 : bl 2 < w.length := by omega
      show 5 * advance w.length p false < w.length ∧
        w.length ≤ 5 * advance w.length p false + 5 ∧ BitsOn w 0 (advance w.length p false) ∧
        w[advance w.length p false]? = some (some a) ∧
        advance w.length (bl 0) false = w.length ∧
        advance w.length (bl 1) true = advance w.length (bl 2) true + advance w.length p false
      simp only [advance_false]
      rw [advance_true_lt hlt, advance_true_lt hlt2]
      exact ⟨hlo, hhi, hbits, hsym, h0, by omega⟩
  | p3 a =>
    obtain ⟨j, hj, hlo, hhi, hjp, hbits, hsym, h0, h1, h2⟩ : ∃ j, 1 ≤ j ∧
        5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j - 1 ≤ p ∧ BitsOn w 0 p ∧
        w[j - 1]? = some (some a) ∧ bl 0 = w.length ∧ bl 1 = w.length ∧
        bl 2 + (j - 1) = w.length := hq
    rcases hw : w[p]? with _ | _ | a'
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      have hp : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain rfl := Option.some.inj
        (show some (L3State.p4 a, true, mv3 false false false) = some x from hx)
      have hjp' : j - 1 ≠ p := by
        intro heq
        rw [heq, hw] at hsym
        exact absurd hsym (by simp)
      show ∃ j k, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧
        k < advance w.length p true ∧ BitsOn w 0 k ∧ w[k]? = some none ∧
        BitsOn w (k + 1) (advance w.length p true) ∧ w[j - 1]? = some (some a) ∧
        advance w.length (bl 0) false = w.length ∧ advance w.length (bl 1) false = w.length ∧
        advance w.length (bl 2) false + (j - 1) + (k + 1) = w.length + advance w.length p true
      simp only [advance_false]
      rw [advance_true_lt hp]
      exact ⟨j, p, hj, hlo, hhi, by omega, by omega, hbits, hw, fun t h1 h2 => by omega, hsym,
        h0, h1, by omega⟩
    · rw [hw] at hx
      have hp : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain rfl := Option.some.inj
        (show some (L3State.p3 a, true, mv3 false false false) = some x from hx)
      show ∃ j, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧
        j - 1 ≤ advance w.length p true ∧ BitsOn w 0 (advance w.length p true) ∧
        w[j - 1]? = some (some a) ∧ advance w.length (bl 0) false = w.length ∧
        advance w.length (bl 1) false = w.length ∧
        advance w.length (bl 2) false + (j - 1) = w.length
      simp only [advance_false]
      rw [advance_true_lt hp]
      exact ⟨j, hj, hlo, hhi, by omega, hbits.succ hw, hsym, h0, h1, h2⟩
  | p4 a =>
    obtain ⟨j, k, hj, hlo, hhi, hjk, hkp, hbx, hsep, hby, hsym, h0, h1, h2⟩ : ∃ j k, 1 ≤ j ∧
        5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧ k < p ∧ BitsOn w 0 k ∧
        w[k]? = some none ∧ BitsOn w (k + 1) p ∧ w[j - 1]? = some (some a) ∧
        bl 0 = w.length ∧ bl 1 = w.length ∧ bl 2 + (j - 1) + (k + 1) = w.length + p := hq
    rcases hw : w[p]? with _ | _ | a'
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      have hp : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
      have hx' : (if decide (w.length ≤ bl 2) = true then
          (if a' = a then some (L3State.p5, true, mv3 false false false) else none)
        else some (L3State.p4 a, true, mv3 false false true)) = some x := hx
      by_cases hf : decide (w.length ≤ bl 2) = true
      · rw [ite_eq_left hf] at hx'
        have hge : w.length ≤ bl 2 := of_decide_eq_true hf
        by_cases haa : a' = a
        · rw [ite_eq_left haa] at hx'
          obtain rfl := Option.some.inj hx'
          subst haa
          show ∃ j k, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧
            k + j < advance w.length p true ∧ BitsOn w 0 k ∧ w[k]? = some none ∧
            BitsOn w (k + 1) (advance w.length p true) ∧ w[j - 1]? = w[k + j]?
          rw [advance_true_lt hp]
          refine ⟨j, k, hj, hlo, hhi, hjk, by omega, hbx, hsep, hby.succ hw, ?_⟩
          rw [hsym, show k + j = p by omega, hw]
        · rw [ite_eq_right haa] at hx'
          exact absurd hx' (by simp)
      · rw [ite_eq_right hf] at hx'
        obtain rfl := Option.some.inj hx'
        have hlt : bl 2 < w.length := Nat.lt_of_not_le fun h => hf (decide_eq_true h)
        show ∃ j k, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧
          k < advance w.length p true ∧ BitsOn w 0 k ∧ w[k]? = some none ∧
          BitsOn w (k + 1) (advance w.length p true) ∧ w[j - 1]? = some (some a) ∧
          advance w.length (bl 0) false = w.length ∧ advance w.length (bl 1) false = w.length ∧
          advance w.length (bl 2) true + (j - 1) + (k + 1) = w.length + advance w.length p true
        simp only [advance_false]
        rw [advance_true_lt hp, advance_true_lt hlt]
        exact ⟨j, k, hj, hlo, hhi, hjk, by omega, hbx, hsep, hby.succ hw, hsym, h0, h1, by omega⟩
  | p5 =>
    obtain ⟨j, k, hj, hlo, hhi, hjk, hkp, hbx, hsep, hby, hcmp⟩ : ∃ j k, 1 ≤ j ∧
        5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧ k + j < p ∧ BitsOn w 0 k ∧
        w[k]? = some none ∧ BitsOn w (k + 1) p ∧ w[j - 1]? = w[k + j]? := hq
    rcases hw : w[p]? with _ | _ | a'
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      exact absurd (show (none : Option (L3State × Bool × (Fin 3 → Bool))) = some x from hx)
        (by simp)
    · rw [hw] at hx
      have hp : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain rfl := Option.some.inj
        (show some (L3State.p5, true, mv3 false false false) = some x from hx)
      show ∃ j k, 1 ≤ j ∧ 5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧
        k + j < advance w.length p true ∧ BitsOn w 0 k ∧ w[k]? = some none ∧
        BitsOn w (k + 1) (advance w.length p true) ∧ w[j - 1]? = w[k + j]?
      rw [advance_true_lt hp]
      exact ⟨j, k, hj, hlo, hhi, hjk, by omega, hbx, hsep, hby.succ hw, hcmp⟩

/-- Soundness of `l3Machine`. -/
theorem l3_sound {w : List (Option Bool)} (h : l3Machine.toNPBFA.Accepts w) : w ∈ L3 := by
  rw [mem_L3_iff]
  have h0 : L3Inv w l3Machine.toNPBFA.init :=
    ⟨NPBFA.init_within _ _, rfl, rfl, rfl, fun t _ ht => absurd ht (Nat.not_lt_zero t),
      fun _ h => absurd rfl h⟩
  refine NPBFA.Accepts.of_invariant (L3Inv w) h0 (fun c c' => l3_inv_step) ?_ h
  rintro ⟨q, p, bl⟩ ⟨hwi, hq⟩ hf
  have hd : q = L3State.p5 := hf.1
  subst hd
  have hpn : p = w.length := le_antisymm hwi.1 hf.2.1
  obtain ⟨j, k, hj, hlo, hhi, hjk, hkp, hbx, hsep, hby, hcmp⟩ : ∃ j k, 1 ≤ j ∧
      5 * (j - 1) < w.length ∧ w.length ≤ 5 * j ∧ j ≤ k ∧ k + j < p ∧ BitsOn w 0 k ∧
      w[k]? = some none ∧ BitsOn w (k + 1) p ∧ w[j - 1]? = w[k + j]? := hq
  have hjeq : (w.length + 4) / 5 = j := by omega
  refine ⟨k, hsep, fun t ht hne => ?_, by omega, by omega, ?_⟩
  · rcases Nat.lt_or_ge t k with hlt | hge
    · exact hbx t (Nat.zero_le t) hlt
    · exact hby t (by omega) (by omega)
  · rw [hjeq]
    exact hcmp

/-- Progress invariant of `l3Machine` on a word with index form `k`. -/
def L3Run (w : List (Option Bool)) (k : ℕ) (c : Cfg L3State (Fin 3)) : Prop :=
  match c.state with
  | .p1 r => 5 * c.read + r.val ≤ w.length ∧ 5 * c.read < w.length ∧
      c.blind 0 = 5 * c.read + r.val ∧ c.blind 1 = c.read ∧ c.blind 2 = 0
  | .p2 a => c.read + 1 = (w.length + 4) / 5 ∧ w[c.read]? = some (some a) ∧
      c.blind 0 = w.length ∧ c.blind 1 = c.blind 2 + c.read ∧ c.blind 1 ≤ w.length
  | .p3 a => (w.length + 4) / 5 ≤ c.read + 1 ∧ c.read ≤ k ∧
      w[(w.length + 4) / 5 - 1]? = some (some a) ∧ c.blind 0 = w.length ∧
      c.blind 1 = w.length ∧ c.blind 2 + ((w.length + 4) / 5 - 1) = w.length
  | .p4 a => k + 1 ≤ c.read ∧ c.read ≤ k + (w.length + 4) / 5 ∧
      w[(w.length + 4) / 5 - 1]? = some (some a) ∧ c.blind 0 = w.length ∧
      c.blind 1 = w.length ∧
      c.blind 2 + ((w.length + 4) / 5 - 1) + (k + 1) = w.length + c.read
  | .p5 => k + (w.length + 4) / 5 < c.read ∧ c.read ≤ w.length ∧ c.blind 0 = w.length ∧
      c.blind 1 = w.length ∧ c.blind 2 = w.length

/-- Progress measure of `l3Machine`. -/
def l3Measure (w : List (Option Bool)) (c : Cfg L3State (Fin 3)) : ℕ :=
  8 * (w.length - c.read) + (w.length - c.blind 1) +
    match c.state with
    | .p1 r => 7 - r.val
    | .p2 _ => 1
    | _ => 0

/-- Completeness of `l3Machine`. -/
theorem l3_complete {w : List (Option Bool)} (h : w ∈ L3) : l3Machine.toNPBFA.Accepts w := by
  obtain ⟨k, hsep, hbits, hjk, hkj, hcmp⟩ := (mem_L3_iff w).mp h
  have hinit : L3Run w k l3Machine.toNPBFA.init :=
    ⟨Nat.zero_le _, by show 5 * 0 < w.length; omega, rfl, rfl, rfl⟩
  refine NPBFA.accepts_of_progress _ w (L3Run w k) (l3Measure w) hinit ?_
  rintro ⟨q, p, bl⟩ hc
  cases q with
  | p1 r =>
    obtain ⟨hle, hlt, h0, h1, h2⟩ : 5 * p + r.val ≤ w.length ∧ 5 * p < w.length ∧
        bl 0 = 5 * p + r.val ∧ bl 1 = p ∧ bl 2 = 0 := hc
    right
    have hpn : p < w.length := by omega
    obtain ⟨a, hsym⟩ := hbits p hpn (by omega)
    have hr5 := r.isLt
    by_cases hf : w.length ≤ bl 0
    · refine ⟨_, l3Machine.step_mk hsym (x := (L3State.p2 a, false, mv3 false false false)) (by
        show (if decide (w.length ≤ bl 0) = true then _ else _) = _
        rw [ite_eq_left (decide_eq_true hf)]), ?_, ?_⟩
      · show advance w.length p false + 1 = (w.length + 4) / 5 ∧
          w[advance w.length p false]? = some (some a) ∧
          advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = advance w.length (bl 2) false + advance w.length p false ∧
          advance w.length (bl 1) false ≤ w.length
        simp only [advance_false]
        exact ⟨by omega, hsym, by omega, by omega, by omega⟩
      · show 8 * (w.length - advance w.length p false) +
          (w.length - advance w.length (bl 1) false) + 1 <
          8 * (w.length - p) + (w.length - bl 1) + (7 - r.val)
        simp only [advance_false]
        omega
    · have hlt0 : bl 0 < w.length := by omega
      have hf' : ¬ decide (w.length ≤ bl 0) = true := fun h => hf (of_decide_eq_true h)
      by_cases hr : r.val < 5
      · have hrs := fin6_succ_val r hr
        refine ⟨_, l3Machine.step_mk hsym
          (x := (L3State.p1 (r + 1), false, mv3 true false false)) (by
            show (if decide (w.length ≤ bl 0) = true then _
              else if r.val < 5 then _ else _) = _
            rw [ite_eq_right hf', ite_eq_left hr]), ?_, ?_⟩
        · show 5 * advance w.length p false + (r + 1).val ≤ w.length ∧
            5 * advance w.length p false < w.length ∧
            advance w.length (bl 0) true = 5 * advance w.length p false + (r + 1).val ∧
            advance w.length (bl 1) false = advance w.length p false ∧
            advance w.length (bl 2) false = 0
          simp only [advance_false]
          rw [advance_true_lt hlt0, hrs]
          exact ⟨by omega, hlt, by omega, h1, h2⟩
        · show 8 * (w.length - advance w.length p false) +
            (w.length - advance w.length (bl 1) false) + (7 - (r + 1).val) <
            8 * (w.length - p) + (w.length - bl 1) + (7 - r.val)
          simp only [advance_false]
          rw [hrs]
          omega
      · have hb1 : bl 1 < w.length := by omega
        have h0' : (0 : Fin 6).val = 0 := rfl
        refine ⟨_, l3Machine.step_mk hsym (x := (L3State.p1 0, true, mv3 false true false)) (by
          show (if decide (w.length ≤ bl 0) = true then _
            else if r.val < 5 then _ else _) = _
          rw [ite_eq_right hf', ite_eq_right hr]), ?_, ?_⟩
        · show 5 * advance w.length p true + (0 : Fin 6).val ≤ w.length ∧
            5 * advance w.length p true < w.length ∧
            advance w.length (bl 0) false = 5 * advance w.length p true + (0 : Fin 6).val ∧
            advance w.length (bl 1) true = advance w.length p true ∧
            advance w.length (bl 2) false = 0
          simp only [advance_false]
          rw [advance_true_lt hpn, advance_true_lt hb1, h0']
          exact ⟨by omega, by omega, by omega, by omega, h2⟩
        · show 8 * (w.length - advance w.length p true) +
            (w.length - advance w.length (bl 1) true) + (7 - (0 : Fin 6).val) <
            8 * (w.length - p) + (w.length - bl 1) + (7 - r.val)
          rw [advance_true_lt hpn, advance_true_lt hb1, h0']
          omega
  | p2 a =>
    obtain ⟨hpj, hsym, h0, h12, hb1⟩ : p + 1 = (w.length + 4) / 5 ∧ w[p]? = some (some a) ∧
        bl 0 = w.length ∧ bl 1 = bl 2 + p ∧ bl 1 ≤ w.length := hc
    right
    by_cases hf : w.length ≤ bl 1
    · refine ⟨_, l3Machine.step_mk hsym (x := (L3State.p3 a, false, mv3 false false false)) (by
        show (if decide (w.length ≤ bl 1) = true then _ else _) = _
        rw [ite_eq_left (decide_eq_true hf)]), ?_, ?_⟩
      · show (w.length + 4) / 5 ≤ advance w.length p false + 1 ∧ advance w.length p false ≤ k ∧
          w[(w.length + 4) / 5 - 1]? = some (some a) ∧ advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = w.length ∧
          advance w.length (bl 2) false + ((w.length + 4) / 5 - 1) = w.length
        simp only [advance_false]
        refine ⟨by omega, by omega, ?_, h0, by omega, by omega⟩
        rw [show (w.length + 4) / 5 - 1 = p by omega]
        exact hsym
      · show 8 * (w.length - advance w.length p false) +
          (w.length - advance w.length (bl 1) false) + 0 <
          8 * (w.length - p) + (w.length - bl 1) + 1
        simp only [advance_false]
        omega
    · have hlt1 : bl 1 < w.length := by omega
      have hlt2 : bl 2 < w.length := by omega
      refine ⟨_, l3Machine.step_mk hsym (x := (L3State.p2 a, false, mv3 false true true)) (by
        show (if decide (w.length ≤ bl 1) = true then _ else _) = _
        rw [ite_eq_right fun h => hf (of_decide_eq_true h)]), ?_, ?_⟩
      · show advance w.length p false + 1 = (w.length + 4) / 5 ∧
          w[advance w.length p false]? = some (some a) ∧
          advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) true = advance w.length (bl 2) true + advance w.length p false ∧
          advance w.length (bl 1) true ≤ w.length
        simp only [advance_false]
        rw [advance_true_lt hlt1, advance_true_lt hlt2]
        exact ⟨hpj, hsym, h0, by omega, by omega⟩
      · show 8 * (w.length - advance w.length p false) +
          (w.length - advance w.length (bl 1) true) + 1 <
          8 * (w.length - p) + (w.length - bl 1) + 1
        simp only [advance_false]
        rw [advance_true_lt hlt1]
        omega
  | p3 a =>
    obtain ⟨hjp, hpk, hsym, h0, h1, h2⟩ : (w.length + 4) / 5 ≤ p + 1 ∧ p ≤ k ∧
        w[(w.length + 4) / 5 - 1]? = some (some a) ∧ bl 0 = w.length ∧ bl 1 = w.length ∧
        bl 2 + ((w.length + 4) / 5 - 1) = w.length := hc
    right
    have hpn : p < w.length := by omega
    rcases Nat.lt_or_eq_of_le hpk with hlt | heq
    · obtain ⟨a', hs⟩ := hbits p hpn (by omega)
      refine ⟨_, l3Machine.step_mk hs (x := (L3State.p3 a, true, mv3 false false false)) rfl,
        ?_, ?_⟩
      · show (w.length + 4) / 5 ≤ advance w.length p true + 1 ∧ advance w.length p true ≤ k ∧
          w[(w.length + 4) / 5 - 1]? = some (some a) ∧ advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = w.length ∧
          advance w.length (bl 2) false + ((w.length + 4) / 5 - 1) = w.length
        simp only [advance_false]
        rw [advance_true_lt hpn]
        exact ⟨by omega, by omega, hsym, h0, h1, h2⟩
      · show 8 * (w.length - advance w.length p true) +
          (w.length - advance w.length (bl 1) false) + 0 <
          8 * (w.length - p) + (w.length - bl 1) + 0
        simp only [advance_false]
        rw [advance_true_lt hpn]
        omega
    · have hs : w[p]? = some none := by
        rw [heq]
        exact hsep
      refine ⟨_, l3Machine.step_mk hs (x := (L3State.p4 a, true, mv3 false false false)) rfl,
        ?_, ?_⟩
      · show k + 1 ≤ advance w.length p true ∧
          advance w.length p true ≤ k + (w.length + 4) / 5 ∧
          w[(w.length + 4) / 5 - 1]? = some (some a) ∧ advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = w.length ∧
          advance w.length (bl 2) false + ((w.length + 4) / 5 - 1) + (k + 1) =
            w.length + advance w.length p true
        simp only [advance_false]
        rw [advance_true_lt hpn]
        exact ⟨by omega, by omega, hsym, h0, h1, by omega⟩
      · show 8 * (w.length - advance w.length p true) +
          (w.length - advance w.length (bl 1) false) + 0 <
          8 * (w.length - p) + (w.length - bl 1) + 0
        simp only [advance_false]
        rw [advance_true_lt hpn]
        omega
  | p4 a =>
    obtain ⟨hkp, hpk, hsym, h0, h1, h2⟩ : k + 1 ≤ p ∧ p ≤ k + (w.length + 4) / 5 ∧
        w[(w.length + 4) / 5 - 1]? = some (some a) ∧ bl 0 = w.length ∧ bl 1 = w.length ∧
        bl 2 + ((w.length + 4) / 5 - 1) + (k + 1) = w.length + p := hc
    right
    by_cases hf : w.length ≤ bl 2
    · have hpe : p = k + (w.length + 4) / 5 := by omega
      have hpn : p < w.length := by omega
      have hs : w[p]? = some (some a) := by
        rw [hpe, ← hcmp]
        exact hsym
      refine ⟨_, l3Machine.step_mk hs (x := (L3State.p5, true, mv3 false false false)) (by
        show (if decide (w.length ≤ bl 2) = true then (if a = a then _ else _) else _) = _
        rw [ite_eq_left (decide_eq_true hf), ite_eq_left rfl]), ?_, ?_⟩
      · show k + (w.length + 4) / 5 < advance w.length p true ∧
          advance w.length p true ≤ w.length ∧ advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = w.length ∧ advance w.length (bl 2) false = w.length
        simp only [advance_false]
        rw [advance_true_lt hpn]
        exact ⟨by omega, by omega, h0, h1, by omega⟩
      · show 8 * (w.length - advance w.length p true) +
          (w.length - advance w.length (bl 1) false) + 0 <
          8 * (w.length - p) + (w.length - bl 1) + 0
        simp only [advance_false]
        rw [advance_true_lt hpn]
        omega
    · have hlt2 : bl 2 < w.length := by omega
      have hpn : p < w.length := by omega
      obtain ⟨a', hs⟩ := hbits p hpn (by omega)
      refine ⟨_, l3Machine.step_mk hs (x := (L3State.p4 a, true, mv3 false false true)) (by
        show (if decide (w.length ≤ bl 2) = true then _ else _) = _
        rw [ite_eq_right fun h => hf (of_decide_eq_true h)]), ?_, ?_⟩
      · show k + 1 ≤ advance w.length p true ∧
          advance w.length p true ≤ k + (w.length + 4) / 5 ∧
          w[(w.length + 4) / 5 - 1]? = some (some a) ∧ advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = w.length ∧
          advance w.length (bl 2) true + ((w.length + 4) / 5 - 1) + (k + 1) =
            w.length + advance w.length p true
        simp only [advance_false]
        rw [advance_true_lt hpn, advance_true_lt hlt2]
        exact ⟨by omega, by omega, hsym, h0, h1, by omega⟩
      · show 8 * (w.length - advance w.length p true) +
          (w.length - advance w.length (bl 1) false) + 0 <
          8 * (w.length - p) + (w.length - bl 1) + 0
        simp only [advance_false]
        rw [advance_true_lt hpn]
        omega
  | p5 =>
    obtain ⟨hkp, hpn', h0, h1, h2⟩ : k + (w.length + 4) / 5 < p ∧ p ≤ w.length ∧
        bl 0 = w.length ∧ bl 1 = w.length ∧ bl 2 = w.length := hc
    by_cases hpn : p < w.length
    · right
      obtain ⟨a', hs⟩ := hbits p hpn (by omega)
      refine ⟨_, l3Machine.step_mk hs (x := (L3State.p5, true, mv3 false false false)) rfl,
        ?_, ?_⟩
      · show k + (w.length + 4) / 5 < advance w.length p true ∧
          advance w.length p true ≤ w.length ∧ advance w.length (bl 0) false = w.length ∧
          advance w.length (bl 1) false = w.length ∧ advance w.length (bl 2) false = w.length
        simp only [advance_false]
        rw [advance_true_lt hpn]
        exact ⟨by omega, by omega, h0, h1, h2⟩
      · show 8 * (w.length - advance w.length p true) +
          (w.length - advance w.length (bl 1) false) + 0 <
          8 * (w.length - p) + (w.length - bl 1) + 0
        simp only [advance_false]
        rw [advance_true_lt hpn]
        omega
    · left
      refine ⟨rfl, Nat.le_of_not_lt hpn, fun i => ?_⟩
      rcases i with ⟨i, hi⟩
      interval_cases i
      · exact le_of_eq h0.symm
      · exact le_of_eq h1.symm
      · exact le_of_eq h2.symm

/-- **Lemma 3 (Ďuriš).** `L₃` is accepted by a deterministic partially blind four-head automaton
(with endmarker). -/
theorem L3_inDPBFA : InDPBFA 3 L3 := by
  have h := l3Machine.inDPBFA
  have hL : l3Machine.toNPBFA.language = L3 := by
    ext w
    exact ⟨l3_sound, l3_complete⟩
  rw [hL, Fintype.card_fin] at h
  exact h

/-! ## Section 5: Automata without Endmarker (Lemma 4 and Theorem 10) -/

/-- A deterministic partially blind multihead automaton *without endmarker*: the transition
function sees only the state and the symbol under the read head (`none` once the read head has
left the tape); blind heads give no feedback at all. Acceptance is by accepting state with all
heads having left the tape. -/
structure EFDPBFA (Q ι α : Type) where
  -- Initial control state.
  start : Q
  -- Accepting control states.
  accept : Set Q
  -- Partial transition function.
  step : Q → Option α → Option (Q × Bool × (ι → Bool))

namespace EFDPBFA

variable {Q ι α : Type}

/-- Saturating semantics of an endmarker-free automaton: a head that has left the tape and is
asked to move stays where it is. This is the automaton itself, viewed as an automaton with
endmarker that ignores the endmarker feedback of its blind heads. -/
def sat (M : EFDPBFA Q ι α) : DPBFA Q ι α := ⟨M.start, M.accept, fun q s _ => M.step q s⟩

open Classical in
/-- Strict semantics of an endmarker-free automaton: asking a head that has left the tape to move
is an error, and the computation blocks. -/
noncomputable def strict (M : EFDPBFA Q ι α) : DPBFA Q ι α :=
  ⟨M.start, M.accept, fun q s f =>
    match M.step q s with
    | none => none
    | some x =>
        if (x.2.1 = true ∧ s = none) ∨ ∃ i, x.2.2 i = true ∧ f i = true then none else some x⟩

/-- All head positions of `c` capped at `n`. -/
def capCfg (n : ℕ) (c : Cfg Q ι) : Cfg Q ι :=
  ⟨c.state, min c.read n, fun i => min (c.blind i) n⟩

/-- Capping commutes with saturating movement on a shorter tape. -/
theorem advance_min {n N : ℕ} (hnN : n ≤ N) (p : ℕ) (d : Bool) :
    advance n (min p n) d = min (advance N p d) n := by
  cases d with
  | false => rw [advance_false, advance_false]
  | true =>
    by_cases hp : p < n
    · rw [Nat.min_eq_left (Nat.le_of_lt hp), advance_true_lt hp, advance_true_lt (by omega)]
      omega
    · have hge : n ≤ p := Nat.le_of_not_lt hp
      have h1 := le_advance N p true
      rw [Nat.min_eq_right hge, advance_of_le (Nat.le_refl n)]
      omega

/-- A saturating step on a longer input caps to a step on a shorter input showing the same
symbol to the read head. -/
theorem sat_step_cap (M : EFDPBFA Q ι α) {u v : List α} (hlen : u.length ≤ v.length)
    {c c' : Cfg Q ι} (h : M.sat.toNPBFA.Step v c c') (hr : c.read < u.length)
    (hsym : u[c.read]? = v[c.read]?) :
    M.sat.toNPBFA.Step u (capCfg u.length c) (capCfg u.length c') := by
  obtain ⟨x, hx, rfl⟩ := M.sat.step_iff.mp h
  have hx' : M.step c.state v[c.read]? = some x := hx
  have hmin : min c.read u.length = c.read := Nat.min_eq_left (Nat.le_of_lt hr)
  refine M.sat.step_iff.mpr ⟨x, ?_, ?_⟩
  · show M.step c.state u[min c.read u.length]? = some x
    rw [hmin, hsym]
    exact hx'
  · refine Cfg.ext rfl ?_ (funext fun i => ?_)
    · show min (advance v.length c.read x.2.1) u.length =
        advance u.length (min c.read u.length) x.2.1
      exact (advance_min hlen _ _).symm
    · show min (advance v.length (c.blind i) (x.2.2 i)) u.length =
        advance u.length (min (c.blind i) u.length) (x.2.2 i)
      exact (advance_min hlen _ _).symm

/-- Saturating prefix computations cap from a longer to a shorter input with the same prefix. -/
theorem sat_path_cap (M : EFDPBFA Q ι α) {u v : List α} {k : ℕ} (hlen : u.length ≤ v.length)
    (hk : k ≤ u.length) (hpre : ∀ t < k, u[t]? = v[t]?) {a C : Cfg Q ι}
    (h : Relation.ReflTransGen (M.sat.toNPBFA.StepBefore v k) a C) :
    Relation.ReflTransGen (M.sat.toNPBFA.StepBefore u k) (capCfg u.length a)
      (capCfg u.length C) := by
  induction h with
  | refl => exact .refl
  | @tail c d _ hs ih =>
    refine Relation.ReflTransGen.tail ih
      ⟨sat_step_cap M hlen hs.1 (Nat.lt_of_lt_of_le hs.2 hk) (hpre _ hs.2), ?_⟩
    show min c.read u.length < k
    have h2 := hs.2
    omega

/-- A strict step on a shorter input is the same step on a longer input showing the same symbol
to the read head. -/
theorem strict_step_lift (M : EFDPBFA Q ι α) {u v : List α} (hlen : u.length ≤ v.length)
    {c c' : Cfg Q ι} (h : M.strict.toNPBFA.Step u c c') (hr : c.read < u.length)
    (hsym : v[c.read]? = u[c.read]?) : M.strict.toNPBFA.Step v c c' := by
  classical
  obtain ⟨x, hx, rfl⟩ := M.strict.step_iff.mp h
  have hx' : (match M.step c.state u[c.read]? with
    | none => none
    | some y =>
        if (y.2.1 = true ∧ u[c.read]? = none) ∨ ∃ i, y.2.2 i = true ∧ c.atEnd u.length i = true
        then none else some y) = some x := hx
  cases hM : M.step c.state u[c.read]? with
  | none =>
    rw [hM] at hx'
    exact absurd hx' (by simp)
  | some y =>
    rw [hM] at hx'
    have hx'' : (if (y.2.1 = true ∧ u[c.read]? = none) ∨
        ∃ i, y.2.2 i = true ∧ c.atEnd u.length i = true then none else some y) = some x := hx'
    by_cases hG : (y.2.1 = true ∧ u[c.read]? = none) ∨
        ∃ i, y.2.2 i = true ∧ c.atEnd u.length i = true
    · rw [ite_eq_left hG] at hx''
      exact absurd hx'' (by simp)
    · rw [ite_eq_right hG] at hx''
      obtain rfl := Option.some.inj hx''
      have hnb : ∀ i, y.2.2 i = true → c.blind i < u.length := fun i hi =>
        Nat.lt_of_not_le fun hge => hG (Or.inr ⟨i, hi, decide_eq_true hge⟩)
      refine M.strict.step_iff.mpr ⟨y, ?_, ?_⟩
      · show (match M.step c.state v[c.read]? with
          | none => none
          | some y' =>
              if (y'.2.1 = true ∧ v[c.read]? = none) ∨
                ∃ i, y'.2.2 i = true ∧ c.atEnd v.length i = true
              then none else some y') = some y
        rw [hsym, hM]
        show (if (y.2.1 = true ∧ u[c.read]? = none) ∨
          ∃ i, y.2.2 i = true ∧ c.atEnd v.length i = true then none else some y) = some y
        refine ite_eq_right ?_
        rintro (⟨h1, h2⟩ | ⟨i, h1, h2⟩)
        · exact hG (Or.inl ⟨h1, h2⟩)
        · have h3 := hnb i h1
          have h4 : v.length ≤ c.blind i := of_decide_eq_true h2
          omega
      · refine Cfg.ext rfl ?_ (funext fun i => ?_)
        · show advance u.length c.read y.2.1 = advance v.length c.read y.2.1
          cases y.2.1 with
          | false => rw [advance_false, advance_false]
          | true => rw [advance_true_lt hr, advance_true_lt (by omega)]
        · show advance u.length (c.blind i) (y.2.2 i) = advance v.length (c.blind i) (y.2.2 i)
          cases hm : y.2.2 i with
          | false => rw [advance_false, advance_false]
          | true =>
            have h3 := hnb i hm
            rw [advance_true_lt h3, advance_true_lt (by omega)]

/-- Strict prefix computations lift unchanged from a shorter to a longer input with the same
prefix. -/
theorem strict_path_lift (M : EFDPBFA Q ι α) {u v : List α} {k : ℕ} (hlen : u.length ≤ v.length)
    (hk : k ≤ u.length) (hpre : ∀ t < k, v[t]? = u[t]?) {a C : Cfg Q ι}
    (h : Relation.ReflTransGen (M.strict.toNPBFA.StepBefore u k) a C) :
    Relation.ReflTransGen (M.strict.toNPBFA.StepBefore v k) a C := by
  induction h with
  | refl => exact .refl
  | @tail c d _ hs ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨strict_step_lift M hlen hs.1 (Nat.lt_of_lt_of_le hs.2 hk) (hpre _ hs.2), hs.2⟩

end EFDPBFA

/-- In a deterministic automaton, two prefixes whose computations enter the cut in the same
configuration (on inputs with a common suffix `s`) are accepted or rejected together. -/
theorem accepts_of_common_cut {Q ι α : Type} {M : NPBFA Q ι α} (hdet : M.IsDet)
    {X X' s : List α} (hlen : X.length = X'.length) {K : Cfg Q ι}
    (h1 : Relation.ReflTransGen (M.StepBefore (X ++ s) X.length) M.init K)
    (h2 : Relation.ReflTransGen (M.StepBefore (X' ++ s) X'.length) M.init K)
    (hK : K.read = X.length) (hacc : M.Accepts (X ++ s)) : M.Accepts (X' ++ s) := by
  obtain ⟨K', h3, h4, -, h5⟩ := hacc.exists_cut_cfg (k := X.length) (by simp)
  have hKK : K' = K := NPBFA.cut_unique hdet h3 h1 h4 hK
  refine NPBFA.accepts_splice hlen.symm rfl h2 (hK.trans hlen) ?_
  rw [← hKK]
  exact h5

namespace EFDPBFA

variable {Q ι α : Type}

/-- **Crossing lemma without endmarker, saturating semantics.** Among more than
`|Q| (N + 1)^|ι|` prefixes with accepted extensions of the *maximal* length `N`, two are
indistinguishable by every suffix giving total length at most `N` (crossing configurations of
shorter inputs are obtained by capping). -/
theorem sat_prefix_equiv [Fintype Q] [Fintype ι] (M : EFDPBFA Q ι α) {J : Type} [Fintype J]
    (x y : J → List α) (k N : ℕ) (hx : ∀ j, (x j).length = k) (hy : ∀ j, (y j).length + k = N)
    (hacc : ∀ j, M.sat.toNPBFA.Accepts (x j ++ y j))
    (hcard : Fintype.card Q * (N + 1) ^ Fintype.card ι < Fintype.card J) :
    ∃ i j, i ≠ j ∧ ∀ s : List α, k + s.length ≤ N →
      (M.sat.toNPBFA.Accepts (x i ++ s) ↔ M.sat.toNPBFA.Accepts (x j ++ s)) := by
  obtain ⟨K, i, j, hij, hKK, hK⟩ := M.sat.toNPBFA.exists_common_cut x y k N hx hy hacc hcard
  refine ⟨i, j, hij, fun s hs => ?_⟩
  have hcut : ∀ a : J, Relation.ReflTransGen
      (M.sat.toNPBFA.StepBefore (x a ++ s) (x a).length) M.sat.toNPBFA.init
      (capCfg (k + s.length) (K a)) := by
    intro a
    have hla : (x a ++ s).length = k + s.length := by rw [List.length_append, hx a]
    have h := sat_path_cap M (u := x a ++ s) (v := x a ++ y a) (k := (x a).length)
      (by rw [hla, List.length_append, hx a]; have := hy a; omega)
      (by rw [hla, hx a]; omega)
      (fun t ht => by rw [List.getElem?_append_left ht, List.getElem?_append_left ht]) (hK a).1
    have hinit : capCfg (x a ++ s).length M.sat.toNPBFA.init = M.sat.toNPBFA.init :=
      Cfg.ext rfl (Nat.zero_min _) (funext fun _ => Nat.zero_min _)
    rw [hinit, hla] at h
    exact h
  have hread : ∀ a : J, (capCfg (k + s.length) (K a)).read = (x a).length := by
    intro a
    show min (K a).read (k + s.length) = (x a).length
    rw [(hK a).2.1, hx a]
    omega
  constructor
  · refine accepts_of_common_cut M.sat.isDet ((hx i).trans (hx j).symm) (hcut i) ?_ (hread i)
    rw [hKK]
    exact hcut j
  · refine accepts_of_common_cut M.sat.isDet ((hx j).trans (hx i).symm) (hcut j) ?_ (hread j)
    rw [← hKK]
    exact hcut i

/-- **Crossing lemma without endmarker, strict semantics.** Among more than `|Q| (N + 1)^|ι|`
prefixes with accepted extensions of the *minimal* length `N`, two are indistinguishable by every
suffix giving total length at least `N` (prefix computations replay verbatim on longer
inputs). -/
theorem strict_prefix_equiv [Fintype Q] [Fintype ι] (M : EFDPBFA Q ι α) {J : Type} [Fintype J]
    (x y : J → List α) (k N : ℕ) (hx : ∀ j, (x j).length = k) (hy : ∀ j, (y j).length + k = N)
    (hacc : ∀ j, M.strict.toNPBFA.Accepts (x j ++ y j))
    (hcard : Fintype.card Q * (N + 1) ^ Fintype.card ι < Fintype.card J) :
    ∃ i j, i ≠ j ∧ ∀ s : List α, N ≤ k + s.length →
      (M.strict.toNPBFA.Accepts (x i ++ s) ↔ M.strict.toNPBFA.Accepts (x j ++ s)) := by
  obtain ⟨K, i, j, hij, hKK, hK⟩ :=
    M.strict.toNPBFA.exists_common_cut x y k N hx hy hacc hcard
  refine ⟨i, j, hij, fun s hs => ?_⟩
  have hcut : ∀ a : J, Relation.ReflTransGen
      (M.strict.toNPBFA.StepBefore (x a ++ s) (x a).length) M.strict.toNPBFA.init (K a) :=
    fun a => strict_path_lift M (u := x a ++ y a) (v := x a ++ s) (k := (x a).length)
      (by rw [List.length_append, List.length_append, hx a]; have := hy a; omega)
      (by rw [List.length_append]; omega)
      (fun t ht => by rw [List.getElem?_append_left ht, List.getElem?_append_left ht]) (hK a).1
  constructor
  · refine accepts_of_common_cut M.strict.isDet ((hx i).trans (hx j).symm) (hcut i) ?_
      (hK i).2.1
    rw [hKK]
    exact hcut j
  · refine accepts_of_common_cut M.strict.isDet ((hx j).trans (hx i).symm) (hcut j) ?_
      (hK j).2.1
    rw [← hKK]
    exact hcut i

end EFDPBFA

/-- Membership of `x # y` in `L₃`. -/
theorem l3Word_mem_iff (x y : List Bool) :
    x.map some ++ none :: y.map some ∈ L3 ↔
      (x.length + 1 + y.length + 4) / 5 ≤ x.length ∧
      (x.length + 1 + y.length + 4) / 5 ≤ y.length ∧
      x[(x.length + 1 + y.length + 4) / 5 - 1]? = y[(x.length + 1 + y.length + 4) / 5 - 1]? := by
  constructor
  · rintro ⟨x', y', hw, h1, h2, h3⟩
    obtain ⟨hxx, hrest⟩ := l2_bits_inj x x' (none :: y.map some) (none :: y'.map some)
      (fun z hz => (Option.some.inj (show some none = some z from hz)).symm)
      (fun z hz => (Option.some.inj (show some none = some z from hz)).symm) hw
    have hyy : y = y' :=
      List.map_injective_iff.mpr (Option.some_injective _) (List.cons.inj hrest).2
    subst hxx
    subst hyy
    rw [length_l3Word] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x, y, rfl, ?_, ?_, ?_⟩
    · rw [length_l3Word]
      exact h1
    · rw [length_l3Word]
      exact h2
    · rw [length_l3Word]
      exact h3

/-- The prefixes `0ᵐ z` of the fooling words for Lemma 4. -/
def efX (m : ℕ) (z : Fin m → Bool) : List Bool := List.replicate m false ++ List.ofFn z

/-- Length of `0ᵐ z`. -/
theorem length_efX (m : ℕ) (z : Fin m → Bool) : (efX m z).length = 2 * m := by
  simp only [efX, List.length_append, List.length_replicate, List.length_ofFn]
  omega

/-- The bits of `z` inside `0ᵐ z`. -/
theorem efX_get (m : ℕ) (z : Fin m → Bool) (i : Fin m) : (efX m z)[m + i.val]? = some (z i) := by
  rw [efX, List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate, show m + i.val - m = i.val by omega, List.getElem?_ofFn]
  exact dite_eq_left i.isLt

/-- `0ᵐ z # cʰ` lies in `L₃` iff the selected bit of `z` is `c`, where
`⌈(2m + 1 + h) / 5⌉ = m + i + 1` selects the bit `zᵢ`. -/
theorem efWord_mem_iff (m h : ℕ) (z : Fin m → Bool) (i : Fin m) (c : Bool)
    (hj : (2 * m + 1 + h + 4) / 5 = m + i.val + 1) (hh : m + i.val + 1 ≤ h) :
    (efX m z).map some ++ none :: (List.replicate h c).map some ∈ L3 ↔ z i = c := by
  rw [l3Word_mem_iff, length_efX, List.length_replicate, hj,
    show m + i.val + 1 - 1 = m + i.val by omega, efX_get, List.getElem?_replicate,
    ite_eq_left (by omega)]
  constructor
  · rintro ⟨-, -, h3⟩
    exact Option.some.inj h3
  · intro h3
    exact ⟨by have := i.isLt; omega, hh, congrArg some h3⟩

/-- **Lemma 4 (Ďuriš), saturating semantics.** `L₃` is accepted by no deterministic partially
blind multihead automaton without endmarker. Fooling prefixes `0ᵐ z`, base words
`0ᵐ z # c^{8m-1}` of the maximal length `10m`, test suffixes `# 0^{3m+5i+4}`. -/
theorem L3_not_sat {Q ι : Type} [Fintype Q] [Fintype ι] (M : EFDPBFA Q ι (Option Bool)) :
    M.sat.toNPBFA.language ≠ L3 := by
  intro hL
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (Fintype.card Q) 11 (Fintype.card ι)
  have hbase : ∀ z : Fin (m + 1) → Bool, M.sat.toNPBFA.Accepts ((efX (m + 1) z).map some ++
      none :: (List.replicate (8 * (m + 1) - 1) (z (Fin.last m))).map some) := fun z => by
    rw [← NPBFA.mem_language, hL]
    exact (efWord_mem_iff (m + 1) (8 * (m + 1) - 1) z (Fin.last m) (z (Fin.last m))
      (by rw [Fin.val_last]; omega) (by rw [Fin.val_last]; omega)).mpr rfl
  have hcard : Fintype.card Q * (10 * (m + 1) + 1) ^ Fintype.card ι <
      Fintype.card (Fin (m + 1) → Bool) := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    calc Fintype.card Q * (10 * (m + 1) + 1) ^ Fintype.card ι
        ≤ Fintype.card Q * (11 * (m + 1)) ^ Fintype.card ι :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < 2 ^ m := hm
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
  obtain ⟨z, z', hne, hiff⟩ := M.sat_prefix_equiv
    (fun z : Fin (m + 1) → Bool => (efX (m + 1) z).map some)
    (fun z => none :: (List.replicate (8 * (m + 1) - 1) (z (Fin.last m))).map some)
    (2 * (m + 1)) (10 * (m + 1))
    (fun z => by rw [List.length_map, length_efX])
    (fun z => by simp only [List.length_cons, List.length_map, List.length_replicate]; omega)
    hbase hcard
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := by
    by_contra hcon
    exact hne (funext fun i => not_not.mp fun h => hcon ⟨i, h⟩)
  have htest : ∀ z₀ : Fin (m + 1) → Bool, (efX (m + 1) z₀).map some ++
      none :: (List.replicate (3 * (m + 1) + 5 * i.val + 4) (z i)).map some ∈ L3 ↔
      z₀ i = z i := fun z₀ =>
    efWord_mem_iff (m + 1) (3 * (m + 1) + 5 * i.val + 4) z₀ i (z i) (by omega) (by omega)
  have h1 : M.sat.toNPBFA.Accepts ((efX (m + 1) z).map some ++
      none :: (List.replicate (3 * (m + 1) + 5 * i.val + 4) (z i)).map some) := by
    rw [← NPBFA.mem_language, hL]
    exact (htest z).mpr rfl
  have h2 := (hiff (none :: (List.replicate (3 * (m + 1) + 5 * i.val + 4) (z i)).map some)
    (by
      simp only [List.length_cons, List.length_map, List.length_replicate]
      have := i.isLt
      omega)).mp h1
  rw [← NPBFA.mem_language, hL] at h2
  exact hi ((htest z').mp h2).symm

/-- **Lemma 4 (Ďuriš), strict semantics.** `L₃` is accepted by no deterministic partially blind
multihead automaton without endmarker in which moving a head that has left the tape is an error.
Fooling prefixes `0ᵐ z`, base words `0ᵐ z # c^{3m}` of the minimal length `5m + 1`. -/
theorem L3_not_strict {Q ι : Type} [Fintype Q] [Fintype ι] (M : EFDPBFA Q ι (Option Bool)) :
    M.strict.toNPBFA.language ≠ L3 := by
  intro hL
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (Fintype.card Q) 11 (Fintype.card ι)
  have hbase : ∀ z : Fin (m + 1) → Bool, M.strict.toNPBFA.Accepts ((efX (m + 1) z).map some ++
      none :: (List.replicate (3 * (m + 1)) (z 0)).map some) := fun z => by
    rw [← NPBFA.mem_language, hL]
    exact (efWord_mem_iff (m + 1) (3 * (m + 1)) z 0 (z 0)
      (by rw [Fin.val_zero]; omega) (by rw [Fin.val_zero]; omega)).mpr rfl
  have hcard : Fintype.card Q * (5 * (m + 1) + 1 + 1) ^ Fintype.card ι <
      Fintype.card (Fin (m + 1) → Bool) := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    calc Fintype.card Q * (5 * (m + 1) + 1 + 1) ^ Fintype.card ι
        ≤ Fintype.card Q * (11 * (m + 1)) ^ Fintype.card ι :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ < 2 ^ m := hm
      _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
  obtain ⟨z, z', hne, hiff⟩ := M.strict_prefix_equiv
    (fun z : Fin (m + 1) → Bool => (efX (m + 1) z).map some)
    (fun z => none :: (List.replicate (3 * (m + 1)) (z 0)).map some)
    (2 * (m + 1)) (5 * (m + 1) + 1)
    (fun z => by rw [List.length_map, length_efX])
    (fun z => by simp only [List.length_cons, List.length_map, List.length_replicate]; omega)
    hbase hcard
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ z' i := by
    by_contra hcon
    exact hne (funext fun i => not_not.mp fun h => hcon ⟨i, h⟩)
  have htest : ∀ z₀ : Fin (m + 1) → Bool, (efX (m + 1) z₀).map some ++
      none :: (List.replicate (3 * (m + 1) + 5 * i.val + 4) (z i)).map some ∈ L3 ↔
      z₀ i = z i := fun z₀ =>
    efWord_mem_iff (m + 1) (3 * (m + 1) + 5 * i.val + 4) z₀ i (z i) (by omega) (by omega)
  have h1 : M.strict.toNPBFA.Accepts ((efX (m + 1) z).map some ++
      none :: (List.replicate (3 * (m + 1) + 5 * i.val + 4) (z i)).map some) := by
    rw [← NPBFA.mem_language, hL]
    exact (htest z).mpr rfl
  have h2 := (hiff (none :: (List.replicate (3 * (m + 1) + 5 * i.val + 4) (z i)).map some)
    (by
      simp only [List.length_cons, List.length_map, List.length_replicate]
      omega)).mp h1
  rw [← NPBFA.mem_language, hL] at h2
  exact hi ((htest z').mp h2).symm

/-- **Theorem 10 (Ďuriš).** For `k ≥ 4` heads (`b ≥ 3` blind heads), deterministic partially
blind automata with endmarker are strictly more powerful than those without endmarker: every
endmarker-free automaton with `b` blind heads is simulated by a `DPBFA` with `b` blind heads
(under both the saturating and the strict semantics), while `L₃` is accepted with endmarker but
by no endmarker-free automaton with any number of heads. -/
theorem duris_theorem10 (b : ℕ) (hb : 3 ≤ b) :
    InDPBFA b L3 ∧
    (∀ {Q ι : Type} [Fintype Q] [Fintype ι] (M : EFDPBFA Q ι (Option Bool)),
      InDPBFA (Fintype.card ι) M.sat.toNPBFA.language ∧
      InDPBFA (Fintype.card ι) M.strict.toNPBFA.language ∧
      M.sat.toNPBFA.language ≠ L3 ∧ M.strict.toNPBFA.language ≠ L3) :=
  ⟨L3_inDPBFA.mono_le hb, fun M =>
    ⟨M.sat.inDPBFA, M.strict.inDPBFA, L3_not_sat M, L3_not_strict M⟩⟩

end PNP.Duris12NLAndEndmarkerSepTheorem
