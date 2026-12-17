/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Finite-Place Multisets, Cardinality-Lexicographic Order, Dickson's Lemma, and Finite-Branching Trees

This module provides the zero-Mathlib multiset, order-theoretic, and combinatorial termination
foundations for Irina A. Lomazova, Vladimir A. Bashkin, and Petr Jancar,
*"Resource Bisimilarity in Petri Nets is Decidable"* (*Fundamenta Informaticae* **186**(1-4):175-194,
2022, `doi:10.46298/fi.8781`, `doi:10.3233/FI-222125`, `arXiv:2101.07711v8`):

1. **Finite-Place Multisets (`MS d`):**
   - Multiset addition (`msAdd`), truncated subtraction (`msSub`), multiset union (`msUnion`),
     componentwise order (`msLe`), pair order (`msPairLe`), cardinality (`msCard`), and computable
     decidability instances including the `d = 0` empty-place case.
2. **Cardinality-Lexicographic Order (`msLtCL`, `msLeCL`):**
   - Strict total order (`irrefl`, `trans`, `trichotomy`), translation invariance under addition,
     the `REDUCE` monotonicity bound (`msLtCL_reduce_step`), and well-foundedness via `Prod.lex`.
3. **Constructive Finite-Dimensional Dickson's Lemma (`AlmostFull`, `BadStep`):**
   - Coquand-style inductive `AlmostFull` relation proved constructively for `Nat.le`, closed under
     bucketed products (`af_nat_prod`), lifted to `MS d` (`af_msLe`) and pairs (`af_msPairLe`),
     yielding `WellFounded (BadStep (msPairLe (d := d)))` and the sequence form with zero choice.
4. **Finite-Basis Congruence Theorem (`Prop 1` / `Prop 2.2`) & Constructive Koenig's Lemma:**
   - Finite-branching accessibility equivalence (`acc_iff_boundedDepth`), constructive finite tree
     enumeration, and finite-basis generation plus antichain finiteness for congruences on `MS d`.
-/

set_option autoImplicit false

namespace PNP.LomazovaBJ22

/-! ## Section 1: Finite-Place Multisets and Componentwise Algebra -/

/-- A multiset over `d` ordered places, represented as a map `Fin d -> Nat`. -/
abbrev MS (d : Nat) : Type := Fin d -> Nat

/-- Computable universal quantification over `Fin d`. -/
def decForallFin : (d : Nat) -> (P : Fin d -> Prop) -> ((i : Fin d) -> Decidable (P i)) ->
    Decidable (forall i : Fin d, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | d + 1, P, dec =>
      match dec 0, decForallFin d (fun i => P i.succ) (fun i => dec i.succ) with
      | isTrue h0, isTrue htail => isTrue (fun i => Fin.cases h0 htail i)
      | isFalse h0, _ => isFalse (fun hall => h0 (hall 0))
      | _, isFalse htail => isFalse (fun hall => htail (fun i => hall i.succ))

/-- Computable existential quantification over `Fin d`. -/
def decExistsFin : (d : Nat) -> (P : Fin d -> Prop) -> ((i : Fin d) -> Decidable (P i)) ->
    Decidable (Exists fun i : Fin d => P i)
  | 0, _, _ => isFalse (fun h => match h with | Exists.intro i _ => Fin.elim0 i)
  | d + 1, P, dec =>
      match dec 0 with
      | isTrue h0 => isTrue (Exists.intro 0 h0)
      | isFalse h0 =>
          match decExistsFin d (fun i => P i.succ) (fun i => dec i.succ) with
          | isTrue h => isTrue (match h with | Exists.intro i hi => Exists.intro i.succ hi)
          | isFalse htail => isFalse fun h => by
              match h with
              | Exists.intro i hi =>
                cases i using Fin.cases with
                | zero => exact h0 hi
                | succ j => exact htail (Exists.intro j hi)

/-- Extensional equality of multisets over `d` places. -/
theorem msExt {d : Nat} {r s : MS d} (h : forall i : Fin d, r i = s i) : r = s :=
  funext h

/-- Computable decidable equality on `MS d`. -/
instance instDecidableEqMS (d : Nat) : DecidableEq (MS d) := fun r s =>
  match decForallFin d (fun i => r i = s i) (fun _ => inferInstance) with
  | isTrue h => isTrue (msExt h)
  | isFalse h => isFalse (fun heq => h (fun i => congrFun heq i))

/-- The empty multiset over `d` places. -/
def msZero (d : Nat) : MS d := fun _ => 0

/-- The singleton multiset containing one token at place `p`. -/
def msSingle {d : Nat} (p : Fin d) : MS d := fun q => if q = p then 1 else 0

/-- Multiset sum `(r + s)(p) = r(p) + s(p)`. -/
def msAdd {d : Nat} (r s : MS d) : MS d := fun p => r p + s p

/-- Multiset subtraction `(r - s)(p) = max(r(p) - s(p), 0)`. -/
def msSub {d : Nat} (r s : MS d) : MS d := fun p => r p - s p

/-- Multiset union `(r cup s)(p) = max(r(p), s(p))`. -/
def msUnion {d : Nat} (r s : MS d) : MS d := fun p => max (r p) (s p)

/-- Componentwise inclusion `r <= s` on multisets. -/
def msLe {d : Nat} (r s : MS d) : Prop := forall p : Fin d, r p <= s p

/-- Computable decidability of `msLe`. -/
instance instDecidableRelMsLe (d : Nat) : DecidableRel (msLe (d := d)) := fun r s =>
  decForallFin d (fun p => r p <= s p) (fun _ => inferInstance)

/-- Boolean check for `msLe`. -/
def msLeB {d : Nat} (r s : MS d) : Bool := decide (msLe r s)

/-- Boolean `msLeB` reflects `msLe`. -/
theorem msLeB_eq_true_iff {d : Nat} {r s : MS d} : msLeB r s = true <-> msLe r s :=
  decide_eq_true_iff

/-- Componentwise order `(r, s) <= (r', s')` on pairs of multisets. -/
def msPairLe {d : Nat} (p q : Prod (MS d) (MS d)) : Prop := msLe p.1 q.1 /\ msLe p.2 q.2

/-- Computable decidability of `msPairLe`. -/
instance instDecidableRelMsPairLe (d : Nat) : DecidableRel (msPairLe (d := d)) :=
  fun p q => inferInstanceAs (Decidable (msLe p.1 q.1 /\ msLe p.2 q.2))

/-- Boolean check for `msPairLe`. -/
def msPairLeB {d : Nat} (p q : Prod (MS d) (MS d)) : Bool := decide (msPairLe p q)

/-- Boolean `msPairLeB` reflects `msPairLe`. -/
theorem msPairLeB_eq_true_iff {d : Nat} {p q : Prod (MS d) (MS d)} :
    msPairLeB p q = true <-> msPairLe p q :=
  decide_eq_true_iff

/-- Sum of `Fin d -> Nat` across all indices `0 .. d - 1`. -/
def sumFin : (d : Nat) -> (Fin d -> Nat) -> Nat
  | 0, _ => 0
  | d + 1, f => f 0 + sumFin d (fun i => f i.succ)

/-- Cardinality `|r|` of a multiset over `d` places. -/
def msCard {d : Nat} (r : MS d) : Nat := sumFin d r

/-- Additivity of `sumFin`. -/
theorem sumFin_add : (d : Nat) -> (f g : Fin d -> Nat) ->
    sumFin d (fun i => f i + g i) = sumFin d f + sumFin d g
  | 0, _, _ => rfl
  | d + 1, f, g => by
      simp only [sumFin]
      have ih := sumFin_add d (fun i => f i.succ) (fun i => g i.succ)
      omega

/-- Monotonicity of `sumFin`. -/
theorem sumFin_le : (d : Nat) -> {f g : Fin d -> Nat} ->
    (forall i, f i <= g i) -> sumFin d f <= sumFin d g
  | 0, _, _, _ => Nat.le_refl 0
  | d + 1, f, g, hle => by
      simp only [sumFin]
      have h0 := hle 0
      have ih := sumFin_le d (fun i => hle i.succ)
      omega

/-- Strict monotonicity of `sumFin` when one coordinate strictly increases. -/
theorem sumFin_lt_of_le_lt : (d : Nat) -> {f g : Fin d -> Nat} ->
    (forall i, f i <= g i) -> (Exists fun i => f i < g i) -> sumFin d f < sumFin d g
  | 0, _, _, _, Exists.intro i _ => Fin.elim0 i
  | d + 1, f, g, hle, Exists.intro i hlt => by
      simp only [sumFin]
      have h0 := hle 0
      have htail := sumFin_le d (fun j => hle j.succ)
      cases i using Fin.cases with
      | zero => omega
      | succ j =>
          have hst := sumFin_lt_of_le_lt d (fun k => hle k.succ) (Exists.intro j hlt)
          omega

/-- Zero sum characterization for `sumFin`. -/
theorem sumFin_eq_zero_iff : (d : Nat) -> {f : Fin d -> Nat} ->
    sumFin d f = 0 <-> forall i, f i = 0
  | 0, _ => Iff.intro (fun _ i => Fin.elim0 i) (fun _ => rfl)
  | d + 1, f => by
      simp only [sumFin]
      have ih := sumFin_eq_zero_iff d (f := fun i => f i.succ)
      constructor
      . intro h i
        cases i using Fin.cases with
        | zero => omega
        | succ j => exact ih.mp (by omega) j
      . intro hall
        have h0 := hall 0
        have htail := ih.mpr (fun j => hall j.succ)
        omega

/-- Cardinality of `msZero d` is `0`. -/
theorem msCard_zero (d : Nat) : msCard (msZero d) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [msCard, sumFin, msZero] at ih |-; exact ih

/-- Cardinality of `msSingle p` is `1`. -/
theorem msCard_single {d : Nat} (p : Fin d) : msCard (msSingle p) = 1 := by
  induction d with
  | zero => exact Fin.elim0 p
  | succ d ih =>
      cases p using Fin.cases with
      | zero =>
          have htail : sumFin d (fun i : Fin d => msSingle (0 : Fin (d + 1)) i.succ) = 0 :=
            (sumFin_eq_zero_iff d).mpr fun i => by simp [msSingle, Fin.succ_ne_zero]
          have h0 : msSingle (0 : Fin (d + 1)) 0 = 1 := by simp [msSingle]
          simp only [msCard, sumFin]
          rw [h0, htail]
      | succ j =>
          have hne0 : Not ((0 : Fin (d + 1)) = j.succ) := (Fin.succ_ne_zero j).symm
          have h0 : msSingle j.succ 0 = 0 := by simp [msSingle, hne0]
          have htail : (fun i : Fin d => msSingle j.succ i.succ) = msSingle j :=
            funext fun i => by simp [msSingle, Fin.succ_inj]
          simp only [msCard, sumFin]
          rw [h0, htail, Nat.zero_add]
          exact ih j

/-- Cardinality is additive under `msAdd`. -/
theorem msCard_add {d : Nat} (r s : MS d) : msCard (msAdd r s) = msCard r + msCard s :=
  sumFin_add d r s

/-- Cardinality is monotone under `msLe`. -/
theorem msCard_le_of_le {d : Nat} {r s : MS d} (h : msLe r s) : msCard r <= msCard s :=
  sumFin_le d h

/-- Strict inequality on cardinality when `r <= s` and `r != s`. -/
theorem msCard_lt_of_le_ne {d : Nat} {r s : MS d} (hle : msLe r s) (hne : Ne r s) :
    msCard r < msCard s := by
  have hex : Exists fun i : Fin d => r i < s i := by
    by_cases h : Exists fun i : Fin d => r i < s i
    . exact h
    . exfalso
      apply hne
      apply msExt
      intro i
      have hi := hle i
      have hnot : Not (r i < s i) := fun hlt => h (Exists.intro i hlt)
      omega
  exact sumFin_lt_of_le_lt d hle hex

/-- Zero cardinality characterizes `msZero`. -/
theorem msCard_eq_zero_iff {d : Nat} {r : MS d} : msCard r = 0 <-> r = msZero d := by
  constructor
  . intro h
    exact msExt ((sumFin_eq_zero_iff d).mp h)
  . rintro rfl
    exact msCard_zero d

/-- Commutativity of `msAdd`. -/
theorem msAdd_comm {d : Nat} (r s : MS d) : msAdd r s = msAdd s r :=
  msExt fun p => Nat.add_comm (r p) (s p)

/-- Associativity of `msAdd`. -/
theorem msAdd_assoc {d : Nat} (r s t : MS d) : msAdd (msAdd r s) t = msAdd r (msAdd s t) :=
  msExt fun p => Nat.add_assoc (r p) (s p) (t p)

/-- Right identity of `msZero` for `msAdd`. -/
theorem msAdd_zero {d : Nat} (r : MS d) : msAdd r (msZero d) = r :=
  msExt fun p => Nat.add_zero (r p)

/-- Left identity of `msZero` for `msAdd`. -/
theorem msZero_add {d : Nat} (r : MS d) : msAdd (msZero d) r = r :=
  msExt fun p => Nat.zero_add (r p)

/-- Right cancellation for `msAdd`. -/
theorem msAdd_right_cancel {d : Nat} {r s w : MS d} (h : msAdd r w = msAdd s w) : r = s :=
  msExt fun p => Nat.add_right_cancel (congrFun h p)

/-- Left cancellation for `msAdd`. -/
theorem msAdd_left_cancel {d : Nat} {w r s : MS d} (h : msAdd w r = msAdd w s) : r = s :=
  msExt fun p => Nat.add_left_cancel (congrFun h p)

/-- Reflexivity of `msLe`. -/
theorem msLe_refl {d : Nat} (r : MS d) : msLe r r := fun _ => Nat.le_refl _

/-- Transitivity of `msLe`. -/
theorem msLe_trans {d : Nat} {r s t : MS d} (h1 : msLe r s) (h2 : msLe s t) : msLe r t :=
  fun p => Nat.le_trans (h1 p) (h2 p)

/-- Antisymmetry of `msLe`. -/
theorem msLe_antisymm {d : Nat} {r s : MS d} (h1 : msLe r s) (h2 : msLe s r) : r = s :=
  msExt fun p => Nat.le_antisymm (h1 p) (h2 p)

/-- `msZero d <= r` for every `r`. -/
theorem msZero_le {d : Nat} (r : MS d) : msLe (msZero d) r := fun _ => Nat.zero_le _

/-- `r <= r + s` for every `r, s`. -/
theorem msLe_add_right {d : Nat} (r s : MS d) : msLe r (msAdd r s) :=
  fun p => Nat.le_add_right (r p) (s p)

/-- `s <= r + s` for every `r, s`. -/
theorem msLe_add_left {d : Nat} (r s : MS d) : msLe s (msAdd r s) :=
  fun p => Nat.le_add_left (s p) (r p)

/-- Congruence of `msLe` under `msAdd`. -/
theorem msAdd_le_add {d : Nat} {r1 r2 s1 s2 : MS d}
    (h1 : msLe r1 r2) (h2 : msLe s1 s2) : msLe (msAdd r1 s1) (msAdd r2 s2) :=
  fun p => Nat.add_le_add (h1 p) (h2 p)

/-- If `s <= r`, then `(r - s) + s = r`. -/
theorem msSub_add_eq_of_le {d : Nat} {r s : MS d} (h : msLe s r) :
    msAdd (msSub r s) s = r :=
  msExt fun p => Nat.sub_add_cancel (h p)

/-- If `s <= r`, then `s + (r - s) = r`. -/
theorem msAdd_sub_eq_of_le {d : Nat} {r s : MS d} (h : msLe s r) :
    msAdd s (msSub r s) = r := by
  rw [msAdd_comm]; exact msSub_add_eq_of_le h

/-- `(r + s) - s = r`. -/
theorem msAdd_sub_cancel {d : Nat} (r s : MS d) : msSub (msAdd r s) s = r :=
  msExt fun p => Nat.add_sub_cancel (r p) (s p)

/-- `r + (s - r) = msUnion r s`. -/
theorem msAdd_sub_eq_union {d : Nat} (r s : MS d) : msAdd r (msSub s r) = msUnion r s :=
  msExt fun p => by simp only [msAdd, msSub, msUnion]; omega

/-- `s <= r + (s - r)` for all `r, s`. -/
theorem msLe_add_sub_self {d : Nat} (r s : MS d) : msLe s (msAdd r (msSub s r)) :=
  fun p => by simp only [msAdd, msSub]; omega

/-- `(r + (s - r)) - s = r - s` for contextual firing. -/
theorem msAdd_sub_self_sub {d : Nat} (r s : MS d) :
    msSub (msAdd r (msSub s r)) s = msSub r s :=
  msExt fun p => by simp only [msAdd, msSub]; omega

/-- Exact decomposition `w + (a - (r + w)) = (a - r) + (w - (a - r))` used in congruence proofs. -/
theorem msCongruence_ctx_split {d : Nat} (r w a : MS d) :
    msAdd w (msSub a (msAdd r w)) = msAdd (msSub a r) (msSub w (msSub a r)) :=
  msExt fun p => by simp only [msAdd, msSub]; omega

/-- Cardinality of `(s - s') + r'` when `s' <= s`. -/
theorem msCard_sub_add_of_le {d : Nat} {r' s' s : MS d} (hle : msLe s' s) :
    msCard (msAdd (msSub s s') r') + msCard s' = msCard s + msCard r' := by
  have h1 : msAdd (msAdd (msSub s s') r') s' = msAdd s r' := by
    rw [msAdd_assoc, msAdd_comm r' s', <- msAdd_assoc, msSub_add_eq_of_le hle]
  have h2 := congrArg msCard h1
  rw [msCard_add (msAdd (msSub s s') r') s', msCard_add s r'] at h2
  exact h2

/-- Any multiset over `0` places equals `msZero 0`. -/
theorem ms_zero_dim_eq (r s : MS 0) : r = s :=
  msExt fun i => Fin.elim0 i

/-! ## Section 2: Lexicographic and Cardinality-Lexicographic Order (`Prop 2.1`) -/

/-- Strict lexicographic order `r <_lex s` on `MS d`. -/
def msLtLex {d : Nat} (r s : MS d) : Prop :=
  Exists fun i : Fin d => (forall j : Fin d, j < i -> r j = s j) /\ r i < s i

/-- Recursive Boolean evaluator for strict lexicographic order `msLtLex`. -/
def msLtLexAux : (d : Nat) -> (Fin d -> Nat) -> (Fin d -> Nat) -> Bool
  | 0, _, _ => false
  | d + 1, r, s =>
      if r 0 < s 0 then true
      else if r 0 = s 0 then msLtLexAux d (fun i => r i.succ) (fun i => s i.succ)
      else false

/-- Helper equivalence for `msLtLex` on `d + 1` places. -/
theorem msLtLex_succ_iff {d : Nat} {r s : MS (d + 1)} :
    msLtLex r s <->
      (r 0 < s 0 \/ (r 0 = s 0 /\ msLtLex (fun i : Fin d => r i.succ) (fun i : Fin d => s i.succ))) := by
  constructor
  . intro h
    match h with
    | Exists.intro i (And.intro hpre hlt) =>
      cases i using Fin.cases with
      | zero => exact Or.inl hlt
      | succ j =>
          have h0 : r 0 = s 0 := hpre 0 (by simp [Fin.lt_def])
          refine Or.inr (And.intro h0 (Exists.intro j (And.intro ?_ hlt)))
          intro k hkj
          exact hpre k.succ (by simp only [Fin.lt_def, Fin.val_succ] at hkj |-; omega)
  . intro h
    rcases h with h0 | h1
    . refine Exists.intro 0 (And.intro ?_ h0)
      intro k hk
      simp only [Fin.lt_def, Fin.val_zero] at hk
      exact False.elim (Nat.not_lt_zero _ hk)
    . match h1 with
      | And.intro h0 (Exists.intro j (And.intro hpre hlt)) =>
        refine Exists.intro j.succ (And.intro ?_ hlt)
        intro k hk
        cases k using Fin.cases with
        | zero => exact h0
        | succ m => exact hpre m (by simp only [Fin.lt_def, Fin.val_succ] at hk |-; omega)

/-- `msLtLexAux` decides `msLtLex` for every dimension `d`. -/
theorem msLtLexAux_eq_true_iff : (d : Nat) -> (r s : MS d) ->
    (msLtLexAux d r s = true <-> msLtLex r s)
  | 0, _, _ => Iff.intro (fun h => by simp [msLtLexAux] at h)
      (fun h => match h with | Exists.intro i _ => Fin.elim0 i)
  | d + 1, r, s => by
      simp only [msLtLexAux]
      rw [msLtLex_succ_iff]
      by_cases hlt : r 0 < s 0
      . simp [hlt]
      . by_cases heq : r 0 = s 0
        . simp [heq, msLtLexAux_eq_true_iff d]
        . simp [hlt, heq]

/-- Computable decidability of `msLtLex`. -/
instance instDecidableRelMsLtLex (d : Nat) : DecidableRel (msLtLex (d := d)) := fun r s =>
  decidable_of_iff (msLtLexAux d r s = true) (msLtLexAux_eq_true_iff d r s)

/-- Irreflexivity of `msLtLex`. -/
theorem msLtLex_irrefl {d : Nat} (r : MS d) : Not (msLtLex r r) := by
  intro h
  match h with
  | Exists.intro _ (And.intro _ hlt) => exact Nat.lt_irrefl _ hlt

/-- Transitivity of `msLtLex`. -/
theorem msLtLex_trans : (d : Nat) -> {r s t : MS d} ->
    msLtLex r s -> msLtLex s t -> msLtLex r t
  | 0, _, _, _, Exists.intro i _, _ => Fin.elim0 i
  | d + 1, r, s, t, h1, h2 => by
      rw [msLtLex_succ_iff] at h1 h2 |-
      rcases h1 with h10 | h1p
      . rcases h2 with h20 | h2p
        . exact Or.inl (Nat.lt_trans h10 h20)
        . exact Or.inl (by omega)
      . rcases h2 with h20 | h2p
        . exact Or.inl (by omega)
        . exact Or.inr (And.intro (h1p.1.trans h2p.1) (msLtLex_trans d h1p.2 h2p.2))

/-- Trichotomy of `msLtLex`. -/
theorem msLtLex_trichotomy : (d : Nat) -> (r s : MS d) ->
    msLtLex r s \/ r = s \/ msLtLex s r
  | 0, r, s => Or.inr (Or.inl (ms_zero_dim_eq r s))
  | d + 1, r, s => by
      by_cases hlt : r 0 < s 0
      . exact Or.inl (msLtLex_succ_iff.mpr (Or.inl hlt))
      . by_cases heq : r 0 = s 0
        . rcases msLtLex_trichotomy d (fun i => r i.succ) (fun i => s i.succ) with h1 | he | h2
          . exact Or.inl (msLtLex_succ_iff.mpr (Or.inr (And.intro heq h1)))
          . refine Or.inr (Or.inl (msExt fun i => Fin.cases heq (fun j => congrFun he j) i))
          . exact Or.inr (Or.inr (msLtLex_succ_iff.mpr (Or.inr (And.intro heq.symm h2))))
        . have hgt : s 0 < r 0 := by omega
          exact Or.inr (Or.inr (msLtLex_succ_iff.mpr (Or.inl hgt)))

/-- Left translation invariance of `msLtLex`: `r <_lex s -> w + r <_lex w + s`. -/
theorem msLtLex_add_left {d : Nat} (w : MS d) {r s : MS d} (h : msLtLex r s) :
    msLtLex (msAdd w r) (msAdd w s) := by
  match h with
  | Exists.intro i (And.intro hpre hlt) =>
    refine Exists.intro i (And.intro ?_ ?_)
    . intro j hj
      simp only [msAdd, hpre j hj]
    . simp only [msAdd]; omega

/-- Right translation invariance of `msLtLex`: `r <_lex s -> r + w <_lex s + w`. -/
theorem msLtLex_add_right {d : Nat} (w : MS d) {r s : MS d} (h : msLtLex r s) :
    msLtLex (msAdd r w) (msAdd s w) := by
  rw [msAdd_comm r w, msAdd_comm s w]
  exact msLtLex_add_left w h

/-- Well-foundedness of `msLtLex` on `MS d` (`Prop 2.1`, lex part). -/
theorem msLtLex_wf : (d : Nat) -> WellFounded (msLtLex (d := d))
  | 0 => WellFounded.intro fun r => Acc.intro r fun _ h => by
      match h with
      | Exists.intro i _ => exact Fin.elim0 i
  | d + 1 => by
      let f : MS (d + 1) -> Prod Nat (MS d) := fun r => (r 0, fun i => r i.succ)
      let rel : Prod Nat (MS d) -> Prod Nat (MS d) -> Prop :=
        Prod.Lex (fun a b : Nat => a < b) (msLtLex (d := d))
      have hwfProd : WellFounded rel :=
        (Prod.lex Nat.lt_wfRel (WellFoundedRelation.mk (msLtLex (d := d)) (msLtLex_wf d))).wf
      refine Subrelation.wf (r := InvImage rel f) ?_ (InvImage.wf f hwfProd)
      intro r s hrs
      change Prod.Lex (fun a b : Nat => a < b) (msLtLex (d := d)) (f r) (f s)
      rcases msLtLex_succ_iff.mp hrs with h0 | hp
      . exact Prod.Lex.left _ _ h0
      . have heq : r 0 = s 0 := hp.1
        dsimp only [f]
        rw [heq]
        exact Prod.Lex.right _ hp.2

/-- Cardinality-lexicographic strict order `r <_{cl} s` (strict part of `<=_{cl}`). -/
def msLtCL {d : Nat} (r s : MS d) : Prop :=
  msCard r < msCard s \/ (msCard r = msCard s /\ msLtLex r s)

/-- Cardinality-lexicographic reflexive order `r <=_{cl} s`. -/
def msLeCL {d : Nat} (r s : MS d) : Prop :=
  r = s \/ msLtCL r s

/-- Computable decidability of `msLtCL`. -/
instance instDecidableRelMsLtCL (d : Nat) : DecidableRel (msLtCL (d := d)) := fun r s =>
  inferInstanceAs (Decidable (msCard r < msCard s \/ (msCard r = msCard s /\ msLtLex r s)))

/-- Computable decidability of `msLeCL`. -/
instance instDecidableRelMsLeCL (d : Nat) : DecidableRel (msLeCL (d := d)) := fun r s =>
  inferInstanceAs (Decidable (r = s \/ msLtCL r s))

/-- Boolean check for `msLtCL`. -/
def msLtCLB {d : Nat} (r s : MS d) : Bool := decide (msLtCL r s)

/-- Boolean `msLtCLB` reflects `msLtCL`. -/
theorem msLtCLB_eq_true_iff {d : Nat} {r s : MS d} : msLtCLB r s = true <-> msLtCL r s :=
  decide_eq_true_iff

/-- Irreflexivity of `msLtCL`. -/
theorem msLtCL_irrefl {d : Nat} (r : MS d) : Not (msLtCL r r) := by
  intro h
  rcases h with hlt | hlex
  . exact Nat.lt_irrefl _ hlt
  . exact msLtLex_irrefl r hlex.2

/-- Transitivity of `msLtCL`. -/
theorem msLtCL_trans {d : Nat} {r s t : MS d} (h1 : msLtCL r s) (h2 : msLtCL s t) :
    msLtCL r t := by
  rcases h1 with hc1 | hp1
  . rcases h2 with hc2 | hp2
    . exact Or.inl (Nat.lt_trans hc1 hc2)
    . exact Or.inl (by have := hp2.1; omega)
  . rcases h2 with hc2 | hp2
    . exact Or.inl (by have := hp1.1; omega)
    . exact Or.inr (And.intro (hp1.1.trans hp2.1) (msLtLex_trans d hp1.2 hp2.2))

/-- Trichotomy of `msLtCL`. -/
theorem msLtCL_trichotomy {d : Nat} (r s : MS d) :
    msLtCL r s \/ r = s \/ msLtCL s r := by
  by_cases hc1 : msCard r < msCard s
  . exact Or.inl (Or.inl hc1)
  . by_cases hc2 : msCard s < msCard r
    . exact Or.inr (Or.inr (Or.inl hc2))
    . have heqc : msCard r = msCard s := by omega
      rcases msLtLex_trichotomy d r s with hl1 | heq | hl2
      . exact Or.inl (Or.inr (And.intro heqc hl1))
      . exact Or.inr (Or.inl heq)
      . exact Or.inr (Or.inr (Or.inr (And.intro heqc.symm hl2)))

/-- Left translation invariance of `msLtCL`: `r <_{cl} s -> w + r <_{cl} w + s`. -/
theorem msLtCL_add_left {d : Nat} (w : MS d) {r s : MS d} (h : msLtCL r s) :
    msLtCL (msAdd w r) (msAdd w s) := by
  rcases h with hcard | hp
  . left
    rw [msCard_add, msCard_add]
    omega
  . right
    refine And.intro ?_ (msLtLex_add_left w hp.2)
    rw [msCard_add, msCard_add, hp.1]

/-- Right translation invariance of `msLtCL`: `r <_{cl} s -> r + w <_{cl} s + w`. -/
theorem msLtCL_add_right {d : Nat} (w : MS d) {r s : MS d} (h : msLtCL r s) :
    msLtCL (msAdd r w) (msAdd s w) := by
  rw [msAdd_comm r w, msAdd_comm s w]
  exact msLtCL_add_left w h

/-- If `r <= s` and `r != s`, then `r <_{cl} s`. -/
theorem msLtCL_of_le_ne {d : Nat} {r s : MS d} (hle : msLe r s) (hne : Ne r s) :
    msLtCL r s :=
  Or.inl (msCard_lt_of_le_ne hle hne)

/-- If `r <= s`, then `r <=_{cl} s`. -/
theorem msLeCL_of_le {d : Nat} {r s : MS d} (hle : msLe r s) : msLeCL r s := by
  by_cases h : r = s
  . exact Or.inl h
  . exact Or.inr (msLtCL_of_le_ne hle h)

/-- Core inequality for `REDUCE` (`Claim 4.3(1)`): `s' <= s` and `r' <_{cl} s'` imply `(s - s') + r' <_{cl} s`. -/
theorem msLtCL_reduce_step {d : Nat} {r' s' s : MS d}
    (hle : msLe s' s) (hlt : msLtCL r' s') :
    msLtCL (msAdd (msSub s s') r') s := by
  have h1 := msLtCL_add_left (msSub s s') hlt
  rw [msSub_add_eq_of_le hle] at h1
  exact h1

/-- Well-foundedness of `msLtCL` via `Prod.lex` (`Prop 2.1`). -/
theorem msLtCL_wf {d : Nat} : WellFounded (msLtCL (d := d)) := by
  let f : MS d -> Prod Nat (MS d) := fun r => (msCard r, r)
  let rel : Prod Nat (MS d) -> Prod Nat (MS d) -> Prop :=
    Prod.Lex (fun a b : Nat => a < b) (msLtLex (d := d))
  have hwfProd : WellFounded rel :=
    (Prod.lex Nat.lt_wfRel (WellFoundedRelation.mk (msLtLex (d := d)) (msLtLex_wf d))).wf
  refine Subrelation.wf (r := InvImage rel f) ?_ (InvImage.wf f hwfProd)
  intro r s hrs
  change Prod.Lex (fun a b : Nat => a < b) (msLtLex (d := d)) (f r) (f s)
  rcases hrs with hc | hp
  . exact Prod.Lex.left _ _ hc
  . have heq : msCard r = msCard s := hp.1
    dsimp only [f]
    rw [heq]
    exact Prod.Lex.right _ hp.2

/-! ## Section 3: Constructive Finite-Dimensional Dickson's Lemma -/

/-- Chronological list `xs` contains an earlier element `a` and later `y` with `R a y`. -/
def HasGoodPair {A : Type} (R : A -> A -> Prop) : List A -> Prop
  | [] => False
  | a :: xs => (Exists fun y => Membership.mem xs y /\ R a y) \/ HasGoodPair R xs

/-- Computable decidability of `HasGoodPair` whenever `R` is decidable. -/
instance instDecidableHasGoodPair {A : Type} (R : A -> A -> Prop) [DecidableRel R] :
    (xs : List A) -> Decidable (HasGoodPair R xs)
  | [] => isFalse (fun h => h)
  | a :: xs =>
      let htail : Decidable (HasGoodPair R xs) := instDecidableHasGoodPair R xs
      let hhead : Decidable (Exists fun y => Membership.mem xs y /\ R a y) :=
        decidable_of_iff (xs.any (fun y => decide (R a y)) = true)
          (by simp only [List.any_eq_true, decide_eq_true_eq])
      @instDecidableOr _ _ hhead htail

/-- Extending a chronological bad history `p` by appending `x` (`q = p ++ [x]`) while staying bad. -/
def BadStep {A : Type} (R : A -> A -> Prop) (q p : List A) : Prop :=
  Not (HasGoodPair R q) /\ Exists fun x : A => q = p ++ [x]

/-- If `xs` has no good `R`-pair and no `a in xs` satisfies `R a p`, then `xs ++ [p]` stays bad. -/
theorem not_hasGoodPair_append_singleton {A : Type} {R : A -> A -> Prop}
    {xs : List A} {p : A} (hbad : Not (HasGoodPair R xs))
    (hno : forall a, Membership.mem xs a -> Not (R a p)) :
    Not (HasGoodPair R (xs ++ [p])) := by
  induction xs with
  | nil =>
      intro hg
      rcases hg with hex | hnil
      . match hex with
        | Exists.intro y (And.intro hy _) => simp at hy
      . exact hnil
  | cons a rest ih =>
      intro hg
      rcases hg with hex | htail
      . match hex with
        | Exists.intro y (And.intro hy hRay) =>
          rcases List.mem_append.mp hy with hyr | hyp
          . exact hbad (Or.inl (Exists.intro y (And.intro hyr hRay)))
          . simp only [List.mem_cons, List.mem_nil_iff, or_false] at hyp
            rw [hyp] at hRay
            exact hno a List.mem_cons_self hRay
      . exact ih (fun h => hbad (Or.inr h)) (fun b hb => hno b (List.mem_cons_of_mem a hb)) htail

/-- Coquand-style inductive Almost-Full predicate for relation `R : A -> A -> Prop`. -/
inductive AlmostFull {A : Type} : (A -> A -> Prop) -> Prop where
  | zt (R : A -> A -> Prop) : (forall x y : A, R x y) -> AlmostFull R
  | sup {R : A -> A -> Prop} :
      (forall a : A, AlmostFull (fun x y => R x y \/ R a x)) -> AlmostFull R

/-- Monotonicity of `AlmostFull`. -/
theorem af_mono {A : Type} {R S : A -> A -> Prop}
    (himp : forall x y : A, R x y -> S x y) (haf : AlmostFull R) : AlmostFull S := by
  induction haf generalizing S with
  | zt _ hall => exact AlmostFull.zt S (fun x y => himp x y (hall x y))
  | @sup R _ ih =>
      apply AlmostFull.sup
      intro a
      exact ih a (fun x y h => Or.elim h (fun h1 => Or.inl (himp x y h1)) (fun h2 => Or.inr (himp a x h2)))

/-- Contravariant pullback of `AlmostFull` along any map `f : B -> A`. -/
theorem af_pullback {A B : Type} (f : B -> A) {R : A -> A -> Prop} (haf : AlmostFull R) :
    AlmostFull (fun x y => R (f x) (f y)) := by
  induction haf with
  | zt _ hall => exact AlmostFull.zt _ (fun x y => hall (f x) (f y))
  | sup _ ih => exact AlmostFull.sup (fun b => ih (f b))

/-- Helper for `af_nat_le`: any relation `R` covering `x <= y \/ k <= x` is `AlmostFull`. -/
theorem af_nat_bound : (k : Nat) -> (R : Nat -> Nat -> Prop) ->
    (forall x y : Nat, x <= y \/ k <= x -> R x y) -> AlmostFull R := by
  intro k
  induction k using Nat.lt_wfRel.wf.induction with
  | h k ih =>
      intro R hcov
      apply AlmostFull.sup
      intro a
      by_cases hka : k <= a
      . apply AlmostFull.zt
        intro x y
        exact Or.inr (hcov a x (Or.inr hka))
      . have hak : a < k := Nat.lt_of_not_ge hka
        refine ih a hak (fun x y => R x y \/ R a x) ?_
        intro x y hxy
        rcases hxy with hle | hax
        . exact Or.inl (hcov x y (Or.inl hle))
        . exact Or.inr (hcov a x (Or.inl hax))

/-- `AlmostFull` for `(<=)` on `Nat`. -/
theorem af_nat_le : AlmostFull (fun x y : Nat => x <= y) :=
  AlmostFull.sup fun a => af_nat_bound a (fun x y => x <= y \/ a <= x) (fun _ _ h => h)

/-- Adding one fixed first-coordinate bucket `x1 = c` governed by `T` to `R_base` on `Prod Nat B`. -/
def AddBucket {B : Type} (R_base : Prod Nat B -> Prod Nat B -> Prop) (c : Nat)
    (T : B -> B -> Prop) (p1 p2 : Prod Nat B) : Prop :=
  (p1.1 = c /\ p2.1 = c /\ T p1.2 p2.2) \/ (Ne p1.1 c /\ R_base p1 p2)

/-- `AddBucket` preserves `AlmostFull`. -/
theorem af_addBucket {B : Type} {R_base : Prod Nat B -> Prod Nat B -> Prop} {c : Nat} {T : B -> B -> Prop}
    (hB : AlmostFull R_base) (hT : AlmostFull T) : AlmostFull (AddBucket R_base c T) := by
  induction hB generalizing T with
  | zt R_base hallB =>
      induction hT with
      | zt T hallT =>
          apply AlmostFull.sup
          intro a
          by_cases hac : a.1 = c
          . apply AlmostFull.zt
            intro p1 p2
            by_cases hp1 : p1.1 = c
            . exact Or.inr (Or.inl (And.intro hac (And.intro hp1 (hallT a.2 p1.2))))
            . exact Or.inl (Or.inr (And.intro hp1 (hallB p1 p2)))
          . apply AlmostFull.zt
            intro p1 p2
            exact Or.inr (Or.inr (And.intro hac (hallB a p1)))
      | @sup T _ ihT =>
          apply AlmostFull.sup
          intro a
          by_cases hac : a.1 = c
          . refine af_mono ?_ (ihT a.2)
            intro p1 p2 hp
            rcases hp with hpL | hpR
            . rcases hpL.2.2 with ht1 | ht2
              . exact Or.inl (Or.inl (And.intro hpL.1 (And.intro hpL.2.1 ht1)))
              . exact Or.inr (Or.inl (And.intro hac (And.intro hpL.1 ht2)))
            . exact Or.inl (Or.inr hpR)
          . apply AlmostFull.zt
            intro p1 p2
            exact Or.inr (Or.inr (And.intro hac (hallB a p1)))
  | @sup R_base hrecB ihB =>
      induction hT with
      | zt T hallT =>
          apply AlmostFull.sup
          intro a
          by_cases hac : a.1 = c
          . refine af_mono ?_ (AlmostFull.sup hrecB)
            intro p1 p2 hp
            by_cases hp1 : p1.1 = c
            . exact Or.inr (Or.inl (And.intro hac (And.intro hp1 (hallT a.2 p1.2))))
            . exact Or.inl (Or.inr (And.intro hp1 hp))
          . refine af_mono ?_ (ihB a (AlmostFull.zt T hallT))
            intro p1 p2 hp
            rcases hp with hpL | hpR
            . exact Or.inl (Or.inl hpL)
            . rcases hpR.2 with hrb | hra
              . exact Or.inl (Or.inr (And.intro hpR.1 hrb))
              . exact Or.inr (Or.inr (And.intro hac hra))
      | @sup T hrecT ihT =>
          apply AlmostFull.sup
          intro a
          by_cases hac : a.1 = c
          . refine af_mono ?_ (ihT a.2)
            intro p1 p2 hp
            rcases hp with hpL | hpR
            . rcases hpL.2.2 with ht1 | ht2
              . exact Or.inl (Or.inl (And.intro hpL.1 (And.intro hpL.2.1 ht1)))
              . exact Or.inr (Or.inl (And.intro hac (And.intro hpL.1 ht2)))
            . exact Or.inl (Or.inr hpR)
          . refine af_mono ?_ (ihB a (AlmostFull.sup hrecT))
            intro p1 p2 hp
            rcases hp with hpL | hpR
            . exact Or.inl (Or.inl hpL)
            . rcases hpR.2 with hrb | hra
              . exact Or.inl (Or.inr (And.intro hpR.1 hrb))
              . exact Or.inr (Or.inr (And.intro hac hra))

/-- Adding `k` buckets `0 .. k - 1` governed by `T` to `R_base` on `Prod Nat B`. -/
theorem af_addBuckets {B : Type} (k : Nat) {R_base : Prod Nat B -> Prod Nat B -> Prop} {T : B -> B -> Prop}
    (hB : AlmostFull R_base) (hT : AlmostFull T) :
    AlmostFull (fun p1 p2 : Prod Nat B =>
      (p1.1 < k /\ p1.1 = p2.1 /\ T p1.2 p2.2) \/ (k <= p1.1 /\ R_base p1 p2)) := by
  induction k with
  | zero =>
      refine af_mono ?_ hB
      intro p1 p2 h
      exact Or.inr (And.intro (Nat.zero_le _) h)
  | succ k ih =>
      refine af_mono ?_ (@af_addBucket B _ k T ih hT)
      intro p1 p2 hp
      rcases hp with hpL | hpR
      . exact Or.inl (And.intro (by omega) (And.intro (hpL.1.trans hpL.2.1.symm) hpL.2.2))
      . rcases hpR.2 with hlt | hge
        . exact Or.inl (And.intro (Nat.lt_succ_of_lt hlt.1) hlt.2)
        . exact Or.inr (And.intro (by have := hpR.1; have := hge.1; omega) hge.2)

/-- Product Dickson lemma: `AlmostFull R_B` lifts to `Prod Nat.le R_B` on `Prod Nat B`. -/
theorem af_nat_prod {B : Type} {R_B : B -> B -> Prop} (hB : AlmostFull R_B) :
    AlmostFull (fun p1 p2 : Prod Nat B => p1.1 <= p2.1 /\ R_B p1.2 p2.2) := by
  induction hB with
  | zt R_B hallB =>
      refine af_mono ?_ (af_pullback Prod.fst af_nat_le)
      intro p1 p2 h
      exact And.intro h (hallB p1.2 p2.2)
  | @sup R_B hrec ihB =>
      apply AlmostFull.sup
      intro a
      refine af_mono ?_ (af_addBuckets a.1 (ihB a.2) (AlmostFull.sup hrec))
      intro p1 p2 hp
      rcases hp with hpL | hpR
      . exact Or.inl (And.intro (by omega) hpL.2.2)
      . rcases hpR.2.2 with hr1 | hr2
        . exact Or.inl (And.intro hpR.2.1 hr1)
        . exact Or.inr (And.intro hpR.1 hr2)

/-- Constructive `AlmostFull` for componentwise multiset order `msLe` on `MS d`. -/
theorem af_msLe : (d : Nat) -> AlmostFull (msLe (d := d))
  | 0 => AlmostFull.zt (msLe (d := 0)) (fun _ _ i => Fin.elim0 i)
  | d + 1 => by
      let f : MS (d + 1) -> Prod Nat (MS d) := fun r => (r 0, fun i => r i.succ)
      refine af_mono ?_ (af_pullback f (af_nat_prod (af_msLe d)))
      intro r s h i
      cases i using Fin.cases with
      | zero => exact h.1
      | succ j => exact h.2 j

/-- Constructive `AlmostFull` for pair order `msPairLe` on `Prod (MS d) (MS d)`. -/
theorem af_msPairLe (d : Nat) : AlmostFull (msPairLe (d := d)) := by
  let f : Prod (MS d) (MS d) -> MS (d + d) := fun p i =>
    if h : i.val < d then p.1 (Fin.mk i.val h) else p.2 (Fin.mk (i.val - d) (by omega))
  refine af_mono ?_ (af_pullback f (af_msLe (d + d)))
  intro p q h
  constructor
  . intro i
    have hi := h (Fin.mk i.val (by omega))
    dsimp [f] at hi
    split at hi
    . exact hi
    . exfalso; omega
  . intro i
    have hi := h (Fin.mk (d + i.val) (by omega))
    dsimp [f] at hi
    split at hi
    . exfalso; omega
    . have heq : Fin.mk (d + i.val - d) (by omega) = i := Fin.ext (Nat.add_sub_cancel_left d i.val)
      rw [heq] at hi
      exact hi

/-- Helper: any good pair for `R \/ R a -` in `xs` lifts to a good pair for `R` in `a :: xs`. -/
theorem hasGoodPair_of_strengthen {A : Type} {R : A -> A -> Prop} {a : A} :
    (xs : List A) -> HasGoodPair (fun x y => R x y \/ R a x) xs -> HasGoodPair R (a :: xs)
  | [], h => False.elim h
  | x :: rest, Or.inl (Exists.intro y (And.intro hy hxy)) => by
      rcases hxy with hRxy | hRax
      . exact Or.inr (Or.inl (Exists.intro y (And.intro hy hRxy)))
      . exact Or.inl (Exists.intro x (And.intro List.mem_cons_self hRax))
  | x :: rest, Or.inr htail => by
      rcases hasGoodPair_of_strengthen rest htail with hex | hrest
      . match hex with
        | Exists.intro y (And.intro hy hRay) =>
          exact Or.inl (Exists.intro y (And.intro (List.mem_cons_of_mem x hy) hRay))
      . exact Or.inr (Or.inr hrest)

/-- Accessibility under `BadStep` transfers from `R` to `R \/ R a -` after fixing head `a`. -/
theorem acc_badStep_cons_of_strengthen {A : Type} {R : A -> A -> Prop} {a : A}
    (hAcc : forall rest : List A, Acc (BadStep (fun x y => R x y \/ R a x)) rest) :
    forall rest : List A, Acc (BadStep R) (a :: rest) := by
  intro rest
  induction (hAcc rest) with
  | intro r _ ih =>
      apply Acc.intro (a :: r)
      intro q hstep
      match hstep.2 with
      | Exists.intro x hq =>
          have hqcons : q = a :: (r ++ [x]) := by rw [hq]; rfl
          rw [hqcons]
          apply ih (r ++ [x])
          refine And.intro ?_ (Exists.intro x rfl)
          intro hg
          apply hstep.1
          rw [hqcons]
          exact hasGoodPair_of_strengthen (r ++ [x]) hg

/-- Every `AlmostFull` relation induces a `WellFounded` `BadStep` relation (zero choice). -/
theorem wf_badStep_of_almostFull {A : Type} {R : A -> A -> Prop} (haf : AlmostFull R) :
    WellFounded (BadStep R) := by
  induction haf with
  | zt R hall =>
      apply WellFounded.intro
      intro p
      cases p with
      | nil =>
          apply Acc.intro []
          intro q hstep
          match hstep.2 with
          | Exists.intro x hq =>
              rw [hq]
              apply Acc.intro ([] ++ [x])
              intro q' hstep'
              match hstep'.2 with
              | Exists.intro y hq' =>
                  exfalso
                  apply hstep'.1
                  rw [hq']
                  exact Or.inl (Exists.intro y (And.intro List.mem_cons_self (hall x y)))
      | cons a rest =>
          apply Acc.intro (a :: rest)
          intro q hstep
          match hstep.2 with
          | Exists.intro x hq =>
              exfalso
              apply hstep.1
              rw [hq]
              exact Or.inl (Exists.intro x (And.intro (by simp) (hall a x)))
  | @sup R _ ih =>
      apply WellFounded.intro
      intro p
      cases p with
      | nil =>
          apply Acc.intro []
          intro q hstep
          match hstep.2 with
          | Exists.intro a hq =>
              rw [hq]
              exact acc_badStep_cons_of_strengthen (fun r => (ih a).apply r) []
      | cons a rest =>
          exact acc_badStep_cons_of_strengthen (fun r => (ih a).apply r) rest

/-- Constructive Dickson's Lemma (`WellFounded` form) for `msLe`. -/
theorem dickson_msLe_wf (d : Nat) : WellFounded (BadStep (msLe (d := d))) :=
  wf_badStep_of_almostFull (af_msLe d)

/-- Constructive Dickson's Lemma (`WellFounded` form) for `msPairLe`. -/
theorem dickson_msPairLe_wf (d : Nat) : WellFounded (BadStep (msPairLe (d := d))) :=
  wf_badStep_of_almostFull (af_msPairLe d)

/-- Chronological prefix `[f 0, ..., f (n - 1)]` of an infinite sequence `f : Nat -> A`. -/
def prefixChrono {A : Type} (f : Nat -> A) : Nat -> List A
  | 0 => []
  | n + 1 => prefixChrono f n ++ [f n]

/-- Appending a singleton `[p]` creates a good pair iff `p` completes one or `xs` already had one. -/
theorem hasGoodPair_append_singleton_iff {A : Type} {R : A -> A -> Prop} {xs : List A} {p : A} :
    HasGoodPair R (xs ++ [p]) <->
      (Exists fun a => Membership.mem xs a /\ R a p) \/ HasGoodPair R xs := by
  induction xs with
  | nil =>
      simp only [List.nil_append, HasGoodPair, List.mem_nil_iff, false_and, exists_false, or_self]
  | cons a rest ih =>
      simp only [List.cons_append, HasGoodPair, ih, List.mem_cons]
      constructor
      . rintro (hex | hleft | hright)
        . match hex with
          | Exists.intro y (And.intro hy hRay) =>
            rcases List.mem_append.mp hy with hyr | hyp
            . exact Or.inr (Or.inl (Exists.intro y (And.intro hyr hRay)))
            . simp only [List.mem_cons, List.mem_nil_iff, or_false] at hyp
              rw [hyp] at hRay
              exact Or.inl (Exists.intro a (And.intro (Or.inl rfl) hRay))
        . match hleft with
          | Exists.intro b (And.intro hb hRbp) =>
            exact Or.inl (Exists.intro b (And.intro (Or.inr hb) hRbp))
        . exact Or.inr (Or.inr hright)
      . rintro (hex | hleft | hright)
        . match hex with
          | Exists.intro b (And.intro hb hRbp) =>
            rcases hb with rfl | hbr
            . exact Or.inl (Exists.intro p (And.intro (List.mem_append.mpr (Or.inr List.mem_cons_self)) hRbp))
            . exact Or.inr (Or.inl (Exists.intro b (And.intro hbr hRbp)))
        . match hleft with
          | Exists.intro y (And.intro hy hRay) =>
            exact Or.inl (Exists.intro y (And.intro (List.mem_append.mpr (Or.inl hy)) hRay))
        . exact Or.inr (Or.inr hright)

/-- Extracting `i < j` with `R (f i) (f j)` from `HasGoodPair R (prefixChrono f n)`. -/
theorem good_pair_indices_of_prefixChrono {A : Type} {R : A -> A -> Prop} {f : Nat -> A} :
    (n : Nat) -> HasGoodPair R (prefixChrono f n) ->
      Exists fun i => Exists fun j => i < j /\ R (f i) (f j) := by
  have hmem : forall (m : Nat) (y : A),
      Membership.mem (prefixChrono f m) y -> Exists fun j => j < m /\ f j = y := by
    intro m
    induction m with
    | zero => intro y hy; simp [prefixChrono] at hy
    | succ m ih =>
        intro y hy
        simp only [prefixChrono] at hy
        rcases List.mem_append.mp hy with hy1 | hy2
        . match ih y hy1 with
          | Exists.intro j (And.intro hjm heq) => exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hjm) heq)
        . simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy2
          exact Exists.intro m (And.intro (Nat.lt_succ_self m) hy2.symm)
  intro n
  induction n with
  | zero => intro h; exact False.elim h
  | succ n ih =>
      intro h
      rcases hasGoodPair_append_singleton_iff.mp h with hex | hprev
      . match hex with
        | Exists.intro a (And.intro ha hRa) =>
          match hmem n a ha with
          | Exists.intro i (And.intro hin heq) =>
            rw [<- heq] at hRa
            exact Exists.intro i (Exists.intro n (And.intro hin hRa))
      . exact ih hprev

/-- Constructive Dickson's Lemma (`Nat -> A` sequence form) from `WellFounded (BadStep R)`. -/
theorem dickson_seq_of_wf {A : Type} {R : A -> A -> Prop} [DecidableRel R]
    (hwf : WellFounded (BadStep R)) (f : Nat -> A) :
    Exists fun i => Exists fun j => i < j /\ R (f i) (f j) := by
  have hprefix : Exists fun n : Nat => HasGoodPair R (prefixChrono f n) := by
    have haux : forall xs : List A, forall n : Nat,
        xs = prefixChrono f n -> Not (HasGoodPair R xs) ->
        Exists fun m : Nat => HasGoodPair R (prefixChrono f m) := by
      intro xs
      induction xs using hwf.induction with
      | h xs ih =>
          intro n heq hbad
          by_cases hg1 : HasGoodPair R (prefixChrono f (n + 1))
          . exact Exists.intro (n + 1) hg1
          . have hstep : BadStep R (prefixChrono f (n + 1)) xs :=
              And.intro hg1 (Exists.intro (f n) (by rw [heq]; rfl))
            exact ih (prefixChrono f (n + 1)) hstep (n + 1) rfl hg1
    by_cases h0 : HasGoodPair R (prefixChrono f 0)
    . exact Exists.intro 0 h0
    . exact haux [] 0 rfl h0
  match hprefix with
  | Exists.intro n hn => exact good_pair_indices_of_prefixChrono n hn

/-- Constructive finite-dimensional Dickson's Lemma on `MS d` (`0` choice). -/
theorem dickson_msLe_seq {d : Nat} (f : Nat -> MS d) :
    Exists fun i => Exists fun j => i < j /\ msLe (f i) (f j) :=
  dickson_seq_of_wf (dickson_msLe_wf d) f

/-- Constructive finite-dimensional Dickson's Lemma on `Prod (MS d) (MS d)` (`0` choice). -/
theorem dickson_msPairLe_seq {d : Nat} (f : Nat -> Prod (MS d) (MS d)) :
    Exists fun i => Exists fun j => i < j /\ msPairLe (f i) (f j) :=
  dickson_seq_of_wf (dickson_msPairLe_wf d) f

/-! ## Section 4: Constructive Finite-Branching Koenig's Lemma & Tree Bounds -/

/-- A non-empty finite path starting at `root` along a finite-branching `children` map. -/
inductive ValidBranch {A : Type} (children : A -> List A) : A -> List A -> Prop where
  | single (u : A) : ValidBranch children u [u]
  | step {u c : A} {p : List A} :
      Membership.mem (children u) c -> ValidBranch children c p -> ValidBranch children u (u :: p)

/-- All branches starting at `root` have length at most `bound + 1`. -/
def BoundedDepth {A : Type} (children : A -> List A) (root : A) (bound : Nat) : Prop :=
  forall p : List A, ValidBranch children root p -> p.length <= bound + 1

/-- Every `ValidBranch` is non-empty (`p.length >= 1`). -/
theorem validBranch_nonempty {A : Type} {children : A -> List A} {u : A} {p : List A}
    (hb : ValidBranch children u p) : 1 <= p.length := by
  cases hb with
  | single _ => simp
  | step _ _ => simp

/-- Maximum of a list of natural numbers (0 if empty). -/
def listNatMax : List Nat -> Nat
  | [] => 0
  | x :: xs => max x (listNatMax xs)

/-- Every element of `xs` is at most `listNatMax xs`. -/
theorem le_listNatMax {x : Nat} {xs : List Nat} (hx : Membership.mem xs x) : x <= listNatMax xs := by
  induction xs with
  | nil => simp at hx
  | cons a rest ih =>
      rcases List.mem_cons.mp hx with rfl | hr
      . exact Nat.le_max_left _ _
      . exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

/-- Constructive Koenig's Lemma (forward): `Acc` in a finite-branching tree implies `BoundedDepth`. -/
theorem acc_implies_boundedDepth {A : Type} (children : A -> List A) {root : A}
    (hacc : Acc (fun c p => Membership.mem (children p) c) root) :
    Exists fun D : Nat => BoundedDepth children root D := by
  induction hacc with
  | intro u _ ih =>
      have hexList : (cs : List A) -> (forall c, Membership.mem cs c ->
          Exists fun D : Nat => BoundedDepth children c D) ->
          Exists fun M : Nat => forall c, Membership.mem cs c ->
            forall p, ValidBranch children c p -> p.length <= M + 1 := by
        intro cs
        induction cs with
        | nil =>
            intro _
            refine Exists.intro 0 ?_
            intro c hc
            simp at hc
        | cons c rest ihc =>
            intro hall
            match hall c List.mem_cons_self, ihc (fun b hb => hall b (List.mem_cons_of_mem c hb)) with
            | Exists.intro Dc hDc, Exists.intro Mr hMr =>
              refine Exists.intro (max Dc Mr) ?_
              intro x hx p hp
              rcases List.mem_cons.mp hx with rfl | hxr
              . exact Nat.le_trans (hDc p hp) (Nat.add_le_add_right (Nat.le_max_left _ _) 1)
              . exact Nat.le_trans (hMr x hxr p hp) (Nat.add_le_add_right (Nat.le_max_right _ _) 1)
      match hexList (children u) (fun c hc => ih c hc) with
      | Exists.intro M hM =>
        refine Exists.intro (M + 1) ?_
        intro p hp
        cases hp with
        | single _ => simp
        | step hc hsub =>
            simp only [List.length_cons]
            exact Nat.add_le_add_right (hM _ hc _ hsub) 1

/-- Constructive Koenig's Lemma (converse): `BoundedDepth` implies `Acc`. -/
theorem boundedDepth_implies_acc {A : Type} (children : A -> List A) :
    (D : Nat) -> {root : A} -> BoundedDepth children root D ->
      Acc (fun c p => Membership.mem (children p) c) root
  | 0, root, hbd => Acc.intro root fun c hc => by
      have hlen := hbd [root, c] (ValidBranch.step hc (ValidBranch.single c))
      simp at hlen
  | D + 1, root, hbd => Acc.intro root fun c hc => by
      apply boundedDepth_implies_acc children D
      intro p hp
      have hlen := hbd (root :: p) (ValidBranch.step hc hp)
      simp only [List.length_cons] at hlen
      omega

/-- Constructive finite-branching Koenig equivalence (`0` choice). -/
theorem acc_iff_boundedDepth {A : Type} (children : A -> List A) (root : A) :
    Acc (fun c p => Membership.mem (children p) c) root <->
      Exists fun D : Nat => BoundedDepth children root D :=
  Iff.intro (acc_implies_boundedDepth children)
    (fun h => match h with | Exists.intro D hD => boundedDepth_implies_acc children D hD)

/-- Finite-branching accessibility precludes any infinite branch (`0` choice). -/
theorem no_infinite_branch_of_acc {A : Type} (children : A -> List A) {root : A}
    (hacc : Acc (fun c p => Membership.mem (children p) c) root) :
    Not (Exists fun f : Nat -> A =>
      f 0 = root /\ forall n : Nat, Membership.mem (children (f n)) (f (n + 1))) := by
  intro hex
  match hex with
  | Exists.intro f (And.intro h0 hstep) =>
  have hbranch : (k : Nat) -> (start : Nat) ->
      Exists fun p : List A => p.length = k + 1 /\ ValidBranch children (f start) p := by
    intro k
    induction k with
    | zero => intro s; exact Exists.intro [f s] (And.intro rfl (ValidBranch.single (f s)))
    | succ k ih =>
        intro s
        match ih (s + 1) with
        | Exists.intro p (And.intro hlen hp) =>
          refine Exists.intro (f s :: p) (And.intro (by simp [hlen]) ?_)
          exact ValidBranch.step (hstep s) hp
  match acc_implies_boundedDepth children hacc with
  | Exists.intro D hbd =>
    match hbranch (D + 1) 0 with
    | Exists.intro p (And.intro hlen hp) =>
      rw [h0] at hp
      have hle := hbd p hp
      omega

/-- Explicit finite computation tree over node labels `A`. -/
inductive FinTree (A : Type) : Type where
  | node : A -> List (FinTree A) -> FinTree A

mutual
  /-- Depth of a finite tree (`0` for a leaf). -/
  def FinTree.depth {A : Type} : FinTree A -> Nat
    | FinTree.node _ sub =>
        match sub with
        | [] => 0
        | _ => 1 + FinTree.listMaxDepth sub

  /-- Maximum depth across a list of finite trees (`0` if empty). -/
  def FinTree.listMaxDepth {A : Type} : List (FinTree A) -> Nat
    | [] => 0
    | t :: ts => max t.depth (FinTree.listMaxDepth ts)
end

/-- Collect all leaf labels of a `FinTree`. -/
def FinTree.leaves {A : Type} : FinTree A -> List A
  | FinTree.node a [] => [a]
  | FinTree.node _ sub => (sub.map FinTree.leaves).flatten

/-- Leaf membership inside a non-empty child list `FinTree.node a ts`. -/
theorem mem_leaves_node_of_ne_nil {A : Type} {a : A} {ts : List (FinTree A)}
    (hne : Ne ts []) {leaf : A}
    (hmem : Membership.mem (FinTree.leaves (FinTree.node a ts)) leaf) :
    Exists fun t => Membership.mem ts t /\ Membership.mem (FinTree.leaves t) leaf := by
  cases ts with
  | nil => exact False.elim (hne rfl)
  | cons t rest =>
      simp only [FinTree.leaves, List.mem_flatten, List.mem_map] at hmem
      match hmem with
      | Exists.intro ls (And.intro (Exists.intro sub (And.intro hsub hls)) hl) =>
        rw [<- hls] at hl
        exact Exists.intro sub (And.intro hsub hl)

/-- Construct a finite tree up to depth fuel `D` from a finite-branching `children` map. -/
def buildFinTreeFuel {A : Type} (children : A -> List A) : Nat -> A -> FinTree A
  | 0, u => FinTree.node u []
  | D + 1, u => FinTree.node u ((children u).map (buildFinTreeFuel children D))

/-- When `BoundedDepth children root D` holds, `buildFinTreeFuel` truncates no non-empty child list. -/
theorem buildFinTreeFuel_exact_leaves {A : Type} (children : A -> List A) :
    (D : Nat) -> {u : A} -> BoundedDepth children u D ->
      forall leaf : A, Membership.mem (FinTree.leaves (buildFinTreeFuel children D u)) leaf ->
        children leaf = []
  | 0, u, hbd, leaf, hleaf => by
      simp only [buildFinTreeFuel, FinTree.leaves, List.mem_cons, List.mem_nil_iff, or_false] at hleaf
      rw [hleaf]
      cases hc : children u with
      | nil => rfl
      | cons c _ =>
          have hlen := hbd [u, c] (ValidBranch.step (by rw [hc]; exact List.mem_cons_self) (ValidBranch.single c))
          simp at hlen
  | D + 1, u, hbd, leaf, hleaf => by
      simp only [buildFinTreeFuel] at hleaf
      cases hcs : children u with
      | nil =>
          simp only [hcs, List.map_nil, FinTree.leaves, List.mem_cons, List.mem_nil_iff, or_false] at hleaf
          rw [hleaf]
          exact hcs
      | cons c rest =>
          rw [hcs] at hleaf
          have hne : Ne ((c :: rest).map (buildFinTreeFuel children D)) [] := by simp
          match mem_leaves_node_of_ne_nil hne hleaf with
          | Exists.intro t (And.intro ht hmem) =>
            match List.mem_map.mp ht with
            | Exists.intro ch (And.intro hch hteq) =>
              rw [<- hteq] at hmem
              have hbd_ch : BoundedDepth children ch D := by
                intro p hp
                have hch_mem : Membership.mem (children u) ch := by rw [hcs]; exact hch
                have hlen := hbd (u :: p) (ValidBranch.step hch_mem hp)
                simp only [List.length_cons] at hlen
                omega
              exact buildFinTreeFuel_exact_leaves children D hbd_ch leaf hmem

/-! ## Section 5: Congruences on `MS d` and Finite-Basis Theorem (`Prop 1` / `Prop 2.2`) -/

/-- An additive congruence relation on `MS d`. -/
structure IsMSCongruence {d : Nat} (rho : MS d -> MS d -> Prop) : Prop where
  -- Reflexivity of the congruence.
  refl : forall r, rho r r
  -- Symmetry of the congruence.
  symm : forall {r s}, rho r s -> rho s r
  -- Transitivity of the congruence.
  trans : forall {r s t}, rho r s -> rho s t -> rho r t
  -- Compatibility with multiset addition.
  add_compat : forall {r s} (w : MS d), rho r s -> rho (msAdd r w) (msAdd s w)

/-- Least additive congruence generated by a relation `B : MS d -> MS d -> Prop`. -/
inductive CongClosure {d : Nat} (B : MS d -> MS d -> Prop) : MS d -> MS d -> Prop where
  | base {r s : MS d} : B r s -> CongClosure B r s
  | refl (r : MS d) : CongClosure B r r
  | symm {r s : MS d} : CongClosure B r s -> CongClosure B s r
  | trans {r s t : MS d} : CongClosure B r s -> CongClosure B s t -> CongClosure B r t
  | add_right {r s : MS d} (w : MS d) :
      CongClosure B r s -> CongClosure B (msAdd r w) (msAdd s w)

/-- `CongClosure B` is always an additive congruence on `MS d`. -/
theorem congClosure_isMSCongruence {d : Nat} (B : MS d -> MS d -> Prop) :
    IsMSCongruence (CongClosure B) where
  refl := CongClosure.refl
  symm := CongClosure.symm
  trans := CongClosure.trans
  add_compat := CongClosure.add_right

/-- A pair `(r, s)` is a minimal non-identity basis element of `rho` w.r.t. `msPairLe`. -/
def IsMinimalBasisPair {d : Nat} (rho : MS d -> MS d -> Prop) (p : Prod (MS d) (MS d)) : Prop :=
  rho p.1 p.2 /\ Ne p.1 p.2 /\
    forall q : Prod (MS d) (MS d), rho q.1 q.2 -> Ne q.1 q.2 -> msPairLe q p -> q = p

/-- Every non-identity pair in `rho` bounds a minimal non-identity basis pair below it. -/
theorem exists_minimalBasisPair_le {d : Nat} (rho : MS d -> MS d -> Prop) :
    forall s0 : MS d, forall r s : MS d, msAdd r s = s0 -> rho r s -> Ne r s ->
      Exists fun p : Prod (MS d) (MS d) => IsMinimalBasisPair rho p /\ msPairLe p (r, s) := by
  intro s0
  induction s0 using msLtCL_wf.induction with
  | h s0 ih =>
      intro r s hsum hrs hne
      by_cases hmin : IsMinimalBasisPair rho (r, s)
      . exact Exists.intro (r, s) (And.intro hmin (And.intro (msLe_refl r) (msLe_refl s)))
      . have hnot : Exists fun q : Prod (MS d) (MS d) =>
            rho q.1 q.2 /\ Ne q.1 q.2 /\ msPairLe q (r, s) /\ Ne q (r, s) := by
          refine Classical.byContradiction fun hnone => hmin ?_
          refine And.intro hrs (And.intro hne ?_)
          intro q hq hqne hqle
          exact Classical.byContradiction fun hqeq =>
            hnone (Exists.intro q (And.intro hq (And.intro hqne (And.intro hqle hqeq))))
        match hnot with
        | Exists.intro q (And.intro hq (And.intro hqne (And.intro hqle hqneq))) =>
          have hsum_lt : msLtCL (msAdd q.1 q.2) s0 := by
            rw [<- hsum]
            refine msLtCL_of_le_ne (msAdd_le_add hqle.1 hqle.2) ?_
            intro heq
            apply hqneq
            have h1 : q.1 = r := msLe_antisymm hqle.1 (fun i => by
              have hi := congrFun heq i
              simp only [msAdd] at hi
              have h2 : q.2 i <= s i := hqle.2 i
              omega)
            have h2 : q.2 = s := msLe_antisymm hqle.2 (fun i => by
              have hi := congrFun heq i
              simp only [msAdd] at hi
              have h1i : q.1 i <= r i := hqle.1 i
              omega)
            exact Prod.ext h1 h2
          match ih (msAdd q.1 q.2) hsum_lt q.1 q.2 rfl hq hqne with
          | Exists.intro m (And.intro hm hmle) =>
            exact Exists.intro m (And.intro hm (And.intro (msLe_trans hmle.1 hqle.1) (msLe_trans hmle.2 hqle.2)))

/-- `Prop 1` (`Prop 2.2`): Every congruence `rho` on `MS d` is generated by its minimal basis. -/
theorem prop2_2_minimal_basis_generates {d : Nat} {rho : MS d -> MS d -> Prop}
    (hcong : IsMSCongruence rho) :
    forall r s : MS d, rho r s ->
      CongClosure (fun a b => IsMinimalBasisPair rho (a, b)) r s := by
  let B := fun a b : MS d => IsMinimalBasisPair rho (a, b)
  have hgen : forall sum0 : MS d, forall r s : MS d,
      msAdd r s = sum0 -> rho r s -> CongClosure B r s := by
    intro sum0
    induction sum0 using msLtCL_wf.induction with
    | h sum0 ih =>
        intro r s hsum hrs
        by_cases heq : r = s
        . rw [heq]; exact CongClosure.refl s
        . match exists_minimalBasisPair_le rho sum0 r s hsum hrs heq with
          | Exists.intro m (And.intro hm hmle) =>
            have hm_base : CongClosure B m.1 m.2 := CongClosure.base hm
            rcases msLtCL_trichotomy m.1 m.2 with hlt | hmeq | hgt
            . let sb := msAdd (msSub s m.2) m.1
              have hstep_cong : CongClosure B sb s := by
                have hc := CongClosure.add_right (msSub s m.2) hm_base
                rw [msAdd_comm m.1 (msSub s m.2), msAdd_comm m.2 (msSub s m.2),
                    msSub_add_eq_of_le hmle.2] at hc
                exact hc
              have hsb_rho : rho r sb := by
                have h1 : rho (msAdd m.1 (msSub s m.2)) (msAdd m.2 (msSub s m.2)) :=
                  hcong.add_compat (msSub s m.2) hm.1
                rw [msAdd_comm m.1 (msSub s m.2), msAdd_comm m.2 (msSub s m.2),
                    msSub_add_eq_of_le hmle.2] at h1
                exact hcong.trans hrs (hcong.symm h1)
              have hsum_lt : msLtCL (msAdd r sb) sum0 := by
                rw [<- hsum]
                exact msLtCL_add_left r (msLtCL_reduce_step hmle.2 hlt)
              exact CongClosure.trans (ih (msAdd r sb) hsum_lt r sb rfl hsb_rho) hstep_cong
            . exact False.elim (hm.2.1 hmeq)
            . let rb := msAdd (msSub r m.1) m.2
              have hstep_cong : CongClosure B r rb := by
                have hc := CongClosure.add_right (msSub r m.1) (CongClosure.symm hm_base)
                rw [msAdd_comm m.2 (msSub r m.1), msAdd_comm m.1 (msSub r m.1),
                    msSub_add_eq_of_le hmle.1] at hc
                exact CongClosure.symm hc
              have hrb_rho : rho rb s := by
                have h1 : rho (msAdd m.1 (msSub r m.1)) (msAdd m.2 (msSub r m.1)) :=
                  hcong.add_compat (msSub r m.1) hm.1
                rw [msAdd_comm m.1 (msSub r m.1), msAdd_comm m.2 (msSub r m.1),
                    msSub_add_eq_of_le hmle.1] at h1
                exact hcong.trans (hcong.symm h1) hrs
              have hsum_lt : msLtCL (msAdd rb s) sum0 := by
                rw [<- hsum]
                exact msLtCL_add_right s (msLtCL_reduce_step hmle.1 hgt)
              exact CongClosure.trans hstep_cong (ih (msAdd rb s) hsum_lt rb s rfl hrb_rho)
  intro r s hrs
  exact hgen (msAdd r s) r s rfl hrs

/-- Finiteness of the minimal basis (`Prop 1` / `Prop 2.2`): no infinite sequence of distinct
    minimal basis pairs exists (proved constructively via Dickson's Lemma, `0` choice). -/
theorem prop2_2_minimal_basis_no_infinite_seq {d : Nat} (rho : MS d -> MS d -> Prop) :
    Not (Exists fun f : Nat -> Prod (MS d) (MS d) =>
      (forall i : Nat, IsMinimalBasisPair rho (f i)) /\
      (forall i j : Nat, i < j -> Ne (f i) (f j))) := by
  intro hex
  match hex with
  | Exists.intro f (And.intro hmin hdistinct) =>
    match dickson_msPairLe_seq f with
    | Exists.intro i (Exists.intro j (And.intro hij hle)) =>
      have hmi := hmin i
      have hmj := hmin j
      have heq := hmj.2.2 (f i) hmi.1 hmi.2.1 hle
      exact hdistinct i j hij heq

end PNP.LomazovaBJ22
