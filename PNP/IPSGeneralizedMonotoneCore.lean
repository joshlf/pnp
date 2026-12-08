/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Sort
import PNP.IPSWireEliminationSwitching
import PNP.IPSSuperlinearTC0WireLowerBound

/-!
# Generalized Monotone (Unate) Functions, Depth-One Gates, and Partial Restrictions

This module builds the deterministic Boolean-function and restriction foundation for proving the
bottom-layer random-restriction lemma of Impagliazzo, Paturi, and Saks (*Size-depth tradeoffs for
threshold circuits*, STOC 1993, `doi:10.1145/167088.167233`; *SIAM J. Comput.* 26(3):693–715,
1997, `doi:10.1137/S0097539792282965`).

1. **Generalized monotone (unate) functions (`Section 1`).** A `GenMonotoneFn n` packages a
   Boolean function `eval : (Fin n → Bool) → Bool`, a finite support `supp : Finset (Fin n)`, and
   a polarity vector `pol : Fin n → Bool` such that `eval` is monotone with respect to the
   polarity-directed preorder `PolLeOn supp pol` on `supp`. This single condition encodes both
   locality (insensitivity outside `supp`) and unateness (coordinate `i` is increasing if
   `pol i = true` and decreasing if `pol i = false`). We characterize constancy via the two
   extremal inputs `allDown` and `allUp` and prove closure under coordinate fixing (`fixCoord`).
2. **Threshold gates and depth-one circuit layers (`Section 2`).** Every arbitrary-weight linear
   threshold function `thrFn W θ` is generalized monotone (`thrGenMonotone`) with support
   `{i | W i ≠ 0}` and polarity `i ↦ decide (0 < W i)`. Consequently, the depth-one gates of any
   `Circuit n` form a finite family of generalized monotone functions (`depthOneFamily`) whose
   total support size is at most `C.wires` (`depthOneFamily_total_wires_le`).
3. **Partial restrictions, parity embeddings, and literal collapse (`Section 3`).** A partial
   restriction `ρ : PartialRestr n` (`Fin n → Option Bool`) embeds into the circuit literal
   interface as a parity restriction `restrToLit ρ : Fin n → Lit (freeVars ρ).card`
   (`restrToLit_isParityRestriction`). Every generalized monotone function that is constant on `ρ`
   or retains at most one free support variable after fixing a deleted subset `D ⊆ freeVars ρ`
   becomes a literal under `restrToLit (fixSubset ρ D)` (`literal_on_fixSubset_of_keep_one`).

All definitions and proofs in this module rely only on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

set_option autoImplicit false

namespace PNP.IPSGeneralizedMonotoneCore

open PNP.ThresholdGateRestrictionCore
open PNP.IPSWireEliminationSwitching
open PNP.IPSSuperlinearTC0WireLowerBound

/-! ## Section 1: Polarity-Directed Order and Generalized Monotone Functions -/

section GenMonotone

variable {n : Nat}

/-- Polarity-directed preorder on `Fin n → Bool` restricted to a coordinate support `supp`.
We have `PolLeOn supp pol x y` when, for every coordinate `i ∈ supp`, whenever `x i` points in
the upward polarity direction `pol i`, so does `y i`. -/
def PolLeOn (supp : Finset (Fin n)) (pol : Fin n → Bool) (x y : Fin n → Bool) : Prop :=
  ∀ i ∈ supp, x i = pol i → y i = pol i

/-- Reflexivity of `PolLeOn`. -/
theorem polLeOn_refl (supp : Finset (Fin n)) (pol : Fin n → Bool) (x : Fin n → Bool) :
    PolLeOn supp pol x x :=
  fun _ _ hx => hx

/-- Transitivity of `PolLeOn`. -/
theorem polLeOn_trans {supp : Finset (Fin n)} {pol : Fin n → Bool} {x y z : Fin n → Bool}
    (hxy : PolLeOn supp pol x y) (hyz : PolLeOn supp pol y z) : PolLeOn supp pol x z :=
  fun i hi hx => hyz i hi (hxy i hi hx)

/-- Pointwise agreement on `supp` implies `PolLeOn` in both directions. -/
theorem polLeOn_of_eqOn {supp : Finset (Fin n)} {pol : Fin n → Bool} {x y : Fin n → Bool}
    (h : ∀ i ∈ supp, x i = y i) : PolLeOn supp pol x y :=
  fun i hi hx => (h i hi).symm.trans hx

/-- Shrinking the support weakens `PolLeOn`. -/
theorem polLeOn_mono_supp {s t : Finset (Fin n)} {pol : Fin n → Bool} {x y : Fin n → Bool}
    (hst : s ⊆ t) (h : PolLeOn t pol x y) : PolLeOn s pol x y :=
  fun i hi hx => h i (hst hi) hx

/-- A generalized monotone (unate) Boolean function on `n` inputs, together with its support
`supp` and coordinate polarity `pol`. The single field `mono` implies both unateness on `supp`
and insensitivity to coordinates outside `supp`. -/
structure GenMonotoneFn (n : Nat) : Type where
  -- The underlying Boolean function.
  eval : (Fin n → Bool) → Bool
  -- The finite set of coordinates on which `eval` may depend.
  supp : Finset (Fin n)
  -- Polarity of each coordinate: `true` for increasing, `false` for decreasing.
  pol : Fin n → Bool
  -- Polarity-directed monotonicity (and locality) on `supp`.
  mono : ∀ x y : Fin n → Bool, PolLeOn supp pol x y → eval x = true → eval y = true

/-- Contrapositive monotonicity for `GenMonotoneFn`: `false` propagates downward. -/
theorem GenMonotoneFn.mono_false (f : GenMonotoneFn n) {x y : Fin n → Bool}
    (hxy : PolLeOn f.supp f.pol x y) (hy : f.eval y = false) : f.eval x = false := by
  cases hx : f.eval x with
  | false => rfl
  | true =>
    have := f.mono x y hxy hx
    rw [hy] at this
    exact Bool.noConfusion this

/-- Locality: a generalized monotone function depends only on coordinates in `f.supp`. -/
theorem GenMonotoneFn.eval_congr (f : GenMonotoneFn n) {x y : Fin n → Bool}
    (h : ∀ i ∈ f.supp, x i = y i) : f.eval x = f.eval y := by
  cases hx : f.eval x with
  | true => exact (f.mono x y (polLeOn_of_eqOn h) hx).symm
  | false => exact (f.mono_false (polLeOn_of_eqOn fun i hi => (h i hi).symm) hx).symm

/-- The all-down assignment relative to polarity `pol`: every coordinate is set to `!pol i`. -/
def allDown (pol : Fin n → Bool) : Fin n → Bool :=
  fun i => !(pol i)

/-- The all-up assignment relative to polarity `pol`: every coordinate is set to `pol i`. -/
def allUp (pol : Fin n → Bool) : Fin n → Bool :=
  fun i => pol i

/-- Every input lies polarity-above `allDown pol`. -/
theorem polLeOn_allDown (supp : Finset (Fin n)) (pol : Fin n → Bool) (x : Fin n → Bool) :
    PolLeOn supp pol (allDown pol) x := by
  intro i _ hx
  exfalso
  unfold allDown at hx
  cases hp : pol i <;> simp [hp] at hx

/-- Every input lies polarity-below `allUp pol`. -/
theorem polLeOn_allUp (supp : Finset (Fin n)) (pol : Fin n → Bool) (x : Fin n → Bool) :
    PolLeOn supp pol x (allUp pol) :=
  fun _ _ _ => rfl

/-- If `f` evaluates to `true` at `allDown f.pol`, then `f` is identically `true`. -/
theorem GenMonotoneFn.eval_eq_true_of_allDown (f : GenMonotoneFn n)
    (h : f.eval (allDown f.pol) = true) (x : Fin n → Bool) : f.eval x = true :=
  f.mono (allDown f.pol) x (polLeOn_allDown f.supp f.pol x) h

/-- If `f` evaluates to `false` at `allUp f.pol`, then `f` is identically `false`. -/
theorem GenMonotoneFn.eval_eq_false_of_allUp (f : GenMonotoneFn n)
    (h : f.eval (allUp f.pol) = false) (x : Fin n → Bool) : f.eval x = false :=
  f.mono_false (polLeOn_allUp f.supp f.pol x) h

/-- A generalized monotone function is constant iff it takes the same value at `allDown` and
`allUp`. -/
theorem GenMonotoneFn.isConst_iff_allDown_eq_allUp (f : GenMonotoneFn n) :
    (∃ c : Bool, ∀ x, f.eval x = c) ↔ f.eval (allDown f.pol) = f.eval (allUp f.pol) := by
  constructor
  · rintro ⟨c, hc⟩
    rw [hc (allDown f.pol), hc (allUp f.pol)]
  · intro heq
    cases hd : f.eval (allDown f.pol) with
    | true => exact ⟨true, f.eval_eq_true_of_allDown hd⟩
    | false =>
      rw [hd] at heq
      exact ⟨false, f.eval_eq_false_of_allUp heq.symm⟩

/-- A generalized monotone function is non-constant iff it evaluates to `false` at `allDown` and
`true` at `allUp`. -/
theorem GenMonotoneFn.nonConst_iff (f : GenMonotoneFn n) :
    (¬ ∃ c : Bool, ∀ x, f.eval x = c) ↔
      f.eval (allDown f.pol) = false ∧ f.eval (allUp f.pol) = true := by
  rw [f.isConst_iff_allDown_eq_allUp]
  constructor
  · intro hne
    cases hd : f.eval (allDown f.pol) with
    | true =>
      have hu := f.eval_eq_true_of_allDown hd (allUp f.pol)
      exact absurd (hd.trans hu.symm) hne
    | false =>
      cases hu : f.eval (allUp f.pol) with
      | true => exact ⟨rfl, rfl⟩
      | false => exact absurd (hd.trans hu.symm) hne
  · rintro ⟨hd, hu⟩ heq
    rw [hd, hu] at heq
    exact Bool.noConfusion heq

/-- A generalized monotone function with empty support is constant. -/
theorem GenMonotoneFn.isConst_of_supp_empty (f : GenMonotoneFn n) (h : f.supp = ∅) :
    ∃ c : Bool, ∀ x, f.eval x = c := by
  rw [f.isConst_iff_allDown_eq_allUp]
  apply f.eval_congr
  intro i hi
  rw [h] at hi
  exact absurd hi (Finset.notMem_empty i)

/-- Every non-constant generalized monotone function has nonempty support. -/
theorem GenMonotoneFn.supp_nonempty_of_nonConst (f : GenMonotoneFn n)
    (hd : f.eval (allDown f.pol) = false) (hu : f.eval (allUp f.pol) = true) :
    f.supp.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨c, hc⟩ := f.isConst_of_supp_empty hemp
  have h1 := hc (allDown f.pol)
  have h2 := hc (allUp f.pol)
  rw [hd] at h1
  rw [hu] at h2
  rw [← h1] at h2
  exact Bool.noConfusion h2

/-- Fixing coordinate `i` of a generalized monotone function `f` to `b` produces a generalized
monotone function supported on `f.supp.erase i` with the same polarity vector. -/
def GenMonotoneFn.fixCoord (f : GenMonotoneFn n) (i : Fin n) (b : Bool) : GenMonotoneFn n where
  eval x := f.eval (Function.update x i b)
  supp := f.supp.erase i
  pol := f.pol
  mono x y hxy hx := by
    apply f.mono (Function.update x i b) (Function.update y i b) _ hx
    intro j hj hxj
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hxj ⊢
      exact hxj
    · simp only [Function.update_of_ne hji] at hxj ⊢
      exact hxy j (Finset.mem_erase.mpr ⟨hji, hj⟩) hxj

/-- Evaluation equation for `GenMonotoneFn.fixCoord`. -/
@[simp] theorem GenMonotoneFn.fixCoord_eval (f : GenMonotoneFn n) (i : Fin n) (b : Bool)
    (x : Fin n → Bool) : (f.fixCoord i b).eval x = f.eval (Function.update x i b) :=
  rfl

/-- Support equation for `GenMonotoneFn.fixCoord`. -/
@[simp] theorem GenMonotoneFn.fixCoord_supp (f : GenMonotoneFn n) (i : Fin n) (b : Bool) :
    (f.fixCoord i b).supp = f.supp.erase i :=
  rfl

/-- Polarity equation for `GenMonotoneFn.fixCoord`. -/
@[simp] theorem GenMonotoneFn.fixCoord_pol (f : GenMonotoneFn n) (i : Fin n) (b : Bool) :
    (f.fixCoord i b).pol = f.pol :=
  rfl

/-- Fixing coordinate `i` downward lies below fixing coordinate `i` upward. -/
theorem GenMonotoneFn.fixCoord_down_le_up (f : GenMonotoneFn n) (i : Fin n) (x : Fin n → Bool)
    (h : (f.fixCoord i !(f.pol i)).eval x = true) :
    (f.fixCoord i (f.pol i)).eval x = true := by
  apply f.mono (Function.update x i !(f.pol i)) (Function.update x i (f.pol i)) _ h
  intro j _ hxj
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hji] at hxj ⊢
    exact hxj

end GenMonotone

/-! ## Section 2: Threshold Functions and Depth-One Circuit Layers -/

section ThresholdAndDepthOne

variable {n : Nat}

/-- The support of a linear threshold weight vector `W`: all coordinates with nonzero weight. -/
def thrSupp (W : Fin n → Int) : Finset (Fin n) :=
  Finset.univ.filter fun i => W i ≠ 0

/-- The monotonicity polarity of a linear threshold weight vector `W`: `true` when `W i > 0`
and `false` otherwise. -/
def thrPol (W : Fin n → Int) (i : Fin n) : Bool :=
  decide (0 < W i)

/-- Polarity-directed monotonicity of `linForm W`: moving upward in `PolLeOn (thrSupp W) (thrPol W)`
cannot decrease `linForm W`. -/
theorem linForm_mono_of_polLeOn (W : Fin n → Int) {x y : Fin n → Bool}
    (hxy : PolLeOn (thrSupp W) (thrPol W) x y) : linForm W x ≤ linForm W y := by
  unfold linForm
  apply Finset.sum_le_sum
  intro i _
  rcases lt_trichotomy (W i) 0 with hneg | hzero | hpos
  · have hmem : i ∈ thrSupp W := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg.ne⟩
    have hpol : thrPol W i = false := decide_eq_false (not_lt.mpr hneg.le)
    cases hx : x i with
    | false =>
      have hy : y i = false := by
        have := hxy i hmem (hx.trans hpol.symm)
        exact this.trans hpol
      simp [hy]
    | true =>
      cases hy : y i <;> simp [hneg.le]
  · simp [hzero]
  · have hmem : i ∈ thrSupp W := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos.ne'⟩
    have hpol : thrPol W i = true := decide_eq_true hpos
    cases hx : x i with
    | false =>
      cases hy : y i <;> simp [hpos.le]
    | true =>
      have hy : y i = true := by
        have := hxy i hmem (hx.trans hpol.symm)
        exact this.trans hpol
      simp [hy]

/-- Every arbitrary-weight linear threshold function `thrFn W θ` is generalized monotone on
`thrSupp W` with polarity `thrPol W`. -/
def thrGenMonotone (W : Fin n → Int) (θ : Int) : GenMonotoneFn n where
  eval := thrFn W θ
  supp := thrSupp W
  pol := thrPol W
  mono x y hxy hx := by
    unfold thrFn at hx ⊢
    rw [decide_eq_true_eq] at hx ⊢
    exact le_trans hx (linForm_mono_of_polLeOn W hxy)

/-- Evaluation equation for `thrGenMonotone`. -/
@[simp] theorem thrGenMonotone_eval (W : Fin n → Int) (θ : Int) (x : Fin n → Bool) :
    (thrGenMonotone W θ).eval x = thrFn W θ x :=
  rfl

/-- The support of `effWeight ps` has cardinality at most `ps.length`. -/
theorem thrSupp_effWeight_card_le_length (ps : List (Src n × Int)) :
    (thrSupp (effWeight ps)).card ≤ ps.length := by
  have hsq := sum_sign_sq_le_fanin ps
  have heq : ∑ i : Fin n, Int.sign (effWeight ps i) ^ 2 =
      ((thrSupp (effWeight ps)).card : Int) := by
    have hterm : ∀ i : Fin n,
        Int.sign (effWeight ps i) ^ 2 = if effWeight ps i ≠ 0 then (1 : Int) else 0 := by
      intro i
      rcases lt_trichotomy (effWeight ps i) 0 with h | h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; simp [h.ne]
      · rw [h]; simp
      · rw [Int.sign_eq_one_of_pos h]; simp [h.ne']
    simp_rw [hterm]
    rw [Finset.sum_boole]
    rfl
  rw [heq] at hsq
  exact_mod_cast hsq

/-- The sum of gate wire counts over `Fin C.gates.length` equals `C.wires`. -/
theorem sum_gate_wires_length_eq_wires (C : Circuit n) :
    ∑ k : Fin C.gates.length, C.gates[k.val].wires.length = C.wires := by
  unfold Circuit.wires
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp

/-- The finite set of indices of depth-one gates in `C`. -/
def depthOneGateIdx (C : Circuit n) : Finset (Fin C.gates.length) :=
  Finset.univ.filter fun k => C.gateDepth k.val = 1

/-- The number of depth-one gates in `C`. -/
def depthOneGateCount (C : Circuit n) : Nat :=
  (depthOneGateIdx C).card

/-- The indexed family of generalized monotone functions computed by the depth-one gates of `C`. -/
def depthOneFamily (C : Circuit n) : Fin (depthOneGateCount C) → GenMonotoneFn n :=
  fun idx =>
    let k := ((depthOneGateIdx C).orderIsoOfFin rfl idx).val
    thrGenMonotone (effWeight C.gates[k.val].wires) C.gates[k.val].thr

/-- Every depth-one gate of `C` appears in `depthOneFamily C` with identical semantics. -/
theorem depthOneFamily_covers (C : Circuit n) {k : Nat} (hk : k < C.gates.length)
    (hd1 : C.gateDepth k = 1) :
    ∃ idx : Fin (depthOneGateCount C), ∀ x : Fin n → Bool,
      C.gateVal k x = (depthOneFamily C idx).eval x := by
  let kf : Fin C.gates.length := ⟨k, hk⟩
  have hmem : kf ∈ depthOneGateIdx C := Finset.mem_filter.mpr ⟨Finset.mem_univ kf, hd1⟩
  let e := (depthOneGateIdx C).orderIsoOfFin rfl
  refine ⟨e.symm ⟨kf, hmem⟩, fun x => ?_⟩
  have hidx : (e (e.symm ⟨kf, hmem⟩)).val.val = k := by
    rw [e.apply_symm_apply]
  unfold depthOneFamily
  simp only [thrGenMonotone_eval]
  have hgate : C.gates[((depthOneGateIdx C).orderIsoOfFin rfl (e.symm ⟨kf, hmem⟩)).val.val] =
      C.gates[k] := by
    congr 1
  rw [hgate]
  exact depth_one_gateVal C hk hd1 x

/-- The total support size of all depth-one gates of `C` is at most `C.wires`. -/
theorem depthOneFamily_total_wires_le (C : Circuit n) :
    ∑ idx : Fin (depthOneGateCount C), (depthOneFamily C idx).supp.card ≤ C.wires := by
  let e := (depthOneGateIdx C).orderIsoOfFin rfl
  calc ∑ idx : Fin (depthOneGateCount C), (depthOneFamily C idx).supp.card
      = ∑ idx : Fin (depthOneGateCount C),
          (thrSupp (effWeight C.gates[(e idx).val.val].wires)).card := rfl
    _ = ∑ k ∈ (depthOneGateIdx C).attach,
          (thrSupp (effWeight C.gates[k.val.val].wires)).card := by
        exact Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
    _ = ∑ k ∈ depthOneGateIdx C,
          (thrSupp (effWeight C.gates[k.val].wires)).card := by
        rw [Finset.sum_attach (depthOneGateIdx C)
          (fun k => (thrSupp (effWeight C.gates[k.val].wires)).card)]
    _ ≤ ∑ k ∈ depthOneGateIdx C, C.gates[k.val].wires.length := by
        apply Finset.sum_le_sum
        intro k _
        exact thrSupp_effWeight_card_le_length C.gates[k.val].wires
    _ ≤ ∑ k : Fin C.gates.length, C.gates[k.val].wires.length := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro _
        exact Nat.zero_le _
    _ = C.wires := sum_gate_wires_length_eq_wires C

end ThresholdAndDepthOne

/-! ## Section 3: Partial Restrictions, Parity Embeddings, and Literal Collapse -/

section PartialRestrictions

variable {n : Nat}

/-- A standard `{0, 1, *}` partial restriction on `n` Boolean inputs, where `none` denotes a free
variable (`*`) and `some b` denotes a coordinate fixed to `b`. -/
abbrev PartialRestr (n : Nat) : Type :=
  Fin n → Option Bool

/-- The finite set of coordinates left free (`none`) by a partial restriction `ρ`. -/
def freeVars (ρ : PartialRestr n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ρ i = none

/-- Membership characterization for `freeVars`. -/
@[simp] theorem mem_freeVars {ρ : PartialRestr n} {i : Fin n} :
    i ∈ freeVars ρ ↔ ρ i = none := by
  simp [freeVars]

/-- An input `x : Fin n → Bool` extends a partial restriction `ρ` if `x` agrees with every fixed
coordinate of `ρ`. -/
def Extends (ρ : PartialRestr n) (x : Fin n → Bool) : Prop :=
  ∀ i : Fin n, ∀ b : Bool, ρ i = some b → x i = b

/-- The polarity-minimal completion of `ρ`: every free coordinate is set to `!pol i`. -/
def restrMin (pol : Fin n → Bool) (ρ : PartialRestr n) : Fin n → Bool :=
  fun i => (ρ i).getD !(pol i)

/-- The polarity-maximal completion of `ρ`: every free coordinate is set to `pol i`. -/
def restrMax (pol : Fin n → Bool) (ρ : PartialRestr n) : Fin n → Bool :=
  fun i => (ρ i).getD (pol i)

/-- `restrMin pol ρ` extends `ρ`. -/
theorem restrMin_extends (pol : Fin n → Bool) (ρ : PartialRestr n) :
    Extends ρ (restrMin pol ρ) := by
  intro i b h
  simp [restrMin, h]

/-- `restrMax pol ρ` extends `ρ`. -/
theorem restrMax_extends (pol : Fin n → Bool) (ρ : PartialRestr n) :
    Extends ρ (restrMax pol ρ) := by
  intro i b h
  simp [restrMax, h]

/-- Every completion `x` of `ρ` lies polarity-above `restrMin pol ρ`. -/
theorem polLeOn_restrMin (supp : Finset (Fin n)) (pol : Fin n → Bool) (ρ : PartialRestr n)
    {x : Fin n → Bool} (hx : Extends ρ x) : PolLeOn supp pol (restrMin pol ρ) x := by
  intro i _ hmin
  unfold restrMin at hmin
  cases hρ : ρ i with
  | none =>
    simp only [hρ, Option.getD_none] at hmin
    cases hp : pol i <;> simp [hp] at hmin
  | some b =>
    simp only [hρ, Option.getD_some] at hmin
    exact (hx i b hρ).trans hmin

/-- Every completion `x` of `ρ` lies polarity-below `restrMax pol ρ`. -/
theorem polLeOn_restrMax (supp : Finset (Fin n)) (pol : Fin n → Bool) (ρ : PartialRestr n)
    {x : Fin n → Bool} (hx : Extends ρ x) : PolLeOn supp pol x (restrMax pol ρ) := by
  intro i _ hxi
  unfold restrMax
  cases hρ : ρ i with
  | none => simp
  | some b =>
    simp only [Option.getD_some]
    exact (hx i b hρ).symm.trans hxi

/-- A generalized monotone function is constant on `ρ` iff it agrees on `restrMin` and `restrMax`. -/
theorem GenMonotoneFn.isConstOn_restr_iff (f : GenMonotoneFn n) (ρ : PartialRestr n) :
    (∃ c : Bool, ∀ x, Extends ρ x → f.eval x = c) ↔
      f.eval (restrMin f.pol ρ) = f.eval (restrMax f.pol ρ) := by
  constructor
  · rintro ⟨c, hc⟩
    rw [hc _ (restrMin_extends f.pol ρ), hc _ (restrMax_extends f.pol ρ)]
  · intro heq
    cases hmin : f.eval (restrMin f.pol ρ) with
    | true =>
      exact ⟨true, fun x hx => f.mono _ _ (polLeOn_restrMin f.supp f.pol ρ hx) hmin⟩
    | false =>
      rw [hmin] at heq
      exact ⟨false, fun x hx => f.mono_false (polLeOn_restrMax f.supp f.pol ρ hx) heq.symm⟩

/-- A generalized monotone function is non-constant on `ρ` iff it evaluates to `false` at
`restrMin` and `true` at `restrMax`. -/
theorem GenMonotoneFn.nonConstOn_restr_iff (f : GenMonotoneFn n) (ρ : PartialRestr n) :
    (¬ ∃ c : Bool, ∀ x, Extends ρ x → f.eval x = c) ↔
      f.eval (restrMin f.pol ρ) = false ∧ f.eval (restrMax f.pol ρ) = true := by
  rw [f.isConstOn_restr_iff]
  constructor
  · intro hne
    cases hmin : f.eval (restrMin f.pol ρ) with
    | true =>
      have hmax : f.eval (restrMax f.pol ρ) = true :=
        f.mono _ _ (polLeOn_restrMin f.supp f.pol ρ (restrMax_extends f.pol ρ)) hmin
      exact absurd (hmin.trans hmax.symm) hne
    | false =>
      cases hmax : f.eval (restrMax f.pol ρ) with
      | true => exact ⟨rfl, rfl⟩
      | false => exact absurd (hmin.trans hmax.symm) hne
  · rintro ⟨hmin, hmax⟩ heq
    rw [hmin, hmax] at heq
    exact Bool.noConfusion heq

/-- Convert a partial restriction `ρ` into a circuit literal substitution
`Fin n → Lit (freeVars ρ).card`, sending each fixed coordinate to `Lit.const b` and mapping the
free coordinates bijectively (in ascending index order) to `Lit.pos j`. -/
def restrToLit (ρ : PartialRestr n) (i : Fin n) : Lit (freeVars ρ).card :=
  match h : ρ i with
  | some b => Lit.const b
  | none =>
    Lit.pos (((freeVars ρ).orderIsoOfFin rfl).symm ⟨i, mem_freeVars.mpr h⟩)

/-- Helper: value of `restrToLit ρ` on a fixed coordinate. -/
theorem restrToLit_eq_const {ρ : PartialRestr n} {i : Fin n} {b : Bool} (h : ρ i = some b) :
    restrToLit ρ i = Lit.const b := by
  unfold restrToLit
  split
  · rename_i b' hb'
    rw [h] at hb'
    exact congrArg Lit.const (Option.some.inj hb').symm
  · rename_i hn
    rw [h] at hn
    cases hn

/-- Helper: value of `restrToLit ρ` on a free coordinate. -/
theorem restrToLit_eq_pos {ρ : PartialRestr n} {i : Fin n} (h : ρ i = none) :
    restrToLit ρ i =
      Lit.pos (((freeVars ρ).orderIsoOfFin rfl).symm ⟨i, mem_freeVars.mpr h⟩) := by
  unfold restrToLit
  split
  · rename_i b hb
    rw [h] at hb
    cases hb
  · rfl

/-- Every partial restriction induces a valid `IsParityRestriction` via `restrToLit`. -/
theorem restrToLit_isParityRestriction (ρ : PartialRestr n) :
    IsParityRestriction (restrToLit ρ) := by
  intro j
  let e := (freeVars ρ).orderIsoOfFin rfl
  let i0 : Fin n := (e j).val
  have hi0_free : ρ i0 = none := mem_freeVars.mp (e j).property
  have hfilter : (Finset.univ.filter fun i => (restrToLit ρ i).var = some j) = {i0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hvar
      cases hρ : ρ i with
      | some b =>
        rw [restrToLit_eq_const hρ] at hvar
        simp [Lit.var] at hvar
      | none =>
        rw [restrToLit_eq_pos hρ] at hvar
        simp only [Lit.var, Option.some.injEq] at hvar
        have hsub : (⟨i, mem_freeVars.mpr hρ⟩ : {x // x ∈ freeVars ρ}) = e j := by
          rw [← hvar]
          exact (e.apply_symm_apply _).symm
        exact congrArg Subtype.val hsub
    · intro heq
      subst heq
      rw [restrToLit_eq_pos hi0_free]
      simp only [Lit.var, Option.some.injEq]
      exact e.symm_apply_apply j
  rw [hfilter, Finset.card_singleton]

/-- Substituting along `restrToLit ρ` always produces an input extending `ρ`. -/
theorem restrToLit_subst_extends (ρ : PartialRestr n) (y : Fin (freeVars ρ).card → Bool) :
    Extends ρ (Lit.subst (restrToLit ρ) y) := by
  intro i b h
  unfold Lit.subst
  rw [restrToLit_eq_const h]
  rfl

/-- Evaluating `Lit.subst (restrToLit ρ) y` on a free coordinate reads the corresponding bit of `y`. -/
theorem restrToLit_subst_free (ρ : PartialRestr n) (y : Fin (freeVars ρ).card → Bool)
    {i : Fin n} (h : ρ i = none) :
    Lit.subst (restrToLit ρ) y i =
      y (((freeVars ρ).orderIsoOfFin rfl).symm ⟨i, mem_freeVars.mpr h⟩) := by
  unfold Lit.subst
  rw [restrToLit_eq_pos h]
  rfl

/-- If a generalized monotone function is constant on `ρ`, it collapses to a constant literal under
`restrToLit ρ`. -/
theorem GenMonotoneFn.exists_lit_of_constOn_restr (f : GenMonotoneFn n) (ρ : PartialRestr n)
    (hc : ∃ c : Bool, ∀ x, Extends ρ x → f.eval x = c) :
    ∃ l : Lit (freeVars ρ).card, ∀ y, f.eval (Lit.subst (restrToLit ρ) y) = l.eval y := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨Lit.const c, fun y => hc _ (restrToLit_subst_extends ρ y)⟩

/-- If at most one free variable of `ρ` belongs to `f.supp`, then `f` collapses to a literal
(constant, positive, or negative) under `restrToLit ρ`. -/
theorem GenMonotoneFn.exists_lit_of_free_subset_singleton (f : GenMonotoneFn n)
    (ρ : PartialRestr n) (j0 : Fin n) (hsub : ∀ i ∈ f.supp, ρ i = none → i = j0) :
    ∃ l : Lit (freeVars ρ).card, ∀ y, f.eval (Lit.subst (restrToLit ρ) y) = l.eval y := by
  cases h0 : ρ j0 with
  | some b0 =>
    refine ⟨Lit.const (f.eval (Lit.subst (restrToLit ρ) (fun _ => false))), fun y => ?_⟩
    apply f.eval_congr
    intro i hi
    cases hρ : ρ i with
    | some b =>
      rw [restrToLit_subst_extends ρ y i b hρ,
        restrToLit_subst_extends ρ (fun _ => false) i b hρ]
    | none =>
      have hij : i = j0 := hsub i hi hρ
      subst hij
      rw [h0] at hρ
      cases hρ
  | none =>
    let idx : Fin (freeVars ρ).card :=
      ((freeVars ρ).orderIsoOfFin rfl).symm ⟨j0, mem_freeVars.mpr h0⟩
    let v0 := f.eval (Lit.subst (restrToLit ρ) (fun _ => false))
    let v1 := f.eval (Lit.subst (restrToLit ρ) (fun _ => true))
    have hval : ∀ y : Fin (freeVars ρ).card → Bool,
        f.eval (Lit.subst (restrToLit ρ) y) = if y idx then v1 else v0 := by
      intro y
      cases hy : y idx with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply f.eval_congr
        intro i hi
        cases hρ : ρ i with
        | some b =>
          rw [restrToLit_subst_extends ρ y i b hρ,
            restrToLit_subst_extends ρ (fun _ => false) i b hρ]
        | none =>
          have hij : i = j0 := hsub i hi hρ
          subst hij
          rw [restrToLit_subst_free ρ y hρ, restrToLit_subst_free ρ (fun _ => false) hρ]
          exact hy
      | true =>
        simp only [↓reduceIte]
        apply f.eval_congr
        intro i hi
        cases hρ : ρ i with
        | some b =>
          rw [restrToLit_subst_extends ρ y i b hρ,
            restrToLit_subst_extends ρ (fun _ => true) i b hρ]
        | none =>
          have hij : i = j0 := hsub i hi hρ
          subst hij
          rw [restrToLit_subst_free ρ y hρ, restrToLit_subst_free ρ (fun _ => true) hρ]
          exact hy
    cases hv0 : v0 <;> cases hv1 : v1
    · exact ⟨Lit.const false, fun y => by rw [hval y, hv0, hv1]; cases hy : y idx <;> rfl⟩
    · exact ⟨Lit.pos idx, fun y => by rw [hval y, hv0, hv1]; cases hy : y idx <;> simp [Lit.eval, hy]⟩
    · exact ⟨Lit.neg idx, fun y => by rw [hval y, hv0, hv1]; cases hy : y idx <;> simp [Lit.eval, hy]⟩
    · exact ⟨Lit.const true, fun y => by rw [hval y, hv0, hv1]; cases hy : y idx <;> rfl⟩

/-- Refining a partial restriction `ρ` by fixing every variable in `D` to `false`. -/
def fixSubset (ρ : PartialRestr n) (D : Finset (Fin n)) : PartialRestr n :=
  fun i => if i ∈ D then some false else ρ i

/-- The free variables remaining after `fixSubset ρ D` are `freeVars ρ \ D`. -/
theorem freeVars_fixSubset (ρ : PartialRestr n) (D : Finset (Fin n)) :
    freeVars (fixSubset ρ D) = freeVars ρ \ D := by
  ext i
  simp only [mem_freeVars, Finset.mem_sdiff, fixSubset]
  by_cases hi : i ∈ D <;> simp [hi]

/-- If `D ⊆ freeVars ρ`, every completion of `fixSubset ρ D` also extends `ρ`. -/
theorem extends_of_extends_fixSubset {ρ : PartialRestr n} {D : Finset (Fin n)}
    (hD : D ⊆ freeVars ρ) {x : Fin n → Bool} (hx : Extends (fixSubset ρ D) x) :
    Extends ρ x := by
  intro i b hρ
  have hiD : i ∉ D := by
    intro hmem
    have hnone := mem_freeVars.mp (hD hmem)
    rw [hρ] at hnone
    cases hnone
  apply hx i b
  simp [fixSubset, hiD, hρ]

/-- **Alteration-to-literal collapse lemma.** Suppose `D ⊆ freeVars ρ`. If a generalized monotone
function `f` is either already constant on `ρ` or has every free support variable except possibly
one survivor `j0` placed in `D`, then `f` collapses to a literal under `restrToLit (fixSubset ρ D)`. -/
theorem GenMonotoneFn.literal_on_fixSubset_of_keep_one (f : GenMonotoneFn n)
    (ρ : PartialRestr n) (D : Finset (Fin n)) (hD : D ⊆ freeVars ρ)
    (hkeep : (∃ c : Bool, ∀ x, Extends ρ x → f.eval x = c) ∨
      ∃ j0 : Fin n, ∀ i ∈ f.supp, ρ i = none → i ≠ j0 → i ∈ D) :
    ∃ l : Lit (freeVars (fixSubset ρ D)).card,
      ∀ y, f.eval (Lit.subst (restrToLit (fixSubset ρ D)) y) = l.eval y := by
  rcases hkeep with ⟨c, hc⟩ | ⟨j0, hj0⟩
  · exact f.exists_lit_of_constOn_restr (fixSubset ρ D)
      ⟨c, fun x hx => hc x (extends_of_extends_fixSubset hD hx)⟩
  · apply f.exists_lit_of_free_subset_singleton (fixSubset ρ D) j0
    intro i hi hfree
    have hmem : i ∈ freeVars ρ \ D := by
      rw [← freeVars_fixSubset]
      exact mem_freeVars.mpr hfree
    rw [Finset.mem_sdiff] at hmem
    by_contra hne
    exact hmem.2 (hj0 i hi (mem_freeVars.mp hmem.1) hne)

end PartialRestrictions

end PNP.IPSGeneralizedMonotoneCore
