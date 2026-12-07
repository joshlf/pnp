/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.AC0ParityLowerBound

/-!
# Average-Case `AC⁰` Parity Correlation and a Formula-to-Circuit Compiler

This module is the first of four modules formalizing Jin-Yi Cai, *With probability one, a
random oracle separates `PSPACE` from the polynomial-time hierarchy*, J. Comput. System Sci.
38(1):68–85, 1989 (preliminary version STOC 1986).

Cai's argument needs an *average-case* lower bound: a small constant-depth circuit cannot agree
with `PARITY` on much more than a constant fraction `< 1` of its inputs. This module derives such
a bound from the published Razborov–Smolensky machinery in `PNP.AC0ParityLowerBound`:

1. **Average-case correlation (`ac0_parity_agreement_bound`, `cai89_ac0_parity_correlation`)**:
   for every well-formed `AC0Circuit` `C` on `N` inputs and every `ℓ ≥ 1` with
   `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1`, the number of agreements `#{x : C x = PARITY x}`
   satisfies `4 * 3 ^ ℓ * agree ≤ 3 * 3 ^ ℓ * 2 ^ N + 4 * 2 ^ N * |C|`. In particular, when
   `8 * |C| ≤ 3 ^ ℓ`, the circuit agrees with `PARITY` on at most a `7 / 8` fraction of inputs.
2. **Restrictions (`restriction_constant_agreement_half`)**: on every partial assignment
   (restriction) leaving at least one variable free, each constant agrees with the restricted
   parity function on exactly half of the completions.
3. **Formulas and compilation (`Fml`, `Fml.toCircuit`)**: unbounded fan-in `AND`/`OR` formulas
   over literals, with an explicit compiler into published gate-list `AC0Circuit`s that preserves
   semantics (`Fml.toCircuit_eval`), well-formedness (`Fml.toCircuit_wellFormed`), size
   (`Fml.toCircuit_size`) and depth (`Fml.toCircuit_depth_le`).
4. **Formula correlation (`fml_parity_agreement_le`)**: the average-case bound transported to
   formulas, which is the form consumed by the oracle-machine compilation in
   `PNP.Cai89PHToAC0OracleCore`.

## Scope

The correlation bound proved here comes from the polynomial method (approximation by
low-degree polynomials over `F₃` plus Smolensky's dimension bound), not from Håstad's switching
lemma. It gives agreement at most `3 / 4 + |C| / 3 ^ ℓ` instead of Håstad's sharper
`1 / 2 + 2 ^ (-Ω(N ^ (1 / (d - 1))))`. Any constant bound `< 1` suffices for the
probability-one separation, which is how the bound is used downstream.
-/

namespace PNP.Cai89AC0ParityCorrelationCore

open PNP.AC0ParityLowerBound
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff wordsOfLen_nodup wordsOfLen_length)

/-! ## Section 1: Average-Case Parity Correlation for `AC0Circuit`s -/

/-- Splitting a filtered list by a second predicate: the `p`-filter has at most as many
elements as its `p ∧ q` part plus the `¬ q` part of the full list. -/
theorem filter_length_le_split {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length ≤ (l.filter (fun a => p a && q a)).length +
      (l.filter (fun a => !q a)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases hp : p a <;> by_cases hq : q a <;> simp [hp, hq] <;> omega

/-- Average-case Razborov–Smolensky bound: for every well-formed `AC0Circuit` `C` on `N`
inputs and every `ℓ ≥ 1` with `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1`, the agreement count
with `parityWord` over `{0,1}^N` satisfies
`4 * 3 ^ ℓ * agree ≤ 3 * 3 ^ ℓ * 2 ^ N + 4 * 2 ^ N * C.gates.length`. -/
theorem ac0_parity_agreement_bound (N ℓ : Nat) (hℓ : 1 ≤ ℓ) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = N)
    (hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1) :
    4 * 3 ^ ℓ * ((wordsOfLen N).filter (fun x => C.eval x == parityWord x)).length ≤
      3 * 3 ^ ℓ * 2 ^ N + 4 * 2 ^ N * C.gates.length := by
  obtain ⟨P, hP_wf, hP_deg, hP_err⟩ := ac0_coin_counting_approx N ℓ hℓ C hwf hvc
  let q : Word → Bool := fun x => decide (evalPoly P x = boolToSignF3 (C.eval x))
  let p : Word → Bool := fun x => C.eval x == parityWord x
  have hsplit := filter_length_le_split (wordsOfLen N) p q
  let good := (wordsOfLen N).filter (fun a => p a && q a)
  have hgood : good.length ≤ sumChoose N ((2 * ℓ) ^ C.depth + N / 2) := by
    rw [← monomialsUpTo_length]
    apply smolensky_dimension_bound P hP_wf hP_deg good ((wordsOfLen_nodup N).filter _)
    · intro x hx
      exact (mem_wordsOfLen_iff N x).mp (List.mem_filter.mp hx).1
    · intro x hx
      have hx' := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, p, q] at hx'
      rw [hx'.2, hx'.1]
  have hsum : 4 * sumChoose N ((2 * ℓ) ^ C.depth + N / 2) ≤ 3 * 2 ^ N :=
    four_mul_sumChoose_le N ((2 * ℓ) ^ C.depth) hdeg
  have hbad : (wordsOfLen N).filter (fun a => !q a) =
      (wordsOfLen N).filter (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x))) := by
    congr 1; funext x; simp [q]
  rw [hbad] at hsplit
  have h1 : 4 * 3 ^ ℓ * good.length ≤ 3 * 3 ^ ℓ * 2 ^ N := by
    calc 4 * 3 ^ ℓ * good.length = 3 ^ ℓ * (4 * good.length) := by ring
      _ ≤ 3 ^ ℓ * (3 * 2 ^ N) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * 3 ^ ℓ * 2 ^ N := by ring
  have h2 : 4 * 3 ^ ℓ * ((wordsOfLen N).filter
      (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))).length ≤
      4 * 2 ^ N * C.gates.length := by
    calc _ = 4 * (3 ^ ℓ * ((wordsOfLen N).filter
          (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))).length) := by ring
      _ ≤ 4 * (2 ^ N * C.gates.length) := Nat.mul_le_mul_left 4 hP_err
      _ = 4 * 2 ^ N * C.gates.length := by ring
  calc 4 * 3 ^ ℓ * ((wordsOfLen N).filter p).length
      ≤ 4 * 3 ^ ℓ * (good.length + ((wordsOfLen N).filter
          (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))).length) :=
        Nat.mul_le_mul_left _ hsplit
    _ = 4 * 3 ^ ℓ * good.length + 4 * 3 ^ ℓ * ((wordsOfLen N).filter
          (fun x => decide (evalPoly P x ≠ boolToSignF3 (C.eval x)))).length := by ring
    _ ≤ _ := Nat.add_le_add h1 h2

/-- Cai's average-case correlation bound in the form used for the oracle separation: if a
well-formed `N`-input `AC0Circuit` `C` satisfies `16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1` and
`8 * C.gates.length ≤ 3 ^ ℓ` for some `ℓ ≥ 1`, then `C` agrees with `parityWord` on at most
`7 / 8` of `{0,1}^N`: `8 * agree ≤ 7 * 2 ^ N`. -/
theorem cai89_ac0_parity_correlation (N ℓ : Nat) (hℓ : 1 ≤ ℓ) (C : AC0Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = N)
    (hdeg : 16 * ((2 * ℓ) ^ C.depth + 1) ^ 2 ≤ N + 1)
    (hsize : 8 * C.gates.length ≤ 3 ^ ℓ) :
    8 * ((wordsOfLen N).filter (fun x => C.eval x == parityWord x)).length ≤ 7 * 2 ^ N := by
  have h := ac0_parity_agreement_bound N ℓ hℓ C hwf hvc hdeg
  set a := ((wordsOfLen N).filter (fun x => C.eval x == parityWord x)).length
  have hpos : 0 < 3 ^ ℓ := pow_pos (by norm_num) ℓ
  have key : 3 ^ ℓ * (8 * a) ≤ 3 ^ ℓ * (7 * 2 ^ N) := by
    have h8 : 2 ^ N * (8 * C.gates.length) ≤ 2 ^ N * 3 ^ ℓ := Nat.mul_le_mul_left _ hsize
    nlinarith
  exact Nat.le_of_mul_le_mul_left key hpos

/-! ## Section 2: Restrictions Leave Parity Perfectly Balanced -/

/-- A restriction (partial assignment): `some b` fixes a variable to `b`, `none` leaves it free. -/
abbrev Restriction := List (Option Bool)

/-- Number of free variables (`none` entries, "stars") of a restriction. -/
def Restriction.stars : Restriction → Nat
  | [] => 0
  | none :: ρ => Restriction.stars ρ + 1
  | some _ :: ρ => Restriction.stars ρ

/-- Completes restriction `ρ` by filling its free positions, in order, with the bits of `x`
(missing bits default to `false`). -/
def Restriction.fill : Restriction → Word → Word
  | [], _ => []
  | some b :: ρ, x => b :: Restriction.fill ρ x
  | none :: ρ, x => x.headD false :: Restriction.fill ρ x.tail

/-- Number of completions `x ∈ {0,1}^(stars ρ)` on which the restricted parity equals `b`. -/
def restrictedParityCount (ρ : Restriction) (b : Bool) : Nat :=
  ((wordsOfLen (Restriction.stars ρ)).filter
    (fun x => parityWord (Restriction.fill ρ x) == b)).length

/-- The two complementary agreement counts of a restriction sum to the number of completions. -/
theorem restrictedParityCount_add (ρ : Restriction) (b : Bool) :
    restrictedParityCount ρ b + restrictedParityCount ρ (!b) = 2 ^ Restriction.stars ρ := by
  unfold restrictedParityCount
  rw [← wordsOfLen_length (Restriction.stars ρ)]
  generalize wordsOfLen (Restriction.stars ρ) = l
  induction l with
  | nil => rfl
  | cons x l ih =>
      cases h : parityWord (Restriction.fill ρ x) <;> cases b <;>
        simp [h] at ih ⊢ <;> omega

private theorem filter_map_cons_length (c : Bool) (l : List Word) (P : Word → Bool) :
    ((l.map (c :: ·)).filter P).length = (l.filter (fun x => P (c :: x))).length := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : P (c :: x) <;> simp [h, ih]

/-- Restricted parity is perfectly balanced: on every restriction `ρ` leaving at least one free
variable, every constant `b` agrees with `x ↦ parityWord (ρ.fill x)` on exactly half
(`2 ^ (stars ρ - 1)`) of the completions. -/
theorem restriction_constant_agreement_half (ρ : Restriction) (hρ : 1 ≤ Restriction.stars ρ)
    (b : Bool) : 2 * restrictedParityCount ρ b = 2 ^ Restriction.stars ρ := by
  induction ρ generalizing b with
  | nil => simp [Restriction.stars] at hρ
  | cons o ρ ih =>
      cases o with
      | some c =>
          have hs : Restriction.stars (some c :: ρ) = Restriction.stars ρ := rfl
          rw [hs] at hρ ⊢
          have hc : restrictedParityCount (some c :: ρ) b =
              restrictedParityCount ρ (xor b c) := by
            unfold restrictedParityCount
            rw [hs]; congr 1; congr 1; funext x
            simp only [Restriction.fill, parityWord_cons]
            cases c <;> cases b <;> cases parityWord (Restriction.fill ρ x) <;> rfl
          rw [hc]; exact ih hρ _
      | none =>
          have hs : Restriction.stars (none :: ρ) = Restriction.stars ρ + 1 := rfl
          have hsplit : restrictedParityCount (none :: ρ) b =
              restrictedParityCount ρ b + restrictedParityCount ρ (!b) := by
            unfold restrictedParityCount
            rw [hs]
            simp only [wordsOfLen, List.filter_append, List.length_append,
              filter_map_cons_length]
            congr 1
            · apply congrArg List.length; apply congrArg (List.filter · _); funext x
              simp [Restriction.fill, parityWord_cons]
          rw [hsplit, restrictedParityCount_add, hs, Nat.pow_succ]; ring

/-! ## Section 3: Unbounded Fan-In Formulas and Their Compilation to `AC0Circuit` -/

/-- Unbounded fan-in Boolean formula: input literals (`pos = true` for `x_i`, `false` for
`¬ x_i`), constants, and `AND` (`conj`) / `OR` (`disj`) gates over lists of subformulas. -/
inductive Fml where
  | lit (i : Nat) (pos : Bool)
  | const (b : Bool)
  | conj (fs : List Fml)
  | disj (fs : List Fml)

mutual
/-- Evaluates a formula on input word `x` (out-of-range variables read as `false`). -/
def Fml.eval (x : Word) : Fml → Bool
  | .lit i pos => if pos then OracleCircuit.lookup x i else !(OracleCircuit.lookup x i)
  | .const b => b
  | .conj fs => Fml.evalAll x fs
  | .disj fs => Fml.evalAny x fs
/-- Conjunction of the values of a list of formulas on `x`. -/
def Fml.evalAll (x : Word) : List Fml → Bool
  | [] => true
  | f :: fs => f.eval x && Fml.evalAll x fs
/-- Disjunction of the values of a list of formulas on `x`. -/
def Fml.evalAny (x : Word) : List Fml → Bool
  | [] => false
  | f :: fs => f.eval x || Fml.evalAny x fs
end

/-- `Fml.evalAll` is `List.all` of `Fml.eval`. -/
theorem Fml.evalAll_eq (x : Word) (fs : List Fml) : Fml.evalAll x fs = fs.all (Fml.eval x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Fml.evalAll, ih]

/-- `Fml.evalAny` is `List.any` of `Fml.eval`. -/
theorem Fml.evalAny_eq (x : Word) (fs : List Fml) : Fml.evalAny x fs = fs.any (Fml.eval x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [Fml.evalAny, ih]

/-- A conjunction evaluates to `true` iff every subformula does. -/
theorem Fml.eval_conj (x : Word) (fs : List Fml) :
    (Fml.conj fs).eval x = fs.all (Fml.eval x) := by
  simp only [Fml.eval, Fml.evalAll_eq]

/-- A disjunction evaluates to `true` iff some subformula does. -/
theorem Fml.eval_disj (x : Word) (fs : List Fml) :
    (Fml.disj fs).eval x = fs.any (Fml.eval x) := by
  simp only [Fml.eval, Fml.evalAny_eq]

mutual
/-- Number of `AC0Circuit` gates emitted by `Fml.compile`: one per positive literal, constant
and gate, and two (an input plus a negation) per negative literal. -/
def Fml.size : Fml → Nat
  | .lit _ pos => if pos then 1 else 2
  | .const _ => 1
  | .conj fs => Fml.sizeList fs + 1
  | .disj fs => Fml.sizeList fs + 1
/-- Total size of a list of formulas. -/
def Fml.sizeList : List Fml → Nat
  | [] => 0
  | f :: fs => f.size + Fml.sizeList fs
end

mutual
/-- Formula depth: literals and constants have depth `0`, each `AND`/`OR` gate adds `1`. -/
def Fml.depth : Fml → Nat
  | .lit _ _ => 0
  | .const _ => 0
  | .conj fs => Fml.depthList fs + 1
  | .disj fs => Fml.depthList fs + 1
/-- Maximum depth of a list of formulas (`0` for the empty list). -/
def Fml.depthList : List Fml → Nat
  | [] => 0
  | f :: fs => max f.depth (Fml.depthList fs)
end

mutual
/-- Every literal of the formula mentions a variable index `< N`. -/
def Fml.varsLt (N : Nat) : Fml → Bool
  | .lit i _ => decide (i < N)
  | .const _ => true
  | .conj fs => Fml.varsLtList N fs
  | .disj fs => Fml.varsLtList N fs
/-- Every literal of every formula in the list mentions a variable index `< N`. -/
def Fml.varsLtList (N : Nat) : List Fml → Bool
  | [] => true
  | f :: fs => f.varsLt N && Fml.varsLtList N fs
end

mutual
/-- Compiles formula `f` into a gate list to be appended after `off` existing gates; returns
the emitted gates and the index of the gate holding the value of `f`. -/
def Fml.compile : Fml → Nat → List AC0GateOp × Nat
  | .lit i pos, off => if pos then ([.input i], off) else ([.input i, .neg off], off + 1)
  | .const b, off => ([.const b], off)
  | .conj fs, off =>
      ((Fml.compileList fs off).1 ++ [.andGate (Fml.compileList fs off).2],
        off + (Fml.compileList fs off).1.length)
  | .disj fs, off =>
      ((Fml.compileList fs off).1 ++ [.orGate (Fml.compileList fs off).2],
        off + (Fml.compileList fs off).1.length)
/-- Compiles a list of formulas one after another starting after `off` existing gates; returns
the emitted gates and the list of output gate indices. -/
def Fml.compileList : List Fml → Nat → List AC0GateOp × List Nat
  | [], _ => ([], [])
  | f :: fs, off =>
      ((f.compile off).1 ++ (Fml.compileList fs (off + (f.compile off).1.length)).1,
        (f.compile off).2 :: (Fml.compileList fs (off + (f.compile off).1.length)).2)
end

mutual
/-- `Fml.compile` emits exactly `f.size` gates. -/
theorem Fml.compile_length : ∀ (f : Fml) (off : Nat), (f.compile off).1.length = f.size
  | .lit i pos, off => by cases pos <;> rfl
  | .const b, off => rfl
  | .conj fs, off => by simp [Fml.compile, Fml.size, Fml.compileList_length fs off]
  | .disj fs, off => by simp [Fml.compile, Fml.size, Fml.compileList_length fs off]
/-- `Fml.compileList` emits exactly `Fml.sizeList fs` gates. -/
theorem Fml.compileList_length : ∀ (fs : List Fml) (off : Nat),
    (Fml.compileList fs off).1.length = Fml.sizeList fs
  | [], _ => rfl
  | f :: fs, off => by
      simp [Fml.compileList, Fml.sizeList, Fml.compile_length f off, Fml.compileList_length fs]
end

mutual
/-- The output index of `Fml.compile f off` lies in the emitted range `[off, off + f.size)`. -/
theorem Fml.compile_out : ∀ (f : Fml) (off : Nat),
    off ≤ (f.compile off).2 ∧ (f.compile off).2 < off + f.size
  | .lit i pos, off => by cases pos <;> simp [Fml.compile, Fml.size]
  | .const b, off => by simp [Fml.compile, Fml.size]
  | .conj fs, off => by simp [Fml.compile, Fml.size, Fml.compileList_length]
  | .disj fs, off => by simp [Fml.compile, Fml.size, Fml.compileList_length]
/-- Every output index of `Fml.compileList fs off` lies in `[off, off + Fml.sizeList fs)`. -/
theorem Fml.compileList_out : ∀ (fs : List Fml) (off : Nat),
    ∀ o ∈ (Fml.compileList fs off).2, off ≤ o ∧ o < off + Fml.sizeList fs
  | [], _ => by simp [Fml.compileList]
  | f :: fs, off => by
      intro o ho
      simp only [Fml.compileList, List.mem_cons] at ho
      have h1 := Fml.compile_out f off
      rw [Fml.compile_length] at ho
      rcases ho with rfl | ho
      · simp only [Fml.sizeList]; omega
      · have h2 := Fml.compileList_out fs (off + f.size) o ho
        simp only [Fml.sizeList]; omega
end

/-! ### Gate-list evaluation and depth bookkeeping -/

/-- Evaluating a gate list only appends one value per gate to the accumulator. -/
theorem ac0EvalGates_prefix (x : Word) (gs : List AC0GateOp) (prev : List Bool) :
    prev <+: ac0EvalGates x gs prev ∧ (ac0EvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [ac0EvalGates]
  | cons g gs ih =>
      have h := ih (prev ++ [g.eval x prev])
      simp only [ac0EvalGates, List.foldl_cons] at h ⊢
      refine ⟨(List.prefix_append prev _).trans h.1, ?_⟩
      rw [h.2]; simp; omega

/-- Evaluating a concatenated gate list evaluates the second list after the first. -/
theorem ac0EvalGates_append (x : Word) (gs hs : List AC0GateOp) (prev : List Bool) :
    ac0EvalGates x (gs ++ hs) prev = ac0EvalGates x hs (ac0EvalGates x gs prev) := by
  simp [ac0EvalGates, List.foldl_append]

/-- `OracleCircuit.lookup` is stable under extension of the list by a suffix. -/
theorem lookup_of_prefix {l l' : List Bool} (h : l <+: l') {i : Nat} (hi : i < l.length) :
    OracleCircuit.lookup l' i = OracleCircuit.lookup l i := by
  obtain ⟨t, rfl⟩ := h
  simp [OracleCircuit.lookup, List.getElem?_append_left hi]

/-- Reading the last appended value. -/
theorem lookup_append_singleton (l : List Bool) (v : Bool) :
    OracleCircuit.lookup (l ++ [v]) l.length = v := by
  simp [OracleCircuit.lookup]

mutual
/-- Semantic correctness of `Fml.compile`: after evaluating the emitted gates on top of any
accumulator of length `off`, the output gate holds `f.eval x`. -/
theorem Fml.compile_eval (x : Word) : ∀ (f : Fml) (off : Nat) (prev : List Bool),
    prev.length = off →
      OracleCircuit.lookup (ac0EvalGates x (f.compile off).1 prev) (f.compile off).2 = f.eval x
  | .lit i pos, off, prev, hp => by
      cases pos
      · simp only [Fml.compile, Fml.eval, Bool.false_eq_true, ite_false]
        simp only [ac0EvalGates, List.foldl_cons, List.foldl_nil, AC0GateOp.eval]
        rw [show off + 1 = (prev ++ [OracleCircuit.lookup x i]).length by simp [hp],
          lookup_append_singleton, ← hp, lookup_append_singleton]
      · simp only [Fml.compile, Fml.eval, ite_true]
        simp only [ac0EvalGates, List.foldl_cons, List.foldl_nil, AC0GateOp.eval]
        rw [← hp, lookup_append_singleton]
  | .const b, off, prev, hp => by
      simp only [Fml.compile, Fml.eval, ac0EvalGates, List.foldl_cons, List.foldl_nil,
        AC0GateOp.eval]
      rw [← hp, lookup_append_singleton]
  | .conj fs, off, prev, hp => by
      have ih := Fml.compileList_eval x fs off prev hp
      have hpre := ac0EvalGates_prefix x (Fml.compileList fs off).1 prev
      simp only [Fml.compile, Fml.eval, Fml.evalAll_eq, ac0EvalGates_append]
      simp only [ac0EvalGates, List.foldl_cons, List.foldl_nil] at hpre ih ⊢
      rw [show off + (Fml.compileList fs off).1.length =
          (List.foldl (fun acc g => acc ++ [AC0GateOp.eval x acc g]) prev
            (Fml.compileList fs off).1).length by rw [hpre.2, hp],
        lookup_append_singleton, AC0GateOp.eval]
      have h2 := congrArg (fun l => l.all id) ih
      simpa [List.all_map] using h2
  | .disj fs, off, prev, hp => by
      have ih := Fml.compileList_eval x fs off prev hp
      have hpre := ac0EvalGates_prefix x (Fml.compileList fs off).1 prev
      simp only [Fml.compile, Fml.eval, Fml.evalAny_eq, ac0EvalGates_append]
      simp only [ac0EvalGates, List.foldl_cons, List.foldl_nil] at hpre ih ⊢
      rw [show off + (Fml.compileList fs off).1.length =
          (List.foldl (fun acc g => acc ++ [AC0GateOp.eval x acc g]) prev
            (Fml.compileList fs off).1).length by rw [hpre.2, hp],
        lookup_append_singleton, AC0GateOp.eval]
      have h2 := congrArg (fun l => l.any id) ih
      simpa [List.any_map] using h2
/-- Semantic correctness of `Fml.compileList`: the output gates hold the subformula values. -/
theorem Fml.compileList_eval (x : Word) : ∀ (fs : List Fml) (off : Nat) (prev : List Bool),
    prev.length = off →
      (Fml.compileList fs off).2.map
          (OracleCircuit.lookup (ac0EvalGates x (Fml.compileList fs off).1 prev)) =
        fs.map (Fml.eval x)
  | [], _, _, _ => rfl
  | f :: fs, off, prev, hp => by
      simp only [Fml.compileList, List.map_cons, ac0EvalGates_append]
      have hpre := ac0EvalGates_prefix x (f.compile off).1 prev
      have hpre2 := ac0EvalGates_prefix x
        (Fml.compileList fs (off + (f.compile off).1.length)).1
        (ac0EvalGates x (f.compile off).1 prev)
      have hlen : (ac0EvalGates x (f.compile off).1 prev).length =
          off + (f.compile off).1.length := by rw [hpre.2, hp]
      have hout := Fml.compile_out f off
      rw [← Fml.compile_length f off] at hout
      congr 1
      · rw [lookup_of_prefix hpre2.1 (by omega), Fml.compile_eval x f off prev hp]
      · exact Fml.compileList_eval x fs _ _ hlen
end

/-- Depth list computed by `ac0Depths`, generalized to an arbitrary starting accumulator. -/
def depthsFrom (ds : List Nat) (gs : List AC0GateOp) : List Nat :=
  gs.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) ds

/-- `ac0Depths` is `depthsFrom` started at the empty accumulator. -/
theorem ac0Depths_eq_depthsFrom (gs : List AC0GateOp) : ac0Depths gs = depthsFrom [] gs := rfl

/-- `depthsFrom` only appends one depth per gate. -/
theorem depthsFrom_prefix (ds : List Nat) (gs : List AC0GateOp) :
    ds <+: depthsFrom ds gs ∧ (depthsFrom ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [depthsFrom]
  | cons g gs ih =>
      have h := ih (ds ++ [ac0GateDepth ds g])
      simp only [depthsFrom, List.foldl_cons] at h ⊢
      refine ⟨(List.prefix_append ds _).trans h.1, ?_⟩
      rw [h.2]; simp; omega

/-- `depthsFrom` on a concatenation processes the second list after the first. -/
theorem depthsFrom_append (ds : List Nat) (gs hs : List AC0GateOp) :
    depthsFrom ds (gs ++ hs) = depthsFrom (depthsFrom ds gs) hs := by
  simp [depthsFrom, List.foldl_append]

/-- `List.getD` is stable under extension by a suffix. -/
theorem getD_of_prefix {l l' : List Nat} (h : l <+: l') {i : Nat} (hi : i < l.length) :
    l'.getD i 0 = l.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Depth of an `AND` gate: one more than the maximum depth of its sources. -/
theorem ac0GateDepth_andGate (ds srcs : List Nat) :
    ac0GateDepth ds (.andGate srcs) = 1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 := rfl

/-- Depth of an `OR` gate: one more than the maximum depth of its sources. -/
theorem ac0GateDepth_orGate (ds srcs : List Nat) :
    ac0GateDepth ds (.orGate srcs) = 1 + srcs.foldl (fun acc s => max acc (ds.getD s 0)) 0 := rfl

/-- Reading the last appended depth. -/
theorem getD_append_singleton (l : List Nat) (v : Nat) : (l ++ [v]).getD l.length 0 = v := by
  simp [List.getD_eq_getElem?_getD]

/-- A running `max` fold stays below `max init D` when every folded value is `≤ D`. -/
theorem foldl_max_le (g : Nat → Nat) (D : Nat) :
    ∀ (srcs : List Nat) (init : Nat), (∀ s ∈ srcs, g s ≤ D) →
      srcs.foldl (fun acc s => max acc (g s)) init ≤ max init D
  | [], init, _ => le_max_left _ _
  | s :: srcs, init, h => by
      simp only [List.foldl_cons]
      have := foldl_max_le g D srcs (max init (g s)) (fun t ht => h t (List.mem_cons_of_mem _ ht))
      have hs := h s List.mem_cons_self
      omega

mutual
/-- Depth correctness of `Fml.compile`: every emitted gate has depth `≤ f.depth`. -/
theorem Fml.compile_depth : ∀ (f : Fml) (off : Nat) (ds : List Nat), ds.length = off →
    ∀ j, off ≤ j → j < off + f.size → (depthsFrom ds (f.compile off).1).getD j 0 ≤ f.depth
  | .lit i pos, off, ds, hd, j, hj1, hj2 => by
      cases pos
      · simp only [Fml.size, Bool.false_eq_true, ite_false] at hj2
        simp only [Fml.compile, Bool.false_eq_true, ite_false, depthsFrom, List.foldl_cons,
          List.foldl_nil, ac0GateDepth, Fml.depth]
        have hj : j = ds.length ∨ j = ds.length + 1 := by omega
        rcases hj with rfl | rfl
        · simp
        · rw [show ds.length + 1 = (ds ++ [0]).length by simp]
          simp [hd]
      · simp only [Fml.size, ite_true] at hj2
        simp only [Fml.compile, ite_true, depthsFrom, List.foldl_cons, List.foldl_nil,
          ac0GateDepth, Fml.depth]
        rw [show j = ds.length by omega]; simp
  | .const b, off, ds, hd, j, hj1, hj2 => by
      simp only [Fml.size] at hj2
      simp only [Fml.compile, depthsFrom, List.foldl_cons, List.foldl_nil, ac0GateDepth,
        Fml.depth]
      rw [show j = ds.length by omega]; simp
  | .conj fs, off, ds, hd, j, hj1, hj2 => by
      have ih := Fml.compileList_depth fs off ds hd
      have hpre := depthsFrom_prefix ds (Fml.compileList fs off).1
      have hout := Fml.compileList_out fs off
      rw [Fml.compileList_length] at hpre
      simp only [Fml.size] at hj2
      simp only [Fml.compile, depthsFrom_append, Fml.depth]
      simp only [depthsFrom, List.foldl_cons, List.foldl_nil] at hpre ih ⊢
      by_cases hj : j < off + Fml.sizeList fs
      · rw [getD_of_prefix (List.prefix_append _ _) (by omega)]
        exact Nat.le_succ_of_le (ih j hj1 hj)
      · rw [show j = (List.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) ds
            (Fml.compileList fs off).1).length by omega]
        rw [getD_append_singleton, ac0GateDepth_andGate]
        have := foldl_max_le _ (Fml.depthList fs) (Fml.compileList fs off).2 0
          (fun s hs => by
            have := hout s hs
            exact ih s this.1 this.2)
        omega
  | .disj fs, off, ds, hd, j, hj1, hj2 => by
      have ih := Fml.compileList_depth fs off ds hd
      have hpre := depthsFrom_prefix ds (Fml.compileList fs off).1
      have hout := Fml.compileList_out fs off
      rw [Fml.compileList_length] at hpre
      simp only [Fml.size] at hj2
      simp only [Fml.compile, depthsFrom_append, Fml.depth]
      simp only [depthsFrom, List.foldl_cons, List.foldl_nil] at hpre ih ⊢
      by_cases hj : j < off + Fml.sizeList fs
      · rw [getD_of_prefix (List.prefix_append _ _) (by omega)]
        exact Nat.le_succ_of_le (ih j hj1 hj)
      · rw [show j = (List.foldl (fun ds g => ds ++ [ac0GateDepth ds g]) ds
            (Fml.compileList fs off).1).length by omega]
        rw [getD_append_singleton, ac0GateDepth_orGate]
        have := foldl_max_le _ (Fml.depthList fs) (Fml.compileList fs off).2 0
          (fun s hs => by
            have := hout s hs
            exact ih s this.1 this.2)
        omega
/-- Depth correctness of `Fml.compileList`: every emitted gate has depth `≤ Fml.depthList fs`. -/
theorem Fml.compileList_depth : ∀ (fs : List Fml) (off : Nat) (ds : List Nat), ds.length = off →
    ∀ j, off ≤ j → j < off + Fml.sizeList fs →
      (depthsFrom ds (Fml.compileList fs off).1).getD j 0 ≤ Fml.depthList fs
  | [], off, ds, hd, j, hj1, hj2 => by simp [Fml.sizeList] at hj2; omega
  | f :: fs, off, ds, hd, j, hj1, hj2 => by
      simp only [Fml.compileList, depthsFrom_append, Fml.depthList]
      have hpre := depthsFrom_prefix ds (f.compile off).1
      have hpre2 := depthsFrom_prefix (depthsFrom ds (f.compile off).1)
        (Fml.compileList fs (off + (f.compile off).1.length)).1
      have hlen : (depthsFrom ds (f.compile off).1).length = off + (f.compile off).1.length := by
        rw [hpre.2, hd]
      rw [Fml.compile_length] at hlen hpre2 ⊢
      simp only [Fml.sizeList] at hj2
      by_cases hj : j < off + f.size
      · rw [getD_of_prefix hpre2.1 (by omega)]
        exact le_max_of_le_left (Fml.compile_depth f off ds hd j hj1 hj)
      · exact le_max_of_le_right
          (Fml.compileList_depth fs (off + f.size) _ hlen j (by omega) (by omega))
end

mutual
/-- Structural well-formedness of `Fml.compile`: the `j`-th emitted gate only references
earlier gates and in-range input variables when placed at position `off + j`. -/
theorem Fml.compile_valid (N : Nat) : ∀ (f : Fml) (off : Nat), f.varsLt N = true →
    ∀ j (hj : j < (f.compile off).1.length), ((f.compile off).1[j]).valid N (off + j) = true
  | .lit i pos, off, hv, j, hj => by
      simp only [Fml.varsLt, decide_eq_true_eq] at hv
      cases pos
      · simp only [Fml.compile, Bool.false_eq_true, ite_false, List.length_cons,
          List.length_nil] at hj ⊢
        have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · simpa [AC0GateOp.valid] using hv
        · simp [AC0GateOp.valid]
      · simp only [Fml.compile, ite_true, List.length_cons, List.length_nil] at hj ⊢
        obtain rfl : j = 0 := by omega
        simpa [AC0GateOp.valid] using hv
  | .const b, off, _, j, hj => by
      simp only [Fml.compile, List.length_cons, List.length_nil] at hj ⊢
      obtain rfl : j = 0 := by omega
      simp [AC0GateOp.valid]
  | .conj fs, off, hv, j, hj => by
      simp only [Fml.compile, List.length_append, List.length_cons, List.length_nil] at hj ⊢
      by_cases hjl : j < (Fml.compileList fs off).1.length
      · rw [List.getElem_append_left hjl]
        exact Fml.compileList_valid N fs off hv j hjl
      · have hj' : j = (Fml.compileList fs off).1.length := by omega
        subst hj'
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true,
          decide_eq_true_eq]
        intro s hs
        have := Fml.compileList_out fs off s hs
        rw [Fml.compileList_length]; omega
  | .disj fs, off, hv, j, hj => by
      simp only [Fml.compile, List.length_append, List.length_cons, List.length_nil] at hj ⊢
      by_cases hjl : j < (Fml.compileList fs off).1.length
      · rw [List.getElem_append_left hjl]
        exact Fml.compileList_valid N fs off hv j hjl
      · have hj' : j = (Fml.compileList fs off).1.length := by omega
        subst hj'
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero, AC0GateOp.valid, List.all_eq_true,
          decide_eq_true_eq]
        intro s hs
        have := Fml.compileList_out fs off s hs
        rw [Fml.compileList_length]; omega
/-- Structural well-formedness of `Fml.compileList`. -/
theorem Fml.compileList_valid (N : Nat) : ∀ (fs : List Fml) (off : Nat), Fml.varsLtList N fs = true →
    ∀ j (hj : j < (Fml.compileList fs off).1.length),
      ((Fml.compileList fs off).1[j]).valid N (off + j) = true
  | [], _, _, j, hj => by simp [Fml.compileList] at hj
  | f :: fs, off, hv, j, hj => by
      simp only [Fml.varsLtList, Bool.and_eq_true] at hv
      simp only [Fml.compileList, List.length_append] at hj ⊢
      by_cases hjl : j < (f.compile off).1.length
      · rw [List.getElem_append_left hjl]
        exact Fml.compile_valid N f off hv.1 j hjl
      · rw [List.getElem_append_right (by omega)]
        have := Fml.compileList_valid N fs (off + (f.compile off).1.length) hv.2
          (j - (f.compile off).1.length) (by omega)
        rwa [show off + (f.compile off).1.length + (j - (f.compile off).1.length) = off + j by
          omega] at this
end

/-- The `N`-input `AC0Circuit` obtained by compiling formula `f` from an empty gate list. -/
def Fml.toCircuit (N : Nat) (f : Fml) : AC0Circuit :=
  ⟨N, (f.compile 0).1, (f.compile 0).2⟩

/-- The compiled circuit has exactly `f.size` gates. -/
theorem Fml.toCircuit_size (N : Nat) (f : Fml) : (f.toCircuit N).gates.length = f.size :=
  Fml.compile_length f 0

/-- The compiled circuit computes the formula on every input word. -/
theorem Fml.toCircuit_eval (N : Nat) (f : Fml) (x : Word) : (f.toCircuit N).eval x = f.eval x :=
  Fml.compile_eval x f 0 [] rfl

/-- The compiled circuit is well-formed whenever all literals of `f` mention variables `< N`. -/
theorem Fml.toCircuit_wellFormed (N : Nat) (f : Fml) (hv : f.varsLt N = true) :
    (f.toCircuit N).WellFormed := by
  refine ⟨?_, ?_⟩
  · have h := Fml.compile_out f 0
    simp only [Fml.toCircuit, Fml.compile_length]; omega
  · intro i
    have := Fml.compile_valid N f 0 hv i.val i.isLt
    rw [Nat.zero_add] at this
    exact this

/-- The compiled circuit has `AC0Circuit.depth ≤ f.depth`. -/
theorem Fml.toCircuit_depth_le (N : Nat) (f : Fml) : (f.toCircuit N).depth ≤ f.depth := by
  have hall : ∀ e ∈ ac0Depths (f.compile 0).1, e ≤ f.depth := by
    intro e he
    change e ∈ depthsFrom [] (f.compile 0).1 at he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hlen := (depthsFrom_prefix [] (f.compile 0).1).2
    have := Fml.compile_depth f 0 [] rfl j (Nat.zero_le _)
      (by rw [← Fml.compile_length f 0]; simp only [List.length_nil, Nat.zero_add] at hlen; omega)
    rwa [List.getD_eq_getElem _ _ hj] at this
  have key : ∀ (l : List Nat) (init : Nat), init ≤ f.depth → (∀ e ∈ l, e ≤ f.depth) →
      l.foldl max init ≤ f.depth := by
    intro l
    induction l with
    | nil => intro init h _; exact h
    | cons a l ih =>
        intro init h hl
        exact ih _ (max_le h (hl a List.mem_cons_self))
          (fun e he => hl e (List.mem_cons_of_mem _ he))
  exact key _ 0 (Nat.zero_le _) hall

/-! ## Section 4: Average-Case Parity Correlation for Formulas -/

/-- Average-case correlation bound for formulas: if all literals of `f` mention variables `< N`,
`16 * ((2 * ℓ) ^ f.depth + 1) ^ 2 ≤ N + 1` and `8 * f.size ≤ 3 ^ ℓ` for some `ℓ ≥ 1`, then
`f` agrees with `parityWord` on at most `7 / 8` of `{0,1}^N`. -/
theorem fml_parity_agreement_le (N ℓ : Nat) (hℓ : 1 ≤ ℓ) (f : Fml) (hv : f.varsLt N = true)
    (hdeg : 16 * ((2 * ℓ) ^ f.depth + 1) ^ 2 ≤ N + 1) (hsize : 8 * f.size ≤ 3 ^ ℓ) :
    8 * ((wordsOfLen N).filter (fun x => f.eval x == parityWord x)).length ≤ 7 * 2 ^ N := by
  have hd : 16 * ((2 * ℓ) ^ (f.toCircuit N).depth + 1) ^ 2 ≤ N + 1 := by
    have hp : (2 * ℓ) ^ (f.toCircuit N).depth ≤ (2 * ℓ) ^ f.depth :=
      Nat.pow_le_pow_right (by omega) (Fml.toCircuit_depth_le N f)
    have h2 : ((2 * ℓ) ^ (f.toCircuit N).depth + 1) ^ 2 ≤ ((2 * ℓ) ^ f.depth + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have h := cai89_ac0_parity_correlation N ℓ hℓ (f.toCircuit N)
    (Fml.toCircuit_wellFormed N f hv) rfl hd (by rw [Fml.toCircuit_size]; exact hsize)
  simpa only [Fml.toCircuit_eval] using h

end PNP.Cai89AC0ParityCorrelationCore
