/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Oracle-Circuit Reducibility Core (Chandra–Stockmeyer–Vishkin 1984)

This module formalizes the foundational framework of constant-depth reducibility introduced by
Chandra, Stockmeyer, and Vishkin (*SIAM J. Comput.* 13(2):423–439, 1984; *FOCS* 1982):

1. **Multi-Output Boolean Function Families (`BoolFnFamily`)** and single-bit predicates
   (`BoolFnFamily.ofPred`), together with Hamming weight, binary integer decoding (`bitsToNat`),
   and standard families `PARITY`, `MOD_p`, `MAJ`, and `ADD_2`.
2. **Unbounded-Fan-In Oracle Circuits (`AC0OracleCircuit G n`)** with literals, constants,
   negation, unbounded-fan-in `AND`/`OR`, and arbitrary-arity `G`-oracle gates, equipped with
   evaluation `eval`, depth `depth`, size `size`, and a structural induction principle
   (`AC0OracleCircuit.ind`).
3. **Wire and Oracle Substitution (`substWiresList`, `substOracle`)** with exact evaluation
   correctness, multiplicative depth bound `depth ≤ d₁ · max 1 d₂`, and tree-size bound
   `size ≤ S₁ · M₂ ^ d₁` (which remains polynomial in `n` for constant `d₁`).
4. **Constant-Depth Reducibility Preorder (`AC0Reduces`, `AC0Equiv`, `InAC0`)**:
   reflexivity (`ac0Reduces_refl`), transitivity (`ac0Reduces_trans`), equivalence laws,
   oracle-free `AC⁰` characterization, and closure under negation, reindexing, and polynomial-fan-in
   `AND`/`OR`.
5. **Carry-Lookahead Binary Addition (`ADD_2 ∈ AC⁰`, `csv84_binary_addition_in_ac0`)**:
   explicit constant-depth (`≤ 5`), `O(n²)`-size unbounded-fan-in circuit using generate
   `g_i = a_i ∧ b_i` and propagate `p_i = a_i ∨ b_i` signals.
6. **`PARITY ≡_{AC⁰} MOD_2` and `PARITY ≤_{AC⁰} MAJ` (`csv84_parity_reduces_to_maj`)**:
   exact-weight indicators `EXACT_k = TH_k ∧ ¬TH_{k+1}` built from constant-padded `MAJ_{2n}`
   queries, extending uniformly to `MOD_p ≤_{AC⁰} MAJ` for every fixed modulus `p ≥ 2`.
-/

namespace PNP.CSV84AC0ReducibilityCore

/-! ## Section 1: Boolean Function Families, Hamming Weight, and Binary Decoding -/

private theorem list_all_eq_of_forall {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.all_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem list_any_eq_of_forall {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A multi-output Boolean function family mapping `n`-bit inputs to `outLen n`-bit outputs. -/
structure BoolFnFamily where
  -- Output bit-length as a function of the input length `n`.
  outLen : Nat → Nat
  -- Function evaluation on `n`-bit inputs.
  eval : (n : Nat) → (Fin n → Bool) → (Fin (outLen n) → Bool)

/-- Indexed output bit `j` of a `BoolFnFamily` on an `n`-bit input (`false` if `j ≥ outLen n`). -/
def BoolFnFamily.bit (F : BoolFnFamily) (n j : Nat) (x : Fin n → Bool) : Bool :=
  if h : j < F.outLen n then F.eval n x ⟨j, h⟩ else false

/-- Congruence lemma for `BoolFnFamily.bit` across provably equal arities `m₁ = m₂`. -/
theorem BoolFnFamily.bit_congr (F : BoolFnFamily) {m₁ m₂ : Nat} (hm : m₁ = m₂) (j : Nat)
    {f₁ : Fin m₁ → Bool} {f₂ : Fin m₂ → Bool}
    (hf : ∀ (i : Nat) (h1 : i < m₁) (h2 : i < m₂), f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩) :
    F.bit m₁ j f₁ = F.bit m₂ j f₂ := by
  subst hm
  congr 1
  funext i
  exact hf i.val i.isLt i.isLt

/-- Embeds a single-bit Boolean function family `f_n : {0, 1}^n → {0, 1}` as a `BoolFnFamily` with
output length `1`. -/
def BoolFnFamily.ofPred (f : (n : Nat) → (Fin n → Bool) → Bool) : BoolFnFamily where
  outLen _ := 1
  eval n x _ := f n x

/-- The empty oracle family with `0` output bits on every input length (so every oracle gate
evaluates identically to `false`). -/
def emptyOracle : BoolFnFamily where
  outLen _ := 0
  eval _ _ j := Fin.elim0 j

/-- Bit `0` of `BoolFnFamily.ofPred f` equals `f n x`. -/
theorem BoolFnFamily.bit_ofPred_zero (f : (n : Nat) → (Fin n → Bool) → Bool)
    (n : Nat) (x : Fin n → Bool) :
    (BoolFnFamily.ofPred f).bit n 0 x = f n x := rfl

/-- Any bit of `emptyOracle` evaluates to `false`. -/
theorem emptyOracle_bit (n j : Nat) (x : Fin n → Bool) :
    emptyOracle.bit n j x = false := by
  simp [BoolFnFamily.bit, emptyOracle]

/-- Hamming weight (number of `true` coordinates) of `x : Fin n → Bool`. -/
def hammingWeight {n : Nat} (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming weight of any `n`-bit vector is at most `n`. -/
theorem hammingWeight_le {n : Nat} (x : Fin n → Bool) : hammingWeight x ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter fun i : Fin n => x i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- Hamming weight as a sum of `0`/`1` indicators over `Fin n`. -/
theorem hammingWeight_eq_sum {n : Nat} (x : Fin n → Bool) :
    hammingWeight x = ∑ i : Fin n, if x i then 1 else 0 := by
  unfold hammingWeight
  rw [Finset.card_filter]

/-- Hamming weight of `f` evaluated along a list `l` equals `(l.map f).countP id`. -/
theorem hammingWeight_map_list {α : Type} (l : List α) (f : α → Bool) :
    hammingWeight (fun i : Fin l.length => f l[i.val]) = (l.map f).countP id := by
  induction l with
  | nil => simp [hammingWeight]
  | cons a l ih =>
      rw [hammingWeight_eq_sum, List.map_cons, List.countP_cons]
      have hsum :
          (∑ i : Fin (a :: l).length, if f (a :: l)[i.val] = true then 1 else 0) =
          (if f a = true then 1 else 0) +
            ∑ i : Fin l.length, if f l[i.val] = true then 1 else 0 := by
        let e : Fin (l.length + 1) ≃ Fin (a :: l).length := finCongr rfl
        rw [← Finset.sum_equiv e (s := Finset.univ) (t := Finset.univ) (by simp)
          (fun _ _ => rfl), Fin.sum_univ_succ]
        rfl
      rw [hsum, ← hammingWeight_eq_sum, ih]
      simp only [id_eq]
      cases f a
      · simp
      · simp [Nat.add_comm]

/-- Hamming weight of a list-backed Boolean function equals `List.countP id`. -/
theorem hammingWeight_list_get (bs : List Bool) :
    hammingWeight (fun i : Fin bs.length => bs[i.val]) = bs.countP id := by
  simpa only [List.map_id, id_eq] using hammingWeight_map_list bs id

/-- `((List.finRange n).map x).countP id` equals `hammingWeight x`. -/
theorem countP_map_finRange {n : Nat} (x : Fin n → Bool) :
    ((List.finRange n).map x).countP id = hammingWeight x := by
  have h := hammingWeight_map_list (List.finRange n) x
  have hlen : (List.finRange n).length = n := List.length_finRange
  rw [← h]
  unfold hammingWeight
  rw [Finset.card_filter, Finset.card_filter]
  let e : Fin (List.finRange n).length ≃ Fin n := finCongr hlen
  refine Finset.sum_equiv e (by simp) fun i _ => ?_
  simp [e, Fin.cast]

/-- LSB-first unsigned binary decoding of a `k`-bit vector `b : Fin k → Bool`. -/
def bitsToNat {k : Nat} (b : Fin k → Bool) : Nat :=
  ∑ i : Fin k, if b i then 2 ^ i.val else 0

/-- Every `k`-bit unsigned integer decodes to a value strictly less than `2 ^ k`. -/
theorem bitsToNat_lt {k : Nat} (b : Fin k → Bool) : bitsToNat b < 2 ^ k := by
  induction k with
  | zero =>
      simp [bitsToNat]
  | succ k ih =>
      unfold bitsToNat
      rw [Fin.sum_univ_castSucc]
      have hpre : (∑ i : Fin k, if b i.castSucc then 2 ^ i.val else 0) < 2 ^ k :=
        ih (fun i => b i.castSucc)
      have hlast : (if b (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by
        split_ifs <;> omega
      rw [Nat.pow_succ, Nat.mul_two]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

/-- Testing bit `j` of `bitsToNat b` recovers `b ⟨j, hj⟩` for `j < k` and `false` otherwise. -/
theorem testBit_bitsToNat {k : Nat} (b : Fin k → Bool) (j : Nat) :
    (bitsToNat b).testBit j = if h : j < k then b ⟨j, h⟩ else false := by
  induction k generalizing j with
  | zero =>
      simp [bitsToNat]
  | succ k ih =>
      have hsplit : bitsToNat b =
          bitsToNat (fun i : Fin k => b i.castSucc) +
            if b (Fin.last k) then 2 ^ k else 0 := by
        unfold bitsToNat
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
      rw [hsplit]
      have hlt : bitsToNat (fun i : Fin k => b i.castSucc) < 2 ^ k :=
        bitsToNat_lt (fun i : Fin k => b i.castSucc)
      cases hlast : b (Fin.last k) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [ih (fun i => b i.castSucc) j]
          by_cases hj : j < k
          · have hj1 : j < k + 1 := by omega
            simp [hj, hj1, Fin.castSucc]
          · by_cases hj1 : j < k + 1
            · have hjk : j = k := by omega
              subst hjk
              simp [hj1, ← hlast, Fin.last]
            · simp [hj, hj1]
      | true =>
          simp only [↓reduceIte]
          by_cases hj : j < k
          · have hj1 : j < k + 1 := by omega
            have hdiv : (bitsToNat (fun i : Fin k => b i.castSucc) + 2 ^ k) / 2 ^ j =
                bitsToNat (fun i : Fin k => b i.castSucc) / 2 ^ j + 2 ^ (k - j) := by
              have hpow : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by
                rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
              rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
            have heven : 2 ^ (k - j) % 2 = 0 := by
              have hpos : 1 ≤ k - j := by omega
              rw [show k - j = (k - j - 1) + 1 by omega, Nat.pow_succ]
              omega
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, Nat.add_mod, heven, Nat.add_zero,
              Nat.mod_mod, ← Nat.testBit_eq_decide_div_mod_eq, ih (fun i => b i.castSucc) j]
            simp [hj, hj1, Fin.castSucc]
          · by_cases hjk : j = k
            · subst hjk
              have hj1 : j < j + 1 := Nat.lt_succ_self j
              have hdiv : (bitsToNat (fun i : Fin j => b i.castSucc) + 2 ^ j) / 2 ^ j = 1 := by
                have hq : bitsToNat (fun i : Fin j => b i.castSucc) / 2 ^ j = 0 :=
                  Nat.div_eq_of_lt hlt
                rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), hq]
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
              simp [hj1, ← hlast, Fin.last]
            · have hjgt : k + 1 ≤ j := by omega
              have hsum_lt : bitsToNat (fun i : Fin k => b i.castSucc) + 2 ^ k < 2 ^ j := by
                calc bitsToNat (fun i : Fin k => b i.castSucc) + 2 ^ k
                    < 2 ^ k + 2 ^ k := Nat.add_lt_add_right hlt _
                  _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_two]
                  _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hjgt
              have hdiv : (bitsToNat (fun i : Fin k => b i.castSucc) + 2 ^ k) / 2 ^ j = 0 :=
                Nat.div_eq_of_lt hsum_lt
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
              have hnot : ¬ j < k + 1 := by omega
              simp [hnot]

/-- Two `k`-bit unsigned integers with the same value are bitwise equal; equivalently, if `v < 2^k`
then `bitsToNat (fun i : Fin k => v.testBit i.val) = v`. -/
theorem bitsToNat_testBit {k v : Nat} (hv : v < 2 ^ k) :
    bitsToNat (fun i : Fin k => v.testBit i.val) = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsToNat]
  by_cases hj : j < k
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)
    have hlt : v < 2 ^ j := Nat.lt_of_lt_of_le hv hle
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rfl

/-- `PARITY` Boolean function family: `true` iff `hammingWeight x` is odd. -/
def parityFamily : BoolFnFamily :=
  BoolFnFamily.ofPred fun _ x => decide (hammingWeight x % 2 = 1)

/-- Modular counting family `MOD_p`: `true` iff `hammingWeight x ≡ 0 (mod p)`. -/
def modPFamily (p : Nat) : BoolFnFamily :=
  BoolFnFamily.ofPred fun _ x => decide (hammingWeight x % p = 0)

/-- Majority family `MAJ`: `true` iff at least half of the `n` input bits are `true`
(`n ≤ 2 * hammingWeight x`). -/
def majFamily : BoolFnFamily :=
  BoolFnFamily.ofPred fun n x => decide (n ≤ 2 * hammingWeight x)

/-- Binary addition family `ADD_2`: splits an `n`-bit input into two `w = n / 2`-bit LSB-first
unsigned integers `a` and `b`, and outputs the `(w + 1)`-bit LSB-first sum `a + b`. -/
def add2Family : BoolFnFamily where
  outLen n := n / 2 + 1
  eval n x j :=
    let w := n / 2
    let a : Fin w → Bool := fun i => x ⟨i.val, by omega⟩
    let b : Fin w → Bool := fun i => x ⟨w + i.val, by omega⟩
    (bitsToNat a + bitsToNat b).testBit j.val

/-- The output of `add2Family` decodes to the exact integer sum of its two `n / 2`-bit operands. -/
theorem bitsToNat_add2Family (n : Nat) (x : Fin n → Bool) :
    bitsToNat (add2Family.eval n x) =
      bitsToNat (fun i : Fin (n / 2) => x ⟨i.val, by omega⟩) +
      bitsToNat (fun i : Fin (n / 2) => x ⟨n / 2 + i.val, by omega⟩) := by
  apply bitsToNat_testBit
  dsimp only [add2Family]
  have ha := bitsToNat_lt (fun i : Fin (n / 2) => x ⟨i.val, by omega⟩)
  have hb := bitsToNat_lt (fun i : Fin (n / 2) => x ⟨n / 2 + i.val, by omega⟩)
  rw [Nat.pow_succ, Nat.mul_two]
  omega

/-! ## Section 2: Unbounded-Fan-In Oracle Circuits (`AC0OracleCircuit`) -/

/-- Unbounded-fan-in constant-depth oracle circuit over `n` Boolean inputs with access to a
multi-output Boolean oracle family `G`. Each `.oracle j cs` gate invokes output bit `j` of
`G` at arity `cs.length` on the child subcircuits `cs`. -/
inductive AC0OracleCircuit (G : BoolFnFamily) (n : Nat) where
  -- Input variable `x_i`.
  | var (i : Fin n)
  -- Boolean constant `b`.
  | const (b : Bool)
  -- Logical negation `¬ c`.
  | neg (c : AC0OracleCircuit G n)
  -- Unbounded-fan-in conjunction `⋀ cs`.
  | bigAnd (cs : List (AC0OracleCircuit G n))
  -- Unbounded-fan-in disjunction `⋁ cs`.
  | bigOr (cs : List (AC0OracleCircuit G n))
  -- Oracle gate computing output bit `j` of `G` at arity `cs.length`.
  | oracle (j : Nat) (cs : List (AC0OracleCircuit G n))

/-- Structural induction principle for `AC0OracleCircuit` providing hypotheses for all children
in `cs` on `bigAnd`, `bigOr`, and `oracle` nodes. -/
theorem AC0OracleCircuit.ind {G : BoolFnFamily} {n : Nat}
    {P : AC0OracleCircuit G n → Prop}
    (hvar : ∀ i, P (.var i))
    (hconst : ∀ b, P (.const b))
    (hneg : ∀ c, P c → P (.neg c))
    (hand : ∀ cs, (∀ c ∈ cs, P c) → P (.bigAnd cs))
    (hor : ∀ cs, (∀ c ∈ cs, P c) → P (.bigOr cs))
    (horacle : ∀ j cs, (∀ c ∈ cs, P c) → P (.oracle j cs)) :
    ∀ c, P c
  | .var i => hvar i
  | .const b => hconst b
  | .neg c => hneg c (AC0OracleCircuit.ind hvar hconst hneg hand hor horacle c)
  | .bigAnd cs => hand cs fun c hc =>
      have : sizeOf c < sizeOf (AC0OracleCircuit.bigAnd cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [AC0OracleCircuit.bigAnd.sizeOf_spec]
        omega
      AC0OracleCircuit.ind hvar hconst hneg hand hor horacle c
  | .bigOr cs => hor cs fun c hc =>
      have : sizeOf c < sizeOf (AC0OracleCircuit.bigOr cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [AC0OracleCircuit.bigOr.sizeOf_spec]
        omega
      AC0OracleCircuit.ind hvar hconst hneg hand hor horacle c
  | .oracle j cs => horacle j cs fun c hc =>
      have : sizeOf c < sizeOf (AC0OracleCircuit.oracle j cs) := by
        have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
        simp only [AC0OracleCircuit.oracle.sizeOf_spec]
        omega
      AC0OracleCircuit.ind hvar hconst hneg hand hor horacle c

/-- Evaluates an `AC0OracleCircuit G n` on input `x : Fin n → Bool`. -/
def AC0OracleCircuit.eval {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool) :
    AC0OracleCircuit G n → Bool
  | .var i => x i
  | .const b => b
  | .neg c => !c.eval x
  | .bigAnd cs => evalAll x cs
  | .bigOr cs => evalAny x cs
  | .oracle j cs =>
      let bs := evalList x cs
      G.bit bs.length j (fun i => bs[i.val])
where
  -- Conjunction over a list of child circuits.
  evalAll (x : Fin n → Bool) : List (AC0OracleCircuit G n) → Bool
    | [] => true
    | c :: cs => c.eval x && evalAll x cs
  -- Disjunction over a list of child circuits.
  evalAny (x : Fin n → Bool) : List (AC0OracleCircuit G n) → Bool
    | [] => false
    | c :: cs => c.eval x || evalAny x cs
  -- Evaluates a list of child circuits to a list of Boolean outputs.
  evalList (x : Fin n → Bool) : List (AC0OracleCircuit G n) → List Bool
    | [] => []
    | c :: cs => c.eval x :: evalList x cs

/-- Evaluation rule for `.var i`. -/
@[simp] theorem AC0OracleCircuit.eval_var {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool)
    (i : Fin n) : (AC0OracleCircuit.var (G := G) i).eval x = x i := by
  simp [AC0OracleCircuit.eval]

/-- Evaluation rule for `.const b`. -/
@[simp] theorem AC0OracleCircuit.eval_const {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool)
    (b : Bool) : (AC0OracleCircuit.const (G := G) (n := n) b).eval x = b := by
  simp [AC0OracleCircuit.eval]

/-- Evaluation rule for `.neg c`. -/
@[simp] theorem AC0OracleCircuit.eval_neg {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool)
    (c : AC0OracleCircuit G n) : (AC0OracleCircuit.neg c).eval x = !(c.eval x) := by
  simp [AC0OracleCircuit.eval]

/-- `evalAll` coincides with `List.all`. -/
theorem AC0OracleCircuit.evalAll_eq {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool) :
    ∀ cs : List (AC0OracleCircuit G n),
      AC0OracleCircuit.eval.evalAll x cs = cs.all (fun c => c.eval x)
  | [] => by simp [AC0OracleCircuit.eval.evalAll]
  | c :: cs => by simp [AC0OracleCircuit.eval.evalAll, evalAll_eq x cs]

/-- `evalAny` coincides with `List.any`. -/
theorem AC0OracleCircuit.evalAny_eq {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool) :
    ∀ cs : List (AC0OracleCircuit G n),
      AC0OracleCircuit.eval.evalAny x cs = cs.any (fun c => c.eval x)
  | [] => by simp [AC0OracleCircuit.eval.evalAny]
  | c :: cs => by simp [AC0OracleCircuit.eval.evalAny, evalAny_eq x cs]

/-- `evalList` coincides with `List.map (fun c => c.eval x)`. -/
theorem AC0OracleCircuit.evalList_eq {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool) :
    ∀ cs : List (AC0OracleCircuit G n),
      AC0OracleCircuit.eval.evalList x cs = cs.map (fun c => c.eval x)
  | [] => by simp [AC0OracleCircuit.eval.evalList]
  | c :: cs => by simp [AC0OracleCircuit.eval.evalList, evalList_eq x cs]

/-- Evaluation rule for `.bigAnd cs`. -/
@[simp] theorem AC0OracleCircuit.eval_bigAnd {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool)
    (cs : List (AC0OracleCircuit G n)) :
    (AC0OracleCircuit.bigAnd cs).eval x = cs.all (fun c => c.eval x) := by
  rw [AC0OracleCircuit.eval, evalAll_eq]

/-- Evaluation rule for `.bigOr cs`. -/
@[simp] theorem AC0OracleCircuit.eval_bigOr {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool)
    (cs : List (AC0OracleCircuit G n)) :
    (AC0OracleCircuit.bigOr cs).eval x = cs.any (fun c => c.eval x) := by
  rw [AC0OracleCircuit.eval, evalAny_eq]

/-- Evaluation rule for `.oracle j cs`. -/
@[simp] theorem AC0OracleCircuit.eval_oracle {G : BoolFnFamily} {n : Nat} (x : Fin n → Bool)
    (j : Nat) (cs : List (AC0OracleCircuit G n)) :
    (AC0OracleCircuit.oracle j cs).eval x =
      G.bit cs.length j (fun i => (cs[i.val]).eval x) := by
  rw [AC0OracleCircuit.eval]
  have heq : AC0OracleCircuit.eval.evalList x cs = cs.map (fun c => c.eval x) := evalList_eq x cs
  apply BoolFnFamily.bit_congr G (by rw [heq, List.length_map]) j
  intro i h1 h2
  simp [heq]

/-- Gate depth of an `AC0OracleCircuit G n`: inputs and constants have depth `0`, negation
preserves depth, and `bigAnd`/`bigOr`/`oracle` add `1` to the maximum child depth. -/
def AC0OracleCircuit.depth {G : BoolFnFamily} {n : Nat} : AC0OracleCircuit G n → Nat
  | .var _ | .const _ => 0
  | .neg c => c.depth
  | .bigAnd cs | .bigOr cs | .oracle _ cs => 1 + listMaxDepth cs
where
  -- Maximum depth over a list of child circuits.
  listMaxDepth : List (AC0OracleCircuit G n) → Nat
    | [] => 0
    | c :: cs => max c.depth (listMaxDepth cs)

/-- Every child circuit in `cs` has depth at most `listMaxDepth cs`. -/
theorem AC0OracleCircuit.depth_le_listMaxDepth {G : BoolFnFamily} {n : Nat} :
    ∀ {cs : List (AC0OracleCircuit G n)} {c : AC0OracleCircuit G n},
      c ∈ cs → c.depth ≤ AC0OracleCircuit.depth.listMaxDepth cs
  | [], _, h => by cases h
  | a :: as, c, h => by
      dsimp only [AC0OracleCircuit.depth.listMaxDepth]
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (depth_le_listMaxDepth hr) (Nat.le_max_right _ _)

/-- If every circuit in `cs` has depth at most `d`, then `listMaxDepth cs ≤ d`. -/
theorem AC0OracleCircuit.listMaxDepth_le {G : BoolFnFamily} {n : Nat} (d : Nat) :
    ∀ cs : List (AC0OracleCircuit G n),
      (∀ c ∈ cs, c.depth ≤ d) → AC0OracleCircuit.depth.listMaxDepth cs ≤ d
  | [], _ => Nat.zero_le d
  | a :: as, h => by
      dsimp only [AC0OracleCircuit.depth.listMaxDepth]
      exact Nat.max_le.mpr ⟨h a List.mem_cons_self,
        listMaxDepth_le d as fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

/-- Total tree node count (size) of an `AC0OracleCircuit G n`. -/
def AC0OracleCircuit.size {G : BoolFnFamily} {n : Nat} : AC0OracleCircuit G n → Nat
  | .var _ | .const _ => 1
  | .neg c => 1 + c.size
  | .bigAnd cs | .bigOr cs | .oracle _ cs => 1 + listSumSize cs
where
  -- Sum of sizes over a list of child circuits.
  listSumSize : List (AC0OracleCircuit G n) → Nat
    | [] => 0
    | c :: cs => c.size + listSumSize cs

/-- Every `AC0OracleCircuit` has size at least `1`. -/
theorem AC0OracleCircuit.size_pos {G : BoolFnFamily} {n : Nat} :
    ∀ c : AC0OracleCircuit G n, 1 ≤ c.size
  | .var _ | .const _ => Nat.le_refl 1
  | .neg _ | .bigAnd _ | .bigOr _ | .oracle _ _ => by dsimp only [AC0OracleCircuit.size]; omega

/-- Upper bound on `listSumSize cs` when every child has size at most `M`. -/
theorem AC0OracleCircuit.listSumSize_le {G : BoolFnFamily} {n : Nat} (M : Nat) :
    ∀ cs : List (AC0OracleCircuit G n),
      (∀ c ∈ cs, c.size ≤ M) → AC0OracleCircuit.size.listSumSize cs ≤ cs.length * M
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      dsimp only [AC0OracleCircuit.size.listSumSize, List.length_cons]
      have ha := h a List.mem_cons_self
      have has := listSumSize_le M as fun c hc => h c (List.mem_cons_of_mem _ hc)
      rw [Nat.succ_mul]
      omega

/-- Every child circuit in `cs` has size at most `listSumSize cs`. -/
theorem AC0OracleCircuit.size_le_listSumSize {G : BoolFnFamily} {n : Nat} :
    ∀ {cs : List (AC0OracleCircuit G n)} {c : AC0OracleCircuit G n},
      c ∈ cs → c.size ≤ AC0OracleCircuit.size.listSumSize cs
  | [], _, h => by cases h
  | a :: as, c, h => by
      dsimp only [AC0OracleCircuit.size.listSumSize]
      rcases List.mem_cons.mp h with rfl | hr
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (size_le_listSumSize hr) (Nat.le_add_left _ _)

/-- The list length `cs.length` is at most `listSumSize cs`, because every circuit has size `≥ 1`. -/
theorem AC0OracleCircuit.length_le_listSumSize {G : BoolFnFamily} {n : Nat} :
    ∀ cs : List (AC0OracleCircuit G n),
      cs.length ≤ AC0OracleCircuit.size.listSumSize cs
  | [] => Nat.le_refl 0
  | c :: cs => by
      dsimp only [AC0OracleCircuit.size.listSumSize, List.length_cons]
      have hc := c.size_pos
      have hcs := length_le_listSumSize cs
      omega

/-- `listSumSize` over an append equals the sum of the two `listSumSize` values. -/
theorem AC0OracleCircuit.listSumSize_append {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) :
    AC0OracleCircuit.size.listSumSize (as ++ bs) =
      AC0OracleCircuit.size.listSumSize as + AC0OracleCircuit.size.listSumSize bs := by
  induction as with
  | nil => simp [AC0OracleCircuit.size.listSumSize]
  | cons a as ih =>
      simp only [List.cons_append, AC0OracleCircuit.size.listSumSize, ih]
      omega

/-- Decidable check that an `AC0OracleCircuit` contains no `.oracle` gates. -/
def AC0OracleCircuit.isOracleFree {G : BoolFnFamily} {n : Nat} : AC0OracleCircuit G n → Bool
  | .var _ | .const _ => true
  | .neg c => c.isOracleFree
  | .bigAnd cs | .bigOr cs => listOracleFree cs
  | .oracle _ _ => false
where
  -- Checks that every circuit in a list is oracle-free.
  listOracleFree : List (AC0OracleCircuit G n) → Bool
    | [] => true
    | c :: cs => c.isOracleFree && listOracleFree cs

/-- Reinterprets an `emptyOracle` circuit over any target oracle `G` by replacing every `.oracle`
gate with `.const false`. -/
def AC0OracleCircuit.elimEmptyOracle {G : BoolFnFamily} {n : Nat} :
    AC0OracleCircuit emptyOracle n → AC0OracleCircuit G n
  | .var i => .var i
  | .const b => .const b
  | .neg c => .neg c.elimEmptyOracle
  | .bigAnd cs => .bigAnd (elimList cs)
  | .bigOr cs => .bigOr (elimList cs)
  | .oracle _ _ => .const false
where
  -- Maps `elimEmptyOracle` over a list of child circuits.
  elimList : List (AC0OracleCircuit emptyOracle n) → List (AC0OracleCircuit G n)
    | [] => []
    | c :: cs => c.elimEmptyOracle :: elimList cs

private theorem elimEmptyOracle_elimList_eq {G : BoolFnFamily} {n : Nat} :
    ∀ cs : List (AC0OracleCircuit emptyOracle n),
      AC0OracleCircuit.elimEmptyOracle.elimList (G := G) cs =
        cs.map AC0OracleCircuit.elimEmptyOracle
  | [] => rfl
  | c :: cs => by
      simp [AC0OracleCircuit.elimEmptyOracle.elimList, elimEmptyOracle_elimList_eq cs]

/-- `elimEmptyOracle` produces an oracle-free circuit with identical evaluation, depth `≤`,
and size `≤`. -/
theorem AC0OracleCircuit.elimEmptyOracle_spec {G : BoolFnFamily} {n : Nat}
    (c : AC0OracleCircuit emptyOracle n) :
    (c.elimEmptyOracle (G := G)).isOracleFree = true ∧
    (c.elimEmptyOracle (G := G)).depth ≤ c.depth ∧
    (c.elimEmptyOracle (G := G)).size ≤ c.size ∧
    ∀ x : Fin n → Bool, (c.elimEmptyOracle (G := G)).eval x = c.eval x := by
  induction c using AC0OracleCircuit.ind with
  | hvar i =>
      exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun x => by simp [elimEmptyOracle]⟩
  | hconst b =>
      exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, fun x => by simp [elimEmptyOracle]⟩
  | hneg c ih =>
      exact ⟨ih.1, ih.2.1, Nat.add_le_add_left ih.2.2.1 1,
        fun x => by simp [elimEmptyOracle, ih.2.2.2 x]⟩
  | hand cs ih =>
      have hlist :
          AC0OracleCircuit.isOracleFree.listOracleFree
            (cs.map (AC0OracleCircuit.elimEmptyOracle (G := G))) = true ∧
          AC0OracleCircuit.depth.listMaxDepth
            (cs.map (AC0OracleCircuit.elimEmptyOracle (G := G))) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0OracleCircuit.size.listSumSize
            (cs.map (AC0OracleCircuit.elimEmptyOracle (G := G))) ≤
            AC0OracleCircuit.size.listSumSize cs := by
        induction cs with
        | nil => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp [isOracleFree.listOracleFree, ha.1, hrest.1]
            · simp only [List.map_cons, depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.2.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.2.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, size.listSumSize]
              exact Nat.add_le_add ha.2.2.1 hrest.2.2
      refine ⟨?_, ?_, ?_, fun x => ?_⟩
      · dsimp only [elimEmptyOracle, isOracleFree]
        rw [elimEmptyOracle_elimList_eq]
        exact hlist.1
      · dsimp only [elimEmptyOracle, depth]
        rw [elimEmptyOracle_elimList_eq]
        exact Nat.add_le_add_left hlist.2.1 1
      · dsimp only [elimEmptyOracle, size]
        rw [elimEmptyOracle_elimList_eq]
        exact Nat.add_le_add_left hlist.2.2 1
      · dsimp only [elimEmptyOracle]
        rw [elimEmptyOracle_elimList_eq, eval_bigAnd, eval_bigAnd, List.all_map]
        exact list_all_eq_of_forall fun a ha => (ih a ha).2.2.2 x
  | hor cs ih =>
      have hlist :
          AC0OracleCircuit.isOracleFree.listOracleFree
            (cs.map (AC0OracleCircuit.elimEmptyOracle (G := G))) = true ∧
          AC0OracleCircuit.depth.listMaxDepth
            (cs.map (AC0OracleCircuit.elimEmptyOracle (G := G))) ≤
            AC0OracleCircuit.depth.listMaxDepth cs ∧
          AC0OracleCircuit.size.listSumSize
            (cs.map (AC0OracleCircuit.elimEmptyOracle (G := G))) ≤
            AC0OracleCircuit.size.listSumSize cs := by
        induction cs with
        | nil => exact ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
        | cons a as ihas =>
            have ha := ih a List.mem_cons_self
            have hrest := ihas (fun b hb => ih b (List.mem_cons_of_mem _ hb))
            refine ⟨?_, ?_, ?_⟩
            · simp [isOracleFree.listOracleFree, ha.1, hrest.1]
            · simp only [List.map_cons, depth.listMaxDepth]
              exact Nat.max_le.mpr
                ⟨Nat.le_trans ha.2.1 (Nat.le_max_left _ _),
                 Nat.le_trans hrest.2.1 (Nat.le_max_right _ _)⟩
            · simp only [List.map_cons, size.listSumSize]
              exact Nat.add_le_add ha.2.2.1 hrest.2.2
      refine ⟨?_, ?_, ?_, fun x => ?_⟩
      · dsimp only [elimEmptyOracle, isOracleFree]
        rw [elimEmptyOracle_elimList_eq]
        exact hlist.1
      · dsimp only [elimEmptyOracle, depth]
        rw [elimEmptyOracle_elimList_eq]
        exact Nat.add_le_add_left hlist.2.1 1
      · dsimp only [elimEmptyOracle, size]
        rw [elimEmptyOracle_elimList_eq]
        exact Nat.add_le_add_left hlist.2.2 1
      · dsimp only [elimEmptyOracle]
        rw [elimEmptyOracle_elimList_eq, eval_bigOr, eval_bigOr, List.any_map]
        exact list_any_eq_of_forall fun a ha => (ih a ha).2.2.2 x
  | horacle j cs _ =>
      refine ⟨rfl, Nat.zero_le _, AC0OracleCircuit.size_pos (.oracle j cs), fun x => ?_⟩
      dsimp only [elimEmptyOracle]
      rw [eval_const, eval_oracle, emptyOracle_bit]

/-! ## Section 3: Wire Substitution, Oracle Substitution, and Reducibility Preorder -/

/-- Substitutes each input wire `i : Fin m` of an `AC0OracleCircuit G m` with the `i`-th circuit
in `fs : List (AC0OracleCircuit G n)` (defaulting to `.const false` if out of range). -/
def AC0OracleCircuit.substWiresList {G : BoolFnFamily} {m n : Nat}
    (fs : List (AC0OracleCircuit G n)) : AC0OracleCircuit G m → AC0OracleCircuit G n
  | .var i => fs.getD i.val (.const false)
  | .const b => .const b
  | .neg c => .neg (c.substWiresList fs)
  | .bigAnd cs => .bigAnd (substList fs cs)
  | .bigOr cs => .bigOr (substList fs cs)
  | .oracle j cs => .oracle j (substList fs cs)
where
  -- Maps `substWiresList fs` over a list of child circuits.
  substList (fs : List (AC0OracleCircuit G n)) :
      List (AC0OracleCircuit G m) → List (AC0OracleCircuit G n)
    | [] => []
    | c :: cs => c.substWiresList fs :: substList fs cs

private theorem substList_eq_map {G : BoolFnFamily} {m n : Nat}
    (fs : List (AC0OracleCircuit G n)) :
    ∀ cs : List (AC0OracleCircuit G m),
      AC0OracleCircuit.substWiresList.substList fs cs = cs.map (AC0OracleCircuit.substWiresList fs)
  | [] => rfl
  | c :: cs => by simp [AC0OracleCircuit.substWiresList.substList, substList_eq_map fs cs]

/-- Evaluation semantics of `substWiresList` when `fs.length = m`. -/
theorem AC0OracleCircuit.eval_substWiresList {G : BoolFnFamily} {m n : Nat}
    (fs : List (AC0OracleCircuit G n)) (hlen : fs.length = m) (x : Fin n → Bool)
    (c : AC0OracleCircuit G m) :
    (c.substWiresList fs).eval x = c.eval (fun i => (fs[i.val]'(by omega)).eval x) := by
  induction c using AC0OracleCircuit.ind with
  | hvar i =>
      dsimp only [substWiresList]
      have hi : i.val < fs.length := by omega
      simp [List.getD_eq_getElem?_getD, hi]
  | hconst b =>
      simp [substWiresList]
  | hneg c ih =>
      simp [substWiresList, ih]
  | hand cs ih =>
      dsimp only [substWiresList]
      rw [substList_eq_map, eval_bigAnd, eval_bigAnd, List.all_map]
      exact list_all_eq_of_forall fun a ha => ih a ha
  | hor cs ih =>
      dsimp only [substWiresList]
      rw [substList_eq_map, eval_bigOr, eval_bigOr, List.any_map]
      exact list_any_eq_of_forall fun a ha => ih a ha
  | horacle j cs ih =>
      dsimp only [substWiresList]
      rw [substList_eq_map, eval_oracle, eval_oracle]
      apply BoolFnFamily.bit_congr G (List.length_map _) j
      intro i h1 h2
      simp only [List.getElem_map]
      exact ih cs[i] (List.getElem_mem h2)

/-- Additive depth bound for wire substitution:
`(c.substWiresList fs).depth ≤ c.depth + listMaxDepth fs`. -/
theorem AC0OracleCircuit.depth_substWiresList_le {G : BoolFnFamily} {m n : Nat}
    (fs : List (AC0OracleCircuit G n)) (c : AC0OracleCircuit G m) :
    (c.substWiresList fs).depth ≤ c.depth + AC0OracleCircuit.depth.listMaxDepth fs := by
  induction c using AC0OracleCircuit.ind with
  | hvar i =>
      dsimp only [substWiresList, depth]
      by_cases hi : i.val < fs.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          Nat.zero_add]
        exact depth_le_listMaxDepth (List.getElem_mem hi)
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none, depth, Nat.zero_add]
        exact Nat.zero_le _
  | hconst _ => exact Nat.zero_le _
  | hneg _ ih => exact ih
  | hand cs ih =>
      dsimp only [substWiresList, depth]
      rw [substList_eq_map]
      have hmax : AC0OracleCircuit.depth.listMaxDepth (cs.map (substWiresList fs)) ≤
          AC0OracleCircuit.depth.listMaxDepth cs + AC0OracleCircuit.depth.listMaxDepth fs := by
        apply listMaxDepth_le
        intro d hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        exact Nat.le_trans (ih a ha)
          (Nat.add_le_add_right (depth_le_listMaxDepth ha) _)
      omega
  | hor cs ih =>
      dsimp only [substWiresList, depth]
      rw [substList_eq_map]
      have hmax : AC0OracleCircuit.depth.listMaxDepth (cs.map (substWiresList fs)) ≤
          AC0OracleCircuit.depth.listMaxDepth cs + AC0OracleCircuit.depth.listMaxDepth fs := by
        apply listMaxDepth_le
        intro d hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        exact Nat.le_trans (ih a ha)
          (Nat.add_le_add_right (depth_le_listMaxDepth ha) _)
      omega
  | horacle _ cs ih =>
      dsimp only [substWiresList, depth]
      rw [substList_eq_map]
      have hmax : AC0OracleCircuit.depth.listMaxDepth (cs.map (substWiresList fs)) ≤
          AC0OracleCircuit.depth.listMaxDepth cs + AC0OracleCircuit.depth.listMaxDepth fs := by
        apply listMaxDepth_le
        intro d hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        exact Nat.le_trans (ih a ha)
          (Nat.add_le_add_right (depth_le_listMaxDepth ha) _)
      omega

private theorem listSumSize_map_le_mul {G : BoolFnFamily} {m n : Nat}
    (fs : List (AC0OracleCircuit G n)) (B : Nat) :
    ∀ cs : List (AC0OracleCircuit G m),
      (∀ c ∈ cs, (c.substWiresList fs).size ≤ c.size * B) →
      AC0OracleCircuit.size.listSumSize (cs.map (AC0OracleCircuit.substWiresList fs)) ≤
        AC0OracleCircuit.size.listSumSize cs * B
  | [], _ => Nat.zero_le _
  | a :: as, hB => by
      simp only [List.map_cons, AC0OracleCircuit.size.listSumSize, Nat.add_mul]
      exact Nat.add_le_add (hB a List.mem_cons_self)
        (listSumSize_map_le_mul fs B as fun b hb => hB b (List.mem_cons_of_mem _ hb))

/-- Multiplicative size bound for wire substitution:
`(c.substWiresList fs).size ≤ c.size * (1 + listSumSize fs)`. -/
theorem AC0OracleCircuit.size_substWiresList_le {G : BoolFnFamily} {m n : Nat}
    (fs : List (AC0OracleCircuit G n)) (c : AC0OracleCircuit G m) :
    (c.substWiresList fs).size ≤ c.size * (1 + AC0OracleCircuit.size.listSumSize fs) := by
  induction c using AC0OracleCircuit.ind with
  | hvar i =>
      dsimp only [substWiresList, size]
      rw [Nat.one_mul]
      by_cases hi : i.val < fs.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hle := size_le_listSumSize (List.getElem_mem hi)
        omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          Option.getD_none, size]
        omega
  | hconst _ => dsimp only [substWiresList, size]; omega
  | hneg c ih =>
      dsimp only [substWiresList, size]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | hand cs ih =>
      dsimp only [substWiresList, size]
      rw [substList_eq_map, Nat.add_mul, Nat.one_mul]
      have hsum := listSumSize_map_le_mul fs (1 + size.listSumSize fs) cs ih
      omega
  | hor cs ih =>
      dsimp only [substWiresList, size]
      rw [substList_eq_map, Nat.add_mul, Nat.one_mul]
      have hsum := listSumSize_map_le_mul fs (1 + size.listSumSize fs) cs ih
      omega
  | horacle _ cs ih =>
      dsimp only [substWiresList, size]
      rw [substList_eq_map, Nat.add_mul, Nat.one_mul]
      have hsum := listSumSize_map_le_mul fs (1 + size.listSumSize fs) cs ih
      omega

/-- Substitutes every `G`-oracle gate inside an `AC0OracleCircuit G n` with an explicit
`H`-oracle circuit family `impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m`. -/
def AC0OracleCircuit.substOracle {G H : BoolFnFamily}
    (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m) {n : Nat} :
    AC0OracleCircuit G n → AC0OracleCircuit H n
  | .var i => .var i
  | .const b => .const b
  | .neg c => .neg (c.substOracle impl)
  | .bigAnd cs => .bigAnd (substOracleList impl cs)
  | .bigOr cs => .bigOr (substOracleList impl cs)
  | .oracle j cs =>
      let cs' := substOracleList impl cs
      if h : j < G.outLen cs.length then
        (impl cs.length ⟨j, h⟩).substWiresList cs'
      else
        .const false
where
  -- Maps `substOracle impl` over a list of child circuits.
  substOracleList (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m) :
      List (AC0OracleCircuit G n) → List (AC0OracleCircuit H n)
    | [] => []
    | c :: cs => c.substOracle impl :: substOracleList impl cs

private theorem substOracleList_eq_map {G H : BoolFnFamily}
    (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m) {n : Nat} :
    ∀ cs : List (AC0OracleCircuit G n),
      AC0OracleCircuit.substOracle.substOracleList impl cs =
        cs.map (AC0OracleCircuit.substOracle impl)
  | [] => rfl
  | c :: cs => by
      simp [AC0OracleCircuit.substOracle.substOracleList, substOracleList_eq_map impl cs]

/-- Evaluation correctness of oracle substitution when `impl` faithfully computes `G`. -/
theorem AC0OracleCircuit.eval_substOracle {G H : BoolFnFamily}
    (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m)
    (himpl : ∀ m j y, (impl m j).eval y = G.eval m y j)
    {n : Nat} (x : Fin n → Bool) (c : AC0OracleCircuit G n) :
    (c.substOracle impl).eval x = c.eval x := by
  induction c using AC0OracleCircuit.ind with
  | hvar _ => simp [substOracle]
  | hconst _ => simp [substOracle]
  | hneg _ ih => simp [substOracle, ih]
  | hand cs ih =>
      dsimp only [substOracle]
      rw [substOracleList_eq_map, eval_bigAnd, eval_bigAnd, List.all_map]
      exact list_all_eq_of_forall fun a ha => ih a ha
  | hor cs ih =>
      dsimp only [substOracle]
      rw [substOracleList_eq_map, eval_bigOr, eval_bigOr, List.any_map]
      exact list_any_eq_of_forall fun a ha => ih a ha
  | horacle j cs ih =>
      dsimp only [substOracle]
      rw [substOracleList_eq_map, eval_oracle]
      unfold BoolFnFamily.bit
      split_ifs with hj
      · rw [eval_substWiresList _ (by rw [List.length_map]) x, himpl]
        congr 1
        funext i
        simp only [List.getElem_map]
        exact ih cs[i.val] (List.getElem_mem i.isLt)
      · simp

/-- Multiplicative depth bound for oracle substitution: if `impl` has depth `≤ d₂` on all arities
`m ≤ c.size`, then `(c.substOracle impl).depth ≤ c.depth * max 1 d₂`. -/
theorem AC0OracleCircuit.depth_substOracle_le {G H : BoolFnFamily}
    (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m) (d₂ : Nat) {n : Nat}
    (c : AC0OracleCircuit G n)
    (h : ∀ m ≤ c.size, ∀ j, (impl m j).depth ≤ d₂) :
    (c.substOracle impl).depth ≤ c.depth * max 1 d₂ := by
  induction c using AC0OracleCircuit.ind with
  | hvar _ => exact Nat.zero_le _
  | hconst _ => exact Nat.zero_le _
  | hneg c ih =>
      exact ih fun m hm => h m (Nat.le_trans hm (by dsimp only [size]; omega))
  | hand cs ih =>
      dsimp only [substOracle, depth]
      rw [substOracleList_eq_map]
      have hchild : AC0OracleCircuit.depth.listMaxDepth (cs.map (substOracle impl)) ≤
          AC0OracleCircuit.depth.listMaxDepth cs * max 1 d₂ := by
        apply listMaxDepth_le
        intro d hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        have ha_sub : ∀ m ≤ a.size, ∀ j, (impl m j).depth ≤ d₂ := fun m hm =>
          h m (Nat.le_trans hm (Nat.le_trans (size_le_listSumSize ha) (by dsimp only [size]; omega)))
        exact Nat.le_trans (ih a ha ha_sub)
          (Nat.mul_le_mul_right _ (depth_le_listMaxDepth ha))
      have hD : 1 ≤ max 1 d₂ := Nat.le_max_left 1 d₂
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | hor cs ih =>
      dsimp only [substOracle, depth]
      rw [substOracleList_eq_map]
      have hchild : AC0OracleCircuit.depth.listMaxDepth (cs.map (substOracle impl)) ≤
          AC0OracleCircuit.depth.listMaxDepth cs * max 1 d₂ := by
        apply listMaxDepth_le
        intro d hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        have ha_sub : ∀ m ≤ a.size, ∀ j, (impl m j).depth ≤ d₂ := fun m hm =>
          h m (Nat.le_trans hm (Nat.le_trans (size_le_listSumSize ha) (by dsimp only [size]; omega)))
        exact Nat.le_trans (ih a ha ha_sub)
          (Nat.mul_le_mul_right _ (depth_le_listMaxDepth ha))
      have hD : 1 ≤ max 1 d₂ := Nat.le_max_left 1 d₂
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | horacle j cs ih =>
      dsimp only [substOracle, depth]
      rw [substOracleList_eq_map]
      split_ifs with hj
      · have hchild : AC0OracleCircuit.depth.listMaxDepth (cs.map (substOracle impl)) ≤
            AC0OracleCircuit.depth.listMaxDepth cs * max 1 d₂ := by
          apply listMaxDepth_le
          intro d hd
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
          have ha_sub : ∀ m ≤ a.size, ∀ j', (impl m j').depth ≤ d₂ := fun m hm =>
            h m (Nat.le_trans hm
              (Nat.le_trans (size_le_listSumSize ha) (by dsimp only [size]; omega)))
          exact Nat.le_trans (ih a ha ha_sub)
            (Nat.mul_le_mul_right _ (depth_le_listMaxDepth ha))
        have hlen_le : cs.length ≤ (AC0OracleCircuit.oracle j cs).size := by
          dsimp only [size]
          have := length_le_listSumSize cs
          omega
        have himpl_d : (impl cs.length ⟨j, hj⟩).depth ≤ d₂ := h cs.length hlen_le ⟨j, hj⟩
        have hsub := depth_substWiresList_le (cs.map (substOracle impl)) (impl cs.length ⟨j, hj⟩)
        have hD : d₂ ≤ max 1 d₂ := Nat.le_max_right 1 d₂
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · exact Nat.zero_le _

private theorem listSumSize_map_substOracle_le {G H : BoolFnFamily}
    (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m) (M₂ D : Nat) (hM₂ : 1 ≤ M₂)
    {n : Nat} :
    ∀ cs : List (AC0OracleCircuit G n),
      (∀ a ∈ cs, a.depth ≤ D) →
      (∀ a ∈ cs, (a.substOracle impl).size ≤ a.size * M₂ ^ a.depth) →
      AC0OracleCircuit.size.listSumSize (cs.map (AC0OracleCircuit.substOracle impl)) ≤
        AC0OracleCircuit.size.listSumSize cs * M₂ ^ D
  | [], _, _ => Nat.zero_le _
  | a :: as, hd, hsz => by
      simp only [List.map_cons, AC0OracleCircuit.size.listSumSize, Nat.add_mul]
      have ha1 : (a.substOracle impl).size ≤ a.size * M₂ ^ a.depth := hsz a List.mem_cons_self
      have ha2 : M₂ ^ a.depth ≤ M₂ ^ D := Nat.pow_le_pow_right hM₂ (hd a List.mem_cons_self)
      have ha : (a.substOracle impl).size ≤ a.size * M₂ ^ D :=
        Nat.le_trans ha1 (Nat.mul_le_mul_left a.size ha2)
      have has := listSumSize_map_substOracle_le impl M₂ D hM₂ as
        (fun b hb => hd b (List.mem_cons_of_mem _ hb))
        (fun b hb => hsz b (List.mem_cons_of_mem _ hb))
      exact Nat.add_le_add ha has

/-- Size bound for oracle substitution: if `impl` has size `≤ M₂` (with `1 ≤ M₂`) on all arities
`m ≤ c.size`, then `(c.substOracle impl).size ≤ c.size * M₂ ^ c.depth`. -/
theorem AC0OracleCircuit.size_substOracle_le {G H : BoolFnFamily}
    (impl : (m : Nat) → Fin (G.outLen m) → AC0OracleCircuit H m) (M₂ : Nat) (hM₂ : 1 ≤ M₂)
    {n : Nat} (c : AC0OracleCircuit G n)
    (h : ∀ m ≤ c.size, ∀ j, (impl m j).size ≤ M₂) :
    (c.substOracle impl).size ≤ c.size * M₂ ^ c.depth := by
  induction c using AC0OracleCircuit.ind with
  | hvar _ => simp [substOracle, size, depth]
  | hconst _ => simp [substOracle, size, depth]
  | hneg c ih =>
      dsimp only [substOracle, size, depth]
      have hsub := ih fun m hm => h m (Nat.le_trans hm (by dsimp only [size]; omega))
      have hpow : 1 ≤ M₂ ^ c.depth := Nat.pow_pos hM₂
      rw [Nat.add_mul, Nat.one_mul]
      omega
  | hand cs ih =>
      dsimp only [substOracle, size, depth]
      rw [substOracleList_eq_map]
      have hchild : AC0OracleCircuit.size.listSumSize (cs.map (substOracle impl)) ≤
          AC0OracleCircuit.size.listSumSize cs * M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs :=
        listSumSize_map_substOracle_le impl M₂ (depth.listMaxDepth cs) hM₂ cs
          (fun a ha => depth_le_listMaxDepth ha)
          (fun a ha => ih a ha fun m hm =>
            h m (Nat.le_trans hm
              (Nat.le_trans (size_le_listSumSize ha) (by dsimp only [size]; omega))))
      have hpow1 : 1 ≤ M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs := Nat.pow_pos hM₂
      have hpow_le : M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs ≤
          M₂ ^ (1 + AC0OracleCircuit.depth.listMaxDepth cs) :=
        Nat.pow_le_pow_right hM₂ (Nat.le_add_left _ 1)
      calc 1 + size.listSumSize (cs.map (substOracle impl))
          ≤ M₂ ^ depth.listMaxDepth cs + size.listSumSize cs * M₂ ^ depth.listMaxDepth cs :=
            Nat.add_le_add hpow1 hchild
        _ = (1 + size.listSumSize cs) * M₂ ^ depth.listMaxDepth cs := by
            rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (1 + size.listSumSize cs) * M₂ ^ (1 + depth.listMaxDepth cs) :=
            Nat.mul_le_mul_left _ hpow_le
  | hor cs ih =>
      dsimp only [substOracle, size, depth]
      rw [substOracleList_eq_map]
      have hchild : AC0OracleCircuit.size.listSumSize (cs.map (substOracle impl)) ≤
          AC0OracleCircuit.size.listSumSize cs * M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs :=
        listSumSize_map_substOracle_le impl M₂ (depth.listMaxDepth cs) hM₂ cs
          (fun a ha => depth_le_listMaxDepth ha)
          (fun a ha => ih a ha fun m hm =>
            h m (Nat.le_trans hm
              (Nat.le_trans (size_le_listSumSize ha) (by dsimp only [size]; omega))))
      have hpow1 : 1 ≤ M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs := Nat.pow_pos hM₂
      have hpow_le : M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs ≤
          M₂ ^ (1 + AC0OracleCircuit.depth.listMaxDepth cs) :=
        Nat.pow_le_pow_right hM₂ (Nat.le_add_left _ 1)
      calc 1 + size.listSumSize (cs.map (substOracle impl))
          ≤ M₂ ^ depth.listMaxDepth cs + size.listSumSize cs * M₂ ^ depth.listMaxDepth cs :=
            Nat.add_le_add hpow1 hchild
        _ = (1 + size.listSumSize cs) * M₂ ^ depth.listMaxDepth cs := by
            rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (1 + size.listSumSize cs) * M₂ ^ (1 + depth.listMaxDepth cs) :=
            Nat.mul_le_mul_left _ hpow_le
  | horacle j cs ih =>
      dsimp only [substOracle, size, depth]
      rw [substOracleList_eq_map]
      split_ifs with hj
      · have hchild : AC0OracleCircuit.size.listSumSize (cs.map (substOracle impl)) ≤
            AC0OracleCircuit.size.listSumSize cs * M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs :=
          listSumSize_map_substOracle_le impl M₂ (depth.listMaxDepth cs) hM₂ cs
            (fun a ha => depth_le_listMaxDepth ha)
            (fun a ha => ih a ha fun m hm =>
              h m (Nat.le_trans hm
                (Nat.le_trans (size_le_listSumSize ha) (by dsimp only [size]; omega))))
        have hlen_le : cs.length ≤ (AC0OracleCircuit.oracle j cs).size := by
          dsimp only [size]
          have := length_le_listSumSize cs
          omega
        have himpl_sz : (impl cs.length ⟨j, hj⟩).size ≤ M₂ := h cs.length hlen_le ⟨j, hj⟩
        have hpow1 : 1 ≤ M₂ ^ AC0OracleCircuit.depth.listMaxDepth cs := Nat.pow_pos hM₂
        have hsub := size_substWiresList_le (cs.map (substOracle impl)) (impl cs.length ⟨j, hj⟩)
        calc ((impl cs.length ⟨j, hj⟩).substWiresList (cs.map (substOracle impl))).size
            ≤ (impl cs.length ⟨j, hj⟩).size *
                (1 + size.listSumSize (cs.map (substOracle impl))) := hsub
          _ ≤ M₂ * (M₂ ^ depth.listMaxDepth cs +
                size.listSumSize cs * M₂ ^ depth.listMaxDepth cs) :=
              Nat.mul_le_mul himpl_sz (Nat.add_le_add hpow1 hchild)
          _ = (1 + size.listSumSize cs) * M₂ ^ (1 + depth.listMaxDepth cs) := by
              rw [Nat.pow_add, Nat.pow_one]
              ring
      · dsimp only [size]
        have hpow : 1 ≤ M₂ ^ (1 + depth.listMaxDepth cs) := Nat.pow_pos hM₂
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- Constant-depth reducibility `F ≤_{AC⁰} G` (Chandra–Stockmeyer–Vishkin 1984, §2):
each output bit of `F` on `n`-bit inputs is computed by an `AC0OracleCircuit G n` of constant
depth `≤ d` and polynomial size `≤ A * (n + 2) ^ k`. -/
def AC0Reduces (F G : BoolFnFamily) : Prop :=
  ∃ (d A k : Nat) (C : (n : Nat) → Fin (F.outLen n) → AC0OracleCircuit G n),
    (∀ n j, (C n j).depth ≤ d) ∧
    (∀ n j, (C n j).size ≤ A * (n + 2) ^ k) ∧
    (∀ n j x, (C n j).eval x = F.eval n x j)

/-- Constant-depth equivalence `F ≡_{AC⁰} G`: mutual constant-depth reducibility. -/
def AC0Equiv (F G : BoolFnFamily) : Prop :=
  AC0Reduces F G ∧ AC0Reduces G F

/-- Membership in `AC⁰`: constant-depth polynomial-size reducibility to `emptyOracle`
(equivalently, computable by constant-depth polynomial-size oracle-free circuits). -/
def InAC0 (F : BoolFnFamily) : Prop :=
  AC0Reduces F emptyOracle

/-- Reflexivity of constant-depth reducibility (`F ≤_{AC⁰} F`): a single oracle gate on the `n`
input wires has depth `1` and size `n + 1 ≤ 1 * (n + 2) ^ 1`. -/
theorem ac0Reduces_refl (F : BoolFnFamily) : AC0Reduces F F := by
  refine ⟨1, 1, 1, fun n j => .oracle j.val ((List.finRange n).map .var), ?_, ?_, ?_⟩
  · intro n j
    dsimp only [AC0OracleCircuit.depth]
    have h0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange n).map (AC0OracleCircuit.var (G := F))) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rfl
    omega
  · intro n j
    dsimp only [AC0OracleCircuit.size]
    have hsum : AC0OracleCircuit.size.listSumSize
        ((List.finRange n).map (AC0OracleCircuit.var (G := F))) ≤ n := by
      have h := AC0OracleCircuit.listSumSize_le 1
        ((List.finRange n).map (AC0OracleCircuit.var (G := F))) (by
          intro c hc
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
          exact Nat.le_refl 1)
      simpa only [List.length_map, List.length_finRange, Nat.mul_one] using h
    rw [Nat.one_mul, Nat.pow_one]
    omega
  · intro n j x
    rw [AC0OracleCircuit.eval_oracle]
    have hcongr :
        F.bit ((List.finRange n).map (AC0OracleCircuit.var (G := F))).length j.val
          (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := F)))[i.val]).eval x) =
        F.bit n j.val x := by
      apply BoolFnFamily.bit_congr F (by simp) j.val
      intro i h1 h2
      simp
    rw [hcongr]
    simp [BoolFnFamily.bit, j.isLt]

/-- Transitivity (oracle-substitution composition) of constant-depth reducibility:
if `F ≤_{AC⁰} G` and `G ≤_{AC⁰} H`, then `F ≤_{AC⁰} H`. -/
theorem ac0Reduces_trans {F G H : BoolFnFamily}
    (hFG : AC0Reduces F G) (hGH : AC0Reduces G H) : AC0Reduces F H := by
  obtain ⟨d₁, A₁, k₁, C₁, hd₁, hsz₁, hev₁⟩ := hFG
  obtain ⟨d₂, A₂, k₂, C₂, hd₂, hsz₂, hev₂⟩ := hGH
  let A₂' := max 1 A₂
  let d₃ := d₁ * max 1 d₂
  let k₃ := k₁ + d₁ * (k₁ * k₂)
  let A₃ := A₁ * (A₂' * (A₁ + 2) ^ k₂) ^ d₁
  refine ⟨d₃, A₃, k₃, fun n j => (C₁ n j).substOracle C₂, ?_, ?_, ?_⟩
  · intro n j
    have hsub := AC0OracleCircuit.depth_substOracle_le C₂ d₂ (C₁ n j) (fun m _ j' => hd₂ m j')
    exact Nat.le_trans hsub (Nat.mul_le_mul_right _ (hd₁ n j))
  · intro n j
    let M₂ := A₂' * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂
    have hM₂_pos : 1 ≤ M₂ :=
      Nat.mul_pos (Nat.le_max_left 1 A₂) (Nat.pow_pos (by omega))
    have hbound : ∀ m ≤ (C₁ n j).size, ∀ j', (C₂ m j').size ≤ M₂ := by
      intro m hm j'
      have hm_le : m ≤ A₁ * (n + 2) ^ k₁ := Nat.le_trans hm (hsz₁ n j)
      exact Nat.le_trans (hsz₂ m j')
        (Nat.mul_le_mul (Nat.le_max_right 1 A₂) (Nat.pow_le_pow_left (by omega) k₂))
    have hsz := AC0OracleCircuit.size_substOracle_le C₂ M₂ hM₂_pos (C₁ n j) hbound
    have hpow_d : M₂ ^ (C₁ n j).depth ≤ M₂ ^ d₁ :=
      Nat.pow_le_pow_right hM₂_pos (hd₁ n j)
    have hM₂_poly : M₂ ≤ (A₂' * (A₁ + 2) ^ k₂) * (n + 2) ^ (k₁ * k₂) := by
      have h1 : 1 ≤ (n + 2) ^ k₁ := Nat.pow_pos (by omega)
      have hbase : A₁ * (n + 2) ^ k₁ + 2 ≤ (A₁ + 2) * (n + 2) ^ k₁ := by
        rw [Nat.add_mul]
        have : 2 ≤ 2 * (n + 2) ^ k₁ := by omega
        omega
      have hpowk : (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ ≤ (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
        calc (A₁ * (n + 2) ^ k₁ + 2) ^ k₂
            ≤ ((A₁ + 2) * (n + 2) ^ k₁) ^ k₂ := Nat.pow_le_pow_left hbase k₂
          _ = (A₁ + 2) ^ k₂ * ((n + 2) ^ k₁) ^ k₂ := Nat.mul_pow _ _ _
          _ = (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by rw [← Nat.pow_mul]
      calc M₂ = A₂' * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ := rfl
        _ ≤ A₂' * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) := Nat.mul_le_mul_left _ hpowk
        _ = (A₂' * (A₁ + 2) ^ k₂) * (n + 2) ^ (k₁ * k₂) := by ring
    have hM₂_d : M₂ ^ d₁ ≤ (A₂' * (A₁ + 2) ^ k₂) ^ d₁ * (n + 2) ^ (d₁ * (k₁ * k₂)) := by
      calc M₂ ^ d₁
          ≤ ((A₂' * (A₁ + 2) ^ k₂) * (n + 2) ^ (k₁ * k₂)) ^ d₁ :=
            Nat.pow_le_pow_left hM₂_poly d₁
        _ = (A₂' * (A₁ + 2) ^ k₂) ^ d₁ * ((n + 2) ^ (k₁ * k₂)) ^ d₁ := Nat.mul_pow _ _ _
        _ = (A₂' * (A₁ + 2) ^ k₂) ^ d₁ * (n + 2) ^ (d₁ * (k₁ * k₂)) := by
            rw [← Nat.pow_mul, Nat.mul_comm (k₁ * k₂) d₁]
    calc ((C₁ n j).substOracle C₂).size
        ≤ (C₁ n j).size * M₂ ^ (C₁ n j).depth := hsz
      _ ≤ (A₁ * (n + 2) ^ k₁) * M₂ ^ d₁ := Nat.mul_le_mul (hsz₁ n j) hpow_d
      _ ≤ (A₁ * (n + 2) ^ k₁) *
            ((A₂' * (A₁ + 2) ^ k₂) ^ d₁ * (n + 2) ^ (d₁ * (k₁ * k₂))) :=
          Nat.mul_le_mul_left _ hM₂_d
      _ = A₃ * (n + 2) ^ k₃ := by
          dsimp only [A₃, k₃]
          rw [Nat.pow_add]
          ring
  · intro n j x
    rw [AC0OracleCircuit.eval_substOracle C₂ hev₂ x (C₁ n j)]
    exact hev₁ n j x

/-- Reflexivity of `AC0Equiv`. -/
theorem ac0Equiv_refl (F : BoolFnFamily) : AC0Equiv F F :=
  ⟨ac0Reduces_refl F, ac0Reduces_refl F⟩

/-- Symmetry of `AC0Equiv`. -/
theorem ac0Equiv_symm {F G : BoolFnFamily} (h : AC0Equiv F G) : AC0Equiv G F :=
  ⟨h.2, h.1⟩

/-- Transitivity of `AC0Equiv`. -/
theorem ac0Equiv_trans {F G H : BoolFnFamily}
    (h₁ : AC0Equiv F G) (h₂ : AC0Equiv G H) : AC0Equiv F H :=
  ⟨ac0Reduces_trans h₁.1 h₂.1, ac0Reduces_trans h₂.2 h₁.2⟩

/-- Every `AC⁰` family reduces to every oracle family `G` (via `elimEmptyOracle`). -/
theorem inAC0_reduces_to_any {F G : BoolFnFamily} (hF : InAC0 F) : AC0Reduces F G := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := hF
  refine ⟨d, A, k, fun n j => (C n j).elimEmptyOracle, ?_, ?_, ?_⟩
  · intro n j
    exact Nat.le_trans ((C n j).elimEmptyOracle_spec (G := G)).2.1 (hd n j)
  · intro n j
    exact Nat.le_trans ((C n j).elimEmptyOracle_spec (G := G)).2.2.1 (hsz n j)
  · intro n j x
    rw [((C n j).elimEmptyOracle_spec (G := G)).2.2.2 x]
    exact hev n j x

/-- `AC⁰` is downward closed under `AC0Reduces`: if `F ≤_{AC⁰} G` and `G ∈ AC⁰`, then `F ∈ AC⁰`. -/
theorem inAC0_of_ac0Reduces {F G : BoolFnFamily}
    (hFG : AC0Reduces F G) (hG : InAC0 G) : InAC0 F :=
  ac0Reduces_trans hFG hG

/-- Every `AC⁰` family is computable by an explicitly oracle-free circuit family. -/
theorem inAC0_iff_oracleFree (F : BoolFnFamily) :
    InAC0 F ↔
      ∃ (d A k : Nat) (C : (n : Nat) → Fin (F.outLen n) → AC0OracleCircuit emptyOracle n),
        (∀ n j, (C n j).isOracleFree = true) ∧
        (∀ n j, (C n j).depth ≤ d) ∧
        (∀ n j, (C n j).size ≤ A * (n + 2) ^ k) ∧
        (∀ n j x, (C n j).eval x = F.eval n x j) := by
  constructor
  · rintro ⟨d, A, k, C, hd, hsz, hev⟩
    refine ⟨d, A, k, fun n j => (C n j).elimEmptyOracle, ?_, ?_, ?_, ?_⟩
    · intro n j; exact ((C n j).elimEmptyOracle_spec).1
    · intro n j; exact Nat.le_trans ((C n j).elimEmptyOracle_spec).2.1 (hd n j)
    · intro n j; exact Nat.le_trans ((C n j).elimEmptyOracle_spec).2.2.1 (hsz n j)
    · intro n j x; rw [((C n j).elimEmptyOracle_spec).2.2.2 x]; exact hev n j x
  · rintro ⟨d, A, k, C, _, hd, hsz, hev⟩
    exact ⟨d, A, k, C, hd, hsz, hev⟩

/-! ## Section 4: Closure of `≤_{AC⁰}` under `AC⁰` Operations -/

/-- Bitwise negation of a `BoolFnFamily`. -/
def BoolFnFamily.neg (F : BoolFnFamily) : BoolFnFamily where
  outLen := F.outLen
  eval n x j := !(F.eval n x j)

/-- Closure under negation: `F ≤_{AC⁰} G → F.neg ≤_{AC⁰} G`. -/
theorem ac0Reduces_neg {F G : BoolFnFamily} (h : AC0Reduces F G) :
    AC0Reduces F.neg G := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := h
  refine ⟨d, A + 1, k, fun n j => .neg (C n j), ?_, ?_, ?_⟩
  · intro n j; exact hd n j
  · intro n j
    dsimp only [AC0OracleCircuit.size]
    have h1 := hsz n j
    have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro n j x
    simp [BoolFnFamily.neg, hev n j x]

/-- Closure under bounded input projections / wire reindexing: if
`F' n x j = F (m n) (x ∘ π n) (σ n j)` with `m n ≤ B * (n + 2) ^ r`, then
`F ≤_{AC⁰} G → F' ≤_{AC⁰} G`. -/
theorem ac0Reduces_reindex {F G : BoolFnFamily}
    (outLen' : Nat → Nat) (m : Nat → Nat) (B r : Nat)
    (hm : ∀ n, m n ≤ B * (n + 2) ^ r)
    (π : (n : Nat) → Fin (m n) → Fin n)
    (σ : (n : Nat) → Fin (outLen' n) → Fin (F.outLen (m n)))
    (h : AC0Reduces F G) :
    AC0Reduces ⟨outLen', fun n x j => F.eval (m n) (fun i => x (π n i)) (σ n j)⟩ G := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := h
  let C' : (n : Nat) → Fin (outLen' n) → AC0OracleCircuit G n := fun n j =>
    (C (m n) (σ n j)).substWiresList ((List.finRange (m n)).map fun i => .var (π n i))
  refine ⟨d, A * (B + 2) ^ k * (B + 1), k * r + r, C', ?_, ?_, ?_⟩
  · intro n j
    dsimp only [C']
    have hsub := AC0OracleCircuit.depth_substWiresList_le
      ((List.finRange (m n)).map fun i => AC0OracleCircuit.var (G := G) (π n i))
      (C (m n) (σ n j))
    have hmax0 : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange (m n)).map fun i => AC0OracleCircuit.var (G := G) (π n i)) ≤ 0 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rfl
    have h1 := hd (m n) (σ n j)
    omega
  · intro n j
    have hsub := AC0OracleCircuit.size_substWiresList_le
      ((List.finRange (m n)).map fun i => AC0OracleCircuit.var (G := G) (π n i))
      (C (m n) (σ n j))
    have hsum : AC0OracleCircuit.size.listSumSize
        ((List.finRange (m n)).map fun i => AC0OracleCircuit.var (G := G) (π n i)) ≤ m n := by
      have hle := AC0OracleCircuit.listSumSize_le 1
        ((List.finRange (m n)).map fun i => AC0OracleCircuit.var (G := G) (π n i)) (by
          intro c hc
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
          exact Nat.le_refl 1)
      simpa only [List.length_map, List.length_finRange, Nat.mul_one] using hle
    have h1 : 1 ≤ (n + 2) ^ r := Nat.pow_pos (by omega)
    have hmn2 : m n + 2 ≤ (B + 2) * (n + 2) ^ r := by
      have hmn := hm n
      rw [Nat.add_mul]
      omega
    have hmn1 : 1 + m n ≤ (B + 1) * (n + 2) ^ r := by
      have hmn := hm n
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hpowk : (m n + 2) ^ k ≤ (B + 2) ^ k * (n + 2) ^ (k * r) := by
      calc (m n + 2) ^ k
          ≤ ((B + 2) * (n + 2) ^ r) ^ k := Nat.pow_le_pow_left hmn2 k
        _ = (B + 2) ^ k * ((n + 2) ^ r) ^ k := Nat.mul_pow _ _ _
        _ = (B + 2) ^ k * (n + 2) ^ (k * r) := by rw [← Nat.pow_mul, Nat.mul_comm r k]
    calc (C' n j).size
        ≤ (C (m n) (σ n j)).size * (1 + m n) :=
          Nat.le_trans hsub (Nat.mul_le_mul_left _ (by omega))
      _ ≤ (A * (m n + 2) ^ k) * ((B + 1) * (n + 2) ^ r) :=
          Nat.mul_le_mul (hsz (m n) (σ n j)) hmn1
      _ ≤ (A * ((B + 2) ^ k * (n + 2) ^ (k * r))) * ((B + 1) * (n + 2) ^ r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left A hpowk)
      _ = A * (B + 2) ^ k * (B + 1) * (n + 2) ^ (k * r + r) := by
          rw [Nat.pow_add]
          ring
  · intro n j x
    dsimp only [C']
    rw [AC0OracleCircuit.eval_substWiresList _ (by simp) x, hev]
    congr 1
    funext i
    simp

/-- Closure under polynomial fan-in conjunction (`AND` over `t n ≤ B * (n + 2) ^ r` bits of `F`). -/
theorem ac0Reduces_polyAnd {F G : BoolFnFamily} (t : Nat → Nat) (B r : Nat)
    (ht : ∀ n, t n ≤ B * (n + 2) ^ r)
    (idx : (n : Nat) → Fin (t n) → Fin (F.outLen n))
    (h : AC0Reduces F G) :
    AC0Reduces
      (BoolFnFamily.ofPred fun n x =>
        (List.finRange (t n)).all fun q => F.eval n x (idx n q)) G := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := h
  refine ⟨d + 1, 1 + B * A, r + k,
    fun n _ => .bigAnd ((List.finRange (t n)).map fun q => C n (idx n q)), ?_, ?_, ?_⟩
  · intro n _
    dsimp only [AC0OracleCircuit.depth]
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange (t n)).map fun q => C n (idx n q)) ≤ d := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      exact hd n (idx n q)
    omega
  · intro n _
    dsimp only [AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le (A * (n + 2) ^ k)
      ((List.finRange (t n)).map fun q => C n (idx n q)) (by
        intro c hc
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
        exact hsz n (idx n q))
    rw [List.length_map, List.length_finRange] at hsum
    have hmul : t n * (A * (n + 2) ^ k) ≤ B * A * (n + 2) ^ (r + k) := by
      calc t n * (A * (n + 2) ^ k)
          ≤ (B * (n + 2) ^ r) * (A * (n + 2) ^ k) := Nat.mul_le_mul_right _ (ht n)
        _ = B * A * (n + 2) ^ (r + k) := by rw [Nat.pow_add]; ring
    have hpos : 1 ≤ (n + 2) ^ (r + k) := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro n _ x
    rw [AC0OracleCircuit.eval_bigAnd, List.all_map]
    exact list_all_eq_of_forall fun q _ => hev n (idx n q) x

/-- Closure under polynomial fan-in disjunction (`OR` over `t n ≤ B * (n + 2) ^ r` bits of `F`). -/
theorem ac0Reduces_polyOr {F G : BoolFnFamily} (t : Nat → Nat) (B r : Nat)
    (ht : ∀ n, t n ≤ B * (n + 2) ^ r)
    (idx : (n : Nat) → Fin (t n) → Fin (F.outLen n))
    (h : AC0Reduces F G) :
    AC0Reduces
      (BoolFnFamily.ofPred fun n x =>
        (List.finRange (t n)).any fun q => F.eval n x (idx n q)) G := by
  obtain ⟨d, A, k, C, hd, hsz, hev⟩ := h
  refine ⟨d + 1, 1 + B * A, r + k,
    fun n _ => .bigOr ((List.finRange (t n)).map fun q => C n (idx n q)), ?_, ?_, ?_⟩
  · intro n _
    dsimp only [AC0OracleCircuit.depth]
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        ((List.finRange (t n)).map fun q => C n (idx n q)) ≤ d := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
      exact hd n (idx n q)
    omega
  · intro n _
    dsimp only [AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le (A * (n + 2) ^ k)
      ((List.finRange (t n)).map fun q => C n (idx n q)) (by
        intro c hc
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hc
        exact hsz n (idx n q))
    rw [List.length_map, List.length_finRange] at hsum
    have hmul : t n * (A * (n + 2) ^ k) ≤ B * A * (n + 2) ^ (r + k) := by
      calc t n * (A * (n + 2) ^ k)
          ≤ (B * (n + 2) ^ r) * (A * (n + 2) ^ k) := Nat.mul_le_mul_right _ (ht n)
        _ = B * A * (n + 2) ^ (r + k) := by rw [Nat.pow_add]; ring
    have hpos : 1 ≤ (n + 2) ^ (r + k) := Nat.pow_pos (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · intro n _ x
    rw [AC0OracleCircuit.eval_bigOr, List.any_map]
    exact list_any_eq_of_forall fun q _ => hev n (idx n q) x

/-! ## Section 5: Carry-Lookahead Binary Addition (`ADD_2 ∈ AC⁰`) -/

/-- Exact Boolean carry into bit position `k` when adding two `w`-bit vectors `a` and `b`
via generate (`a_i ∧ b_i`) and propagate (`a_i ∨ b_i`) lookahead:
`carryLookaheadBit a b k = ⋁_{i < k} (a_i ∧ b_i ∧ ⋀_{i < j < k} (a_j ∨ b_j))`. -/
def carryLookaheadBit {w : Nat} (a b : Fin w → Bool) (k : Nat) : Bool :=
  (List.range k).any fun i =>
    if hi : i < w then
      a ⟨i, hi⟩ && b ⟨i, hi⟩ &&
        ((List.range (k - (i + 1))).all fun t =>
          if hj : i + 1 + t < w then a ⟨i + 1 + t, hj⟩ || b ⟨i + 1 + t, hj⟩ else false)
    else false

/-- Base case: carry into bit `0` is `false`. -/
theorem carryLookaheadBit_zero {w : Nat} (a b : Fin w → Bool) :
    carryLookaheadBit a b 0 = false := rfl

/-- Step recurrence for carry-lookahead: for `k < w`,
`c_{k+1} = (a_k ∧ b_k) ∨ ((a_k ∨ b_k) ∧ c_k)`. -/
theorem carryLookaheadBit_succ {w : Nat} (a b : Fin w → Bool) {k : Nat} (hk : k < w) :
    carryLookaheadBit a b (k + 1) =
      ((a ⟨k, hk⟩ && b ⟨k, hk⟩) || ((a ⟨k, hk⟩ || b ⟨k, hk⟩) && carryLookaheadBit a b k)) := by
  unfold carryLookaheadBit
  rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have hlast :
      (if hi : k < w then
        a ⟨k, hi⟩ && b ⟨k, hi⟩ &&
          ((List.range (k + 1 - (k + 1))).all fun t =>
            if hj : k + 1 + t < w then a ⟨k + 1 + t, hj⟩ || b ⟨k + 1 + t, hj⟩ else false)
      else false) = (a ⟨k, hk⟩ && b ⟨k, hk⟩) := by
    simp [hk]
  rw [hlast, Bool.or_comm]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hik, hterm⟩
    have hiw : i < w := Nat.lt_trans hik hk
    simp only [hiw, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hterm
    have hpk := hterm.2 (k - (i + 1)) (by omega)
    have hidx : i + 1 + (k - (i + 1)) = k := by omega
    simp only [hidx, hk, ↓reduceDIte] at hpk
    refine ⟨hpk, i, hik, ?_⟩
    simp only [hiw, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    exact ⟨hterm.1, fun t ht => hterm.2 t (by omega)⟩
  · rintro ⟨hpk, i, hik, hterm⟩
    have hiw : i < w := Nat.lt_trans hik hk
    simp only [hiw, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hterm
    refine ⟨i, hik, ?_⟩
    simp only [hiw, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨hterm.1, fun t ht => ?_⟩
    by_cases htk : t < k - (i + 1)
    · exact hterm.2 t htk
    · have hteq : t = k - (i + 1) := by omega
      subst hteq
      have hidx : i + 1 + (k - (i + 1)) = k := by omega
      simp only [hidx, hk, ↓reduceDIte]
      exact hpk

/-- Prefix-sum arithmetic invariant of carry-lookahead addition for all `k ≤ w`. -/
theorem carryLookahead_prefix_sum {w : Nat} (a b : Fin w → Bool) :
    ∀ k (hk : k ≤ w),
      (∑ i : Fin k,
          if xor (xor (a ⟨i.val, by omega⟩) (b ⟨i.val, by omega⟩))
              (carryLookaheadBit a b i.val)
          then 2 ^ i.val else 0) +
        (if carryLookaheadBit a b k then 2 ^ k else 0) =
      (∑ i : Fin k, if a ⟨i.val, by omega⟩ then 2 ^ i.val else 0) +
      (∑ i : Fin k, if b ⟨i.val, by omega⟩ then 2 ^ i.val else 0)
  | 0, _ => by simp [carryLookaheadBit_zero]
  | k + 1, hk => by
      have ih := carryLookahead_prefix_sum a b k (Nat.le_of_lt hk)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [carryLookaheadBit_succ a b (by omega : k < w)]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      cases hc : carryLookaheadBit a b k <;> rw [hc] at ih <;>
        cases ha : a ⟨k, by omega⟩ <;> cases hb : b ⟨k, by omega⟩ <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_and, Bool.true_and, Bool.false_or, Bool.true_or,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ih ⊢ <;>
        omega

/-- Exact full-word correctness of carry-lookahead addition: bit `j` of `a + b` equals
`a_j ⊕ b_j ⊕ c_j` for `j < w` and `c_w` for `j = w`. -/
theorem carryLookahead_sum_testBit {w : Nat} (a b : Fin w → Bool) (j : Fin (w + 1)) :
    (bitsToNat a + bitsToNat b).testBit j.val =
      if hj : j.val < w then
        xor (xor (a ⟨j.val, hj⟩) (b ⟨j.val, hj⟩)) (carryLookaheadBit a b j.val)
      else carryLookaheadBit a b w := by
  let s : Fin (w + 1) → Bool := fun i =>
    if hi : i.val < w then
      xor (xor (a ⟨i.val, hi⟩) (b ⟨i.val, hi⟩)) (carryLookaheadBit a b i.val)
    else carryLookaheadBit a b w
  have hs_val : bitsToNat s = bitsToNat a + bitsToNat b := by
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, s, Fin.isLt, ↓reduceDIte, Nat.lt_irrefl]
    exact carryLookahead_prefix_sum a b w (Nat.le_refl w)
  rw [← hs_val, testBit_bitsToNat]
  simp only [j.isLt, ↓reduceDIte, s]

/-- Builds the carry-lookahead circuit for carry bit `k` from two `w`-bit subcircuit lists
`as` and `bs` (`depth ≤ maxDepth + 3`, `size ≤ O(w² · maxSize)`). -/
def carryLookaheadCircuit {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) (k : Nat) : AC0OracleCircuit G n :=
  .bigOr ((List.range k).map fun i =>
    let ai := as.getD i (.const false)
    let bi := bs.getD i (.const false)
    let props := (List.range (k - (i + 1))).map fun t =>
      .bigOr [as.getD (i + 1 + t) (.const false), bs.getD (i + 1 + t) (.const false)]
    .bigAnd (ai :: bi :: props))

/-- Builds the 3-input Boolean parity `a ⊕ b ⊕ c` as a depth-2 DNF of 4 minterms over `a, b, c`. -/
def xor3Circuit {G : BoolFnFamily} {n : Nat}
    (a b c : AC0OracleCircuit G n) : AC0OracleCircuit G n :=
  .bigOr
    [ .bigAnd [a, .neg b, .neg c],
      .bigAnd [.neg a, b, .neg c],
      .bigAnd [.neg a, .neg b, c],
      .bigAnd [a, b, c] ]

/-- Evaluation of `xor3Circuit a b c` equals `xor (xor (a.eval x) (b.eval x)) (c.eval x)`. -/
theorem eval_xor3Circuit {G : BoolFnFamily} {n : Nat}
    (a b c : AC0OracleCircuit G n) (x : Fin n → Bool) :
    (xor3Circuit a b c).eval x = xor (xor (a.eval x) (b.eval x)) (c.eval x) := by
  unfold xor3Circuit
  simp only [AC0OracleCircuit.eval_bigOr, List.any_cons, List.any_nil, Bool.or_false,
    AC0OracleCircuit.eval_bigAnd, List.all_cons, List.all_nil, Bool.and_true,
    AC0OracleCircuit.eval_neg]
  cases a.eval x <;> cases b.eval x <;> cases c.eval x <;> rfl

/-- Depth bound for `xor3Circuit`: adds at most `2` to the max depth of `a, b, c`. -/
theorem depth_xor3Circuit_le {G : BoolFnFamily} {n : Nat}
    {a b c : AC0OracleCircuit G n} {D : Nat}
    (ha : a.depth ≤ D) (hb : b.depth ≤ D) (hc : c.depth ≤ D) :
    (xor3Circuit a b c).depth ≤ D + 2 := by
  dsimp only [xor3Circuit, AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]
  omega

/-- Size bound for `xor3Circuit`. -/
theorem size_xor3Circuit_le {G : BoolFnFamily} {n : Nat}
    (a b c : AC0OracleCircuit G n) :
    (xor3Circuit a b c).size ≤ 4 * (a.size + b.size + c.size) + 11 := by
  dsimp only [xor3Circuit, AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]
  omega

/-- Reusable carry-lookahead adder circuit for bit `j` (`0 ≤ j ≤ w`) of the sum of two `w`-bit
subcircuit lists `as` and `bs`. -/
def add2SubcircuitBit {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) (w j : Nat) : AC0OracleCircuit G n :=
  if j < w then
    xor3Circuit (as.getD j (.const false)) (bs.getD j (.const false))
      (carryLookaheadCircuit as bs j)
  else
    carryLookaheadCircuit as bs w

/-- Evaluation correctness of `carryLookaheadCircuit` on `w`-bit subcircuit lists. -/
theorem eval_carryLookaheadCircuit {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) {w : Nat}
    (ha : as.length = w) (hb : bs.length = w) (k : Nat) (hk : k ≤ w) (x : Fin n → Bool) :
    (carryLookaheadCircuit as bs k).eval x =
      carryLookaheadBit
        (fun i : Fin w => (as[i.val]'(by omega)).eval x)
        (fun i : Fin w => (bs[i.val]'(by omega)).eval x) k := by
  unfold carryLookaheadCircuit carryLookaheadBit
  rw [AC0OracleCircuit.eval_bigOr, List.any_map]
  refine list_any_eq_of_forall fun i hi => ?_
  have hik : i < k := List.mem_range.mp hi
  have hiw : i < w := Nat.lt_of_lt_of_le hik hk
  have hai : as.getD i (.const false) = as[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, ha, hiw]
  have hbi : bs.getD i (.const false) = bs[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hb, hiw]
  simp only [Function.comp_def, AC0OracleCircuit.eval_bigAnd, List.all_cons, hai, hbi, hiw,
    ↓reduceDIte, List.all_map, Bool.and_assoc]
  congr 2
  refine list_all_eq_of_forall fun t ht => ?_
  have htk : t < k - (i + 1) := List.mem_range.mp ht
  have hjw : i + 1 + t < w := by omega
  have haj : as.getD (i + 1 + t) (.const false) = as[i + 1 + t]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, ha, hjw]
  have hbj : bs.getD (i + 1 + t) (.const false) = bs[i + 1 + t]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hb, hjw]
  rw [AC0OracleCircuit.eval_bigOr]
  simp only [List.any_cons, List.any_nil, Bool.or_false, haj, hbj, hjw, ↓reduceDIte]

/-- Depth bound for `carryLookaheadCircuit`: adds at most `3` to the max input depth `D`. -/
theorem depth_carryLookaheadCircuit_le {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) (k D : Nat)
    (ha : ∀ c ∈ as, c.depth ≤ D) (hb : ∀ c ∈ bs, c.depth ≤ D) :
    (carryLookaheadCircuit as bs k).depth ≤ D + 3 := by
  have hgetA : ∀ idx, (as.getD idx (.const false)).depth ≤ D := fun idx => by
    by_cases h : idx < as.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact ha _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.depth]
      exact Nat.zero_le D
  have hgetB : ∀ idx, (bs.getD idx (.const false)).depth ≤ D := fun idx => by
    by_cases h : idx < bs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hb _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.depth]
      exact Nat.zero_le D
  dsimp only [carryLookaheadCircuit, AC0OracleCircuit.depth]
  have houter : AC0OracleCircuit.depth.listMaxDepth ((List.range k).map fun i =>
      AC0OracleCircuit.bigAnd (as.getD i (.const false) :: bs.getD i (.const false) ::
        ((List.range (k - (i + 1))).map fun t =>
          AC0OracleCircuit.bigOr
            [as.getD (i + 1 + t) (.const false), bs.getD (i + 1 + t) (.const false)]))) ≤ D + 2 := by
    apply AC0OracleCircuit.listMaxDepth_le
    intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]
    have hprops : AC0OracleCircuit.depth.listMaxDepth ((List.range (k - (i + 1))).map fun t =>
        AC0OracleCircuit.bigOr
          [as.getD (i + 1 + t) (.const false), bs.getD (i + 1 + t) (.const false)]) ≤ D + 1 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro p hp
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
      dsimp only [AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]
      have h1 := hgetA (i + 1 + t)
      have h2 := hgetB (i + 1 + t)
      omega
    have h1 := hgetA i
    have h2 := hgetB i
    omega
  omega

/-- Size bound for `carryLookaheadCircuit`: at most `1 + k * (1 + (k + 1) * (2 * M + 1))`
when every input circuit has size `≤ M` (with `1 ≤ M`). -/
theorem size_carryLookaheadCircuit_le {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) (k M : Nat) (hM : 1 ≤ M)
    (ha : ∀ c ∈ as, c.size ≤ M) (hb : ∀ c ∈ bs, c.size ≤ M) :
    (carryLookaheadCircuit as bs k).size ≤ 1 + k * (1 + (k + 1) * (2 * M + 1)) := by
  have hgetA : ∀ idx, (as.getD idx (.const false)).size ≤ M := fun idx => by
    by_cases h : idx < as.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact ha _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.size]
      exact hM
  have hgetB : ∀ idx, (bs.getD idx (.const false)).size ≤ M := fun idx => by
    by_cases h : idx < bs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hb _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.size]
      exact hM
  dsimp only [carryLookaheadCircuit, AC0OracleCircuit.size]
  have houter := AC0OracleCircuit.listSumSize_le (1 + (k + 1) * (2 * M + 1))
    ((List.range k).map fun i =>
      AC0OracleCircuit.bigAnd (as.getD i (.const false) :: bs.getD i (.const false) ::
        ((List.range (k - (i + 1))).map fun t =>
          AC0OracleCircuit.bigOr
            [as.getD (i + 1 + t) (.const false), bs.getD (i + 1 + t) (.const false)]))) (by
      intro c hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]
      have hprops := AC0OracleCircuit.listSumSize_le (2 * M + 1)
        ((List.range (k - (i + 1))).map fun t =>
          AC0OracleCircuit.bigOr
            [as.getD (i + 1 + t) (.const false), bs.getD (i + 1 + t) (.const false)]) (by
          intro p hp
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
          dsimp only [AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]
          have h1 := hgetA (i + 1 + t)
          have h2 := hgetB (i + 1 + t)
          omega)
      rw [List.length_map, List.length_range] at hprops
      have hksub : k - (i + 1) ≤ k := Nat.sub_le k (i + 1)
      have hmul : (k - (i + 1)) * (2 * M + 1) ≤ k * (2 * M + 1) :=
        Nat.mul_le_mul_right _ hksub
      have h1 := hgetA i
      have h2 := hgetB i
      rw [Nat.add_mul, Nat.one_mul]
      omega)
  rw [List.length_map, List.length_range] at houter
  omega

/-- Full specification (evaluation, depth `≤ D + 5`, size `≤ O(w² · M)`) of the reusable
carry-lookahead binary adder `add2SubcircuitBit`. -/
theorem add2SubcircuitBit_spec {G : BoolFnFamily} {n : Nat}
    (as bs : List (AC0OracleCircuit G n)) {w D M : Nat} (hM : 1 ≤ M)
    (ha_len : as.length = w) (hb_len : bs.length = w)
    (ha_d : ∀ c ∈ as, c.depth ≤ D) (hb_d : ∀ c ∈ bs, c.depth ≤ D)
    (ha_s : ∀ c ∈ as, c.size ≤ M) (hb_s : ∀ c ∈ bs, c.size ≤ M)
    (j : Fin (w + 1)) :
    (add2SubcircuitBit as bs w j.val).depth ≤ D + 5 ∧
    (add2SubcircuitBit as bs w j.val).size ≤ 4 * (1 + w * (1 + (w + 1) * (2 * M + 1))) + 8 * M + 11 ∧
    ∀ x : Fin n → Bool,
      (add2SubcircuitBit as bs w j.val).eval x =
        (bitsToNat (fun i : Fin w => (as[i.val]'(by omega)).eval x) +
         bitsToNat (fun i : Fin w => (bs[i.val]'(by omega)).eval x)).testBit j.val := by
  have hgetA_d : ∀ idx, (as.getD idx (.const false)).depth ≤ D := fun idx => by
    by_cases h : idx < as.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact ha_d _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.depth]
      exact Nat.zero_le D
  have hgetB_d : ∀ idx, (bs.getD idx (.const false)).depth ≤ D := fun idx => by
    by_cases h : idx < bs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hb_d _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.depth]
      exact Nat.zero_le D
  have hgetA_s : ∀ idx, (as.getD idx (.const false)).size ≤ M := fun idx => by
    by_cases h : idx < as.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact ha_s _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.size]
      exact hM
  have hgetB_s : ∀ idx, (bs.getD idx (.const false)).size ≤ M := fun idx => by
    by_cases h : idx < bs.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact hb_s _ (List.getElem_mem h)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h),
        Option.getD_none, AC0OracleCircuit.size]
      exact hM
  unfold add2SubcircuitBit
  split_ifs with hj
  · refine ⟨?_, ?_, ?_⟩
    · have hc := depth_carryLookaheadCircuit_le as bs j.val D ha_d hb_d
      exact depth_xor3Circuit_le (Nat.le_trans (hgetA_d j.val) (by omega))
        (Nat.le_trans (hgetB_d j.val) (by omega)) hc
    · have hc := size_carryLookaheadCircuit_le as bs j.val M hM ha_s hb_s
      have hmul : j.val * (1 + (j.val + 1) * (2 * M + 1)) ≤ w * (1 + (w + 1) * (2 * M + 1)) :=
        Nat.mul_le_mul (Nat.le_of_lt hj)
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) 1)
      have hx := size_xor3Circuit_le (as.getD j.val (.const false)) (bs.getD j.val (.const false))
        (carryLookaheadCircuit as bs j.val)
      have ha1 := hgetA_s j.val
      have hb1 := hgetB_s j.val
      omega
    · intro x
      rw [eval_xor3Circuit, eval_carryLookaheadCircuit as bs ha_len hb_len j.val (Nat.le_of_lt hj) x,
        carryLookahead_sum_testBit]
      have hai : as.getD j.val (.const false) = as[j.val]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, ha_len, hj]
      have hbi : bs.getD j.val (.const false) = bs[j.val]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hb_len, hj]
      rw [hai, hbi]
      simp [hj]
  · refine ⟨?_, ?_, ?_⟩
    · have hc := depth_carryLookaheadCircuit_le as bs w D ha_d hb_d
      omega
    · have hc := size_carryLookaheadCircuit_le as bs w M hM ha_s hb_s
      omega
    · intro x
      rw [eval_carryLookaheadCircuit as bs ha_len hb_len w (Nat.le_refl w) x,
        carryLookahead_sum_testBit]
      simp [hj]

/-- **Chandra–Stockmeyer–Vishkin (1984, §2): Carry-Lookahead Binary Addition `ADD_2 ∈ AC⁰`.**
The `(n / 2 + 1)`-bit binary sum of two `n / 2`-bit integers is computed by an explicit
oracle-free constant-depth (`≤ 5`), quadratic-size (`O(n²)`) unbounded-fan-in `AC⁰` circuit. -/
theorem csv84_binary_addition_in_ac0 : InAC0 add2Family := by
  let mkCirc : (n : Nat) → Fin (add2Family.outLen n) → AC0OracleCircuit emptyOracle n :=
    fun n j =>
      let w := n / 2
      let as : List (AC0OracleCircuit emptyOracle n) :=
        (List.finRange w).map fun i => .var ⟨i.val, by omega⟩
      let bs : List (AC0OracleCircuit emptyOracle n) :=
        (List.finRange w).map fun i => .var ⟨w + i.val, by omega⟩
      add2SubcircuitBit as bs w j.val
  refine ⟨5, 32, 2, mkCirc, ?_, ?_, ?_⟩
  · intro n j
    dsimp only [mkCirc]
    have hspec := add2SubcircuitBit_spec (G := emptyOracle) (n := n)
      ((List.finRange (n / 2)).map fun i => AC0OracleCircuit.var ⟨i.val, by omega⟩)
      ((List.finRange (n / 2)).map fun i => AC0OracleCircuit.var ⟨n / 2 + i.val, by omega⟩)
      (w := n / 2) (D := 0) (M := 1) (Nat.le_refl 1) (by simp) (by simp)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      j
    exact hspec.1
  · intro n j
    dsimp only [mkCirc]
    have hspec := add2SubcircuitBit_spec (G := emptyOracle) (n := n)
      ((List.finRange (n / 2)).map fun i => AC0OracleCircuit.var ⟨i.val, by omega⟩)
      ((List.finRange (n / 2)).map fun i => AC0OracleCircuit.var ⟨n / 2 + i.val, by omega⟩)
      (w := n / 2) (D := 0) (M := 1) (Nat.le_refl 1) (by simp) (by simp)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      j
    have hw : n / 2 ≤ n := Nat.div_le_self n 2
    have hq : 4 * (1 + n / 2 * (1 + (n / 2 + 1) * (2 * 1 + 1))) + 8 * 1 + 11 ≤
        32 * (n + 2) ^ 2 := by
      have hsq : n / 2 * (n / 2) ≤ n * n := Nat.mul_le_mul hw hw
      nlinarith
    exact Nat.le_trans hspec.2.1 hq
  · intro n j x
    dsimp only [mkCirc]
    have hspec := add2SubcircuitBit_spec (G := emptyOracle) (n := n)
      ((List.finRange (n / 2)).map fun i => AC0OracleCircuit.var ⟨i.val, by omega⟩)
      ((List.finRange (n / 2)).map fun i => AC0OracleCircuit.var ⟨n / 2 + i.val, by omega⟩)
      (w := n / 2) (D := 0) (M := 1) (Nat.le_refl 1) (by simp) (by simp)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      (fun c hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      j
    rw [hspec.2.2 x]
    simp [add2Family]

/-! ## Section 6: `PARITY ≡_{AC⁰} MOD_2` and `PARITY, MOD_p ≤_{AC⁰} MAJ` -/

/-- `PARITY ≡_{AC⁰} MOD_2`: since `hammingWeight x % 2 = 1 ↔ ¬ (hammingWeight x % 2 = 0)`,
a single negation gate reduces each to the other in depth `1` and size `n + 2`. -/
theorem csv84_parity_equiv_mod2 : AC0Equiv parityFamily (modPFamily 2) := by
  constructor
  · refine ⟨1, 2, 1,
      fun n _ => .neg (.oracle 0 ((List.finRange n).map .var)), ?_, ?_, ?_⟩
    · intro n _
      dsimp only [AC0OracleCircuit.depth]
      have h0 : AC0OracleCircuit.depth.listMaxDepth
          ((List.finRange n).map (AC0OracleCircuit.var (G := modPFamily 2))) ≤ 0 := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
      omega
    · intro n _
      dsimp only [AC0OracleCircuit.size]
      have hsum := AC0OracleCircuit.listSumSize_le 1
        ((List.finRange n).map (AC0OracleCircuit.var (G := modPFamily 2))) (by
          intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      simp only [List.length_map, List.length_finRange, Nat.mul_one] at hsum
      rw [Nat.pow_one]
      omega
    · intro n _ x
      rw [AC0OracleCircuit.eval_neg, AC0OracleCircuit.eval_oracle]
      have hcongr :
          (modPFamily 2).bit ((List.finRange n).map (AC0OracleCircuit.var (G := modPFamily 2))).length 0
            (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := modPFamily 2)))[i.val]).eval x) =
          (modPFamily 2).bit n 0 x := by
        apply BoolFnFamily.bit_congr (modPFamily 2) (by simp) 0
        intro i h1 h2; simp
      rw [hcongr]
      have h1 : (modPFamily 2).bit n 0 x = decide (hammingWeight x % 2 = 0) := rfl
      rw [h1]
      change (!decide (hammingWeight x % 2 = 0)) = decide (hammingWeight x % 2 = 1)
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
  · refine ⟨1, 2, 1,
      fun n _ => .neg (.oracle 0 ((List.finRange n).map .var)), ?_, ?_, ?_⟩
    · intro n _
      dsimp only [AC0OracleCircuit.depth]
      have h0 : AC0OracleCircuit.depth.listMaxDepth
          ((List.finRange n).map (AC0OracleCircuit.var (G := parityFamily))) ≤ 0 := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl
      omega
    · intro n _
      dsimp only [AC0OracleCircuit.size]
      have hsum := AC0OracleCircuit.listSumSize_le 1
        ((List.finRange n).map (AC0OracleCircuit.var (G := parityFamily))) (by
          intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; exact Nat.le_refl 1)
      simp only [List.length_map, List.length_finRange, Nat.mul_one] at hsum
      rw [Nat.pow_one]
      omega
    · intro n _ x
      rw [AC0OracleCircuit.eval_neg, AC0OracleCircuit.eval_oracle]
      have hcongr :
          parityFamily.bit ((List.finRange n).map (AC0OracleCircuit.var (G := parityFamily))).length 0
            (fun i => (((List.finRange n).map (AC0OracleCircuit.var (G := parityFamily)))[i.val]).eval x) =
          parityFamily.bit n 0 x := by
        apply BoolFnFamily.bit_congr parityFamily (by simp) 0
        intro i h1 h2; simp
      rw [hcongr]
      have h1 : parityFamily.bit n 0 x = decide (hammingWeight x % 2 = 1) := rfl
      rw [h1]
      change (!decide (hammingWeight x % 2 = 1)) = decide (hammingWeight x % 2 = 0)
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega

/-- Threshold circuit `TH_k^n` built from a single `MAJ_{2n}` oracle gate by padding the `n` input
variables with `n - k` copies of `true` and `k` copies of `false` (for `k ≤ n`), or `.const false`
(for `k > n`). -/
def threshFromMajCircuit (n k : Nat) : AC0OracleCircuit majFamily n :=
  if k ≤ n then
    .oracle 0
      (((List.finRange n).map .var) ++
        List.replicate (n - k) (.const true) ++
        List.replicate k (.const false))
  else
    .const false

/-- Exact evaluation, depth (`≤ 1`), and size (`≤ 2 * n + 1`) of `threshFromMajCircuit n k`. -/
theorem threshFromMajCircuit_spec (n k : Nat) :
    (threshFromMajCircuit n k).depth ≤ 1 ∧
    (threshFromMajCircuit n k).size ≤ 2 * n + 1 ∧
    ∀ x : Fin n → Bool, (threshFromMajCircuit n k).eval x = decide (k ≤ hammingWeight x) := by
  unfold threshFromMajCircuit
  split_ifs with hk
  · let ws : List (AC0OracleCircuit majFamily n) :=
      ((List.finRange n).map .var) ++
        List.replicate (n - k) (.const true) ++
        List.replicate k (.const false)
    have hws_len : ws.length = 2 * n := by
      simp only [ws, List.length_append, List.length_map, List.length_finRange,
        List.length_replicate]
      omega
    refine ⟨?_, ?_, ?_⟩
    · change (AC0OracleCircuit.oracle 0 ws).depth ≤ 1
      dsimp only [AC0OracleCircuit.depth]
      have h0 : AC0OracleCircuit.depth.listMaxDepth ws ≤ 0 := by
        apply AC0OracleCircuit.listMaxDepth_le
        intro c hc
        simp only [ws, List.mem_append, List.mem_map, List.mem_replicate] at hc
        rcases hc with (⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rfl
      omega
    · change (AC0OracleCircuit.oracle 0 ws).size ≤ 2 * n + 1
      dsimp only [AC0OracleCircuit.size]
      have hsum := AC0OracleCircuit.listSumSize_le 1 ws (by
        intro c hc
        simp only [ws, List.mem_append, List.mem_map, List.mem_replicate] at hc
        rcases hc with (⟨_, _, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> exact Nat.le_refl 1)
      rw [hws_len, Nat.mul_one] at hsum
      omega
    · intro x
      change (AC0OracleCircuit.oracle 0 ws).eval x = decide (k ≤ hammingWeight x)
      rw [AC0OracleCircuit.eval_oracle]
      have hbit : majFamily.bit ws.length 0 (fun i => (ws[i.val]).eval x) =
          decide (ws.length ≤ 2 * hammingWeight (fun i : Fin ws.length => (ws[i.val]).eval x)) :=
        rfl
      rw [hbit]
      have hmap : ws.map (fun c => c.eval x) =
          (List.finRange n).map x ++ List.replicate (n - k) true ++ List.replicate k false := by
        simp [ws, List.map_append, List.map_replicate, Function.comp_def]
      have hwt : hammingWeight (fun i : Fin ws.length => (ws[i.val]).eval x) =
          hammingWeight x + (n - k) := by
        rw [hammingWeight_map_list ws (fun c => c.eval x), hmap, List.countP_append,
          List.countP_append, countP_map_finRange]
        have ht_cnt : (List.replicate (n - k) true).countP id = n - k := by
          rw [List.countP_replicate]
          simp
        have hf_cnt : (List.replicate k false).countP id = 0 := by
          rw [List.countP_replicate]
          simp
        rw [ht_cnt, hf_cnt, Nat.add_zero]
      rw [hwt, hws_len]
      exact decide_eq_decide.mpr (by omega)
  · refine ⟨Nat.zero_le 1, by dsimp only [AC0OracleCircuit.size]; omega, fun x => ?_⟩
    have hle := hammingWeight_le x
    rw [AC0OracleCircuit.eval_const]
    exact (decide_eq_false (by omega)).symm

/-- Any symmetric predicate `S n : Nat → Bool` depending only on `hammingWeight x` reduces to
`MAJ` in depth `≤ 3` and size `O(n²)` via `⋁_{k ≤ n, S n k} (TH_k ∧ ¬TH_{k+1})`. -/
theorem csv84_symmetric_reduces_to_maj (S : Nat → Nat → Bool) :
    AC0Reduces (BoolFnFamily.ofPred fun n x => S n (hammingWeight x)) majFamily := by
  let mkCirc : (n : Nat) → Fin 1 → AC0OracleCircuit majFamily n := fun n _ =>
    .bigOr (((List.range (n + 1)).filter fun k => S n k).map fun k =>
      .bigAnd [threshFromMajCircuit n k, .neg (threshFromMajCircuit n (k + 1))])
  refine ⟨3, 8, 2, mkCirc, ?_, ?_, ?_⟩
  · intro n _
    dsimp only [mkCirc, AC0OracleCircuit.depth]
    have hmax : AC0OracleCircuit.depth.listMaxDepth
        (((List.range (n + 1)).filter fun k => S n k).map fun k =>
          AC0OracleCircuit.bigAnd
            [threshFromMajCircuit n k, .neg (threshFromMajCircuit n (k + 1))]) ≤ 2 := by
      apply AC0OracleCircuit.listMaxDepth_le
      intro c hc
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0OracleCircuit.depth, AC0OracleCircuit.depth.listMaxDepth]
      have h1 := (threshFromMajCircuit_spec n k).1
      have h2 := (threshFromMajCircuit_spec n (k + 1)).1
      omega
    omega
  · intro n _
    dsimp only [mkCirc, AC0OracleCircuit.size]
    have hsum := AC0OracleCircuit.listSumSize_le (4 * n + 4)
      (((List.range (n + 1)).filter fun k => S n k).map fun k =>
        AC0OracleCircuit.bigAnd
          [threshFromMajCircuit n k, .neg (threshFromMajCircuit n (k + 1))]) (by
        intro c hc
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [AC0OracleCircuit.size, AC0OracleCircuit.size.listSumSize]
        have h1 := (threshFromMajCircuit_spec n k).2.1
        have h2 := (threshFromMajCircuit_spec n (k + 1)).2.1
        omega)
    have hlen : (((List.range (n + 1)).filter fun k => S n k).map fun k =>
        AC0OracleCircuit.bigAnd
          [threshFromMajCircuit n k, .neg (threshFromMajCircuit n (k + 1))]).length ≤ n + 1 := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have hmul : (((List.range (n + 1)).filter fun k => S n k).map fun k =>
        AC0OracleCircuit.bigAnd
          [threshFromMajCircuit n k, .neg (threshFromMajCircuit n (k + 1))]).length * (4 * n + 4) ≤
        (n + 1) * (4 * n + 4) := Nat.mul_le_mul_right _ hlen
    have hq : 1 + (n + 1) * (4 * n + 4) ≤ 8 * (n + 2) ^ 2 := by nlinarith
    omega
  · intro n _ x
    dsimp only [mkCirc]
    rw [AC0OracleCircuit.eval_bigOr, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_def,
      AC0OracleCircuit.eval_bigAnd, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      AC0OracleCircuit.eval_neg, Bool.not_eq_true', (threshFromMajCircuit_spec n _).2.2 x,
      decide_eq_true_eq, decide_eq_false_iff_not, BoolFnFamily.ofPred]
    constructor
    · rintro ⟨k, ⟨_, hSk⟩, ⟨hge, hlt⟩⟩
      have heq : hammingWeight x = k := by omega
      rwa [heq]
    · intro hSx
      have hwle := hammingWeight_le x
      exact ⟨hammingWeight x, ⟨by omega, hSx⟩, ⟨Nat.le_refl _, by omega⟩⟩

/-- **Chandra–Stockmeyer–Vishkin (1984, §2): `PARITY ≤_{AC⁰} MAJ` and `PARITY ≡_{AC⁰} MOD_2`.** -/
theorem csv84_parity_reduces_to_maj :
    AC0Reduces parityFamily majFamily ∧ AC0Equiv parityFamily (modPFamily 2) :=
  ⟨csv84_symmetric_reduces_to_maj (fun _ w => decide (w % 2 = 1)), csv84_parity_equiv_mod2⟩

/-- Every fixed modular counting function `MOD_p` reduces in constant depth (`≤ 3`, `O(n²)` size)
to `MAJ`. -/
theorem csv84_modP_reduces_to_maj (p : Nat) :
    AC0Reduces (modPFamily p) majFamily :=
  csv84_symmetric_reduces_to_maj (fun _ w => decide (w % p = 0))

end PNP.CSV84AC0ReducibilityCore
