/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HL25ProbablyUniformPRGCore
import PNP.DeterministicQueryLiftingCore

/-!
# Hoza–Lv (2025) Small-Bias Circuit & Counterexample Base (`Prop 2.6`, `Props 6.1–6.3`)

Additive small-bias counterexample, circuit basis (`B₂`/`U₂`), and query/circuit lifting
infrastructure for William M. Hoza and Zelin Lv, *Fooling Near-Maximal Decision Trees*,
APPROX/RANDOM 2025 (`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2025.35`), ECCC Report
`TR25-003` Rev #1 (`https://eccc.weizmann.ac.il/report/2025/003/`):

1. **Shared Bitstring, Product-Expectation, & Boolean Indicator Utilities (`Section 1`):**
   - `equivBits`, `list_all_congr`, `expect_prodDist`, `boolIndQ`, `card_bool_fun`,
     `boolSign_foldl_xor`, `card_prefixFilter`, `foldl_xor_eq_chi`.
2. **`B₂`/`U₂` Boolean Circuits & Parity Upper Bounds (`Proposition 2.6` / `Rev #1 Prop 2.8`,
   `Section 2`):**
   - `BooleanCircuit`, `IsXorGate`, `IsU2Circuit`, `BooleanCircuit.{evalAt, evalWire, eval}`,
     `prefixParityBool`, and `proposition2_6_parity_u2_circuit` (`3 * m - 3` in `U₂`, `m - 1`
     in `B₂`).
3. **Small-Bias Hitting-Set Counterexamples (`Props 6.1–6.3` / `Rev #1 Props 7.1–7.3`,
   `Section 3`):**
   - `distSupp`, `IsKUniversal`, `IsHittingSet`, `unifFinsetDist`,
     `proposition6_1_kWise_must_be_large`, `proposition6_2_gamma_must_be_small`, `ipBool`, the
     pure-`ℚ` fourth-moment tail bound `unif_fourth_moment_le` (`≤ 3 / 1024`), and
     `proposition6_3_ip_smallBias_and_hardness`.
4. **Distribution Padding & Prefix Lifting Helpers (`Section 4`):**
   - `padBitsDist`, `juntaToQueryDTAux`, `padCircuit`, `liftCircuitPrefix`, and
     `liftQueryDTPrefix` for lifting `2m`-bit `IP` instances to arbitrary `n ≥ 2m`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HL25SmallBiasBarrierBase

open scoped BigOperators
open PNP.HL25ProbablyUniformPRGCore
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.DeterministicQueryLiftingCore

/-! ## Section 1: Shared Bitstring, Product-Expectation, & Indicator Utilities -/

section SharedUtilities

/-- Explicit bijection between `Fin m → Bool` and `Fin n → Bool` given `m = n`. -/
def equivBits {m n : Nat} (h : m = n) : (Fin m → Bool) ≃ (Fin n → Bool) where
  toFun f j := f ⟨j.1, h ▸ j.isLt⟩
  invFun g i := g ⟨i.1, h.symm ▸ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Congruence for `List.all` under pointwise equality on list elements. -/
theorem list_all_congr {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.all_cons, h a List.mem_cons_self,
        list_all_congr p q l fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- Congruence for `List.foldl` under pointwise equality on list elements. -/
theorem list_foldl_congr {α β : Type} (f g : β → α → β) :
    ∀ (l : List α) (init : β),
      (∀ b, ∀ a ∈ l, f b a = g b a) → l.foldl f init = l.foldl g init
  | [], _, _ => rfl
  | a :: l, init, h => by
      simp only [List.foldl_cons, h init a List.mem_cons_self]
      exact list_foldl_congr f g l _ fun b x hx => h b x (List.mem_cons_of_mem a hx)

/-- Expectation factorization over an independent product distribution `prodDist D₁ D₂`. -/
theorem expect_prodDist {α β : Type} [Fintype α] [Fintype β]
    (D₁ : NisanZuckermanExtractorCore.Dist α)
    (D₂ : NisanZuckermanExtractorCore.Dist β) (g : α × β → ℚ) :
    expect (prodDist D₁ D₂) g = ∑ a : α, D₁.p a * ∑ b : β, D₂.p b * g (a, b) := by
  unfold expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [prodDist_apply]; ring

/-- Rational `{0, 1}`-valued indicator of a Boolean value. -/
def boolIndQ (b : Bool) : ℚ :=
  if b then 1 else 0

/-- Cardinality of the Boolean cube `Fin n → Bool` is `2 ^ n`. -/
theorem card_bool_fun (n : Nat) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp [Fintype.card_pi]

/-- Multiplicative decomposition of `boolSign` across a `List.foldl xor` accumulator. -/
theorem boolSign_foldl_xor {α : Type} (g : α → Bool) :
    ∀ (l : List α) (init : Bool),
      boolSign (l.foldl (fun acc i => xor acc (g i)) init) =
        boolSign init * (l.map fun i => boolSign (g i)).prod
  | [], _ => by simp
  | _ :: l, init => by
      simp only [List.foldl_cons, List.map_cons, List.prod_cons,
        boolSign_foldl_xor g l, boolSign_xor]
      ring

/-- Cardinality of the prefix coordinate set `{i : Fin n | i.1 < m}` for `m ≤ n`. -/
theorem card_prefixFilter (n m : Nat) (hm : m ≤ n) :
    (Finset.univ.filter fun i : Fin n => i.1 < m).card = m := by
  have hbij : (Finset.univ.filter fun i : Fin n => i.1 < m).card =
      (Finset.univ : Finset (Fin m)).card :=
    Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        Fin.ext rfl⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at hbij

/-- Parity sign `boolSign` of folding `xor` over `S.toList` equals the Fourier character `chi S x`. -/
theorem foldl_xor_eq_chi {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) :
    boolSign (S.toList.foldl (fun acc i => xor acc (x i)) false) = chi S x := by
  have h1 := boolSign_foldl_xor x S.toList false
  rw [show boolSign false = 1 from rfl, one_mul] at h1
  rw [h1, ← List.prod_toFinset _ (Finset.nodup_toList S)]
  unfold chi; congr 1; ext i; simp [Finset.mem_toList]

end SharedUtilities

/-! ## Section 2: `B₂` and `U₂` Boolean Circuits & Parity Upper Bounds (`Prop 2.6`) -/

section BooleanCircuitsAndParity

/-- Predicate identifying XOR (`xor`) and XNOR (`!xor`) binary gates disallowed in `U₂`. -/
def IsXorGate (g : Bool → Bool → Bool) : Prop :=
  g = xor ∨ g = (fun a b => !(xor a b))

/-- Straight-line fan-in-2 Boolean circuit over `Fin n → Bool` with `size` internal gates
(`B₂` basis). Gate `t` only reads inputs or earlier gates `< t`. -/
structure BooleanCircuit (n size : Nat) where
  gates : (t : Fin size) → Sum (Fin n) (Fin t.1) × Sum (Fin n) (Fin t.1) × (Bool → Bool → Bool)
  output : Sum Bool (Sum (Fin n) (Fin size))

/-- A `BooleanCircuit` belongs to the `U₂` basis if no gate computes XOR or XNOR. -/
def IsU2Circuit {n size : Nat} (C : BooleanCircuit n size) : Prop :=
  ∀ t : Fin size, ¬ IsXorGate (C.gates t).2.2

/-- Evaluate gate `t` (for `t < size`) of `C` on input `x : Fin n → Bool`. -/
def BooleanCircuit.evalAt {n size : Nat} (C : BooleanCircuit n size)
    (x : Fin n → Bool) (t : Nat) : Bool :=
  if ht : t < size then
    let g := C.gates ⟨t, ht⟩
    let v₁ := match g.1 with | Sum.inl i => x i | Sum.inr j => C.evalAt x j.1
    let v₂ := match g.2.1 with | Sum.inl i => x i | Sum.inr j => C.evalAt x j.1
    g.2.2 v₁ v₂
  else false
termination_by t
decreasing_by all_goals exact j.isLt

/-- Evaluate a `Sum Bool (Sum (Fin n) (Fin size))` wire of `C` on input `x`. -/
def BooleanCircuit.evalWire {n size : Nat} (C : BooleanCircuit n size) (x : Fin n → Bool) :
    Sum Bool (Sum (Fin n) (Fin size)) → Bool
  | Sum.inl b => b
  | Sum.inr (Sum.inl i) => x i
  | Sum.inr (Sum.inr t) => C.evalAt x t.1

/-- Evaluate output of `C : BooleanCircuit n size` on input `x : Fin n → Bool`. -/
def BooleanCircuit.eval {n size : Nat} (C : BooleanCircuit n size) (x : Fin n → Bool) : Bool :=
  C.evalWire x C.output

private theorem evalAt_mk_gates_eq {n s : Nat} (C : BooleanCircuit n s)
    (out : Sum Bool (Sum (Fin n) (Fin s))) (x : Fin n → Bool) :
    ∀ t : Nat, ({ gates := C.gates, output := out } : BooleanCircuit n s).evalAt x t =
      C.evalAt x t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < s
    · rw [BooleanCircuit.evalAt, BooleanCircuit.evalAt]
      simp only [ht, ↓reduceDIte]
      refine congr (congrArg (C.gates ⟨t, ht⟩).2.2 ?_) ?_
      · cases (C.gates ⟨t, ht⟩).1 with | inl _ => rfl | inr j => exact ih j.1 j.isLt
      · cases (C.gates ⟨t, ht⟩).2.1 with | inl _ => rfl | inr j => exact ih j.1 j.isLt
    · rw [BooleanCircuit.evalAt, BooleanCircuit.evalAt]; simp only [ht, ↓reduceDIte]

private theorem isU2_cast {n s₁ s₂ : Nat} (h : s₁ = s₂) (C : BooleanCircuit n s₁) :
    IsU2Circuit (cast (congrArg (BooleanCircuit n) h) C) ↔ IsU2Circuit C := by
  subst h; rfl

private theorem eval_cast {n s₁ s₂ : Nat} (h : s₁ = s₂) (C : BooleanCircuit n s₁)
    (x : Fin n → Bool) :
    (cast (congrArg (BooleanCircuit n) h) C).eval x = C.eval x := by
  subst h; rfl

private theorem finRange_succ_eq {m : Nat} (hm : 1 ≤ m) :
    List.finRange m = ⟨0, hm⟩ :: (List.finRange (m - 1)).map fun j => ⟨j.1 + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp [List.finRange_succ, Fin.succ]

-- Append one binary gate on top of `C : BooleanCircuit n s`, preserving earlier gates.
private def addGate {n s : Nat} (C : BooleanCircuit n s)
    (w₁ w₂ : Sum (Fin n) (Fin s)) (op : Bool → Bool → Bool) : BooleanCircuit n (s + 1) where
  gates t :=
    if ht : t.1 < s then C.gates ⟨t.1, ht⟩
    else (Sum.map id (fun j => ⟨j.1, by omega⟩) w₁,
          Sum.map id (fun j => ⟨j.1, by omega⟩) w₂, op)
  output := Sum.inr (Sum.inr (Fin.last s))

private theorem evalAt_addGate_lt {n s : Nat} (C : BooleanCircuit n s)
    (w₁ w₂ : Sum (Fin n) (Fin s)) (op : Bool → Bool → Bool) (x : Fin n → Bool) :
    ∀ t : Nat, t < s → (addGate C w₁ w₂ op).evalAt x t = C.evalAt x t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have ht' : t < s + 1 := Nat.lt_succ_of_lt ht
    rw [BooleanCircuit.evalAt, BooleanCircuit.evalAt]
    simp only [ht', ↓reduceDIte, ht]
    dsimp only [addGate]; simp only [ht, ↓reduceDIte]
    refine congr (congrArg (C.gates ⟨t, ht⟩).2.2 ?_) ?_
    · cases (C.gates ⟨t, ht⟩).1 with
      | inl _ => rfl
      | inr j => exact ih j.1 j.isLt (lt_trans j.isLt ht)
    · cases (C.gates ⟨t, ht⟩).2.1 with
      | inl _ => rfl
      | inr j => exact ih j.1 j.isLt (lt_trans j.isLt ht)

private theorem evalAt_addGate_last {n s : Nat} (C : BooleanCircuit n s)
    (w₁ w₂ : Sum (Fin n) (Fin s)) (op : Bool → Bool → Bool) (x : Fin n → Bool) :
    (addGate C w₁ w₂ op).eval x =
      op (C.evalWire x (Sum.inr w₁)) (C.evalWire x (Sum.inr w₂)) := by
  dsimp only [BooleanCircuit.eval, BooleanCircuit.evalWire, addGate]
  rw [BooleanCircuit.evalAt]
  simp only [Fin.val_last, lt_add_one, ↓reduceDIte, Nat.lt_irrefl]
  refine congr (congrArg op ?_) ?_
  · cases w₁ with
    | inl _ => rfl
    | inr j => exact evalAt_addGate_lt C _ _ op x j.1 j.isLt
  · cases w₂ with
    | inl _ => rfl
    | inr j => exact evalAt_addGate_lt C _ _ op x j.1 j.isLt

private theorem isU2_addGate {n s : Nat} {C : BooleanCircuit n s}
    (hC : IsU2Circuit C) (w₁ w₂ : Sum (Fin n) (Fin s)) {op : Bool → Bool → Bool}
    (hop : ¬ IsXorGate op) : IsU2Circuit (addGate C w₁ w₂ op) := fun t => by
  dsimp only [addGate]
  by_cases ht : t.1 < s
  · simp only [ht, ↓reduceDIte]; exact hC ⟨t.1, ht⟩
  · simp only [ht, ↓reduceDIte]; exact hop

private theorem not_isXor_g0 : ¬ IsXorGate (fun a b => a && !b) := by
  rintro (h | h)
  · have := congrFun (congrFun h false) true; cases this
  · have := congrFun (congrFun h false) false; cases this

private theorem not_isXor_g1 : ¬ IsXorGate (fun a b => !a && b) := by
  rintro (h | h)
  · have := congrFun (congrFun h true) false; cases this
  · have := congrFun (congrFun h false) false; cases this

private theorem not_isXor_or : ¬ IsXorGate (fun a b => a || b) := by
  rintro (h | h)
  · have := congrFun (congrFun h true) true; cases this
  · have := congrFun (congrFun h false) false; cases this

private theorem not_isXor_and : ¬ IsXorGate (fun a b => a && b) := by
  rintro (h | h)
  · have := congrFun (congrFun h true) false; cases this
  · have := congrFun (congrFun h false) false; cases this

-- 3-gate `U₂` XOR combinator appending 3 `U₂` gates onto `C`.
private def addU2Xor {n s : Nat} (C : BooleanCircuit n s) (w₁ w₂ : Sum (Fin n) (Fin s)) :
    BooleanCircuit n (s + 3) :=
  let c1 := addGate C w₁ w₂ (fun a b => a && !b)
  let c2 := addGate c1 (Sum.map id Fin.castSucc w₁) (Sum.map id Fin.castSucc w₂)
    (fun a b => !a && b)
  addGate c2 (Sum.inr ⟨s, by omega⟩) (Sum.inr ⟨s + 1, by omega⟩) (fun a b => a || b)

private theorem eval_addU2Xor {n s : Nat} (C : BooleanCircuit n s) (w₁ w₂ : Sum (Fin n) (Fin s))
    (x : Fin n → Bool) :
    (addU2Xor C w₁ w₂).eval x =
      xor (C.evalWire x (Sum.inr w₁)) (C.evalWire x (Sum.inr w₂)) := by
  let c1 := addGate C w₁ w₂ (fun a b => a && !b)
  let c2 := addGate c1 (Sum.map id Fin.castSucc w₁) (Sum.map id Fin.castSucc w₂)
    (fun a b => !a && b)
  have h1 : c1.evalAt x s = (C.evalWire x (Sum.inr w₁) && !C.evalWire x (Sum.inr w₂)) :=
    evalAt_addGate_last C w₁ w₂ _ x
  have h2_w : ∀ w : Sum (Fin n) (Fin s),
      c1.evalWire x (Sum.inr (Sum.map id Fin.castSucc w)) = C.evalWire x (Sum.inr w) := fun w => by
    cases w with
    | inl _ => rfl
    | inr j => exact evalAt_addGate_lt C w₁ w₂ _ x j.1 j.isLt
  have h2 : c2.evalAt x (s + 1) = (!C.evalWire x (Sum.inr w₁) && C.evalWire x (Sum.inr w₂)) := by
    change c2.eval x = _
    rw [evalAt_addGate_last c1 (Sum.map id Fin.castSucc w₁) (Sum.map id Fin.castSucc w₂)
      (fun a b => !a && b) x, h2_w w₁, h2_w w₂]
  have h3 := evalAt_addGate_last c2 (Sum.inr ⟨s, by omega⟩) (Sum.inr ⟨s + 1, by omega⟩)
    (fun a b => a || b) x
  have hs0 : c2.evalAt x s = c1.evalAt x s :=
    evalAt_addGate_lt c1 _ _ _ x s (Nat.lt_succ_self s)
  dsimp only [addU2Xor]
  rw [h3]
  change (c2.evalAt x s || c2.evalAt x (s + 1)) = _
  rw [hs0, h1, h2]
  cases C.evalWire x (Sum.inr w₁) <;> cases C.evalWire x (Sum.inr w₂) <;> rfl

private theorem evalAt_addU2Xor_lt {n s : Nat} (C : BooleanCircuit n s) (w₁ w₂ : Sum (Fin n) (Fin s))
    (x : Fin n → Bool) (t : Nat) (ht : t < s) :
    (addU2Xor C w₁ w₂).evalAt x t = C.evalAt x t := by
  let c1 := addGate C w₁ w₂ (fun a b => a && !b)
  let c2 := addGate c1 (Sum.map id Fin.castSucc w₁) (Sum.map id Fin.castSucc w₂)
    (fun a b => !a && b)
  have e3 := evalAt_addGate_lt c2 (Sum.inr ⟨s, by omega⟩) (Sum.inr ⟨s + 1, by omega⟩)
    (fun a b => a || b) x t (by omega)
  have e2 := evalAt_addGate_lt c1 (Sum.map id Fin.castSucc w₁) (Sum.map id Fin.castSucc w₂)
    (fun a b => !a && b) x t (by omega)
  have e1 := evalAt_addGate_lt C w₁ w₂ (fun a b => a && !b) x t ht
  exact e3.trans (e2.trans e1)

private theorem isU2_addU2Xor {n s : Nat} {C : BooleanCircuit n s} (hC : IsU2Circuit C)
    (w₁ w₂ : Sum (Fin n) (Fin s)) : IsU2Circuit (addU2Xor C w₁ w₂) :=
  isU2_addGate (isU2_addGate (isU2_addGate hC _ _ not_isXor_g0) _ _ not_isXor_g1) _ _ not_isXor_or

-- Empty circuit outputting constant `b : Bool`.
private def constCircuit (n : Nat) (b : Bool) : BooleanCircuit n 0 where
  gates t := Fin.elim0 t
  output := Sum.inl b

-- Build sequential `B₂` XOR chain over `k` wires in `Sum (Fin n) (Fin s₀)` appended at `s₀`.
private def chainB2Xor {n s₀ : Nat} (C : BooleanCircuit n s₀) (acc : Sum (Fin n) (Fin s₀)) :
    (k : Nat) → (Fin k → Sum (Fin n) (Fin s₀)) → BooleanCircuit n (s₀ + k)
  | 0, _ =>
      { gates := C.gates
        output := Sum.inr acc }
  | k + 1, ws =>
      let prev := chainB2Xor C acc k (fun j => ws j.castSucc)
      let w : Sum (Fin n) (Fin (s₀ + k)) :=
        Sum.map id (fun j => ⟨j.1, by omega⟩) (ws (Fin.last k))
      let pAcc : Sum (Fin n) (Fin (s₀ + k)) :=
        match prev.output with
        | Sum.inl _ => Sum.map id (fun j => ⟨j.1, by omega⟩) acc
        | Sum.inr w0 => w0
      addGate prev pAcc w xor

private theorem chainB2Xor_output_inr {n s₀ : Nat} (C : BooleanCircuit n s₀)
    (acc : Sum (Fin n) (Fin s₀)) (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)) :
    ∃ w0, (chainB2Xor C acc k ws).output = Sum.inr w0 := by
  cases k with
  | zero => exact ⟨acc, rfl⟩
  | succ _ => exact ⟨_, rfl⟩

private theorem chainB2Xor_lt {n s₀ : Nat} (C : BooleanCircuit n s₀)
    (acc : Sum (Fin n) (Fin s₀)) :
    ∀ (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)) (x : Fin n → Bool) (t : Nat),
      t < s₀ → (chainB2Xor C acc k ws).evalAt x t = C.evalAt x t
  | 0, _, x, t, _ => evalAt_mk_gates_eq C (Sum.inr acc) x t
  | k + 1, ws, x, t, ht => by
      dsimp only [chainB2Xor]
      exact (evalAt_addGate_lt _ _ _ _ x t (Nat.lt_of_lt_of_le ht (Nat.le_add_right s₀ k))).trans
        (chainB2Xor_lt C acc k (fun j => ws j.castSucc) x t ht)

private theorem chainB2Xor_eval {n s₀ : Nat} (C : BooleanCircuit n s₀)
    (acc : Sum (Fin n) (Fin s₀)) :
    ∀ (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)) (x : Fin n → Bool),
      (chainB2Xor C acc k ws).eval x =
        (List.finRange k).foldl (fun a j => xor a (C.evalWire x (Sum.inr (ws j))))
          (C.evalWire x (Sum.inr acc))
  | 0, _, x => by
      dsimp only [chainB2Xor, BooleanCircuit.eval, BooleanCircuit.evalWire]
      cases acc with | inl _ => rfl | inr j => exact evalAt_mk_gates_eq C _ x j.1
  | k + 1, ws, x => by
      let prev := chainB2Xor C acc k (fun j => ws j.castSucc)
      have ih := chainB2Xor_eval C acc k (fun j => ws j.castSucc) x
      obtain ⟨pAcc, hpAcc⟩ := chainB2Xor_output_inr C acc k (fun j => ws j.castSucc)
      have hev_pAcc : prev.evalWire x (Sum.inr pAcc) = prev.eval x := by
        dsimp only [BooleanCircuit.eval]; rw [hpAcc]
      have hp_eq : (match prev.output with
          | Sum.inl _ => Sum.map id (fun j : Fin s₀ => (⟨j.1, by omega⟩ : Fin (s₀ + k))) acc
          | Sum.inr w0 => w0) = pAcc := by rw [hpAcc]
      dsimp only [chainB2Xor]
      rw [evalAt_addGate_last, hp_eq, hev_pAcc, ih]
      have hw_eq : prev.evalWire x (Sum.inr (Sum.map id
          (fun j : Fin s₀ => (⟨j.1, by omega⟩ : Fin (s₀ + k))) (ws (Fin.last k)))) =
          C.evalWire x (Sum.inr (ws (Fin.last k))) := by
        cases hw : ws (Fin.last k) with
        | inl _ => rfl
        | inr j => exact chainB2Xor_lt C acc k (fun r => ws r.castSucc) x j.1 j.isLt
      rw [hw_eq, List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]

-- Build sequential `U₂` XOR chain over `k` wires in `Sum (Fin n) (Fin s₀)` (`3 * k` gates).
private def chainU2Xor {n s₀ : Nat} (C : BooleanCircuit n s₀) (acc : Sum (Fin n) (Fin s₀)) :
    (k : Nat) → (Fin k → Sum (Fin n) (Fin s₀)) → BooleanCircuit n (s₀ + 3 * k)
  | 0, _ =>
      { gates := C.gates
        output := Sum.inr acc }
  | k + 1, ws =>
      let prev := chainU2Xor C acc k (fun j => ws j.castSucc)
      let w : Sum (Fin n) (Fin (s₀ + 3 * k)) :=
        Sum.map id (fun j => ⟨j.1, by omega⟩) (ws (Fin.last k))
      let pAcc : Sum (Fin n) (Fin (s₀ + 3 * k)) :=
        match prev.output with
        | Sum.inl _ => Sum.map id (fun j => ⟨j.1, by omega⟩) acc
        | Sum.inr w0 => w0
      addU2Xor prev pAcc w

private theorem chainU2Xor_output_inr {n s₀ : Nat} (C : BooleanCircuit n s₀)
    (acc : Sum (Fin n) (Fin s₀)) (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)) :
    ∃ w0, (chainU2Xor C acc k ws).output = Sum.inr w0 := by
  cases k with
  | zero => exact ⟨acc, rfl⟩
  | succ _ => exact ⟨_, rfl⟩

private theorem chainU2Xor_lt {n s₀ : Nat} (C : BooleanCircuit n s₀)
    (acc : Sum (Fin n) (Fin s₀)) :
    ∀ (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)) (x : Fin n → Bool) (t : Nat),
      t < s₀ → (chainU2Xor C acc k ws).evalAt x t = C.evalAt x t
  | 0, _, x, t, _ => evalAt_mk_gates_eq C (Sum.inr acc) x t
  | k + 1, ws, x, t, ht => by
      dsimp only [chainU2Xor]
      exact (evalAt_addU2Xor_lt _ _ _ x t (Nat.lt_of_lt_of_le ht (Nat.le_add_right s₀ (3 * k)))).trans
        (chainU2Xor_lt C acc k (fun j => ws j.castSucc) x t ht)

private theorem chainU2Xor_isU2 {n s₀ : Nat} {C : BooleanCircuit n s₀} (hC : IsU2Circuit C)
    (acc : Sum (Fin n) (Fin s₀)) :
    ∀ (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)), IsU2Circuit (chainU2Xor C acc k ws)
  | 0, _ => hC
  | k + 1, ws => isU2_addU2Xor (chainU2Xor_isU2 hC acc k (fun j => ws j.castSucc)) _ _

private theorem chainU2Xor_eval {n s₀ : Nat} (C : BooleanCircuit n s₀)
    (acc : Sum (Fin n) (Fin s₀)) :
    ∀ (k : Nat) (ws : Fin k → Sum (Fin n) (Fin s₀)) (x : Fin n → Bool),
      (chainU2Xor C acc k ws).eval x =
        (List.finRange k).foldl (fun a j => xor a (C.evalWire x (Sum.inr (ws j))))
          (C.evalWire x (Sum.inr acc))
  | 0, _, x => by
      dsimp only [chainU2Xor, BooleanCircuit.eval, BooleanCircuit.evalWire]
      cases acc with | inl _ => rfl | inr j => exact evalAt_mk_gates_eq C _ x j.1
  | k + 1, ws, x => by
      let prev := chainU2Xor C acc k (fun j => ws j.castSucc)
      have ih := chainU2Xor_eval C acc k (fun j => ws j.castSucc) x
      obtain ⟨pAcc, hpAcc⟩ := chainU2Xor_output_inr C acc k (fun j => ws j.castSucc)
      have hev_pAcc : prev.evalWire x (Sum.inr pAcc) = prev.eval x := by
        dsimp only [BooleanCircuit.eval]; rw [hpAcc]
      have hp_eq : (match prev.output with
          | Sum.inl _ => Sum.map id (fun j : Fin s₀ => (⟨j.1, by omega⟩ : Fin (s₀ + 3 * k))) acc
          | Sum.inr w0 => w0) = pAcc := by rw [hpAcc]
      dsimp only [chainU2Xor]
      rw [eval_addU2Xor, hp_eq, hev_pAcc, ih]
      have hw_eq : prev.evalWire x (Sum.inr (Sum.map id
          (fun j : Fin s₀ => (⟨j.1, by omega⟩ : Fin (s₀ + 3 * k))) (ws (Fin.last k)))) =
          C.evalWire x (Sum.inr (ws (Fin.last k))) := by
        cases hw : ws (Fin.last k) with
        | inl _ => rfl
        | inr j => exact chainU2Xor_lt C acc k (fun r => ws r.castSucc) x j.1 j.isLt
      rw [hw_eq, List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_map]

/-- Boolean parity over the first `m` bits (`m ≤ n`): `x_0 ⊕ x_1 ⊕ ... ⊕ x_{m-1}`. -/
def prefixParityBool {n : Nat} (m : Nat) (hm : m ≤ n) (x : Fin n → Bool) : Bool :=
  (List.finRange m).foldl (fun acc j => xor acc (x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)) false

/-- **`Proposition 2.6` / `Rev #1 Proposition 2.8` (`U₂` and `B₂` Parity Circuits):**
For every `2 ≤ m ≤ n`, `prefixParityBool m hm` is computed by a `U₂`-circuit of size `3 * m - 3`
and by a `B₂`-circuit of size `m - 1`. (For `m = 1`, size `0`.) -/
theorem proposition2_6_parity_u2_circuit {n m : Nat} (hm1 : 1 ≤ m) (hm : m ≤ n) :
    (∃ C : BooleanCircuit n (3 * m - 3), IsU2Circuit C ∧ ∀ x, C.eval x = prefixParityBool m hm x) ∧
    (∃ C : BooleanCircuit n (m - 1), ∀ x, C.eval x = prefixParityBool m hm x) := by
  have heq1 : 0 + 3 * (m - 1) = 3 * m - 3 := by omega
  have heq2 : 0 + (m - 1) = m - 1 := by omega
  let c0 := constCircuit n false
  let acc0 : Sum (Fin n) (Fin 0) := Sum.inl ⟨0, by omega⟩
  let ws : Fin (m - 1) → Sum (Fin n) (Fin 0) := fun j => Sum.inl ⟨j.1 + 1, by omega⟩
  have hfold_eq : ∀ x : Fin n → Bool,
      (List.finRange (m - 1)).foldl (fun a j => xor a (c0.evalWire x (Sum.inr (ws j))))
        (c0.evalWire x (Sum.inr acc0)) = prefixParityBool m hm x := fun x => by
    unfold prefixParityBool
    conv_rhs => rw [finRange_succ_eq hm1, List.foldl_cons, List.foldl_map]
    simp [BooleanCircuit.evalWire, acc0, ws]
  refine ⟨⟨cast (congrArg (BooleanCircuit n) heq1) (chainU2Xor c0 acc0 (m - 1) ws), ?_, fun x => ?_⟩,
          ⟨cast (congrArg (BooleanCircuit n) heq2) (chainB2Xor c0 acc0 (m - 1) ws), fun x => ?_⟩⟩
  · rw [isU2_cast heq1]; exact chainU2Xor_isU2 (fun t => Fin.elim0 t) acc0 (m - 1) ws
  · rw [eval_cast heq1, chainU2Xor_eval c0 acc0 (m - 1) ws x, hfold_eq x]
  · rw [eval_cast heq2, chainB2Xor_eval c0 acc0 (m - 1) ws x, hfold_eq x]

end BooleanCircuitsAndParity

/-! ## Section 3: Small-Bias Hitting-Set Counterexamples (`Props 6.1–6.3`) -/

section SmallBiasCounterexamples

/-- Support of a finite rational distribution `X : NisanZuckermanExtractorCore.Dist α`. -/
def distSupp {α : Type} [Fintype α] (X : NisanZuckermanExtractorCore.Dist α) : Finset α :=
  Finset.univ.filter fun x => X.p x ≠ 0

/-- A subset `H ⊆ {0, 1}^n` is **`k`-universal** if every `k`-coordinate restriction is hit by `H`. -/
def IsKUniversal (n k : Nat) (H : Finset (Fin n → Bool)) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → ∀ z : S → Bool, ∃ x ∈ H, ∀ i : S, x i.1 = z i

/-- A subset `H ⊆ {0, 1}^n` is an **`ε`-hitting set** for class `F` (`Definition 1.8`) if every
`f ∈ F` with `𝔼_U[f] > ε` takes the value `true` on some `x ∈ H`. -/
def IsHittingSet {n : Nat} (H : Finset (Fin n → Bool)) (F : Set ((Fin n → Bool) → Bool))
    (ε : ℚ) : Prop :=
  ∀ f ∈ F, ε < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (f x)) →
    ∃ x ∈ H, f x = true

/-- Uniform distribution on any nonempty finite subset `S ⊆ α`. -/
noncomputable def unifFinsetDist {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    NisanZuckermanExtractorCore.Dist α where
  p x := if x ∈ S then (S.card : ℚ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt hS.card_pos)

/-- Support of `unifFinsetDist S hS` equals `S`. -/
theorem distSupp_unifFinsetDist {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    distSupp (unifFinsetDist S hS) = S := by
  ext x
  simp only [distSupp, Finset.mem_filter, Finset.mem_univ, true_and, unifFinsetDist]
  have hc : (S.card : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS.card_pos
  by_cases hx : x ∈ S <;> simp [hx, hc]

/-- Expectation under `unifFinsetDist S hS` equals the average over `S`. -/
theorem expect_unifFinsetDist {α : Type} [Fintype α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty)
    (g : α → ℚ) : expect (unifFinsetDist S hS) g = (S.card : ℚ)⁻¹ * ∑ x ∈ S, g x := by
  unfold expect unifFinsetDist
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ S),
      (if x ∈ S then (S.card : ℚ)⁻¹ else 0) * g x = 0 :=
    Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_filter.mp hx).2]
  rw [hzero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr (by ext x; simp) fun x hx => by simp [hx]

/-- **`Proposition 6.1` / `Rev #1 Proposition 7.1` (Parity Counterexample on `k`-Wise Uniformity):**
For every `1 ≤ k < n` (`k + 1 ≤ n`), there exists a `k`-wise `0`-biased (hence `k`-wise uniform)
distribution `X` over `{0, 1}^n` whose support is NOT a `(49 / 100)`-hitting set for
`(k + 1)`-juntas, `B₂`-circuits of size `k`, or `U₂`-circuits of size `3 * k`. -/
theorem proposition6_1_kWise_must_be_large {n k : Nat} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    ∃ X : NisanZuckermanExtractorCore.Dist (Fin n → Bool), IsKWiseEpsBiased X k 0 ∧
      (∃ f : (Fin n → Bool) → Bool,
        DependsOnlyOn (Finset.univ.filter fun i : Fin n => i.1 < k + 1)
          (fun x => boolIndQ (f x)) ∧
        (∃ C : BooleanCircuit n k, ∀ x, C.eval x = f x) ∧
        (∃ C : BooleanCircuit n (3 * k), IsU2Circuit C ∧ ∀ x, C.eval x = f x) ∧
        (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (f x)) ∧
        ¬ ∃ x ∈ distSupp X, f x = true) := by
  let f := prefixParityBool (k + 1) hkn
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < k + 1
  have hS0_card : S₀.card = k + 1 := card_prefixFilter n (k + 1) hkn
  have hchi_f : ∀ x : Fin n → Bool, boolSign (f x) = chi S₀ x := fun x => by
    have hf1 := boolSign_foldl_xor (fun j : Fin (k + 1) => x ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩)
      (List.finRange (k + 1)) false
    rw [show boolSign false = 1 from rfl, one_mul] at hf1
    have hL : (S₀.toList.map fun i => boolSign (x i)).prod =
        ((List.finRange (k + 1)).map fun j => boolSign (x ⟨j.1, lt_of_lt_of_le j.isLt hkn⟩)).prod := by
      rw [← List.prod_toFinset _ (Finset.nodup_toList S₀), ← List.prod_toFinset _ (List.nodup_finRange _)]
      refine Finset.prod_bij
        (fun i hi => ⟨i.1, (Finset.mem_filter.mp (Finset.mem_toList.mp (List.mem_toFinset.mp hi))).2⟩)
        (fun _ _ => List.mem_toFinset.mpr (List.mem_finRange _))
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k + 1)) h))
        (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.isLt hkn⟩,
          List.mem_toFinset.mpr (Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)), Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hf2 : boolSign (f x) = boolSign (S₀.toList.foldl (fun acc i => xor acc (x i)) false) := by
      have hg := boolSign_foldl_xor x S₀.toList false
      rw [show boolSign false = 1 from rfl, one_mul] at hg
      change boolSign ((List.finRange (k + 1)).foldl _ false) = _
      rw [hf1, ← hL, hg]
    rw [hf2, foldl_xor_eq_chi]
  let Z : Finset (Fin n → Bool) := Finset.univ.filter fun x => f x = false
  have hZ_ne : Z.Nonempty := ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    dsimp only [f, prefixParityBool]; clear hchi_f
    induction (List.finRange (k + 1)) with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldl_cons]; exact ih⟩⟩
  let X := unifFinsetDist Z hZ_ne
  refine ⟨X, fun S hSne hSk => ?_, f, ?_, ?_, ?_, ?_, ?_⟩
  · have hne0 : S ≠ S₀ := fun heq => by rw [heq, hS0_card] at hSk; omega
    have hsum0 : ∑ x ∈ Z, chi S x = 0 := by
      have hadd : (∑ x : Fin n → Bool, chi S x) =
          (∑ x ∈ Z, chi S x) +
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x = true), chi S x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => f x = false)]
        refine congrArg₂ (· + ·) (Finset.sum_congr (by ext x; simp [Z]) fun _ _ => rfl) ?_
        exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
      have hsub : (∑ x : Fin n → Bool, chi S x * boolSign (f x)) =
          (∑ x ∈ Z, chi S x) -
            ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x = true), chi S x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => f x = false)]
        have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x = false),
            chi S x * boolSign (f x)) = ∑ x ∈ Z, chi S x :=
          Finset.sum_congr (by ext x; simp [Z]) fun x hx => by
            simp [(Finset.mem_filter.mp hx).2, boolSign]
        have h2 : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ f x = false),
            chi S x * boolSign (f x)) =
            -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => f x = true), chi S x) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr (by ext x; simp) fun x hx => by
            have hft : f x = true := (Finset.mem_filter.mp hx).2
            rw [hft, show boolSign true = (-1 : ℚ) from rfl]; ring
        rw [h1, h2]; ring
      have hs1 : ∑ x : Fin n → Bool, chi S x = 0 := by rw [sum_chi_univ]; simp [hSne]
      have hs2 : ∑ x : Fin n → Bool, chi S x * boolSign (f x) = 0 := by
        have heq : (fun x : Fin n → Bool => chi S x * boolSign (f x)) = chi (symmDiff S S₀) :=
          funext fun x => by rw [hchi_f, chi_mul_chi]
        rw [heq, sum_chi_univ]; simp [hne0]
      linarith
    rw [expect_unifFinsetDist Z hZ_ne, hsum0, mul_zero, abs_zero]
  · intro x y hxy; dsimp only [f, prefixParityBool]; congr 1
    apply list_foldl_congr; intro _ j _
    rw [hxy _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)]
  · obtain ⟨_, C, hC⟩ := proposition2_6_parity_u2_circuit (by omega : 1 ≤ k + 1) hkn
    have heq : k + 1 - 1 = k := by omega
    exact ⟨cast (congrArg (BooleanCircuit n) heq) C, fun x => by rw [eval_cast heq, hC x]⟩
  · obtain ⟨⟨C, hCu2, hC⟩, _⟩ := proposition2_6_parity_u2_circuit (by omega : 1 ≤ k + 1) hkn
    have heq : 3 * (k + 1) - 3 = 3 * k := by omega
    refine ⟨cast (congrArg (BooleanCircuit n) heq) C, ?_, fun x => ?_⟩
    · rw [isU2_cast heq]; exact hCu2
    · rw [eval_cast heq, hC x]
  · have hEU : expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (f x)) = 1 / 2 := by
      have h1 : (fun x : Fin n → Bool => boolIndQ (f x)) = fun x => 1 / 2 - (1 / 2) * chi S₀ x :=
        funext fun x => by rw [← hchi_f]; cases f x <;> norm_num [boolIndQ, boolSign]
      rw [h1, expect_sub_rat, expect_const_rat, expect_smul_rat, expect_unif_chi]
      simp [show S₀ ≠ ∅ from fun h => by rw [h] at hS0_card; simp at hS0_card]
    rw [hEU]; norm_num
  · rintro ⟨x, hx, hfx⟩; rw [distSupp_unifFinsetDist] at hx
    rw [(Finset.mem_filter.mp hx).2] at hfx; cases hfx

/-- **`Proposition 6.2` / `Rev #1 Proposition 7.2` (Non-Universal `O(2^{-k})`-Biased Distribution):**
For every `1 ≤ k ≤ n`, there exists an `n`-wise `(2 / 2 ^ k)`-biased distribution `X` over `{0, 1}^n`
whose support is NOT `k`-universal. -/
theorem proposition6_2_gamma_must_be_small {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ X : NisanZuckermanExtractorCore.Dist (Fin n → Bool), IsKWiseEpsBiased X n (2 / (2 : ℚ) ^ k) ∧
      ¬ IsKUniversal n k (distSupp X) := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.1 < k
  let Z : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => ∃ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ = true
  have hZ_ne : Z.Nonempty := ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hk1⟩, rfl⟩⟩⟩
  let X := unifFinsetDist Z hZ_ne
  let Zc : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x => ∀ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ = false
  have hdisj : Disjoint Z Zc := by
    rw [Finset.disjoint_filter]; rintro x _ ⟨i, hi⟩ h0; rw [h0 i] at hi; cases hi
  have hunion : Z ∪ Zc = Finset.univ := by
    ext x; simp only [Z, Zc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∃ i : Fin k, x ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ = true
    · exact Or.inl h
    · push Not at h; exact Or.inr fun i => Bool.eq_false_iff.mpr (h i)
  have hZc_card : Zc.card = 2 ^ (n - k) := by
    let e : (Fin (n - k) → Bool) ≃ Zc :=
      { toFun := fun w => ⟨fun i => if h : i.1 < k then false else w ⟨i.1 - k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => by simp [i.isLt]⟩⟩
        invFun := fun y j => y.1 ⟨k + j.1, by omega⟩
        left_inv := fun w => funext fun j => by
          have hn : ¬ (k + j.1 < k) := by omega
          simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp; omega
        right_inv := fun ⟨y, hy⟩ => Subtype.ext (funext fun i => by
          by_cases hi : i.1 < k
          · simp [hi, (Finset.mem_filter.mp hy).2 ⟨i.1, hi⟩]
          · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega) }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, card_bool_fun]
  have hZ_card : Z.card = 2 ^ n - 2 ^ (n - k) := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, card_bool_fun, hZc_card] at htot; omega
  refine ⟨X, fun S hSne _ => ?_, fun huniv => ?_⟩
  · by_cases hsub : S ⊆ S₀
    · have hsum_Zc : ∑ x ∈ Zc, chi S x = (2 : ℚ) ^ (n - k) := by
        have h1 : ∀ x ∈ Zc, chi S x = 1 := fun x hx => Finset.prod_eq_one fun i hi => by
          simp [boolSign, (Finset.mem_filter.mp hx).2 ⟨i.1, (Finset.mem_filter.mp (hsub hi)).2⟩]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hZc_card]; norm_num
      have hsplit : ∑ x ∈ Z, chi S x + ∑ x ∈ Zc, chi S x = 0 := by
        rw [← Finset.sum_union hdisj, hunion, sum_chi_univ]; simp [hSne]
      have hsum_Z : ∑ x ∈ Z, chi S x = -((2 : ℚ) ^ (n - k)) := by linarith
      have hexp_eq : expect X (chi S) = -((2 : ℚ) ^ (n - k)) / (Z.card : ℚ) := by
        rw [expect_unifFinsetDist Z hZ_ne, hsum_Z]; ring
      rw [hexp_eq, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
      have hcard_eq : (Z.card : ℚ) = (2 : ℚ) ^ (n - k) * ((2 : ℚ) ^ k - 1) := by
        have hnat : (2 : ℚ) ^ n = (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k := by
          conv_lhs => rw [show n = (n - k) + k by omega, pow_add]
        rw [hZ_card, Nat.cast_sub (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))]
        push_cast; rw [hnat]; ring
      have hk2 : (2 : ℚ) ^ k ≤ 2 * ((2 : ℚ) ^ k - 1) := by
        have : (2 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk1
        linarith
      have hsub_pos : (0 : ℚ) < (2 : ℚ) ^ k - 1 :=
        sub_pos.mpr (by exact_mod_cast Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1 < 2))
      rw [hcard_eq, div_le_div_iff₀ (mul_pos (by positivity) hsub_pos) (by positivity)]
      have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (n - k) := by positivity
      calc (2 : ℚ) ^ (n - k) * (2 : ℚ) ^ k
          ≤ (2 : ℚ) ^ (n - k) * (2 * ((2 : ℚ) ^ k - 1)) := mul_le_mul_of_nonneg_left hk2 hpow_pos.le
        _ = 2 * ((2 : ℚ) ^ (n - k) * ((2 : ℚ) ^ k - 1)) := by ring
    · obtain ⟨i₀, hi0S, hi0not⟩ := Finset.not_subset.mp hsub
      have hi0k : k ≤ i₀.1 := by
        by_contra hlt; exact hi0not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x => Function.update x i₀ (!x i₀)
          invFun := fun x => Function.update x i₀ (!x i₀)
          left_inv := fun x => funext fun j => by by_cases h : j = i₀ <;> simp [h]
          right_inv := fun x => funext fun j => by by_cases h : j = i₀ <;> simp [h] }
      have hflipZ : ∀ x, flip x ∈ Z ↔ x ∈ Z := fun x => by
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, flip]
        exact ⟨fun ⟨i, hi⟩ => ⟨i, by
            have := i.isLt
            have : (⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ : Fin n) ≠ i₀ := fun e => by
              have hval : i.1 = i₀.1 := congrArg (Fin.val (n := n)) e
              omega
            simpa [this] using hi⟩,
          fun ⟨i, hi⟩ => ⟨i, by
            have := i.isLt
            have : (⟨i.1, lt_of_lt_of_le i.isLt hkn⟩ : Fin n) ≠ i₀ := fun e => by
              have hval : i.1 = i₀.1 := congrArg (Fin.val (n := n)) e
              omega
            simpa [this] using hi⟩⟩
      have hneg : expect X (chi S) = -expect X (chi S) := by
        unfold expect X unifFinsetDist
        calc ∑ x : Fin n → Bool, (if x ∈ Z then (Z.card : ℚ)⁻¹ else 0) * chi S x
            = ∑ x, (if flip x ∈ Z then (Z.card : ℚ)⁻¹ else 0) * chi S (flip x) :=
              (Equiv.sum_comp flip _).symm
          _ = ∑ x, -((if x ∈ Z then (Z.card : ℚ)⁻¹ else 0) * chi S x) := Finset.sum_congr rfl fun x _ => by
              rw [show (if flip x ∈ Z then (Z.card : ℚ)⁻¹ else 0) =
                  if x ∈ Z then (Z.card : ℚ)⁻¹ else 0 by simp [hflipZ x]]
              change _ * chi S (Function.update x i₀ (!x i₀)) = _; rw [chi_update_not hi0S x]; ring
          _ = -(∑ x : Fin n → Bool,
              (if x ∈ Z then (Z.card : ℚ)⁻¹ else 0) * chi S x) := by rw [Finset.sum_neg_distrib]
      rw [show expect X (chi S) = 0 by linarith, abs_zero]; positivity
  · obtain ⟨x, hx, hx0⟩ := huniv S₀ (card_prefixFilter n k hkn) (fun _ => false)
    rw [distSupp_unifFinsetDist] at hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    have hf := hx0 ⟨⟨i.1, lt_of_lt_of_le i.isLt hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
    rw [hi] at hf; cases hf

/-- Inner product mod 2 (`IP_{2m} : {0, 1}^{2m} → {0, 1}`) defined by `⨁_{j < m} (x_j ∧ x_{m + j})`. -/
def ipBool (m : Nat) (x : Fin (2 * m) → Bool) : Bool :=
  (List.finRange m).foldl (fun acc j => xor acc (x ⟨j.1, by omega⟩ && x ⟨m + j.1, by omega⟩)) false

-- Parallel AND layer computing `x_t && x_{m + t}` at gate `t < m`.
private def ipAndLayer (m : Nat) : BooleanCircuit (2 * m) m where
  gates t := (Sum.inl ⟨t.1, by omega⟩, Sum.inl ⟨m + t.1, by omega⟩, fun a b => a && b)
  output := Sum.inl false

private theorem ipAndLayer_isU2 (m : Nat) : IsU2Circuit (ipAndLayer m) := fun _ => not_isXor_and

private theorem ipAndLayer_evalAt (m : Nat) (x : Fin (2 * m) → Bool) {t : Nat} (ht : t < m) :
    (ipAndLayer m).evalAt x t = (x ⟨t, by omega⟩ && x ⟨m + t, by omega⟩) := by
  rw [BooleanCircuit.evalAt]; simp only [ht, ↓reduceDIte]; rfl

private theorem foldl_filter_xor {α : Type} (l : List α) (g h : α → Bool) (acc : Bool) :
    (l.filter g).foldl (fun a x => xor a (h x)) acc = l.foldl (fun a x => xor a (g x && h x)) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.filter_cons]; cases hx : g x <;> simp [hx, ih]

private def ipTruncY {m : Nat} (acc : Bool) : List (Fin m) → QueryDT (2 * m) Bool
  | [] => .leaf acc
  | j :: js => .branch ⟨m + j.1, by omega⟩ fun b => ipTruncY (xor acc b) js

private def ipTruncX (m kmax : Nat) : (i : Nat) → i ≤ m → (Fin m → Bool) → QueryDT (2 * m) Bool
  | 0, _, xacc =>
      let active := (List.finRange m).filter xacc
      if kmax < active.length then .leaf false else ipTruncY false active
  | i + 1, hi, xacc =>
      let j : Fin m := ⟨m - (i + 1), by omega⟩
      .branch ⟨j.1, by omega⟩ fun b => ipTruncX m kmax i (by omega) (Function.update xacc j b)

private theorem ipTruncY_depth {m : Nat} (acc : Bool) (js : List (Fin m)) :
    dtDepth (ipTruncY acc js) = js.length := by
  induction js generalizing acc with | nil => rfl | cons _ _ ih => simp [ipTruncY, dtDepth, ih]

private theorem ipTruncY_eval {m : Nat} (acc : Bool) (js : List (Fin m)) (z : Fin (2 * m) → Bool) :
    (ipTruncY acc js).eval z = js.foldl (fun a j => xor a (z ⟨m + j.1, by omega⟩)) acc := by
  induction js generalizing acc with
  | nil => rfl
  | cons _ _ ih => simp only [ipTruncY, PNP.QueryTFNP.QueryDT.eval, List.foldl_cons, ih]

private theorem ipTruncX_depth {m kmax : Nat} :
    ∀ (i : Nat) (hi : i ≤ m) (xacc : Fin m → Bool), dtDepth (ipTruncX m kmax i hi xacc) ≤ i + kmax
  | 0, _, xacc => by
      dsimp only [ipTruncX]; by_cases h : kmax < ((List.finRange m).filter xacc).length
      · simp [h, dtDepth]
      · simp only [h, ↓reduceIte, ipTruncY_depth]; omega
  | i + 1, hi, xacc => by
      dsimp only [ipTruncX, dtDepth]
      exact Nat.le_trans (Nat.add_le_add_right (max_le
        (ipTruncX_depth (kmax := kmax) i (by omega) _)
        (ipTruncX_depth (kmax := kmax) i (by omega) _)) 1) (by omega)

private theorem ipTruncX_eval {m kmax : Nat} :
    ∀ (i : Nat) (hi : i ≤ m) (xacc : Fin m → Bool) (z : Fin (2 * m) → Bool),
      (∀ t : Nat, (ht : t < m - i) → xacc ⟨t, lt_of_lt_of_le ht (Nat.sub_le m i)⟩ = z ⟨t, by omega⟩) →
      (ipTruncX m kmax i hi xacc).eval z =
        if ((List.finRange m).filter fun j : Fin m => z ⟨j.1, by omega⟩).length ≤ kmax then ipBool m z
        else false
  | 0, _, xacc, z, hag => by
      have heq : xacc = fun j : Fin m => z ⟨j.1, by omega⟩ :=
        funext fun j => hag j.1 j.isLt
      dsimp only [ipTruncX]; rw [heq]
      by_cases h : kmax < ((List.finRange m).filter fun j : Fin m => z ⟨j.1, by omega⟩).length
      · have hnot : ¬ ((List.finRange m).filter fun j : Fin m => z ⟨j.1, by omega⟩).length ≤ kmax := by
          omega
        simp [h, hnot, PNP.QueryTFNP.QueryDT.eval]
      · have hle : ((List.finRange m).filter fun j : Fin m => z ⟨j.1, by omega⟩).length ≤ kmax := by
          omega
        simp only [h, ↓reduceIte, hle, ipTruncY_eval, foldl_filter_xor]; rfl
  | i + 1, hi, xacc, z, hag => by
      dsimp only [ipTruncX, PNP.QueryTFNP.QueryDT.eval]
      refine ipTruncX_eval i (by omega) _ z fun t ht => ?_
      by_cases htm : t = m - (i + 1)
      · subst htm; simp [Function.update_self]
      · have hne : (⟨t, lt_of_lt_of_le ht (Nat.sub_le m i)⟩ : Fin m) ≠ ⟨m - (i + 1), by omega⟩ :=
          fun h => htm (congrArg Fin.val h)
        rw [Function.update_of_ne hne]; exact hag t (by omega)

private theorem four_tuple_has_unique {m : Nat} (τ : Fin 4 → Fin m)
    (hnot : ¬ ((τ 0 = τ 1 ∧ τ 2 = τ 3) ∨ (τ 0 = τ 2 ∧ τ 1 = τ 3) ∨
      (τ 0 = τ 3 ∧ τ 1 = τ 2))) :
    ∃ t₀ : Fin 4, ∀ t : Fin 4, t ≠ t₀ → τ t ≠ τ t₀ := by
  by_contra hnone; push Not at hnone; apply hnot
  rcases hnone 0 with ⟨t0, ht0, heq0⟩
  have h0 : τ 0 = τ 1 ∨ τ 0 = τ 2 ∨ τ 0 = τ 3 := by fin_cases t0 <;> simp_all
  rcases h0 with h01 | h02 | h03
  · rcases hnone 2 with ⟨t2, ht2, heq2⟩; rcases hnone 3 with ⟨t3, ht3, heq3⟩
    fin_cases t2 <;> fin_cases t3 <;> simp_all
  · rcases hnone 1 with ⟨t1, ht1, heq1⟩; rcases hnone 3 with ⟨t3, ht3, heq3⟩
    fin_cases t1 <;> fin_cases t3 <;> simp_all
  · rcases hnone 1 with ⟨t1, ht1, heq1⟩; rcases hnone 2 with ⟨t2, ht2, heq2⟩
    fin_cases t1 <;> fin_cases t2 <;> simp_all

-- Exact pure-ℚ 4th central moment bound `E[(∑ (X_j - 1/2))^4] ≤ 3 * m^2 / 16`.
private theorem unif_fourth_moment_le (m : Nat) :
    expect (unifDist (Fin m → Bool)) (fun x => (∑ j : Fin m, (boolIndQ (x j) - 1 / 2)) ^ 4) ≤
      3 * (m : ℚ) ^ 2 / 16 := by
  classical
  let U := unifDist (Fin m → Bool)
  let Y : Fin m → (Fin m → Bool) → ℚ := fun j x => boolIndQ (x j) - 1 / 2
  have hY_abs : ∀ j x, |Y j x| = 1 / 2 := fun j x => by dsimp only [Y, boolIndQ]; cases x j <;> norm_num
  have hpow4 : ∀ x, (∑ j : Fin m, Y j x) ^ 4 = ∑ τ : Fin 4 → Fin m, ∏ t : Fin 4, Y (τ t) x := fun x => by
    rw [Finset.sum_pow', Fintype.piFinset_univ]
  have hexp_expand : expect U (fun x => (∑ j : Fin m, Y j x) ^ 4) =
      ∑ τ : Fin 4 → Fin m, expect U (fun x => ∏ t : Fin 4, Y (τ t) x) := by
    simp_rw [hpow4]; unfold expect; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  let Good : Finset (Fin 4 → Fin m) := Finset.univ.filter fun τ =>
    (τ 0 = τ 1 ∧ τ 2 = τ 3) ∨ (τ 0 = τ 2 ∧ τ 1 = τ 3) ∨ (τ 0 = τ 3 ∧ τ 1 = τ 2)
  have hnot_good_zero : ∀ τ : Fin 4 → Fin m, τ ∉ Good →
      expect U (fun x => ∏ t : Fin 4, Y (τ t) x) = 0 := fun τ hnot => by
    have hex_single : ∃ t₀ : Fin 4, ∀ t : Fin 4, t ≠ t₀ → τ t ≠ τ t₀ := by
      refine four_tuple_has_unique τ fun h => hnot ?_
      simpa only [Good, Finset.mem_filter, Finset.mem_univ, true_and] using h
    obtain ⟨t₀, ht₀⟩ := hex_single
    let i₀ := τ t₀
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x => Function.update x i₀ (!x i₀)
        invFun := fun x => Function.update x i₀ (!x i₀)
        left_inv := fun x => funext fun j => by by_cases h : j = i₀ <;> simp [h]
        right_inv := fun x => funext fun j => by by_cases h : j = i₀ <;> simp [h] }
    have hY_flip : ∀ x, Y i₀ (flip x) = -Y i₀ x := fun x => by
      dsimp only [Y, flip, Equiv.coe_fn_mk, boolIndQ]
      rw [Function.update_self]; cases x i₀ <;> norm_num
    have hY_other : ∀ t, t ≠ t₀ → ∀ x, Y (τ t) (flip x) = Y (τ t) x := fun t ht x => by
      dsimp only [Y, flip, Equiv.coe_fn_mk]; rw [Function.update_of_ne (ht₀ t ht)]
    have hneg : expect U (fun x => ∏ t : Fin 4, Y (τ t) x) =
        -expect U (fun x => ∏ t : Fin 4, Y (τ t) x) := by
      unfold expect
      calc ∑ x : Fin m → Bool, U.p x * ∏ t : Fin 4, Y (τ t) x
          = ∑ x : Fin m → Bool, U.p (flip x) * ∏ t : Fin 4, Y (τ t) (flip x) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ x : Fin m → Bool, -(U.p x * ∏ t : Fin 4, Y (τ t) x) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hp : U.p (flip x) = U.p x := rfl
            rw [hp, ← Finset.mul_prod_erase Finset.univ (fun t => Y (τ t) (flip x)) (Finset.mem_univ t₀),
              ← Finset.mul_prod_erase Finset.univ (fun t => Y (τ t) x) (Finset.mem_univ t₀)]
            have h1 : Y (τ t₀) (flip x) = -Y (τ t₀) x := hY_flip x
            have h2 : ∏ t ∈ Finset.univ.erase t₀, Y (τ t) (flip x) =
                ∏ t ∈ Finset.univ.erase t₀, Y (τ t) x :=
              Finset.prod_congr rfl fun t ht => hY_other t (Finset.ne_of_mem_erase ht) x
            rw [h1, h2]; ring
        _ = -(∑ x : Fin m → Bool, U.p x * ∏ t : Fin 4, Y (τ t) x) := by rw [Finset.sum_neg_distrib]
    linarith
  have hterm_le : ∀ τ : Fin 4 → Fin m, expect U (fun x => ∏ t : Fin 4, Y (τ t) x) ≤ 1 / 16 := fun τ => by
    refine le_trans (le_abs_self _) (le_trans (abs_expect_le_rat U _) ?_)
    have hpt : ∀ x, |∏ t : Fin 4, Y (τ t) x| = 1 / 16 := fun x => by
      rw [Finset.abs_prod]; simp_rw [hY_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    simp_rw [hpt, expect_const_rat]; exact le_rfl
  have hGood_card : Good.card ≤ 3 * m ^ 2 := by
    let P1 : Finset (Fin 4 → Fin m) :=
      Finset.univ.image fun p : Fin m × Fin m => ![p.1, p.1, p.2, p.2]
    let P2 : Finset (Fin 4 → Fin m) :=
      Finset.univ.image fun p : Fin m × Fin m => ![p.1, p.2, p.1, p.2]
    let P3 : Finset (Fin 4 → Fin m) :=
      Finset.univ.image fun p : Fin m × Fin m => ![p.1, p.2, p.2, p.1]
    have hsub : Good ⊆ P1 ∪ (P2 ∪ P3) := by
      intro τ hτ
      rcases (Finset.mem_filter.mp hτ).2 with ⟨h01, h23⟩ | ⟨h02, h13⟩ | ⟨h03, h12⟩
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(τ 0, τ 2), Finset.mem_univ _, ?_⟩)
        funext t; fin_cases t <;> simp [h01, h23]
      · refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(τ 0, τ 1), Finset.mem_univ _, ?_⟩))
        funext t; fin_cases t <;> simp [h02, h13]
      · refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(τ 0, τ 1), Finset.mem_univ _, ?_⟩))
        funext t; fin_cases t <;> simp [h03, h12]
    have hc1 : P1.card ≤ m ^ 2 := le_trans Finset.card_image_le (by simp [sq])
    have hc2 : P2.card ≤ m ^ 2 := le_trans Finset.card_image_le (by simp [sq])
    have hc3 : P3.card ≤ m ^ 2 := le_trans Finset.card_image_le (by simp [sq])
    have hu := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
      (add_le_add hc1 (Finset.card_union_le _ _)))
    omega
  rw [hexp_expand, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun τ => τ ∈ Good)]
  have hsum_not : ∑ τ ∈ Finset.univ.filter (fun τ => τ ∉ Good),
      expect U (fun x => ∏ t : Fin 4, Y (τ t) x) = 0 :=
    Finset.sum_eq_zero fun τ hτ => hnot_good_zero τ (Finset.mem_filter.mp hτ).2
  have hfilt : Finset.univ.filter (fun τ => τ ∈ Good) = Good := by ext τ; simp
  rw [hsum_not, add_zero, hfilt]
  calc ∑ τ ∈ Good, expect U (fun x => ∏ t : Fin 4, Y (τ t) x)
      ≤ ∑ _τ ∈ Good, (1 : ℚ) / 16 := Finset.sum_le_sum fun τ _ => hterm_le τ
    _ = (Good.card : ℚ) / 16 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (3 * (m : ℚ) ^ 2) / 16 := div_le_div_of_nonneg_right (by exact_mod_cast hGood_card) (by norm_num)

private theorem foldl_xor_not_init {α : Type} (g : α → Bool) :
    ∀ (l : List α) (b : Bool),
      l.foldl (fun acc x => xor acc (g x)) (!b) = !(l.foldl (fun acc x => xor acc (g x)) b)
  | [], _ => rfl
  | a :: l, b => by
      simp only [List.foldl_cons]
      rw [show (!b ^^ g a) = !(b ^^ g a) from by cases b <;> cases g a <;> rfl]
      exact foldl_xor_not_init g l (b ^^ g a)

/-- **`Proposition 6.3` / `Rev #1 Proposition 7.3` (Inner-Product Small-Bias Counterexample):**
For `m ≥ 1` (`n = 2 * m`), `X` uniform on `IP_n⁻¹(0)` is `n`-wise `(2 ^ (-m))`-biased, while:
1. For `6 ≤ m` (`12 ≤ n`), `distSupp X` is not a `0.49`-hitting set for `B₂`-circuits of size
   `n - 1` or `U₂`-circuits of size `2 * n - 3`.
2. For `9 ≤ m` (`18 ≤ n`), `distSupp X` is not a `0.49`-hitting set for depth-`k` decision trees
   with `k = m + m / 2 + 2 * (Nat.sqrt n + 1)` (and `k ≤ (76 * n) / 100` for `50000 ≤ n`). -/
theorem proposition6_3_ip_smallBias_and_hardness {m : Nat} (hm1 : 1 ≤ m) :
    let n := 2 * m
    let Z : Finset (Fin n → Bool) := Finset.univ.filter fun x => ipBool m x = false
    ∃ hZ : Z.Nonempty,
      let X := unifFinsetDist Z hZ
      IsKWiseEpsBiased X n ((1 : ℚ) / (2 : ℚ) ^ m) ∧
      (6 ≤ m →
        (∃ C : BooleanCircuit n (n - 1),
          (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (C.eval x)) ∧
          ¬ ∃ x ∈ distSupp X, C.eval x = true) ∧
        (∃ C : BooleanCircuit n (2 * n - 3), IsU2Circuit C ∧
          (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (C.eval x)) ∧
          ¬ ∃ x ∈ distSupp X, C.eval x = true)) ∧
      (9 ≤ m → ∃ T : QueryDT n Bool,
        dtDepth T ≤ m + m / 2 + 2 * (Nat.sqrt n + 1) ∧
        (25000 ≤ m → dtDepth T ≤ (76 * n) / 100) ∧
        (49 / 100 : ℚ) < expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (T.eval x)) ∧
        ¬ ∃ x ∈ distSupp X, T.eval x = true) := by
  intro n Z
  let eSplit : (Fin n → Bool) ≃ (Fin m → Bool × Bool) :=
    { toFun := fun x j => (x ⟨j.1, by omega⟩, x ⟨m + j.1, by omega⟩)
      invFun := fun p i => if h : i.1 < m then (p ⟨i.1, h⟩).1 else (p ⟨i.1 - m, by omega⟩).2
      left_inv := fun x => funext fun i => by
        by_cases hi : i.1 < m
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun p => funext fun j => by
        have hnot : ¬ (m + j.1 < m) := by omega
        ext <;> simp [j.isLt, hnot] }
  have hf_sum : ∀ S : Finset (Fin n),
      ∑ x : Fin n → Bool, boolSign (ipBool m x) * chi S x =
        ∏ j : Fin m, ∑ ab : Bool × Bool,
          boolSign (ab.1 && ab.2) *
            ((if (⟨j.1, by omega⟩ : Fin n) ∈ S then boolSign ab.1 else 1) *
             (if (⟨m + j.1, by omega⟩ : Fin n) ∈ S then boolSign ab.2 else 1)) := by
    intro S
    have hpt : ∀ x : Fin n → Bool, boolSign (ipBool m x) * chi S x =
        ∏ j : Fin m, boolSign ((eSplit x j).1 && (eSplit x j).2) *
          ((if (⟨j.1, by omega⟩ : Fin n) ∈ S then boolSign (eSplit x j).1 else 1) *
           (if (⟨m + j.1, by omega⟩ : Fin n) ∈ S then boolSign (eSplit x j).2 else 1)) := fun x => by
      have hip : boolSign (ipBool m x) =
          ∏ j : Fin m, boolSign ((eSplit x j).1 && (eSplit x j).2) := by
        dsimp only [ipBool]
        have h1 := boolSign_foldl_xor (fun j : Fin m => (eSplit x j).1 && (eSplit x j).2)
          (List.finRange m) false
        rw [show boolSign false = 1 from rfl, one_mul] at h1
        change boolSign ((List.finRange m).foldl (fun acc j => xor acc ((eSplit x j).1 && (eSplit x j).2)) false) = _
        rw [h1, ← List.prod_toFinset _ (List.nodup_finRange m)]
        congr 1; ext j; simp [List.mem_finRange]
      have hchi : chi S x = ∏ j : Fin m,
          ((if (⟨j.1, by omega⟩ : Fin n) ∈ S then boolSign (eSplit x j).1 else 1) *
           (if (⟨m + j.1, by omega⟩ : Fin n) ∈ S then boolSign (eSplit x j).2 else 1)) := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
        let A := S.filter fun i : Fin n => i.1 < m; let B := S.filter fun i : Fin n => m ≤ i.1
        have hdisj : Disjoint A B := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
        have hunion : A ∪ B = S := by
          ext i; by_cases h : i.1 < m <;> simp [A, B, h]; omega
        have hA : (∏ j ∈ Finset.univ.filter (fun j : Fin m => (⟨j.1, by omega⟩ : Fin n) ∈ S),
            boolSign (eSplit x j).1) = ∏ i ∈ A, boolSign (x i) := by
          refine Finset.prod_bij (fun j _ => ⟨j.1, by omega⟩)
            (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
            (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := n)) heq))
            (fun i hi => ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        have hB : (∏ j ∈ Finset.univ.filter (fun j : Fin m => (⟨m + j.1, by omega⟩ : Fin n) ∈ S),
            boolSign (eSplit x j).2) = ∏ i ∈ B, boolSign (x i) := by
          refine Finset.prod_bij (fun j _ => ⟨m + j.1, by omega⟩)
            (fun j hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, Nat.le_add_right m j.1⟩)
            (fun _ _ _ _ heq => Fin.ext (by have := congrArg (Fin.val (n := n)) heq; dsimp at this; omega))
            (fun i hi => by
              have hiS := (Finset.mem_filter.mp hi).1; have him := (Finset.mem_filter.mp hi).2
              have hn_i : i.1 < 2 * m := i.isLt
              have hi' : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_of_le him)
              refine ⟨⟨i.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hi']; exact hiS⟩, hi'⟩)
            (fun _ _ => rfl)
        rw [hA, hB, ← Finset.prod_union hdisj, hunion]; rfl
      rw [hip, hchi, ← Finset.prod_mul_distrib]
    simp_rw [hpt]
    rw [Fintype.sum_equiv eSplit _ (fun p => ∏ j : Fin m,
        boolSign ((p j).1 && (p j).2) *
          ((if (⟨j.1, by omega⟩ : Fin n) ∈ S then boolSign (p j).1 else 1) *
           (if (⟨m + j.1, by omega⟩ : Fin n) ∈ S then boolSign (p j).2 else 1))) (fun _ => rfl)]
    exact (Fintype.prod_sum fun (j : Fin m) (ab : Bool × Bool) =>
      boolSign (ab.1 && ab.2) *
        ((if (⟨j.1, by omega⟩ : Fin n) ∈ S then boolSign ab.1 else 1) *
         (if (⟨m + j.1, by omega⟩ : Fin n) ∈ S then boolSign ab.2 else 1))).symm
  have hinner_abs : ∀ (u v : Bool), |∑ ab : Bool × Bool, boolSign (ab.1 && ab.2) *
      ((if u then boolSign ab.1 else 1) * (if v then boolSign ab.2 else 1))| = 2 := fun u v => by
    cases u <;> cases v <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, boolSign]
  have hsum_empty : ∑ x : Fin n → Bool, boolSign (ipBool m x) = (2 : ℚ) ^ m := by
    have h0 := hf_sum ∅
    simp only [chi_empty, mul_one, Finset.notMem_empty, ↓reduceIte] at h0
    have hval : ∑ ab : Bool × Bool, boolSign (ab.1 && ab.2) = 2 := by
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, boolSign]
    rw [h0, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hval]
  have hZ_count : 2 * (Z.card : ℚ) = (2 : ℚ) ^ n + (2 : ℚ) ^ m := by
    have htot : Z.card + (Finset.univ.filter fun x : Fin n → Bool => ipBool m x = true).card = 2 ^ n := by
      have hdisj : Disjoint Z (Finset.univ.filter fun x => ipBool m x = true) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; simp [h1] at h2
      have hunion : Z ∪ Finset.univ.filter (fun x => ipBool m x = true) = Finset.univ := by
        ext x; cases h : ipBool m x <;> simp [Z, h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]; simp
    have hsum_split : (∑ x : Fin n → Bool, boolSign (ipBool m x)) =
        (Z.card : ℚ) - ((Finset.univ.filter fun x : Fin n → Bool => ipBool m x = true).card : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ipBool m x = false)]
      have ha : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ipBool m x = false),
          boolSign (ipBool m x)) = (Z.card : ℚ) :=
        (Finset.sum_congr (g := fun _ => (1 : ℚ)) rfl fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]; rfl).trans (by simp [Z, Finset.sum_const, nsmul_eq_mul])
      have hb_s : Finset.univ.filter (fun x : Fin n → Bool => ¬ ipBool m x = false) =
          Finset.univ.filter (fun x : Fin n → Bool => ipBool m x = true) := by ext x; simp
      have hb : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ ipBool m x = false),
          boolSign (ipBool m x)) =
          -((Finset.univ.filter fun x : Fin n → Bool => ipBool m x = true).card : ℚ) := by
        rw [hb_s]
        exact (Finset.sum_congr (g := fun _ => (-1 : ℚ)) rfl fun x hx => by
          rw [(Finset.mem_filter.mp hx).2]; rfl).trans (by simp [Finset.sum_const, nsmul_eq_mul])
      rw [ha, hb]; ring
    have hc : (Z.card : ℚ) +
        ((Finset.univ.filter fun x : Fin n → Bool => ipBool m x = true).card : ℚ) = (2 : ℚ) ^ n := by
      exact_mod_cast htot
    linarith
  have hZ_ne : Z.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast (by linarith [show (0 : ℚ) < (2 : ℚ) ^ n + (2 : ℚ) ^ m by positivity] :
      (0 : ℚ) < (Z.card : ℚ))
  have hEU_ip : expect (unifDist (Fin n → Bool)) (fun x => boolIndQ (ipBool m x)) =
      1 / 2 - 1 / (2 * (2 : ℚ) ^ m) := by
    have h1 : (fun x : Fin n → Bool => boolIndQ (ipBool m x)) = fun x => (1 - boolSign (ipBool m x)) / 2 :=
      funext fun x => by cases ipBool m x <;> norm_num [boolIndQ, boolSign]
    have hcn : Fintype.card (Fin n → Bool) = 2 ^ n := card_bool_fun n
    rw [h1]; unfold expect
    simp only [unifDist_apply, hcn, ← Finset.mul_sum]
    have hs : (∑ x : Fin n → Bool, (1 - boolSign (ipBool m x)) / 2) =
        ((∑ _x : Fin n → Bool, (1 : ℚ)) - ∑ x : Fin n → Bool, boolSign (ipBool m x)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
    rw [hs, Finset.sum_const, Finset.card_univ, hcn, hsum_empty, nsmul_eq_mul, mul_one]
    have h2n_eq : (2 : ℚ) ^ n = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by dsimp only [n]; rw [two_mul, pow_add]
    push_cast; field_simp [(by positivity : (2 : ℚ) ^ n ≠ 0), (by positivity : (2 : ℚ) ^ m ≠ 0)]
    rw [h2n_eq]; ring
  refine ⟨hZ_ne, fun S hSne _ => ?_, fun hm6 => ?_, fun hm9 => ?_⟩
  · have hsum_S : ∑ x ∈ Z, chi S x =
        (1 / 2 : ℚ) * ∑ x : Fin n → Bool, boolSign (ipBool m x) * chi S x := by
      have h1 : ∑ x : Fin n → Bool, chi S x = 0 := by rw [sum_chi_univ]; simp [hSne]
      have h2 : ∑ x : Fin n → Bool, boolSign (ipBool m x) * chi S x =
          2 * ∑ x ∈ Z, chi S x - ∑ x : Fin n → Bool, chi S x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => ipBool m x = false)]
        have ha : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ipBool m x = false),
            boolSign (ipBool m x) * chi S x) = ∑ x ∈ Z, chi S x :=
          Finset.sum_congr (by ext x; simp [Z]) fun x hx => by
            have hfx : ipBool m x = false := (Finset.mem_filter.mp hx).2
            rw [hfx]; simp [boolSign]
        have hb : (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ ipBool m x = false),
            boolSign (ipBool m x) * chi S x) =
            -(∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ x ∈ Z), chi S x) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr (by ext x; simp [Z]) fun x hx => by
            have hft : ipBool m x = true := Bool.eq_true_of_not_eq_false (by
              have hnz := (Finset.mem_filter.mp hx).2
              simpa [Z] using hnz)
            rw [hft]; simp [boolSign]
        have htot : ∑ x : Fin n → Bool, chi S x =
            ∑ x ∈ Z, chi S x + ∑ x ∈ Finset.univ.filter (fun x => ¬ x ∈ Z), chi S x := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Z)]
          refine congrArg₂ (· + ·) (Finset.sum_congr (by ext x; simp [Z]) fun _ _ => rfl)
            (Finset.sum_congr (by ext x; simp [Z]) fun _ _ => rfl)
        linarith
      linarith
    have hexp : expect (unifFinsetDist Z hZ_ne) (chi S) = (Z.card : ℚ)⁻¹ * ∑ x ∈ Z, chi S x :=
      expect_unifFinsetDist Z hZ_ne (chi S)
    have hf_abs : |∑ x : Fin n → Bool, boolSign (ipBool m x) * chi S x| = (2 : ℚ) ^ m := by
      have hcon : ∀ j : Fin m, |∑ ab : Bool × Bool, boolSign (ab.1 && ab.2) *
          ((if (⟨j.1, by omega⟩ : Fin n) ∈ S then boolSign ab.1 else 1) *
           (if (⟨m + j.1, by omega⟩ : Fin n) ∈ S then boolSign ab.2 else 1))| = 2 := fun j => by
        simpa only [decide_eq_true_eq] using
          hinner_abs (decide ((⟨j.1, by omega⟩ : Fin n) ∈ S))
            (decide ((⟨m + j.1, by omega⟩ : Fin n) ∈ S))
      rw [hf_sum S, Finset.abs_prod]
      simp only [hcon, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hZ_ge : (2 : ℚ) ^ n ≤ 2 * (Z.card : ℚ) := by linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ m by positivity]
    rw [hexp, hsum_S, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (Z.card : ℚ)⁻¹),
      abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2), hf_abs]
    rw [show (Z.card : ℚ)⁻¹ * ((1 / 2 : ℚ) * (2 : ℚ) ^ m) = (2 : ℚ) ^ m / (2 * (Z.card : ℚ)) by ring]
    have h2n_eq : (2 : ℚ) ^ n = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by dsimp only [n]; rw [two_mul, pow_add]
    calc (2 : ℚ) ^ m / (2 * (Z.card : ℚ)) ≤ (2 : ℚ) ^ m / (2 : ℚ) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hZ_ge
      _ = 1 / (2 : ℚ) ^ m := by rw [h2n_eq]; field_simp [(by positivity : (2 : ℚ) ^ m ≠ 0)]
  · let L0 := ipAndLayer m
    let acc0 : Sum (Fin n) (Fin m) := Sum.inr ⟨0, hm1⟩
    let ws : Fin (m - 1) → Sum (Fin n) (Fin m) := fun j => Sum.inr ⟨j.1 + 1, by omega⟩
    have hchain_fold : ∀ x : Fin n → Bool,
        (List.finRange (m - 1)).foldl (fun a j => xor a (L0.evalWire x (Sum.inr (ws j))))
          (L0.evalWire x (Sum.inr acc0)) = ipBool m x := fun x => by
      unfold ipBool
      conv_rhs => rw [finRange_succ_eq hm1, List.foldl_cons, List.foldl_map]
      dsimp only [BooleanCircuit.evalWire, L0, acc0, ws]
      rw [ipAndLayer_evalAt m x hm1, show ∀ b : Bool, (false ^^ b) = b from fun b => by cases b <;> rfl]
      exact list_foldl_congr _ _ _ _ fun a (j : Fin (m - 1)) _ =>
        congrArg (fun v => a ^^ v) (ipAndLayer_evalAt m x (by omega : j.1 + 1 < m))
    have hadv49 : (49 / 100 : ℚ) < 1 / 2 - 1 / (2 * (2 : ℚ) ^ m) := by
      have h64 : (64 : ℚ) ≤ (2 : ℚ) ^ m := by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm6
      have hinv : 1 / (2 * (2 : ℚ) ^ m) ≤ 1 / 128 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have heqB : m + (m - 1) = n - 1 := by dsimp only [n]; omega
    let CB : BooleanCircuit n (n - 1) :=
      cast (congrArg (BooleanCircuit n) heqB) (chainB2Xor L0 acc0 (m - 1) ws)
    have hCB_ev : ∀ x, CB.eval x = ipBool m x := fun x => by
      dsimp only [CB]; rw [eval_cast heqB, chainB2Xor_eval L0 acc0 (m - 1) ws x, hchain_fold x]
    have heqU : m + 3 * (m - 1) = 2 * n - 3 := by dsimp only [n]; omega
    let CU : BooleanCircuit n (2 * n - 3) :=
      cast (congrArg (BooleanCircuit n) heqU) (chainU2Xor L0 acc0 (m - 1) ws)
    have hCU_u2 : IsU2Circuit CU := by
      dsimp only [CU]; rw [isU2_cast heqU]; exact chainU2Xor_isU2 (ipAndLayer_isU2 m) acc0 (m - 1) ws
    have hCU_ev : ∀ x, CU.eval x = ipBool m x := fun x => by
      dsimp only [CU]; rw [eval_cast heqU, chainU2Xor_eval L0 acc0 (m - 1) ws x, hchain_fold x]
    refine ⟨⟨CB, ?_, ?_⟩, ⟨CU, hCU_u2, ?_, ?_⟩⟩
    · simp_rw [hCB_ev]; linarith
    · rintro ⟨x, hx, hcx⟩; rw [distSupp_unifFinsetDist] at hx
      rw [hCB_ev] at hcx; rw [(Finset.mem_filter.mp hx).2] at hcx; cases hcx
    · simp_rw [hCU_ev]; linarith
    · rintro ⟨x, hx, hcx⟩; rw [distSupp_unifFinsetDist] at hx
      rw [hCU_ev] at hcx; rw [(Finset.mem_filter.mp hx).2] at hcx; cases hcx
  · let kmax := m / 2 + 2 * (Nat.sqrt n + 1)
    let T := ipTruncX m kmax m (le_refl m) (fun _ => false)
    have hT_dep : dtDepth T ≤ m + kmax := ipTruncX_depth m (le_refl m) _
    have hT_ev : ∀ z : Fin n → Bool, T.eval z =
        if ((List.finRange m).filter fun j : Fin m => z ⟨j.1, by omega⟩).length ≤ kmax then ipBool m z
        else false := fun z => ipTruncX_eval m (le_refl m) _ z (fun _ ht => by omega)
    refine ⟨T, by dsimp only [kmax] at hT_dep; omega, fun hm25 => ?_, ?_, ?_⟩
    · have h200 : 200 * (Nat.sqrt n + 1) ≤ n := by
        by_contra hlt; rw [not_le] at hlt
        nlinarith [Nat.sqrt_le n, show 50000 ≤ n by omega]
      dsimp only [kmax] at hT_dep; omega
    · let Um := unifDist (Fin m → Bool)
      let hw (x : Fin m → Bool) : Nat := ((List.finRange m).filter x).length
      have hbad4 : probEvent Um (fun x => decide (kmax + 1 ≤ hw x)) ≤ 3 / 1024 := by
        let Y : Fin m → (Fin m → Bool) → ℚ := fun j x => boolIndQ (x j) - 1 / 2
        let f4 (x : Fin m → Bool) : ℚ := (∑ j : Fin m, Y j x) ^ 4
        let c : ℚ := (2 * ((Nat.sqrt n + 1 : Nat) : ℚ)) ^ 4
        have hcpos : 0 < c := by positivity
        have hhw_sum : ∀ x : Fin m → Bool, (∑ j : Fin m, boolIndQ (x j)) = (hw x : ℚ) := fun x => by
          have hgen : ∀ l : List (Fin m), l.Nodup →
              (∑ j ∈ l.toFinset, boolIndQ (x j)) = ((l.filter x).length : ℚ) := fun l hnd => by
            induction l with
            | nil => simp
            | cons a l ih =>
                obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
                have han' : a ∉ l.toFinset := List.mem_toFinset.not.mpr han
                simp only [List.toFinset_cons, Finset.sum_insert han', List.filter_cons, ih hnd']
                cases hxa : x a <;>
                  (simp [boolIndQ, List.length_cons, Nat.cast_add, Nat.cast_one]; try ring)
          have heq := hgen (List.finRange m) (List.nodup_finRange m)
          have htoF : (List.finRange m).toFinset = Finset.univ := by ext j; simp [List.mem_finRange]
          rwa [htoF] at heq
        have hmono : probEvent Um (fun x => decide (kmax + 1 ≤ hw x)) ≤
            probEvent Um (fun x => decide (c ≤ f4 x)) := by
          refine probEvent_mono Um fun x hx => ?_
          rw [decide_eq_true_eq] at hx ⊢
          have hdiff : 2 * ((Nat.sqrt n + 1 : Nat) : ℚ) ≤ ∑ j : Fin m, Y j x := by
            dsimp only [Y]; rw [Finset.sum_sub_distrib, hhw_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hnat : m - 1 ≤ 2 * (m / 2) := by omega
            have hm_q : ((m : ℚ) - 1) ≤ 2 * ((m / 2 : Nat) : ℚ) := by
              rw [← Nat.cast_one, ← Nat.cast_sub hm1]; exact_mod_cast hnat
            have hkx : ((kmax + 1 : Nat) : ℚ) ≤ (hw x : ℚ) := by exact_mod_cast hx
            dsimp only [kmax] at hkx; push_cast at hkx ⊢; linarith
          calc c = (2 * ((Nat.sqrt n + 1 : Nat) : ℚ)) ^ 4 := rfl
            _ ≤ (∑ j : Fin m, Y j x) ^ 4 := pow_le_pow_left₀ (by positivity) hdiff 4
        have hmk := (le_div_iff₀' hcpos).mpr (markov_probEvent Um f4 (fun x => by
          dsimp only [f4]; rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) 2) (c := c))
        have hmom := unif_fourth_moment_le m
        have hsqrt4 : (4 : ℚ) * (m : ℚ) ^ 2 ≤ ((Nat.sqrt n + 1 : Nat) : ℚ) ^ 4 := by
          have hn_lt : (2 * m : Nat) < (Nat.sqrt n + 1) ^ 2 := by
            dsimp only [n]; rw [sq]; exact Nat.lt_succ_sqrt (2 * m)
          have hn_q : 2 * (m : ℚ) ≤ ((Nat.sqrt n + 1 : Nat) : ℚ) ^ 2 := by exact_mod_cast le_of_lt hn_lt
          nlinarith [sq_nonneg ((2 : ℚ) * (m : ℚ)), sq_nonneg ((Nat.sqrt n + 1 : Nat) : ℚ)]
        have hdiv_bd : (3 * (m : ℚ) ^ 2 / 16) / c ≤ 3 / 1024 := by
          dsimp only [c]; rw [div_le_div_iff₀ hcpos (by norm_num)]
          have h1 : (2 * ((Nat.sqrt n + 1 : Nat) : ℚ)) ^ 4 = 16 * ((Nat.sqrt n + 1 : Nat) : ℚ) ^ 4 := by ring
          dsimp only [c]; rw [h1]; linarith
        exact le_trans (le_trans hmono hmk) (le_trans (div_le_div_of_nonneg_right hmom hcpos.le) hdiv_bd)
      have hzero_p : probEvent Um (fun x => decide (x = fun _ => false)) ≤ 1 / 512 := by
        have hp : probEvent Um (fun x => decide (x = fun _ => false)) = (1 : ℚ) / (2 : ℚ) ^ m := by
          unfold probEvent Um unifDist; simp [Fintype.card_pi]
        rw [hp]; exact one_div_le_one_div_of_le (by norm_num)
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm9)
      let GoodX : (Fin m → Bool) → Bool := fun x =>
        decide (hw x ≤ kmax ∧ x ≠ fun _ => false)
      have hGood_prob : (1019 / 1024 : ℚ) ≤ probEvent Um GoodX := by
        have hbad : probEvent Um (fun x => !GoodX x) ≤
            probEvent Um (fun x => decide (kmax + 1 ≤ hw x)) +
            probEvent Um (fun x => decide (x = fun _ => false)) := by
          refine le_trans (probEvent_mono Um fun x hx => ?_) (probEvent_or_le Um _ _)
          simp only [GoodX, Bool.not_eq_true', decide_eq_false_iff_not, not_and, Bool.or_eq_true,
            decide_eq_true_eq] at hx ⊢
          by_cases hle : hw x ≤ kmax
          · right; by_contra hne; exact absurd hne (hx hle)
          · left; omega
        rw [probEvent_compl] at hbad; linarith
      have hpair_eq : expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z)) =
          ∑ x : Fin m → Bool, Um.p x *
            ∑ y : Fin m → Bool, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j))) := by
        let eP : ((Fin m → Bool) × (Fin m → Bool)) ≃ (Fin m → Bool × Bool) :=
          { toFun := fun p j => (p.1 j, p.2 j)
            invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
            left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
        have h1 : expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z)) =
            expect (mapDist (eSplit.symm ∘ eP) (prodDist Um Um)) (fun z => boolIndQ (T.eval z)) := by
          have hpu : prodDist Um Um = unifDist ((Fin m → Bool) × (Fin m → Bool)) := prodDist_unif
          have heq_u : mapDist (eSplit.symm ∘ eP) (unifDist ((Fin m → Bool) × (Fin m → Bool))) =
              unifDist (Fin n → Bool) :=
            mapDist_unif_of_bijective _ (eSplit.symm.bijective.comp eP.bijective)
          rw [hpu, heq_u]
        rw [h1, expect_mapDist, expect_prodDist]; rfl
      have hgood_y : ∀ x : Fin m → Bool, GoodX x = true →
          (∑ y : Fin m → Bool, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j)))) = 1 / 2 := by
        intro x hxg
        obtain ⟨hx_w, hx_ne⟩ := decide_eq_true_eq.mp hxg
        have hex1 : ∃ j₀ : Fin m, x j₀ = true := by
          by_contra hnone; push Not at hnone
          exact hx_ne (funext fun j => Bool.eq_false_iff.mpr (hnone j))
        obtain ⟨j₀, hj₀⟩ := hex1
        have hT_simp : ∀ y : Fin m → Bool,
            T.eval (eSplit.symm fun j => (x j, y j)) = ipBool m (eSplit.symm fun j => (x j, y j)) :=
          fun y => by
            rw [hT_ev]
            have hx_eq : (fun j : Fin m =>
                (eSplit.symm fun r => (x r, y r)) ⟨j.1, by omega⟩) = x :=
              funext fun j => by dsimp only [eSplit]; simp [j.isLt]
            have hle_w : ((List.finRange m).filter fun j : Fin m =>
                (eSplit.symm fun r => (x r, y r)) ⟨j.1, by omega⟩).length ≤ kmax := by
              simpa [hx_eq] using hx_w
            simp only [hle_w, ↓reduceIte]
        let flipY : (Fin m → Bool) ≃ (Fin m → Bool) :=
          { toFun := fun y => Function.update y j₀ (!y j₀)
            invFun := fun y => Function.update y j₀ (!y j₀)
            left_inv := fun y => funext fun j => by by_cases h : j = j₀ <;> simp [h]
            right_inv := fun y => funext fun j => by by_cases h : j = j₀ <;> simp [h] }
        have hip_flip : ∀ y : Fin m → Bool,
            ipBool m (eSplit.symm fun j => (x j, flipY y j)) =
              !(ipBool m (eSplit.symm fun j => (x j, y j))) := fun y => by
          have hterm : ∀ j : Fin m,
              ((eSplit.symm fun r => (x r, flipY y r)) ⟨j.1, by omega⟩ &&
                (eSplit.symm fun r => (x r, flipY y r)) ⟨m + j.1, by omega⟩) =
              if j = j₀ then !(x j₀ && y j₀) else (x j && y j) := fun j => by
            have h1 : (eSplit.symm fun r => (x r, flipY y r)) ⟨j.1, by omega⟩ = x j := by
              dsimp only [eSplit]; simp [j.isLt]
            have h2 : (eSplit.symm fun r => (x r, flipY y r)) ⟨m + j.1, by omega⟩ = flipY y j := by
              have hn : ¬ m + j.1 < m := by omega
              simp only [eSplit, Equiv.coe_fn_symm_mk, hn, ↓reduceDIte]
              rw [show (⟨m + j.1 - m, by omega⟩ : Fin m) = j from Fin.ext (Nat.add_sub_cancel_left m j.1)]
            rw [h1, h2]
            by_cases hj : j = j₀
            · subst hj; simp [flipY, hj₀]
            · simp [flipY, hj]
          have hterm0 : ∀ j : Fin m,
              ((eSplit.symm fun r => (x r, y r)) ⟨j.1, by omega⟩ &&
                (eSplit.symm fun r => (x r, y r)) ⟨m + j.1, by omega⟩) = (x j && y j) := fun j => by
            have hn : ¬ m + j.1 < m := by omega
            simp only [eSplit, Equiv.coe_fn_symm_mk, j.isLt, ↓reduceDIte, hn]
            rw [show (⟨m + j.1 - m, by omega⟩ : Fin m) = j from Fin.ext (Nat.add_sub_cancel_left m j.1)]
          dsimp only [ipBool]
          have hs_gen : ∀ l : List (Fin m), l.Nodup → j₀ ∈ l → ∀ init,
              l.foldl (fun acc j => xor acc (if j = j₀ then !(x j₀ && y j₀) else x j && y j)) init =
              !(l.foldl (fun acc j => xor acc (x j && y j)) init) := by
            intro l hnd hj0 init
            induction l generalizing init with
            | nil => cases hj0
            | cons a l ih =>
                obtain ⟨han, hnd'⟩ := List.nodup_cons.mp hnd
                rcases List.mem_cons.mp hj0 with rfl | hjl
                · have heq_tail : ∀ init', l.foldl (fun acc j =>
                      xor acc (if j = j₀ then !(x j₀ && y j₀) else x j && y j)) init' =
                      l.foldl (fun acc j => xor acc (x j && y j)) init' := fun init' =>
                    list_foldl_congr _ _ l init' fun _ j hj => by
                      have hne : j ≠ j₀ := fun h => han (h ▸ hj); simp [hne]
                  simp only [List.foldl_cons, ↓reduceIte, heq_tail]
                  rw [← foldl_xor_not_init (fun j => x j && y j) l]
                  congr 1; cases init <;> cases x j₀ <;> cases y j₀ <;> rfl
                · have hne : a ≠ j₀ := fun h => han (h ▸ hjl)
                  simp only [List.foldl_cons, hne, ↓reduceIte]; exact ih hnd' hjl _
          have hL : (List.finRange m).foldl (fun acc j => xor acc
                ((eSplit.symm fun r => (x r, flipY y r)) ⟨j.1, by omega⟩ &&
                  (eSplit.symm fun r => (x r, flipY y r)) ⟨m + j.1, by omega⟩)) false =
              (List.finRange m).foldl
                (fun acc j => xor acc (if j = j₀ then !(x j₀ && y j₀) else x j && y j)) false :=
            list_foldl_congr _ _ (List.finRange m) false fun acc j _ => congrArg (xor acc) (hterm j)
          have hR : (List.finRange m).foldl (fun acc j => xor acc
                ((eSplit.symm fun r => (x r, y r)) ⟨j.1, by omega⟩ &&
                  (eSplit.symm fun r => (x r, y r)) ⟨m + j.1, by omega⟩)) false =
              (List.finRange m).foldl (fun acc j => xor acc (x j && y j)) false :=
            list_foldl_congr _ _ (List.finRange m) false fun acc j _ => congrArg (xor acc) (hterm0 j)
          rw [hL, hR, hs_gen (List.finRange m) (List.nodup_finRange m) (List.mem_finRange j₀) false]
        have hsum_pair :
            2 * (∑ y : Fin m → Bool, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j)))) = 1 := by
          have hswap : ∑ y : Fin m → Bool, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j))) =
              ∑ y : Fin m → Bool, Um.p y * boolIndQ (!(T.eval (eSplit.symm fun j => (x j, y j)))) := by
            calc ∑ y, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j)))
                = ∑ y, Um.p (flipY y) * boolIndQ (T.eval (eSplit.symm fun j => (x j, flipY y j))) :=
                  (Equiv.sum_comp flipY _).symm
              _ = _ := Finset.sum_congr rfl fun y _ => by
                  have hp : Um.p (flipY y) = Um.p y := rfl
                  rw [hp, hT_simp (flipY y), hip_flip y, ← hT_simp y]
          have hadd : (∑ y : Fin m → Bool, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j)))) +
              (∑ y : Fin m → Bool, Um.p y * boolIndQ (!(T.eval (eSplit.symm fun j => (x j, y j))))) = 1 := by
            rw [← Finset.sum_add_distrib, ← Um.sum_one]
            refine Finset.sum_congr rfl fun y _ => by
              cases T.eval (eSplit.symm fun j => (x j, y j)) <;> simp [boolIndQ]
          linarith
        linarith
      have htot_ge : (1019 / 2048 : ℚ) ≤ expect (unifDist (Fin n → Bool)) (fun z => boolIndQ (T.eval z)) := by
        rw [hpair_eq]
        calc (1019 / 2048 : ℚ) = (1 / 2) * (1019 / 1024) := by norm_num
          _ ≤ (1 / 2) * probEvent Um GoodX := mul_le_mul_of_nonneg_left hGood_prob (by norm_num)
          _ = ∑ x : Fin m → Bool, if GoodX x = true then Um.p x * (1 / 2) else 0 := by
              unfold probEvent; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by
                split_ifs <;> ring
          _ ≤ ∑ x : Fin m → Bool, Um.p x *
                ∑ y : Fin m → Bool, Um.p y * boolIndQ (T.eval (eSplit.symm fun j => (x j, y j))) := by
              refine Finset.sum_le_sum fun x _ => ?_
              by_cases hx : GoodX x = true
              · simp only [hx, ↓reduceIte, hgood_y x hx]; exact le_rfl
              · simp only [hx, Bool.false_eq_true, ↓reduceIte]
                exact mul_nonneg (Um.nonneg x) (Finset.sum_nonneg fun y _ =>
                  mul_nonneg (Um.nonneg y) (by dsimp only [boolIndQ]; split_ifs <;> norm_num))
      linarith
    · rintro ⟨z, hz, htz⟩; rw [distSupp_unifFinsetDist] at hz
      rw [hT_ev] at htz; split_ifs at htz
      rw [(Finset.mem_filter.mp hz).2] at htz; cases htz

end SmallBiasCounterexamples

/-! ## Section 4: Distribution Padding, Juntas, & Circuit/Tree Prefix Lifting -/

section PaddingAndPrefixLifting

/-- Pad an `m'`-variate distribution `Z` with `n - m'` independent uniform bits (`m' ≤ n`). -/
noncomputable def padBitsDist {m' n : Nat} (_hm : m' ≤ n)
    (Z : NisanZuckermanExtractorCore.Dist (Fin m' → Bool)) :
    NisanZuckermanExtractorCore.Dist (Fin n → Bool) :=
  mapDist (fun p : (Fin m' → Bool) × (Fin (n - m') → Bool) =>
      fun i : Fin n => if h : i.1 < m' then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - m', by omega⟩)
    (prodDist Z (unifDist (Fin (n - m') → Bool)))

/-- Padding an `m'`-wise `γ`-biased distribution with independent uniform tail bits preserves
`n`-wise `γ`-bias. -/
theorem padBitsDist_bias {m' n : Nat} (hm : m' ≤ n)
    {Z : NisanZuckermanExtractorCore.Dist (Fin m' → Bool)} {γ : ℚ}
    (hγ0 : 0 ≤ γ) (hZ : IsKWiseEpsBiased Z m' γ) : IsKWiseEpsBiased (padBitsDist hm Z) n γ := by
  intro S hSne _
  let merge : (Fin m' → Bool) × (Fin (n - m') → Bool) → Fin n → Bool := fun p i =>
    if h : i.1 < m' then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - m', by omega⟩
  change |expect (mapDist merge (prodDist Z (unifDist (Fin (n - m') → Bool)))) (chi S)| ≤ γ
  rw [expect_mapDist, expect_prodDist]
  by_cases htail : ∃ i₀ ∈ S, m' ≤ i₀.1
  · obtain ⟨i₀, hi0S, hi0m⟩ := htail
    let j₀ : Fin (n - m') := ⟨i₀.1 - m', by omega⟩
    have hsum_v : ∀ u : Fin m' → Bool,
        ∑ v : Fin (n - m') → Bool, (unifDist (Fin (n - m') → Bool)).p v * chi S (merge (u, v)) = 0 :=
      fun u => by
        let flipV : (Fin (n - m') → Bool) ≃ (Fin (n - m') → Bool) :=
          { toFun := fun v => Function.update v j₀ (!v j₀)
            invFun := fun v => Function.update v j₀ (!v j₀)
            left_inv := fun v => funext fun j => by by_cases h : j = j₀ <;> simp [h]
            right_inv := fun v => funext fun j => by by_cases h : j = j₀ <;> simp [h] }
        have hneg : (∑ v : Fin (n - m') → Bool, (unifDist _).p v * chi S (merge (u, v))) =
            -(∑ v : Fin (n - m') → Bool, (unifDist _).p v * chi S (merge (u, v))) := calc
          _ = ∑ v, (unifDist _).p (flipV v) * chi S (merge (u, flipV v)) := (Equiv.sum_comp flipV _).symm
          _ = ∑ v, -((unifDist _).p v * chi S (merge (u, v))) := Finset.sum_congr rfl fun v _ => by
              have hm_up : merge (u, flipV v) = Function.update (merge (u, v)) i₀ (!(merge (u, v) i₀)) := by
                funext i; dsimp only [merge, flipV, Equiv.coe_fn_mk]
                by_cases hi : i = i₀
                · rw [hi]; simp [show ¬ i₀.1 < m' by omega, j₀]
                · rw [Function.update_of_ne hi]; by_cases him : i.1 < m'
                  · simp [him]
                  · have hjne : (⟨i.1 - m', by omega⟩ : Fin (n - m')) ≠ j₀ := fun e =>
                      hi (Fin.ext (by have := congrArg Fin.val e; dsimp [j₀] at this; omega))
                    simp [him, Function.update_of_ne hjne]
              rw [show (unifDist _).p (flipV v) = (unifDist _).p v from rfl, hm_up,
                chi_update_not hi0S (merge (u, v))]; ring
          _ = -(∑ v : Fin (n - m') → Bool, (unifDist (Fin (n - m') → Bool)).p v *
              chi S (merge (u, v))) := by rw [Finset.sum_neg_distrib]
        linarith
    simp_rw [hsum_v, mul_zero, Finset.sum_const_zero, abs_zero]; exact hγ0
  · push Not at htail
    let S' : Finset (Fin m') := Finset.univ.filter fun j => (⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : Fin n) ∈ S
    have hSne' : S' ≠ ∅ := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      exact Finset.nonempty_iff_ne_empty.mp ⟨⟨i.1, htail i hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hchi_eq : ∀ u v, chi S (merge (u, v)) = chi S' u := fun u v => by
      unfold chi
      refine Finset.prod_bij (fun i hi => ⟨i.1, htail i hi⟩)
        (fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := m')) heq))
        (fun j hj => ⟨⟨j.1, lt_of_lt_of_le j.isLt hm⟩, (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
        (fun i hi => by simp [merge, htail i hi])
    have heq_exp : (∑ u : Fin m' → Bool, Z.p u *
        ∑ v : Fin (n - m') → Bool, (unifDist _).p v * chi S (merge (u, v))) = expect Z (chi S') := by
      unfold expect; refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [hchi_eq u, ← Finset.sum_mul, (unifDist (Fin (n - m') → Bool)).sum_one, one_mul]
    rw [heq_exp]; exact hZ S' hSne' (by simpa using Finset.card_le_univ S')

/-- Projection of any element in `distSupp (padBitsDist hm Z)` onto the first `m'` bits lies in
`distSupp Z`. -/
theorem mem_distSupp_padBitsDist {m' n : Nat} (hm : m' ≤ n)
    {Z : NisanZuckermanExtractorCore.Dist (Fin m' → Bool)}
    {x : Fin n → Bool} (hx : x ∈ distSupp (padBitsDist hm Z)) :
    (fun j : Fin m' => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) ∈ distSupp Z := by
  simp only [distSupp, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hx ⊢
  intro hZ0; apply hx; unfold padBitsDist mapDist; dsimp only
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with heq
  · have hp1 : p.1 = fun j : Fin m' => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩ := funext fun j => by
      simpa [j.isLt] using congrFun heq ⟨j.1, lt_of_lt_of_le j.isLt hm⟩
    rw [prodDist_apply, hp1, hZ0, zero_mul]
  · rfl

/-- Expectation over `unifDist (Fin n → Bool)` of a function depending only on the first `m'` bits
equals its expectation over `unifDist (Fin m' → Bool)`. -/
theorem expect_unif_prefix {m' n : Nat} (hm : m' ≤ n) (g : (Fin m' → Bool) → ℚ) :
    expect (unifDist (Fin n → Bool)) (fun x => g (fun j : Fin m' => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)) =
      expect (unifDist (Fin m' → Bool)) g := by
  let merge : (Fin m' → Bool) × (Fin (n - m') → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun p i => if h : i.1 < m' then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - m', by omega⟩
      invFun := fun x => (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩, fun j => x ⟨m' + j.1, by omega⟩)
      left_inv := fun ⟨u, v⟩ => by
        ext j
        · simp [j.isLt]
        · have hn : ¬ m' + j.1 < m' := by omega
          simp only [hn, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun x => funext fun i => by
        by_cases hi : i.1 < m'
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega }
  have hu : mapDist merge (prodDist (unifDist (Fin m' → Bool)) (unifDist (Fin (n - m') → Bool))) =
      unifDist (Fin n → Bool) := by
    rw [prodDist_unif]; exact mapDist_unif_of_bijective merge merge.bijective
  rw [← hu, expect_mapDist, expect_prodDist]; unfold expect
  refine Finset.sum_congr rfl fun u _ => ?_
  have heq : ∀ v, g (fun j => merge (u, v) ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) = g u := fun v => by
    congr 1; funext j; dsimp only [merge]; simp [j.isLt]
  simp_rw [heq, ← Finset.sum_mul, (unifDist (Fin (n - m') → Bool)).sum_one, one_mul]

/-- Compile a junta on list `l : List (Fin n)` into a `QueryDT n Bool` of depth at most `l.length`. -/
def juntaToQueryDTAux {n : Nat} (f : (Fin n → Bool) → Bool) :
    List (Fin n) → (Fin n → Bool) → QueryDT n Bool
  | [], acc => .leaf (f acc)
  | i :: is, acc => .branch i fun b => juntaToQueryDTAux f is (Function.update acc i b)

/-- Depth of `juntaToQueryDTAux f l acc` is at most `l.length`. -/
theorem juntaToQueryDTAux_depth {n : Nat} (f : (Fin n → Bool) → Bool)
    (l : List (Fin n)) (acc : Fin n → Bool) : dtDepth (juntaToQueryDTAux f l acc) ≤ l.length := by
  induction l generalizing acc with
  | nil => simp [juntaToQueryDTAux, dtDepth]
  | cons i is ih =>
      dsimp only [juntaToQueryDTAux, dtDepth, List.length_cons]
      have h0 := ih (Function.update acc i false); have h1 := ih (Function.update acc i true); omega

/-- Evaluation of `juntaToQueryDTAux f l acc` reads `x` on `l` and falls back to `acc` elsewhere. -/
theorem juntaToQueryDTAux_eval {n : Nat} (f : (Fin n → Bool) → Bool)
    (l : List (Fin n)) (acc x : Fin n → Bool) :
    (juntaToQueryDTAux f l acc).eval x = f (fun j => if j ∈ l then x j else acc j) := by
  induction l generalizing acc with
  | nil => simp [juntaToQueryDTAux, PNP.QueryTFNP.QueryDT.eval]
  | cons i is ih =>
      simp only [juntaToQueryDTAux, PNP.QueryTFNP.QueryDT.eval, ih]
      congr 1; funext j; by_cases hjs : j ∈ is <;> by_cases hji : j = i <;>
        simp [List.mem_cons, hjs, hji, Function.update]

/-- Pad a `BooleanCircuit n s₁` to size `s₂ ≥ s₁` (assuming `1 ≤ n`) with dummy constant gates. -/
def padCircuit {n s₁ s₂ : Nat} (hn : 1 ≤ n) (h : s₁ ≤ s₂)
    (C : BooleanCircuit n s₁) : BooleanCircuit n s₂ where
  gates t :=
    if ht : t.1 < s₁ then C.gates ⟨t.1, ht⟩ else (Sum.inl ⟨0, hn⟩, Sum.inl ⟨0, hn⟩, fun _ _ => false)
  output := C.output.map id (Sum.map id fun j => ⟨j.1, lt_of_lt_of_le j.isLt h⟩)

private theorem evalAt_padCircuit_lt {n s₁ s₂ : Nat} (hn : 1 ≤ n) (h : s₁ ≤ s₂)
    (C : BooleanCircuit n s₁) (x : Fin n → Bool) :
    ∀ t : Nat, t < s₁ → (padCircuit hn h C).evalAt x t = C.evalAt x t := by
  intro t; induction t using Nat.strong_induction_on with | h t ih =>
    intro ht; have ht' := lt_of_lt_of_le ht h
    rw [BooleanCircuit.evalAt, BooleanCircuit.evalAt]
    simp only [ht', ↓reduceDIte, ht]
    dsimp only [padCircuit]; simp only [ht, ↓reduceDIte]
    refine congr (congrArg (C.gates ⟨t, ht⟩).2.2 ?_) ?_
    · cases (C.gates ⟨t, ht⟩).1 with | inl _ => rfl | inr j => exact ih j.1 j.isLt (lt_trans j.isLt ht)
    · cases (C.gates ⟨t, ht⟩).2.1 with | inl _ => rfl | inr j => exact ih j.1 j.isLt (lt_trans j.isLt ht)

/-- Padding a circuit preserves evaluation on every input. -/
theorem eval_padCircuit {n s₁ s₂ : Nat} (hn : 1 ≤ n) (h : s₁ ≤ s₂)
    (C : BooleanCircuit n s₁) (x : Fin n → Bool) : (padCircuit hn h C).eval x = C.eval x := by
  unfold BooleanCircuit.eval
  have hc : (padCircuit hn h C).output =
      C.output.map id (Sum.map id fun j => ⟨j.1, lt_of_lt_of_le j.isLt h⟩) := rfl
  rw [hc]
  cases ho : C.output with
  | inl _ => rfl
  | inr w =>
      cases w with
      | inl _ => rfl
      | inr j => exact evalAt_padCircuit_lt hn h C x j.1 j.isLt

/-- Padding a `U₂` circuit with constant-false gates preserves `IsU2Circuit`. -/
theorem isU2_padCircuit {n s₁ s₂ : Nat} (hn : 1 ≤ n) (h : s₁ ≤ s₂)
    {C : BooleanCircuit n s₁} (hC : IsU2Circuit C) : IsU2Circuit (padCircuit hn h C) := fun t => by
  dsimp only [padCircuit]; by_cases ht : t.1 < s₁
  · simp only [ht, ↓reduceDIte]; exact hC ⟨t.1, ht⟩
  · simp only [ht, ↓reduceDIte]; rintro (heq | heq)
    · exact Bool.false_ne_true (by simpa using congrFun (congrFun heq true) false)
    · exact Bool.false_ne_true (by simpa using congrFun (congrFun heq false) false)

/-- Lift an `m'`-input circuit `C` to `n ≥ m'` inputs by reading only the first `m'` variables. -/
def liftCircuitPrefix {m' n s : Nat} (hm : m' ≤ n) (C : BooleanCircuit m' s) :
    BooleanCircuit n s where
  gates t := let g := C.gates t
    (Sum.map (fun i => ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) id g.1,
     Sum.map (fun i => ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) id g.2.1, g.2.2)
  output := C.output.map id (Sum.map (fun i => ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) id)

private theorem evalAt_liftCircuitPrefix {m' n s : Nat} (hm : m' ≤ n) (C : BooleanCircuit m' s)
    (x : Fin n → Bool) : ∀ t : Nat, t < s →
    (liftCircuitPrefix hm C).evalAt x t = C.evalAt (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) t := by
  intro t; induction t using Nat.strong_induction_on with | h t ih =>
    intro ht
    rw [BooleanCircuit.evalAt, BooleanCircuit.evalAt]
    simp only [ht, ↓reduceDIte]
    dsimp only [liftCircuitPrefix]
    refine congr (congrArg (C.gates ⟨t, ht⟩).2.2 ?_) ?_
    · cases (C.gates ⟨t, ht⟩).1 with | inl _ => rfl | inr j => exact ih j.1 j.isLt (lt_trans j.isLt ht)
    · cases (C.gates ⟨t, ht⟩).2.1 with | inl _ => rfl | inr j => exact ih j.1 j.isLt (lt_trans j.isLt ht)

/-- Evaluation of `liftCircuitPrefix hm C` on `x` equals `C.eval` on the `m'`-bit prefix of `x`. -/
theorem eval_liftCircuitPrefix {m' n s : Nat} (hm : m' ≤ n) (C : BooleanCircuit m' s)
    (x : Fin n → Bool) :
    (liftCircuitPrefix hm C).eval x = C.eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) := by
  unfold BooleanCircuit.eval
  have hc : (liftCircuitPrefix hm C).output =
      C.output.map id (Sum.map (fun i => ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) id) := rfl
  rw [hc]
  cases ho : C.output with
  | inl _ => rfl
  | inr w =>
      cases w with
      | inl _ => rfl
      | inr j => exact evalAt_liftCircuitPrefix hm C x j.1 j.isLt

/-- Lift an `m'`-variate decision tree `T` to `n ≥ m'` variables by querying the prefix `Fin m'`. -/
def liftQueryDTPrefix {m' n : Nat} (hm : m' ≤ n) : QueryDT m' Bool → QueryDT n Bool
  | .leaf b => .leaf b
  | .branch i f => .branch ⟨i.1, lt_of_lt_of_le i.isLt hm⟩ fun b => liftQueryDTPrefix hm (f b)

/-- Prefix lifting preserves `dtDepth`. -/
theorem dtDepth_liftQueryDTPrefix {m' n : Nat} (hm : m' ≤ n) (T : QueryDT m' Bool) :
    dtDepth (liftQueryDTPrefix hm T) = dtDepth T := by
  induction T with | leaf _ => rfl | branch _ _ ih => simp [liftQueryDTPrefix, dtDepth, ih]

/-- Evaluation of `liftQueryDTPrefix hm T` on `x` equals `T.eval` on the `m'`-bit prefix of `x`. -/
theorem eval_liftQueryDTPrefix {m' n : Nat} (hm : m' ≤ n) (T : QueryDT m' Bool)
    (x : Fin n → Bool) :
    (liftQueryDTPrefix hm T).eval x = T.eval (fun j => x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) := by
  induction T with
  | leaf _ => rfl
  | branch _ _ ih => simp [liftQueryDTPrefix, PNP.QueryTFNP.QueryDT.eval, ih]

end PaddingAndPrefixLifting

end PNP.HL25SmallBiasBarrierBase
