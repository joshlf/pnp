/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.GKW21B2CircuitRewiringCore
import PNP.NearMaxCircuitAndLinearBounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# GKW '21 Unbounded-Depth `B_2` Circuit Depth Reductions (`Lemma 1.3`, `Thm 4.4`, `Thm 1.1`, `Remark 4.5`)

Formalizes the unbounded-depth `B_2` circuit depth reductions of Alexander Golovnev,
Alexander S. Kulikov, and R. Ryan Williams (*ITCS 2021*, `arXiv:1811.04828`):

1. **Depth-3 Models & `Remark 4.5` (`Section 1`):** Defines `OrAndCircCircuit` (`OR_p ◦ AND_q ◦ C(r)`)
   and `Depth3OrKCNF` (`OR_p ◦ AND_q ◦ OR_k`), proves `Remark 4.5` (disjoint OR equals integer
   `SUM` over `{0, 1}`), proves the CNF conversion bridge `orAndCirc_to_depth3OrKCNF`, and proves
   **`Lemma 1.3`** (every size-`s` `B_2` circuit is a disjoint OR of at most `2^⌈s/3⌉` `B_2`
   formulas of size `≤ s`, strictly `< s` whenever not already a formula).
2. **Depth-Chain & Cascaded Elimination Helpers (`Section 2`):** Extracts a backwards depth-`1..5`
   chain avoiding the output gate when `wireDepth(jOut) ≥ 5`, solves XOR-type gates for Case 2.1,
   and proves closed-prefix unused-gate elimination for `Lemma 1.3`.
3. **Repaired `Theorem 4.4` & `Theorem 1.1` (`Section 3`):**
   - Pure-`Nat` binomial proof of the `(s - 3, s - 5)` recurrence `(p0 + p1)^39 ≤ 2^(10*s)` via
     the rational split `10/17 + 7/17 = 1` (`17^13 ≤ 2^10 * 10^13`, `17^13 ≤ 103000 * 7^13`,
     `103000^3 ≤ 2^50`), bypassing the paper's ceiling-in-IH bug (falsified here at `s = 7, 11,
     15, 19, 23, 27, 31, 35, 39` and every `s = 39k`, `k ≥ 1`).
   - Repaired **`Theorem 4.4(1)`**: disjoint `OR_{2^⌈s/2⌉} ◦ AND_{⌊s/2⌋ + 1} ◦ C(1)` with total
     `2`-CNF clause cost `≤ s + 1`.
   - Repaired **`Theorem 4.4(2)`**: for all `s ≥ 1`, disjoint `OR_p ◦ AND_{⌈s/3⌉} ◦ C(15)` with
     `p^39 ≤ 2^(10 * s)` (hence `p ≤ 2^⌈10*s/39⌉`), covering all 5 cases (`1.1, 1.2, 2.1, 2.2.1,
     2.2.2`) with the repaired `wireDepth(jOut) ≤ 4 → size ≤ 15` base case.
   - Repaired **`Theorem 1.1`**: (1) disjoint `OR_{2^⌈s/2⌉} ◦ AND_{s + 1} ◦ OR_2` for all `s`;
     (2) disjoint `OR_p ◦ AND_{2^14 * s} ◦ OR_16` with `p^39 ≤ 2^(10 * s)` for all `s ≥ 1`.
4. **Sharpness & Errata Refutations (`Section 4`):** Proves the isolated-input clause lower bound
   (`cnf.length ≥ n` for any CNF accepting an isolated `1`-input on `n` bits), refuting both
   the paper's `AND_{⌈s/2⌉} ◦ C(1)` claim in `Thm 4.4(1)` at `s = 2` (`(x_0 ∧ x_1) ⊕ x_2`) and
   its `AND_s ◦ OR_2` claim in `Thm 1.1(1)` at `s = 1`, `s = 2`, and every `s ≥ 1` (showing our
   `s + 1` repair is exact for all `s`).
-/

namespace PNP.GKW21UnboundedDepth3ReductionCore

open PNP.NearMaxCircuitAndLinearBounds
open PNP.GKW21B2CircuitRewiringCore

/-! ### Section 1: Depth-3 Models, `Remark 4.5` (Disjoint OR = Integer `SUM`), & `Lemma 1.3` -/

/-- An `OR_p ◦ AND_q ◦ C(r)` circuit represented as a list of `p` branches, where each branch is
a conjunction (`AND`) of `B2Circuit` subcircuits. -/
abbrev OrAndCircCircuit := List (List B2Circuit)

/-- Evaluate a single `AND` branch of `B2Circuit` subcircuits on `z`. -/
def OrAndCircCircuit.evalBranch (branch : List B2Circuit) (z : Word) : Bool :=
  branch.all fun C => C.eval z

/-- Evaluate an `OrAndCircCircuit` on `z` as the disjunction (`OR`) of its branches. -/
def OrAndCircCircuit.eval (Φ : OrAndCircCircuit) (z : Word) : Bool :=
  Φ.any fun b => OrAndCircCircuit.evalBranch b z

/-- Integer sum of `{0, 1}` branch evaluations (`SUM` gate over the integers, `Remark 4.5`). -/
def OrAndCircCircuit.sumEval (Φ : OrAndCircCircuit) (z : Word) : Nat :=
  (Φ.map fun b => if OrAndCircCircuit.evalBranch b z then 1 else 0).sum

/-- Disjointness predicate (`Remark 4.5`): on every `n`-bit input `z`, at most one branch
evaluates to `true`. -/
def OrAndCircCircuit.IsDisjoint (Φ : OrAndCircCircuit) (n : Nat) : Prop :=
  ∀ z : Word, z.length = n → Φ.sumEval z ≤ 1

/-- Parameter specification for `OR_p ◦ AND_q ◦ C(r)` on `n` input variables. -/
def OrAndCircCircuit.HasParams (Φ : OrAndCircCircuit) (n p q r : Nat) : Prop :=
  Φ.length ≤ p ∧
  ∀ b ∈ Φ, b.length ≤ q ∧ ∀ C ∈ b, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ r

/-- Branch `2`-CNF clause-cost weight: a size-`0` circuit converts to `≤ 1` clause, while a
size-`1` circuit converts to `≤ 2` clauses. -/
def branchCnfCost1 (b : List B2Circuit) : Nat :=
  (b.map fun C => if C.size = 0 then 1 else 2).sum

/-- Sum evaluation of a list of branches is positive iff at least one branch evaluates to `true`. -/
theorem OrAndCircCircuit.sumEval_pos_iff (Φ : OrAndCircCircuit) (z : Word) :
    0 < Φ.sumEval z ↔ Φ.eval z = true := by
  induction Φ with
  | nil => simp [OrAndCircCircuit.sumEval, OrAndCircCircuit.eval]
  | cons b bs ih =>
      rw [show OrAndCircCircuit.sumEval (b :: bs) z =
            (if OrAndCircCircuit.evalBranch b z then 1 else 0) + OrAndCircCircuit.sumEval bs z from rfl,
          show OrAndCircCircuit.eval (b :: bs) z =
            (OrAndCircCircuit.evalBranch b z || OrAndCircCircuit.eval bs z) from rfl]
      cases OrAndCircCircuit.evalBranch b z
      · simpa using ih
      · simp

/-- **`Remark 4.5` (`OrAndCircCircuit` form):** When an `OR_p ◦ AND_q ◦ C(r)` circuit is disjoint,
its top `OR` gate agrees identically with an integer `SUM` gate on all `n`-bit inputs. -/
theorem gkw21_remark_4_5_orAndCirc {Φ : OrAndCircCircuit} {n : Nat}
    (hdisj : Φ.IsDisjoint n) (z : Word) (hz : z.length = n) :
    Φ.sumEval z = if Φ.eval z then 1 else 0 := by
  have hle := hdisj z hz
  have hpos := Φ.sumEval_pos_iff z
  cases hev : Φ.eval z with
  | true =>
      have : 0 < Φ.sumEval z := hpos.mpr hev
      simp only [↓reduceIte]; omega
  | false =>
      have : ¬ 0 < Φ.sumEval z := fun h => by rw [hpos.mp h] at hev; cases hev
      simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Prepend a guarding `B2Circuit` `G` to every branch of an `OrAndCircCircuit`. -/
def OrAndCircCircuit.prependGate (G : B2Circuit) (Φ : OrAndCircCircuit) : OrAndCircCircuit :=
  Φ.map fun b => G :: b

/-- `prependGate` multiplies `eval` by `G.eval z`. -/
theorem OrAndCircCircuit.prependGate_eval (G : B2Circuit) (Φ : OrAndCircCircuit) (z : Word) :
    (Φ.prependGate G).eval z = (G.eval z && Φ.eval z) := by
  induction Φ with
  | nil => simp [OrAndCircCircuit.prependGate, OrAndCircCircuit.eval]
  | cons b bs ih =>
      rw [show OrAndCircCircuit.eval (OrAndCircCircuit.prependGate G (b :: bs)) z =
            ((G.eval z && OrAndCircCircuit.evalBranch b z) ||
              OrAndCircCircuit.eval (OrAndCircCircuit.prependGate G bs) z) from rfl,
          show OrAndCircCircuit.eval (b :: bs) z =
            (OrAndCircCircuit.evalBranch b z || OrAndCircCircuit.eval bs z) from rfl, ih]
      cases G.eval z <;> simp

/-- `prependGate` zeros `sumEval` whenever `G.eval z = false` and preserves it when `true`. -/
theorem OrAndCircCircuit.prependGate_sumEval (G : B2Circuit) (Φ : OrAndCircCircuit) (z : Word) :
    (Φ.prependGate G).sumEval z = if G.eval z then Φ.sumEval z else 0 := by
  induction Φ with
  | nil => simp [OrAndCircCircuit.prependGate, OrAndCircCircuit.sumEval]
  | cons b bs ih =>
      rw [show OrAndCircCircuit.sumEval (OrAndCircCircuit.prependGate G (b :: bs)) z =
            (if G.eval z && OrAndCircCircuit.evalBranch b z then 1 else 0) +
            OrAndCircCircuit.sumEval (OrAndCircCircuit.prependGate G bs) z from rfl,
          show OrAndCircCircuit.sumEval (b :: bs) z =
            (if OrAndCircCircuit.evalBranch b z then 1 else 0) + OrAndCircCircuit.sumEval bs z from rfl, ih]
      cases G.eval z <;> simp

/-- Append additivity of `OrAndCircCircuit.eval`. -/
theorem OrAndCircCircuit.append_eval (Φ₀ Φ₁ : OrAndCircCircuit) (z : Word) :
    (Φ₀ ++ Φ₁).eval z = (Φ₀.eval z || Φ₁.eval z) := by
  simp [OrAndCircCircuit.eval, List.any_append]

/-- Append additivity of `OrAndCircCircuit.sumEval`. -/
theorem OrAndCircCircuit.append_sumEval (Φ₀ Φ₁ : OrAndCircCircuit) (z : Word) :
    (Φ₀ ++ Φ₁).sumEval z = Φ₀.sumEval z + Φ₁.sumEval z := by
  simp [OrAndCircCircuit.sumEval, List.map_append, List.sum_append]

/-- **Mutually Exclusive Split Combinator:** Combines two disjoint reductions `Φ₀` (valid when
`w = false`) and `Φ₁` (valid when `w = true`) guarded by complementary subcircuits `G₀, G₁`
(`G₀.eval z = !w`, `G₁.eval z = w`) into a single disjoint reduction. -/
theorem disjoint_split_combine {n : Nat} {G₀ G₁ : B2Circuit} {Φ₀ Φ₁ : OrAndCircCircuit}
    {val f_out : Word → Bool}
    (hG₀ : ∀ z, z.length = n → G₀.eval z = !(val z))
    (hG₁ : ∀ z, z.length = n → G₁.eval z = val z)
    (hd₀ : Φ₀.IsDisjoint n) (hd₁ : Φ₁.IsDisjoint n)
    (he₀ : ∀ z, z.length = n → val z = false → Φ₀.eval z = f_out z)
    (he₁ : ∀ z, z.length = n → val z = true → Φ₁.eval z = f_out z) :
    let Φ := Φ₀.prependGate G₀ ++ Φ₁.prependGate G₁
    Φ.length = Φ₀.length + Φ₁.length ∧
    Φ.IsDisjoint n ∧
    ∀ z, z.length = n → Φ.eval z = f_out z := by
  dsimp only
  refine ⟨by simp [OrAndCircCircuit.prependGate], ?_, ?_⟩
  · intro z hz
    rw [OrAndCircCircuit.append_sumEval, OrAndCircCircuit.prependGate_sumEval,
      OrAndCircCircuit.prependGate_sumEval, hG₀ z hz, hG₁ z hz]
    cases val z
    · simpa using hd₀ z hz
    · simpa using hd₁ z hz
  · intro z hz
    rw [OrAndCircCircuit.append_eval, OrAndCircCircuit.prependGate_eval,
      OrAndCircCircuit.prependGate_eval, hG₀ z hz, hG₁ z hz]
    cases hv : val z
    · simpa using he₀ z hz hv
    · simpa using he₁ z hz hv

/-- A depth-3 `OR_p ◦ AND_q ◦ OR_k` circuit represented as a list of `B2CNF` formulas. -/
abbrev Depth3OrKCNF := List B2CNF

/-- Evaluate a `Depth3OrKCNF` circuit on `z` as the disjunction (`OR`) of its `k`-CNFs. -/
def Depth3OrKCNF.eval (Ψ : Depth3OrKCNF) (z : Word) : Bool :=
  Ψ.any fun cnf => cnf.eval z

/-- Integer `SUM` gate evaluation of a `Depth3OrKCNF` circuit (`Remark 4.5`). -/
def Depth3OrKCNF.sumEval (Ψ : Depth3OrKCNF) (z : Word) : Nat :=
  (Ψ.map fun cnf => if cnf.eval z then 1 else 0).sum

/-- Disjointness predicate for `Depth3OrKCNF` (`Remark 4.5`). -/
def Depth3OrKCNF.IsDisjoint (Ψ : Depth3OrKCNF) (n : Nat) : Prop :=
  ∀ z : Word, z.length = n → Ψ.sumEval z ≤ 1

/-- Parameter specification for `OR_p ◦ AND_q ◦ OR_k` on `n` input variables. -/
def Depth3OrKCNF.HasParams (Ψ : Depth3OrKCNF) (n p q k : Nat) : Prop :=
  Ψ.length ≤ p ∧ ∀ cnf ∈ Ψ, cnf.HasParams n q k

/-- Positive `sumEval` iff `eval = true` for `Depth3OrKCNF`. -/
theorem Depth3OrKCNF.sumEval_pos_iff (Ψ : Depth3OrKCNF) (z : Word) :
    0 < Ψ.sumEval z ↔ Ψ.eval z = true := by
  induction Ψ with
  | nil => simp [Depth3OrKCNF.sumEval, Depth3OrKCNF.eval]
  | cons c cs ih =>
      rw [show Depth3OrKCNF.sumEval (c :: cs) z = (if c.eval z then 1 else 0) + Depth3OrKCNF.sumEval cs z from rfl,
          show Depth3OrKCNF.eval (c :: cs) z = (c.eval z || Depth3OrKCNF.eval cs z) from rfl]
      cases c.eval z
      · simpa using ih
      · simp

/-- **`Remark 4.5` (`Depth3OrKCNF` form):** For any disjoint `OR_p ◦ AND_q ◦ OR_k` circuit, the
top `OR` gate computes the exact integer `SUM` of its constituent `k`-CNFs on all `n`-bit inputs. -/
theorem gkw21_remark_4_5_depth3OrKCNF {Ψ : Depth3OrKCNF} {n : Nat}
    (hdisj : Ψ.IsDisjoint n) (z : Word) (hz : z.length = n) :
    Ψ.sumEval z = if Ψ.eval z then 1 else 0 := by
  have hle := hdisj z hz
  have hpos := Ψ.sumEval_pos_iff z
  cases hev : Ψ.eval z with
  | true =>
      have : 0 < Ψ.sumEval z := hpos.mpr hev
      simp only [↓reduceIte]; omega
  | false =>
      have : ¬ 0 < Ψ.sumEval z := fun h => by rw [hpos.mp h] at hev; cases hev
      simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Convert a single `AND` branch of size-`≤ r` `B2Circuit`s into a single `(r + 1)`-CNF with at
most `branch.length * 2 ^ r` clauses, agreeing on all `n`-bit inputs. -/
theorem branch_to_cnf {n r : Nat} (branch : List B2Circuit)
    (hb : ∀ C ∈ branch, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ r) :
    ∃ cnf : B2CNF, cnf.HasParams n (branch.length * 2 ^ r) (r + 1) ∧
      ∀ z : Word, z.length = n → cnf.eval z = OrAndCircCircuit.evalBranch branch z := by
  induction branch with
  | nil =>
      refine ⟨[], ⟨by simp, fun _ h => nomatch h⟩, fun _ _ => rfl⟩
  | cons C cs ih =>
      obtain ⟨hwf, hvc, hsz⟩ := hb C List.mem_cons_self
      obtain ⟨cHead, hcH_p, hcH_ev⟩ := b2Circuit_to_cnf hwf hsz
      obtain ⟨cTail, hcT_p, hcT_ev⟩ := ih fun D hD => hb D (List.mem_cons_of_mem C hD)
      rw [hvc] at hcH_p hcH_ev
      refine ⟨cHead ++ cTail, ⟨?_, ?_⟩, fun z hz => ?_⟩
      · simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 := hcH_p.1
        have h2 := hcT_p.1
        omega
      · intro cl hcl
        rcases List.mem_append.mp hcl with h1 | h2
        · exact hcH_p.2 cl h1
        · exact hcT_p.2 cl h2
      · rw [show B2CNF.eval (cHead ++ cTail) z = (cHead.eval z && cTail.eval z) by
            simp [B2CNF.eval, List.all_append],
          show OrAndCircCircuit.evalBranch (C :: cs) z =
            (C.eval z && OrAndCircCircuit.evalBranch cs z) from rfl,
          hcH_ev z hz, hcT_ev z hz]

/-- Convert a single `AND` branch of size-`≤ 1` `B2Circuit`s into a `2`-CNF with at most
`branchCnfCost1 branch` clauses (using `≤ 1` clause for size-`0` circuits and `≤ 2` for size-`1`). -/
theorem branch_to_2cnf_sharp {n : Nat} (branch : List B2Circuit)
    (hb : ∀ C ∈ branch, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ 1) :
    ∃ cnf : B2CNF, cnf.HasParams n (branchCnfCost1 branch) 2 ∧
      ∀ z : Word, z.length = n → cnf.eval z = OrAndCircCircuit.evalBranch branch z := by
  induction branch with
  | nil =>
      refine ⟨[], ⟨by simp [branchCnfCost1], fun _ h => nomatch h⟩, fun _ _ => rfl⟩
  | cons C cs ih =>
      obtain ⟨hwf, hvc, hsz⟩ := hb C List.mem_cons_self
      obtain ⟨cTail, hcT_p, hcT_ev⟩ := ih fun D hD => hb D (List.mem_cons_of_mem C hD)
      by_cases h0 : C.size = 0
      · obtain ⟨cHead, hcH_p, hcH_ev⟩ := b2Circuit_to_cnf hwf (r := 0) (by omega)
        rw [hvc] at hcH_p hcH_ev
        refine ⟨cHead ++ cTail, ⟨?_, ?_⟩, fun z hz => ?_⟩
        · rw [List.length_append, show branchCnfCost1 (C :: cs) =
              (if C.size = 0 then 1 else 2) + branchCnfCost1 cs from rfl]
          simp only [h0, ↓reduceIte]
          have h1 := hcH_p.1; simp at h1
          have h2 := hcT_p.1
          omega
        · intro cl hcl
          rcases List.mem_append.mp hcl with h1 | h2
          · obtain ⟨hw, hv⟩ := hcH_p.2 cl h1; exact ⟨by omega, hv⟩
          · exact hcT_p.2 cl h2
        · rw [show B2CNF.eval (cHead ++ cTail) z = (cHead.eval z && cTail.eval z) by
              simp [B2CNF.eval, List.all_append],
            show OrAndCircCircuit.evalBranch (C :: cs) z =
              (C.eval z && OrAndCircCircuit.evalBranch cs z) from rfl,
            hcH_ev z hz, hcT_ev z hz]
      · obtain ⟨cHead, hcH_p, hcH_ev⟩ := b2Circuit_to_cnf hwf (r := 1) hsz
        rw [hvc] at hcH_p hcH_ev
        refine ⟨cHead ++ cTail, ⟨?_, ?_⟩, fun z hz => ?_⟩
        · rw [List.length_append, show branchCnfCost1 (C :: cs) =
              (if C.size = 0 then 1 else 2) + branchCnfCost1 cs from rfl]
          simp only [h0, ↓reduceIte]
          have h1 := hcH_p.1; simp at h1
          have h2 := hcT_p.1
          omega
        · intro cl hcl
          rcases List.mem_append.mp hcl with h1 | h2
          · exact hcH_p.2 cl h1
          · exact hcT_p.2 cl h2
        · rw [show B2CNF.eval (cHead ++ cTail) z = (cHead.eval z && cTail.eval z) by
              simp [B2CNF.eval, List.all_append],
            show OrAndCircCircuit.evalBranch (C :: cs) z =
              (C.eval z && OrAndCircCircuit.evalBranch cs z) from rfl,
            hcH_ev z hz, hcT_ev z hz]

/-- **`OR_p ◦ AND_q ◦ C(r)` → `OR_p ◦ AND_{q · 2^r} ◦ OR_{r + 1}` Bridge:** Converts any
`OrAndCircCircuit` into a `Depth3OrKCNF`, preserving both evaluation and disjointness
(`Remark 4.5`). -/
theorem orAndCirc_to_depth3OrKCNF {Φ : OrAndCircCircuit} {n p q r : Nat}
    (hpar : Φ.HasParams n p q r) :
    ∃ Ψ : Depth3OrKCNF, Ψ.HasParams n p (q * 2 ^ r) (r + 1) ∧
      (Φ.IsDisjoint n → Ψ.IsDisjoint n) ∧
      ∀ z : Word, z.length = n → Ψ.eval z = Φ.eval z := by
  have haux : ∀ (L : OrAndCircCircuit),
      (∀ b ∈ L, b.length ≤ q ∧ ∀ C ∈ b, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ r) →
      ∃ Ψ : Depth3OrKCNF, Ψ.length = L.length ∧
        (∀ cnf ∈ Ψ, cnf.HasParams n (q * 2 ^ r) (r + 1)) ∧
        (∀ z : Word, z.length = n → Ψ.sumEval z = L.sumEval z) ∧
        (∀ z : Word, z.length = n → Ψ.eval z = L.eval z) := by
    intro L
    induction L with
    | nil =>
        intro _
        exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ => rfl), (fun _ _ => rfl)⟩
    | cons b bs ih =>
        intro hL
        obtain ⟨hb_len, hb_cs⟩ := hL b List.mem_cons_self
        obtain ⟨cnf, hcnf_p, hcnf_ev⟩ := branch_to_cnf b hb_cs
        obtain ⟨Ψ', hlen', hpar', hsum', hev'⟩ := ih fun b' hb' => hL b' (List.mem_cons_of_mem b hb')
        refine ⟨cnf :: Ψ', by simp [hlen'], ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact ⟨le_trans hcnf_p.1 (Nat.mul_le_mul_right _ hb_len), hcnf_p.2⟩
          · exact hpar' c hmem
        · intro z hz
          rw [show Depth3OrKCNF.sumEval (cnf :: Ψ') z =
                (if cnf.eval z then 1 else 0) + Depth3OrKCNF.sumEval Ψ' z from rfl,
              show OrAndCircCircuit.sumEval (b :: bs) z =
                (if OrAndCircCircuit.evalBranch b z then 1 else 0) +
                  OrAndCircCircuit.sumEval bs z from rfl,
              hcnf_ev z hz, hsum' z hz]
        · intro z hz
          rw [show Depth3OrKCNF.eval (cnf :: Ψ') z =
                (cnf.eval z || Depth3OrKCNF.eval Ψ' z) from rfl,
              show OrAndCircCircuit.eval (b :: bs) z =
                (OrAndCircCircuit.evalBranch b z || OrAndCircCircuit.eval bs z) from rfl,
              hcnf_ev z hz, hev' z hz]
  obtain ⟨Ψ, hlen, hP, hsum, hev⟩ := haux Φ hpar.2
  exact ⟨Ψ, ⟨hlen ▸ hpar.1, hP⟩, fun hd z hz => by rw [hsum z hz]; exact hd z hz, hev⟩

/-- Sharp `2`-CNF bridge for `OrAndCircCircuit` of size-`≤ 1` subcircuits with bounded
`branchCnfCost1`. -/
theorem orAndCirc_to_depth3Or2CNF_sharp {Φ : OrAndCircCircuit} {n p qCost : Nat}
    (hlen : Φ.length ≤ p)
    (hb : ∀ b ∈ Φ, branchCnfCost1 b ≤ qCost ∧ ∀ C ∈ b, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ 1) :
    ∃ Ψ : Depth3OrKCNF, Ψ.HasParams n p qCost 2 ∧
      (Φ.IsDisjoint n → Ψ.IsDisjoint n) ∧
      ∀ z : Word, z.length = n → Ψ.eval z = Φ.eval z := by
  have haux : ∀ (L : OrAndCircCircuit),
      (∀ b ∈ L, branchCnfCost1 b ≤ qCost ∧ ∀ C ∈ b, C.WellFormed ∧ C.varCount = n ∧ C.size ≤ 1) →
      ∃ Ψ : Depth3OrKCNF, Ψ.length = L.length ∧
        (∀ cnf ∈ Ψ, cnf.HasParams n qCost 2) ∧
        (∀ z : Word, z.length = n → Ψ.sumEval z = L.sumEval z) ∧
        (∀ z : Word, z.length = n → Ψ.eval z = L.eval z) := by
    intro L
    induction L with
    | nil =>
        intro _
        exact ⟨[], rfl, (fun _ h => nomatch h), (fun _ _ => rfl), (fun _ _ => rfl)⟩
    | cons b bs ih =>
        intro hL
        obtain ⟨hcost, hb_cs⟩ := hL b List.mem_cons_self
        obtain ⟨cnf, hcnf_p, hcnf_ev⟩ := branch_to_2cnf_sharp b hb_cs
        obtain ⟨Ψ', hlen', hpar', hsum', hev'⟩ := ih fun b' hb' => hL b' (List.mem_cons_of_mem b hb')
        refine ⟨cnf :: Ψ', by simp [hlen'], ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact ⟨le_trans hcnf_p.1 hcost, hcnf_p.2⟩
          · exact hpar' c hmem
        · intro z hz
          rw [show Depth3OrKCNF.sumEval (cnf :: Ψ') z =
                (if cnf.eval z then 1 else 0) + Depth3OrKCNF.sumEval Ψ' z from rfl,
              show OrAndCircCircuit.sumEval (b :: bs) z =
                (if OrAndCircCircuit.evalBranch b z then 1 else 0) +
                  OrAndCircCircuit.sumEval bs z from rfl,
              hcnf_ev z hz, hsum' z hz]
        · intro z hz
          rw [show Depth3OrKCNF.eval (cnf :: Ψ') z =
                (cnf.eval z || Depth3OrKCNF.eval Ψ' z) from rfl,
              show OrAndCircCircuit.eval (b :: bs) z =
                (OrAndCircCircuit.evalBranch b z || OrAndCircCircuit.eval bs z) from rfl,
              hcnf_ev z hz, hev' z hz]
  obtain ⟨Ψ, hlen', hP, hsum, hev⟩ := haux Φ hb
  exact ⟨Ψ, ⟨hlen' ▸ hlen, hP⟩, fun hd z hz => by rw [hsum z hz]; exact hd z hz, hev⟩

/-! ### Section 2: Structural Helpers for Formulas (`Lemma 1.3`) & Depth Chains (`Theorem 4.4`) -/

/-- A `B2Circuit` is a **formula** if every internal gate has total wire out-degree at most `1`. -/
def IsB2Formula (C : B2Circuit) : Prop :=
  ∀ j < C.gates.length, wireUses C (C.varCount + j) ≤ 1

/-- Shift every gate-output wire `w ≥ n` upward by `delta`, keeping input wires `< n` fixed. -/
def shiftGateWire (n delta w : Nat) : Nat :=
  if w < n then w else w + delta

/-- Shift all wire indices inside a `B2Gate` upward by `delta`. -/
def shiftGate (n delta : Nat) (g : B2Gate) : B2Gate :=
  ⟨g.op, shiftGateWire n delta g.lhs, shiftGateWire n delta g.rhs⟩

/-- Conjunction of two `B2Circuit` formulas on the same `varCount`, adding at most `1` gate
while preserving `WellFormed` and `IsB2Formula`. -/
def andB2Formula (F₁ F₂ : B2Circuit) : B2Circuit :=
  match F₁.out, F₂.out with
  | .const false, _ => { varCount := F₁.varCount, gates := [], out := .const false }
  | .const true,  _ => F₂
  | _, .const false => { varCount := F₁.varCount, gates := [], out := .const false }
  | _, .const true  => F₁
  | .wire w₁ neg₁, .wire w₂ neg₂ =>
      let n := F₁.varCount
      let delta := F₁.gates.length
      let op₁ := if neg₁ then B2Op.andOp.flipLeft else B2Op.andOp
      let op₂ := if neg₂ then op₁.flipRight else op₁
      let gTop : B2Gate := ⟨op₂, w₁, shiftGateWire n delta w₂⟩
      { varCount := n
        gates := F₁.gates ++ F₂.gates.map (shiftGate n delta) ++ [gTop]
        out := .wire (n + delta + F₂.gates.length) false }

/-- Evaluating shifted gates on `pfx` (`pfx.length = n + delta`) produces the exact wire values
of `F₂` appended onto `pfx`, provided `pfx` agrees with `padInput n z` on wires `< n`. -/
private theorem evalB2Gates_shiftGate (n delta : Nat) (gs : List B2Gate)
    (v₁ v₂ : Word)
    (h1 : n + delta ≤ v₁.length) (h2 : v₂.length + delta = v₁.length)
    (hin : ∀ w < n, OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ w)
    (hgt : ∀ w, n ≤ w → w < v₂.length →
      OracleCircuit.lookup v₁ (w + delta) = OracleCircuit.lookup v₂ w) :
    let r₁ := evalB2Gates (gs.map (shiftGate n delta)) v₁
    let r₂ := evalB2Gates gs v₂
    r₁.length = v₁.length + gs.length ∧ r₂.length = v₂.length + gs.length ∧
    (∀ w < n, OracleCircuit.lookup r₁ w = OracleCircuit.lookup r₂ w) ∧
    (∀ w, n ≤ w → w < r₂.length →
      OracleCircuit.lookup r₁ (w + delta) = OracleCircuit.lookup r₂ w) := by
  induction gs generalizing v₁ v₂ with
  | nil => exact ⟨by simp [evalB2Gates], by simp [evalB2Gates], hin, hgt⟩
  | cons g gs ih =>
      simp only [List.map_cons, evalB2Gates]
      have hlu_sw : ∀ w, w < v₂.length →
          OracleCircuit.lookup v₁ (shiftGateWire n delta w) = OracleCircuit.lookup v₂ w := by
        intro w hw
        dsimp only [shiftGateWire]
        split_ifs with hwn
        · exact hin w hwn
        · exact hgt w (by omega) hw
      -- Note: even if `w ≥ v₂.length`, both lookups return `false`!
      have hlu_all : ∀ w,
          OracleCircuit.lookup v₁ (shiftGateWire n delta w) = OracleCircuit.lookup v₂ w := by
        intro w
        by_cases hw : w < v₂.length
        · exact hlu_sw w hw
        · dsimp only [shiftGateWire]
          split_ifs with hwn
          · exact absurd (by omega : w < v₂.length) hw
          · simp only [OracleCircuit.lookup]
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      have hval : (shiftGate n delta g).op.eval
            (OracleCircuit.lookup v₁ (shiftGate n delta g).lhs)
            (OracleCircuit.lookup v₁ (shiftGate n delta g).rhs) =
          g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
        dsimp only [shiftGate]; rw [hlu_all g.lhs, hlu_all g.rhs]
      let b := g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs)
      rw [hval]
      have hrec := ih (v₁ ++ [b]) (v₂ ++ [b]) (by simp; omega) (by simp; omega)
        (fun w hw => by
          simp only [OracleCircuit.lookup]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact hin w hw)
        (fun w hnw hw => by
          simp only [List.length_append, List.length_singleton] at hw
          by_cases hlt : w < v₂.length
          · simp only [OracleCircuit.lookup]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_left hlt]
            exact hgt w hnw hlt
          · have hweq : w = v₂.length := by omega
            subst hweq
            simp only [OracleCircuit.lookup]
            have hidx : v₂.length + delta = v₁.length := h2
            rw [hidx, List.getElem?_append_right (le_refl _),
              List.getElem?_append_right (le_refl _)]
            simp)
      refine ⟨by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec.1,
        by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec.2.1,
        hrec.2.2.1, hrec.2.2.2⟩

/-- Helper counting gate references to wire `w` across a list of gates. -/
private def listWireRefs (gs : List B2Gate) (w : Nat) : Nat :=
  (gs.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum

/-- `wireUses` equals `listWireRefs C.gates w` plus the output-wire indicator. -/
private theorem wireUses_eq_listWireRefs (C : B2Circuit) (w : Nat) :
    wireUses C w = listWireRefs C.gates w +
      (match C.out with | .const _ => 0 | .wire idx _ => if idx = w then 1 else 0) :=
  rfl

/-- `listWireRefs` is additive over list concatenation. -/
private theorem listWireRefs_append (gs₁ gs₂ : List B2Gate) (w : Nat) :
    listWireRefs (gs₁ ++ gs₂) w = listWireRefs gs₁ w + listWireRefs gs₂ w := by
  simp [listWireRefs, List.map_append, List.sum_append]

/-- `listWireRefs` is zero when no gate in `gs` mentions wire `w`. -/
private theorem listWireRefs_eq_zero (gs : List B2Gate) (w : Nat)
    (h : ∀ g ∈ gs, g.lhs ≠ w ∧ g.rhs ≠ w) : listWireRefs gs w = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have ⟨hl, hr⟩ := h g List.mem_cons_self
      rw [show listWireRefs (g :: gs) w =
            (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) + listWireRefs gs w from rfl]
      simp only [hl, hr, ↓reduceIte, ih fun g' hg' => h g' (List.mem_cons_of_mem g hg')]

/-- Shifting wires `≥ n` by `delta` maps `listWireRefs gs w` to `listWireRefs (gs.map shiftGate) (w + delta)`
for every gate wire `w ≥ n`. -/
private theorem listWireRefs_shiftGate_ge (n delta : Nat) (gs : List B2Gate) {w : Nat} (hw : n ≤ w) :
    listWireRefs (gs.map (shiftGate n delta)) (w + delta) = listWireRefs gs w := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      rw [List.map_cons,
          show listWireRefs (shiftGate n delta g :: gs.map (shiftGate n delta)) (w + delta) =
            (if shiftGateWire n delta g.lhs = w + delta then 1 else 0) +
            (if shiftGateWire n delta g.rhs = w + delta then 1 else 0) +
            listWireRefs (gs.map (shiftGate n delta)) (w + delta) from rfl,
          show listWireRefs (g :: gs) w =
            (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) + listWireRefs gs w from rfl, ih]
      have hiff : ∀ u : Nat,
          (if shiftGateWire n delta u = w + delta then (1 : Nat) else 0) =
          (if u = w then 1 else 0) := by
        intro u
        dsimp only [shiftGateWire]
        by_cases hu : u < n
        · simp only [hu, ↓reduceIte, show u ≠ w + delta by omega, show u ≠ w by omega]
        · simp only [hu, ↓reduceIte]
          by_cases heq : u = w
          · subst heq; simp
          · simp [heq]
      rw [hiff g.lhs, hiff g.rhs]

/-- **Formula Conjunction Specification (`andB2Formula`):**
Given two well-formed formulas `F₁, F₂` on the same `n` variables, `andB2Formula F₁ F₂` is a
well-formed formula on `n` variables of size `≤ F₁.size + F₂.size + 1` computing `F₁.eval z && F₂.eval z`. -/
theorem andB2Formula_spec {F₁ F₂ : B2Circuit}
    (hwf₁ : F₁.WellFormed) (hwf₂ : F₂.WellFormed)
    (hf₁ : IsB2Formula F₁) (hf₂ : IsB2Formula F₂) (hvc : F₁.varCount = F₂.varCount) :
    let F := andB2Formula F₁ F₂
    F.WellFormed ∧ IsB2Formula F ∧ F.varCount = F₁.varCount ∧
    F.size ≤ F₁.size + F₂.size + 1 ∧
    ∀ z : Word, F.eval z = (F₁.eval z && F₂.eval z) := by
  dsimp only [andB2Formula]
  cases ho₁ : F₁.out with
  | const b₁ =>
      cases b₁ with
      | false =>
          refine ⟨⟨by simp [B2Out.valid], fun i => nomatch i.isLt⟩, (fun _ hj => nomatch hj),
            rfl, by simp [B2Circuit.size], fun z => ?_⟩
          simp [B2Circuit.eval, ho₁, B2Out.eval]
      | true =>
          refine ⟨hwf₂, hf₂, hvc.symm, by dsimp only [B2Circuit.size]; omega, fun z => ?_⟩
          simp [B2Circuit.eval, ho₁, B2Out.eval]
  | wire w₁ neg₁ =>
      cases ho₂ : F₂.out with
      | const b₂ =>
          cases b₂ with
          | false =>
              refine ⟨⟨by simp [B2Out.valid], fun i => nomatch i.isLt⟩, (fun _ hj => nomatch hj),
                rfl, by simp [B2Circuit.size], fun z => ?_⟩
              simp [B2Circuit.eval, ho₂, B2Out.eval]
          | true =>
              refine ⟨hwf₁, hf₁, rfl, by dsimp only [B2Circuit.size]; omega, fun z => ?_⟩
              simp [B2Circuit.eval, ho₂, B2Out.eval]
      | wire w₂ neg₂ =>
          let n := F₁.varCount
          let delta := F₁.gates.length
          let op₁ := if neg₁ then B2Op.andOp.flipLeft else B2Op.andOp
          let op₂ := if neg₂ then op₁.flipRight else op₁
          let gTop : B2Gate := ⟨op₂, w₁, shiftGateWire n delta w₂⟩
          let gs := F₁.gates ++ F₂.gates.map (shiftGate n delta) ++ [gTop]
          let F : B2Circuit := ⟨n, gs, .wire (n + delta + F₂.gates.length) false⟩
          have hw₁_lt : w₁ < n + delta := by
            have := hwf₁.1; rw [ho₁] at this; simpa [B2Out.valid, n, delta] using this
          have hw₂_lt : w₂ < n + F₂.gates.length := by
            have := hwf₂.1; rw [ho₂, ← hvc] at this; simpa [B2Out.valid, n] using this
          have hgs_len : gs.length = delta + F₂.gates.length + 1 := by
            simp [gs, delta]; omega
          have hsw_lt : ∀ w, w < n + F₂.gates.length →
              shiftGateWire n delta w < n + delta + F₂.gates.length := by
            intro w hw; dsimp only [shiftGateWire]; split_ifs <;> omega
          have hwfF : F.WellFormed := by
            refine ⟨by simp [F, B2Out.valid, hgs_len]; omega, ?_⟩
            intro ⟨j, hj⟩
            have hj' : j < delta + F₂.gates.length + 1 := by rw [← hgs_len]; exact hj
            by_cases h1 : j < delta
            · let gs12 := F₁.gates ++ F₂.gates.map (shiftGate n delta)
              have hget : gs[j]'hj = F₁.gates[j]'h1 := by
                have hlt12 : j < gs12.length := by dsimp only [gs12, delta]; simp; omega
                have ha : gs[j]'hj = gs12[j]'hlt12 := List.getElem_append_left hlt12
                have hb : gs12[j]'hlt12 = F₁.gates[j]'h1 := List.getElem_append_left h1
                exact ha.trans hb
              rw [hget]
              exact hwf₁.2 ⟨j, h1⟩
            · by_cases h2 : j < delta + F₂.gates.length
              · have hk : j - delta < F₂.gates.length := by omega
                let gs12 := F₁.gates ++ F₂.gates.map (shiftGate n delta)
                let f2m := F₂.gates.map (shiftGate n delta)
                have hget : gs[j]'hj = shiftGate n delta (F₂.gates[j - delta]'hk) := by
                  have hlt12 : j < gs12.length := by dsimp only [gs12, delta]; simp; omega
                  have ha : gs[j]'hj = gs12[j]'hlt12 := List.getElem_append_left hlt12
                  have hge : F₁.gates.length ≤ j := by dsimp only [delta] at h1; omega
                  have hb : gs12[j]'hlt12 = f2m[j - F₁.gates.length]'(by simp [f2m, delta]; omega) :=
                    List.getElem_append_right hge
                  have hc : f2m[j - delta]'(by simp [f2m]; omega) =
                      shiftGate n delta (F₂.gates[j - delta]'hk) := List.getElem_map _
                  exact (ha.trans hb).trans hc
                rw [hget]
                have hwf2k : (F₂.gates[j - delta]'hk).lhs < F₂.varCount + (j - delta) ∧
                    (F₂.gates[j - delta]'hk).rhs < F₂.varCount + (j - delta) := hwf₂.2 ⟨j - delta, hk⟩
                rw [← hvc] at hwf2k
                dsimp only [shiftGate, shiftGateWire, F, n]
                constructor <;> split_ifs <;> omega
              · have hjeq : j = delta + F₂.gates.length := by omega
                let gs12 := F₁.gates ++ F₂.gates.map (shiftGate n delta)
                have hgs12_len : gs12.length = delta + F₂.gates.length := by
                  dsimp only [gs12, delta]; simp
                have hget : gs[j]'hj = gTop := by
                  have hge : gs12.length ≤ j := by omega
                  have ha : gs[j]'hj = [gTop][j - gs12.length]'(by simp; omega) :=
                    List.getElem_append_right hge
                  have h0 : j - gs12.length = 0 := by omega
                  simpa [h0] using ha
                rw [hget]
                have hsw2 := hsw_lt w₂ hw₂_lt
                dsimp only [gTop, F, n] at hsw2 hw₁_lt hjeq ⊢
                exact ⟨by omega, by omega⟩
          have hfF : IsB2Formula F := by
            intro j hj
            rw [wireUses_eq_listWireRefs]
            dsimp only [F]
            rw [listWireRefs_append, listWireRefs_append]
            have hj' : j < delta + F₂.gates.length + 1 := by rw [← hgs_len]; exact hj
            by_cases h1 : j < delta
            · have hshift0 : listWireRefs (F₂.gates.map (shiftGate n delta)) (n + j) = 0 := by
                refine listWireRefs_eq_zero _ _ fun g hg => ?_
                rcases List.mem_map.mp hg with ⟨g', _, rfl⟩
                dsimp only [shiftGate, shiftGateWire]
                constructor <;> split_ifs <;> omega
              have hout0 : (if n + delta + F₂.gates.length = n + j then 1 else 0) = 0 := by
                simp [show n + delta + F₂.gates.length ≠ n + j by omega]
              have htop_eq : listWireRefs [gTop] (n + j) = if w₁ = n + j then 1 else 0 := by
                have hne2 : shiftGateWire n delta w₂ ≠ n + j := by
                  dsimp only [shiftGateWire]; split_ifs <;> omega
                simp [listWireRefs, gTop, hne2]
              have hF1_u := hf₁ j h1
              rw [wireUses_eq_listWireRefs, ho₁] at hF1_u
              simp only [hshift0, hout0, htop_eq, Nat.add_zero]
              exact hF1_u
            · by_cases h2 : j < delta + F₂.gates.length
              · let k := j - delta
                have hk : k < F₂.gates.length := by omega
                have hjeq : n + j = (n + k) + delta := by omega
                have hF10 : listWireRefs F₁.gates (n + j) = 0 := by
                  refine listWireRefs_eq_zero _ _ fun g hg => ?_
                  rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
                  have hwfi : (F₁.gates[i]'hi).lhs < F₁.varCount + i ∧
                      (F₁.gates[i]'hi).rhs < F₁.varCount + i := hwf₁.2 ⟨i, hi⟩
                  exact ⟨by omega, by omega⟩
                have hF2_shift : listWireRefs (F₂.gates.map (shiftGate n delta)) (n + j) =
                    listWireRefs F₂.gates (n + k) := by
                  rw [hjeq]; exact listWireRefs_shiftGate_ge n delta F₂.gates (by omega)
                have hout0 : (if n + delta + F₂.gates.length = n + j then 1 else 0) = 0 := by
                  simp [show n + delta + F₂.gates.length ≠ n + j by omega]
                have htop_eq : listWireRefs [gTop] (n + j) = if w₂ = n + k then 1 else 0 := by
                  have hne1 : w₁ ≠ n + j := by omega
                  have heq2 : (if shiftGateWire n delta w₂ = n + j then (1 : Nat) else 0) =
                      (if w₂ = n + k then 1 else 0) := by
                    dsimp only [shiftGateWire]
                    by_cases hw2n : w₂ < n
                    · simp [hw2n, show w₂ ≠ n + j by omega, show w₂ ≠ n + k by omega]
                    · simp only [hw2n, ↓reduceIte]
                      by_cases hwk : w₂ = n + k
                      · subst hwk; simp [show n + k + delta = n + j by omega]
                      · simp [hwk, show w₂ + delta ≠ n + j by omega]
                  simp [listWireRefs, gTop, hne1, heq2]
                have hF2_u := hf₂ k hk
                rw [wireUses_eq_listWireRefs, ho₂, ← hvc] at hF2_u
                dsimp only [n] at hF10 hF2_shift hout0 htop_eq ⊢
                simp only [hF10, hF2_shift, hout0, htop_eq, Nat.zero_add, Nat.add_zero]
                exact hF2_u
              · have hjeq : j = delta + F₂.gates.length := by omega
                have hF10 : listWireRefs F₁.gates (n + j) = 0 := by
                  refine listWireRefs_eq_zero _ _ fun g hg => ?_
                  rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
                  have hwfi : (F₁.gates[i]'hi).lhs < F₁.varCount + i ∧
                      (F₁.gates[i]'hi).rhs < F₁.varCount + i := hwf₁.2 ⟨i, hi⟩
                  exact ⟨by omega, by omega⟩
                have hF20 : listWireRefs (F₂.gates.map (shiftGate n delta)) (n + j) = 0 := by
                  refine listWireRefs_eq_zero _ _ fun g hg => ?_
                  rcases List.mem_map.mp hg with ⟨g', hg', rfl⟩
                  rcases List.mem_iff_getElem.mp hg' with ⟨i, hi, rfl⟩
                  have hwfi : (F₂.gates[i]'hi).lhs < F₂.varCount + i ∧
                      (F₂.gates[i]'hi).rhs < F₂.varCount + i := hwf₂.2 ⟨i, hi⟩
                  rw [← hvc] at hwfi
                  dsimp only [shiftGate, shiftGateWire]
                  constructor <;> split_ifs <;> omega
                have htop0 : listWireRefs [gTop] (n + j) = 0 := by
                  have hne1 : w₁ ≠ n + j := by omega
                  have hne2 : shiftGateWire n delta w₂ ≠ n + j := by
                    have := hsw_lt w₂ hw₂_lt; omega
                  simp [listWireRefs, gTop, hne1, hne2]
                rw [hF10, hF20, htop0, hjeq]; simp [Nat.add_assoc]
          have hevalF : ∀ z : Word, F.eval z = (F₁.eval z && F₂.eval z) := by
            intro z
            dsimp only [B2Circuit.eval, F, gs]
            rw [evalB2Gates_append, evalB2Gates_append]
            let v₁ := evalB2Gates F₁.gates (padInput n z)
            let v₂ := evalB2Gates (F₂.gates.map (shiftGate n delta)) v₁
            have hv₁_len : v₁.length = n + delta := by
              dsimp only [v₁]; rw [evalB2Gates_length, padInput_length]
            have hsh := evalB2Gates_shiftGate n delta F₂.gates v₁ (padInput n z)
              (by omega) (by rw [padInput_length, hv₁_len])
              (fun w hw => by
                dsimp only [v₁]
                exact evalB2Gates_prefix F₁.gates (padInput n z) (by rw [padInput_length]; exact hw))
              (fun w hnw hw => by rw [padInput_length] at hw; omega)
            have hv₂_len : v₂.length = n + delta + F₂.gates.length := by
              have := hsh.1; dsimp only [v₂] at this ⊢; omega
            have htop_lu : OracleCircuit.lookup (evalB2Gates [gTop] v₂) (n + delta + F₂.gates.length) =
                gTop.op.eval (OracleCircuit.lookup v₂ gTop.lhs) (OracleCircuit.lookup v₂ gTop.rhs) := by
              simp only [evalB2Gates, OracleCircuit.lookup]
              rw [← hv₂_len, List.getElem?_append_right (le_refl _)]
              simp
            dsimp only [B2Out.eval]
            rw [Bool.xor_false, htop_lu]
            have hlhs : OracleCircuit.lookup v₂ w₁ = OracleCircuit.lookup v₁ w₁ :=
              evalB2Gates_prefix (F₂.gates.map (shiftGate n delta)) v₁ (by omega)
            have hrhs : OracleCircuit.lookup v₂ (shiftGateWire n delta w₂) =
                OracleCircuit.lookup (evalB2Gates F₂.gates (padInput n z)) w₂ := by
              dsimp only [shiftGateWire]
              split_ifs with hw2n
              · exact hsh.2.2.1 w₂ hw2n
              · exact hsh.2.2.2 w₂ (by omega) (by rw [hsh.2.1, padInput_length]; exact hw₂_lt)
            dsimp only [gTop]
            rw [hlhs, hrhs, ho₁, ho₂]
            dsimp only [B2Out.eval, n]
            rw [hvc]
            have hop : ∀ a b : Bool, op₂.eval a b = (xor a neg₁ && xor b neg₂) := by
              intro a b
              dsimp only [op₂, op₁]
              cases neg₁ <;> cases neg₂ <;> cases a <;> cases b <;> decide
            rw [hop]
            dsimp only [v₁, n]
            rw [hvc]
          exact ⟨hwfF, hfF, rfl, by dsimp only [B2Circuit.size, F, delta]; rw [hgs_len], hevalF⟩

/-- Every gate in `ancWires C (C.varCount + jG)` has index `≤ jG`. -/
theorem ancWires_le_self (C : B2Circuit) (hwf : C.WellFormed) {jG : Nat} (_hjG : jG < C.gates.length) :
    ∀ w ∈ ancWires C (C.varCount + jG), w ≤ C.varCount + jG := by
  have hiter : ∀ k S, (∀ w ∈ S, w ≤ C.varCount + jG) →
      ∀ w ∈ reachIterB2 C k S, w ≤ C.varCount + jG := by
    intro k
    induction k with
    | zero => intro S hS w hw; exact hS w hw
    | succ k ih =>
        intro S hS
        apply ih
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact hS w h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨j, hjF, hwj⟩
          have hjS := (Finset.mem_filter.mp hjF).2
          have hjle := hS _ hjS
          have hwfj := hwf.2 j
          rcases Finset.mem_insert.mp hwj with rfl | hwj'
          · omega
          · rw [Finset.mem_singleton.mp hwj']; omega
  exact hiter (C.varCount + C.gates.length) {C.varCount + jG} (fun w hw => by
    rw [Finset.mem_singleton.mp hw])

/-- Every proper ancestor wire `w ∈ ancWires C (C.varCount + jG)` with `w ≠ C.varCount + jG`
is directly read by at least one gate in `ancGates C (C.varCount + jG)`. -/
theorem proper_ancWire_has_consumer_in_ancGates (C : B2Circuit) (hwf : C.WellFormed)
    {jG : Nat} (hjG : jG < C.gates.length)
    {w : Nat} (hw : w ∈ ancWires C (C.varCount + jG)) (hne : w ≠ C.varCount + jG) :
    ∃ j : Fin C.gates.length, j ∈ ancGates C (C.varCount + jG) ∧
      ((C.gates[j.val]'j.isLt).lhs = w ∨ (C.gates[j.val]'j.isLt).rhs = w) := by
  by_contra hno
  push Not at hno
  -- `T := ancWires C (n + jG) \ {w}` still contains `n + jG` and is closed under `reachStepB2`,
  -- contradicting `w ∈ ancWires C (n + jG)`!
  let T := (ancWires C (C.varCount + jG)).erase w
  have hcl : ∀ S, S ⊆ T → reachStepB2 C S ⊆ T := by
    intro S hS u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact hS h1
    · rcases Finset.mem_biUnion.mp h2 with ⟨j, hjF, huj⟩
      have hjS := (Finset.mem_filter.mp hjF).2
      have hjA : C.varCount + j.val ∈ ancWires C (C.varCount + jG) :=
        Finset.mem_of_mem_erase (hS hjS)
      have hjG_mem : j ∈ ancGates C (C.varCount + jG) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
      have hu_in_anc : u ∈ ancWires C (C.varCount + jG) := by
        rw [← ancWires_closed C hwf (by omega : C.varCount + jG < C.varCount + C.gates.length)]
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩, huj⟩)
      have hu_ne_w : u ≠ w := by
        have hno_j := hno j hjG_mem
        rcases Finset.mem_insert.mp huj with rfl | huj'
        · exact hno_j.1
        · rw [Finset.mem_singleton.mp huj']; exact hno_j.2
      exact Finset.mem_erase.mpr ⟨hu_ne_w, hu_in_anc⟩
  have hiter : ∀ k S, S ⊆ T → reachIterB2 C k S ⊆ T := by
    intro k
    induction k with
    | zero => intro S hS; exact hS
    | succ k ih => intro S hS; exact ih _ (hcl S hS)
  have hsub : ancWires C (C.varCount + jG) ⊆ T :=
    hiter (C.varCount + C.gates.length) {C.varCount + jG} (by
      intro u hu; rw [Finset.mem_singleton.mp hu]
      exact Finset.mem_erase.mpr ⟨hne.symm, mem_ancWires_self C _⟩)
  exact (Finset.mem_erase.mp (hsub hw)).1 rfl

/-- If `wireUses C w ≤ 1` and gate `j₁` reads `w`, then NO other gate `j₂ ≠ j₁` reads `w`,
and `C.out` does not read `w`. -/
theorem wireUses_le_one_unique_reader {C : B2Circuit} {w : Nat} (hu : wireUses C w ≤ 1)
    {j₁ : Nat} (hj₁ : j₁ < C.gates.length)
    (hreads : (C.gates[j₁]'hj₁).lhs = w ∨ (C.gates[j₁]'hj₁).rhs = w) :
    (∀ j₂ (hj₂ : j₂ < C.gates.length), j₂ ≠ j₁ →
      (C.gates[j₂]'hj₂).lhs ≠ w ∧ (C.gates[j₂]'hj₂).rhs ≠ w) ∧
    (∀ neg, C.out ≠ .wire w neg) := by
  have hsplit : C.gates = C.gates.take j₁ ++ C.gates[j₁]'hj₁ :: C.gates.drop (j₁ + 1) := by
    have h1 := List.take_append_drop j₁ C.gates
    rw [List.drop_eq_getElem_cons hj₁] at h1; exact h1.symm
  have href1 : 1 ≤ listWireRefs [C.gates[j₁]'hj₁] w := by
    rcases hreads with hl | hr
    · simp [listWireRefs, hl]
    · simp [listWireRefs, hr]
  have hsum_eq : listWireRefs C.gates w =
      listWireRefs (C.gates.take j₁) w + listWireRefs [C.gates[j₁]'hj₁] w +
      listWireRefs (C.gates.drop (j₁ + 1)) w := by
    conv_lhs => rw [hsplit]
    rw [listWireRefs_append, show C.gates[j₁]'hj₁ :: C.gates.drop (j₁ + 1) =
      [C.gates[j₁]'hj₁] ++ C.gates.drop (j₁ + 1) from rfl, listWireRefs_append]
    omega
  rw [wireUses_eq_listWireRefs, hsum_eq] at hu
  have htake0 : listWireRefs (C.gates.take j₁) w = 0 := by omega
  have hdrop0 : listWireRefs (C.gates.drop (j₁ + 1)) w = 0 := by omega
  have hout0 : (match C.out with | .const _ => 0 | .wire idx _ => if idx = w then 1 else 0) = 0 := by
    omega
  have hzero_mem : ∀ gs, listWireRefs gs w = 0 → ∀ g ∈ gs, g.lhs ≠ w ∧ g.rhs ≠ w := by
    intro gs
    induction gs with
    | nil => intro _ _ h; exact nomatch h
    | cons g gs ih =>
        intro hz g' hg'
        rw [show listWireRefs (g :: gs) w =
          (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) + listWireRefs gs w from rfl] at hz
        rcases List.mem_cons.mp hg' with rfl | hmem
        · constructor <;> intro heq <;> simp [heq] at hz
        · exact ih (by omega) g' hmem
  refine ⟨fun j₂ hj₂ hne => ?_, fun neg ho => ?_⟩
  · by_cases hlt : j₂ < j₁
    · have hmem : C.gates[j₂]'hj₂ ∈ C.gates.take j₁ := by
        rw [List.mem_iff_getElem]
        exact ⟨j₂, by rw [List.length_take]; omega, List.getElem_take⟩
      exact hzero_mem _ htake0 _ hmem
    · have hgt : j₁ + 1 ≤ j₂ := by omega
      have hmem : C.gates[j₂]'hj₂ ∈ C.gates.drop (j₁ + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨j₂ - (j₁ + 1), by rw [List.length_drop]; omega, ?_⟩
        rw [List.getElem_drop]; congr 1; omega
      exact hzero_mem _ hdrop0 _ hmem
  · rw [ho] at hout0; simp at hout0

/-- Iteratively drop a strictly decreasing list `L` of non-degenerate gate indices that is closed
under consumers (no gate outside `L`, and not `C.out`, reads any wire in `L`), preserving `eval`
and dropping `nonDegenerateCount` by `L.length`. -/
theorem dropClosedUnusedPrefix :
    ∀ (L : List Nat) (C : B2Circuit),
      C.WellFormed →
      L.Pairwise (· > ·) →
      (∀ j ∈ L, ∃ hj : j < C.gates.length, (C.gates[j]'hj).op.isDegenerate = false) →
      (∀ j ∈ L, ∀ u (hu : u < C.gates.length), u ∉ L →
        (C.gates[u]'hu).lhs ≠ C.varCount + j ∧ (C.gates[u]'hu).rhs ≠ C.varCount + j) →
      (∀ j ∈ L, ∀ neg, C.out ≠ .wire (C.varCount + j) neg) →
      ∃ C' : B2Circuit, C'.WellFormed ∧ C'.varCount = C.varCount ∧
        C'.nonDegenerateCount + L.length ≤ C.nonDegenerateCount ∧
        ∀ z : Word, z.length = C.varCount → C'.eval z = C.eval z
  | [], C, hwf, _, _, _, _ =>
      ⟨C, hwf, rfl, by simp, fun _ _ => rfl⟩
  | j :: rest, C, hwf, hpw, hnd, hclosed, hout => by
      obtain ⟨hgt_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
      obtain ⟨hj_lt, hj_nd⟩ := hnd j List.mem_cons_self
      -- Show `wireUses C (C.varCount + j) = 0`: every gate `u` reading `n + j` has `u > j`, hence
      -- `u ∉ j :: rest`, contradicting `hclosed`!
      have hun : wireUses C (C.varCount + j) = 0 := by
        rw [wireUses_eq_listWireRefs]
        have hg0 : listWireRefs C.gates (C.varCount + j) = 0 := by
          refine listWireRefs_eq_zero _ _ fun g hg => ?_
          rcases List.mem_iff_getElem.mp hg with ⟨u, hu, rfl⟩
          by_cases hu_mem : u ∈ j :: rest
          · have hule : u ≤ j := by
              rcases List.mem_cons.mp hu_mem with rfl | hr
              · exact le_refl _
              · exact Nat.le_of_lt (hgt_rest u hr)
            have hwfu : (C.gates[u]'hu).lhs < C.varCount + u ∧ (C.gates[u]'hu).rhs < C.varCount + u :=
              hwf.2 ⟨u, hu⟩
            exact ⟨by omega, by omega⟩
          · exact hclosed j List.mem_cons_self u hu hu_mem
        have ho0 : (match C.out with
            | .const _ => 0 | .wire idx _ => if idx = C.varCount + j then 1 else 0) = 0 := by
          cases ho : C.out with
          | const _ => rfl
          | wire idx neg =>
              have hne : idx ≠ C.varCount + j := fun h => by
                subst h; exact hout j List.mem_cons_self neg ho
              simp [hne]
        omega
      let C₁ := C.dropUnusedGate j
      have hC₁_wf : C₁.WellFormed :=
        C.removeGate_wellFormed hwf hj_lt (by simp [B2Out.valid])
      have hC₁_sz : C₁.size + 1 = C.size := C.removeGate_size hj_lt (.const false)
      have hC₁_nd : C₁.nonDegenerateCount + 1 ≤ C.nonDegenerateCount := by
        have h1 := C.nonDegenerateCount_removeGate_le hj_lt (.const false)
        simp only [hj_nd, Bool.false_eq_true, ↓reduceIte] at h1
        exact h1
      have hC₁_ev : ∀ z : Word, z.length = C.varCount → C₁.eval z = C.eval z :=
        C.dropUnusedGate_eval hwf hj_lt hun
      have hget_lt : ∀ (i : Nat) (hi : i < j) (hi1 : i < C₁.gates.length),
          C₁.gates[i]'hi1 = C.gates[i]'(Nat.lt_trans hi hj_lt) := by
        intro i hi hi1
        let tk := C.gates.take j
        have htk : i < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
        have ha : C₁.gates[i]'hi1 = tk[i]'htk := List.getElem_append_left htk
        exact ha.trans List.getElem_take
      have hget_ge : ∀ (i : Nat) (hge : j ≤ i) (hi1 : i < C₁.gates.length),
          C₁.gates[i]'hi1 = substWireInGate (C.varCount + j) (.const false)
            (C.gates[i + 1]'(by dsimp only [B2Circuit.size] at hC₁_sz; omega)) := by
        intro i hge hi1
        let tk := C.gates.take j
        let dp := C.gates.drop (j + 1)
        let tail := dp.map (substWireInGate (C.varCount + j) (.const false))
        have htk_len : tk.length = j := List.length_take_of_le (Nat.le_of_lt hj_lt)
        have hidx_dp : i - tk.length < dp.length := by
          dsimp only [dp]; rw [List.length_drop]
          dsimp only [C₁, B2Circuit.size] at hC₁_sz hi1; omega
        have hidx_tail : i - tk.length < tail.length := by
          dsimp only [tail]; rw [List.length_map]; exact hidx_dp
        have ha : C₁.gates[i]'hi1 = tail[i - tk.length]'hidx_tail :=
          List.getElem_append_right (by rw [List.length_take_of_le (Nat.le_of_lt hj_lt)]; omega)
        have hmp : tail[i - tk.length]'hidx_tail =
            substWireInGate (C.varCount + j) (.const false) (dp[i - tk.length]'hidx_dp) :=
          List.getElem_map _
        have hdp : dp[i - tk.length]'hidx_dp =
            C.gates[j + 1 + (i - tk.length)]'(by dsimp only [C₁, B2Circuit.size] at hC₁_sz hi1; omega) :=
          List.getElem_drop
        exact (ha.trans hmp).trans (by rw [hdp]; congr 2; omega)
      have hnd_rest : ∀ j' ∈ rest, ∃ hj' : j' < C₁.gates.length,
          (C₁.gates[j']'hj').op.isDegenerate = false := by
        intro j' hj'
        have hj'_lt_j : j' < j := hgt_rest j' hj'
        have hj'1 : j' < C₁.gates.length := by dsimp only [B2Circuit.size] at hC₁_sz; omega
        refine ⟨hj'1, ?_⟩
        rw [hget_lt j' hj'_lt_j hj'1]
        obtain ⟨_, hnd'⟩ := hnd j' (List.mem_cons_of_mem j hj')
        exact hnd'
      have hclosed_rest : ∀ j' ∈ rest, ∀ u (hu : u < C₁.gates.length), u ∉ rest →
          (C₁.gates[u]'hu).lhs ≠ C₁.varCount + j' ∧ (C₁.gates[u]'hu).rhs ≠ C₁.varCount + j' := by
        intro j' hj' u hu hu_not
        have hj'_lt_j : j' < j := hgt_rest j' hj'
        by_cases hlt : u < j
        · rw [hget_lt u hlt hu]
          have hu_notL : u ∉ j :: rest := fun h => by
            rcases List.mem_cons.mp h with rfl | hr
            · omega
            · exact hu_not hr
          exact hclosed j' (List.mem_cons_of_mem j hj') u (Nat.lt_trans hlt hj_lt) hu_notL
        · rw [hget_ge u (by omega) hu]
          have hu1_lt : u + 1 < C.gates.length := by dsimp only [B2Circuit.size] at hC₁_sz; omega
          have hu1_notL : u + 1 ∉ j :: rest := fun h => by
            rcases List.mem_cons.mp h with heq | hr
            · omega
            · have := hgt_rest (u + 1) hr; omega
          have hno_j := wireUses_eq_zero_gates hun (C.gates[u + 1]'hu1_lt) (List.getElem_mem hu1_lt)
          have hno_j' := hclosed j' (List.mem_cons_of_mem j hj') (u + 1) hu1_lt hu1_notL
          have hne_l : (C.gates[u + 1]'hu1_lt).lhs ≠ C.varCount + j := hno_j.1
          have hne_r : (C.gates[u + 1]'hu1_lt).rhs ≠ C.varCount + j := hno_j.2
          have hne_both : ¬ ((C.gates[u + 1]'hu1_lt).lhs = C.varCount + j ∧
              (C.gates[u + 1]'hu1_lt).rhs = C.varCount + j) := fun h => hne_l h.1
          dsimp only [substWireInGate]
          simp only [hne_l, hne_r, ↓reduceIte]
          change (if (C.gates[u + 1]'hu1_lt).lhs < C.varCount + j then (C.gates[u + 1]'hu1_lt).lhs
            else (C.gates[u + 1]'hu1_lt).lhs - 1) ≠ C.varCount + j' ∧
            (if (C.gates[u + 1]'hu1_lt).rhs < C.varCount + j then (C.gates[u + 1]'hu1_lt).rhs
            else (C.gates[u + 1]'hu1_lt).rhs - 1) ≠ C.varCount + j'
          constructor <;> split_ifs <;> omega
      have hout_rest : ∀ j' ∈ rest, ∀ neg, C₁.out ≠ .wire (C₁.varCount + j') neg := by
        intro j' hj' neg ho
        have hj'_lt_j : j' < j := hgt_rest j' hj'
        dsimp only [C₁, B2Circuit.dropUnusedGate, B2Circuit.removeGate] at ho
        cases hCo : C.out with
        | const _ => rw [hCo] at ho; simp [substWireInOut] at ho
        | wire idx ng =>
            rw [hCo] at ho
            have hne_j : idx ≠ C.varCount + j := fun h => by
              subst h; exact hout j List.mem_cons_self ng hCo
            have hne_j' : idx ≠ C.varCount + j' := fun h => by
              subst h; exact hout j' (List.mem_cons_of_mem j hj') ng hCo
            dsimp only [substWireInOut] at ho
            simp only [hne_j, ↓reduceIte] at ho
            have hinj := (B2Out.wire.inj ho).1
            split_ifs at hinj <;> omega
      obtain ⟨C₂, hwf₂, hvc₂, hnd₂, hev₂⟩ :=
        dropClosedUnusedPrefix rest C₁ hC₁_wf hpw_rest hnd_rest hclosed_rest hout_rest
      refine ⟨C₂, hwf₂, hvc₂, by simp only [List.length_cons]; omega, fun z hz => ?_⟩
      exact (hev₂ z hz).trans (hC₁_ev z hz)

/-- The subcircuit rooted at the topologically first fanout-`≥ 2` gate `jG` is itself a formula. -/
theorem subcircuit_isFormula_of_first_fanout2 {C : B2Circuit} (hwf : C.WellFormed)
    {jG : Nat} (hjG : jG < C.gates.length)
    (hmin : ∀ j < jG, wireUses C (C.varCount + j) ≤ 1) (neg : Bool) :
    IsB2Formula (subcircuit C jG neg) := by
  let wG := C.varCount + jG
  let ancIdx := (List.range C.gates.length).filter (fun j => decide (C.varCount + j ∈ ancWires C wG))
  let rwW : Nat → Nat := fun w =>
    if w < C.varCount then w else C.varCount + ancIdx.idxOf (w - C.varCount)
  have hnd : ancIdx.Nodup := List.Nodup.filter _ List.nodup_range
  have hmem_anc : ∀ j, j ∈ ancIdx ↔ j < C.gates.length ∧ C.varCount + j ∈ ancWires C wG := by
    intro j; simp [ancIdx]
  have hjG_mem : jG ∈ ancIdx := (hmem_anc jG).mpr ⟨hjG, mem_ancWires_self C wG⟩
  intro t ht
  dsimp only [subcircuit] at ht ⊢
  rw [List.length_map] at ht
  let j := ancIdx[t]'ht
  have hj_mem : j ∈ ancIdx := List.getElem_mem ht
  have ⟨hj_lt, hj_anc⟩ := (hmem_anc j).mp hj_mem
  have hj_le : j ≤ jG := by have := ancWires_le_self C hwf hjG _ hj_anc; omega
  have hidx_j : ancIdx.idxOf j = t := by
    have hlt_i : ancIdx.idxOf j < ancIdx.length := List.idxOf_lt_length_of_mem hj_mem
    have hg : ancIdx[ancIdx.idxOf j]'hlt_i = ancIdx[t]'ht := List.getElem_idxOf hlt_i
    exact (List.Nodup.getElem_inj_iff hnd).mp hg
  rw [wireUses_eq_listWireRefs]
  dsimp only [subcircuit]
  -- Every reference to `C.varCount + t` in `S.gates` comes from a reference to `C.varCount + j` in `C.gates`!
  have hrw_eq : ∀ w, w < C.varCount + C.gates.length →
      (w < C.varCount ∨ w - C.varCount ∈ ancIdx) →
      (rwW w = C.varCount + t ↔ w = C.varCount + j) := by
    intro w hw hdom
    dsimp only [rwW]
    by_cases hwn : w < C.varCount
    · simp only [hwn, ↓reduceIte]; constructor <;> intro h <;> omega
    · simp only [hwn, ↓reduceIte]
      have hwm : w - C.varCount ∈ ancIdx := hdom.resolve_left hwn
      constructor
      · intro h
        have hi : ancIdx.idxOf (w - C.varCount) = t := by omega
        have hlt_i : ancIdx.idxOf (w - C.varCount) < ancIdx.length := List.idxOf_lt_length_of_mem hwm
        have hg := List.getElem_idxOf hlt_i
        have : w - C.varCount = ancIdx[t]'ht := by rw [← hg]; congr 1
        dsimp only [j]; omega
      · intro h; rw [h, Nat.add_sub_cancel_left, hidx_j]
  have hcl := ancWires_closed C hwf (by omega : wG < C.varCount + C.gates.length)
  have hpin_dom : ∀ u (hu : u ∈ ancIdx),
      ((C.gates[u]'(hmem_anc u |>.mp hu |>.1)).lhs < C.varCount ∨
       (C.gates[u]'(hmem_anc u |>.mp hu |>.1)).lhs - C.varCount ∈ ancIdx) ∧
      ((C.gates[u]'(hmem_anc u |>.mp hu |>.1)).rhs < C.varCount ∨
       (C.gates[u]'(hmem_anc u |>.mp hu |>.1)).rhs - C.varCount ∈ ancIdx) := by
    intro u hu
    have ⟨hu_lt, hu_w⟩ := (hmem_anc u).mp hu
    have hwf_u : (C.gates[u]'hu_lt).lhs < C.varCount + u ∧ (C.gates[u]'hu_lt).rhs < C.varCount + u :=
      hwf.2 ⟨u, hu_lt⟩
    have hsub : {(C.gates[u]'hu_lt).lhs, (C.gates[u]'hu_lt).rhs} ⊆ ancWires C wG := by
      rw [← hcl]
      intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨u, hu_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_w⟩, hv⟩)
    have hl_in : (C.gates[u]'hu_lt).lhs ∈ ancWires C wG := hsub (Finset.mem_insert_self _ _)
    have hr_in : (C.gates[u]'hu_lt).rhs ∈ ancWires C wG :=
      hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    constructor
    · by_cases h : (C.gates[u]'hu_lt).lhs < C.varCount
      · exact Or.inl h
      · right; rw [hmem_anc]
        exact ⟨by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
    · by_cases h : (C.gates[u]'hu_lt).rhs < C.varCount
      · exact Or.inl h
      · right; rw [hmem_anc]
        exact ⟨by omega, by rwa [Nat.add_sub_of_le (by omega)]⟩
  by_cases hjeq : j = jG
  · -- Output gate `jG`: no gate in `ancIdx` has index `> jG`, so `listWireRefs = 0` and output adds `1`!
    have hg0 : listWireRefs (ancIdx.map fun u =>
        let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩) (C.varCount + t) = 0 := by
      refine listWireRefs_eq_zero _ _ fun g hg => ?_
      rcases List.mem_map.mp hg with ⟨u, hu, rfl⟩
      have ⟨hu_lt, hu_w⟩ := (hmem_anc u).mp hu
      have hu_le : u ≤ jG := by have := ancWires_le_self C hwf hjG _ hu_w; omega
      have hbang : C.gates[u]! = C.gates[u]'hu_lt := by simp [hu_lt]
      rw [hbang]
      have hwf_u : (C.gates[u]'hu_lt).lhs < C.varCount + u ∧ (C.gates[u]'hu_lt).rhs < C.varCount + u :=
        hwf.2 ⟨u, hu_lt⟩
      have hdom := hpin_dom u hu
      constructor
      · intro heq
        have := (hrw_eq _ (by omega) hdom.1).mp heq
        omega
      · intro heq
        have := (hrw_eq _ (by omega) hdom.2).mp heq
        omega
    rw [hg0]; split_ifs <;> omega
  · -- Proper ancestor `j < jG`: `S.out` doesn't use `t`, and `listWireRefs ≤ listWireRefs C.gates ≤ 1`!
    have hj_lt_jG : j < jG := by omega
    have hout0 : (if C.varCount + ancIdx.idxOf jG = C.varCount + t then 1 else 0) = 0 := by
      have hne : ancIdx.idxOf jG ≠ t := fun h => by
        have hlt_i : ancIdx.idxOf jG < ancIdx.length := List.idxOf_lt_length_of_mem hjG_mem
        have hg := List.getElem_idxOf hlt_i
        have : jG = j := by dsimp only [j]; rw [← hg]; congr 1
        exact hjeq this.symm
      have hne2 : C.varCount + ancIdx.idxOf jG ≠ C.varCount + t := by omega
      simp only [hne2, ↓reduceIte]
    have href_le : listWireRefs (ancIdx.map fun u =>
        let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩) (C.varCount + t) ≤
        listWireRefs C.gates (C.varCount + j) := by
      -- Map each `u ∈ ancIdx` to the same reference count in `C.gates`!
      have hsub_sum : ∀ (L : List Nat), L.Nodup → (∀ u ∈ L, u ∈ ancIdx) →
          listWireRefs (L.map fun u => let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩) (C.varCount + t) =
          (L.map fun u =>
            let g := C.gates[u]!
            (if g.lhs = C.varCount + j then 1 else 0) + (if g.rhs = C.varCount + j then 1 else 0)).sum := by
        intro L hndL hsub
        induction L with
        | nil => rfl
        | cons u us ih =>
            have hu := hsub u List.mem_cons_self
            have ⟨hu_lt, _⟩ := (hmem_anc u).mp hu
            have hbang : C.gates[u]! = C.gates[u]'hu_lt := by simp [hu_lt]
            have hwf_u : (C.gates[u]'hu_lt).lhs < C.varCount + u ∧
                (C.gates[u]'hu_lt).rhs < C.varCount + u := hwf.2 ⟨u, hu_lt⟩
            have hdom := hpin_dom u hu
            have hl_iff : (if rwW (C.gates[u]'hu_lt).lhs = C.varCount + t then (1 : Nat) else 0) =
                (if (C.gates[u]'hu_lt).lhs = C.varCount + j then 1 else 0) := by
              by_cases h : (C.gates[u]'hu_lt).lhs = C.varCount + j
              · have h1 := (hrw_eq _ (by omega) hdom.1).mpr h
                simp only [h1, ↓reduceIte]
                simp only [h, ↓reduceIte]
              · have h1 : rwW (C.gates[u]'hu_lt).lhs ≠ C.varCount + t :=
                  fun h' => h ((hrw_eq _ (by omega) hdom.1).mp h')
                simp only [h1, ↓reduceIte]
                simp only [h, ↓reduceIte]
            have hr_iff : (if rwW (C.gates[u]'hu_lt).rhs = C.varCount + t then (1 : Nat) else 0) =
                (if (C.gates[u]'hu_lt).rhs = C.varCount + j then 1 else 0) := by
              by_cases h : (C.gates[u]'hu_lt).rhs = C.varCount + j
              · have h1 := (hrw_eq _ (by omega) hdom.2).mpr h
                simp only [h1, ↓reduceIte]
                simp only [h, ↓reduceIte]
              · have h1 : rwW (C.gates[u]'hu_lt).rhs ≠ C.varCount + t :=
                  fun h' => h ((hrw_eq _ (by omega) hdom.2).mp h')
                simp only [h1, ↓reduceIte]
                simp only [h, ↓reduceIte]
            rw [List.map_cons,
                show listWireRefs ((let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩) ::
                    us.map fun u => let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩) (C.varCount + t) =
                  (if rwW (C.gates[u]!).lhs = C.varCount + t then 1 else 0) +
                  (if rwW (C.gates[u]!).rhs = C.varCount + t then 1 else 0) +
                  listWireRefs (us.map fun u => let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩)
                    (C.varCount + t) from rfl,
                List.map_cons, List.sum_cons, hbang, hl_iff, hr_iff,
                ih (List.nodup_cons.mp hndL).2 fun u' hu' => hsub u' (List.mem_cons_of_mem u hu')]
      rw [hsub_sum ancIdx hnd (fun _ h => h)]
      -- Compare `ancIdx = (List.range C.gates.length).filter p` against `List.range C.gates.length`!
      let wfn : Nat → Nat := fun u =>
        let g := C.gates[u]!
        (if g.lhs = C.varCount + j then 1 else 0) + (if g.rhs = C.varCount + j then 1 else 0)
      have hfilt_le : ∀ (L : List Nat) (p : Nat → Bool),
          ((L.filter p).map wfn).sum ≤ (L.map wfn).sum := by
        intro L p
        induction L with
        | nil => simp
        | cons x xs ih =>
            simp only [List.filter_cons]
            cases p x with
            | false => simp; omega
            | true => simp [ih]
      have hrange_eq : ((List.range C.gates.length).map wfn).sum = listWireRefs C.gates (C.varCount + j) := by
        dsimp only [listWireRefs, wfn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range]
        have hi_lt : i < C.gates.length := by simp at hi2; exact hi2
        have hbang : C.gates[i]! = C.gates[i]'hi_lt := by simp [hi_lt]
        rw [hbang]
      exact le_trans (hfilt_le (List.range C.gates.length) _) (le_of_eq hrange_eq)
    have huse_j := hmin j hj_lt_jG
    rw [wireUses_eq_listWireRefs] at huse_j
    have hnotlt : ¬ (C.varCount + jG < C.varCount) := by omega
    have hrw_out : rwW (C.varCount + jG) = C.varCount + ancIdx.idxOf jG := by
      dsimp only [rwW]; simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left]
    change listWireRefs (ancIdx.map fun u =>
        let g := C.gates[u]!; ⟨g.op, rwW g.lhs, rwW g.rhs⟩) (C.varCount + t) +
      (if rwW (C.varCount + jG) = C.varCount + t then 1 else 0) ≤ 1
    rw [hrw_out]
    omega

/-- A `Reduced` circuit has `simplifyStep = none`, hence `C.simplify = C`. -/
theorem reduced_simplify_eq_self {C : B2Circuit} (hred : C.Reduced) : C.simplify = C := by
  have hstep : C.simplifyStep = none := by
    dsimp only [B2Circuit.simplifyStep]
    cases hfind : (List.range C.gates.length).find? (fun j =>
        match C.gates[j]? with
        | none => false
        | some g => decide (g.op.isDegenerate = true ∨ g.lhs = g.rhs ∨ wireUses C (C.varCount + j) = 0)) with
    | none => rfl
    | some j =>
        exfalso
        have hj_mem := List.mem_of_find?_eq_some hfind
        have hj_lt : j < C.gates.length := List.mem_range.mp hj_mem
        have hj_p := List.find?_some hfind
        rw [List.getElem?_eq_getElem hj_lt] at hj_p
        have ⟨h1, h2, h3⟩ := hred j hj_lt
        simp only [decide_eq_true_eq] at hj_p
        rcases hj_p with hdeg | heq | hun
        · rw [h1] at hdeg; cases hdeg
        · exact h2 heq
        · omega
  dsimp only [B2Circuit.simplify]
  cases hn : C.gates.length with
  | zero => rfl
  | succ k => simp [B2Circuit.simplifyFuel, hstep]

/-- **`Lemma 1.3` (GKW '21, Section 1.3 — Formula Reduction):**
Every well-formed `B_2` circuit `C` of size `s` can be expressed as a **disjoint OR** (`Remark 4.5`)
of at most `2 ^ ((s + 2) / 3)` (`= 2 ^ ⌈s / 3⌉`) well-formed `B_2` formulas, each of size `≤ s`
(and strictly `< s` whenever `C` is reduced and not already a formula of size `s`). -/
theorem gkw21_lemma_1_3_formula_reduction :
    ∀ (s : Nat) (C : B2Circuit), C.WellFormed → C.size ≤ s →
      ∃ Fs : List B2Circuit,
        Fs.length ≤ 2 ^ ((s + 2) / 3) ∧
        (∀ F ∈ Fs, F.WellFormed ∧ IsB2Formula F ∧ F.varCount = C.varCount ∧ F.size ≤ s ∧
          (¬ IsB2Formula C → C.size = s → C.Reduced → F.size < s)) ∧
        (∀ z : Word, z.length = C.varCount →
          (Fs.map fun F => if F.eval z then 1 else 0).sum ≤ 1) ∧
        (∀ z : Word, z.length = C.varCount → (Fs.any fun F => F.eval z) = C.eval z) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro C hwf hsz
      let C₀ := C.simplify
      have hC₀_wf : C₀.WellFormed := C.simplify_wellFormed hwf
      have hC₀_red : C₀.Reduced := C.simplify_reduced
      have hC₀_vc : C₀.varCount = C.varCount := C.simplify_varCount
      have hC₀_sz : C₀.size ≤ C.size := C.simplify_size_le
      have hC₀_ev : ∀ z : Word, z.length = C.varCount → C₀.eval z = C.eval z :=
        fun z hz => C.simplify_eval hwf hz
      -- Case 1: `C₀` is already a formula!
      by_cases hform : IsB2Formula C₀
      · refine ⟨[C₀], ?_, ?_, ?_, ?_⟩
        · simp [Nat.one_le_pow]
        · intro F hF
          rw [List.mem_singleton.mp hF]
          refine ⟨hC₀_wf, hform, hC₀_vc, by omega, fun hnot _ hred => ?_⟩
          have hC₀_eq : C₀ = C := reduced_simplify_eq_self hred
          rw [hC₀_eq] at hform
          exact absurd hform hnot
        · intro z _; simp; split_ifs <;> omega
        · intro z hz; simp [hC₀_ev z hz]
      · -- Case 2: `C₀` is NOT a formula; let `jG` be the LEAST gate with `wireUses ≥ 2`!
        have hex : ∃ j, j < C₀.gates.length ∧ 2 ≤ wireUses C₀ (C₀.varCount + j) := by
          by_contra hno; push Not at hno
          exact hform fun j hj => by have := hno j hj; omega
        classical
        obtain ⟨jG, hjG_lt, hjG_use2, hmin⟩ : ∃ jG < C₀.gates.length,
            2 ≤ wireUses C₀ (C₀.varCount + jG) ∧ ∀ j < jG, wireUses C₀ (C₀.varCount + j) ≤ 1 :=
          ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => by
            have hnot := Nat.find_min hex hj
            have hj_lt : j < C₀.gates.length := Nat.lt_trans hj (Nat.find_spec hex).1
            have : ¬ (2 ≤ wireUses C₀ (C₀.varCount + j)) := fun h => hnot ⟨hj_lt, h⟩
            omega⟩
        have hC₀_nd : ∀ g ∈ C₀.gates, g.op.isDegenerate = false := by
          intro g hg
          rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
          exact (hC₀_red i hi).1
        -- `jG` cannot be the output gate (`C₀.gates.length - 1`), because `jOut` has `gateRefCount = 0`!
        have hC₀_pos : 1 ≤ C₀.size := by dsimp only [B2Circuit.size]; omega
        obtain ⟨negOut, hout_eq⟩ := reduced_out_eq_last C₀ hC₀_wf hC₀_red hC₀_pos
        have hjG_ne_out : jG ≠ C₀.gates.length - 1 := by
          intro heq
          have hno_gate : listWireRefs C₀.gates (C₀.varCount + jG) = 0 := by
            refine listWireRefs_eq_zero _ _ fun g hg => ?_
            rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
            have hwfi : (C₀.gates[i]'hi).lhs < C₀.varCount + i ∧
                (C₀.gates[i]'hi).rhs < C₀.varCount + i := hC₀_wf.2 ⟨i, hi⟩
            exact ⟨by omega, by omega⟩
          have hjG_use2' : 2 ≤ wireUses C₀ (C₀.varCount + jG) := hjG_use2
          rw [wireUses_eq_listWireRefs, hno_gate, hout_eq] at hjG_use2'
          simp only [Nat.zero_add] at hjG_use2'
          split_ifs at hjG_use2' <;> omega
        have hjG_ref2 : 2 ≤ gateRefCount C₀ (C₀.varCount + jG) := by
          have hjG_use2' : 2 ≤ wireUses C₀ (C₀.varCount + jG) := hjG_use2
          have h1 := wireUses_eq_gateRefCount_of_ne_out C₀ hC₀_red
            (w := C₀.varCount + jG) (fun neg ho => by
              rw [hout_eq] at ho; have := (B2Out.wire.inj ho).1; omega)
          omega
        -- Subcircuits `G₀ = [jG = 0]` and `G₁ = [jG = 1]` are formulas of size `t = |ancGates jG| ≥ 1`.
        let G₀ := subcircuit C₀ jG true
        let G₁ := subcircuit C₀ jG false
        obtain ⟨hG₀_wf, hG₀_vc, hG₀_sz, _, hG₀_ev⟩ := subcircuit_spec hC₀_wf hjG_lt true
        obtain ⟨hG₁_wf, hG₁_vc, hG₁_sz, _, hG₁_ev⟩ := subcircuit_spec hC₀_wf hjG_lt false
        have hG₀_form : IsB2Formula G₀ := subcircuit_isFormula_of_first_fanout2 hC₀_wf hjG_lt hmin true
        have hG₁_form : IsB2Formula G₁ := subcircuit_isFormula_of_first_fanout2 hC₀_wf hjG_lt hmin false
        let t := (ancGates C₀ (C₀.varCount + jG)).card
        have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨⟨jG, hjG_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_ancWires_self C₀ _⟩⟩
        -- Build the decreasing list `properAnc` of proper ancestors `< jG` in `ancGates jG`.
        let properAnc := ((List.range jG).filter fun j =>
          decide (C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG))).reverse
        have hpa_len : properAnc.length + 1 = t := by
          -- Every element of `ancGates jG` is either `jG` or in `properAnc`!
          have hnd_f : ((List.range jG).filter fun j =>
              decide (C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG))).Nodup :=
            List.Nodup.filter _ List.nodup_range
          have hcard_eq : (ancGates C₀ (C₀.varCount + jG)).card =
              (((List.range jG).filter fun j =>
                decide (C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG))).toFinset.card) + 1 := by
            let S := ((List.range jG).filter fun j =>
              decide (C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG))).toFinset
            have hbij : (ancGates C₀ (C₀.varCount + jG)).card = (insert jG S).card := by
              refine Finset.card_bij (fun (j : Fin C₀.gates.length) _ => j.val) ?_ ?_ ?_
              · intro j hj
                have hja := (Finset.mem_filter.mp hj).2
                have hjle : j.val ≤ jG := by have := ancWires_le_self C₀ hC₀_wf hjG_lt _ hja; omega
                by_cases hjeq : j.val = jG
                · rw [hjeq]; exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (by simp [S]; exact ⟨by omega, hja⟩)
              · intro a _ b _ hab; exact Fin.ext hab
              · intro x hx
                rcases Finset.mem_insert.mp hx with hx_eq | hxS
                · exact ⟨⟨jG, hjG_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_ancWires_self C₀ _⟩, hx_eq.symm⟩
                · simp only [S, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hxS
                  exact ⟨⟨x, Nat.lt_trans hxS.1 hjG_lt⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS.2⟩, rfl⟩
            have hjG_not : jG ∉ S := by simp [S]
            rw [hbij, Finset.card_insert_of_notMem hjG_not]
          have htf : (((List.range jG).filter fun j =>
              decide (C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG))).toFinset.card) =
              ((List.range jG).filter fun j =>
                decide (C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG))).length :=
            List.toFinset_card_of_nodup hnd_f
          dsimp only [properAnc, t]
          rw [List.length_reverse, ← htf, hcard_eq]
        have hpa_pw : properAnc.Pairwise (· > ·) := by
          dsimp only [properAnc]
          rw [List.pairwise_reverse]
          exact List.Pairwise.filter _ List.pairwise_lt_range
        have hpa_mem : ∀ j, j ∈ properAnc ↔ j < jG ∧ C₀.varCount + j ∈ ancWires C₀ (C₀.varCount + jG) := by
          intro j; simp [properAnc]
        -- Helper producing reduced circuit `C_b` of size `≤ C₀.size - t - 2` when `jG = b`.
        have hbranch : ∀ b : Bool, ∃ C_b : B2Circuit,
            C_b.WellFormed ∧ C_b.varCount = C₀.varCount ∧ C_b.size + t + 2 ≤ C₀.size ∧
            ∀ z : Word, z.length = C₀.varCount →
              evalWire C₀ z (C₀.varCount + jG) = b → C_b.eval z = C₀.eval z := by
          intro b
          let C₁ := C₀.removeGate jG (.const b)
          have hC₁_wf : C₁.WellFormed :=
            C₀.removeGate_wellFormed hC₀_wf hjG_lt (by simp [B2Out.valid])
          have hC₁_sz : C₁.size + 1 = C₀.size := C₀.removeGate_size hjG_lt (.const b)
          have hC₁_nd : C₁.nonDegenerateCount + 3 ≤ C₀.size := by
            have h1 := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd hjG_lt b
            have h2 : (C₀.removeGate jG (.const b)).nonDegenerateCount = C₁.nonDegenerateCount := rfl
            omega
          have hget_lt : ∀ (i : Nat) (hi : i < jG) (hi1 : i < C₁.gates.length),
              C₁.gates[i]'hi1 = C₀.gates[i]'(Nat.lt_trans hi hjG_lt) := by
            intro i hi hi1
            let tk := C₀.gates.take jG
            have htk : i < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
            exact (List.getElem_append_left htk).trans List.getElem_take
          have hget_ge : ∀ (i : Nat) (hge : jG ≤ i) (hi1 : i < C₁.gates.length),
              C₁.gates[i]'hi1 = substWireInGate (C₀.varCount + jG) (.const b)
                (C₀.gates[i + 1]'(by dsimp only [C₁, B2Circuit.size] at hC₁_sz hi1; omega)) := by
            intro i hge hi1
            let tk := C₀.gates.take jG
            let dp := C₀.gates.drop (jG + 1)
            let tail := dp.map (substWireInGate (C₀.varCount + jG) (.const b))
            have htk_len : tk.length = jG := List.length_take_of_le (Nat.le_of_lt hjG_lt)
            have hidx_dp : i - tk.length < dp.length := by
              dsimp only [dp]; rw [List.length_drop]
              dsimp only [C₁, B2Circuit.size] at hC₁_sz hi1; omega
            have hidx_tail : i - tk.length < tail.length := by
              dsimp only [tail]; rw [List.length_map]; exact hidx_dp
            have ha : C₁.gates[i]'hi1 = tail[i - tk.length]'hidx_tail :=
              List.getElem_append_right (by rw [List.length_take_of_le (Nat.le_of_lt hjG_lt)]; omega)
            have hmp : tail[i - tk.length]'hidx_tail =
                substWireInGate (C₀.varCount + jG) (.const b) (dp[i - tk.length]'hidx_dp) :=
              List.getElem_map _
            have hdp : dp[i - tk.length]'hidx_dp =
                C₀.gates[jG + 1 + (i - tk.length)]'(by dsimp only [C₁, B2Circuit.size] at hC₁_sz hi1; omega) :=
              List.getElem_drop
            exact (ha.trans hmp).trans (by rw [hdp]; congr 2; omega)
          have hpa_only_anc : ∀ j ∈ properAnc,
              (∀ u (hu : u < C₀.gates.length), u ≠ jG → u ∉ properAnc →
                (C₀.gates[u]'hu).lhs ≠ C₀.varCount + j ∧ (C₀.gates[u]'hu).rhs ≠ C₀.varCount + j) ∧
              (∀ neg, C₀.out ≠ .wire (C₀.varCount + j) neg) := by
            intro j hj
            have ⟨hj_lt_jG, hj_anc⟩ := (hpa_mem j).mp hj
            obtain ⟨j₁, hj₁_anc, hj₁_reads⟩ := proper_ancWire_has_consumer_in_ancGates C₀ hC₀_wf
              hjG_lt hj_anc (by omega)
            have huniq := wireUses_le_one_unique_reader (hmin j hj_lt_jG) j₁.isLt hj₁_reads
            refine ⟨fun u hu hu_ne hu_not => ?_, huniq.2⟩
            have hu_ne1 : u ≠ j₁.val := by
              intro heq
              have hj₁_w := (Finset.mem_filter.mp hj₁_anc).2
              have hj₁_le : j₁.val ≤ jG := by
                have := ancWires_le_self C₀ hC₀_wf hjG_lt _ hj₁_w; omega
              exact hu_not ((hpa_mem u).mpr ⟨by omega, heq ▸ hj₁_w⟩)
            exact huniq.1 u hu hu_ne1
          have hpa_nd₁ : ∀ j ∈ properAnc, ∃ hj : j < C₁.gates.length,
              (C₁.gates[j]'hj).op.isDegenerate = false := by
            intro j hj
            have ⟨hj_lt_jG, _⟩ := (hpa_mem j).mp hj
            have hj1 : j < C₁.gates.length := by dsimp only [B2Circuit.size] at hC₁_sz; omega
            refine ⟨hj1, ?_⟩
            rw [hget_lt j hj_lt_jG hj1]
            exact hC₀_nd _ (List.getElem_mem (Nat.lt_trans hj_lt_jG hjG_lt))
          have hpa_closed₁ : ∀ j ∈ properAnc, ∀ u (hu : u < C₁.gates.length), u ∉ properAnc →
              (C₁.gates[u]'hu).lhs ≠ C₁.varCount + j ∧ (C₁.gates[u]'hu).rhs ≠ C₁.varCount + j := by
            intro j hj u hu hu_not
            have ⟨hj_lt_jG, _⟩ := (hpa_mem j).mp hj
            by_cases hlt : u < jG
            · rw [hget_lt u hlt hu]
              exact (hpa_only_anc j hj).1 u (Nat.lt_trans hlt hjG_lt) (by omega) hu_not
            · rw [hget_ge u (by omega) hu]
              have hu1_lt : u + 1 < C₀.gates.length := by dsimp only [B2Circuit.size] at hC₁_sz; omega
              have hu1_not : u + 1 ∉ properAnc := fun h => by have := ((hpa_mem _).mp h).1; omega
              have hno := (hpa_only_anc j hj).1 (u + 1) hu1_lt (by omega) hu1_not
              have hvar : 1 ≤ C₀.varCount := by
                have h0 : 0 < C₀.gates.length := by omega
                have hwf0 : (C₀.gates[0]'h0).lhs < C₀.varCount + 0 ∧
                    (C₀.gates[0]'h0).rhs < C₀.varCount + 0 := hC₀_wf.2 ⟨0, h0⟩
                omega
              let g := C₀.gates[u + 1]'hu1_lt
              have hno_g : g.lhs ≠ C₀.varCount + j ∧ g.rhs ≠ C₀.varCount + j := hno
              change (substWireInGate (C₀.varCount + jG) (.const b) g).lhs ≠ C₀.varCount + j ∧
                (substWireInGate (C₀.varCount + jG) (.const b) g).rhs ≠ C₀.varCount + j
              dsimp only [substWireInGate]
              by_cases hl : g.lhs = C₀.varCount + jG <;>
              by_cases hr : g.rhs = C₀.varCount + jG
              · simp only [hl, hr, and_self, ↓reduceIte]
                omega
              · simp only [hl, hr, and_false, ↓reduceIte]
                exact ⟨by omega, by split_ifs <;> omega⟩
              · simp only [hl, hr, false_and, ↓reduceIte]
                exact ⟨by split_ifs <;> omega, by omega⟩
              · simp only [hl, hr, false_and, ↓reduceIte]
                exact ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩
          have hpa_out₁ : ∀ j ∈ properAnc, ∀ neg, C₁.out ≠ .wire (C₁.varCount + j) neg := by
            intro j hj neg ho
            have ⟨hj_lt_jG, _⟩ := (hpa_mem j).mp hj
            dsimp only [C₁, B2Circuit.removeGate] at ho
            rw [hout_eq] at ho
            dsimp only [substWireInOut] at ho
            have hne_out : C₀.varCount + (C₀.gates.length - 1) ≠ C₀.varCount + jG := by omega
            simp only [hne_out, ↓reduceIte] at ho
            have hinj := (B2Out.wire.inj ho).1
            split_ifs at hinj <;> omega
          obtain ⟨C₂, hC₂_wf, hC₂_vc, hC₂_nd, hC₂_ev⟩ :=
            dropClosedUnusedPrefix properAnc C₁ hC₁_wf hpa_pw hpa_nd₁ hpa_closed₁ hpa_out₁
          refine ⟨C₂.simplify, C₂.simplify_wellFormed hC₂_wf,
            by rw [C₂.simplify_varCount, hC₂_vc]; rfl, ?_, fun z hz hew => ?_⟩
          · have hsz2 := C₂.simplify_size_le_nonDegenerate
            omega
          · rw [C₂.simplify_eval hC₂_wf (by rw [hC₂_vc]; exact hz), hC₂_ev z hz]
            have hev1 := removeGate_evalWire_at_z C₀ hjG_lt (rep := .const b) (by simp [B2Out.valid])
              z (by dsimp only [B2Out.eval]; exact hew.symm)
            exact hev1.2
        obtain ⟨C_f, hCf_wf, hCf_vc, hCf_sz, hCf_ev⟩ := hbranch false
        obtain ⟨C_t, hCt_wf, hCt_vc, hCt_sz, hCt_ev⟩ := hbranch true
        have hs_ge3 : 3 ≤ s := by omega
        have hs'_lt : s - t - 2 < s := by omega
        obtain ⟨Fs₀, hlen₀, hF₀, hsum₀, hev₀⟩ := ih (s - t - 2) hs'_lt C_f hCf_wf (by omega)
        obtain ⟨Fs₁, hlen₁, hF₁, hsum₁, hev₁⟩ := ih (s - t - 2) hs'_lt C_t hCt_wf (by omega)
        let res₀ := Fs₀.map fun F => andB2Formula G₀ F
        let res₁ := Fs₁.map fun F => andB2Formula G₁ F
        refine ⟨res₀ ++ res₁, ?_, ?_, ?_, ?_⟩
        · simp only [res₀, res₁, List.length_append, List.length_map]
          have hpow : 2 ^ ((s - t - 2 + 2) / 3) + 2 ^ ((s - t - 2 + 2) / 3) ≤ 2 ^ ((s + 2) / 3) := by
            have hexp : (s - t - 2 + 2) / 3 + 1 ≤ (s + 2) / 3 := by omega
            calc 2 ^ ((s - t - 2 + 2) / 3) + 2 ^ ((s - t - 2 + 2) / 3)
                = 2 ^ ((s - t - 2 + 2) / 3 + 1) := by rw [Nat.pow_succ]; omega
              _ ≤ 2 ^ ((s + 2) / 3) := Nat.pow_le_pow_right (by omega) hexp
          omega
        · intro F hF
          rcases List.mem_append.mp hF with h0 | h1
          · rcases List.mem_map.mp h0 with ⟨F', hF', rfl⟩
            obtain ⟨hwf', hf', hvc', hsz', _⟩ := hF₀ F' hF'
            obtain ⟨hwfa, hfa, hvca, hsza, _⟩ :=
              andB2Formula_spec hG₀_wf hwf' hG₀_form hf' (by omega)
            refine ⟨hwfa, hfa, by dsimp only [G₀] at *; omega, by dsimp only [G₀, t] at *; omega,
              fun _ _ _ => by dsimp only [G₀, t] at *; omega⟩
          · rcases List.mem_map.mp h1 with ⟨F', hF', rfl⟩
            obtain ⟨hwf', hf', hvc', hsz', _⟩ := hF₁ F' hF'
            obtain ⟨hwfa, hfa, hvca, hsza, _⟩ :=
              andB2Formula_spec hG₁_wf hwf' hG₁_form hf' (by omega)
            refine ⟨hwfa, hfa, by dsimp only [G₁] at *; omega, by dsimp only [G₁, t] at *; omega,
              fun _ _ _ => by dsimp only [G₁, t] at *; omega⟩
        · intro z hz
          have hz₀ : z.length = C₀.varCount := by omega
          simp only [List.map_append, List.sum_append]
          have hsum_map : ∀ (G : B2Circuit) (Fs : List B2Circuit) (b : Bool),
              G.WellFormed → IsB2Formula G → G.varCount = C₀.varCount →
              (∀ F ∈ Fs, F.WellFormed ∧ IsB2Formula F ∧ F.varCount = C₀.varCount) →
              G.eval z = b →
              ((Fs.map fun F => andB2Formula G F).map fun F => if F.eval z then 1 else 0).sum =
                if b then (Fs.map fun F => if F.eval z then 1 else 0).sum else 0 := by
            intro G Fs b hGw hGf hGv hFs hGe
            induction Fs with
            | nil => simp
            | cons F Fs' ihF =>
                simp only [List.map_cons, List.sum_cons]
                obtain ⟨hFw, hFf, hFv⟩ := hFs F List.mem_cons_self
                have hae := (andB2Formula_spec hGw hFw hGf hFf (by omega)).2.2.2.2 z
                rw [hae, hGe, ihF (fun F' hF' => hFs F' (List.mem_cons_of_mem F hF'))]
                cases b <;> simp
          have hG₀_z : G₀.eval z = !(evalWire C₀ z (C₀.varCount + jG)) := by
            simpa [Bool.xor_true] using hG₀_ev z
          have hG₁_z : G₁.eval z = evalWire C₀ z (C₀.varCount + jG) := by
            simpa [Bool.xor_false] using hG₁_ev z
          rw [hsum_map G₀ Fs₀ _ hG₀_wf hG₀_form hG₀_vc
                (fun F hF => let h := hF₀ F hF; ⟨h.1, h.2.1, by omega⟩) hG₀_z,
              hsum_map G₁ Fs₁ _ hG₁_wf hG₁_form hG₁_vc
                (fun F hF => let h := hF₁ F hF; ⟨h.1, h.2.1, by omega⟩) hG₁_z]
          cases evalWire C₀ z (C₀.varCount + jG)
          · simpa using hsum₀ z (by omega)
          · simpa using hsum₁ z (by omega)
        · intro z hz
          have hz₀ : z.length = C₀.varCount := by omega
          rw [← hC₀_ev z hz, List.any_append]
          have hany_map : ∀ (G : B2Circuit) (Fs : List B2Circuit),
              G.WellFormed → IsB2Formula G → G.varCount = C₀.varCount →
              (∀ F ∈ Fs, F.WellFormed ∧ IsB2Formula F ∧ F.varCount = C₀.varCount) →
              ((Fs.map fun F => andB2Formula G F).any fun F => F.eval z) =
                (G.eval z && (Fs.any fun F => F.eval z)) := by
            intro G Fs hGw hGf hGv hFs
            induction Fs with
            | nil => simp
            | cons F Fs' ihF =>
                simp only [List.map_cons, List.any_cons]
                obtain ⟨hFw, hFf, hFv⟩ := hFs F List.mem_cons_self
                have hae := (andB2Formula_spec hGw hFw hGf hFf (by omega)).2.2.2.2 z
                rw [hae, ihF (fun F' hF' => hFs F' (List.mem_cons_of_mem F hF'))]
                cases G.eval z <;> simp
          rw [hany_map G₀ Fs₀ hG₀_wf hG₀_form hG₀_vc
                (fun F hF => let h := hF₀ F hF; ⟨h.1, h.2.1, by omega⟩),
              hany_map G₁ Fs₁ hG₁_wf hG₁_form hG₁_vc
                (fun F hF => let h := hF₁ F hF; ⟨h.1, h.2.1, by omega⟩)]
          have hG₀_z : G₀.eval z = !(evalWire C₀ z (C₀.varCount + jG)) := by
            simpa [Bool.xor_true] using hG₀_ev z
          have hG₁_z : G₁.eval z = evalWire C₀ z (C₀.varCount + jG) := by
            simpa [Bool.xor_false] using hG₁_ev z
          rw [hG₀_z, hG₁_z]
          cases hw : evalWire C₀ z (C₀.varCount + jG)
          · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
            rw [hev₀ z (by omega), hCf_ev z hz₀ hw]
          · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
            rw [hev₁ z (by omega), hCt_ev z hz₀ hw]

/-- Helper: in any well-formed `B2Circuit`, if gate `j` has `wireDepth ≥ 2`, one of its inputs
is a gate `j' < j` with `wireDepth = wireDepth(j) - 1`. -/
theorem exists_pred_of_depth {C : B2Circuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) (hd : 2 ≤ wireDepth C (C.varCount + j)) :
    ∃ j' : Nat, ∃ _hj' : j' < C.gates.length, j' < j ∧
      wireDepth C (C.varCount + j') + 1 = wireDepth C (C.varCount + j) ∧
      ((C.gates[j]'hj).lhs = C.varCount + j' ∨ (C.gates[j]'hj).rhs = C.varCount + j') := by
  have hdg := wireDepth_gate C hwf hj
  have hwfj : (C.gates[j]'hj).lhs < C.varCount + j ∧ (C.gates[j]'hj).rhs < C.varCount + j :=
    hwf.2 ⟨j, hj⟩
  by_cases hle : wireDepth C (C.gates[j]'hj).rhs ≤ wireDepth C (C.gates[j]'hj).lhs
  · have hdl : wireDepth C (C.gates[j]'hj).lhs + 1 = wireDepth C (C.varCount + j) := by omega
    have hgt : C.varCount ≤ (C.gates[j]'hj).lhs := by
      by_contra hlt
      have h0 := wireDepth_input C (by omega : (C.gates[j]'hj).lhs < C.varCount)
      omega
    refine ⟨(C.gates[j]'hj).lhs - C.varCount, by omega, by omega, ?_, Or.inl (by omega)⟩
    have heq : C.varCount + ((C.gates[j]'hj).lhs - C.varCount) = (C.gates[j]'hj).lhs := by omega
    rw [heq]; exact hdl
  · have hdr : wireDepth C (C.gates[j]'hj).rhs + 1 = wireDepth C (C.varCount + j) := by omega
    have hgt : C.varCount ≤ (C.gates[j]'hj).rhs := by
      by_contra hlt
      have h0 := wireDepth_input C (by omega : (C.gates[j]'hj).rhs < C.varCount)
      omega
    refine ⟨(C.gates[j]'hj).rhs - C.varCount, by omega, by omega, ?_, Or.inr (by omega)⟩
    have heq : C.varCount + ((C.gates[j]'hj).rhs - C.varCount) = (C.gates[j]'hj).rhs := by omega
    rw [heq]; exact hdr

/-- Stepping backwards from any gate of depth `≥ d` reaches a gate of exact depth `d` (`d ≥ 1`). -/
theorem exists_gate_of_exact_depth {C : B2Circuit} (hwf : C.WellFormed) :
    ∀ (k d : Nat), 1 ≤ d → ∀ (j : Nat) (_hj : j < C.gates.length),
      wireDepth C (C.varCount + j) = d + k →
      ∃ j' : Nat, j' < C.gates.length ∧ wireDepth C (C.varCount + j') = d := by
  intro k
  induction k with
  | zero => intro d _ j hj hd; exact ⟨j, hj, hd⟩
  | succ k ih =>
      intro d hd_pos j hj hd
      obtain ⟨j₁, hj₁, _, hd₁, _⟩ := exists_pred_of_depth hwf hj (by omega)
      exact ih d hd_pos j₁ hj₁ (by omega)

/-- **Depth-`1..5` Chain Extraction:** Whenever the output gate has `wireDepth ≥ 5`, there exist
five gates `jA < jB < jC < jE < jF` of exact depths `1, 2, 3, 4, 5` with `jA → jB → jC → jE → jF`. -/
theorem exists_depth5_chain {C : B2Circuit} (hwf : C.WellFormed)
    {jOut : Nat} (hjOut : jOut < C.gates.length) (hd5 : 5 ≤ wireDepth C (C.varCount + jOut)) :
    ∃ (jA jB jC jE jF : Nat)
      (_hjA : jA < C.gates.length) (hjB : jB < C.gates.length)
      (hjC : jC < C.gates.length) (hjE : jE < C.gates.length)
      (hjF : jF < C.gates.length),
      jA < jB ∧ jB < jC ∧ jC < jE ∧ jE < jF ∧
      wireDepth C (C.varCount + jA) = 1 ∧
      wireDepth C (C.varCount + jB) = 2 ∧
      wireDepth C (C.varCount + jC) = 3 ∧
      wireDepth C (C.varCount + jE) = 4 ∧
      wireDepth C (C.varCount + jF) = 5 ∧
      ((C.gates[jB]'hjB).lhs = C.varCount + jA ∨ (C.gates[jB]'hjB).rhs = C.varCount + jA) ∧
      ((C.gates[jC]'hjC).lhs = C.varCount + jB ∨ (C.gates[jC]'hjC).rhs = C.varCount + jB) ∧
      ((C.gates[jE]'hjE).lhs = C.varCount + jC ∨ (C.gates[jE]'hjE).rhs = C.varCount + jC) ∧
      ((C.gates[jF]'hjF).lhs = C.varCount + jE ∨ (C.gates[jF]'hjF).rhs = C.varCount + jE) := by
  obtain ⟨jF, hjF, hdF⟩ :=
    exists_gate_of_exact_depth hwf (wireDepth C (C.varCount + jOut) - 5) 5 (by omega) jOut hjOut
      (by omega)
  obtain ⟨jE, hjE, hEF, hdE, hFE⟩ := exists_pred_of_depth hwf hjF (by omega)
  obtain ⟨jC, hjC, hCE, hdC, hEC⟩ := exists_pred_of_depth hwf hjE (by omega)
  obtain ⟨jB, hjB, hBC, hdB, hCB⟩ := exists_pred_of_depth hwf hjC (by omega)
  obtain ⟨jA, hjA, hAB, hdA, hBA⟩ := exists_pred_of_depth hwf hjB (by omega)
  exact ⟨jA, jB, jC, jE, jF, hjA, hjB, hjC, hjE, hjF, hAB, hBC, hCE, hEF,
    by omega, by omega, by omega, by omega, hdF, hBA, hCB, hEC, hFE⟩

/-- If `gateRefCount C w ≥ 2`, then for any single gate `jB`, there exists another gate `jU ≠ jB`
in `C` that reads wire `w`. -/
theorem exists_other_reader_of_refCount_ge_2 {C : B2Circuit} {w jB : Nat}
    (href : 2 ≤ gateRefCount C w) :
    ∃ jU : Nat, ∃ hjU : jU < C.gates.length, jU ≠ jB ∧
      ((C.gates[jU]'hjU).lhs = w ∨ (C.gates[jU]'hjU).rhs = w) := by
  -- Use `List.range C.gates.length` filtered by `g_j reads w`!
  let idx := (List.range C.gates.length).filter fun j =>
    let g := C.gates[j]!
    decide (g.lhs = w ∨ g.rhs = w)
  have hlen : idx.length = gateRefCount C w := by
    dsimp only [idx, gateRefCount]
    have haux : ∀ (gs : List B2Gate) (p : B2Gate → Bool),
        ((List.range gs.length).filter fun j => p gs[j]!).length = (gs.filter p).length := by
      intro gs p
      induction gs using List.reverseRecOn with
      | nil => simp
      | append_singleton xs x ih =>
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
            List.length_append, List.filter_append, List.length_append]
          let xx := xs ++ [x]
          have h1 : ((List.range xs.length).filter fun j => p xx[j]!).length =
              ((List.range xs.length).filter fun j => p xs[j]!).length := by
            congr 1
            refine List.filter_congr fun j hj => ?_
            have hlt : j < xs.length := List.mem_range.mp hj
            have hbang1 : xx[j]! = xx[j]'(by simp [xx]; omega) := by
              have hlt' : j < xx.length := by simp [xx]; omega
              simp [hlt']
            have hbang2 : xs[j]! = xs[j]'hlt := by simp [hlt]
            rw [hbang1, hbang2]
            exact congrArg p (List.getElem_append_left hlt)
          have h2 : (([xs.length]).filter fun j => p xx[j]!).length =
              ([x].filter p).length := by
            have hbang : xx[xs.length]! = x := by
              have hlt : xs.length < xx.length := by simp [xx]
              rw [getElem!_pos xx xs.length hlt]
              have hr : xx[xs.length]'hlt = [x][xs.length - xs.length]'(by simp) :=
                List.getElem_append_right (le_refl _)
              simpa using hr
            simp only [List.filter_cons, hbang, List.filter_nil]
            cases p x <;> rfl
          rw [h1, ih, h2]
    exact haux C.gates (fun g => decide (g.lhs = w ∨ g.rhs = w))
  have hnd : idx.Nodup := List.Nodup.filter _ List.nodup_range
  have hlen2 : 2 ≤ idx.length := by omega
  cases hidx : idx with
  | nil => rw [hidx] at hlen2; simp at hlen2
  | cons a rest =>
      cases hrest : rest with
      | nil => rw [hidx, hrest] at hlen2; simp at hlen2
      | cons b rest' =>
          have hne : a ≠ b := by
            rw [hidx, hrest] at hnd
            exact fun h => (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self)
          have hget : ∀ u, u ∈ idx → ∃ hu : u < C.gates.length,
              (C.gates[u]'hu).lhs = w ∨ (C.gates[u]'hu).rhs = w := by
            intro u hu
            simp only [idx, List.mem_filter, List.mem_range, decide_eq_true_eq] at hu
            have hbang : C.gates[u]! = C.gates[u]'hu.1 := by simp [hu.1]
            rw [hbang] at hu
            exact ⟨hu.1, hu.2⟩
          by_cases ha : a ≠ jB
          · obtain ⟨hua, hra⟩ := hget a (by rw [hidx]; exact List.mem_cons_self)
            exact ⟨a, hua, ha, hra⟩
          · obtain ⟨hub, hrb⟩ := hget b (by rw [hidx, hrest]; exact List.mem_cons_of_mem a List.mem_cons_self)
            exact ⟨b, hub, fun h => hne (by omega), hrb⟩

/-- Solving an `isLinearXor` gate for either input: `op.eval a d = b ↔ a = xor d (xor b c)`. -/
theorem b2Op_isLinearXor_solve {op : B2Op} (h : op.isLinearXor = true) :
    ∃ c : Bool, ∀ a d b : Bool,
      (op.eval a d = b → a = xor d (xor b c)) ∧ (op.eval d a = b → a = xor d (xor b c)) := by
  rcases op.isLinearXor_eval_eq h with hxor | hxnor
  · refine ⟨false, fun a d b => ⟨fun he => ?_, fun he => ?_⟩⟩
    · rw [hxor] at he; cases a <;> cases d <;> cases b <;> simp_all
    · rw [hxor] at he; cases a <;> cases d <;> cases b <;> simp_all
  · refine ⟨true, fun a d b => ⟨fun he => ?_, fun he => ?_⟩⟩
    · rw [hxnor] at he; cases a <;> cases d <;> cases b <;> simp_all
    · rw [hxnor] at he; cases a <;> cases d <;> cases b <;> simp_all

/-- Every gate reading wire `w` contributes at least `1` to `gateRefCount C w`. -/
theorem gateRefCount_pos_of_reader {C : B2Circuit} {j w : Nat} (hj : j < C.gates.length)
    (hr : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) :
    1 ≤ gateRefCount C w := by
  dsimp only [gateRefCount]
  have hmem : C.gates[j]'hj ∈ C.gates.filter fun g => decide (g.lhs = w ∨ g.rhs = w) :=
    List.mem_filter.mpr ⟨List.getElem_mem hj, decide_eq_true hr⟩
  exact List.length_pos_of_mem hmem

/-- If `C.nonDegenerateCount = C.size`, then every gate in `C.gates` is non-degenerate. -/
theorem all_nonDegenerate_of_count_eq_size {C : B2Circuit}
    (h : C.nonDegenerateCount = C.size) :
    ∀ g ∈ C.gates, g.op.isDegenerate = false := by
  intro g hg
  have haux : ∀ (gs : List B2Gate), (gs.filter fun x => !x.op.isDegenerate).length = gs.length →
      ∀ x ∈ gs, x.op.isDegenerate = false := by
    intro gs
    induction gs with
    | nil => intro _ _ hx; exact nomatch hx
    | cons x xs ih =>
        intro hlen y hy
        simp only [List.filter_cons, List.length_cons] at hlen
        have hxle : (xs.filter fun z => !z.op.isDegenerate).length ≤ xs.length :=
          List.length_filter_le _ _
        cases hxd : x.op.isDegenerate with
        | true => simp [hxd] at hlen; omega
        | false =>
            simp only [hxd, Bool.not_false, ↓reduceIte, List.length_cons] at hlen
            rcases List.mem_cons.mp hy with rfl | hmem
            · exact hxd
            · exact ih (by omega) y hmem
  exact haux C.gates h g hg

/-! ### Section 3: Pure-`Nat` Branching Arithmetic, Repaired `Theorem 4.4`, & `Theorem 1.1` -/

/-- Exact `Nat` power-cancellation helper (`a ^ k ≤ b ^ k → a ≤ b` for `k ≥ 1`). -/
private theorem nat_le_of_pow_le_pow {a b k : Nat} (hk : 1 ≤ k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hltp : b ^ k < a ^ k := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Exact `Nat` witness inequality 1 for the `(3, 5)` branching split `10/17 + 7/17 = 1`:
`17 ^ 39 ≤ 2 ^ 30 * 10 ^ 39` (factored via `17 ^ 13 ≤ 2 ^ 10 * 10 ^ 13`). -/
theorem gkw21_branch_17_10_pow39 : 17 ^ 39 ≤ 2 ^ 30 * 10 ^ 39 := by
  have h13 : 17 ^ 13 ≤ 2 ^ 10 * 10 ^ 13 := by norm_num
  have h3 := Nat.pow_le_pow_left h13 3
  calc 17 ^ 39 = (17 ^ 13) ^ 3 := by ring
    _ ≤ (2 ^ 10 * 10 ^ 13) ^ 3 := h3
    _ = 2 ^ 30 * 10 ^ 39 := by ring

/-- Exact `Nat` witness inequality 2 for the `(3, 5)` branching split `10/17 + 7/17 = 1`:
`17 ^ 39 ≤ 2 ^ 50 * 7 ^ 39` (factored via `17 ^ 13 ≤ 103000 * 7 ^ 13` and `103000 ^ 3 ≤ 2 ^ 50`). -/
theorem gkw21_branch_17_7_pow39 : 17 ^ 39 ≤ 2 ^ 50 * 7 ^ 39 := by
  have h13 : 17 ^ 13 ≤ 103000 * 7 ^ 13 := by norm_num
  have h103 : 103000 ^ 3 ≤ 2 ^ 50 := by norm_num
  have h3 := Nat.pow_le_pow_left h13 3
  calc 17 ^ 39 = (17 ^ 13) ^ 3 := by ring
    _ ≤ (103000 * 7 ^ 13) ^ 3 := h3
    _ = 103000 ^ 3 * 7 ^ 39 := by ring
    _ ≤ 2 ^ 50 * 7 ^ 39 := Nat.mul_le_mul_right _ h103

/-- **Pure-`Nat` `(s - 3, s - 5)` Branching Lemma (`gkw21_branch_3_5_nat`):**
If `p₀ ^ 39 ≤ 2 ^ (10 * (s - 3))` and `p₁ ^ 39 ≤ 2 ^ (10 * (s - 5))` (with `5 ≤ s`), then
`(p₀ + p₁) ^ 39 ≤ 2 ^ (10 * s)` — proved purely in `Nat` via the binomial expansion of
`(17 * p₀ + 17 * p₁) ^ 39` and `10 + 7 = 17`, completely avoiding the paper's faulty ceiling IH. -/
theorem gkw21_branch_3_5_nat {p₀ p₁ s : Nat} (hs : 5 ≤ s)
    (h₀ : p₀ ^ 39 ≤ 2 ^ (10 * (s - 3)))
    (h₁ : p₁ ^ 39 ≤ 2 ^ (10 * (s - 5))) :
    (p₀ + p₁) ^ 39 ≤ 2 ^ (10 * s) := by
  have hp₀ : (17 * p₀) ^ 39 ≤ (10 ^ 39) * 2 ^ (10 * s) := by
    calc (17 * p₀) ^ 39 = 17 ^ 39 * p₀ ^ 39 := by ring
      _ ≤ (2 ^ 30 * 10 ^ 39) * 2 ^ (10 * (s - 3)) :=
          Nat.mul_le_mul gkw21_branch_17_10_pow39 h₀
      _ = 10 ^ 39 * (2 ^ 30 * 2 ^ (10 * (s - 3))) := by ring
      _ = 10 ^ 39 * 2 ^ (30 + 10 * (s - 3)) := by rw [← Nat.pow_add]
      _ = 10 ^ 39 * 2 ^ (10 * s) := by congr 2; omega
  have hp₁ : (17 * p₁) ^ 39 ≤ (7 ^ 39) * 2 ^ (10 * s) := by
    calc (17 * p₁) ^ 39 = 17 ^ 39 * p₁ ^ 39 := by ring
      _ ≤ (2 ^ 50 * 7 ^ 39) * 2 ^ (10 * (s - 5)) :=
          Nat.mul_le_mul gkw21_branch_17_7_pow39 h₁
      _ = 7 ^ 39 * (2 ^ 50 * 2 ^ (10 * (s - 5))) := by ring
      _ = 7 ^ 39 * 2 ^ (50 + 10 * (s - 5)) := by rw [← Nat.pow_add]
      _ = 7 ^ 39 * 2 ^ (10 * s) := by congr 2; omega
  -- Termwise bound for each `k ∈ Finset.range 40`:
  -- `(17 * p₀)^k * (17 * p₁)^(39 - k) ≤ 10^k * 7^(39 - k) * 2^(10 * s)`!
  have hterm : ∀ k ∈ Finset.range 40,
      (17 * p₀) ^ k * (17 * p₁) ^ (39 - k) ≤ 10 ^ k * 7 ^ (39 - k) * 2 ^ (10 * s) := by
    intro k hk
    have hkle : k ≤ 39 := by have := Finset.mem_range.mp hk; omega
    refine nat_le_of_pow_le_pow (k := 39) (by omega) ?_
    have hpow0 := Nat.pow_le_pow_left hp₀ k
    have hpow1 := Nat.pow_le_pow_left hp₁ (39 - k)
    have hmul := Nat.mul_le_mul hpow0 hpow1
    have hsum : k + (39 - k) = 39 := by omega
    calc ((17 * p₀) ^ k * (17 * p₁) ^ (39 - k)) ^ 39
        = ((17 * p₀) ^ k) ^ 39 * ((17 * p₁) ^ (39 - k)) ^ 39 := by rw [mul_pow]
      _ = ((17 * p₀) ^ 39) ^ k * ((17 * p₁) ^ 39) ^ (39 - k) := by
          rw [← pow_mul, ← pow_mul, mul_comm k 39, mul_comm (39 - k) 39, pow_mul, pow_mul]
      _ ≤ (10 ^ 39 * 2 ^ (10 * s)) ^ k * (7 ^ 39 * 2 ^ (10 * s)) ^ (39 - k) := hmul
      _ = ((10 ^ 39) ^ k * (7 ^ 39) ^ (39 - k)) *
          ((2 ^ (10 * s)) ^ k * (2 ^ (10 * s)) ^ (39 - k)) := by
          rw [mul_pow, mul_pow]; ring
      _ = (10 ^ k * 7 ^ (39 - k)) ^ 39 * (2 ^ (10 * s)) ^ (k + (39 - k)) := by
          rw [mul_pow, ← pow_mul 10, ← pow_mul 10, ← pow_mul 7, ← pow_mul 7,
            mul_comm 39 k, mul_comm 39 (39 - k), ← Nat.pow_add]
      _ = (10 ^ k * 7 ^ (39 - k) * 2 ^ (10 * s)) ^ 39 := by rw [hsum, ← mul_pow]
  have hbig : 17 ^ 39 * (p₀ + p₁) ^ 39 ≤ 17 ^ 39 * 2 ^ (10 * s) := by
    have hbin17 : (10 + 7) ^ 39 = ∑ k ∈ Finset.range 40, 10 ^ k * 7 ^ (39 - k) * Nat.choose 39 k := by
      simpa using add_pow (10 : Nat) 7 39
    calc 17 ^ 39 * (p₀ + p₁) ^ 39
        = (17 * p₀ + 17 * p₁) ^ 39 := by ring
      _ = ∑ k ∈ Finset.range 40, (17 * p₀) ^ k * (17 * p₁) ^ (39 - k) * Nat.choose 39 k := by
          simpa using add_pow (17 * p₀) (17 * p₁) 39
      _ ≤ ∑ k ∈ Finset.range 40, (10 ^ k * 7 ^ (39 - k) * 2 ^ (10 * s)) * Nat.choose 39 k :=
          Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _ (hterm k hk)
      _ = (∑ k ∈ Finset.range 40, 10 ^ k * 7 ^ (39 - k) * Nat.choose 39 k) * 2 ^ (10 * s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = (10 + 7) ^ 39 * 2 ^ (10 * s) := by rw [← hbin17]
      _ = 17 ^ 39 * 2 ^ (10 * s) := by norm_num
  exact Nat.le_of_mul_le_mul_left hbig (by positivity)

/-- Pure-`Nat` symmetric `(s - 4, s - 4)` branching helper (`p₀^39, p₁^39 ≤ 2^(10*(s-4))`). -/
theorem gkw21_branch_4_4_nat {p₀ p₁ s : Nat} (hs : 4 ≤ s)
    (h₀ : p₀ ^ 39 ≤ 2 ^ (10 * (s - 4)))
    (h₁ : p₁ ^ 39 ≤ 2 ^ (10 * (s - 4))) :
    (p₀ + p₁) ^ 39 ≤ 2 ^ (10 * s) := by
  have hm : max p₀ p₁ ^ 39 ≤ 2 ^ (10 * (s - 4)) := by
    rcases le_total p₀ p₁ with h | h
    · rw [max_eq_right h]; exact h₁
    · rw [max_eq_left h]; exact h₀
  have hsum : p₀ + p₁ ≤ 2 * max p₀ p₁ := by
    have := le_max_left p₀ p₁; have := le_max_right p₀ p₁; omega
  calc (p₀ + p₁) ^ 39
      ≤ (2 * max p₀ p₁) ^ 39 := Nat.pow_le_pow_left hsum 39
    _ = 2 ^ 39 * max p₀ p₁ ^ 39 := by ring
    _ ≤ 2 ^ 39 * 2 ^ (10 * (s - 4)) := Nat.mul_le_mul_left _ hm
    _ = 2 ^ (39 + 10 * (s - 4)) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (10 * s) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Converting the ceiling-free bound `p ^ 39 ≤ 2 ^ (10 * s)` to `p ≤ 2 ^ ⌈10 * s / 39⌉`. -/
theorem pow39_le_implies_le_pow_ceil {p s : Nat} (h : p ^ 39 ≤ 2 ^ (10 * s)) :
    p ≤ 2 ^ ((10 * s + 38) / 39) := by
  refine nat_le_of_pow_le_pow (k := 39) (by omega) ?_
  calc p ^ 39 ≤ 2 ^ (10 * s) := h
    _ ≤ 2 ^ (((10 * s + 38) / 39) * 39) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (2 ^ ((10 * s + 38) / 39)) ^ 39 := by rw [Nat.pow_mul]

/-- **Erratum E1 Falsification (Concrete `decide` Witnesses):**
The paper's ceiling-in-IH step `2 ^ ⌈10(s - 3)/39⌉ + 2 ^ ⌈10(s - 5)/39⌉ ≤ 2 ^ ⌈10s/39⌉` in
`Theorem 4.4(2)` (Section 4.2, Case 2.2.2) is **FALSE** at `s ∈ [7, 11, 15, 19, 23, 27, 31, 35, 39]`. -/
theorem gkw21_thm_4_4_part2_ceiling_ih_fails :
    ∀ s ∈ ([7, 11, 15, 19, 23, 27, 31, 35, 39] : List Nat),
      ¬ (2 ^ ((10 * (s - 3) + 38) / 39) + 2 ^ ((10 * (s - 5) + 38) / 39) ≤
          2 ^ ((10 * s + 38) / 39)) := by
  decide

/-- **Erratum E1 Falsification (Infinite Family):**
The paper's ceiling-in-IH inequality fails for **every** multiple `s = 39 * k` (`k ≥ 1`), because
`⌈10(39k - 3)/39⌉ = 10k = ⌈10(39k)/39⌉`, making the LHS strictly larger than the RHS. -/
theorem gkw21_thm_4_4_part2_ceiling_ih_fails_infinitely_often (k : Nat) (hk : 1 ≤ k) :
    let s := 39 * k
    ¬ (2 ^ ((10 * (s - 3) + 38) / 39) + 2 ^ ((10 * (s - 5) + 38) / 39) ≤
        2 ^ ((10 * s + 38) / 39)) := by
  dsimp only
  have h1 : (10 * (39 * k - 3) + 38) / 39 = 10 * k := by omega
  have h2 : (10 * (39 * k) + 38) / 39 = 10 * k := by omega
  rw [h1, h2]
  have hpos : 1 ≤ 2 ^ ((10 * (39 * k - 5) + 38) / 39) := Nat.one_le_pow _ _ (by omega)
  omega

/-- **Repaired `Theorem 4.4(1)` (GKW '21, Section 4.2):**
Every well-formed `B_2` circuit `C` of size `s` can be computed as a **disjoint** (`Remark 4.5`)
`OR_{2^⌈s/2⌉} ◦ AND_{⌊s/2⌋ + 1} ◦ C(1)` circuit whose per-branch `2`-CNF clause cost is at most
`s + 1`. (Repairs the paper's `AND_{⌈s/2⌉} ◦ C(1)` off-by-one at even `s`; see Section 4 for the
refutation at `s = 2`.) -/
theorem gkw21_theorem_4_4_part1 :
    ∀ (s : Nat) (C : B2Circuit), C.WellFormed → C.size ≤ s →
      ∃ Φ : OrAndCircCircuit,
        Φ.HasParams C.varCount (2 ^ ((s + 1) / 2)) (s / 2 + 1) 1 ∧
        (∀ b ∈ Φ, branchCnfCost1 b ≤ s + 1) ∧
        Φ.IsDisjoint C.varCount ∧
        ∀ z : Word, z.length = C.varCount → Φ.eval z = C.eval z := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro C hwf hsz
      let C₀ := C.simplify
      have hC₀_wf : C₀.WellFormed := C.simplify_wellFormed hwf
      have hC₀_red : C₀.Reduced := C.simplify_reduced
      have hC₀_vc : C₀.varCount = C.varCount := C.simplify_varCount
      have hC₀_sz : C₀.size ≤ C.size := C.simplify_size_le
      have hC₀_ev : ∀ z : Word, z.length = C.varCount → C₀.eval z = C.eval z :=
        fun z hz => C.simplify_eval hwf hz
      by_cases hbase : C₀.size ≤ 1
      · refine ⟨[[C₀]], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · simp [Nat.one_le_pow]
        · intro b hb
          rw [List.mem_singleton.mp hb]
          refine ⟨by simp, fun D hD => ?_⟩
          rw [List.mem_singleton.mp hD]
          exact ⟨hC₀_wf, hC₀_vc, hbase⟩
        · intro b hb
          rw [List.mem_singleton.mp hb]
          dsimp only [branchCnfCost1]; simp
          split_ifs with h0
          · omega
          · omega
        · intro z _; simp [OrAndCircCircuit.sumEval]; split_ifs <;> omega
        · intro z hz; simp [OrAndCircCircuit.eval, OrAndCircCircuit.evalBranch, hC₀_ev z hz]
      · -- `C₀.size ≥ 2`: pick top gate `jA = 0` (`wireDepth = 1`, `gateRefCount ≥ 1`).
        have hC₀_ge2 : 2 ≤ C₀.gates.length := by dsimp only [B2Circuit.size] at hbase; omega
        have h0_lt : 0 < C₀.gates.length := by omega
        have hC₀_nd : ∀ g ∈ C₀.gates, g.op.isDegenerate = false := by
          intro g hg
          rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
          exact (hC₀_red i hi).1
        -- Gate `0` has `wireDepth = 1` because `lhs, rhs < C₀.varCount + 0 = C₀.varCount`.
        have hd0 : wireDepth C₀ (C₀.varCount + 0) = 1 := by
          rw [wireDepth_gate C₀ hC₀_wf h0_lt]
          have hwf0 : (C₀.gates[0]'h0_lt).lhs < C₀.varCount + 0 ∧
              (C₀.gates[0]'h0_lt).rhs < C₀.varCount + 0 := hC₀_wf.2 ⟨0, h0_lt⟩
          rw [wireDepth_input C₀ (by omega), wireDepth_input C₀ (by omega)]
          simp
        obtain ⟨_, hout_eq⟩ := reduced_out_eq_last C₀ hC₀_wf hC₀_red (by dsimp only [B2Circuit.size]; omega)
        have href0 : 1 ≤ gateRefCount C₀ (C₀.varCount + 0) := by
          have hu := (hC₀_red 0 h0_lt).2.2
          have heq := wireUses_eq_gateRefCount_of_ne_out C₀ hC₀_red (w := C₀.varCount + 0)
            (fun neg ho => by rw [hout_eq] at ho; have := (B2Out.wire.inj ho).1; omega)
          omega
        let G₀ := subcircuit C₀ 0 true
        let G₁ := subcircuit C₀ 0 false
        obtain ⟨hG₀_wf, hG₀_vc, _, hG₀_sz, hG₀_ev⟩ := subcircuit_spec hC₀_wf h0_lt true
        obtain ⟨hG₁_wf, hG₁_vc, _, hG₁_sz, hG₁_ev⟩ := subcircuit_spec hC₀_wf h0_lt false
        rw [hd0] at hG₀_sz hG₁_sz
        let C_f := (C₀.removeGate 0 (.const false)).simplify
        let C_t := (C₀.removeGate 0 (.const true)).simplify
        have hCf_wf : C_f.WellFormed :=
          B2Circuit.simplify_wellFormed (C₀.removeGate_wellFormed hC₀_wf h0_lt (by simp [B2Out.valid]))
        have hCt_wf : C_t.WellFormed :=
          B2Circuit.simplify_wellFormed (C₀.removeGate_wellFormed hC₀_wf h0_lt (by simp [B2Out.valid]))
        have hCf_vc : C_f.varCount = C.varCount := by
          dsimp only [C_f]; rw [B2Circuit.simplify_varCount]; exact hC₀_vc
        have hCt_vc : C_t.varCount = C.varCount := by
          dsimp only [C_t]; rw [B2Circuit.simplify_varCount]; exact hC₀_vc
        have hCf_sz : C_f.size ≤ s - 2 := by
          have h1 := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd h0_lt false
          have h2 := (C₀.removeGate 0 (.const false)).simplify_size_le_nonDegenerate
          dsimp only [C_f]; omega
        have hCt_sz : C_t.size ≤ s - 2 := by
          have h1 := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd h0_lt true
          have h2 := (C₀.removeGate 0 (.const true)).simplify_size_le_nonDegenerate
          dsimp only [C_t]; omega
        have hCf_ev : ∀ z : Word, z.length = C.varCount →
            evalWire C₀ z (C₀.varCount + 0) = false → C_f.eval z = C.eval z := by
          intro z hz hw
          dsimp only [C_f]
          rw [B2Circuit.simplify_eval (C₀.removeGate_wellFormed hC₀_wf h0_lt (by simp [B2Out.valid]))
            (by rw [← hC₀_vc] at hz; exact hz)]
          have hr := removeGate_evalWire_at_z C₀ h0_lt (rep := .const false) (by simp [B2Out.valid])
            z (by dsimp only [B2Out.eval]; exact hw.symm)
          rw [hr.2, hC₀_ev z hz]
        have hCt_ev : ∀ z : Word, z.length = C.varCount →
            evalWire C₀ z (C₀.varCount + 0) = true → C_t.eval z = C.eval z := by
          intro z hz hw
          dsimp only [C_t]
          rw [B2Circuit.simplify_eval (C₀.removeGate_wellFormed hC₀_wf h0_lt (by simp [B2Out.valid]))
            (by rw [← hC₀_vc] at hz; exact hz)]
          have hr := removeGate_evalWire_at_z C₀ h0_lt (rep := .const true) (by simp [B2Out.valid])
            z (by dsimp only [B2Out.eval]; exact hw.symm)
          rw [hr.2, hC₀_ev z hz]
        have hs_ge2 : 2 ≤ s := by dsimp only [B2Circuit.size] at hC₀_sz hsz; omega
        obtain ⟨Φ₀, hP₀, hC₀_cost, hD₀, hE₀⟩ := ih (s - 2) (by omega) C_f hCf_wf hCf_sz
        obtain ⟨Φ₁, hP₁, hC₁_cost, hD₁, hE₁⟩ := ih (s - 2) (by omega) C_t hCt_wf hCt_sz
        rw [hCf_vc] at hP₀ hD₀ hE₀
        rw [hCt_vc] at hP₁ hD₁ hE₁
        have hcomb := disjoint_split_combine (n := C.varCount) (G₀ := G₀) (G₁ := G₁)
          (Φ₀ := Φ₀) (Φ₁ := Φ₁) (val := fun z => evalWire C₀ z (C₀.varCount + 0))
          (f_out := fun z => C.eval z)
          (fun z _ => by simpa [Bool.xor_true] using hG₀_ev z)
          (fun z _ => by simpa [Bool.xor_false] using hG₁_ev z)
          hD₀ hD₁
          (fun z hz hw => (hE₀ z hz).trans (hCf_ev z hz hw))
          (fun z hz hw => (hE₁ z hz).trans (hCt_ev z hz hw))
        refine ⟨Φ₀.prependGate G₀ ++ Φ₁.prependGate G₁, ⟨?_, ?_⟩, ?_, hcomb.2.1, hcomb.2.2⟩
        · rw [hcomb.1]
          have hexp : (s - 2 + 1) / 2 + 1 = (s + 1) / 2 := by omega
          calc Φ₀.length + Φ₁.length
              ≤ 2 ^ ((s - 2 + 1) / 2) + 2 ^ ((s - 2 + 1) / 2) := Nat.add_le_add hP₀.1 hP₁.1
            _ = 2 ^ ((s - 2 + 1) / 2 + 1) := by rw [Nat.pow_succ]; omega
            _ = 2 ^ ((s + 1) / 2) := by rw [hexp]
        · intro b hb
          rcases List.mem_append.mp hb with h0 | h1
          · rcases List.mem_map.mp h0 with ⟨b', hb', rfl⟩
            obtain ⟨hbl, hbc⟩ := hP₀.2 b' hb'
            refine ⟨by simp; omega, fun D hD => ?_⟩
            rcases List.mem_cons.mp hD with rfl | hmem
            · exact ⟨hG₀_wf, by dsimp only [G₀]; omega, by dsimp only [G₀]; omega⟩
            · exact hbc D hmem
          · rcases List.mem_map.mp h1 with ⟨b', hb', rfl⟩
            obtain ⟨hbl, hbc⟩ := hP₁.2 b' hb'
            refine ⟨by simp; omega, fun D hD => ?_⟩
            rcases List.mem_cons.mp hD with rfl | hmem
            · exact ⟨hG₁_wf, by dsimp only [G₁]; omega, by dsimp only [G₁]; omega⟩
            · exact hbc D hmem
        · intro b hb
          rcases List.mem_append.mp hb with h0 | h1
          · rcases List.mem_map.mp h0 with ⟨b', hb', rfl⟩
            have hc' := hC₀_cost b' hb'
            rw [show branchCnfCost1 (G₀ :: b') = (if G₀.size = 0 then 1 else 2) + branchCnfCost1 b' from rfl]
            split_ifs <;> omega
          · rcases List.mem_map.mp h1 with ⟨b', hb', rfl⟩
            have hc' := hC₁_cost b' hb'
            rw [show branchCnfCost1 (G₁ :: b') = (if G₁.size = 0 then 1 else 2) + branchCnfCost1 b' from rfl]
            split_ifs <;> omega

/-- **Repaired `Theorem 4.4(2)` (GKW '21, Section 4.2 — Ceiling-Free `3.9` Depth Reduction):**
For every `s ≥ 1` and every well-formed `B_2` circuit `C` of size `≤ s`, `C` can be computed as
a **disjoint** (`Remark 4.5`) `OR_p ◦ AND_{⌈s/3⌉} ◦ C(15)` circuit with `p ^ 39 ≤ 2 ^ (10 * s)`
(and hence `p ≤ 2 ^ ⌈10 * s / 39⌉`). Covers all 5 cases (`1.1`, `1.2`, `2.1`, `2.2.1`, `2.2.2`),
incorporating all errata repairs (`E1`, `E2`, `Case 2.1` depth-`1` reordering, `Case 2.2.1` `G = B`,
`Case 2.2.2` no-shared-successor + cascaded `≥ 5`-gate elimination). -/
theorem gkw21_theorem_4_4_part2 :
    ∀ (s : Nat), 1 ≤ s → ∀ (C : B2Circuit), C.WellFormed → C.size ≤ s →
      ∃ Φ : OrAndCircCircuit,
        Φ.length ^ 39 ≤ 2 ^ (10 * s) ∧
        Φ.HasParams C.varCount Φ.length ((s + 2) / 3) 15 ∧
        Φ.IsDisjoint C.varCount ∧
        ∀ z : Word, z.length = C.varCount → Φ.eval z = C.eval z := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro hs_pos C hwf hsz
      obtain ⟨C₀, hopt, hC₀_vc, hC₀_sz, hC₀_ev⟩ := exists_lexOptimal_equiv C hwf
      have hC₀_wf : C₀.WellFormed := hopt.1
      have hC₀_red : C₀.Reduced := lexOptimal_reduced C₀ hopt
      have hC₀_nd_cnt : C₀.nonDegenerateCount = C₀.size := lexOptimal_nonDegenerateCount C₀ hopt
      have hC₀_nd : ∀ g ∈ C₀.gates, g.op.isDegenerate = false :=
        all_nonDegenerate_of_count_eq_size hC₀_nd_cnt
      -- Base case: `C₀.size ≤ 15` (automatically covers `wireDepth(jOut) ≤ 4` by `reduced_size_le_15_of_depth_le_4`!).
      by_cases hbase : C₀.size ≤ 15
      · refine ⟨[[C₀]], ?_, ⟨le_refl _, ?_⟩, ?_, ?_⟩
        · simp [Nat.one_le_pow]
        · intro b hb
          rw [List.mem_singleton.mp hb]
          refine ⟨by simp; omega, fun D hD => ?_⟩
          rw [List.mem_singleton.mp hD]
          exact ⟨hC₀_wf, hC₀_vc, hbase⟩
        · intro z _; simp [OrAndCircCircuit.sumEval]; split_ifs <;> omega
        · intro z hz; simp [OrAndCircCircuit.eval, OrAndCircCircuit.evalBranch, hC₀_ev z hz]
      · -- Inductive case: `16 ≤ C₀.size ≤ s` AND `5 ≤ wireDepth C₀ (C₀.varCount + jOut)`!
        have hC₀_ge16 : 16 ≤ C₀.size := by omega
        have hs_ge16 : 16 ≤ s := by omega
        have hvar_pos : 1 ≤ C₀.varCount := by
          have h0 : 0 < C₀.gates.length := by dsimp only [B2Circuit.size] at hC₀_ge16; omega
          have hwf0 : (C₀.gates[0]'h0).lhs < C₀.varCount + 0 ∧ (C₀.gates[0]'h0).rhs < C₀.varCount + 0 :=
            hC₀_wf.2 ⟨0, h0⟩
          omega
        let jOut := C₀.gates.length - 1
        have hjOut : jOut < C₀.gates.length := by dsimp only [jOut, B2Circuit.size] at *; omega
        have hdOut5 : 5 ≤ wireDepth C₀ (C₀.varCount + jOut) := by
          by_contra hle4
          have hle15 := reduced_size_le_15_of_depth_le_4 hC₀_wf hC₀_red (by omega)
            (by dsimp only [jOut] at hle4; omega)
          omega
        obtain ⟨_, hout_eq⟩ := reduced_out_eq_last C₀ hC₀_wf hC₀_red (by omega)
        -- Extract backwards depth chain `jA(1) → jB(2) → jC(3) → jE(4) → jF(5)`.
        obtain ⟨jA, jB, jC, jE, jF, hjA, hjB, hjC, hjE, hjF,
          hAB, hBC, hCE, hEF, hdA, hdB, hdC, hdE, hdF, hBA, hCB, hEC, hFE⟩ :=
          exists_depth5_chain hC₀_wf hjOut hdOut5
        -- Helper: any gate `j` with `wireDepth < 5` is distinct from `jOut`, so `wireUses = gateRefCount`.
        have huse_eq_ref : ∀ j (hj : j < C₀.gates.length),
            wireDepth C₀ (C₀.varCount + j) < 5 →
            wireUses C₀ (C₀.varCount + j) = gateRefCount C₀ (C₀.varCount + j) := by
          intro j hj hdj
          refine wireUses_eq_gateRefCount_of_ne_out C₀ hC₀_red (fun neg ho => ?_)
          rw [hout_eq] at ho
          have hwi := (B2Out.wire.inj ho).1
          have heq : j = jOut := by omega
          rw [heq] at hdj; omega
        have huA : wireUses C₀ (C₀.varCount + jA) = gateRefCount C₀ (C₀.varCount + jA) :=
          huse_eq_ref jA hjA (by omega)
        have huB : wireUses C₀ (C₀.varCount + jB) = gateRefCount C₀ (C₀.varCount + jB) :=
          huse_eq_ref jB hjB (by omega)
        have huC : wireUses C₀ (C₀.varCount + jC) = gateRefCount C₀ (C₀.varCount + jC) :=
          huse_eq_ref jC hjC (by omega)
        have huE : wireUses C₀ (C₀.varCount + jE) = gateRefCount C₀ (C₀.varCount + jE) :=
          huse_eq_ref jE hjE (by omega)
        have hrefA : 1 ≤ gateRefCount C₀ (C₀.varCount + jA) := gateRefCount_pos_of_reader hjB hBA
        have hrefB : 1 ≤ gateRefCount C₀ (C₀.varCount + jB) := gateRefCount_pos_of_reader hjC hCB
        have hrefC : 1 ≤ gateRefCount C₀ (C₀.varCount + jC) := gateRefCount_pos_of_reader hjE hEC
        have hrefE : 1 ≤ gateRefCount C₀ (C₀.varCount + jE) := gateRefCount_pos_of_reader hjF hFE
        -- Shared `(4, 4)` branching combinator given a gate `jG` of `wireDepth ≤ 4` and reduced
        -- branch circuits `C_f, C_t` of size `≤ s - 4`.
        have hcombine44 : ∀ (jG : Nat) (hjG : jG < C₀.gates.length)
            (_hdG : wireDepth C₀ (C₀.varCount + jG) ≤ 4)
            (C_f C_t : B2Circuit),
            C_f.WellFormed → C_f.varCount = C.varCount → C_f.size ≤ s - 4 →
            (∀ z, z.length = C.varCount → evalWire C₀ z (C₀.varCount + jG) = false → C_f.eval z = C.eval z) →
            C_t.WellFormed → C_t.varCount = C.varCount → C_t.size ≤ s - 4 →
            (∀ z, z.length = C.varCount → evalWire C₀ z (C₀.varCount + jG) = true → C_t.eval z = C.eval z) →
            ∃ Φ : OrAndCircCircuit,
              Φ.length ^ 39 ≤ 2 ^ (10 * s) ∧
              Φ.HasParams C.varCount Φ.length ((s + 2) / 3) 15 ∧
              Φ.IsDisjoint C.varCount ∧
              ∀ z : Word, z.length = C.varCount → Φ.eval z = C.eval z := by
          intro jG hjG hdG C_f C_t hCf_wf hCf_vc hCf_sz hCf_ev hCt_wf hCt_vc hCt_sz hCt_ev
          let G₀ := subcircuit C₀ jG true
          let G₁ := subcircuit C₀ jG false
          obtain ⟨hG₀_wf, hG₀_vc, _, hG₀_sz, hG₀_ev⟩ := subcircuit_spec hC₀_wf hjG true
          obtain ⟨hG₁_wf, hG₁_vc, _, hG₁_sz, hG₁_ev⟩ := subcircuit_spec hC₀_wf hjG false
          have hpow15 : 2 ^ wireDepth C₀ (C₀.varCount + jG) - 1 ≤ 15 := by
            have : 2 ^ wireDepth C₀ (C₀.varCount + jG) ≤ 2 ^ 4 :=
              Nat.pow_le_pow_right (by omega) hdG
            omega
          obtain ⟨Φ₀, hL₀, hP₀, hD₀, hE₀⟩ := ih (s - 4) (by omega) (by omega) C_f hCf_wf hCf_sz
          obtain ⟨Φ₁, hL₁, hP₁, hD₁, hE₁⟩ := ih (s - 4) (by omega) (by omega) C_t hCt_wf hCt_sz
          rw [hCf_vc] at hP₀ hD₀ hE₀
          rw [hCt_vc] at hP₁ hD₁ hE₁
          have hcomb := disjoint_split_combine (n := C.varCount) (G₀ := G₀) (G₁ := G₁)
            (Φ₀ := Φ₀) (Φ₁ := Φ₁) (val := fun z => evalWire C₀ z (C₀.varCount + jG))
            (f_out := fun z => C.eval z)
            (fun z _ => by simpa [Bool.xor_true] using hG₀_ev z)
            (fun z _ => by simpa [Bool.xor_false] using hG₁_ev z)
            hD₀ hD₁
            (fun z hz hw => (hE₀ z hz).trans (hCf_ev z hz hw))
            (fun z hz hw => (hE₁ z hz).trans (hCt_ev z hz hw))
          refine ⟨Φ₀.prependGate G₀ ++ Φ₁.prependGate G₁, ?_, ⟨le_refl _, ?_⟩,
            hcomb.2.1, hcomb.2.2⟩
          · rw [hcomb.1]
            exact gkw21_branch_4_4_nat (by omega) hL₀ hL₁
          · intro b hb
            rcases List.mem_append.mp hb with h0 | h1
            · rcases List.mem_map.mp h0 with ⟨b', hb', rfl⟩
              obtain ⟨hbl, hbc⟩ := hP₀.2 b' hb'
              refine ⟨by simp; omega, fun D hD => ?_⟩
              rcases List.mem_cons.mp hD with rfl | hmem
              · exact ⟨hG₀_wf, by dsimp only [G₀]; omega, by dsimp only [G₀]; omega⟩
              · exact hbc D hmem
            · rcases List.mem_map.mp h1 with ⟨b', hb', rfl⟩
              obtain ⟨hbl, hbc⟩ := hP₁.2 b' hb'
              refine ⟨by simp; omega, fun D hD => ?_⟩
              rcases List.mem_cons.mp hD with rfl | hmem
              · exact ⟨hG₁_wf, by dsimp only [G₁]; omega, by dsimp only [G₁]; omega⟩
              · exact hbc D hmem
        -- Helper: given a gate `j < jTop` in `C1 = C0.removeGate jTop rep`, gate `j` is untouched.
        have hrem_lt_gate : ∀ (C1 : B2Circuit) (jTop : Nat) (rep : B2Out),
            C1 = C₀.removeGate jTop rep → ∀ (hjTop : jTop < C₀.gates.length)
            (i : Nat) (hi : i < jTop) (hi1 : i < C1.gates.length),
              C1.gates[i]'hi1 = C₀.gates[i]'(Nat.lt_trans hi hjTop) := by
          intro C1 jTop rep hEq hjTop i hi hi1
          subst hEq
          let tk := C₀.gates.take jTop
          have htk : i < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
          exact (List.getElem_append_left htk).trans List.getElem_take
        -- **CASE 1: `gateRefCount C₀ (n + jB) = 1`.**
        by_cases hcase1 : gateRefCount C₀ (C₀.varCount + jB) = 1
        · have hsoleB : wireUses C₀ (C₀.varCount + jB) = 1 := by omega
          -- **SUBCASE 1.1: `gateRefCount C₀ (n + jC) = 1` -> branch on `G = jE` (`depth = 4`).**
          by_cases hcase11 : gateRefCount C₀ (C₀.varCount + jC) = 1
          · have hsoleC : wireUses C₀ (C₀.varCount + jC) = 1 := by omega
            have hE_not_B : (C₀.gates[jE]'hjE).lhs ≠ C₀.varCount + jB ∧
                (C₀.gates[jE]'hjE).rhs ≠ C₀.varCount + jB :=
              (wireUses_le_one_unique_reader (by omega : wireUses C₀ (C₀.varCount + jB) ≤ 1)
                hjC hCB).1 jE hjE (by omega)
            have hmk11 : ∀ b : Bool, ∃ C_b : B2Circuit,
                C_b.WellFormed ∧ C_b.varCount = C.varCount ∧ C_b.size ≤ s - 4 ∧
                ∀ z, z.length = C.varCount →
                  evalWire C₀ z (C₀.varCount + jE) = b → C_b.eval z = C.eval z := by
              intro b
              let C₁ := C₀.removeGate jE (.const b)
              have hC₁_wf : C₁.WellFormed :=
                C₀.removeGate_wellFormed hC₀_wf hjE (rep := .const b) (by simp [B2Out.valid])
              have hC₁_sz := C₀.removeGate_size hjE (.const b)
              have hC₁_nd : C₁.nonDegenerateCount + 2 ≤ C₀.size := by
                have := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd hjE b
                dsimp only [C₁]; omega
              have hjC1 : jC < C₁.gates.length := by dsimp only [C₁, B2Circuit.size] at hC₁_sz ⊢; omega
              have hjB1 : jB < C₁.gates.length := by dsimp only [C₁, B2Circuit.size] at hC₁_sz ⊢; omega
              have hC₁_gC : C₁.gates[jC]'hjC1 = C₀.gates[jC]'hjC :=
                hrem_lt_gate C₁ jE (.const b) rfl hjE jC hCE hjC1
              have hC₁_gB : C₁.gates[jB]'hjB1 = C₀.gates[jB]'hjB :=
                hrem_lt_gate C₁ jE (.const b) rfl hjE jB (by omega) hjB1
              have hC_un1 : wireUses C₁ (C₁.varCount + jC) = 0 := by
                dsimp only [C₁, B2Circuit.removeGate]
                exact wireUses_zero_after_remove_const_sole_user hjE (by omega) (by omega) b hsoleC hEC
              have hB_sole1 : wireUses C₁ (C₁.varCount + jB) = 1 := by
                dsimp only [C₁, B2Circuit.removeGate]
                exact wireUses_keep_after_remove_const hjE (by omega) (by omega) b hE_not_B.1 hE_not_B.2
                  hsoleB hCE hCB
              -- Drop `jC` (unused in `C₁`).
              let C₂ := C₁.dropUnusedGate jC
              have hC₂_wf : C₂.WellFormed :=
                C₁.removeGate_wellFormed hC₁_wf hjC1 (rep := .const false) (by simp [B2Out.valid])
              have hC₂_sz := C₁.removeGate_size hjC1 (.const false)
              have hC₂_nd : C₂.nonDegenerateCount + 3 ≤ C₀.size := by
                have h1 := C₁.nonDegenerateCount_removeGate_le hjC1 (.const false)
                rw [hC₁_gC, hC₀_nd _ (List.getElem_mem hjC)] at h1
                simp only [Bool.false_eq_true, ↓reduceIte] at h1
                dsimp only [C₂, B2Circuit.dropUnusedGate]; omega
              have hjB2 : jB < C₂.gates.length := by
                dsimp only [C₂, B2Circuit.dropUnusedGate, B2Circuit.size] at hC₂_sz ⊢; omega
              have hC₂_gB : C₂.gates[jB]'hjB2 = C₀.gates[jB]'hjB := by
                let tk := C₁.gates.take jC
                have htk : jB < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
                exact ((List.getElem_append_left htk).trans List.getElem_take).trans hC₁_gB
              have hB_un2 : wireUses C₂ (C₂.varCount + jB) = 0 := by
                dsimp only [C₂, B2Circuit.dropUnusedGate]
                refine wireUses_zero_after_remove_const_sole_user hjC1
                  (by dsimp only [C₁, B2Circuit.removeGate]; omega)
                  (by dsimp only [C₁, B2Circuit.removeGate]; omega) false hB_sole1 ?_
                rw [hC₁_gC]; exact hCB
              -- Drop `jB` (unused in `C₂`).
              let C₃ := C₂.dropUnusedGate jB
              have hC₃_wf : C₃.WellFormed :=
                C₂.removeGate_wellFormed hC₂_wf hjB2 (rep := .const false) (by simp [B2Out.valid])
              have hC₃_nd : C₃.nonDegenerateCount + 4 ≤ C₀.size := by
                have h1 := C₂.nonDegenerateCount_removeGate_le hjB2 (.const false)
                rw [hC₂_gB, hC₀_nd _ (List.getElem_mem hjB)] at h1
                simp only [Bool.false_eq_true, ↓reduceIte] at h1
                dsimp only [C₃, B2Circuit.dropUnusedGate]; omega
              refine ⟨C₃.simplify, C₃.simplify_wellFormed hC₃_wf,
                by rw [C₃.simplify_varCount]; exact hC₀_vc,
                by have := C₃.simplify_size_le_nonDegenerate; omega,
                fun z hz hew => ?_⟩
              have hz₀ : z.length = C₀.varCount := by omega
              rw [C₃.simplify_eval hC₃_wf hz₀,
                  C₂.dropUnusedGate_eval hC₂_wf hjB2 hB_un2 z hz₀,
                  C₁.dropUnusedGate_eval hC₁_wf hjC1 hC_un1 z hz₀]
              have hr := removeGate_evalWire_at_z C₀ hjE (rep := .const b) (by simp [B2Out.valid])
                z (by dsimp only [B2Out.eval]; exact hew.symm)
              rw [hr.2, hC₀_ev z hz]
            obtain ⟨C_f, hCf1, hCf2, hCf3, hCf4⟩ := hmk11 false
            obtain ⟨C_t, hCt1, hCt2, hCt3, hCt4⟩ := hmk11 true
            exact hcombine44 jE hjE (by omega) C_f C_t hCf1 hCf2 hCf3 hCf4 hCt1 hCt2 hCt3 hCt4
          -- **SUBCASE 1.2: `2 ≤ gateRefCount C₀ (n + jC)` -> branch on `G = jC` (`depth = 3`).**
          · have hrefC2 : 2 ≤ gateRefCount C₀ (C₀.varCount + jC) := by omega
            have hmk12 : ∀ b : Bool, ∃ C_b : B2Circuit,
                C_b.WellFormed ∧ C_b.varCount = C.varCount ∧ C_b.size ≤ s - 4 ∧
                ∀ z, z.length = C.varCount →
                  evalWire C₀ z (C₀.varCount + jC) = b → C_b.eval z = C.eval z := by
              intro b
              let C₁ := C₀.removeGate jC (.const b)
              have hC₁_wf : C₁.WellFormed :=
                C₀.removeGate_wellFormed hC₀_wf hjC (rep := .const b) (by simp [B2Out.valid])
              have hC₁_sz := C₀.removeGate_size hjC (.const b)
              have hC₁_nd : C₁.nonDegenerateCount + 3 ≤ C₀.size := by
                have := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd hjC b
                dsimp only [C₁]; omega
              have hjB1 : jB < C₁.gates.length := by dsimp only [C₁, B2Circuit.size] at hC₁_sz ⊢; omega
              have hC₁_gB : C₁.gates[jB]'hjB1 = C₀.gates[jB]'hjB :=
                hrem_lt_gate C₁ jC (.const b) rfl hjC jB hBC hjB1
              have hB_un1 : wireUses C₁ (C₁.varCount + jB) = 0 := by
                dsimp only [C₁, B2Circuit.removeGate]
                exact wireUses_zero_after_remove_const_sole_user hjC (by omega) (by omega) b hsoleB hCB
              let C₂ := C₁.dropUnusedGate jB
              have hC₂_wf : C₂.WellFormed :=
                C₁.removeGate_wellFormed hC₁_wf hjB1 (rep := .const false) (by simp [B2Out.valid])
              have hC₂_nd : C₂.nonDegenerateCount + 4 ≤ C₀.size := by
                have h1 := C₁.nonDegenerateCount_removeGate_le hjB1 (.const false)
                rw [hC₁_gB, hC₀_nd _ (List.getElem_mem hjB)] at h1
                simp only [Bool.false_eq_true, ↓reduceIte] at h1
                dsimp only [C₂, B2Circuit.dropUnusedGate]; omega
              refine ⟨C₂.simplify, C₂.simplify_wellFormed hC₂_wf,
                by rw [C₂.simplify_varCount]; exact hC₀_vc,
                by have := C₂.simplify_size_le_nonDegenerate; omega,
                fun z hz hew => ?_⟩
              have hz₀ : z.length = C₀.varCount := by omega
              rw [C₂.simplify_eval hC₂_wf hz₀,
                  C₁.dropUnusedGate_eval hC₁_wf hjB1 hB_un1 z hz₀]
              have hr := removeGate_evalWire_at_z C₀ hjC (rep := .const b) (by simp [B2Out.valid])
                z (by dsimp only [B2Out.eval]; exact hew.symm)
              rw [hr.2, hC₀_ev z hz]
            obtain ⟨C_f, hCf1, hCf2, hCf3, hCf4⟩ := hmk12 false
            obtain ⟨C_t, hCt1, hCt2, hCt3, hCt4⟩ := hmk12 true
            exact hcombine44 jC hjC (by omega) C_f C_t hCf1 hCf2 hCf3 hCf4 hCt1 hCt2 hCt3 hCt4
        -- **CASE 2: `2 ≤ gateRefCount C₀ (n + jB)`.**
        · have hrefB2 : 2 ≤ gateRefCount C₀ (C₀.varCount + jB) := by omega
          have hwfB : (C₀.gates[jB]'hjB).lhs < C₀.varCount + jB ∧
              (C₀.gates[jB]'hjB).rhs < C₀.varCount + jB := hC₀_wf.2 ⟨jB, hjB⟩
          have hB_distinct : (C₀.gates[jB]'hjB).lhs ≠ (C₀.gates[jB]'hjB).rhs := (hC₀_red jB hjB).2.1
          let wD := if (C₀.gates[jB]'hjB).lhs = C₀.varCount + jA
                    then (C₀.gates[jB]'hjB).rhs else (C₀.gates[jB]'hjB).lhs
          have hB_in : ((C₀.gates[jB]'hjB).lhs = C₀.varCount + jA ∧ (C₀.gates[jB]'hjB).rhs = wD) ∨
                       ((C₀.gates[jB]'hjB).lhs = wD ∧ (C₀.gates[jB]'hjB).rhs = C₀.varCount + jA) := by
            dsimp only [wD]
            rcases hBA with hl | hr
            · left; simp [hl]
            · right; have hne : (C₀.gates[jB]'hjB).lhs ≠ C₀.varCount + jA := by omega
              simp [hne, hr]
          have hwD_lt : wD < C₀.varCount + C₀.gates.length := by
            rcases hB_in with ⟨_, hr⟩ | ⟨hl, _⟩ <;> omega
          have hwD_ne_A : wD ≠ C₀.varCount + jA := by
            rcases hB_in with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
          have hdD : wireDepth C₀ wD ≤ 1 := by
            have h1 := wireDepth_gate C₀ hC₀_wf hjB
            rcases hB_in with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> (rw [hl, hr] at h1; omega)
          have hB_nd : (C₀.gates[jB]'hjB).op.isDegenerate = false :=
            hC₀_nd _ (List.getElem_mem hjB)
          rcases (C₀.gates[jB]'hjB).op.partition with hdeg | hxor | hand
          · rw [hB_nd] at hdeg; cases hdeg
          -- **SUBCASE 2.1: `B` is XOR-type -> reorder `wD' < n + jA' < n + jB'` and branch on `G = jB`!**
          · obtain ⟨cXor, hsolve⟩ := b2Op_isLinearXor_solve hxor
            obtain ⟨C', jA', jB', wD', hjA', hjB', hC'_vc, hC'_sz, hC'_wf, hC'_ndc, hC'_ev,
              hwD'_ltA', hjA'_ltB', hB'_ref, hA'_nd, _, hA'_ew, hB'_ew, hD'_ew⟩ :=
              reorder_depth1_before_gate C₀ hC₀_wf hjA hjB hwD_lt hdD hwD_ne_A hBA
            have hC'_all_nd : ∀ g ∈ C'.gates, g.op.isDegenerate = false :=
              all_nonDegenerate_of_count_eq_size (by omega)
            have hmk21 : ∀ b : Bool, ∃ C_b : B2Circuit,
                C_b.WellFormed ∧ C_b.varCount = C.varCount ∧ C_b.size ≤ s - 4 ∧
                ∀ z, z.length = C.varCount →
                  evalWire C₀ z (C₀.varCount + jB) = b → C_b.eval z = C.eval z := by
              intro b
              let C₁ := C'.removeGate jB' (.const b)
              have hC₁_wf : C₁.WellFormed :=
                C'.removeGate_wellFormed hC'_wf hjB' (rep := .const b) (by simp [B2Out.valid])
              have hC₁_sz := C'.removeGate_size hjB' (.const b)
              have hC₁_nd : C₁.nonDegenerateCount + 3 ≤ C₀.size := by
                have := nonDegenerateCount_removeGate_const_all C' hC'_wf hC'_all_nd hjB' b
                dsimp only [C₁]; omega
              have hjA1 : jA' < C₁.gates.length := by dsimp only [C₁, B2Circuit.size] at hC₁_sz ⊢; omega
              have hC₁_gA : C₁.gates[jA']'hjA1 = C'.gates[jA']'hjA' := by
                let tk := C'.gates.take jB'
                have htk : jA' < tk.length := by dsimp only [tk]; rw [List.length_take]; omega
                exact (List.getElem_append_left htk).trans List.getElem_take
              let repA : B2Out := .wire wD' (xor b cXor)
              have hrepA_val : repA.valid (C₁.varCount + jA') = true := by
                simp [repA, B2Out.valid]; exact hwD'_ltA'
              let C₂ := C₁.removeGate jA' repA
              have hC₂_wf := C₁.removeGate_wellFormed hC₁_wf hjA1 hrepA_val
              have hC₂_nd : C₂.nonDegenerateCount + 4 ≤ C₀.size := by
                have h1 := C₁.nonDegenerateCount_removeGate_le hjA1 repA
                rw [hC₁_gA, hA'_nd, hC₀_nd _ (List.getElem_mem hjA)] at h1
                simp only [Bool.false_eq_true, ↓reduceIte] at h1
                dsimp only [C₂]; omega
              refine ⟨C₂.simplify, C₂.simplify_wellFormed hC₂_wf,
                by rw [C₂.simplify_varCount]; exact hC'_vc.trans hC₀_vc,
                by have := C₂.simplify_size_le_nonDegenerate; omega,
                fun z hz hewB => ?_⟩
              have hz₀ : z.length = C₀.varCount := by omega
              have hz' : z.length = C'.varCount := by omega
              -- On this `z`, `evalWire C' z (n + jB') = b`, so `C₁` agrees with `C'` on output & wires `< n + jB'`,
              -- AND `evalWire C₁ z (n + jA') = xor (evalWire C₁ z wD') (xor b cXor)`!
              have hewB' : evalWire C' z (C'.varCount + jB') = b := (hB'_ew z).trans hewB
              have hr1 := removeGate_evalWire_at_z C' hjB' (rep := .const b) (by simp [B2Out.valid])
                z (by dsimp only [B2Out.eval]; exact hewB'.symm)
              have hA_eq_D : evalWire C₀ z (C₀.varCount + jA) =
                  xor (evalWire C₀ z wD) (xor b cXor) := by
                have hgB := evalWire_gate C₀ hC₀_wf z hjB
                rw [hewB] at hgB
                rcases hB_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                · rw [hl, hr] at hgB; exact (hsolve _ _ b).1 hgB.symm
                · rw [hl, hr] at hgB; exact (hsolve _ _ b).2 hgB.symm
              have hA1_eq : evalWire C₁ z (C₁.varCount + jA') =
                  xor (evalWire C₁ z wD') (xor b cXor) := by
                have h1 := hr1.1 (C'.varCount + jA') (by omega)
                have h2 := hr1.1 wD' (by omega)
                change evalWire C₁ z (C'.varCount + jA') = xor (evalWire C₁ z wD') (xor b cXor)
                rw [h1, h2, hA'_ew z, hD'_ew z, hA_eq_D]
              have hr2 := removeGate_evalWire_at_z C₁ hjA1 (rep := repA) hrepA_val z
                (by dsimp only [repA, B2Out.eval]; exact hA1_eq.symm)
              rw [C₂.simplify_eval hC₂_wf hz', hr2.2, hr1.2, hC'_ev z hz₀, hC₀_ev z hz]
            obtain ⟨C_f, hCf1, hCf2, hCf3, hCf4⟩ := hmk21 false
            obtain ⟨C_t, hCt1, hCt2, hCt3, hCt4⟩ := hmk21 true
            exact hcombine44 jB hjB (by omega) C_f C_t hCf1 hCf2 hCf3 hCf4 hCt1 hCt2 hCt3 hCt4
          -- **SUBCASE 2.2: `B` is AND-type.**
          · -- **SUBCASE 2.2.1: `gateRefCount C₀ (n + jA) = 1` -> branch on `G = jB` (`depth = 2`)!**
            -- (Fixes the minor prose typo `G = C` in GKW '21 main.tex L793.)
            by_cases hcase221 : gateRefCount C₀ (C₀.varCount + jA) = 1
            · have hsoleA : wireUses C₀ (C₀.varCount + jA) = 1 := by omega
              have hmk221 : ∀ b : Bool, ∃ C_b : B2Circuit,
                  C_b.WellFormed ∧ C_b.varCount = C.varCount ∧ C_b.size ≤ s - 4 ∧
                  ∀ z, z.length = C.varCount →
                    evalWire C₀ z (C₀.varCount + jB) = b → C_b.eval z = C.eval z := by
                intro b
                let C₁ := C₀.removeGate jB (.const b)
                have hC₁_wf : C₁.WellFormed :=
                  C₀.removeGate_wellFormed hC₀_wf hjB (rep := .const b) (by simp [B2Out.valid])
                have hC₁_sz := C₀.removeGate_size hjB (.const b)
                have hC₁_nd : C₁.nonDegenerateCount + 3 ≤ C₀.size := by
                  have := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd hjB b
                  dsimp only [C₁]; omega
                have hjA1 : jA < C₁.gates.length := by dsimp only [C₁, B2Circuit.size] at hC₁_sz ⊢; omega
                have hC₁_gA : C₁.gates[jA]'hjA1 = C₀.gates[jA]'hjA :=
                  hrem_lt_gate C₁ jB (.const b) rfl hjB jA hAB hjA1
                have hA_un1 : wireUses C₁ (C₁.varCount + jA) = 0 := by
                  dsimp only [C₁, B2Circuit.removeGate]
                  exact wireUses_zero_after_remove_const_sole_user hjB (by omega) (by omega) b hsoleA hBA
                let C₂ := C₁.dropUnusedGate jA
                have hC₂_wf : C₂.WellFormed :=
                  C₁.removeGate_wellFormed hC₁_wf hjA1 (rep := .const false) (by simp [B2Out.valid])
                have hC₂_nd : C₂.nonDegenerateCount + 4 ≤ C₀.size := by
                  have h1 := C₁.nonDegenerateCount_removeGate_le hjA1 (.const false)
                  rw [hC₁_gA, hC₀_nd _ (List.getElem_mem hjA)] at h1
                  simp only [Bool.false_eq_true, ↓reduceIte] at h1
                  dsimp only [C₂, B2Circuit.dropUnusedGate]; omega
                refine ⟨C₂.simplify, C₂.simplify_wellFormed hC₂_wf,
                  by rw [C₂.simplify_varCount]; exact hC₀_vc,
                  by have := C₂.simplify_size_le_nonDegenerate; omega,
                  fun z hz hew => ?_⟩
                have hz₀ : z.length = C₀.varCount := by omega
                rw [C₂.simplify_eval hC₂_wf hz₀,
                    C₁.dropUnusedGate_eval hC₁_wf hjA1 hA_un1 z hz₀]
                have hr := removeGate_evalWire_at_z C₀ hjB (rep := .const b) (by simp [B2Out.valid])
                  z (by dsimp only [B2Out.eval]; exact hew.symm)
                rw [hr.2, hC₀_ev z hz]
              obtain ⟨C_f, hCf1, hCf2, hCf3, hCf4⟩ := hmk221 false
              obtain ⟨C_t, hCt1, hCt2, hCt3, hCt4⟩ := hmk221 true
              exact hcombine44 jB hjB (by omega) C_f C_t hCf1 hCf2 hCf3 hCf4 hCt1 hCt2 hCt3 hCt4
            -- **SUBCASE 2.2.2: `2 ≤ gateRefCount C₀ (n + jA)` -> `(s - 3, s - 5)` branch on `G = jB`!**
            · have hrefA2 : 2 ≤ gateRefCount C₀ (C₀.varCount + jA) := by omega
              obtain ⟨jU, hjU, hjU_ne_B, hU_reads_A⟩ :=
                exists_other_reader_of_refCount_ge_2 (C := C₀) (w := C₀.varCount + jA) (jB := jB) hrefA2
              -- `jU` cannot ALSO read `jB`, by `lexOptimal_no_shared_AB_successor`!
              have hU_not_B : (C₀.gates[jU]'hjU).lhs ≠ C₀.varCount + jB ∧
                  (C₀.gates[jU]'hjU).rhs ≠ C₀.varCount + jB := by
                constructor
                · intro hUl
                  rcases hU_reads_A with hUa | hUa
                  · omega
                  · exact lexOptimal_no_shared_AB_successor hopt hjA hjB hjU hdA hdB hB_in
                      (Or.inr ⟨hUl, hUa⟩)
                · intro hUr
                  rcases hU_reads_A with hUa | hUa
                  · exact lexOptimal_no_shared_AB_successor hopt hjA hjB hjU hdA hdB hB_in
                      (Or.inl ⟨hUa, hUr⟩)
                  · omega
              obtain ⟨aL, dR, bF, hforce_op⟩ := b2Op_isAndType_unique_forcing hand
              -- Determine the forced value `aF` of `A` when `B = bF` (accounting for both input orders).
              have hex_aF : ∃ aF : Bool, ∀ z : Word,
                  evalWire C₀ z (C₀.varCount + jB) = bF → evalWire C₀ z (C₀.varCount + jA) = aF := by
                rcases hB_in with ⟨hl, hr⟩ | ⟨hl, hr⟩
                · refine ⟨aL, fun z hew => ?_⟩
                  have hg := evalWire_gate C₀ hC₀_wf z hjB
                  rw [hl, hr, hew] at hg
                  exact ((hforce_op _ _).mp hg.symm).1
                · refine ⟨dR, fun z hew => ?_⟩
                  have hg := evalWire_gate C₀ hC₀_wf z hjB
                  rw [hl, hr, hew] at hg
                  exact ((hforce_op _ _).mp hg.symm).2
              obtain ⟨aF, hA_forced⟩ := hex_aF
              -- Forcing branch (`B = bF`): drops `≥ 5` gates via `cascaded_elim_case_2_2_2`!
              let C₁_F := C₀.removeGate jB (.const bF)
              let C₂_F := C₁_F.removeGate jA (.const aF)
              have ⟨hC2F_wf, hC2F_sz⟩ :=
                cascaded_elim_case_2_2_2 hC₀_wf hC₀_nd hjA hjB hjU hAB hrefB2 hjU_ne_B
                  hU_reads_A hU_not_B bF aF
              let C_force := C₂_F.simplify
              have hCforce_wf : C_force.WellFormed := C₂_F.simplify_wellFormed hC2F_wf
              have hCforce_vc : C_force.varCount = C.varCount := by
                dsimp only [C_force, C₂_F, C₁_F]; rw [B2Circuit.simplify_varCount]; exact hC₀_vc
              have hCforce_sz : C_force.size ≤ s - 5 := by dsimp only [C_force, C₂_F, C₁_F] at *; omega
              have hCforce_ev : ∀ z, z.length = C.varCount →
                  evalWire C₀ z (C₀.varCount + jB) = bF → C_force.eval z = C.eval z := by
                intro z hz hewB
                have hz₀ : z.length = C₀.varCount := by omega
                have hr1 := removeGate_evalWire_at_z C₀ hjB (rep := .const bF)
                  (by simp [B2Out.valid]) z (by dsimp only [B2Out.eval]; exact hewB.symm)
                have hjA1 : jA < C₁_F.gates.length := by
                  have hsz1 := C₀.removeGate_size hjB (.const bF)
                  dsimp only [C₁_F, B2Circuit.size] at *; omega
                have hewA1 : evalWire C₁_F z (C₁_F.varCount + jA) = aF := by
                  have h1 := hr1.1 (C₀.varCount + jA) (by omega)
                  exact h1.trans (hA_forced z hewB)
                have hr2 := removeGate_evalWire_at_z C₁_F hjA1 (rep := .const aF)
                  (by simp [B2Out.valid]) z (by dsimp only [B2Out.eval]; exact hewA1.symm)
                dsimp only [C_force]
                rw [C₂_F.simplify_eval hC2F_wf hz₀, hr2.2, hr1.2, hC₀_ev z hz]
              -- Non-forcing branch (`B = !bF`): drops `≥ 3` gates via `nonDegenerateCount_removeGate_const_all`!
              let C₁_N := C₀.removeGate jB (.const (!bF))
              have hC1N_wf : C₁_N.WellFormed :=
                C₀.removeGate_wellFormed hC₀_wf hjB (rep := .const (!bF)) (by simp [B2Out.valid])
              let C_nonf := C₁_N.simplify
              have hCnonf_wf : C_nonf.WellFormed := C₁_N.simplify_wellFormed hC1N_wf
              have hCnonf_vc : C_nonf.varCount = C.varCount := by
                dsimp only [C_nonf, C₁_N]; rw [B2Circuit.simplify_varCount]; exact hC₀_vc
              have hCnonf_sz : C_nonf.size ≤ s - 3 := by
                have h1 := nonDegenerateCount_removeGate_const_all C₀ hC₀_wf hC₀_nd hjB (!bF)
                have h2 := C₁_N.simplify_size_le_nonDegenerate
                dsimp only [C_nonf, C₁_N] at *; omega
              have hCnonf_ev : ∀ z, z.length = C.varCount →
                  evalWire C₀ z (C₀.varCount + jB) = !bF → C_nonf.eval z = C.eval z := by
                intro z hz hewB
                have hz₀ : z.length = C₀.varCount := by omega
                have hr1 := removeGate_evalWire_at_z C₀ hjB (rep := .const (!bF))
                  (by simp [B2Out.valid]) z (by dsimp only [B2Out.eval]; exact hewB.symm)
                dsimp only [C_nonf]
                rw [C₁_N.simplify_eval hC1N_wf hz₀, hr1.2, hC₀_ev z hz]
              -- Recurse on `C_force` (`s - 5`) and `C_nonf` (`s - 3`), and combine via `gkw21_branch_3_5_nat`!
              obtain ⟨Φ_F, hLF, hPF, hDF, hEF⟩ := ih (s - 5) (by omega) (by omega) C_force hCforce_wf hCforce_sz
              obtain ⟨Φ_N, hLN, hPN, hDN, hEN⟩ := ih (s - 3) (by omega) (by omega) C_nonf hCnonf_wf hCnonf_sz
              rw [hCforce_vc] at hPF hDF hEF
              rw [hCnonf_vc] at hPN hDN hEN
              let G₀ := subcircuit C₀ jB true
              let G₁ := subcircuit C₀ jB false
              obtain ⟨hG₀_wf, hG₀_vc, _, hG₀_sz, hG₀_ev⟩ := subcircuit_spec hC₀_wf hjB true
              obtain ⟨hG₁_wf, hG₁_vc, _, hG₁_sz, hG₁_ev⟩ := subcircuit_spec hC₀_wf hjB false
              rw [hdB] at hG₀_sz hG₁_sz
              -- Match `bF = false` vs `bF = true` cleanly!
              cases bF with
              | false =>
                  have hcomb := disjoint_split_combine (n := C.varCount) (G₀ := G₀) (G₁ := G₁)
                    (Φ₀ := Φ_F) (Φ₁ := Φ_N) (val := fun z => evalWire C₀ z (C₀.varCount + jB))
                    (f_out := fun z => C.eval z)
                    (fun z _ => by simpa [Bool.xor_true] using hG₀_ev z)
                    (fun z _ => by simpa [Bool.xor_false] using hG₁_ev z)
                    hDF hDN
                    (fun z hz hw => (hEF z hz).trans (hCforce_ev z hz hw))
                    (fun z hz hw => (hEN z hz).trans (hCnonf_ev z hz hw))
                  refine ⟨Φ_F.prependGate G₀ ++ Φ_N.prependGate G₁, ?_, ⟨le_refl _, ?_⟩,
                    hcomb.2.1, hcomb.2.2⟩
                  · rw [hcomb.1, Nat.add_comm]
                    exact gkw21_branch_3_5_nat (by omega) hLN hLF
                  · intro b hb
                    rcases List.mem_append.mp hb with h0 | h1
                    · rcases List.mem_map.mp h0 with ⟨b', hb', rfl⟩
                      obtain ⟨hbl, hbc⟩ := hPF.2 b' hb'
                      refine ⟨by simp; omega, fun D hD => ?_⟩
                      rcases List.mem_cons.mp hD with rfl | hmem
                      · exact ⟨hG₀_wf, by dsimp only [G₀]; omega, by dsimp only [G₀]; omega⟩
                      · exact hbc D hmem
                    · rcases List.mem_map.mp h1 with ⟨b', hb', rfl⟩
                      obtain ⟨hbl, hbc⟩ := hPN.2 b' hb'
                      refine ⟨by simp; omega, fun D hD => ?_⟩
                      rcases List.mem_cons.mp hD with rfl | hmem
                      · exact ⟨hG₁_wf, by dsimp only [G₁]; omega, by dsimp only [G₁]; omega⟩
                      · exact hbc D hmem
              | true =>
                  have hcomb := disjoint_split_combine (n := C.varCount) (G₀ := G₀) (G₁ := G₁)
                    (Φ₀ := Φ_N) (Φ₁ := Φ_F) (val := fun z => evalWire C₀ z (C₀.varCount + jB))
                    (f_out := fun z => C.eval z)
                    (fun z _ => by simpa [Bool.xor_true] using hG₀_ev z)
                    (fun z _ => by simpa [Bool.xor_false] using hG₁_ev z)
                    hDN hDF
                    (fun z hz hw => (hEN z hz).trans (hCnonf_ev z hz hw))
                    (fun z hz hw => (hEF z hz).trans (hCforce_ev z hz hw))
                  refine ⟨Φ_N.prependGate G₀ ++ Φ_F.prependGate G₁, ?_, ⟨le_refl _, ?_⟩,
                    hcomb.2.1, hcomb.2.2⟩
                  · rw [hcomb.1]
                    exact gkw21_branch_3_5_nat (by omega) hLN hLF
                  · intro b hb
                    rcases List.mem_append.mp hb with h0 | h1
                    · rcases List.mem_map.mp h0 with ⟨b', hb', rfl⟩
                      obtain ⟨hbl, hbc⟩ := hPN.2 b' hb'
                      refine ⟨by simp; omega, fun D hD => ?_⟩
                      rcases List.mem_cons.mp hD with rfl | hmem
                      · exact ⟨hG₀_wf, by dsimp only [G₀]; omega, by dsimp only [G₀]; omega⟩
                      · exact hbc D hmem
                    · rcases List.mem_map.mp h1 with ⟨b', hb', rfl⟩
                      obtain ⟨hbl, hbc⟩ := hPF.2 b' hb'
                      refine ⟨by simp; omega, fun D hD => ?_⟩
                      rcases List.mem_cons.mp hD with rfl | hmem
                      · exact ⟨hG₁_wf, by dsimp only [G₁]; omega, by dsimp only [G₁]; omega⟩
                      · exact hbc D hmem

/-- **Repaired `Theorem 1.1(1)` (GKW '21, Section 1.2 & Section 4.2):**
Every well-formed `B_2` circuit `C` of size `s` can be computed as a **disjoint** (`Remark 4.5`)
`OR_{2^⌈s/2⌉} ◦ AND_{s + 1} ◦ OR_2` circuit. (Repairs the paper's `AND_s ◦ OR_2` off-by-one;
Section 4 proves `s + 1` is sharp for all `s`.) -/
theorem gkw21_theorem_1_1_part1 {s : Nat} {C : B2Circuit} (hwf : C.WellFormed) (hsz : C.size ≤ s) :
    ∃ Ψ : Depth3OrKCNF,
      Ψ.HasParams C.varCount (2 ^ ((s + 1) / 2)) (s + 1) 2 ∧
      Ψ.IsDisjoint C.varCount ∧
      ∀ z : Word, z.length = C.varCount → Ψ.eval z = C.eval z := by
  obtain ⟨Φ, hP, hcost, hD, hE⟩ := gkw21_theorem_4_4_part1 s C hwf hsz
  obtain ⟨Ψ, hΨ_p, hΨ_d, hΨ_e⟩ :=
    orAndCirc_to_depth3Or2CNF_sharp hP.1 (fun b hb => ⟨hcost b hb, (hP.2 b hb).2⟩)
  exact ⟨Ψ, hΨ_p, hΨ_d hD, fun z hz => (hΨ_e z hz).trans (hE z hz)⟩

/-- **Repaired `Theorem 1.1(2)` (GKW '21, Section 1.2 & Section 4.2):**
For every `s ≥ 1` and every well-formed `B_2` circuit `C` of size `≤ s`, `C` can be computed as
a **disjoint** (`Remark 4.5`) `OR_p ◦ AND_{2^14 * s} ◦ OR_16` circuit with `p ^ 39 ≤ 2 ^ (10 * s)`
(and hence `p ≤ 2 ^ ⌈10 * s / 39⌉`). -/
theorem gkw21_theorem_1_1_part2 {s : Nat} (hs : 1 ≤ s) {C : B2Circuit}
    (hwf : C.WellFormed) (hsz : C.size ≤ s) :
    ∃ Ψ : Depth3OrKCNF,
      Ψ.length ^ 39 ≤ 2 ^ (10 * s) ∧
      Ψ.HasParams C.varCount (2 ^ ((10 * s + 38) / 39)) (2 ^ 14 * s) 16 ∧
      Ψ.IsDisjoint C.varCount ∧
      ∀ z : Word, z.length = C.varCount → Ψ.eval z = C.eval z := by
  by_cases hs1 : s = 1
  · -- Direct `s = 1` branch: `C.size ≤ 1` converts to a single `2`-CNF of `≤ 2 ≤ 2^14 * 1` clauses!
    subst hs1
    obtain ⟨cnf, hcp, hce⟩ := b2Circuit_to_cnf hwf hsz
    refine ⟨[cnf], by simp, ⟨by simp, fun c hc => ?_⟩, ?_, fun z hz => ?_⟩
    · rw [List.mem_singleton.mp hc]
      refine ⟨by have := hcp.1; norm_num at this ⊢; omega, fun cl hcl => ?_⟩
      obtain ⟨hw, hv⟩ := hcp.2 cl hcl
      exact ⟨by omega, hv⟩
    · intro z _; simp [Depth3OrKCNF.sumEval]; split_ifs <;> omega
    · simp [Depth3OrKCNF.eval, hce z hz]
  · -- `s ≥ 2`: `((s + 2) / 3) * 2 ^ 15 ≤ 2 ^ 14 * s` since `2 * ((s + 2) / 3) ≤ s`!
    obtain ⟨Φ, hL, hP, hD, hE⟩ := gkw21_theorem_4_4_part2 s hs C hwf hsz
    obtain ⟨Ψ, hΨ_p, hΨ_d, hΨ_e⟩ := orAndCirc_to_depth3OrKCNF hP
    have hq : ((s + 2) / 3) * 2 ^ 15 ≤ 2 ^ 14 * s := by
      have h2 : 2 * ((s + 2) / 3) ≤ s := by omega
      calc ((s + 2) / 3) * 2 ^ 15 = 2 ^ 14 * (2 * ((s + 2) / 3)) := by ring
        _ ≤ 2 ^ 14 * s := Nat.mul_le_mul_left _ h2
    have hlen_pow : Ψ.length ^ 39 ≤ 2 ^ (10 * s) :=
      le_trans (Nat.pow_le_pow_left hΨ_p.1 39) hL
    refine ⟨Ψ, hlen_pow, ⟨pow39_le_implies_le_pow_ceil hlen_pow, fun c hc => ?_⟩,
      hΨ_d hD, fun z hz => (hΨ_e z hz).trans (hE z hz)⟩
    exact ⟨le_trans (hΨ_p.2 c hc).1 hq, (hΨ_p.2 c hc).2⟩

/-! ### Section 4: Sharpness & Errata Refutations (`Thm 4.4(1)`, `Thm 1.1(1)`, `Lemma 1.3`) -/

/-- Flip bit `i` of a Boolean word `z`. -/
def flipWordBit (z : Word) (i : Nat) : Word :=
  z.set i (!(OracleCircuit.lookup z i))

/-- Length of `flipWordBit z i` equals `z.length`. -/
theorem flipWordBit_length (z : Word) (i : Nat) : (flipWordBit z i).length = z.length :=
  List.length_set

/-- Lookup in `flipWordBit z i` flips bit `i` (when `i < z.length`) and preserves all other bits. -/
theorem lookup_flipWordBit (z : Word) {i j : Nat} (hi : i < z.length) :
    OracleCircuit.lookup (flipWordBit z i) j =
      if j = i then !(OracleCircuit.lookup z i) else OracleCircuit.lookup z j := by
  dsimp only [OracleCircuit.lookup, flipWordBit]
  by_cases hji : j = i
  · subst hji; simp [List.getElem?_set_self hi]
  · simp [hji, List.getElem?_set_ne (Ne.symm hji)]

/-- **Isolated-Input Clause Lower Bound:**
A single clause satisfied on `z` can reject at most **one** Hamming-distance-`1` neighbor of `z`
(namely flipping the variable of a satisfied literal). Consequently, if `z` (`z.length = n`) is an
isolated `1`-input of `f`, **any** CNF `cnf` (of arbitrary clause width!) with `cnf ≤ f` and
`cnf.eval z = true` must contain **at least `n` clauses**. -/
theorem isolated_cnf_clauses_ge_n {n : Nat} {f : Word → Bool} {z : Word}
    (hz : z.length = n)
    (hiso : ∀ i < n, f (flipWordBit z i) = false)
    {cnf : B2CNF}
    (hle : ∀ w : Word, w.length = n → cnf.eval w = true → f w = true)
    (htrue : cnf.eval z = true) :
    n ≤ cnf.length := by
  -- Every `i < n` must be rejected by some clause `cl ∈ cnf`; map each `i : Fin n` to a clause index
  -- `φ i : Fin cnf.length` with `cnf[φ i].eval (flipWordBit z i) = false`, and show `φ` is injective!
  have hex : ∀ i : Fin n, ∃ c : Fin cnf.length, (cnf[c.val]'c.isLt).eval (flipWordBit z i.val) = false := by
    intro i
    have hfl : cnf.eval (flipWordBit z i.val) = false := by
      by_contra hnt
      have ht : cnf.eval (flipWordBit z i.val) = true := Bool.eq_true_of_not_eq_false hnt
      have hf := hle _ (by rw [flipWordBit_length, hz]) ht
      rw [hiso i.val i.isLt] at hf; cases hf
    dsimp only [B2CNF.eval] at hfl
    obtain ⟨cl, hcl_mem, hcl_f⟩ := List.all_eq_false.mp hfl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcl_mem
    exact ⟨⟨idx, hidx⟩, Bool.eq_false_iff.mpr hcl_f⟩
  classical
  choose φ hφ using hex
  have hinj : Function.Injective φ := by
    intro i₁ i₂ heq
    by_contra hne
    have hval_ne : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    let cl := cnf[(φ i₁).val]'(φ i₁).isLt
    have hcl_z : cl.eval z = true :=
      List.all_eq_true.mp htrue cl (List.getElem_mem (φ i₁).isLt)
    obtain ⟨l, hl_mem, hl_true⟩ := List.any_eq_true.mp hcl_z
    -- `l.var` cannot equal both `i₁.val` and `i₂.val`!
    by_cases h1 : l.var = i₁.val
    · have h2 : l.var ≠ i₂.val := by omega
      have hfl2 : cl.eval (flipWordBit z i₂.val) = false := by
        dsimp only [cl]; rw [heq]; exact hφ i₂
      have hl_fl2 : l.eval (flipWordBit z i₂.val) = true := by
        dsimp only [B2Literal.eval]
        rw [lookup_flipWordBit z (by omega : i₂.val < z.length)]
        simp only [h2, ↓reduceIte]
        exact hl_true
      have : cl.eval (flipWordBit z i₂.val) = true := List.any_eq_true.mpr ⟨l, hl_mem, hl_fl2⟩
      rw [this] at hfl2; cases hfl2
    · have hfl1 : cl.eval (flipWordBit z i₁.val) = false := hφ i₁
      have hl_fl1 : l.eval (flipWordBit z i₁.val) = true := by
        dsimp only [B2Literal.eval]
        rw [lookup_flipWordBit z (by omega : i₁.val < z.length)]
        simp only [h1, ↓reduceIte]
        exact hl_true
      have : cl.eval (flipWordBit z i₁.val) = true := List.any_eq_true.mpr ⟨l, hl_mem, hl_fl1⟩
      rw [this] at hfl1; cases hfl1
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa using hcard

/-- Concrete `3`-variable, `2`-gate `B_2` counterexample circuit computing `(x_0 ∧ x_1) ⊕ x_2`. -/
def erratum2GateCircuit : B2Circuit :=
  { varCount := 3
    gates := [⟨.andOp, 0, 1⟩, ⟨.xorOp, 3, 2⟩]
    out := .wire 4 false }

/-- `erratum2GateCircuit` is well-formed, has `size = 2`, computes `(x_0 ∧ x_1) ⊕ x_2`, and has
`[true, true, false]` as an isolated `1`-input. -/
theorem erratum2GateCircuit_spec :
    erratum2GateCircuit.WellFormed ∧
    erratum2GateCircuit.size = 2 ∧
    erratum2GateCircuit.eval [true, true, false] = true ∧
    (∀ i < 3, erratum2GateCircuit.eval (flipWordBit [true, true, false] i) = false) := by
  refine ⟨⟨by decide, fun i => by fin_cases i <;> decide⟩, rfl, by decide, ?_⟩
  intro i hi
  interval_cases i <;> decide

/-- **Erratum E3/E6 Refutation (`Theorem 4.4(1)` `AND_{⌈s/2⌉} ◦ C(1)` Fails at `s = 2`):**
No `OR_p ◦ AND_1 ◦ C(1)` circuit (for ANY top fan-in `p`!) can compute the `2`-gate circuit
`erratum2GateCircuit` (`(x_0 ∧ x_1) ⊕ x_2`), proving that `Theorem 4.4(1)`'s un-repaired
`AND_{⌈s/2⌉} ◦ C(1)` bound is false at `s = 2` (and justifying our repaired `⌊s/2⌋ + 1`). -/
theorem gkw21_thm_4_4_part1_paper_bound_false_at_s2 :
    ¬ ∃ (p : Nat) (Φ : OrAndCircCircuit),
      Φ.HasParams 3 p 1 1 ∧
      ∀ z : Word, z.length = 3 → Φ.eval z = erratum2GateCircuit.eval z := by
  rintro ⟨p, Φ, hpar, hev⟩
  have ⟨_, _, h1, hiso⟩ := erratum2GateCircuit_spec
  let z0 : Word := [true, true, false]
  have hz0 : z0.length = 3 := rfl
  have hΦ1 : Φ.eval z0 = true := (hev z0 hz0).trans h1
  obtain ⟨b, hb_mem, hb_true⟩ := List.any_eq_true.mp hΦ1
  obtain ⟨hb_len, hb_cs⟩ := hpar.2 b hb_mem
  cases b with
  | nil =>
      -- Empty branch evaluates to `true` on every input, contradicting `f([false, true, false]) = false`!
      have hf : Φ.eval (flipWordBit z0 0) = true :=
        List.any_eq_true.mpr ⟨[], hb_mem, rfl⟩
      rw [hev _ (by rw [flipWordBit_length, hz0]), hiso 0 (by omega)] at hf
      cases hf
  | cons C rest =>
      cases rest with
      | cons _ _ => simp at hb_len
      | nil =>
          obtain ⟨hC_wf, hC_vc, hC_sz⟩ := hb_cs C List.mem_cons_self
          have hC_true : C.eval z0 = true := by
            simpa [OrAndCircCircuit.evalBranch] using hb_true
          -- `C` has size `≤ 1`, so it depends on `≤ 2` of the `3` input coordinates!
          obtain ⟨S, hScard, hSdep⟩ := depends_on_le_size_add_one C hC_wf
          have hSlt : S.card < (Finset.univ : Finset (Fin C.varCount)).card := by
            simp [hC_vc]; omega
          obtain ⟨i0, _, hi0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
          have hC_fl : C.eval (flipWordBit z0 i0.val) = C.eval z0 := by
            refine hSdep _ _ (by rw [flipWordBit_length, hz0, hC_vc]) (by rw [hz0, hC_vc]) fun j hj => ?_
            have hj_ne : j.val ≠ i0.val := fun h => hi0_not (Fin.ext h ▸ hj)
            rw [lookup_flipWordBit z0 (by rw [hz0, ← hC_vc]; exact i0.isLt)]
            simp only [hj_ne, ↓reduceIte]
          have hΦ_fl : Φ.eval (flipWordBit z0 i0.val) = true :=
            List.any_eq_true.mpr ⟨[C], hb_mem, by simp [OrAndCircCircuit.evalBranch, hC_fl, hC_true]⟩
          rw [hev _ (by rw [flipWordBit_length, hz0]), hiso i0.val (by omega)] at hΦ_fl
          cases hΦ_fl

/-- **Erratum E3/E6 Refutation (`Theorem 1.1(1)` `AND_s ◦ OR_2` Fails at `s = 2`, Even for
Unbounded Clause Width!):**
No `OR_p ◦ AND_2 ◦ OR_k` circuit (for ANY `p` and ANY width `k`!) can compute the `2`-gate
circuit `erratum2GateCircuit` (`(x_0 ∧ x_1) ⊕ x_2`). -/
theorem gkw21_thm_1_1_part1_paper_bound_false_at_s2 :
    ¬ ∃ (p k : Nat) (Ψ : Depth3OrKCNF),
      Ψ.HasParams 3 p 2 k ∧
      ∀ z : Word, z.length = 3 → Ψ.eval z = erratum2GateCircuit.eval z := by
  rintro ⟨p, k, Ψ, hpar, hev⟩
  have ⟨_, _, h1, hiso⟩ := erratum2GateCircuit_spec
  let z0 : Word := [true, true, false]
  have hΨ1 : Ψ.eval z0 = true := (hev z0 rfl).trans h1
  obtain ⟨cnf, hcnf_mem, hcnf_true⟩ := List.any_eq_true.mp hΨ1
  have hge3 : 3 ≤ cnf.length := isolated_cnf_clauses_ge_n (n := 3) (f := erratum2GateCircuit.eval)
    (z := z0) rfl hiso
    (fun w hw hcw => by rw [← hev w hw]; exact List.any_eq_true.mpr ⟨cnf, hcnf_mem, hcw⟩)
    hcnf_true
  have hle2 := (hpar.2 cnf hcnf_mem).1
  omega

/-- Concrete `2`-variable, `1`-gate `XOR` circuit `x_0 ⊕ x_1` (witnessing `s = 1` tightness for
both `Theorem 1.1(1)` and `Lemma 1.3`'s strict-`< s` boundary). -/
def xor2GateCircuit : B2Circuit :=
  { varCount := 2
    gates := [⟨.xorOp, 0, 1⟩]
    out := .wire 2 false }

/-- **Erratum E3/E6 Refutation (`Theorem 1.1(1)` `AND_s ◦ OR_2` Fails at `s = 1`):**
No `OR_p ◦ AND_1 ◦ OR_k` circuit (for ANY `p, k`) can compute the `1`-gate circuit `x_0 ⊕ x_1`. -/
theorem gkw21_thm_1_1_part1_paper_bound_false_at_s1 :
    ¬ ∃ (p k : Nat) (Ψ : Depth3OrKCNF),
      Ψ.HasParams 2 p 1 k ∧
      ∀ z : Word, z.length = 2 → Ψ.eval z = xor2GateCircuit.eval z := by
  rintro ⟨p, k, Ψ, hpar, hev⟩
  let z0 : Word := [true, false]
  have h1 : xor2GateCircuit.eval z0 = true := by decide
  have hiso : ∀ i < 2, xor2GateCircuit.eval (flipWordBit z0 i) = false := by
    intro i hi; interval_cases i <;> decide
  have hΨ1 : Ψ.eval z0 = true := (hev z0 rfl).trans h1
  obtain ⟨cnf, hcnf_mem, hcnf_true⟩ := List.any_eq_true.mp hΨ1
  have hge2 : 2 ≤ cnf.length := isolated_cnf_clauses_ge_n (n := 2) (f := xor2GateCircuit.eval)
    (z := z0) rfl hiso
    (fun w hw hcw => by rw [← hev w hw]; exact List.any_eq_true.mpr ⟨cnf, hcnf_mem, hcw⟩)
    hcnf_true
  have hle1 := (hpar.2 cnf hcnf_mem).1
  omega

/-- **`Lemma 1.3` Boundary Witness (`s = 1`):** The `1`-gate formula `x_0 ⊕ x_1` cannot be
expressed as an OR of size-`0` (`< 1`) `B_2` formulas, confirming `size ≤ s` (strictly `< s` when
not already a formula) is exact. -/
theorem gkw21_lemma_1_3_strict_lt_fails_at_s1 :
    ¬ ∃ Fs : List B2Circuit,
      (∀ F ∈ Fs, F.WellFormed ∧ F.varCount = 2 ∧ F.size < 1) ∧
      ∀ z : Word, z.length = 2 → (Fs.any fun F => F.eval z) = xor2GateCircuit.eval z := by
  rintro ⟨Fs, hFs, hev⟩
  let z0 : Word := [true, false]
  have h1 : xor2GateCircuit.eval z0 = true := by decide
  have hiso : ∀ i < 2, xor2GateCircuit.eval (flipWordBit z0 i) = false := by
    intro i hi; interval_cases i <;> decide
  obtain ⟨F, hF_mem, hF_true⟩ := List.any_eq_true.mp ((hev z0 rfl).trans h1)
  obtain ⟨hF_wf, hF_vc, hF_sz⟩ := hFs F hF_mem
  obtain ⟨S, hScard, hSdep⟩ := depends_on_le_size_add_one F hF_wf
  have hSlt : S.card < (Finset.univ : Finset (Fin F.varCount)).card := by
    simp [hF_vc]; omega
  obtain ⟨i0, _, hi0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hSlt
  have hF_fl : F.eval (flipWordBit z0 i0.val) = F.eval z0 := by
    refine hSdep _ _ (by rw [flipWordBit_length]; simp [z0, hF_vc]) (by simp [z0, hF_vc]) fun j hj => ?_
    have hj_ne : j.val ≠ i0.val := fun h => hi0_not (Fin.ext h ▸ hj)
    rw [lookup_flipWordBit z0 (by
      have hlen : z0.length = 2 := rfl
      rw [hlen, ← hF_vc]; exact i0.isLt)]
    simp only [hj_ne, ↓reduceIte]
  have hFs_fl : (Fs.any fun G => G.eval (flipWordBit z0 i0.val)) = true :=
    List.any_eq_true.mpr ⟨F, hF_mem, hF_fl.trans hF_true⟩
  rw [hev _ (by rw [flipWordBit_length]; rfl), hiso i0.val (by omega)] at hFs_fl
  cases hFs_fl

end PNP.GKW21UnboundedDepth3ReductionCore
