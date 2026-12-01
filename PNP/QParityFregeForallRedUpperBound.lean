/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FregeAndEFForallRedCore
import PNP.QBFExpansionAndLDQResBounds

/-!
# Direct Quadratic-Size `Frege + ∀-red` Refutations of `QParity_n`

This module constructs explicit `O(n²)`-size `Frege + ∀-red` (`QFregeProof`) refutations of the
Beyersdorff–Chew–Janota formulas `QParity_n` (`qparityPCNF n`) and combines them with the
exponential `QParity_n` lower bounds for `Q-Res`, `QU-Res`, and `AC⁰-Frege + ∀-red` to obtain the
strict separations `Q-Res, QU-Res, AC⁰-Frege + ∀-red ⊊_p Frege + ∀-red` of Beyersdorff, Bonacina,
Chew, and Pich (*ITCS 2016* / *J. ACM* 67(2), 2020).

## The Refutation

`qparityPCNF n` is `∃ x_0 … x_{n-1} ∀ z ∃ t_0 … t_{n-1}` with matrix `t_0 = x_0`,
`t_{k+1} = t_k ⊕ x_{k+1}`, and `t_{n-1} ≠ z`. Lines of `Frege + ∀-red` are arbitrary formulas, so
the parity of the inputs can be written down and reasoned about directly:

1. **Balanced XOR trees (`balXor`, Section 1).** `balXor lo len` is the balanced binary `⊕`-tree
   over `x_lo, …, x_{lo+len-1}`; since `A ⊕ B := ¬(A ↔ B)` duplicates both arguments, its size is
   quadratic, `(balXor lo len).formSize + 9 ≤ 18 * len²` (`formSize_balXor_add_le`).
2. **Interval lemmas (`interval_derives`, Section 5).** By divide and conquer on the interval
   `(k, k + len]`, `Frege + ∀-red` derives `t_{k+len} ↔ (t_k ⊕ balXor (k + 1) len)`. Merging the
   two balanced halves is a single instance of one fixed five-variable propositional schema on
   formulas of size `O(len²)`, giving total cost at most `qparitySchemaConst * (54 * len²)`.
3. **A line over `x` and `z` only (`qparity_derives_bot`, Section 6).** One further schema
   instance eliminates `t_0` and `t_{n-1}` and yields `z ↔ ¬(x_0 ⊕ balXor 1 (n - 1))`, in which
   every variable other than `z` is quantified to the left of `z`.
4. **Two `∀-red` steps.** Reducing `z` to `⊥` and to `⊤` gives `⊥ ↔ ¬P` and `⊤ ↔ ¬P`, which are
   jointly contradictory by a last fixed schema.

No threshold counting, extension variable, or simulation of another proof system is involved.
(The published `PNP.QBFFregeHierarchySim` also yields polynomial-size `Frege + ∀-red`
refutations of `QParity_n`, by simulating a depth-`4` `TC⁰-Frege + ∀-red` proof through Buss's
`NC¹` counting formulas, with a size bound of degree `7 * (48 * 4 + 73) = 1855` in `n`.)

## Main Results

- `qFrege_qparity_quadratic_refutation` / `qEF_qparity_quadratic_refutation`: for `1 ≤ n` there
  are `QFregeProof (qparityPCNF n)` and `QEFProof (qparityPCNF n)` refutations of symbol size
  `proofSize ≤ qparityFregeConst * (n + 1) ^ 2`.
- `qAC0Frege_p_simulates_in_qFrege`, `quRes_p_simulates_in_qFrege`, `qRes_p_simulates_in_qFrege`:
  polynomial simulations of `AC⁰-Frege + ∀-red`, `QU-Res`, and `Q-Res` by `Frege + ∀-red`,
  obtained by composing the published simulations
  `QU-Res ≤_p AC⁰-Frege + ∀-red ≤_p TC⁰-Frege + ∀-red ≤_p Frege + ∀-red`.
- `qac0Frege_cannot_p_simulate_qFrege`, `quRes_cannot_p_simulate_qFrege`,
  `qRes_cannot_p_simulate_qFrege`: no polynomial bound `C * (S + n + 2) ^ K` lets fixed-depth
  `AC⁰-Frege + ∀-red`, `QU-Res`, or `Q-Res` simulate `Frege + ∀-red` on the family
  `qparityPCNF n`. The exponential lower bounds used here are the published
  `PNP.QBFFregeParitySeparation.qac0Frege_qparity_exp_lower_bound` and
  `PNP.QBFExpansionAndLDQResBounds.qures_qparity_exp_lower_bound`.
- `qFrege_strictly_p_dominates_qAC0Frege_and_resolution`: all of the above in one statement.

## The Constants

`qparityFregeConst = qparitySchemaConst * 400`, where `qparitySchemaConst` is `2` plus the sum of
the Hilbert tree sizes of the five fixed propositional schemas of Section 3, each obtained from
Kalmar completeness (`tautSchema`). Both are explicit closed natural-number terms independent of
`n`; their numerals are never computed. The schemas and both constants are `@[irreducible]`, and
all facts about them are instances of generic lemmas (`schemaSizeSum_bounds`,
`scaleFregeConst_eq`), so that neither the elaborator nor the kernel unfolds a completeness
derivation.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QParityFregeForallRedUpperBound

open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.ExtendedAndSubstitutionFrege
open PNP.QBFFregeStrategyCore
open PNP.QBFFregeAC0Compile
open PNP.FregeAndEFForallRedCore

/-! ## Section 1: Balanced XOR Formulas over `PForm` -/

/-- Exclusive-or connective `A ⊕ B := ¬(A ↔ B)` over `PForm`. -/
def xorF (A B : PForm) : PForm :=
  (A.iff B).neg

/-- Evaluation of `xorF A B` is the Boolean exclusive-or of the two evaluations. -/
@[simp] theorem eval_xorF (ρ : Nat → Bool) (A B : PForm) :
    (xorF A B).eval ρ = xor (A.eval ρ) (B.eval ρ) := by
  simp only [xorF, PForm.eval_neg, PForm.eval_iff]
  cases A.eval ρ <;> cases B.eval ρ <;> rfl

/-- Syntactic size of `xorF A B` is `2 * |A| + 2 * |B| + 9`. -/
theorem formSize_xorF (A B : PForm) :
    (xorF A B).formSize = 2 * A.formSize + 2 * B.formSize + 9 := by
  simp only [xorF, PForm.formSize_neg, PForm.formSize_iff]

/-- Variable occurrences of a biconditional. -/
theorem occursIn_iff (v : Nat) (A B : PForm) :
    (A.iff B).occursIn v = (A.occursIn v || B.occursIn v) := by
  simp only [PForm.iff, PForm.and, PForm.neg, PForm.occursIn]
  cases A.occursIn v <;> cases B.occursIn v <;> rfl

/-- Variable occurrences of a negation. -/
theorem occursIn_neg (v : Nat) (A : PForm) : A.neg.occursIn v = A.occursIn v := by
  simp only [PForm.neg, PForm.occursIn, Bool.or_false]

/-- Variable occurrences of `xorF A B`. -/
theorem occursIn_xorF (v : Nat) (A B : PForm) :
    (xorF A B).occursIn v = (A.occursIn v || B.occursIn v) := by
  rw [xorF, occursIn_neg, occursIn_iff]

/-- Variable bound of `xorF A B`. -/
theorem maxVarSucc_xorF_le {A B : PForm} {N : Nat} (hA : A.maxVarSucc ≤ N)
    (hB : B.maxVarSucc ≤ N) : (xorF A B).maxVarSucc ≤ N := by
  simp only [xorF, PForm.iff, PForm.and, PForm.neg, PForm.maxVarSucc]
  omega

/-- Balanced binary XOR tree over the variables `lo, …, lo + len - 1` (`⊥` when `len = 0`):
an interval of length `len ≥ 2` is split into halves of lengths `len / 2` and `len - len / 2`. -/
def balXor : Nat → Nat → PForm
  | _, 0 => PForm.bot
  | lo, 1 => PForm.var lo
  | lo, len + 2 =>
      xorF (balXor lo ((len + 2) / 2)) (balXor (lo + (len + 2) / 2) (len + 2 - (len + 2) / 2))
termination_by _ len => len
decreasing_by all_goals omega

/-- The empty balanced XOR is `⊥`. -/
theorem balXor_zero (lo : Nat) : balXor lo 0 = PForm.bot := by
  rw [balXor]

/-- The singleton balanced XOR is the variable itself. -/
theorem balXor_one (lo : Nat) : balXor lo 1 = PForm.var lo := by
  rw [balXor]

/-- Unfolding of `balXor` on an interval of length at least `2`. -/
theorem balXor_split (lo : Nat) {len : Nat} (h2 : 2 ≤ len) :
    balXor lo len = xorF (balXor lo (len / 2)) (balXor (lo + len / 2) (len - len / 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, len = m + 2 := ⟨len - 2, by omega⟩
  rw [balXor]

private theorem sq_add (h k : Nat) : (h + k) * (h + k) = h * h + 2 * (h * k) + k * k := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k h]; omega

private theorem bal_split_arith {len : Nat} (h2 : 2 ≤ len) :
    ∃ h k, len / 2 = h ∧ len - len / 2 = k ∧ 1 ≤ h ∧ h ≤ k ∧ k ≤ h + 1 ∧ len = h + k :=
  ⟨len / 2, len - len / 2, rfl, rfl, by omega, by omega, by omega, by omega⟩

private theorem bal_sq_arith {h k : Nat} (h1 : 1 ≤ h) (hk : h ≤ k) (hk' : k ≤ h + 1) :
    h * h + k * k ≤ 2 * (h * k) + 1 ∧ k * k ≤ 2 * (h * k) ∧ h * h ≤ k * k ∧ 1 ≤ h * h := by
  have hpos : 1 ≤ h * h := Nat.mul_pos h1 h1
  have hmono : h * h ≤ k * k := Nat.mul_le_mul hk hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · obtain rfl : k = h + 1 := by omega
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hmono ⊢
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Quadratic size of balanced XOR trees:** for `1 ≤ len`,
`(balXor lo len).formSize + 9 ≤ 18 * (len * len)`. -/
theorem formSize_balXor_add_le : ∀ (len lo : Nat), 1 ≤ len →
    (balXor lo len).formSize + 9 ≤ 18 * (len * len) := by
  intro len
  induction len using Nat.strongRecOn with
  | _ len ih =>
    intro lo hlen
    rcases Nat.lt_or_ge len 2 with hlt | h2
    · obtain rfl : len = 1 := by omega
      rw [balXor_one]; simp only [PForm.formSize]; omega
    · obtain ⟨h, k, eh, ek, h1, hhk, hkh, hsum⟩ := bal_split_arith h2
      have ih1 := ih h (by omega) lo h1
      have ih2 := ih k (by omega) (lo + h) (by omega)
      obtain ⟨hbal, -, -, -⟩ := bal_sq_arith h1 hhk hkh
      rw [balXor_split lo h2, ek, eh, formSize_xorF, hsum, sq_add]
      omega

/-- Size bound for balanced XOR trees of arbitrary (possibly zero) length. -/
theorem formSize_balXor_le (lo len : Nat) : (balXor lo len).formSize ≤ 18 * (len * len) + 1 := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · rw [balXor_zero]; simp only [PForm.formSize]; omega
  · have := formSize_balXor_add_le len lo hpos; omega

/-- Every variable occurring in `balXor lo len` lies in the interval `[lo, lo + len)`. -/
theorem occursIn_balXor : ∀ (len lo v : Nat), (balXor lo len).occursIn v = true →
    lo ≤ v ∧ v < lo + len := by
  intro len
  induction len using Nat.strongRecOn with
  | _ len ih =>
    intro lo v hv
    rcases Nat.lt_or_ge len 2 with hlt | h2
    · rcases Nat.eq_zero_or_pos len with rfl | hpos
      · rw [balXor_zero] at hv
        exact absurd hv (by simp [PForm.occursIn])
      · obtain rfl : len = 1 := by omega
        rw [balXor_one] at hv
        have hvlo : v = lo := of_decide_eq_true hv
        omega
    · rw [balXor_split lo h2, occursIn_xorF, Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · have := ih (len / 2) (by omega) lo v hv; omega
      · have := ih (len - len / 2) (by omega) (lo + len / 2) v hv; omega

/-- Variable bound of balanced XOR trees. -/
theorem maxVarSucc_balXor_le (lo len : Nat) : (balXor lo len).maxVarSucc ≤ lo + len :=
  PForm.maxVarSucc_le_of_all_lt (fun v hv => (occursIn_balXor len lo v hv).2)

/-! ## Section 2: Cost Accounting & Multi-Premise Schema Application -/

private theorem schema_cost_le {K T M m r : Nat} (hT : T ≤ K) (h : m * M ≤ r) :
    m * (T * M) ≤ K * r :=
  calc m * (T * M) ≤ m * (K * M) := Nat.mul_le_mul_left m (Nat.mul_le_mul_right M hT)
    _ = K * (m * M) := Nat.mul_left_comm m K M
    _ ≤ K * r := Nat.mul_le_mul_left K h

private theorem mul_add3 (K a b c : Nat) : K * a + K * b + K * c = K * (a + b + c) := by
  rw [Nat.mul_add, Nat.mul_add]

private theorem mul_add4 (K a b c d : Nat) :
    K * a + K * b + K * c + K * d = K * (a + b + c + d) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]

/-- Linear size bound for clause formulas: `(qClauseToPForm c).formSize ≤ 6 * c.length + 1`. -/
theorem formSize_qClauseToPForm_le :
    ∀ c : QClause, (qClauseToPForm c).formSize ≤ 6 * c.length + 1
  | [] => by simp [qClauseToPForm, PForm.formSize]
  | l :: ls => by
      have ih := formSize_qClauseToPForm_le ls
      have hl : (qLitToPForm l).formSize ≤ 3 := by
        unfold qLitToPForm
        split
        · exact Nat.le_add_left 1 2
        · rw [PForm.formSize_neg]; exact Nat.le_refl 3
      rw [qClauseToPForm, PForm.formSize_or, List.length_cons]
      omega

/-- Any matrix clause of `Φ` is a `Frege + ∀-red` axiom line of linear size. -/
theorem qf_of_clause {Φ : PCNF} {avail : List PForm} {c : QClause} (hc : c ∈ Φ.matrix) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (qClauseToPForm c) (6 * c.length + 1) := by
  have hmem : qClauseToPForm c ∈ pcnfMatrixPForms Φ := List.mem_map_of_mem hc
  exact (QEFDerives.of_matrix hmem (pcnfMatrixPForms_maxVarSucc_le Φ _ hmem)).mono
    (fun _ h => h) (formSize_qClauseToPForm_le c)

/-- Sequentially derive every formula of `Ps` (each at cost at most `c`) and then derive `ψ` from
them, for a total cost of `Ps.length * c + c'`. -/
theorem qefDerives_chainList {Φ : PCNF} {base : Nat} {defs : List PForm} :
    ∀ (Ps : List PForm) {avail : List PForm} {ψ : PForm} {c c' : Nat},
      (∀ P ∈ Ps, QEFDerives Φ base defs avail P c) →
      QEFDerives Φ base defs (Ps ++ avail) ψ c' →
      QEFDerives Φ base defs avail ψ (Ps.length * c + c')
  | [], _, _, _, _, _, h2 => h2.mono (fun _ h => h) (by simp)
  | P :: Ps, avail, ψ, c, c', h1, h2 => by
      have hP := h1 P List.mem_cons_self
      have hrest : QEFDerives Φ base defs (P :: avail) ψ (Ps.length * c + c') :=
        qefDerives_chainList Ps
          (fun P' hP' => (h1 P' (List.mem_cons_of_mem _ hP')).mono
            (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_refl _))
          (h2.mono (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_left _ hx
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)) (Nat.le_refl _))
      refine (QEFDerives.chain hP hrest).mono (fun _ h => h) ?_
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Multi-premise schema application over `Frege + ∀-red`:** instantiate a closed schema
`P₁ → ⋯ → Pₖ → Q` positionally by the formula list `fs`, deriving each instantiated premise at
cost at most `c`. -/
theorem qfSchema {Φ : PCNF} {avail : List PForm} {Ps : List PForm} {Q : PForm}
    (d : FDeriv [] (PForm.wrapImp Ps Q)) (fs : List PForm) {M c : Nat} (hM : 1 ≤ M)
    (hfs : ∀ f ∈ fs, f.formSize ≤ M ∧ f.maxVarSucc ≤ pcnfVarBound Φ)
    (hprem : ∀ P ∈ Ps, QEFDerives Φ (pcnfVarBound Φ) [] avail (P.subst (listSubst fs)) c) :
    QEFDerives Φ (pcnfVarBound Φ) [] avail (Q.subst (listSubst fs))
      (Ps.length * c + (Ps.length + 1) * (d.treeSize * M)) := by
  have hsz : ∀ v, (listSubst fs v).formSize ≤ M :=
    listSubst_formSize_le hM (fun f hf => (hfs f hf).1)
  have hvar : ∀ v, (listSubst fs v).maxVarSucc ≤ pcnfVarBound Φ + ([] : List PForm).length :=
    listSubst_maxVarSucc_le (fun f hf => (hfs f hf).2)
  have h2 : QEFDerives Φ (pcnfVarBound Φ) [] (Ps.map (PForm.subst (listSubst fs)) ++ avail)
      (Q.subst (listSubst fs)) ((Ps.length + 1) * (d.treeSize * M)) :=
    QEFDerives.schemaApply d (listSubst fs) hM hsz hvar
      (fun P hP => List.mem_append_left _ (List.mem_map_of_mem hP))
  have h := qefDerives_chainList (Ps.map (PForm.subst (listSubst fs)))
    (fun P' hP' => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hP'
      exact hprem P hP) h2
  rwa [List.length_map] at h

/-! ## Section 3: The Five Fixed Propositional Schemas -/

/-- Premises of the single-gate schema: the four clauses of `x₂ = x₀ ⊕ x₁`. -/
def gatePremises : List PForm :=
  [qClauseToPForm [⟨0, true⟩, ⟨1, true⟩, ⟨2, false⟩],
   qClauseToPForm [⟨0, true⟩, ⟨1, false⟩, ⟨2, true⟩],
   qClauseToPForm [⟨0, false⟩, ⟨1, true⟩, ⟨2, true⟩],
   qClauseToPForm [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩]]

/-- Conclusion of the single-gate schema: `x₂ ↔ (x₀ ⊕ x₁)`. -/
def gateConcl : PForm :=
  (PForm.var 2).iff (xorF (PForm.var 0) (PForm.var 1))

/-- Closed Hilbert derivation of the single-gate schema (four XOR clauses give `x₂ ↔ x₀ ⊕ x₁`). -/
@[irreducible] def gateSchema : FDeriv [] (PForm.wrapImp gatePremises gateConcl) :=
  tautSchema _ (fun ρ => by
    simp only [gatePremises, gateConcl, PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval,
      eval_qClauseToPForm, PForm.eval_iff, eval_xorF, QClause.eval, QLit.eval, List.any_cons,
      List.any_nil, Bool.or_false]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> rfl)

/-- Closed Hilbert derivation of the empty-interval schema `x₀ ↔ (x₀ ⊕ ⊥)`. -/
@[irreducible] def zeroSchema : FDeriv [] ((PForm.var 0).iff (xorF (PForm.var 0) PForm.bot)) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.eval_iff, eval_xorF, PForm.eval]
    cases ρ 0 <;> rfl)

/-- First premise of the interval-merge schema: `x₁ ↔ (x₀ ⊕ x₃)`. -/
def combP1 : PForm :=
  (PForm.var 1).iff (xorF (PForm.var 0) (PForm.var 3))

/-- Second premise of the interval-merge schema: `x₂ ↔ (x₁ ⊕ x₄)`. -/
def combP2 : PForm :=
  (PForm.var 2).iff (xorF (PForm.var 1) (PForm.var 4))

/-- Conclusion of the interval-merge schema: `x₂ ↔ (x₀ ⊕ (x₃ ⊕ x₄))`. -/
def combQ : PForm :=
  (PForm.var 2).iff (xorF (PForm.var 0) (xorF (PForm.var 3) (PForm.var 4)))

/-- Closed Hilbert derivation of the interval-merge schema. -/
@[irreducible] def combSchema : FDeriv [] (combP1.imp (combP2.imp combQ)) :=
  tautSchema _ (fun ρ => by
    simp only [combP1, combP2, combQ, PForm.eval, PForm.eval_iff, eval_xorF]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> cases ρ 4 <;> rfl)

/-- Premises of the closing schema: `x₂ ↔ (x₁ ⊕ x₄)`, the two clauses of `x₁ = x₀`, and the two
clauses of `x₂ = ¬x₃`. -/
def finalPremises : List PForm :=
  [(PForm.var 2).iff (xorF (PForm.var 1) (PForm.var 4)),
   qClauseToPForm [⟨0, false⟩, ⟨1, true⟩],
   qClauseToPForm [⟨0, true⟩, ⟨1, false⟩],
   qClauseToPForm [⟨3, true⟩, ⟨2, true⟩],
   qClauseToPForm [⟨3, false⟩, ⟨2, false⟩]]

/-- Conclusion of the closing schema: `x₃ ↔ ¬(x₀ ⊕ x₄)`. -/
def finalConcl : PForm :=
  (PForm.var 3).iff (xorF (PForm.var 0) (PForm.var 4)).neg

/-- Closed Hilbert derivation of the closing schema. -/
@[irreducible] def finalSchema : FDeriv [] (PForm.wrapImp finalPremises finalConcl) :=
  tautSchema _ (fun ρ => by
    simp only [finalPremises, finalConcl, PForm.wrapImp_cons, PForm.wrapImp_nil, PForm.eval,
      eval_qClauseToPForm, PForm.eval_iff, PForm.eval_neg, eval_xorF, QClause.eval, QLit.eval,
      List.any_cons, List.any_nil, Bool.or_false]
    cases ρ 0 <;> cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> cases ρ 4 <;> rfl)

/-- Closed Hilbert derivation of the contradiction schema `(⊥ ↔ ¬x₀) → (⊤ ↔ ¬x₀) → ⊥`. -/
@[irreducible] def botSchema : FDeriv []
    ((PForm.bot.iff (PForm.var 0).neg).imp ((PForm.top.iff (PForm.var 0).neg).imp PForm.bot)) :=
  tautSchema _ (fun ρ => by
    simp only [PForm.eval, PForm.eval_iff, PForm.eval_neg, PForm.eval_top]
    cases ρ 0 <;> rfl)

/-- Sum of five schema tree sizes plus `2`, as a function of the individual sizes. -/
def schemaSizeSum (g z c f b : Nat) : Nat :=
  g + z + c + f + b + 2

/-- Every summand of `schemaSizeSum` is bounded by the sum, which is itself at least `2`. -/
theorem schemaSizeSum_bounds (g z c f b : Nat) :
    g ≤ schemaSizeSum g z c f b ∧ z ≤ schemaSizeSum g z c f b ∧ c ≤ schemaSizeSum g z c f b ∧
    f ≤ schemaSizeSum g z c f b ∧ b ≤ schemaSizeSum g z c f b ∧ 2 ≤ schemaSizeSum g z c f b := by
  unfold schemaSizeSum; omega

/-- Uniform bound on the Hilbert tree sizes of the five fixed propositional schemas (plus `2`).
It is irreducible and is related to the individual tree sizes only through
`qparitySchemaConst_bounds` (an instance of the generic `schemaSizeSum_bounds`), so that neither
the elaborator nor the kernel ever evaluates the underlying Kalmar completeness derivations. -/
@[irreducible] def qparitySchemaConst : Nat :=
  schemaSizeSum gateSchema.treeSize zeroSchema.treeSize combSchema.treeSize finalSchema.treeSize
    botSchema.treeSize

/-- Unfolding equation of `qparitySchemaConst`. -/
theorem qparitySchemaConst_eq :
    qparitySchemaConst =
      schemaSizeSum gateSchema.treeSize zeroSchema.treeSize combSchema.treeSize
        finalSchema.treeSize botSchema.treeSize := by
  unfold qparitySchemaConst; rfl

/-- Each of the five fixed schemas has tree size at most `qparitySchemaConst`, and
`2 ≤ qparitySchemaConst`. -/
theorem qparitySchemaConst_bounds :
    gateSchema.treeSize ≤ qparitySchemaConst ∧ zeroSchema.treeSize ≤ qparitySchemaConst ∧
    combSchema.treeSize ≤ qparitySchemaConst ∧ finalSchema.treeSize ≤ qparitySchemaConst ∧
    botSchema.treeSize ≤ qparitySchemaConst ∧ 2 ≤ qparitySchemaConst := by
  rw [qparitySchemaConst_eq]
  exact schemaSizeSum_bounds _ _ _ _ _

/-! ## Section 4: Prefix & Matrix Facts for `qparityPCNF n` -/

/-- The variable `z = n` of `qparityPCNF n` is universally quantified. -/
theorem qparity_quantOf_z (n : Nat) : quantOf (qparityPCNF n).qprefix n = some .univ := by
  have hnin : n ∉ prefixVars (embedExistentialPrefix n) := by
    rw [prefixVars_embedExistentialPrefix]; intro hm; exact Nat.lt_irrefl n (List.mem_range.mp hm)
  change quantOf (qparityPrefix n) n = some .univ
  dsimp only [qparityPrefix]
  rw [quantOf_append_right hnin]
  simp only [quantOf, ↓reduceIte]

/-- The universal variable `z = n` of `qparityPCNF n` sits at quantifier level `n`. -/
theorem qparity_levelOf_z (n : Nat) : levelOf (qparityPCNF n).qprefix n = n := by
  have hnin : n ∉ prefixVars (embedExistentialPrefix n) := by
    rw [prefixVars_embedExistentialPrefix]; intro hm; exact Nat.lt_irrefl n (List.mem_range.mp hm)
  change levelOf (qparityPrefix n) n = n
  dsimp only [qparityPrefix]
  rw [levelOf_append_right hnin]
  simp only [embedExistentialPrefix, List.length_map, List.length_range, levelOf, ↓reduceIte,
    Nat.add_zero]

/-- Every input variable `v < n` of `qparityPCNF n` sits strictly left of `z`. -/
theorem qparity_levelOf_x_lt {n v : Nat} (hv : v < n) : levelOf (qparityPCNF n).qprefix v < n := by
  have hin : v ∈ prefixVars (embedExistentialPrefix n) := by
    rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hv
  change levelOf (qparityPrefix n) v < n
  dsimp only [qparityPrefix]
  rw [levelOf_append_left hin]
  have hlt_emb : ∀ k (w : Nat), w < k → levelOf (embedExistentialPrefix k) w < k := by
    intro k; induction k with
    | zero => intro _ h; exact False.elim (Nat.not_lt_zero _ h)
    | succ j ihj =>
        intro w hw
        have hexp : embedExistentialPrefix (j + 1) =
            embedExistentialPrefix j ++ [(.exist, j)] := by
          simp only [embedExistentialPrefix, List.range_succ, List.map_append, List.map_singleton]
        rw [hexp]
        by_cases hwj : w < j
        · have hm : w ∈ prefixVars (embedExistentialPrefix j) := by
            rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hwj
          rw [levelOf_append_left hm]; have := ihj w hwj; omega
        · have hweq : w = j := by omega
          subst hweq
          have hnin' : w ∉ prefixVars (embedExistentialPrefix w) := by
            rw [prefixVars_embedExistentialPrefix]; intro hm
            exact Nat.lt_irrefl w (List.mem_range.mp hm)
          rw [levelOf_append_right hnin']
          simp only [embedExistentialPrefix, List.length_map, List.length_range, levelOf,
            ↓reduceIte, Nat.add_zero]; omega
  exact hlt_emb n v hv

/-- Every clause of the `k`-th XOR gate (`k + 1 < n`) belongs to the matrix of `qparityPCNF n`. -/
theorem xorGate_clause_mem_matrix {n k : Nat} (hk : k + 1 < n) {c : QClause}
    (hc : c ∈ xorGateClauses (n + 1 + k) (k + 1) (n + 1 + k + 1)) :
    c ∈ (qparityPCNF n).matrix := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  change c ∈ qparityMatrix n
  simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
  apply List.mem_append_left
  simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), hc⟩)

/-- Both clauses of the base equality `t₀ = x₀` belong to the matrix of `qparityPCNF n`. -/
theorem eqGate_clause_mem_matrix {n : Nat} (hn : 1 ≤ n) {c : QClause}
    (hc : c ∈ eqGateClauses 0 (n + 1)) : c ∈ (qparityPCNF n).matrix := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  change c ∈ qparityMatrix n
  simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_left _ (by
    simp only [xorChainClauses, hn0, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_left _ hc)

/-- Both clauses of the output disequality `t_{n-1} ≠ z` belong to the matrix of `qparityPCNF n`. -/
theorem neqGate_clause_mem_matrix {n : Nat} (hn : 1 ≤ n) {c : QClause}
    (hc : c ∈ neqGateClauses n (n + 1 + (n - 1))) : c ∈ (qparityPCNF n).matrix := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  change c ∈ qparityMatrix n
  simp only [qparityMatrix, hn0, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_append_right _ hc

/-- All `2 * n + 1` variables of `qparityPCNF n` lie below its variable bound. -/
theorem qparity_varBound_ge {n : Nat} (hn : 1 ≤ n) :
    2 * n + 1 ≤ pcnfVarBound (qparityPCNF n) := by
  have hc : [⟨n, true⟩, ⟨n + 1 + (n - 1), true⟩] ∈ (qparityPCNF n).matrix :=
    neqGate_clause_mem_matrix hn (by simp [neqGateClauses])
  have h := lt_pcnfVarBound_of_mem_matrix hc (l := ⟨n + 1 + (n - 1), true⟩)
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have hv : (⟨n + 1 + (n - 1), true⟩ : QLit).var = n + 1 + (n - 1) := rfl
  omega

/-! ## Section 5: Interval Lemmas `t_{k+len} ↔ (t_k ⊕ ⨁ x_{k+1..k+len})` in `Frege + ∀-red` -/

/-- Interval invariant of `qparityPCNF n`: the prefix-parity variable `t_{k+len}` equals `t_k`
XORed with the balanced XOR of the inputs `x_{k+1}, …, x_{k+len}`. -/
def intervalForm (n k len : Nat) : PForm :=
  (PForm.var (n + 1 + (k + len))).iff (xorF (PForm.var (n + 1 + k)) (balXor (k + 1) len))

private theorem clause3_subst (a b c : Nat) (s0 s1 s2 : Bool) :
    (qClauseToPForm [⟨0, s0⟩, ⟨1, s1⟩, ⟨2, s2⟩]).subst
        (listSubst [PForm.var a, PForm.var b, PForm.var c]) =
      qClauseToPForm [⟨a, s0⟩, ⟨b, s1⟩, ⟨c, s2⟩] := by
  cases s0 <;> cases s1 <;> cases s2 <;> rfl

private theorem gate_clause_derives {n k : Nat} (hk : k + 1 < n) (s0 s1 s2 : Bool)
    (hc : [⟨n + 1 + k, s0⟩, ⟨k + 1, s1⟩, ⟨n + 1 + k + 1, s2⟩] ∈
      xorGateClauses (n + 1 + k) (k + 1) (n + 1 + k + 1)) :
    QEFDerives (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) [] []
      ((qClauseToPForm [⟨0, s0⟩, ⟨1, s1⟩, ⟨2, s2⟩]).subst
        (listSubst [PForm.var (n + 1 + k), PForm.var (k + 1), PForm.var (n + 1 + k + 1)])) 19 := by
  rw [clause3_subst]
  exact (qf_of_clause (xorGate_clause_mem_matrix hk hc)).mono (fun _ h => h) (by simp)

/-- **Single-gate interval lemma:** `t_{k+1} ↔ (t_k ⊕ x_{k+1})` follows from the four clauses of
the `k`-th XOR gate by one constant-size schema instance. -/
theorem interval_one_derives {n k : Nat} (hk : k + 1 < n) :
    QEFDerives (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) [] []
      (intervalForm n k 1) (qparitySchemaConst * 54) := by
  have hB := qparity_varBound_ge (n := n) (by omega)
  have h := qfSchema (Φ := qparityPCNF n) (avail := []) gateSchema
    [PForm.var (n + 1 + k), PForm.var (k + 1), PForm.var (n + 1 + k + 1)] (M := 1) (c := 19)
    (Nat.le_refl 1)
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact ⟨Nat.le_refl 1, by simp only [PForm.maxVarSucc]; omega⟩
      · exact ⟨Nat.le_refl 1, by simp only [PForm.maxVarSucc]; omega⟩
      · exact ⟨Nat.le_refl 1, by simp only [PForm.maxVarSucc]; omega⟩)
    (fun P hP => by
      simp only [gatePremises, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · exact gate_clause_derives hk true true false (by simp [xorGateClauses])
      · exact gate_clause_derives hk true false true (by simp [xorGateClauses])
      · exact gate_clause_derives hk false true true (by simp [xorGateClauses])
      · exact gate_clause_derives hk false false false (by simp [xorGateClauses]))
  have hlen : gatePremises.length = 4 := rfl
  rw [hlen] at h
  unfold intervalForm
  rw [balXor_one]
  refine QEFDerives.mono h (fun _ h => h) ?_
  obtain ⟨hTg, -, -, -, -, hK2⟩ := qparitySchemaConst_bounds
  omega

/-- **Balanced interval lemma:** for every nonempty interval `(k, k + len]` with `k + len < n`,
`Frege + ∀-red` derives `t_{k+len} ↔ (t_k ⊕ balXor (k + 1) len)` from the matrix of
`qparityPCNF n` at quadratic cost `qparitySchemaConst * (54 * len²)`, merging the two balanced
halves by one constant-size schema instance on formulas of size `O(len²)`. -/
theorem interval_derives {n : Nat} : ∀ (len k : Nat), 1 ≤ len → k + len < n →
    QEFDerives (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) [] []
      (intervalForm n k len) (qparitySchemaConst * (54 * (len * len))) := by
  intro len
  induction len using Nat.strongRecOn with
  | _ len ih =>
    intro k hlen hkn
    rcases Nat.lt_or_ge len 2 with hlt | h2
    · obtain rfl : len = 1 := by omega
      exact (interval_one_derives hkn).mono (fun _ h => h) (by omega)
    · obtain ⟨a, b, ea, eb, ha1, hab, hba, hsum⟩ := bal_split_arith h2
      obtain ⟨-, hbb, haa, hpos⟩ := bal_sq_arith ha1 hab hba
      have hB := qparity_varBound_ge (n := n) (by omega)
      have ih1 := ih a (by omega) k ha1 (by omega)
      have ih2 := ih b (by omega) (k + a) (by omega) (by omega)
      have e1 : k + a + b = k + len := by omega
      have e2 : k + a + 1 = k + 1 + a := by omega
      unfold intervalForm at ih1 ih2 ⊢
      rw [e1, e2] at ih2
      rw [balXor_split (k + 1) h2, eb, ea]
      have hSa := formSize_balXor_add_le a (k + 1) ha1
      have hSb := formSize_balXor_add_le b (k + 1 + a) (by omega)
      have hVa := maxVarSucc_balXor_le (k + 1) a
      have hVb := maxVarSucc_balXor_le (k + 1 + a) b
      have hM : 1 ≤ 18 * (b * b) := by omega
      have hfs : ∀ f ∈ [PForm.var (n + 1 + k), PForm.var (n + 1 + (k + a)),
          PForm.var (n + 1 + (k + len)), balXor (k + 1) a, balXor (k + 1 + a) b],
          f.formSize ≤ 18 * (b * b) ∧ f.maxVarSucc ≤ pcnfVarBound (qparityPCNF n) := by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hM, by simp only [PForm.maxVarSucc]; omega⟩
        · exact ⟨hM, by simp only [PForm.maxVarSucc]; omega⟩
        · exact ⟨hM, by simp only [PForm.maxVarSucc]; omega⟩
        · exact ⟨by omega, by omega⟩
        · exact ⟨by omega, by omega⟩
      have hstep := QEFDerives.schema2 (Φ := qparityPCNF n)
        (base := pcnfVarBound (qparityPCNF n)) (defs := []) (avail := []) combSchema
        (listSubst [PForm.var (n + 1 + k), PForm.var (n + 1 + (k + a)),
          PForm.var (n + 1 + (k + len)), balXor (k + 1) a, balXor (k + 1 + a) b])
        hM (listSubst_formSize_le hM (fun f hf => (hfs f hf).1))
        (listSubst_maxVarSucc_le (fun f hf => (hfs f hf).2)) ih1 ih2
      refine QEFDerives.mono hstep (fun _ h => h) ?_
      have hc := schema_cost_le (m := 3) qparitySchemaConst_bounds.2.2.1
        (Nat.le_refl (3 * (18 * (b * b))))
      rw [hsum, sq_add]
      refine Nat.le_trans (m := qparitySchemaConst * (54 * (a * a)) +
        qparitySchemaConst * (54 * (b * b)) + qparitySchemaConst * (3 * (18 * (b * b))))
        (by omega) ?_
      rw [mul_add3]
      exact Nat.mul_le_mul_left _ (by omega)

/-- Interval lemma for arbitrary (possibly empty) intervals, at cost
`qparitySchemaConst * (54 * len² + 1)`. -/
theorem interval_derives_all {n : Nat} (k len : Nat) (hkn : k + len < n) :
    QEFDerives (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) [] []
      (intervalForm n k len) (qparitySchemaConst * (54 * (len * len) + 1)) := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · have hB := qparity_varBound_ge (n := n) (by omega)
    have h := QEFDerives.of_schema (Φ := qparityPCNF n) (base := pcnfVarBound (qparityPCNF n))
      (defs := []) (avail := []) zeroSchema (listSubst [PForm.var (n + 1 + k)]) (Nat.le_refl 1)
      (listSubst_formSize_le (Nat.le_refl 1) (fun f hf => by
        obtain rfl := List.mem_singleton.mp hf
        exact Nat.le_refl 1))
      (listSubst_maxVarSucc_le (fun f hf => by
        obtain rfl := List.mem_singleton.mp hf
        simp only [PForm.maxVarSucc, List.length_nil, Nat.add_zero]
        omega))
    unfold intervalForm
    rw [balXor_zero]
    refine QEFDerives.mono h (fun _ h => h) ?_
    obtain ⟨-, hTz, -, -, -, hK2⟩ := qparitySchemaConst_bounds
    omega
  · exact (interval_derives len k hpos hkn).mono (fun _ h => h)
      (Nat.mul_le_mul_left _ (by omega))

/-! ## Section 6: The Quadratic-Size `Frege + ∀-red` Refutation of `qparityPCNF n` -/

private theorem pformSubstBool_line {n : Nat} (hn : 1 ≤ n) (b : Bool) {R : PForm}
    (hR : R.occursIn n = false) :
    pformSubstBool n b ((PForm.var n).iff (xorF (PForm.var 0) R).neg) =
      (if b then PForm.top else PForm.bot).iff (xorF (PForm.var 0) R).neg := by
  have hR' := PForm.subst_single_unused (v := n) (if b then PForm.top else PForm.bot) hR
  have h0 : (0 : Nat) ≠ n := by omega
  simp only [pformSubstBool, xorF, PForm.iff, PForm.and, PForm.neg, PForm.subst, hR', h0,
    ↓reduceIte]

/-- **Core derivation:** for `1 ≤ n`, `Frege + ∀-red` derives `⊥` from `qparityPCNF n` at cost
`qparitySchemaConst * (342 * (n - 1)² + 123)`:
1. the balanced interval lemma gives `t_{n-1} ↔ (t_0 ⊕ balXor 1 (n - 1))`;
2. one closing schema instance yields the `t`-free line `z ↔ ¬(x_0 ⊕ balXor 1 (n - 1))`;
3. two `∀-red` steps on `z` give `⊥ ↔ ¬P` and `⊤ ↔ ¬P`, which are jointly contradictory. -/
theorem qparity_derives_bot {n : Nat} (hn : 1 ≤ n) :
    QEFDerives (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) [] [] PForm.bot
      (qparitySchemaConst * (342 * ((n - 1) * (n - 1)) + 123)) := by
  have hB := qparity_varBound_ge hn
  obtain ⟨-, -, -, hTf, hTb, hK2⟩ := qparitySchemaConst_bounds
  -- Step 1: the interval lemma on `(0, n - 1]`.
  have hI := interval_derives_all (n := n) 0 (n - 1) (by omega)
  unfold intervalForm at hI
  simp only [Nat.zero_add, Nat.add_zero] at hI
  have hRsz := formSize_balXor_le 1 (n - 1)
  have hRvar := maxVarSucc_balXor_le 1 (n - 1)
  have hM1 : 1 ≤ 18 * ((n - 1) * (n - 1)) + 1 := Nat.le_add_left 1 _
  -- Step 2: the closing schema produces the `t`-free line over `x` and `z`.
  have hL := qfSchema (Φ := qparityPCNF n)
    (avail := [(PForm.var (n + 1 + (n - 1))).iff
      (xorF (PForm.var (n + 1)) (balXor 1 (n - 1)))]) finalSchema
    [PForm.var 0, PForm.var (n + 1), PForm.var (n + 1 + (n - 1)), PForm.var n,
      balXor 1 (n - 1)] (M := 18 * ((n - 1) * (n - 1)) + 1) (c := 13) hM1
    (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hM1, by simp only [PForm.maxVarSucc]; omega⟩
      · exact ⟨hM1, by simp only [PForm.maxVarSucc]; omega⟩
      · exact ⟨hM1, by simp only [PForm.maxVarSucc]; omega⟩
      · exact ⟨hM1, by simp only [PForm.maxVarSucc]; omega⟩
      · exact ⟨hRsz, by omega⟩)
    (fun P hP => by
      simp only [finalPremises, List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl
      · exact (QEFDerives.of_avail List.mem_cons_self).mono (fun _ h => h) (Nat.zero_le _)
      · exact (qf_of_clause (c := [⟨0, false⟩, ⟨n + 1, true⟩])
          (eqGate_clause_mem_matrix hn (by simp [eqGateClauses]))).mono (fun _ h => h) (by simp)
      · exact (qf_of_clause (c := [⟨0, true⟩, ⟨n + 1, false⟩])
          (eqGate_clause_mem_matrix hn (by simp [eqGateClauses]))).mono (fun _ h => h) (by simp)
      · exact (qf_of_clause (c := [⟨n, true⟩, ⟨n + 1 + (n - 1), true⟩])
          (neqGate_clause_mem_matrix hn (by simp [neqGateClauses]))).mono (fun _ h => h) (by simp)
      · exact (qf_of_clause (c := [⟨n, false⟩, ⟨n + 1 + (n - 1), false⟩])
          (neqGate_clause_mem_matrix hn (by simp [neqGateClauses]))).mono (fun _ h => h)
          (by simp))
  have hlen : finalPremises.length = 5 := rfl
  rw [hlen] at hL
  -- Step 3: two `∀-red` steps on `z = n`.
  have hRn : (balXor 1 (n - 1)).occursIn n = false := by
    cases hocc : (balXor 1 (n - 1)).occursIn n with
    | false => rfl
    | true => have := occursIn_balXor _ _ _ hocc; omega
  have hall : pformVarsAllowed n
      (extDepLevel (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) [])
      (levelOf (qparityPCNF n).qprefix n)
      ((PForm.var n).iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg) = true := by
    rw [pformVarsAllowed_iff]
    intro v hv
    rw [occursIn_iff, occursIn_neg, occursIn_xorF, Bool.or_eq_true, Bool.or_eq_true] at hv
    have hvn : v = n ∨ v < n := by
      rcases hv with hv | hv | hv
      · exact Or.inl (of_decide_eq_true hv)
      · have hv0 : v = 0 := of_decide_eq_true hv
        exact Or.inr (by omega)
      · have := occursIn_balXor _ _ _ hv
        exact Or.inr (by omega)
    rcases hvn with hvn | hlt
    · exact Or.inl hvn
    · right
      rw [extDepLevel_lt_base _ _ _ (by omega), qparity_levelOf_z]
      have := qparity_levelOf_x_lt hlt
      omega
  have hLav : QEFDerives (qparityPCNF n) (pcnfVarBound (qparityPCNF n)) []
      [(PForm.var n).iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg]
      ((PForm.var n).iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg) 0 :=
    QEFDerives.of_avail List.mem_cons_self
  have h0 := QEFDerives.univRed n false (qparity_quantOf_z n) hall hLav
  have h1 := QEFDerives.univRed n true (qparity_quantOf_z n) hall hLav
  rw [pformSubstBool_line hn false hRn] at h0
  rw [pformSubstBool_line hn true hRn] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  -- Step 4: the contradiction schema.
  have hX_sz : (xorF (PForm.var 0) (balXor 1 (n - 1))).formSize ≤
      2 * (18 * ((n - 1) * (n - 1)) + 1) + 11 := by
    rw [formSize_xorF]
    have hv : (PForm.var 0).formSize = 1 := rfl
    omega
  have hs0 : (PForm.bot.iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg).formSize ≤
      4 * (18 * ((n - 1) * (n - 1)) + 1) + 35 := by
    rw [PForm.formSize_iff, PForm.formSize_neg]
    have hv : PForm.bot.formSize = 1 := rfl
    omega
  have hs1 : (PForm.top.iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg).formSize ≤
      4 * (18 * ((n - 1) * (n - 1)) + 1) + 39 := by
    rw [PForm.formSize_iff, PForm.formSize_neg, PForm.formSize_top]
    omega
  have hbot := QEFDerives.schema2 (Φ := qparityPCNF n)
    (base := pcnfVarBound (qparityPCNF n)) (defs := [])
    (avail := [(PForm.var n).iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg]) botSchema
    (listSubst [xorF (PForm.var 0) (balXor 1 (n - 1))])
    (M := 2 * (18 * ((n - 1) * (n - 1)) + 1) + 11) (by omega)
    (listSubst_formSize_le (by omega) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf
      exact hX_sz))
    (listSubst_maxVarSucc_le (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf
      refine maxVarSucc_xorF_le ?_ ?_
      · simp only [PForm.maxVarSucc, List.length_nil, Nat.add_zero]; omega
      · simp only [List.length_nil, Nat.add_zero]; omega)) h0 h1
  -- Assemble the three phases.
  have hLbot := QEFDerives.chain hL (hbot.mono (fun ψ hψ => by
    obtain rfl := List.mem_singleton.mp hψ
    exact List.mem_cons_self) (Nat.le_refl _))
  have htotal := QEFDerives.chain hI hLbot
  refine QEFDerives.mono htotal (fun _ h => h) ?_
  have c1 := schema_cost_le (m := 6) hTf (Nat.le_refl (6 * (18 * ((n - 1) * (n - 1)) + 1)))
  have c2 := schema_cost_le (m := 3) hTb
    (Nat.le_refl (3 * (2 * (18 * ((n - 1) * (n - 1)) + 1) + 11)))
  have c3 : 2 * (4 * (18 * ((n - 1) * (n - 1)) + 1) + 70) ≤
      qparitySchemaConst * (4 * (18 * ((n - 1) * (n - 1)) + 1) + 70) :=
    Nat.mul_le_mul_right _ hK2
  generalize (PForm.bot.iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg).formSize = s0
    at hs0 ⊢
  generalize (PForm.top.iff (xorF (PForm.var 0) (balXor 1 (n - 1))).neg).formSize = s1
    at hs1 ⊢
  refine Nat.le_trans (m := qparitySchemaConst * (54 * ((n - 1) * (n - 1)) + 1) +
    qparitySchemaConst * (6 * (18 * ((n - 1) * (n - 1)) + 1)) +
    qparitySchemaConst * (3 * (2 * (18 * ((n - 1) * (n - 1)) + 1) + 11)) +
    qparitySchemaConst * (4 * (18 * ((n - 1) * (n - 1)) + 1) + 70)) (by omega) ?_
  rw [mul_add4]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Scaling of a schema constant by the explicit factor `400` of the quadratic upper bound. -/
def scaleFregeConst (c : Nat) : Nat :=
  c * 400

/-- Unfolding equation of `scaleFregeConst` for an arbitrary argument. -/
theorem scaleFregeConst_eq (c : Nat) : scaleFregeConst c = c * 400 := rfl

/-- Explicit constant of the quadratic `Frege + ∀-red` upper bound on `QParity_n`
(`400` times `qparitySchemaConst`, kept irreducible). -/
@[irreducible] def qparityFregeConst : Nat :=
  scaleFregeConst qparitySchemaConst

/-- `qparityFregeConst` equals `qparitySchemaConst * 400`, obtained by instantiating the generic
`scaleFregeConst_eq` rather than by evaluating either constant. -/
theorem qparityFregeConst_eq : qparityFregeConst = qparitySchemaConst * 400 := by
  unfold qparityFregeConst
  exact scaleFregeConst_eq _

/-- **Direct Quadratic-Size `Frege + ∀-red` Refutation of `QParity_n`:**
for every `1 ≤ n`, `qparityPCNF n` has an explicit `QFregeProof` of symbol size at most
`qparityFregeConst * (n + 1) ^ 2`, built from balanced XOR trees of the inputs, `O(n)` interval
merges, and exactly two `∀-red` steps on `z` (no threshold counting and no extension variables). -/
theorem qFrege_qparity_quadratic_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : QFregeProof (qparityPCNF n), π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2 := by
  obtain ⟨π, hπ⟩ := exists_qFregeProof_of_qefDerives_bot (qparity_derives_bot hn)
  refine ⟨π, Nat.le_trans hπ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hK1 : 1 ≤ qparitySchemaConst :=
    Nat.le_trans (by decide) qparitySchemaConst_bounds.2.2.2.2.2
  have hsq := sq_add m 2
  rw [qparityFregeConst_eq, Nat.add_sub_cancel, Nat.pow_two, show m + 1 + 1 = m + 2 from rfl,
    hsq]
  calc qparitySchemaConst * (342 * (m * m) + 123) + 1
      ≤ qparitySchemaConst * (342 * (m * m) + 123) + qparitySchemaConst * 1 := by omega
    _ = qparitySchemaConst * (342 * (m * m) + 123 + 1) := (Nat.mul_add _ _ _).symm
    _ ≤ qparitySchemaConst * (400 * (m * m + 2 * (m * 2) + 2 * 2)) :=
          Nat.mul_le_mul_left _ (by omega)
    _ = qparitySchemaConst * 400 * (m * m + 2 * (m * 2) + 2 * 2) := (Nat.mul_assoc _ _ _).symm

/-- **Quadratic-Size `EF + ∀-red` Refutation of `QParity_n`:** the `Frege + ∀-red` refutation
embeds into `EF + ∀-red` with zero extension definitions and identical size. -/
theorem qEF_qparity_quadratic_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : QEFProof (qparityPCNF n), π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2 := by
  obtain ⟨π, hπ⟩ := qFrege_qparity_quadratic_refutation hn
  exact ⟨π.toQEF, by rw [QFregeProof.toQEF_proofSize]; exact hπ⟩

/-! ## Section 7: Strict Separations `Q-Res, QU-Res, AC⁰-Frege + ∀-red ⊊_p Frege + ∀-red` -/

/-- **Parity-gap arithmetic:** for every switching degree `D` and polynomial `A * (n + 2) ^ k`
there are `n, ℓ ≥ 1` meeting the Håstad–Razborov–Smolensky side condition
`16 * ((2 * ℓ) ^ D + 1) ^ 2 ≤ n + 1` at which the exponential `3 ^ ℓ` strictly exceeds
`4 * (2 * n + 4 * (A * (n + 2) ^ k) + 2)`. -/
theorem exists_parity_gap (D A k : Nat) :
    ∃ n ℓ : Nat, 1 ≤ n ∧ 1 ≤ ℓ ∧ 16 * ((2 * ℓ) ^ D + 1) ^ 2 ≤ n + 1 ∧
      4 * (2 * n + 4 * (A * (n + 2) ^ k) + 2) < 3 ^ ℓ := by
  obtain ⟨ℓ, hℓ2, hℓ⟩ := PNP.BussFregePHP.exp_dominates_poly (2 * D * (k + 1))
    ((8 + 16 * A) * (128 * 2 ^ (2 * D)) ^ (k + 1))
  have hℓ1 : 1 ≤ ℓ := by omega
  have hn1 : 1 ≤ 16 * ((2 * ℓ) ^ D + 1) ^ 2 := by
    have hpos : 1 ≤ ((2 * ℓ) ^ D + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  have hn2 : 16 * ((2 * ℓ) ^ D + 1) ^ 2 + 2 ≤ 128 * 2 ^ (2 * D) * (ℓ + 2) ^ (2 * D) := by
    have h2l : (2 * ℓ) ^ D + 1 ≤ 2 * (2 * (ℓ + 2)) ^ D := by
      have hle : (2 * ℓ) ^ D ≤ (2 * (ℓ + 2)) ^ D := Nat.pow_le_pow_left (by omega) D
      have hpos : 1 ≤ (2 * (ℓ + 2)) ^ D := Nat.pow_pos (by omega)
      omega
    have hsq : ((2 * ℓ) ^ D + 1) ^ 2 ≤ 4 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := by
      calc ((2 * ℓ) ^ D + 1) ^ 2
          ≤ (2 * (2 * (ℓ + 2)) ^ D) ^ 2 := Nat.pow_le_pow_left h2l 2
        _ = 2 ^ 2 * ((2 * (ℓ + 2)) ^ D) ^ 2 := Nat.mul_pow _ _ _
        _ = 4 * (2 * (ℓ + 2)) ^ (2 * D) := by
              rw [show (2 : Nat) ^ 2 = 4 by decide, ← Nat.pow_mul, Nat.mul_comm D 2]
        _ = 4 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := by rw [Nat.mul_pow]
    have hpos : 1 ≤ 2 ^ (2 * D) * (ℓ + 2) ^ (2 * D) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
    have heq : 128 * 2 ^ (2 * D) * (ℓ + 2) ^ (2 * D) =
        128 * (2 ^ (2 * D) * (ℓ + 2) ^ (2 * D)) := Nat.mul_assoc _ _ _
    rw [heq]; omega
  refine ⟨16 * ((2 * ℓ) ^ D + 1) ^ 2, ℓ, hn1, hℓ1, Nat.le_succ _, ?_⟩
  generalize 16 * ((2 * ℓ) ^ D + 1) ^ 2 = n at hn2 ⊢
  have hpow : (n + 2) ^ (k + 1) ≤
      (128 * 2 ^ (2 * D)) ^ (k + 1) * (ℓ + 2) ^ (2 * D * (k + 1)) := by
    have h1 := Nat.pow_le_pow_left hn2 (k + 1)
    rwa [Nat.mul_pow, ← Nat.pow_mul] at h1
  have hlin : 4 * (2 * n + 4 * (A * (n + 2) ^ k) + 2) ≤ (8 + 16 * A) * (n + 2) ^ (k + 1) := by
    have hk1 : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hn_le : n + 2 ≤ (n + 2) ^ (k + 1) := by
      have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have h := Nat.le_mul_of_pos_left (n + 2) hpos
      rwa [← Nat.pow_succ] at h
    have hA : A * (n + 2) ^ k ≤ A * (n + 2) ^ (k + 1) := Nat.mul_le_mul_left A hk1
    have e : (8 + 16 * A) * (n + 2) ^ (k + 1) =
        8 * (n + 2) ^ (k + 1) + 16 * (A * (n + 2) ^ (k + 1)) := by
      rw [Nat.add_mul, Nat.mul_assoc]
    rw [e]; omega
  calc 4 * (2 * n + 4 * (A * (n + 2) ^ k) + 2)
      ≤ (8 + 16 * A) * (n + 2) ^ (k + 1) := hlin
    _ ≤ (8 + 16 * A) * ((128 * 2 ^ (2 * D)) ^ (k + 1) * (ℓ + 2) ^ (2 * D * (k + 1))) :=
          Nat.mul_le_mul_left _ hpow
    _ = (8 + 16 * A) * (128 * 2 ^ (2 * D)) ^ (k + 1) * (ℓ + 2) ^ (2 * D * (k + 1)) :=
          (Nat.mul_assoc _ _ _).symm
    _ < 2 ^ ℓ := hℓ
    _ ≤ 3 ^ ℓ := Nat.pow_le_pow_left (by decide) ℓ

private theorem poly_compose_bound {c₀ s n : Nat} (K : Nat) (hs : s ≤ c₀ * (n + 1) ^ 2) :
    (s + n + 2) ^ K ≤ (c₀ + 1) ^ K * (n + 2) ^ (2 * K) := by
  have h1 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : n + 2 ≤ (n + 2) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (n + 2) (by omega)
  have hbase : s + n + 2 ≤ (c₀ + 1) * (n + 2) ^ 2 := by
    have h3 := Nat.mul_le_mul_left c₀ h1
    rw [Nat.add_mul, Nat.one_mul]; omega
  calc (s + n + 2) ^ K ≤ ((c₀ + 1) * (n + 2) ^ 2) ^ K := Nat.pow_le_pow_left hbase K
    _ = (c₀ + 1) ^ K * ((n + 2) ^ 2) ^ K := Nat.mul_pow _ _ _
    _ = (c₀ + 1) ^ K * (n + 2) ^ (2 * K) := by rw [← Nat.pow_mul]

/-- **Non-Simulation `AC⁰-Frege + ∀-red ≱_p Frege + ∀-red`:** for no fixed depth `d₀` and
polynomial `C * (S + n + 2) ^ K` can depth-`d₀` `AC⁰-Frege + ∀-red` simulate `Frege + ∀-red`
across all `qparityPCNF n`: the quadratic `Frege + ∀-red` refutations would yield
polynomial-size `AC⁰-Frege + ∀-red` refutations, contradicting the exponential lower bound. -/
theorem qac0Frege_cannot_p_simulate_qFrege (d₀ C K : Nat) :
    ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
        ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
          π'.symbolSize ≤ C * (π.proofSize + n + 2) ^ K) := by
  intro hsim
  obtain ⟨n, ℓ, hn, hℓ, hdeg, hgap⟩ :=
    exists_parity_gap (d₀ + 3) (C * (qparityFregeConst + 1) ^ K) (2 * K)
  obtain ⟨π, hπ⟩ := qFrege_qparity_quadratic_refutation hn
  obtain ⟨π', hπ'⟩ := hsim n hn π
  have hpoly : π'.symbolSize ≤ C * (qparityFregeConst + 1) ^ K * (n + 2) ^ (2 * K) :=
    calc π'.symbolSize ≤ C * (π.proofSize + n + 2) ^ K := hπ'
      _ ≤ C * ((qparityFregeConst + 1) ^ K * (n + 2) ^ (2 * K)) :=
          Nat.mul_le_mul_left C (poly_compose_bound K hπ)
      _ = C * (qparityFregeConst + 1) ^ K * (n + 2) ^ (2 * K) := (Nat.mul_assoc _ _ _).symm
  have hlb := PNP.QBFFregeParitySeparation.qac0Frege_qparity_exp_lower_bound hn hℓ hdeg π'
  omega

/-- **Non-Simulation `QU-Res ≱_p Frege + ∀-red`:** no polynomial `C * (S + n + 2) ^ K` lets
`QU-Res` simulate `Frege + ∀-red` across all `qparityPCNF n`. -/
theorem quRes_cannot_p_simulate_qFrege (C K : Nat) :
    ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
        ∃ π' : QUResProof (qparityPCNF n), π'.size ≤ C * (π.proofSize + n + 2) ^ K) := by
  intro hsim
  obtain ⟨n, ℓ, hn, hℓ, hdeg, hgap⟩ :=
    exists_parity_gap 3 (C * (qparityFregeConst + 1) ^ K) (2 * K)
  obtain ⟨π, hπ⟩ := qFrege_qparity_quadratic_refutation hn
  obtain ⟨π', hπ'⟩ := hsim n hn π
  have hpoly : π'.size ≤ C * (qparityFregeConst + 1) ^ K * (n + 2) ^ (2 * K) :=
    calc π'.size ≤ C * (π.proofSize + n + 2) ^ K := hπ'
      _ ≤ C * ((qparityFregeConst + 1) ^ K * (n + 2) ^ (2 * K)) :=
          Nat.mul_le_mul_left C (poly_compose_bound K hπ)
      _ = C * (qparityFregeConst + 1) ^ K * (n + 2) ^ (2 * K) := (Nat.mul_assoc _ _ _).symm
  have hlb := PNP.QBFExpansionAndLDQResBounds.qures_qparity_exp_lower_bound hn hℓ hdeg π'
  omega

/-- **Non-Simulation `Q-Res ≱_p Frege + ∀-red`:** no polynomial `C * (S + n + 2) ^ K` lets
`Q-Res` simulate `Frege + ∀-red` across all `qparityPCNF n`. -/
theorem qRes_cannot_p_simulate_qFrege (C K : Nat) :
    ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
        ∃ π' : QResProof (qparityPCNF n), π'.size ≤ C * (π.proofSize + n + 2) ^ K) := by
  intro hsim
  exact quRes_cannot_p_simulate_qFrege C K (fun n hn π => by
    obtain ⟨π', hπ'⟩ := hsim n hn π
    exact ⟨π'.toQURes, hπ'⟩)

/-- **Polynomial Simulation `AC⁰-Frege + ∀-red ≤_p Frege + ∀-red`:** every depth-`d`
`AC⁰-Frege + ∀-red` refutation of symbol size `S` compiles into a `Frege + ∀-red` refutation of
size at most `2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (S + 4) ^ (48 * d + 73)`. -/
theorem qAC0Frege_p_simulates_in_qFrege {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ) :
    ∃ π' : QFregeProof Φ,
      π'.proofSize ≤
        2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73) := by
  obtain ⟨πA, hA⟩ := PNP.QBFFregeParitySeparation.qAC0Frege_p_simulates_in_qTC0Frege π
  obtain ⟨πF, hF⟩ := PNP.QBFFregeHierarchySim.qTC0Frege_p_simulates_in_qFrege πA
  rw [hA] at hF
  exact ⟨πF, hF⟩

/-- Explicit polynomial size bound for simulating in `Frege + ∀-red` a `Q-Res` / `QU-Res`
refutation with `S` steps and maximal clause length `W` over a prefix of length `L`. -/
def resToFregeBound (S L W : Nat) : Nat :=
  2 ^ 205 * schemaMaxTree * 8192 ^ 6 * (S * (6 * L + 8 * W + 21) * (4 * W + 6) + 6) ^ 121

/-- **Polynomial Simulation `QU-Res ≤_p Frege + ∀-red`:** composes the depth-`1`
`AC⁰-Frege + ∀-red` simulation of `QU-Res` with `AC⁰-Frege + ∀-red ≤_p Frege + ∀-red`. -/
theorem quRes_p_simulates_in_qFrege {Φ : PCNF} (π : QUResProof Φ) :
    ∃ π' : QFregeProof Φ,
      π'.proofSize ≤ resToFregeBound π.size Φ.qprefix.length
        (PNP.QBFFregeParitySeparation.qbfResMaxClauseLen π.steps) := by
  obtain ⟨πA, hA⟩ := PNP.QBFFregeParitySeparation.qures_p_simulates_in_qAC0Frege π
  obtain ⟨πF, hF⟩ := qAC0Frege_p_simulates_in_qFrege πA
  have hF' : πF.proofSize ≤
      2 ^ 205 * schemaMaxTree * 8192 ^ 6 * (πA.symbolSize + 4) ^ 121 := hF
  refine ⟨πF, Nat.le_trans hF' ?_⟩
  unfold resToFregeBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 121)

/-- **Polynomial Simulation `Q-Res ≤_p Frege + ∀-red`** (through `Q-Res ≤_p QU-Res`). -/
theorem qRes_p_simulates_in_qFrege {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : QFregeProof Φ,
      π'.proofSize ≤ resToFregeBound π.size Φ.qprefix.length
        (PNP.QBFFregeParitySeparation.qbfResMaxClauseLen π.steps) :=
  quRes_p_simulates_in_qFrege π.toQURes

/-- **Strict Separations on `QParity_n` (`Q-Res, QU-Res, AC⁰-Frege + ∀-red ⊊_p Frege + ∀-red`):**
1. `Q-Res`, `QU-Res`, and depth-`d` `AC⁰-Frege + ∀-red` are polynomially simulated by
   `Frege + ∀-red`;
2. `qparityPCNF n` has `Frege + ∀-red` and `EF + ∀-red` refutations of quadratic size
   `qparityFregeConst * (n + 1) ^ 2`;
3. none of `AC⁰-Frege + ∀-red` (at any fixed depth), `QU-Res`, or `Q-Res` polynomially simulates
   `Frege + ∀-red` on the family `qparityPCNF n`. -/
theorem qFrege_strictly_p_dominates_qAC0Frege_and_resolution :
    (∀ {Φ : PCNF} (π : QResProof Φ),
      ∃ π' : QFregeProof Φ,
        π'.proofSize ≤ resToFregeBound π.size Φ.qprefix.length
          (PNP.QBFFregeParitySeparation.qbfResMaxClauseLen π.steps)) ∧
    (∀ {Φ : PCNF} (π : QUResProof Φ),
      ∃ π' : QFregeProof Φ,
        π'.proofSize ≤ resToFregeBound π.size Φ.qprefix.length
          (PNP.QBFFregeParitySeparation.qbfResMaxClauseLen π.steps)) ∧
    (∀ {d : Nat} {Φ : PCNF} (π : QAC0FregeProof d Φ),
      ∃ π' : QFregeProof Φ,
        π'.proofSize ≤
          2 ^ 205 * schemaMaxTree * 8192 ^ (6 * d) * (π.symbolSize + 4) ^ (48 * d + 73)) ∧
    (∀ n, 1 ≤ n →
      ∃ π : QFregeProof (qparityPCNF n), π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2) ∧
    (∀ n, 1 ≤ n →
      ∃ π : QEFProof (qparityPCNF n), π.proofSize ≤ qparityFregeConst * (n + 1) ^ 2) ∧
    (∀ d₀ C K : Nat,
      ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
          ∃ π' : QAC0FregeProof d₀ (qparityPCNF n),
            π'.symbolSize ≤ C * (π.proofSize + n + 2) ^ K)) ∧
    (∀ C K : Nat,
      ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
          ∃ π' : QUResProof (qparityPCNF n), π'.size ≤ C * (π.proofSize + n + 2) ^ K)) ∧
    (∀ C K : Nat,
      ¬ (∀ n, 1 ≤ n → ∀ π : QFregeProof (qparityPCNF n),
          ∃ π' : QResProof (qparityPCNF n), π'.size ≤ C * (π.proofSize + n + 2) ^ K)) :=
  ⟨fun π => qRes_p_simulates_in_qFrege π,
   fun π => quRes_p_simulates_in_qFrege π,
   fun π => qAC0Frege_p_simulates_in_qFrege π,
   fun _ hn => qFrege_qparity_quadratic_refutation hn,
   fun _ hn => qEF_qparity_quadratic_refutation hn,
   qac0Frege_cannot_p_simulate_qFrege,
   quRes_cannot_p_simulate_qFrege,
   qRes_cannot_p_simulate_qFrege⟩

end PNP.QParityFregeForallRedUpperBound
