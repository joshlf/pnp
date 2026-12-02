/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HrubesPudlakRandomCNFCPLB

/-!
# Random `Θ(log n)`-CNFs: Falsified-Clause Covers, `UnsatCert`, `CSP-SAT`, & Counting

This module sets up the combinatorial side of the Fleming–Pankratov–Pitassi–Robere (FPPR)
Cutting Planes lower bound for random `Θ(log n)`-CNFs (*J. ACM* **69**(3), Article 19, 2022,
`doi:10.1145/3486680`; *FOCS* 2017, `doi:10.1109/focs.2017.19`). FPPR reduce Cutting Planes
refutations of a CNF `F` to monotone real circuits solving a *monotone* problem attached to the
clause hypergraph of `F`. This module states that monotone problem in two equivalent forms and
proves the exact finite counting facts about the random `k`-CNF distribution.

1. **Falsified-Clause Covers (`Section 1`):** `falsifiedClauses cnf α` is the set of clause
   indices falsified by `α`; `fppr_unsat_iff_falsified_nonempty` proves that `cnf` is
   unsatisfiable iff this set is nonempty for every assignment.
2. **Split `UnsatCert` & Monotone-Witness Duality (`Section 2`):** for a CNF over
   `n₀ + n₁` variables, every clause splits as `C = C⁰ ∨ C¹`. With
   `xFalsified cnf α₀` (clauses whose `X₀`-half is falsified by `α₀`) and `yFalsified cnf α₁`,
   - `falsifiedClauses_joinAssign` proves `falsified(α₀, α₁) = xFalsified α₀ ∩ yFalsified α₁`;
   - `fppr_unsat_iff_split_intersect` proves `cnf` is unsatisfiable iff every such pair of
     half-falsified sets intersects;
   - `fppr_unsat_iff_monotone_sep` proves `cnf` is unsatisfiable iff some *monotone* Boolean
     function on clause-indicator vectors accepts every `certVec1 cnf α₁` and rejects every
     `certVec0 cnf α₀` (the Boolean shadow of the Hrubeš–Pudlák real `UnsatCert`), with the
     explicit witness `canonicalUnsatCert`.
3. **Monotone `CSP-SAT` on the Clause Hypergraph (`Section 3`):** `cspSat scope z` asks for a
   global assignment consistent with every constraint table `z j`; it is monotone in `z`
   (`cspSat_monotone`), true on every assignment table (`cspSat_assignTable`), and on the
   clause tables of a `k`-CNF it is exactly satisfiability (`cspSat_kcnfTable_iff`).
4. **Exact Random `k`-CNF Counting (`Section 4`):** the exact first moment
   `∑_α #{F | F(α) = 1} = 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m` (`fppr_first_moment`), the union
   bound `#Sat ≤ 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m` (`fppr_card_sat_le_first_moment`), the
   high-probability unsatisfiability bound for every density `m ≥ C * n * 2 ^ k` with `C ≥ 2`
   (`fppr_random_unsat_whp`), and existence of unsatisfiable `k`-CNFs in that regime
   (`fppr_exists_unsat_kcnf`).

## Dependencies

Built on `PNP.HrubesPudlakRandomCNFCPLB` (the finite `KCNF n k m` model and its exact
satisfaction counts) and `PNP.MonotoneUnsatCertificateCore` (`joinAssign`, `clausePart0`,
`clausePart1`, `certVec0`, `certVec1`).
-/

namespace PNP.FPPRRandomThetaLogNCNFCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.MonotoneUnsatCertificateCore
open PNP.HrubesPudlakRandomCNFCPLB

/-! ## Section 1: Falsified-Clause Covers -/

/-- The set of clause indices of `cnf` falsified by the assignment `α`. -/
def falsifiedClauses {N : Nat} (cnf : CNF N) (α : Assignment N) : Finset (Fin cnf.length) :=
  Finset.univ.filter (fun i => (cnf[i.val]'i.isLt).eval α = false)

/-- Membership in `falsifiedClauses cnf α` means the indexed clause evaluates to `false`. -/
theorem mem_falsifiedClauses_iff {N : Nat} (cnf : CNF N) (α : Assignment N)
    (i : Fin cnf.length) :
    i ∈ falsifiedClauses cnf α ↔ (cnf[i.val]'i.isLt).eval α = false := by
  simp only [falsifiedClauses, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A CNF evaluates to `false` exactly when some indexed clause evaluates to `false`. -/
theorem cnf_eval_false_iff_exists {N : Nat} (cnf : CNF N) (α : Assignment N) :
    cnf.eval α = false ↔ ∃ i : Fin cnf.length, (cnf[i.val]'i.isLt).eval α = false := by
  constructor
  · intro h
    by_contra hne
    have ht : cnf.eval α = true := by
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact Bool.eq_true_of_not_eq_false fun hf => hne ⟨⟨j, hj⟩, hf⟩
    rw [ht] at h
    cases h
  · rintro ⟨i, hi⟩
    by_contra hne
    have ht : cnf.eval α = true := Bool.eq_true_of_not_eq_false hne
    have hc := (CNF.eval_eq_true_iff cnf α).mp ht _ (List.getElem_mem i.isLt)
    rw [hc] at hi
    cases hi

/-- **Falsified-Clause Cover Characterization:** `cnf` is unsatisfiable iff every assignment
falsifies at least one clause, i.e. `falsifiedClauses cnf α` is nonempty for every `α`. -/
theorem fppr_unsat_iff_falsified_nonempty {N : Nat} (cnf : CNF N) :
    cnf.Unsatisfiable ↔ ∀ α : Assignment N, (falsifiedClauses cnf α).Nonempty := by
  constructor
  · intro h α
    obtain ⟨i, hi⟩ := (cnf_eval_false_iff_exists cnf α).mp (h α)
    exact ⟨i, (mem_falsifiedClauses_iff cnf α i).mpr hi⟩
  · intro h α
    obtain ⟨i, hi⟩ := h α
    exact (cnf_eval_false_iff_exists cnf α).mpr ⟨i, (mem_falsifiedClauses_iff cnf α i).mp hi⟩

/-! ## Section 2: Split `UnsatCert` & Monotone-Witness Duality -/

/-- Clause indices whose `X₀`-half `clausePart0` is falsified by the left assignment `α₀`. -/
def xFalsified {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₀ : Assignment n₀) :
    Finset (Fin cnf.length) :=
  Finset.univ.filter (fun i => (clausePart0 (cnf[i.val]'i.isLt)).eval α₀ = false)

/-- Clause indices whose `X₁`-half `clausePart1` is falsified by the right assignment `α₁`. -/
def yFalsified {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₁ : Assignment n₁) :
    Finset (Fin cnf.length) :=
  Finset.univ.filter (fun i => (clausePart1 (cnf[i.val]'i.isLt)).eval α₁ = false)

/-- A clause is falsified by `joinAssign α₀ α₁` iff both of its halves are falsified, so the
falsified set of a joined assignment is the intersection of the two half-falsified sets. -/
theorem falsifiedClauses_joinAssign {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (α₀ : Assignment n₀) (α₁ : Assignment n₁) :
    falsifiedClauses cnf (joinAssign α₀ α₁) = xFalsified cnf α₀ ∩ yFalsified cnf α₁ := by
  ext i
  simp only [falsifiedClauses, xFalsified, yFalsified, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_inter, clause_eval_joinAssign, Bool.or_eq_false_iff]

/-- The `X₀`-part of an assignment over `n₀ + n₁` variables. -/
def leftPart {n₀ n₁ : Nat} (α : Assignment (n₀ + n₁)) : Assignment n₀ :=
  fun i => α (leftVar i)

/-- The `X₁`-part of an assignment over `n₀ + n₁` variables. -/
def rightPart {n₀ n₁ : Nat} (α : Assignment (n₀ + n₁)) : Assignment n₁ :=
  fun j => α (rightVar j)

/-- Every assignment over `n₀ + n₁` variables is the join of its two parts. -/
theorem joinAssign_leftPart_rightPart {n₀ n₁ : Nat} (α : Assignment (n₀ + n₁)) :
    joinAssign (leftPart α) (rightPart α) = α := by
  funext v
  dsimp only [joinAssign, leftPart, rightPart, leftVar, rightVar]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    simp only
    omega

/-- **Split `UnsatCert` Intersection Characterization:** a CNF over `n₀ + n₁` variables is
unsatisfiable iff for every `α₀` and `α₁` some clause has both halves falsified. -/
theorem fppr_unsat_iff_split_intersect {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    cnf.Unsatisfiable ↔
      ∀ (α₀ : Assignment n₀) (α₁ : Assignment n₁),
        (xFalsified cnf α₀ ∩ yFalsified cnf α₁).Nonempty := by
  rw [fppr_unsat_iff_falsified_nonempty]
  constructor
  · intro h α₀ α₁
    rw [← falsifiedClauses_joinAssign]
    exact h _
  · intro h α
    rw [← joinAssign_leftPart_rightPart α, falsifiedClauses_joinAssign]
    exact h _ _

/-- `certVec1 cnf α₁` is exactly the indicator vector of `yFalsified cnf α₁`. -/
theorem certVec1_eq_true_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₁ : Assignment n₁)
    (i : Fin cnf.length) :
    certVec1 cnf α₁ i = true ↔ i ∈ yFalsified cnf α₁ := by
  simp only [certVec1, yFalsified, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.not_eq_true']

/-- `certVec0 cnf α₀` is exactly the indicator vector of the complement of
`xFalsified cnf α₀`. -/
theorem certVec0_eq_false_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₀ : Assignment n₀)
    (i : Fin cnf.length) :
    certVec0 cnf α₀ i = false ↔ i ∈ xFalsified cnf α₀ := by
  simp only [certVec0, xFalsified, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A Boolean function on clause-indicator vectors is monotone if raising coordinates from
`false` to `true` never turns an accepted vector into a rejected one. -/
def MonotoneBoolFn {L : Nat} (f : Assignment L → Bool) : Prop :=
  ∀ s t : Assignment L, (∀ i, s i = true → t i = true) → f s = true → f t = true

/-- A monotone Boolean `UnsatCert` separator for `cnf`: it accepts every right-falsification
vector `certVec1 cnf α₁` and rejects every left-satisfaction vector `certVec0 cnf α₀`. -/
def IsUnsatCertSeparator {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (f : Assignment cnf.length → Bool) : Prop :=
  MonotoneBoolFn f ∧ (∀ α₁, f (certVec1 cnf α₁) = true) ∧ (∀ α₀, f (certVec0 cnf α₀) = false)

/-- The canonical `UnsatCert` function: a clause-indicator vector `s` is accepted iff it is
not dominated by any left-satisfaction vector, i.e. for every `α₀` some selected clause has
its `X₀`-half falsified by `α₀`. -/
noncomputable def canonicalUnsatCert {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    Assignment cnf.length → Bool := by
  classical
  exact fun s => decide (∀ α₀ : Assignment n₀, ∃ i, s i = true ∧ certVec0 cnf α₀ i = false)

/-- Unfolding lemma for `canonicalUnsatCert`. -/
theorem canonicalUnsatCert_eq_true_iff {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁))
    (s : Assignment cnf.length) :
    canonicalUnsatCert cnf s = true ↔
      ∀ α₀ : Assignment n₀, ∃ i, s i = true ∧ certVec0 cnf α₀ i = false := by
  simp only [canonicalUnsatCert, decide_eq_true_eq]

/-- `canonicalUnsatCert` is a monotone Boolean function. -/
theorem canonicalUnsatCert_monotone {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    MonotoneBoolFn (canonicalUnsatCert cnf) := by
  intro s t hst hs
  rw [canonicalUnsatCert_eq_true_iff] at hs ⊢
  intro α₀
  obtain ⟨i, hi, hi0⟩ := hs α₀
  exact ⟨i, hst i hi, hi0⟩

/-- `canonicalUnsatCert` rejects every left-satisfaction vector `certVec0 cnf α₀`. -/
theorem canonicalUnsatCert_certVec0 {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) (α₀ : Assignment n₀) :
    canonicalUnsatCert cnf (certVec0 cnf α₀) = false := by
  by_contra hne
  have ht := (canonicalUnsatCert_eq_true_iff cnf _).mp (Bool.eq_true_of_not_eq_false hne)
  obtain ⟨i, hi, hi0⟩ := ht α₀
  rw [hi] at hi0
  cases hi0

/-- On an unsatisfiable CNF, `canonicalUnsatCert` accepts every right-falsification vector. -/
theorem canonicalUnsatCert_certVec1 {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)}
    (hunsat : cnf.Unsatisfiable) (α₁ : Assignment n₁) :
    canonicalUnsatCert cnf (certVec1 cnf α₁) = true := by
  rw [canonicalUnsatCert_eq_true_iff]
  intro α₀
  obtain ⟨i, hi⟩ := (fppr_unsat_iff_split_intersect cnf).mp hunsat α₀ α₁
  rw [Finset.mem_inter] at hi
  exact ⟨i, (certVec1_eq_true_iff cnf α₁ i).mpr hi.2, (certVec0_eq_false_iff cnf α₀ i).mpr hi.1⟩

/-- Any monotone `UnsatCert` separator certifies unsatisfiability: a satisfying assignment
`joinAssign α₀ α₁` would force `certVec1 cnf α₁ ≤ certVec0 cnf α₀` coordinatewise. -/
theorem unsat_of_unsatCertSeparator {n₀ n₁ : Nat} {cnf : CNF (n₀ + n₁)}
    {f : Assignment cnf.length → Bool} (hf : IsUnsatCertSeparator cnf f) :
    cnf.Unsatisfiable := by
  rw [fppr_unsat_iff_split_intersect]
  intro α₀ α₁
  by_contra hempty
  have hle : ∀ i, certVec1 cnf α₁ i = true → certVec0 cnf α₀ i = true := by
    intro i hi
    by_contra hne
    have h0 := (certVec0_eq_false_iff cnf α₀ i).mp (Bool.eq_false_iff.mpr hne)
    have h1 := (certVec1_eq_true_iff cnf α₁ i).mp hi
    exact hempty ⟨i, Finset.mem_inter.mpr ⟨h0, h1⟩⟩
  have := hf.1 _ _ hle (hf.2.1 α₁)
  rw [hf.2.2 α₀] at this
  cases this

/-- **Monotone-Witness Duality (`fppr_unsat_iff_monotone_sep`):** a CNF over `n₀ + n₁`
variables is unsatisfiable iff some monotone Boolean function separates all right-falsification
vectors from all left-satisfaction vectors. -/
theorem fppr_unsat_iff_monotone_sep {n₀ n₁ : Nat} (cnf : CNF (n₀ + n₁)) :
    cnf.Unsatisfiable ↔ ∃ f : Assignment cnf.length → Bool, IsUnsatCertSeparator cnf f := by
  constructor
  · intro h
    exact ⟨canonicalUnsatCert cnf, canonicalUnsatCert_monotone cnf,
      canonicalUnsatCert_certVec1 h, canonicalUnsatCert_certVec0 cnf⟩
  · rintro ⟨f, hf⟩
    exact unsat_of_unsatCertSeparator hf

/-! ## Section 3: Monotone `CSP-SAT` on the Clause Hypergraph -/

/-- A constraint hypergraph over `n` variables with `m` constraints of arity `r`: constraint
`j` reads the variables `scope j p` for `p : Fin r`. -/
abbrev CSPScope (n m r : Nat) : Type := Fin m → Fin r → Fin n

/-- A `CSP-SAT` input: for each constraint `j`, a table of allowed local assignments. -/
abbrev CSPInput (m r : Nat) : Type := Fin m → (Fin r → Bool) → Bool

/-- The local assignment that a global assignment `α` induces on the scope of constraint `j`. -/
def restrictTo {n m r : Nat} (scope : CSPScope n m r) (j : Fin m) (α : Assignment n) :
    Fin r → Bool :=
  fun p => α (scope j p)

/-- `CSP-SAT`: some global assignment is allowed by every constraint table. -/
def cspSat {n m r : Nat} (scope : CSPScope n m r) (z : CSPInput m r) : Prop :=
  ∃ α : Assignment n, ∀ j : Fin m, z j (restrictTo scope j α) = true

/-- `CSP-SAT` is monotone: allowing more local assignments preserves satisfiability. -/
theorem cspSat_monotone {n m r : Nat} (scope : CSPScope n m r) {z z' : CSPInput m r}
    (hzz : ∀ j β, z j β = true → z' j β = true) (hz : cspSat scope z) : cspSat scope z' := by
  obtain ⟨α, hα⟩ := hz
  exact ⟨α, fun j => hzz j _ (hα j)⟩

/-- The minterm table of a global assignment: each constraint allows only the local
assignment induced by `α`. -/
def assignTable {n m r : Nat} (scope : CSPScope n m r) (α : Assignment n) : CSPInput m r :=
  fun j β => decide (β = restrictTo scope j α)

/-- Every assignment table is a yes-instance of `CSP-SAT`. -/
theorem cspSat_assignTable {n m r : Nat} (scope : CSPScope n m r) (α : Assignment n) :
    cspSat scope (assignTable scope α) :=
  ⟨α, fun _ => decide_eq_true rfl⟩

/-- `CSP-SAT` holds exactly on the upward closure of the assignment tables. -/
theorem cspSat_iff_exists_assignTable_le {n m r : Nat} (scope : CSPScope n m r)
    (z : CSPInput m r) :
    cspSat scope z ↔ ∃ α : Assignment n, ∀ j β, assignTable scope α j β = true → z j β = true := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, fun j β hβ => ?_⟩
    have heq : β = restrictTo scope j α := of_decide_eq_true hβ
    rw [heq]
    exact hα j
  · rintro ⟨α, hα⟩
    exact cspSat_monotone scope hα (cspSat_assignTable scope α)

/-- The clause hypergraph of a `k`-CNF: constraint `j` reads the variables of clause `j`. -/
def kcnfScope {n k m : Nat} (F : KCNF n k m) : CSPScope n m k :=
  fun j p => (F j p).var

/-- The clause table of a `k`-CNF: a local assignment is allowed iff it satisfies some literal
of the clause. -/
def kcnfTable {n k m : Nat} (F : KCNF n k m) : CSPInput m k :=
  fun j β => decide (∃ p : Fin k, β p = (F j p).sign)

/-- **Clause Tables Encode Satisfiability:** on the clause hypergraph of a `k`-CNF `F`,
`CSP-SAT` of the clause tables holds iff `F` is satisfiable. -/
theorem cspSat_kcnfTable_iff {n k m : Nat} (F : KCNF n k m) :
    cspSat (kcnfScope F) (kcnfTable F) ↔ ∃ α : Assignment n, F.toCNF.eval α = true := by
  have hloc : ∀ (α : Assignment n) (j : Fin m),
      kcnfTable F j (restrictTo (kcnfScope F) j α) = true ↔ (F j).toClause.eval α = true := by
    intro α j
    rw [kClause_eval_iff]
    simp only [kcnfTable, restrictTo, kcnfScope, Lit.eval, beq_iff_eq]
    exact decide_eq_true_iff
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, (kCNF_eval_iff F α).mpr fun j => (hloc α j).mp (hα j)⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, fun j => (hloc α j).mpr ((kCNF_eval_iff F α).mp hα j)⟩

/-- An unsatisfiable `k`-CNF yields a no-instance of `CSP-SAT` on its own clause hypergraph,
while every assignment table is a yes-instance: `CSP-SAT` separates the two families. -/
theorem cspSat_separates_of_unsat {n k m : Nat} (F : KCNF n k m)
    (hunsat : F.toCNF.Unsatisfiable) :
    (∀ α : Assignment n, cspSat (kcnfScope F) (assignTable (kcnfScope F) α)) ∧
      ¬ cspSat (kcnfScope F) (kcnfTable F) := by
  refine ⟨fun α => cspSat_assignTable _ α, fun h => ?_⟩
  obtain ⟨α, hα⟩ := (cspSat_kcnfTable_iff F).mp h
  rw [hunsat α] at hα
  cases hα

/-! ## Section 4: Exact Random `k`-CNF Counting -/

/-- **Exact First Moment:** summing over all assignments, the number of pairs `(α, F)` with
`F(α) = 1` is `2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m`. -/
theorem fppr_first_moment (n k m : Nat) :
    ∑ α : Assignment n,
        ((Finset.univ : Finset (KCNF n k m)).filter (fun F => F.toCNF.eval α = true)).card =
      2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
  rw [Finset.sum_const_nat fun α _ => card_kCNF_eval_true n k m α, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Union Bound:** the number of satisfiable `m`-clause `k`-CNFs is at most the first moment
`2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m`. -/
theorem fppr_card_sat_le_first_moment (n k m : Nat) :
    (satKCNFs n k m).card ≤ 2 ^ n * ((2 ^ k - 1) * n ^ k) ^ m := by
  classical
  have hunion : satKCNFs n k m =
      (Finset.univ : Finset (Assignment n)).biUnion
        (fun α => Finset.univ.filter (fun F : KCNF n k m => F.toCNF.eval α = true)) := by
    ext F
    simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  rw [hunion, ← fppr_first_moment n k m]
  exact Finset.card_biUnion_le

/-- **High-Probability Unsatisfiability at Density `C * n * 2 ^ k`:** for every `C ≥ 2`,
`n ≥ 1`, and `k ≥ 1`, at most a `2 ^ (-n)` fraction of all `k`-CNFs with
`m = C * n * 2 ^ k` clauses are satisfiable. -/
theorem fppr_random_unsat_whp {n k C : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (hC : 2 ≤ C) :
    2 ^ n * (satKCNFs n k (C * n * 2 ^ k)).card ≤
      Fintype.card (KCNF n k (C * n * 2 ^ k)) := by
  refine random_kcnf_whp_unsat hn hk ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)

/-- **Existence of Unsatisfiable Random-Regime `k`-CNFs:** whenever `n ≥ 1`, `k ≥ 1`, and
`2 * n * 2 ^ k ≤ m`, some `m`-clause `k`-CNF over `n` variables is unsatisfiable. -/
theorem fppr_exists_unsat_kcnf {n k m : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : 2 * n * 2 ^ k ≤ m) :
    ∃ F : KCNF n k m, F.toCNF.Unsatisfiable := by
  classical
  have hwhp := random_kcnf_whp_unsat hn hk hm
  have hpos : 0 < Fintype.card (KCNF n k m) := by
    rw [card_kCNF]
    exact Nat.pow_pos (Nat.pow_pos (by omega))
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hlt : (satKCNFs n k m).card < (Finset.univ : Finset (KCNF n k m)).card := by
    rw [Finset.card_univ]
    have h2 : 2 * (satKCNFs n k m).card ≤ Fintype.card (KCNF n k m) :=
      le_trans (Nat.mul_le_mul_right _ h2n) hwhp
    omega
  obtain ⟨F, _, hF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨F, fun α => ?_⟩
  by_contra hne
  apply hF
  simp only [satKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨α, Bool.eq_true_of_not_eq_false hne⟩

end PNP.FPPRRandomThetaLogNCNFCore
