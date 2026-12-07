/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussPitassiSubexpResolutionUB
import PNP.RazborovPseudoWidthWPHPCore
import PNP.RazRazborovWPHPDAGResLB

/-!
# Tree-Like, Hole-Ordered Regular, & Buss–Turán Resolution Lower Bounds for `WPHP^m_n`

This module develops the lower-bound half of the weak pigeonhole resolution landscape surrounding
Samuel R. Buss & Toniann Pitassi (*CSL 1997*, LNCS 1414:149–156, 1998, `doi:10.1007/bfb0028012`),
Samuel R. Buss & György Turán (*TCS* 62:311–317, 1988), and Toniann Pitassi & Ran Raz
(*Combinatorica* 24(3):503–524, 2004, `doi:10.1007/s00493-004-0030-y`):

1. **Section 1 — Unconditional `TreeRes` Exponential Lower Bound & `TreeRes ⊊_p RegularRes`
   Separation:**
   - Wraps the arbitrary-`m` Prover–Delayer matching lower bound `≥ 2 ^ n` for `TreeResProof`
     on both `wphpCNF m n` and `fwphpCNF m n` (`treeRes_wphp_arbitrary_m_exp_lb`).
   - Combines it with `buss_pitassi_wphp_subexp_ub` and `six_mul_bpRadius_lt` to prove the
     unconditional exponential separation `TreeRes ⊊_p RegularRes` (and `TreeRes ⊊_p DAGRes`)
     on `wphpCNF m n` and `fwphpCNF m n` for every `n ≥ 512` and `m ≥ 2 ^ bpRadius n`.
2. **Section 2 — Unconditional Quadratic Positive/Haken Width & Buss–Turán / Haken
   `2^{Ω(n^2 / m)}` Lower Bound for ALL `RegularRes` and `DAGRes`:**
   - Defines `HakenCovers C p j` (`+p_{p, j} ∈ C ∨ ∃ q ≠ p, ¬p_{q, j} ∈ C`) and relative
     critical matching implication `CritSatExt ρ S C` (relative to any partial matching `ρ`,
     avoiding formula re-indexing).
   - Proves the Haken minimal-matching covering lemma (`critSatExt_minimal_hakenCovers`): every
     clause whose minimal implying pigeon set relative to `ρ` has size `s` covers at least
     `n - ρ.length - s + 1` unused holes per pigeon in `S`.
   - Deduces the unconditional arbitrary-`m` quadratic width lower bound
     (`wphp_dagRes_quadratic_haken_width_lb`: at least `((n + 2) / 3) ^ 2` covered pairs in one
     clause) and, by exact finite counting over `allMatchings m n r`, the unconditional
     **Buss–Turán / Haken lower bound (`buss_turan_wphp_dagRes_lb`,
     `buss_turan_wphp_regularRes_lb`):** for every `n ≥ 12` and `m > n`, every `DAGResProof` and
     `RegularResProof` of `fwphpCNF m n` (hence `wphpCNF m n`) has size
     `≥ 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) = 2 ^ Ω(n ^ 2 / m)`, yielding unconditional
     `2 ^ Ω(n)` bounds at `m = n + 1` and `m = 2 * n`, `2 ^ Ω(n / log n)` at `m = n * ⌈log₂ n⌉`,
     and `2 ^ Ω(√n)` at `m ≤ n^{3/2}`.
3. **Section 3 — Unconditional Arbitrary-`m` `2^{⌊√n⌋}` Lower Bound for Hole-Ordered
   `SearchROBP` / Hole-Ordered Regular Resolution (`holeOrdered_searchROBP_wphp_exp_lb`):**
   - For EVERY `n : Nat`, EVERY `m : Nat` (completely independent of `m`), and ANY hole ordering
     `σ : Fin n → Nat` (an injection into `{0, ..., n - 1}`), every hole-ordered `SearchROBP` of
     `fwphpCNF m n` (hence `wphpCNF m n`) has size `≥ 2 ^ Nat.sqrt n`.
   - Because Buss–Pitassi's `2 ^ (6 * bpRadius n)` refutation lies inside this exact class
     (`IsStdHoleOrderedROBP`), this unconditionally sandwiches hole-ordered regular resolution on
     `WPHP^m_n` (`m ≥ 2 ^ bpRadius n`) between `2 ^ ⌊√n⌋` and `2 ^ (6 * ⌈√(n · ⌈log₂ n⌉)⌉)`.
4. **Section 4 — Transparent Scoped Pitassi–Raz (2004) & Razborov (2003) Arbitrary-`m` Bridges:**
   - Records `PitassiRazRegularWPHPBound` for unrestricted (non-hole-ordered) `RegularResProof`
     at arbitrary `m`, alongside the bridge from `RazborovCoreBound c` (`2 ^ Ω(n^{1/3})`), with
     explicit scope boundaries separating unconditional theorems (Sections 1–3) from scoped
     arbitrary-order interfaces (Section 4).

All theorems are proved strictly within Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PitassiRazRegularResWPHPLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.BussPudlakLiarGame (ceilLog2)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazborovPseudoWidthWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.BussPitassiWPHPBinaryTreeCore
open PNP.BussPitassiSubexpResolutionUB

/-! ## Section 1: Unconditional `TreeRes` Exponential Lower Bound & `TreeRes ⊊_p RegularRes` -/

/-- **Unconditional `TreeRes` Exponential Lower Bound for Arbitrary `m`
(`treeRes_wphp_arbitrary_m_exp_lb`):**
For EVERY `m` and `n`, every `TreeResProof` of `wphpCNF m n` or `fwphpCNF m n` has at least
`2 ^ n` leaves and at least `2 ^ n` nodes. -/
theorem treeRes_wphp_arbitrary_m_exp_lb (m n : Nat) :
    (∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size) ∧
    (∀ t : TreeResProof (fwphpCNF m n), 2 ^ n ≤ t.tree.leaves ∧ 2 ^ n ≤ t.tree.size) :=
  ⟨treeRes_wphp_arbitrary_m_lb m n, treeRes_fwphp_arbitrary_m_lb m n⟩

/-- **Unconditional `TreeRes ⊊_p RegularRes` & `TreeRes ⊊_p DAGRes` Separation on `WPHP`
(`treeRes_vs_regularRes_wphp_separation`):**
For every `n ≥ 512` and every `m ≥ 2 ^ bpRadius n`, `wphpCNF m n` and `fwphpCNF m n` admit
hole-ordered `SearchROBP` / `RegularResProof` / `DAGResProof` refutations of size
`≤ 2 ^ (6 * bpRadius n) < 2 ^ n`, while every `TreeResProof` has size `≥ 2 ^ n`. -/
theorem treeRes_vs_regularRes_wphp_separation (m n : Nat) (hn : 512 ≤ n)
    (hm : 2 ^ bpRadius n ≤ m) :
    (∃ π : RegularResProof (wphpCNF m n),
      π.size ≤ 2 ^ (6 * bpRadius n) ∧ π.size < 2 ^ n) ∧
    (∃ π : RegularResProof (fwphpCNF m n),
      π.size ≤ 2 ^ (6 * bpRadius n) ∧ π.size < 2 ^ n) ∧
    (∀ t : TreeResProof (wphpCNF m n), 2 ^ (6 * bpRadius n) < t.tree.size ∧ 2 ^ n ≤ t.tree.size) ∧
    (∀ t : TreeResProof (fwphpCNF m n), 2 ^ (6 * bpRadius n) < t.tree.size ∧ 2 ^ n ≤ t.tree.size) := by
  have hlt : 6 * bpRadius n < n := six_mul_bpRadius_lt hn
  have hpow : 2 ^ (6 * bpRadius n) < 2 ^ n := Nat.pow_lt_pow_right (by omega) hlt
  obtain ⟨_, ⟨πw, hπw⟩, _⟩ := buss_pitassi_wphp_subexp_ub m n (by omega) hm
  obtain ⟨_, ⟨πf, hπf⟩, _⟩ := buss_pitassi_fwphp_subexp_ub m n (by omega) hm
  refine ⟨⟨πw, hπw, Nat.lt_of_le_of_lt hπw hpow⟩, ⟨πf, hπf, Nat.lt_of_le_of_lt hπf hpow⟩,
    fun t => ?_, fun t => ?_⟩
  · have ht := (treeRes_wphp_arbitrary_m_lb m n t).2
    exact ⟨Nat.lt_of_lt_of_le hpow ht, ht⟩
  · have ht := (treeRes_fwphp_arbitrary_m_lb m n t).2
    exact ⟨Nat.lt_of_lt_of_le hpow ht, ht⟩

/-! ## Section 2: Unconditional Buss–Turán / Haken `2^{Ω(n^2 / m)}` Lower Bound -/

/-- Decidable Haken covering predicate for clause `C` on pair `(p, j)`: either the positive
literal `+p_{p, j}` belongs to `C`, or some negative literal `¬p_{q, j}` with `q ≠ p` belongs to
`C` (so placing pigeon `p` into hole `j` in any valid matching automatically satisfies `C`). -/
def hakenCoversBool {m n : Nat} (C : Clause (m * n)) (p : Fin m) (j : Fin n) : Bool :=
  C.any fun l =>
    decide (l = ⟨wphpVar m n p j, true⟩) ||
    (List.finRange m).any fun q => decide (q ≠ p ∧ l = ⟨wphpVar m n q j, false⟩)

/-- Prop-level Haken covering predicate `HakenCovers C p j`. -/
def HakenCovers {m n : Nat} (C : Clause (m * n)) (p : Fin m) (j : Fin n) : Prop :=
  ⟨wphpVar m n p j, true⟩ ∈ C ∨ ∃ q : Fin m, q ≠ p ∧ ⟨wphpVar m n q j, false⟩ ∈ C

/-- Equivalence between `hakenCoversBool` and `HakenCovers`. -/
theorem hakenCoversBool_eq_true {m n : Nat} (C : Clause (m * n)) (p : Fin m) (j : Fin n) :
    hakenCoversBool C p j = true ↔ HakenCovers C p j := by
  simp only [hakenCoversBool, HakenCovers, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, rfl | ⟨q, _, hne, rfl⟩⟩
    · exact Or.inl hl
    · exact Or.inr ⟨q, hne, hl⟩
  · rintro (h | ⟨q, hne, h⟩)
    · exact ⟨⟨wphpVar m n p j, true⟩, h, Or.inl rfl⟩
    · exact ⟨⟨wphpVar m n q j, false⟩, h, Or.inr ⟨q, List.mem_finRange q, hne, rfl⟩⟩

/-- If a list matching `M` contains a pair `(p, j)` covered by `C` under `HakenCovers`, then
`matchAssign M` satisfies `C`. -/
theorem clause_eval_true_of_hakenCovers {m n : Nat} {C : Clause (m * n)}
    {M : List (Fin m × Fin n)} (hM : IsListMatching M) {p : Fin m} {j : Fin n}
    (hpj : (p, j) ∈ M) (hcov : HakenCovers C p j) :
    C.eval (matchAssign M) = true := by
  rw [Clause.eval_eq_true_iff]
  rcases hcov with hpos | ⟨q, hne, hneg⟩
  · refine ⟨⟨wphpVar m n p j, true⟩, hpos, ?_⟩
    simp only [Lit.eval, beq_iff_eq]
    exact (matchAssign_var M p j).mpr hpj
  · refine ⟨⟨wphpVar m n q j, false⟩, hneg, ?_⟩
    have hnot : (q, j) ∉ M := fun hmem => hne (hM.hole_inj hmem hpj)
    have hfalse : matchAssign M (wphpVar m n q j) = false := by
      cases h : matchAssign M (wphpVar m n q j) with
      | false => rfl
      | true => exact False.elim (hnot ((matchAssign_var M q j).mp h))
    simp [Lit.eval, hfalse]

/-- Relative critical matching implication `CritSatExt ρ S C`: every list matching `M` containing
all pairs of `ρ` and covering every pigeon of `S` satisfies `C`. -/
def CritSatExt {m n : Nat} (ρ : List (Fin m × Fin n)) (S : List (Fin m))
    (C : Clause (m * n)) : Prop :=
  ∀ M : List (Fin m × Fin n), IsListMatching M →
    (∀ pr ∈ ρ, pr ∈ M) → (∀ i ∈ S, i ∈ M.map Prod.fst) →
    C.eval (matchAssign M) = true

/-- `CritSatExt` is monotone in the pigeon list `S`. -/
theorem critSatExt_mono {m n : Nat} {ρ : List (Fin m × Fin n)} {S S' : List (Fin m)}
    {C : Clause (m * n)} (h : CritSatExt ρ S C) (hS : ∀ i ∈ S, i ∈ S') :
    CritSatExt ρ S' C :=
  fun M hM hρ hcov => h M hM hρ fun i hi => hcov i (hS i hi)

/-- `CritSatExt` is preserved under clause weakening. -/
theorem critSatExt_weaken {m n : Nat} {ρ : List (Fin m × Fin n)} {S : List (Fin m)}
    {A E : Clause (m * n)} (h : CritSatExt ρ S A) (hAE : ∀ l ∈ A, l ∈ E) :
    CritSatExt ρ S E := by
  intro M hM hρ hcov
  obtain ⟨l, hl, hev⟩ := (Clause.eval_eq_true_iff A _).mp (h M hM hρ hcov)
  exact (Clause.eval_eq_true_iff E _).mpr ⟨l, hAE l hl, hev⟩

/-- Subadditivity of `CritSatExt` under resolution. -/
theorem critSatExt_resolve {m n : Nat} {ρ : List (Fin m × Fin n)} {S₁ S₂ : List (Fin m)}
    {A B E : Clause (m * n)} (v : Fin (m * n))
    (hA : CritSatExt ρ S₁ A) (hB : CritSatExt ρ S₂ B)
    (hAE : ∀ l ∈ A, l = ⟨v, true⟩ ∨ l ∈ E) (hBE : ∀ l ∈ B, l = ⟨v, false⟩ ∨ l ∈ E) :
    CritSatExt ρ (S₁ ++ S₂) E := by
  intro M hM hρ hcov
  exact clause_eval_resolve _ v
    (hA M hM hρ fun i hi => hcov i (List.mem_append_left _ hi))
    (hB M hM hρ fun i hi => hcov i (List.mem_append_right _ hi)) hAE hBE

/-- Every axiom of `fwphpCNF m n` is critically implied relative to `ρ` by at most one pigeon. -/
theorem critSatExt_axiom {m n : Nat} (ρ : List (Fin m × Fin n)) {c : Clause (m * n)}
    (hc : c ∈ fwphpCNF m n) :
    ∃ S : List (Fin m), S.length ≤ 1 ∧ CritSatExt ρ S c := by
  obtain ⟨S, hS, hcS⟩ := critSat_axiom hc
  exact ⟨S, hS, fun M hM _ hcov => hcS M hM hcov⟩

/-- If some pair `(p, j) ∈ ρ` is covered by `C` under `HakenCovers`, then `CritSatExt ρ [] C`. -/
theorem critSatExt_nil_of_mem_hakenCovers {m n : Nat} {ρ : List (Fin m × Fin n)}
    {C : Clause (m * n)} (h : ∃ pr ∈ ρ, HakenCovers C pr.1 pr.2) :
    CritSatExt ρ [] C := by
  intro M hM hρ _
  obtain ⟨⟨p, j⟩, hpr, hcov⟩ := h
  exact clause_eval_true_of_hakenCovers hM (hρ _ hpr) hcov

private theorem length_filter_not_mem_ge {α : Type} [DecidableEq α]
    (l forb : List α) (hl : l.Nodup) :
    l.length - forb.length ≤ (l.filter fun x => decide (x ∉ forb)).length := by
  have hpart : l.length = (l.filter fun x => decide (x ∈ forb)).length +
      (l.filter fun x => decide (x ∉ forb)).length := by
    induction l with
    | nil => simp
    | cons a as ih =>
        obtain ⟨_, hnd⟩ := List.nodup_cons.mp hl
        simp only [List.filter_cons, List.length_cons]
        by_cases ha : a ∈ forb
        · simp [ha, ih hnd]; omega
        · simp [ha, ih hnd]; omega
  have hle : (l.filter fun x => decide (x ∈ forb)).length ≤ forb.length := by
    have hndF : (l.filter fun x => decide (x ∈ forb)).Nodup := hl.filter _
    exact PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hndF fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
  omega

/-- Any list matching `ρ` can be extended to cover an additional pigeon list `S` whenever
`ρ.length + S.length ≤ n`. -/
theorem exists_matching_extending {m n : Nat} {ρ : List (Fin m × Fin n)} (hρ : IsListMatching ρ)
    (S : List (Fin m)) (hlen : ρ.length + S.length ≤ n) :
    ∃ M : List (Fin m × Fin n), IsListMatching M ∧
      (∀ pr ∈ ρ, pr ∈ M) ∧ (∀ i ∈ S, i ∈ M.map Prod.fst) := by
  let S' := (S.dedup).filter fun i => decide (i ∉ ρ.map Prod.fst)
  let H' := (List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)
  have hS'nd : S'.Nodup := (List.nodup_dedup S).filter _
  have hH'nd : H'.Nodup := (List.nodup_finRange n).filter _
  have hS'len : S'.length ≤ S.length :=
    Nat.le_trans (List.length_filter_le _ _) (List.dedup_sublist S).length_le
  have hH'len : n - ρ.length ≤ H'.length := by
    have h1 := length_filter_not_mem_ge (List.finRange n) (ρ.map Prod.snd) (List.nodup_finRange n)
    rw [List.length_finRange, List.length_map] at h1
    exact h1
  have hSH : S'.length ≤ H'.length := by omega
  let E := S'.zip H'
  have hEfst : E.map Prod.fst = S' := List.map_fst_zip hSH
  have hEsndSub : (E.map Prod.snd).Sublist H' := map_snd_zip_sublist S' H'
  refine ⟨ρ ++ E, ⟨?_, ?_⟩, fun pr hpr => List.mem_append_left _ hpr, ?_⟩
  · rw [List.map_append, hEfst]
    refine List.nodup_append.mpr ⟨hρ.1, hS'nd, fun a ha b hb heq => ?_⟩
    subst heq
    have hnot : a ∉ ρ.map Prod.fst := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hnot ha
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hρ.2, hH'nd.sublist hEsndSub, fun a ha b hb heq => ?_⟩
    subst heq
    have hbH : a ∈ H' := hEsndSub.subset hb
    have hnot : a ∉ ρ.map Prod.snd := of_decide_eq_true (List.mem_filter.mp hbH).2
    exact hnot ha
  · intro i hi
    by_cases hmem : i ∈ ρ.map Prod.fst
    · rw [List.map_append]; exact List.mem_append_left _ hmem
    · rw [List.map_append, hEfst]
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_dedup.mpr hi, decide_eq_true hmem⟩)

/-- The empty clause is not critically implied relative to `ρ` by any `S` with
`ρ.length + S.length ≤ n`. -/
theorem not_critSatExt_nil {m n : Nat} {ρ : List (Fin m × Fin n)} (hρ : IsListMatching ρ)
    (S : List (Fin m)) (hlen : ρ.length + S.length ≤ n) :
    ¬CritSatExt ρ S [] := by
  intro h
  obtain ⟨M, hM, hsub, hcov⟩ := exists_matching_extending hρ S hlen
  have := h M hM hsub hcov
  simp [Clause.eval] at this

/-- Relative easy clause predicate: critically implied relative to `ρ` by `< t` pigeons. -/
def EasyClauseExt {m n : Nat} (ρ : List (Fin m × Fin n)) (t : Nat) (C : Clause (m * n)) : Prop :=
  ∃ S : List (Fin m), S.length < t ∧ CritSatExt ρ S C

/-- Relative progress lemma for `DAGResProof`: whenever `2 ≤ t` and `ρ.length + t ≤ n + 1`,
every `DAGResProof` of a sub-CNF of `fwphpCNF m n` contains a clause implied relative to `ρ` by
fewer than `2 * t` pigeons but by no list of fewer than `t` pigeons. -/
theorem dagRes_exists_medium_clause_ext {m n : Nat} {cnf : CNF (m * n)}
    (hcnf : ∀ c ∈ cnf, c ∈ fwphpCNF m n) (π : DAGResProof cnf)
    {ρ : List (Fin m × Fin n)} (hρ : IsListMatching ρ)
    (t : Nat) (ht2 : 2 ≤ t) (htn : ρ.length + t ≤ n + 1) :
    ∃ C ∈ π.steps.map DAGResStep.clause,
      (∃ S : List (Fin m), S.length < 2 * t ∧ CritSatExt ρ S C) ∧ ¬EasyClauseExt ρ t C := by
  by_contra hno
  have hmed : ∀ C ∈ π.steps.map DAGResStep.clause,
      (∃ S : List (Fin m), S.length < 2 * t ∧ CritSatExt ρ S C) → EasyClauseExt ρ t C := by
    intro C hC h
    by_contra hE
    exact hno ⟨C, hC, h, hE⟩
  have hsteps : ∀ (steps : List (DAGResStep (m * n))),
      (∀ C ∈ steps.map DAGResStep.clause,
        (∃ S : List (Fin m), S.length < 2 * t ∧ CritSatExt ρ S C) → EasyClauseExt ρ t C) →
      ∀ prev : List (Clause (m * n)), (∀ c ∈ prev, EasyClauseExt ρ t c) →
        dagStepsValid cnf prev steps = true →
        ∀ C ∈ steps.map DAGResStep.clause, EasyClauseExt ρ t C := by
    intro steps
    induction steps with
    | nil => intro _ _ _ _ C hC; cases hC
    | cons s ss ih =>
        intro hm prev hprev hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        have hs : EasyClauseExt ρ t s.clause := by
          cases s with
          | axiomClause c =>
              obtain ⟨S, hS, hcS⟩ := critSatExt_axiom ρ (hcnf c (of_decide_eq_true hv.1))
              exact ⟨S, by omega, hcS⟩
          | weaken idx c =>
              have h1 := hv.1
              simp only [DAGResStep.isValid] at h1
              rcases hget : prev[idx]? with _ | c₀
              · rw [hget] at h1; cases h1
              · rw [hget] at h1
                obtain ⟨S, hS, hcS⟩ := hprev c₀ (List.mem_of_getElem? hget)
                exact ⟨S, hS, critSatExt_weaken hcS fun l hl =>
                  of_decide_eq_true (List.all_eq_true.mp h1 l hl)⟩
          | resolve v iL iR c =>
              have h1 := hv.1
              simp only [DAGResStep.isValid] at h1
              rcases hL : prev[iL]? with _ | cL
              · rw [hL] at h1; cases h1
              · rcases hR : prev[iR]? with _ | cR
                · rw [hL, hR] at h1; cases h1
                · rw [hL, hR] at h1
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true] at h1
                  obtain ⟨⟨_, hsubL⟩, hsubR⟩ := h1
                  obtain ⟨S₁, hS₁, hc₁⟩ := hprev cL (List.mem_of_getElem? hL)
                  obtain ⟨S₂, hS₂, hc₂⟩ := hprev cR (List.mem_of_getElem? hR)
                  have hres := critSatExt_resolve v hc₁ hc₂ hsubL hsubR
                  exact hm c List.mem_cons_self ⟨S₁ ++ S₂, by simp; omega, hres⟩
        intro C hC
        rcases List.mem_cons.mp hC with rfl | hC'
        · exact hs
        · refine ih (fun C' hC' => hm C' (List.mem_cons_of_mem _ hC')) (prev ++ [s.clause]) ?_ hv.2 C hC'
          intro c hc
          rcases List.mem_append.mp hc with h | h
          · exact hprev c h
          · rw [List.mem_singleton.mp h]; exact hs
  have hall := hsteps π.steps hmed [] (by simp) π.valid
  obtain ⟨S, hS, hcS⟩ := hall [] (by
    rw [← π.last_nil]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty))
  exact not_critSatExt_nil hρ S (by omega) hcS

/-- **Haken Minimal-Matching Covering Lemma (`critSatExt_minimal_hakenCovers`):**
Let `S` be a minimal-length pigeon list critically implying `C` relative to a list matching `ρ`
(`S.Nodup`, `CritSatExt ρ S C`, and no strictly shorter list implies `C` relative to `ρ`).
Then for every pigeon `p ∈ S`, at least `n - (ρ.length + S.length - 1)` holes `j : Fin n`
satisfy `HakenCovers C p j`. -/
theorem critSatExt_minimal_hakenCovers {m n : Nat} {ρ : List (Fin m × Fin n)}
    {C : Clause (m * n)} {S : List (Fin m)} (_hSnd : S.Nodup) (hSat : CritSatExt ρ S C)
    (hMin : ∀ S' : List (Fin m), S'.length < S.length → ¬CritSatExt ρ S' C)
    {p : Fin m} (hp : p ∈ S) :
    n - (ρ.length + (S.length - 1)) ≤
      ((List.finRange n).filter fun j => hakenCoversBool C p j).length := by
  have hSnot : ¬CritSatExt ρ (S.erase p) C :=
    hMin (S.erase p) (by rw [List.length_erase_of_mem hp]; have := List.length_pos_of_mem hp; omega)
  have hexM : ∃ M : List (Fin m × Fin n), IsListMatching M ∧
      (∀ pr ∈ ρ, pr ∈ M) ∧ (∀ i ∈ S.erase p, i ∈ M.map Prod.fst) ∧
      C.eval (matchAssign M) = false := by
    by_contra hall
    apply hSnot
    intro M hM hρM hcov
    cases hev : C.eval (matchAssign M) with
    | true => rfl
    | false => exact False.elim (hall ⟨M, hM, hρM, hcov, hev⟩)
  -- Pick a shortest falsifying matching `M` extending `ρ` and covering `S.erase p`.
  let Pred : Nat → Prop := fun k =>
    ∃ M : List (Fin m × Fin n), M.length = k ∧ IsListMatching M ∧
      (∀ pr ∈ ρ, pr ∈ M) ∧ (∀ i ∈ S.erase p, i ∈ M.map Prod.fst) ∧
      C.eval (matchAssign M) = false
  have hexK : ∃ k, Pred k := by
    obtain ⟨M, h1, h2, h3, h4⟩ := hexM
    exact ⟨M.length, M, rfl, h1, h2, h3, h4⟩
  classical
  let kMin := Nat.find hexK
  obtain ⟨M, hMlen, hM, hρM, hcovM, hfalseM⟩ := Nat.find_spec hexK
  have hMmin : ∀ M' : List (Fin m × Fin n), M'.length < M.length → IsListMatching M' →
      (∀ pr ∈ ρ, pr ∈ M') → (∀ i ∈ S.erase p, i ∈ M'.map Prod.fst) →
      C.eval (matchAssign M') = true := by
    intro M' hlt hM' hρ' hcov'
    cases hev : C.eval (matchAssign M') with
    | true => rfl
    | false =>
        exfalso
        exact Nat.find_min hexK (show M'.length < kMin by omega) ⟨M', rfl, hM', hρ', hcov', hev⟩
  have hpNotM : p ∉ M.map Prod.fst := by
    intro hpm
    have hcovAll : ∀ i ∈ S, i ∈ M.map Prod.fst := by
      intro i hi
      by_cases hip : i = p
      · subst hip; exact hpm
      · exact hcovM i ((List.mem_erase_of_ne hip).mpr hi)
    have ht := hSat M hM hρM hcovAll
    rw [hfalseM] at ht; cases ht
  -- Every hole `j` NOT occupied by a pair in `ρ` or by a pigeon in `S.erase p` is Haken-covered!
  let forb : List (Fin n) :=
    ρ.map Prod.snd ++ (M.filter fun pr => decide (pr.1 ∈ S.erase p)).map Prod.snd
  have hforbLen : forb.length ≤ ρ.length + (S.length - 1) := by
    dsimp only [forb]
    rw [List.length_append, List.length_map, List.length_map]
    have hsub : (M.filter fun pr => decide (pr.1 ∈ S.erase p)).length ≤ (S.erase p).length := by
      have hnd1 : ((M.filter fun pr => decide (pr.1 ∈ S.erase p)).map Prod.fst).Nodup :=
        hM.1.sublist ((List.filter_sublist).map Prod.fst)
      have hlen1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ (S.erase p) hnd1
        (fun x hx => by
          obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
          exact of_decide_eq_true (List.mem_filter.mp hpr).2)
      rwa [List.length_map] at hlen1
    rw [List.length_erase_of_mem hp] at hsub
    omega
  have hcovHole : ∀ j ∈ (List.finRange n).filter fun j => decide (j ∉ forb),
      hakenCoversBool C p j = true := by
    intro j hj
    have hjNotForb : j ∉ forb := of_decide_eq_true (List.mem_filter.mp hj).2
    rw [hakenCoversBool_eq_true]
    by_cases hjM : j ∈ M.map Prod.snd
    · -- `j` is occupied by some `(q, j) ∈ M` with `(q, j) ∉ ρ` and `q ∉ S.erase p`.
      obtain ⟨⟨q, j'⟩, hqjM, hj'eq⟩ := List.mem_map.mp hjM
      dsimp only at hj'eq; subst j'
      have hqne : q ≠ p := fun heq => hpNotM (heq ▸ List.mem_map_of_mem hqjM)
      have hqjNotρ : (q, j) ∉ ρ := fun hmem =>
        hjNotForb (List.mem_append_left _ (List.mem_map_of_mem (f := Prod.snd) hmem))
      have hqNotS : q ∉ S.erase p := fun hmem =>
        hjNotForb (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd)
          (List.mem_filter.mpr ⟨hqjM, decide_eq_true hmem⟩)))
      -- By minimality of `M`, dropping `(q, j)` must satisfy `C`, forcing `¬p_{q, j} ∈ C`.
      let M' := M.erase (q, j)
      have hM'sub : M'.Sublist M := List.erase_sublist
      have hM'len : M'.length < M.length := by
        rw [List.length_erase_of_mem hqjM]
        have := List.length_pos_of_mem hqjM; omega
      have hρ' : ∀ pr ∈ ρ, pr ∈ M' := by
        intro pr hpr
        refine (List.mem_erase_of_ne ?_).mpr (hρM pr hpr)
        intro heq; subst heq; exact hqjNotρ hpr
      have hcov' : ∀ i ∈ S.erase p, i ∈ M'.map Prod.fst := by
        intro i hi
        obtain ⟨⟨i', k⟩, hikM, hi'eq⟩ := List.mem_map.mp (hcovM i hi)
        dsimp only at hi'eq; subst i'
        have hnePair : (i, k) ≠ (q, j) := by
          intro heq
          have : i = q := congrArg Prod.fst heq
          subst this; exact hqNotS hi
        exact List.mem_map_of_mem (f := Prod.fst) ((List.mem_erase_of_ne hnePair).mpr hikM)
      have htrue' := hMmin M' hM'len (hM.sublist hM'sub) hρ' hcov'
      obtain ⟨l, hlC, hlev'⟩ := (Clause.eval_eq_true_iff C _).mp htrue'
      have hlevM : l.eval (matchAssign M) = false := by
        cases h : l.eval (matchAssign M) with
        | false => rfl
        | true =>
            exfalso
            have := (Clause.eval_eq_true_iff C _).mpr ⟨l, hlC, h⟩
            rw [hfalseM] at this; cases this
      have hneEval : matchAssign M' l.var ≠ matchAssign M l.var := by
        intro heq
        dsimp only [Lit.eval] at hlev' hlevM
        rw [heq] at hlev'; rw [hlev'] at hlevM; cases hlevM
      have hlvar : l.var = wphpVar m n q j := by
        by_contra hneV
        apply hneEval
        have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        let p' := decodeWphpPigeon hn0 l.var
        let j' := decodeWphpHole hn0 l.var
        have hlv : l.var = wphpVar m n p' j' := (wphpVar_decode hn0 l.var).symm
        rw [hlv]
        have hnePair : (p', j') ≠ (q, j) := by
          intro heq
          have hpEq : p' = q := congrArg Prod.fst heq
          have hjEq : j' = j := congrArg Prod.snd heq
          apply hneV; rw [hlv, hpEq, hjEq]
        cases h1 : matchAssign M (wphpVar m n p' j') with
        | true =>
            have hmemM := (matchAssign_var M p' j').mp h1
            exact (matchAssign_var M' p' j').mpr ((List.mem_erase_of_ne hnePair).mpr hmemM)
        | false =>
            cases h2 : matchAssign M' (wphpVar m n p' j') with
            | false => rfl
            | true =>
                have hmemM := hM'sub.subset ((matchAssign_var M' p' j').mp h2)
                have ht := (matchAssign_var M p' j').mpr hmemM
                rw [h1] at ht; cases ht
      have hMtrue : matchAssign M (wphpVar m n q j) = true := (matchAssign_var M q j).mpr hqjM
      have hsign : l.sign = false := by
        cases hs : l.sign with
        | false => rfl
        | true =>
            exfalso
            dsimp only [Lit.eval] at hlevM
            rw [hlvar, hMtrue, hs] at hlevM
            cases hlevM
      have hleq : l = ⟨wphpVar m n q j, false⟩ := by
        rcases l with ⟨v, s⟩; dsimp only at hlvar hsign; subst hlvar; subst hsign; rfl
      exact Or.inr ⟨q, hqne, hleq ▸ hlC⟩
    · -- `j` is unoccupied in `M`: adding `(p, j)` covers `S` and forces `+p_{p, j} ∈ C`.
      let M' := (p, j) :: M
      have hM' : IsListMatching M' :=
        ⟨List.nodup_cons.mpr ⟨hpNotM, hM.1⟩, List.nodup_cons.mpr ⟨hjM, hM.2⟩⟩
      have hρ' : ∀ pr ∈ ρ, pr ∈ M' := fun pr hpr => List.mem_cons_of_mem _ (hρM pr hpr)
      have hcov' : ∀ i ∈ S, i ∈ M'.map Prod.fst := by
        intro i hi
        by_cases hip : i = p
        · subst hip; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hcovM i ((List.mem_erase_of_ne hip).mpr hi))
      have htrue' := hSat M' hM' hρ' hcov'
      obtain ⟨l, hlC, hlev'⟩ := (Clause.eval_eq_true_iff C _).mp htrue'
      have hlevM : l.eval (matchAssign M) = false := by
        cases h : l.eval (matchAssign M) with
        | false => rfl
        | true =>
            exfalso
            have := (Clause.eval_eq_true_iff C _).mpr ⟨l, hlC, h⟩
            rw [hfalseM] at this; cases this
      have hneEval : matchAssign M' l.var ≠ matchAssign M l.var := by
        intro heq
        dsimp only [Lit.eval] at hlev' hlevM
        rw [heq] at hlev'; rw [hlev'] at hlevM; cases hlevM
      have hlvar : l.var = wphpVar m n p j := by
        by_contra hneV
        apply hneEval
        have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        let p' := decodeWphpPigeon hn0 l.var
        let j' := decodeWphpHole hn0 l.var
        have hlv : l.var = wphpVar m n p' j' := (wphpVar_decode hn0 l.var).symm
        rw [hlv]
        have hnePair : (p', j') ≠ (p, j) := by
          intro heq
          have hpEq : p' = p := congrArg Prod.fst heq
          have hjEq : j' = j := congrArg Prod.snd heq
          apply hneV; rw [hlv, hpEq, hjEq]
        cases h1 : matchAssign M (wphpVar m n p' j') with
        | true =>
            have hmemM := (matchAssign_var M p' j').mp h1
            exact (matchAssign_var M' p' j').mpr (List.mem_cons_of_mem _ hmemM)
        | false =>
            cases h2 : matchAssign M' (wphpVar m n p' j') with
            | false => rfl
            | true =>
                rcases List.mem_cons.mp ((matchAssign_var M' p' j').mp h2) with hEq | hmemM
                · exact False.elim (hnePair hEq)
                · have ht := (matchAssign_var M p' j').mpr hmemM; rw [h1] at ht; cases ht
      have hMfalse : matchAssign M (wphpVar m n p j) = false := by
        cases h : matchAssign M (wphpVar m n p j) with
        | false => rfl
        | true => exact False.elim (hpNotM (List.mem_map_of_mem (f := Prod.fst) ((matchAssign_var M p j).mp h)))
      have hsign : l.sign = true := by
        cases hs : l.sign with
        | true => rfl
        | false =>
            exfalso
            dsimp only [Lit.eval] at hlevM
            rw [hlvar, hMfalse, hs] at hlevM
            cases hlevM
      have hleq : l = ⟨wphpVar m n p j, true⟩ := by
        rcases l with ⟨v, s⟩; dsimp only at hlvar hsign; subst hlvar; subst hsign; rfl
      exact Or.inl (hleq ▸ hlC)
  have hsub : ((List.finRange n).filter fun j => decide (j ∉ forb)).length ≤
      ((List.finRange n).filter fun j => hakenCoversBool C p j).length :=
    PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
      ((List.nodup_finRange n).filter _) fun j hj =>
        List.mem_filter.mpr ⟨(List.mem_filter.mp hj).1, hcovHole j hj⟩
  have hge := length_filter_not_mem_ge (List.finRange n) forb (List.nodup_finRange n)
  rw [List.length_finRange] at hge
  omega

/-- A clause `C` is `w`-Haken-fat if there is a duplicate-free list `P` of at least `w` pigeons
each having at least `w` holes covered by `C` under `HakenCovers`. -/
def IsHakenFat {m n : Nat} (w : Nat) (C : Clause (m * n)) : Prop :=
  ∃ P : List (Fin m), P.Nodup ∧ w ≤ P.length ∧
    ∀ p ∈ P, w ≤ ((List.finRange n).filter fun j => hakenCoversBool C p j).length

/-- **Relative Haken-Fat Clause Existence (`dagRes_exists_fat_avoiding`):**
For any `DAGResProof` of a sub-CNF of `fwphpCNF m n`, any list matching `ρ` of length `r`, and
any `t ≥ 2` with `r + 3 * t ≤ n + 2`, there is a clause `C` in `π` that is `t`-Haken-fat AND
is not covered by any pair of `ρ` (`∀ pr ∈ ρ, ¬HakenCovers C pr.1 pr.2`). -/
theorem dagRes_exists_fat_avoiding {m n : Nat} {cnf : CNF (m * n)}
    (hcnf : ∀ c ∈ cnf, c ∈ fwphpCNF m n) (π : DAGResProof cnf)
    {ρ : List (Fin m × Fin n)} (hρ : IsListMatching ρ)
    (t : Nat) (ht2 : 2 ≤ t) (htn : ρ.length + 3 * t ≤ n + 2) :
    ∃ C ∈ π.steps.map DAGResStep.clause,
      IsHakenFat t C ∧ ∀ pr ∈ ρ, ¬HakenCovers C pr.1 pr.2 := by
  obtain ⟨C, hC, hEx, hNotEasy⟩ :=
    dagRes_exists_medium_clause_ext hcnf π hρ t ht2 (by omega)
  have hNotHit : ∀ pr ∈ ρ, ¬HakenCovers C pr.1 pr.2 := by
    intro pr hpr hcov
    exact hNotEasy ⟨[], by simp; omega, critSatExt_nil_of_mem_hakenCovers ⟨pr, hpr, hcov⟩⟩
  classical
  let Pred : Nat → Prop := fun k => ∃ S : List (Fin m), S.length = k ∧ CritSatExt ρ S C
  have hexK : ∃ k, Pred k := by
    obtain ⟨S, _, hSat⟩ := hEx
    exact ⟨S.length, S, rfl, hSat⟩
  let s := Nat.find hexK
  obtain ⟨S, hSlen, hSat⟩ := Nat.find_spec hexK
  have hSmin : ∀ S' : List (Fin m), S'.length < S.length → ¬CritSatExt ρ S' C := by
    intro S' hlt hSat'
    exact Nat.find_min hexK (show S'.length < s by omega) ⟨S', rfl, hSat'⟩
  have hSnd : S.Nodup := by
    by_contra hnd
    have hlt : S.dedup.length < S.length := by
      have hle := (List.dedup_sublist S).length_le
      by_contra hge
      have heq : S.dedup.length = S.length := by omega
      have hsub := List.dedup_sublist S
      have : S.dedup = S := hsub.eq_of_length heq
      exact hnd (this ▸ List.nodup_dedup S)
    exact hSmin S.dedup hlt (critSatExt_mono hSat fun i hi => List.mem_dedup.mpr hi)
  have hsGe : t ≤ S.length := by
    by_contra hlt
    exact hNotEasy ⟨S, by omega, hSat⟩
  have hsLt : S.length < 2 * t := by
    obtain ⟨S₀, hS₀lt, hS₀sat⟩ := hEx
    have : s ≤ S₀.length := Nat.find_min' hexK ⟨S₀, rfl, hS₀sat⟩
    omega
  refine ⟨C, hC, ⟨S, hSnd, hsGe, fun p hp => ?_⟩, hNotHit⟩
  have hcov := critSatExt_minimal_hakenCovers hSnd hSat hSmin hp
  omega

/-- **Unconditional Arbitrary-`m` Quadratic Haken-Width Lower Bound
(`wphp_dagRes_quadratic_haken_width_lb`):**
For every `n ≥ 4` and EVERY `m`, every `DAGResProof` (hence every `RegularResProof`) of
`fwphpCNF m n` or `wphpCNF m n` contains a clause that is `((n + 2) / 3)`-Haken-fat (mentioning
at least `(n + 2) / 3` pigeons, each with at least `(n + 2) / 3` Haken-covered holes). -/
theorem wphp_dagRes_quadratic_haken_width_lb (m n : Nat) (hn : 4 ≤ n) :
    (∀ π : DAGResProof (fwphpCNF m n),
      ∃ C ∈ π.steps.map DAGResStep.clause, IsHakenFat ((n + 2) / 3) C) ∧
    (∀ π : DAGResProof (wphpCNF m n),
      ∃ C ∈ π.steps.map DAGResStep.clause, IsHakenFat ((n + 2) / 3) C) := by
  have hnil : IsListMatching ([] : List (Fin m × Fin n)) := ⟨List.nodup_nil, List.nodup_nil⟩
  have ht2 : 2 ≤ (n + 2) / 3 := by omega
  have htn : ([] : List (Fin m × Fin n)).length + 3 * ((n + 2) / 3) ≤ n + 2 := by
    simp only [List.length_nil, Nat.zero_add]; omega
  constructor
  · intro π
    obtain ⟨C, hC, hfat, _⟩ :=
      dagRes_exists_fat_avoiding (fun _ hc => hc) π hnil ((n + 2) / 3) ht2 htn
    exact ⟨C, hC, hfat⟩
  · intro π
    obtain ⟨C, hC, hfat, _⟩ :=
      dagRes_exists_fat_avoiding (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π hnil
        ((n + 2) / 3) ht2 htn
    exact ⟨C, hC, hfat⟩

/-- All ordered `r`-matchings (`List (Fin m × Fin n)` of length `r` with distinct pigeons and
distinct holes). -/
def allMatchings (m n : Nat) : Nat → List (List (Fin m × Fin n))
  | 0 => [[]]
  | r + 1 =>
      (allMatchings m n r).flatMap fun ρ =>
        ((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).flatMap fun p =>
          ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
            (p, j) :: ρ

/-- Every matching in `allMatchings m n r` is a valid list matching of length `r`. -/
theorem mem_allMatchings_spec {m n : Nat} :
    ∀ {r : Nat} {ρ : List (Fin m × Fin n)},
      ρ ∈ allMatchings m n r → IsListMatching ρ ∧ ρ.length = r
  | 0, ρ, h => by
      rw [allMatchings, List.mem_singleton] at h; subst h
      exact ⟨⟨List.nodup_nil, List.nodup_nil⟩, rfl⟩
  | r + 1, ρ, h => by
      dsimp only [allMatchings] at h
      obtain ⟨ρ₀, hρ₀, h1⟩ := List.mem_flatMap.mp h
      obtain ⟨p, hp, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h2
      obtain ⟨hM₀, hlen₀⟩ := mem_allMatchings_spec hρ₀
      have hpNot : p ∉ ρ₀.map Prod.fst := of_decide_eq_true (List.mem_filter.mp hp).2
      have hjNot : j ∉ ρ₀.map Prod.snd := of_decide_eq_true (List.mem_filter.mp hj).2
      exact ⟨⟨List.nodup_cons.mpr ⟨hpNot, hM₀.1⟩, List.nodup_cons.mpr ⟨hjNot, hM₀.2⟩⟩,
        by simp [hlen₀]⟩

private theorem length_filter_not_mem_finRange {k : Nat} (l : List (Fin k)) (hl : l.Nodup) :
    ((List.finRange k).filter fun x => decide (x ∉ l)).length = k - l.length := by
  have hpart : (List.finRange k).length =
      ((List.finRange k).filter fun x => decide (x ∈ l)).length +
      ((List.finRange k).filter fun x => decide (x ∉ l)).length := by
    have hgen : ∀ xs : List (Fin k), xs.length =
        (xs.filter fun x => decide (x ∈ l)).length +
        (xs.filter fun x => decide (x ∉ l)).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases ha : a ∈ l <;> simp [ha, ih] <;> omega
    exact hgen (List.finRange k)
  have heq : ((List.finRange k).filter fun x => decide (x ∈ l)).length = l.length := by
    have h1 : ((List.finRange k).filter fun x => decide (x ∈ l)).length ≤ l.length :=
      PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
        ((List.nodup_finRange k).filter _) fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
    have h2 : l.length ≤ ((List.finRange k).filter fun x => decide (x ∈ l)).length :=
      PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hl fun x hx =>
        List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hx⟩
    omega
  rw [List.length_finRange, heq] at hpart
  omega

/-- Exact recurrence for the cardinality of `allMatchings m n r`. -/
theorem allMatchings_length_succ (m n r : Nat) :
    (allMatchings m n (r + 1)).length = (allMatchings m n r).length * ((m - r) * (n - r)) := by
  have hsum : ∀ (ls : List (List (Fin m × Fin n))),
      (∀ ρ ∈ ls, IsListMatching ρ ∧ ρ.length = r) →
      (ls.flatMap fun ρ =>
        ((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).flatMap fun p =>
          ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
            (p, j) :: ρ).length = ls.length * ((m - r) * (n - r)) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons ρ rest ih =>
        obtain ⟨hM, hlen⟩ := hls ρ List.mem_cons_self
        have h1 : ((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).length = m - r := by
          rw [length_filter_not_mem_finRange _ hM.1, List.length_map, hlen]
        have h2 : ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).length = n - r := by
          rw [length_filter_not_mem_finRange _ hM.2, List.length_map, hlen]
        have hflat : ∀ (ps : List (Fin m)),
            (ps.flatMap fun p =>
              ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
                (p, j) :: ρ).length = ps.length * (n - r) := by
          intro ps
          induction ps with
          | nil => simp
          | cons p ps' ihp =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, h2, ihp,
                List.length_cons]
              rw [Nat.succ_mul, Nat.add_comm]
        simp only [List.flatMap_cons, List.length_append, hflat, h1,
          ih (fun x hx => hls x (List.mem_cons_of_mem ρ hx)), List.length_cons]
        rw [Nat.succ_mul, Nat.add_comm]
  exact hsum (allMatchings m n r) (fun _ h => mem_allMatchings_spec h)

/-- `allMatchings m n r` is nonempty whenever `r ≤ m` and `r ≤ n`. -/
theorem allMatchings_length_pos {m n r : Nat} (hm : r ≤ m) (hn : r ≤ n) :
    0 < (allMatchings m n r).length := by
  induction r with
  | zero => simp [allMatchings]
  | succ r ih =>
      rw [allMatchings_length_succ]
      have h1 := ih (by omega) (by omega)
      have h2 : 0 < (m - r) * (n - r) := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos h1 h2

/-- Decidable check that matching `ρ` avoids `C` under `HakenCovers`. -/
def avoidsClauseBool {m n : Nat} (C : Clause (m * n)) (ρ : List (Fin m × Fin n)) : Bool :=
  ρ.all fun pr => !(hakenCoversBool C pr.1 pr.2)

/-- Avoiding-matchings fraction bound for a `w`-Haken-fat clause `C`:
for every `R ≤ w`, setting `D = (w - R) ^ 2` and `T = m * n`, at most a
`((T - D) / T) ^ R` fraction of `allMatchings m n R` avoid `C`. -/
theorem avoiding_matchings_count_le {m n w : Nat} {C : Clause (m * n)} (hfat : IsHakenFat w C) :
    ∀ R, R ≤ w →
      ((allMatchings m n R).filter (avoidsClauseBool C)).length * (m * n) ^ R ≤
        (allMatchings m n R).length * (m * n - (w - R) ^ 2) ^ R := by
  obtain ⟨P, hPnd, hPlen, hPcov⟩ := hfat
  intro R hRw
  let D := (w - R) ^ 2
  have hstep : ∀ r, r ≤ R →
      ((allMatchings m n r).filter (avoidsClauseBool C)).length * (m * n) ^ r ≤
        (allMatchings m n r).length * (m * n - D) ^ r := by
    intro r
    induction r with
    | zero => intro _; simp [allMatchings, avoidsClauseBool]
              exact Nat.le_refl 1
    | succ r ih =>
        intro hrR
        have hih := ih (by omega)
        -- For every matching `ρ ∈ allMatchings m n r`, count valid extensions avoiding `C`.
        have hextBound : ∀ ρ ∈ allMatchings m n r,
            (((((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).flatMap fun p =>
                ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
                  (p, j) :: ρ).filter (avoidsClauseBool C))).length ≤
              (m - r) * (n - r) - D := by
          intro ρ hρ
          obtain ⟨hM, hlen⟩ := mem_allMatchings_spec hρ
          let availP := (List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)
          let availH := (List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)
          have hPcard : availP.length = m - r := by
            rw [length_filter_not_mem_finRange _ hM.1, List.length_map, hlen]
          have hHcard : availH.length = n - r := by
            rw [length_filter_not_mem_finRange _ hM.2, List.length_map, hlen]
          let allExt := availP.flatMap fun p => availH.map fun j => (p, j) :: ρ
          have hallExtLen : allExt.length = (m - r) * (n - r) := by
            have hgen : ∀ ps : List (Fin m),
                (ps.flatMap fun p => availH.map fun j => (p, j) :: ρ).length =
                  ps.length * availH.length := by
              intro ps
              induction ps with
              | nil => simp
              | cons p ps' ihp =>
                  simp only [List.flatMap_cons, List.length_append, List.length_map, ihp,
                    List.length_cons]
                  rw [Nat.succ_mul, Nat.add_comm]
            dsimp only [allExt]; rw [hgen, hPcard, hHcard]
          -- Count extensions that DO hit `HakenCovers C`: at least `(w - r) * (w - r) ≥ D`.
          let hitExt := allExt.filter fun ρ' => !(avoidsClauseBool C ρ')
          have hpart : (allExt.filter (avoidsClauseBool C)).length + hitExt.length = allExt.length := by
            dsimp only [hitExt]
            have hgen : ∀ xs : List (List (Fin m × Fin n)),
                (xs.filter (avoidsClauseBool C)).length +
                (xs.filter fun x => !(avoidsClauseBool C x)).length = xs.length := by
              intro xs
              induction xs with
              | nil => simp
              | cons x xs' ihx =>
                  simp only [List.filter_cons, List.length_cons]
                  cases avoidsClauseBool C x <;> simp [ihx] <;> omega
            exact hgen allExt
          let goodP := P.filter fun p => decide (p ∉ ρ.map Prod.fst)
          have hgoodPnd : goodP.Nodup := hPnd.filter _
          have hgoodPlen : w - r ≤ goodP.length := by
            have h1 := length_filter_not_mem_ge P (ρ.map Prod.fst) hPnd
            rw [List.length_map, hlen] at h1
            dsimp only [goodP]; omega
          let witnessPairs : List (List (Fin m × Fin n)) :=
            goodP.flatMap fun p =>
              (((List.finRange n).filter fun j => hakenCoversBool C p j).filter
                fun j => decide (j ∉ ρ.map Prod.snd)).map fun j => (p, j) :: ρ
          have hwitLen : D ≤ witnessPairs.length := by
            have hgen : ∀ ps : List (Fin m), (∀ p ∈ ps, p ∈ P) →
                ps.length * (w - r) ≤
                  (ps.flatMap fun p =>
                    (((List.finRange n).filter fun j => hakenCoversBool C p j).filter
                      fun j => decide (j ∉ ρ.map Prod.snd)).map fun j => (p, j) :: ρ).length := by
              intro ps hps
              induction ps with
              | nil => simp
              | cons p ps' ihp =>
                  simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
                  have hpIn : p ∈ P := hps p List.mem_cons_self
                  have hcovP := hPcov p hpIn
                  have hndCov : ((List.finRange n).filter fun j => hakenCoversBool C p j).Nodup :=
                    (List.nodup_finRange n).filter _
                  have hgeH := length_filter_not_mem_ge _ (ρ.map Prod.snd) hndCov
                  rw [List.length_map, hlen] at hgeH
                  have hihp := ihp (fun q hq => hps q (List.mem_cons_of_mem p hq))
                  rw [Nat.succ_mul]
                  omega
            have h1 := hgen goodP (fun p hp => (List.mem_filter.mp hp).1)
            have h2 : (w - R) * (w - R) ≤ goodP.length * (w - r) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hD : D = (w - R) * (w - R) := Nat.pow_two _
            dsimp only [witnessPairs]; omega
          have hwitNd : witnessPairs.Nodup := by
            have hgen : ∀ ps : List (Fin m), ps.Nodup →
                (ps.flatMap fun p =>
                  (((List.finRange n).filter fun j => hakenCoversBool C p j).filter
                    fun j => decide (j ∉ ρ.map Prod.snd)).map fun j => (p, j) :: ρ).Nodup := by
              intro ps hnd
              induction ps with
              | nil => exact List.nodup_nil
              | cons p ps' ihp =>
                  obtain ⟨hpNot, hnd'⟩ := List.nodup_cons.mp hnd
                  simp only [List.flatMap_cons]
                  refine List.nodup_append.mpr ⟨?_, ihp hnd', ?_⟩
                  · refine List.Nodup.map ?_ (((List.nodup_finRange n).filter _).filter _)
                    intro j₁ j₂ heq
                    exact congrArg Prod.snd (List.cons.inj heq).1
                  · intro a ha b hb heq
                    subst heq
                    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp ha
                    obtain ⟨p', hp', hb'⟩ := List.mem_flatMap.mp hb
                    obtain ⟨j₂, _, hcons⟩ := List.mem_map.mp hb'
                    have hpEq : p' = p := congrArg Prod.fst (List.cons.inj hcons).1
                    exact hpNot (hpEq ▸ hp')
            exact hgen goodP hgoodPnd
          have hwitSub : ∀ x ∈ witnessPairs, x ∈ hitExt := by
            intro x hx
            obtain ⟨p, hp, hx1⟩ := List.mem_flatMap.mp hx
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx1
            have hpNotρ : p ∉ ρ.map Prod.fst := of_decide_eq_true (List.mem_filter.mp hp).2
            obtain ⟨hjCov, hjNotρ⟩ := List.mem_filter.mp hj
            have hcovB : hakenCoversBool C p j = true := (List.mem_filter.mp hjCov).2
            have hjNotρ' : j ∉ ρ.map Prod.snd := of_decide_eq_true hjNotρ
            refine List.mem_filter.mpr ⟨?_, ?_⟩
            · refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true hpNotρ⟩, ?_⟩
              exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjNotρ'⟩, rfl⟩
            · simp [avoidsClauseBool, hcovB]
          have hhitGe : D ≤ hitExt.length :=
            Nat.le_trans hwitLen (PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hwitNd hwitSub)
          change (allExt.filter (avoidsClauseBool C)).length ≤ (m - r) * (n - r) - D
          omega
        -- Filter `allMatchings m n (r + 1)` by `avoidsClauseBool C`.
        have hstepLen : ((allMatchings m n (r + 1)).filter (avoidsClauseBool C)).length ≤
            ((allMatchings m n r).filter (avoidsClauseBool C)).length * ((m - r) * (n - r) - D) := by
          have hgen : ∀ ls : List (List (Fin m × Fin n)),
              (∀ ρ ∈ ls, ρ ∈ allMatchings m n r) →
              ((ls.flatMap fun ρ =>
                ((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).flatMap fun p =>
                  ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
                    (p, j) :: ρ).filter (avoidsClauseBool C)).length ≤
              (ls.filter (avoidsClauseBool C)).length * ((m - r) * (n - r) - D) := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons ρ rest ih =>
                simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
                have hihR := ih (fun x hx => hls x (List.mem_cons_of_mem ρ hx))
                cases hav : avoidsClauseBool C ρ with
                | true =>
                    simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
                    have h1 := hextBound ρ (hls ρ List.mem_cons_self)
                    omega
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hzero : ((((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).flatMap fun p =>
                        ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
                          (p, j) :: ρ).filter (avoidsClauseBool C)).length = 0 := by
                      apply List.length_eq_zero_iff.mpr
                      apply List.filter_eq_nil_iff.mpr
                      intro ρ' hρ'
                      obtain ⟨p, _, h1⟩ := List.mem_flatMap.mp hρ'
                      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h1
                      have hfalse : avoidsClauseBool C ((p, j) :: ρ) = false := by
                        dsimp only [avoidsClauseBool] at hav ⊢
                        rw [List.all_cons, hav, Bool.and_false]
                      simp [hfalse]
                    rw [hzero, Nat.zero_add]
                    exact hihR
          exact hgen (allMatchings m n r) (fun _ h => h)
        -- Pure `Nat` cross-multiplication inequality: `((m - r)*(n - r) - D) * (m*n) ≤ (m - r)*(n - r) * (m*n - D)`.
        have hcross : ((m - r) * (n - r) - D) * (m * n) ≤ (m - r) * (n - r) * (m * n - D) := by
          have hmnLe : (m - r) * (n - r) ≤ m * n :=
            Nat.mul_le_mul (Nat.sub_le m r) (Nat.sub_le n r)
          by_cases hD : D ≤ (m - r) * (n - r)
          · zify [hD, Nat.le_trans hD hmnLe]
            nlinarith
          · have h0 : (m - r) * (n - r) - D = 0 := by omega
            rw [h0, Nat.zero_mul]; exact Nat.zero_le _
        rw [allMatchings_length_succ, Nat.pow_succ, Nat.pow_succ]
        calc ((allMatchings m n (r + 1)).filter (avoidsClauseBool C)).length * ((m * n) ^ r * (m * n))
            ≤ (((allMatchings m n r).filter (avoidsClauseBool C)).length * ((m - r) * (n - r) - D)) *
                ((m * n) ^ r * (m * n)) := Nat.mul_le_mul_right _ hstepLen
          _ = (((allMatchings m n r).filter (avoidsClauseBool C)).length * (m * n) ^ r) *
                (((m - r) * (n - r) - D) * (m * n)) := by ring
          _ ≤ ((allMatchings m n r).length * (m * n - D) ^ r) *
                ((m - r) * (n - r) * (m * n - D)) := Nat.mul_le_mul hih hcross
          _ = (allMatchings m n r).length * ((m - r) * (n - r)) * ((m * n - D) ^ r * (m * n - D)) := by
                ring
  exact hstep R (Nat.le_refl R)

/-- Bernoulli inequality in `Nat`: if `1 ≤ k` and `a ≤ k * d`, then `2 * a ^ k ≤ (a + d) ^ k`. -/
theorem two_mul_pow_le_add_pow {a d k : Nat} (hk1 : 1 ≤ k) (hk : a ≤ k * d) :
    2 * a ^ k ≤ (a + d) ^ k := by
  have hbern : ∀ r, a ^ r + r * d * a ^ (r - 1) ≤ (a + d) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
        cases r with
        | zero => simp
        | succ r =>
            rw [Nat.pow_succ (a + d), Nat.add_sub_cancel]
            have h1 : (a ^ (r + 1) + (r + 1) * d * a ^ r) * (a + d) ≤ (a + d) ^ (r + 1) * (a + d) :=
              Nat.mul_le_mul_right (a + d) ih
            have h2 : a ^ (r + 2) + (r + 2) * d * a ^ (r + 1) ≤
                (a ^ (r + 1) + (r + 1) * d * a ^ r) * (a + d) := by
              have hexp : (a ^ (r + 1) + (r + 1) * d * a ^ r) * (a + d) =
                  a ^ (r + 2) + (r + 2) * d * a ^ (r + 1) + (r + 1) * d * d * a ^ r := by
                rw [Nat.pow_succ a (r + 1), Nat.pow_succ a r]; ring
              omega
            exact Nat.le_trans h2 h1
  cases k with
  | zero => omega
  | succ k =>
      have h1 := hbern (k + 1)
      rw [Nat.add_sub_cancel] at h1
      have h2 : a ^ (k + 1) ≤ (k + 1) * d * a ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (a ^ k) a]
        exact Nat.mul_le_mul_right (a ^ k) hk
      omega

/-- Power-ratio extraction: if `T ^ R ≤ S * (T - D) ^ R` with `0 < D ≤ T`, then
`2 ^ (R * D / T) ≤ S`. -/
theorem two_pow_le_of_ratio_pow {S T D R : Nat} (hD : 0 < D) (hDT : D ≤ T)
    (hpow : T ^ R ≤ S * (T - D) ^ R) :
    2 ^ (R * D / T) ≤ S := by
  by_cases hT0 : T = 0
  · subst hT0; omega
  let a := T - D
  have haD : a + D = T := Nat.sub_add_cancel hDT
  have hdiv : a ≤ (T / D) * D := by
    have := Nat.div_add_mod T D
    have := Nat.mod_lt T hD
    dsimp only [a]; rw [Nat.mul_comm]; omega
  let k₀ := T / D
  have hk₀pos : 1 ≤ k₀ := (Nat.le_div_iff_mul_le hD).mpr (by simpa using hDT)
  have h2k₀ : 2 * a ^ k₀ ≤ T ^ k₀ := by
    rw [← haD]; exact two_mul_pow_le_add_pow hk₀pos hdiv
  let q₀ := R / k₀
  have hq₀le : R * D / T ≤ q₀ := by
    have h1 : k₀ * D ≤ T := by rw [Nat.mul_comm]; exact Nat.mul_div_le T D
    have h2 : (R * D / T) * T ≤ R * D := by rw [Nat.mul_comm]; exact Nat.mul_div_le (R * D) T
    have h3 : (R * D / T) * (k₀ * D) ≤ R * D :=
      Nat.le_trans (Nat.mul_le_mul_left _ h1) h2
    have h4 : (R * D / T) * k₀ * D ≤ R * D := by rwa [← Nat.mul_assoc] at h3
    have h5 : (R * D / T) * k₀ ≤ R := Nat.le_of_mul_le_mul_right h4 hD
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h5
  have hq₀k : q₀ * k₀ ≤ R := by rw [Nat.mul_comm]; exact Nat.mul_div_le R k₀
  by_cases ha0 : a = 0
  · have hDT' : D = T := by omega
    have hR0 : R = 0 ∨ 1 ≤ R := by omega
    rcases hR0 with rfl | hR1
    · simp only [Nat.zero_mul, Nat.zero_div, Nat.pow_zero]
      simp only [Nat.pow_zero, Nat.mul_one] at hpow
      exact hpow
    · have h0 : (T - D) ^ R = 0 := by rw [hDT', Nat.sub_self, Nat.zero_pow (by omega)]
      rw [h0, Nat.mul_zero] at hpow
      have hTpos : 0 < T ^ R := Nat.pow_pos (by omega)
      omega
  · have hapos : 0 < a := by omega
    have h2pow : 2 ^ q₀ * a ^ R ≤ T ^ R := by
      have hpowQ : (2 * a ^ k₀) ^ q₀ ≤ (T ^ k₀) ^ q₀ := Nat.pow_le_pow_left h2k₀ q₀
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k₀ q₀] at hpowQ
      have hrem : a ^ (R - q₀ * k₀) ≤ T ^ (R - q₀ * k₀) :=
        Nat.pow_le_pow_left (by omega) _
      calc 2 ^ q₀ * a ^ R
          = 2 ^ q₀ * (a ^ (q₀ * k₀) * a ^ (R - q₀ * k₀)) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' hq₀k]
        _ = (2 ^ q₀ * a ^ (q₀ * k₀)) * a ^ (R - q₀ * k₀) := by ring
        _ ≤ T ^ (q₀ * k₀) * T ^ (R - q₀ * k₀) := Nat.mul_le_mul hpowQ hrem
        _ = T ^ R := by rw [← Nat.pow_add, Nat.add_sub_cancel' hq₀k]
    have hleS : 2 ^ q₀ * a ^ R ≤ S * a ^ R := Nat.le_trans h2pow hpow
    have h2qS : 2 ^ q₀ ≤ S := Nat.le_of_mul_le_mul_right hleS (Nat.pow_pos hapos)
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hq₀le) h2qS

/-- **Unconditional Buss–Turán (1988) / Haken (1985) `2^{Ω(n^2 / m)}` Lower Bound for ALL
`DAGRes` (`buss_turan_wphp_dagRes_lb`):**
For every `n ≥ 12` and every `m > n`, every `DAGResProof` of `fwphpCNF m n` (hence of
`wphpCNF m n`) has size at least `2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n))`. -/
theorem buss_turan_wphp_dagRes_lb (m n : Nat) (hn : 12 ≤ n) (hm : n + 1 ≤ m) :
    (∀ π : DAGResProof (fwphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size) ∧
    (∀ π : DAGResProof (wphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size) := by
  have hcore : ∀ (π : DAGResProof (fwphpCNF m n)),
      2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size := by
    intro π
    let R := n / 12
    let t := (n - R + 2) / 3
    have ht2 : 2 ≤ t := by dsimp only [t, R]; omega
    have hRt : R + 3 * t ≤ n + 2 := by dsimp only [t, R]; omega
    have hRw : R ≤ t := by dsimp only [t, R]; omega
    have htSub : n / 6 ≤ t - R := by dsimp only [t, R]; omega
    -- Every `ρ ∈ allMatchings m n R` avoids some `t`-Haken-fat clause `C ∈ π`.
    have hallCov : ∀ ρ ∈ allMatchings m n R,
        ∃ C ∈ π.steps.map DAGResStep.clause, IsHakenFat t C ∧ avoidsClauseBool C ρ = true := by
      intro ρ hρ
      obtain ⟨hM, hlen⟩ := mem_allMatchings_spec hρ
      obtain ⟨C, hC, hfat, hnot⟩ :=
        dagRes_exists_fat_avoiding (fun _ hc => hc) π hM t ht2 (by rw [hlen]; exact hRt)
      refine ⟨C, hC, hfat, ?_⟩
      apply List.all_eq_true.mpr
      intro pr hpr
      cases hb : hakenCoversBool C pr.1 pr.2 with
      | false => rfl
      | true => exact False.elim (hnot pr hpr ((hakenCoversBool_eq_true C pr.1 pr.2).mp hb))
    -- Union bound over the `π.size` clauses of `π`:
    have hcount : ∀ (cs : List (Clause (m * n))) (ms : List (List (Fin m × Fin n))),
        (∀ ρ ∈ ms, ρ ∈ allMatchings m n R) →
        ms.Nodup →
        (∀ ρ ∈ ms, ∃ C ∈ cs, IsHakenFat t C ∧ avoidsClauseBool C ρ = true) →
        ms.length * (m * n) ^ R ≤
          cs.length * ((allMatchings m n R).length * (m * n - (t - R) ^ 2) ^ R) := by
      intro cs
      induction cs with
      | nil =>
          intro ms _ _ hcov
          cases ms with
          | nil => simp
          | cons ρ _ =>
              obtain ⟨_, hmem, _⟩ := hcov ρ List.mem_cons_self
              cases hmem
      | cons C rest ih =>
          intro ms hmsSub hmsNd hcov
          let msC := ms.filter (avoidsClauseBool C)
          let msRest := ms.filter fun ρ => !(avoidsClauseBool C ρ)
          have hpart : ms.length = msC.length + msRest.length := by
            dsimp only [msC, msRest]
            have hgen : ∀ xs : List (List (Fin m × Fin n)),
                xs.length = (xs.filter (avoidsClauseBool C)).length +
                  (xs.filter fun ρ => !(avoidsClauseBool C ρ)).length := by
              intro xs
              induction xs with
              | nil => simp
              | cons x xs' ihx =>
                  simp only [List.filter_cons, List.length_cons]
                  cases avoidsClauseBool C x <;> simp [ihx] <;> omega
            exact hgen ms
          by_cases hfatC : IsHakenFat t C
          · have hCbound : msC.length * (m * n) ^ R ≤
                (allMatchings m n R).length * (m * n - (t - R) ^ 2) ^ R := by
              have hle : msC.length ≤ ((allMatchings m n R).filter (avoidsClauseBool C)).length :=
                PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hmsNd.filter _)
                  fun ρ hρ => by
                    obtain ⟨h1, h2⟩ := List.mem_filter.mp hρ
                    exact List.mem_filter.mpr ⟨hmsSub ρ h1, h2⟩
              exact Nat.le_trans (Nat.mul_le_mul_right _ hle)
                (avoiding_matchings_count_le hfatC R hRw)
            have hrestBound := ih msRest
              (fun ρ hρ => hmsSub ρ (List.mem_filter.mp hρ).1)
              (hmsNd.filter _)
              (fun ρ hρ => by
                obtain ⟨h1, h2⟩ := List.mem_filter.mp hρ
                obtain ⟨C', hC', hfat', hav'⟩ := hcov ρ h1
                rcases List.mem_cons.mp hC' with rfl | hC'r
                · simp [hav'] at h2
                · exact ⟨C', hC'r, hfat', hav'⟩)
            rw [hpart, Nat.add_mul, List.length_cons, Nat.succ_mul]
            omega
          · have hrestBound := ih ms hmsSub hmsNd (fun ρ hρ => by
              obtain ⟨C', hC', hfat', hav'⟩ := hcov ρ hρ
              rcases List.mem_cons.mp hC' with rfl | hC'r
              · exact False.elim (hfatC hfat')
              · exact ⟨C', hC'r, hfat', hav'⟩)
            rw [List.length_cons, Nat.succ_mul]
            omega
    have hndAll : (allMatchings m n R).Nodup := by
      have hgen : ∀ r, (allMatchings m n r).Nodup := by
        intro r
        induction r with
        | zero => exact List.nodup_singleton []
        | succ r ihr =>
            dsimp only [allMatchings]
            have hflat : ∀ (ls : List (List (Fin m × Fin n))), ls.Nodup →
                (ls.flatMap fun ρ =>
                  ((List.finRange m).filter fun p => decide (p ∉ ρ.map Prod.fst)).flatMap fun p =>
                    ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
                      (p, j) :: ρ).Nodup := by
              intro ls hlsNd
              induction ls with
              | nil => exact List.nodup_nil
              | cons ρ rest ihls =>
                  obtain ⟨hρNot, hrestNd⟩ := List.nodup_cons.mp hlsNd
                  simp only [List.flatMap_cons]
                  refine List.nodup_append.mpr ⟨?_, ihls hrestNd, ?_⟩
                  · have hinner : ∀ (ps : List (Fin m)), ps.Nodup →
                        (ps.flatMap fun p =>
                          ((List.finRange n).filter fun j => decide (j ∉ ρ.map Prod.snd)).map fun j =>
                            (p, j) :: ρ).Nodup := by
                      intro ps hpsNd
                      induction ps with
                      | nil => exact List.nodup_nil
                      | cons p ps' ihps =>
                          obtain ⟨hpNot, hps'Nd⟩ := List.nodup_cons.mp hpsNd
                          simp only [List.flatMap_cons]
                          refine List.nodup_append.mpr ⟨?_, ihps hps'Nd, ?_⟩
                          · refine List.Nodup.map ?_ ((List.nodup_finRange n).filter _)
                            intro j₁ j₂ heq
                            exact congrArg Prod.snd (List.cons.inj heq).1
                          · intro a ha b hb heq
                            subst heq
                            obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp ha
                            obtain ⟨p', hp', hb'⟩ := List.mem_flatMap.mp hb
                            obtain ⟨j₂, _, hcons⟩ := List.mem_map.mp hb'
                            have hpEq : p' = p := congrArg Prod.fst (List.cons.inj hcons).1
                            exact hpNot (hpEq ▸ hp')
                    exact hinner _ ((List.nodup_finRange m).filter _)
                  · intro a ha b hb heq
                    subst heq
                    obtain ⟨p₁, _, ha'⟩ := List.mem_flatMap.mp ha
                    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp ha'
                    obtain ⟨ρ', hρ', hb1⟩ := List.mem_flatMap.mp hb
                    obtain ⟨p₂, _, hb2⟩ := List.mem_flatMap.mp hb1
                    obtain ⟨j₂, _, hcons⟩ := List.mem_map.mp hb2
                    have htail : ρ' = ρ := (List.cons.inj hcons).2
                    exact hρNot (htail ▸ hρ')
            exact hflat (allMatchings m n r) ihr
      exact hgen R
    have hmain := hcount (π.steps.map DAGResStep.clause) (allMatchings m n R)
      (fun _ h => h) hndAll hallCov
    rw [List.length_map] at hmain
    have hpos : 0 < (allMatchings m n R).length :=
      allMatchings_length_pos (by dsimp only [R]; omega) (by dsimp only [R]; omega)
    have hratio : (m * n) ^ R ≤ π.size * (m * n - (t - R) ^ 2) ^ R := by
      have h1 : (allMatchings m n R).length * (m * n) ^ R ≤
          (allMatchings m n R).length * (π.size * (m * n - (t - R) ^ 2) ^ R) := by
        calc (allMatchings m n R).length * (m * n) ^ R
            ≤ π.size * ((allMatchings m n R).length * (m * n - (t - R) ^ 2) ^ R) := hmain
          _ = (allMatchings m n R).length * (π.size * (m * n - (t - R) ^ 2) ^ R) := by ring
      exact Nat.le_of_mul_le_mul_left h1 hpos
    have hDle : (n / 6) ^ 2 ≤ (t - R) ^ 2 := Nat.pow_le_pow_left htSub 2
    have hratio2 : (m * n) ^ R ≤ π.size * (m * n - (n / 6) ^ 2) ^ R :=
      Nat.le_trans hratio (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le_sub_left hDle _) R))
    have hDpos : 0 < (n / 6) ^ 2 := Nat.pow_pos (by omega)
    have hDT : (n / 6) ^ 2 ≤ m * n := by
      have h1 : n / 6 ≤ n := Nat.div_le_self n 6
      have h2 : n / 6 ≤ m := by omega
      rw [Nat.pow_two]; exact Nat.mul_le_mul h2 h1
    exact two_pow_le_of_ratio_pow hDpos hDT hratio2
  refine ⟨hcore, fun π => ?_⟩
  obtain ⟨π', hπ'⟩ := dagRes_fwphp_of_wphp π
  rw [← hπ']
  exact hcore π'

/-- **Unconditional Buss–Turán / Haken `2^{Ω(n^2 / m)}` Lower Bound for ALL `RegularRes`
(`buss_turan_wphp_regularRes_lb`):**
Transfers `buss_turan_wphp_dagRes_lb` directly to every `RegularResProof` of `fwphpCNF m n` and
`wphpCNF m n`. -/
theorem buss_turan_wphp_regularRes_lb (m n : Nat) (hn : 12 ≤ n) (hm : n + 1 ≤ m) :
    (∀ π : RegularResProof (fwphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size) ∧
    (∀ π : RegularResProof (wphpCNF m n), 2 ^ ((n / 12) * (n / 6) ^ 2 / (m * n)) ≤ π.size) :=
  ⟨fun π => (buss_turan_wphp_dagRes_lb m n hn hm).1 (regularRes_to_dagRes π),
   fun π => (buss_turan_wphp_dagRes_lb m n hn hm).2 (regularRes_to_dagRes π)⟩

/-- **Regime Corollaries of Buss–Turán / Haken (`buss_turan_regime_corollaries`):**
Unconditional `DAGRes` (and `RegularRes`) lower bounds for `fwphpCNF m n` and `wphpCNF m n`:
1. `m = n + 1` (Haken 1985): size `≥ 2 ^ (n / 3000)` (`2 ^ Ω(n)` for `n ≥ 24`),
2. `m = 2 * n` (`doubleWphpCNF`): size `≥ 2 ^ (n / 3000)` (`2 ^ Ω(n)` for `n ≥ 24`),
3. `m ≤ n * ceilLog2 n`: size `≥ 2 ^ (n / (3000 * ceilLog2 n))` (`2 ^ Ω(n / log n)` for `n ≥ 24`). -/
theorem buss_turan_regime_corollaries (n : Nat) (hn : 24 ≤ n) :
    (∀ π : DAGResProof (wphpCNF (n + 1) n), 2 ^ (n / 3000) ≤ π.size) ∧
    (∀ π : DAGResProof (wphpCNF (2 * n) n), 2 ^ (n / 3000) ≤ π.size) ∧
    (∀ m : Nat, n + 1 ≤ m → m ≤ n * ceilLog2 n →
      ∀ π : DAGResProof (wphpCNF m n), 2 ^ (n / (3000 * ceilLog2 n)) ≤ π.size) := by
  have h12 : 12 ≤ n := by omega
  have hnum2 : 2 * (n * n * n) ≤ 3000 * ((n / 12) * (n / 6) ^ 2) := by
    have h1 : n ≤ 18 * (n / 12) := by omega
    have h2 : n ≤ 8 * (n / 6) := by omega
    have h3 : n * n ≤ 64 * (n / 6) ^ 2 := by rw [Nat.pow_two]; nlinarith
    nlinarith
  have hdiv : ∀ c : Nat, 1 ≤ c → ∀ m : Nat, 1 ≤ m → m ≤ c * n →
      n / (3000 * c) ≤ (n / 12) * (n / 6) ^ 2 / (m * n) := by
    intro c hc m hm0 hm
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
    have h1 : (n / (3000 * c)) * (3000 * c) ≤ n := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le n (3000 * c)
    have h2 : (n / (3000 * c)) * (m * n) * 3000 ≤ n * n * n := by
      have hmn : m * n ≤ c * n * n := Nat.mul_le_mul_right n hm
      calc (n / (3000 * c)) * (m * n) * 3000
          ≤ (n / (3000 * c)) * (c * n * n) * 3000 :=
            Nat.mul_le_mul_right 3000 (Nat.mul_le_mul_left _ hmn)
        _ = ((n / (3000 * c)) * (3000 * c)) * (n * n) := by ring
        _ ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) h1
        _ = n * n * n := by ring
    omega
  refine ⟨fun π => ?_, fun π => ?_, fun m hm1 hm2 π => ?_⟩
  · have hlb := (buss_turan_wphp_dagRes_lb (n + 1) n h12 (Nat.le_refl _)).2 π
    have h4 : n / 3000 ≤ (n / 12) * (n / 6) ^ 2 / ((n + 1) * n) := by
      have hle : (n + 1) * n ≤ 2 * n * n := Nat.mul_le_mul_right n (by omega)
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
      have hq1 : (n / 3000) * 3000 ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n 3000
      have hmul : (n / 3000) * ((n + 1) * n) * 3000 ≤ 2 * (n * n * n) := by
        calc (n / 3000) * ((n + 1) * n) * 3000
            ≤ (n / 3000) * (2 * n * n) * 3000 :=
              Nat.mul_le_mul_right 3000 (Nat.mul_le_mul_left _ hle)
          _ = 2 * (((n / 3000) * 3000) * (n * n)) := by ring
          _ ≤ 2 * (n * (n * n)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hq1)
          _ = 2 * (n * n * n) := by ring
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h4) hlb
  · have hlb := (buss_turan_wphp_dagRes_lb (2 * n) n h12 (by omega)).2 π
    have h4 : n / 3000 ≤ (n / 12) * (n / 6) ^ 2 / (2 * n * n) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
      have hq1 : (n / 3000) * 3000 ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n 3000
      have hmul : (n / 3000) * (2 * n * n) * 3000 ≤ 2 * (n * n * n) := by
        calc (n / 3000) * (2 * n * n) * 3000
            = 2 * (((n / 3000) * 3000) * (n * n)) := by ring
          _ ≤ 2 * (n * (n * n)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hq1)
          _ = 2 * (n * n * n) := by ring
      omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h4) hlb
  · have hlb := (buss_turan_wphp_dagRes_lb m n h12 hm1).2 π
    have hg1 : 1 ≤ ceilLog2 n := (ceilLog2_bounds_ge_four (by omega)).1.trans' (by decide)
    have he := hdiv (ceilLog2 n) hg1 m (by omega) (by rw [Nat.mul_comm]; exact hm2)
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) he) hlb

/-! ## Section 3: Unconditional Arbitrary-`m` `2^{⌊√n⌋}` Lower Bound for Hole-Ordered `SearchROBP` -/

/-- Hole level of node `u` in an ROBP under hole ranking `σ : Fin n → Nat`: `σ (hole v)` for a
branch node querying `v`, and `n` for a sink or out-of-range index. -/
def robpHoleLevel {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    (nodes : List (ROBPNode (m * n))) (u : Nat) : Nat :=
  match nodes[u]? with
  | some (.branch v _ _) => σ (decodeWphpHole hn v)
  | _ => n

/-- Directed reachability in an ROBP DAG from node `u` to node `w`. -/
inductive ROBPReach {N : Nat} (nodes : List (ROBPNode N)) : Nat → Nat → Prop
  | refl (u : Nat) : ROBPReach nodes u u
  | stepF {u v iF iT w : Nat} {var : Fin N} :
      nodes[u]? = some (.branch var iF iT) → ROBPReach nodes iF w → ROBPReach nodes u w
  | stepT {u v iF iT w : Nat} {var : Fin N} :
      nodes[u]? = some (.branch var iF iT) → ROBPReach nodes iT w → ROBPReach nodes u w

/-- Transitivity of `ROBPReach`. -/
theorem ROBPReach.trans {N : Nat} {nodes : List (ROBPNode N)} {u v w : Nat}
    (h₁ : ROBPReach nodes u v) (h₂ : ROBPReach nodes v w) : ROBPReach nodes u w := by
  induction h₁ with
  | refl _ => exact h₂
  | stepF hget _ ih => exact ROBPReach.stepF (v := 0) hget (ih h₂)
  | stepT hget _ ih => exact ROBPReach.stepT (v := 0) hget (ih h₂)

/-- Every variable queried at any node reachable from `u` belongs to `robpQueriedAt nodes u`. -/
theorem ROBPReach.queried_subset {N : Nat} {cnf : CNF N} {nodes : List (ROBPNode N)}
    (hv : robpNodesValid cnf [] nodes = true) {u w : Nat} (hr : ROBPReach nodes u w) :
    ∀ x ∈ robpQueriedAt nodes w, x ∈ robpQueriedAt nodes u := by
  induction hr with
  | refl _ => intro _ hx; exact hx
  | stepF hget _ ih =>
      intro x hx
      have hloc := robpNodesValid_at hv hget
      rw [hloc.2.2.2.2]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih x hx))
  | stepT hget _ ih =>
      intro x hx
      have hloc := robpNodesValid_at hv hget
      rw [hloc.2.2.2.2]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih x hx))

/-- In a valid hole-ordered ROBP, every variable queried at or below `u` has hole rank
`≥ robpHoleLevel hn σ nodes u` (assuming `∀ j, σ j < n`). -/
theorem holeOrdered_queried_ge_level {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    {cnf : CNF (m * n)} {nodes : List (ROBPNode (m * n))}
    (hv : robpNodesValid cnf [] nodes = true)
    (hord : IsHoleOrderedROBP hn σ nodes) {u : Nat} (hu : u < nodes.length) :
    ∀ w ∈ robpQueriedAt nodes u, robpHoleLevel hn σ nodes u ≤ σ (decodeWphpHole hn w) := by
  rcases hget : nodes[u]? with _ | nd
  · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
  · have hloc := robpNodesValid_at hv hget
    cases nd with
    | sink c =>
        intro w hw
        rw [hloc.2] at hw; cases hw
    | branch v iF iT =>
        intro w hw
        dsimp only [robpHoleLevel]; rw [hget]
        rw [hloc.2.2.2.2] at hw
        rcases List.mem_cons.mp hw with rfl | hlr
        · exact Nat.le_refl _
        · exact hord u v iF iT hget w hlr

/-- Follow a valid ROBP under assignment `a` starting at `u` until reaching the first node with
hole level `≥ t` (returning a node index `< nodes.length`). -/
def robpWalkUntil {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    (nodes : List (ROBPNode (m * n))) (a : Assignment (m * n)) (t : Nat) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u =>
      match nodes[u]? with
      | some (.branch v iF iT) =>
          if t ≤ σ (decodeWphpHole hn v) then u
          else if a v then robpWalkUntil hn σ nodes a t fuel iT
               else robpWalkUntil hn σ nodes a t fuel iF
      | _ => u

/-- Specification of `robpWalkUntil`: starting at `u < nodes.length` with `fuel > u`, it terminates
at a node `w < nodes.length` reachable from `u` with `t ≤ robpHoleLevel hn σ nodes w` (assuming
`t ≤ n`) and identical final evaluation `robpEvalAt nodes a w = robpEvalAt nodes a u`. -/
theorem robpWalkUntil_spec {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    {cnf : CNF (m * n)} {nodes : List (ROBPNode (m * n))}
    (hv : robpNodesValid cnf [] nodes = true) (a : Assignment (m * n))
    (t : Nat) (htn : t ≤ n) :
    ∀ u fuel, u < nodes.length → u < fuel →
      let w := robpWalkUntil hn σ nodes a t fuel u
      w < nodes.length ∧
      ROBPReach nodes u w ∧
      t ≤ robpHoleLevel hn σ nodes w ∧
      robpEvalAt nodes a w = robpEvalAt nodes a u ∧
      (∀ a' : Assignment (m * n),
        (∀ v : Fin (m * n), σ (decodeWphpHole hn v) < t → a' v = a v) →
        robpWalkUntil hn σ nodes a' t fuel u = w) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro fuel hu hlt
      cases fuel with
      | zero => omega
      | succ f =>
          dsimp only [robpWalkUntil]
          rcases hget : nodes[u]? with _ | nd
          · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
          · cases nd with
            | sink c =>
                refine ⟨hu, ROBPReach.refl u, ?_, rfl, fun _ _ => rfl⟩
                dsimp only [robpHoleLevel]; rw [hget]; exact htn
            | branch v iF iT =>
                obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hv hget
                by_cases hge : t ≤ σ (decodeWphpHole hn v)
                · simp only [hge, ↓reduceIte]
                  refine ⟨hu, ROBPReach.refl u, ?_, trivial, fun _ _ => trivial⟩
                  dsimp only [robpHoleLevel]; rw [hget]; exact hge
                · simp only [hge, ↓reduceIte]
                  have hvLt : σ (decodeWphpHole hn v) < t := by omega
                  cases hav : a v with
                  | true =>
                      simp only [↓reduceIte]
                      obtain ⟨hwLt, hreach, hlev, hev, hagree⟩ :=
                        ih iT hiT f (Nat.lt_trans hiT hu) (by omega)
                      refine ⟨hwLt, ROBPReach.stepT (v := 0) hget hreach, hlev, ?_, fun a' ha' => ?_⟩
                      · rw [robpEvalAt_branch hv hget, hav]; simpa using hev
                      · rw [ha' v hvLt, hav]; simp only [↓reduceIte]; exact hagree a' ha'
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨hwLt, hreach, hlev, hev, hagree⟩ :=
                        ih iF hiF f (Nat.lt_trans hiF hu) (by omega)
                      refine ⟨hwLt, ROBPReach.stepF (v := 0) hget hreach, hlev, ?_, fun a' ha' => ?_⟩
                      · rw [robpEvalAt_branch hv hget, hav]; simpa using hev
                      · rw [ha' v hvLt, hav]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hagree a' ha'

/-- Reachable path-extension lemma in a valid read-once ROBP: if `w` is reachable from `u`
and `a₀` is any total assignment, we can modify `a₀` ONLY on variables in `robpQueriedAt nodes u`
so that evaluation from `u` equals evaluation from `w` on the modified assignment. -/
theorem robpReach_exists_agreeing_assign {N : Nat} {cnf : CNF N} {nodes : List (ROBPNode N)}
    (hv : robpNodesValid cnf [] nodes = true) {u w : Nat} (hu : u < nodes.length)
    (hr : ROBPReach nodes u w) (a₀ : Assignment N) :
    ∃ a : Assignment N,
      (∀ x, x ∉ robpQueriedAt nodes u → a x = a₀ x) ∧
      robpEvalAt nodes a u = robpEvalAt nodes a w := by
  have hreachLt : ∀ {x y : Nat}, x < nodes.length → ROBPReach nodes x y → y < nodes.length := by
    intro x y hx hxy
    induction hxy with
    | refl _ => exact hx
    | stepF hget _ ih =>
        obtain ⟨hiF, _, _, _, _⟩ := robpNodesValid_at hv hget
        exact ih (Nat.lt_trans hiF hx)
    | stepT hget _ ih =>
        obtain ⟨_, hiT, _, _, _⟩ := robpNodesValid_at hv hget
        exact ih (Nat.lt_trans hiT hx)
  induction hr with
  | refl u => exact ⟨a₀, fun _ _ => rfl, rfl⟩
  | @stepF u _ iF iT w var hget hrF ih =>
      obtain ⟨hiF, _, hninF, _, hqU⟩ := robpNodesValid_at hv hget
      have hiFLt : iF < nodes.length := Nat.lt_trans hiF hu
      have hwLt : w < nodes.length := hreachLt hiFLt hrF
      obtain ⟨a₁, hagree₁, hev₁⟩ := ih hiFLt
      let a : Assignment N := fun x => if x = var then false else a₁ x
      refine ⟨a, ?_, ?_⟩
      · intro x hx
        have hne : x ≠ var := fun h => hx (hqU ▸ h ▸ List.mem_cons_self)
        have hnin : x ∉ robpQueriedAt nodes iF := fun h =>
          hx (hqU ▸ List.mem_cons_of_mem _ (List.mem_append_left _ h))
        simp only [a, hne, ↓reduceIte]; exact hagree₁ x hnin
      · rw [robpEvalAt_branch hv hget]
        have hav : a var = false := by simp [a]
        rw [hav]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hEqF : robpEvalAt nodes a iF = robpEvalAt nodes a₁ iF := by
          refine robpEvalAt_eq_of_agree_on_queried hv iF hiFLt ?_
          intro x hx
          have hne : x ≠ var := fun h => hninF (h ▸ hx)
          simp only [a, hne, ↓reduceIte]
        have hEqW : robpEvalAt nodes a w = robpEvalAt nodes a₁ w := by
          refine robpEvalAt_eq_of_agree_on_queried hv w hwLt ?_
          intro x hx
          have hne : x ≠ var := fun h => hninF (h ▸ hrF.queried_subset hv x hx)
          simp only [a, hne, ↓reduceIte]
        rw [hEqF, hEqW, hev₁]
  | @stepT u _ iF iT w var hget hrT ih =>
      obtain ⟨_, hiT, _, hninT, hqU⟩ := robpNodesValid_at hv hget
      have hiTLt : iT < nodes.length := Nat.lt_trans hiT hu
      have hwLt : w < nodes.length := hreachLt hiTLt hrT
      obtain ⟨a₁, hagree₁, hev₁⟩ := ih hiTLt
      let a : Assignment N := fun x => if x = var then true else a₁ x
      refine ⟨a, ?_, ?_⟩
      · intro x hx
        have hne : x ≠ var := fun h => hx (hqU ▸ h ▸ List.mem_cons_self)
        have hnin : x ∉ robpQueriedAt nodes iT := fun h =>
          hx (hqU ▸ List.mem_cons_of_mem _ (List.mem_append_right _ h))
        simp only [a, hne, ↓reduceIte]; exact hagree₁ x hnin
      · rw [robpEvalAt_branch hv hget]
        have hav : a var = true := by simp [a]
        rw [hav]; simp only [↓reduceIte]
        have hEqT : robpEvalAt nodes a iT = robpEvalAt nodes a₁ iT := by
          refine robpEvalAt_eq_of_agree_on_queried hv iT hiTLt ?_
          intro x hx
          have hne : x ≠ var := fun h => hninT (h ▸ hx)
          simp only [a, hne, ↓reduceIte]
        have hEqW : robpEvalAt nodes a w = robpEvalAt nodes a₁ w := by
          refine robpEvalAt_eq_of_agree_on_queried hv w hwLt ?_
          intro x hx
          have hne : x ≠ var := fun h => hninT (h ▸ hrT.queried_subset hv x hx)
          simp only [a, hne, ↓reduceIte]
        rw [hEqT, hEqW, hev₁]

/-- Noncomputable list of all distinct pigeons `p : Fin m` whose totality clause sink is
reachable from node `u` in `B`. -/
noncomputable def reachPigeons {m n : Nat} (B : SearchROBP (fwphpCNF m n)) (u : Nat) :
    List (Fin m) := by
  classical
  exact ((List.range B.nodes.length).filterMap fun w =>
    match (B.nodes[w]? : Option (ROBPNode (m * n))) with
    | some (ROBPNode.sink c) =>
        if ROBPReach B.nodes u w then
          (List.finRange m).find? fun p => decide (c = wphpTotalityClause m n p)
        else none
    | _ => none).dedup

/-- `reachPigeons B u` is duplicate-free and has length at most `B.size`. -/
theorem reachPigeons_nodup_and_le {m n : Nat} (B : SearchROBP (fwphpCNF m n)) (u : Nat) :
    (reachPigeons B u).Nodup ∧ (reachPigeons B u).length ≤ B.size := by
  classical
  refine ⟨List.nodup_dedup _, ?_⟩
  dsimp only [reachPigeons, SearchROBP.size]
  calc ((List.range B.nodes.length).filterMap _).dedup.length
      ≤ ((List.range B.nodes.length).filterMap _).length := (List.dedup_sublist _).length_le
    _ ≤ (List.range B.nodes.length).length := List.length_filterMap_le _ _
    _ = B.nodes.length := List.length_range

/-- Injectivity of `wphpTotalityClause m n` on pigeons whenever `0 < n`. -/
theorem wphpTotalityClause_inj {m n : Nat} (hn : 0 < n) {p₁ p₂ : Fin m}
    (h : wphpTotalityClause m n p₁ = wphpTotalityClause m n p₂) : p₁ = p₂ := by
  have hj : (⟨0, hn⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
  have hmem : ⟨wphpVar m n p₁ ⟨0, hn⟩, true⟩ ∈ wphpTotalityClause m n p₁ :=
    List.mem_map_of_mem hj
  rw [h] at hmem
  obtain ⟨j, _, heq⟩ := List.mem_map.mp hmem
  have hv : wphpVar m n p₂ j = wphpVar m n p₁ ⟨0, hn⟩ := congrArg Lit.var heq
  exact (wphpVar_inj hv).1.symm

/-- Membership characterization of `reachPigeons B u` (when `0 < n`). -/
theorem mem_reachPigeons_iff {m n : Nat} (hn : 0 < n) (B : SearchROBP (fwphpCNF m n))
    {u : Nat} {p : Fin m} :
    p ∈ reachPigeons B u ↔
      ∃ w < B.nodes.length, ROBPReach B.nodes u w ∧
        B.nodes[w]? = some (.sink (wphpTotalityClause m n p)) := by
  classical
  dsimp only [reachPigeons]
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨w, hwR, hmatch⟩
    have hwLt : w < B.nodes.length := List.mem_range.mp hwR
    rcases hget : B.nodes[w]? with _ | nd
    · rw [hget] at hmatch; cases hmatch
    · cases nd with
      | branch _ _ _ => rw [hget] at hmatch; cases hmatch
      | sink c =>
          rw [hget] at hmatch
          by_cases hreach : ROBPReach B.nodes u w
          · simp only [hreach, ↓reduceIte] at hmatch
            have hpred := List.find?_some (p := fun q => decide (c = wphpTotalityClause m n q)) hmatch
            have hceq : c = wphpTotalityClause m n p := of_decide_eq_true hpred
            exact ⟨w, hwLt, hreach, hceq ▸ hget⟩
          · simp only [hreach, ↓reduceIte] at hmatch
            cases hmatch
  · rintro ⟨w, hwLt, hreach, hget⟩
    refine ⟨w, List.mem_range.mpr hwLt, ?_⟩
    simp only [hget, hreach, ↓reduceIte]
    cases hf : (List.finRange m).find? fun q =>
        decide (wphpTotalityClause m n p = wphpTotalityClause m n q) with
    | none =>
        have hnone := List.find?_eq_none.mp hf p (List.mem_finRange p)
        simp at hnone
    | some q =>
        have hpred :=
          List.find?_some (p := fun q => decide (wphpTotalityClause m n p = wphpTotalityClause m n q)) hf
        have hqp : p = q := wphpTotalityClause_inj hn (of_decide_eq_true hpred)
        rw [hqp]

/-- `reachPigeons` is monotone along reachability edges: if `ROBPReach B.nodes u v`, then
`reachPigeons B v ⊆ reachPigeons B u`. -/
theorem reachPigeons_subset_of_reach {m n : Nat} (hn : 0 < n) (B : SearchROBP (fwphpCNF m n))
    {u v : Nat} (huv : ROBPReach B.nodes u v) :
    ∀ p ∈ reachPigeons B v, p ∈ reachPigeons B u := by
  intro p hp
  obtain ⟨w, hwLt, hvw, hget⟩ := (mem_reachPigeons_iff hn B).mp hp
  exact (mem_reachPigeons_iff hn B).mpr ⟨w, hwLt, huv.trans hvw, hget⟩

/-- Every evaluation from `u` lands on a sink reachable from `u`. -/
theorem robpEvalAt_reaches_sink {N : Nat} {cnf : CNF N} {nodes : List (ROBPNode N)}
    (hv : robpNodesValid cnf [] nodes = true) (a : Assignment N) :
    ∀ u, u < nodes.length →
      ∃ w < nodes.length, ROBPReach nodes u w ∧ nodes[w]? = some (.sink (robpEvalAt nodes a u)) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu
      rcases hget : nodes[u]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · cases nd with
        | sink c =>
            rw [robpEvalAt_sink hget]
            exact ⟨u, hu, ROBPReach.refl u, hget⟩
        | branch v iF iT =>
            obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hv hget
            rw [robpEvalAt_branch hv hget]
            cases a v with
            | true =>
                simp only [↓reduceIte]
                obtain ⟨w, hwLt, hr, hgw⟩ := ih iT hiT (Nat.lt_trans hiT hu)
                exact ⟨w, hwLt, ROBPReach.stepT (v := 0) hget hr, hgw⟩
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                obtain ⟨w, hwLt, hr, hgw⟩ := ih iF hiF (Nat.lt_trans hiF hu)
                exact ⟨w, hwLt, ROBPReach.stepF (v := 0) hget hr, hgw⟩

/-- Falling factorial `a * (a - 1) * ... * (a - r + 1)`. -/
def fallingFact (a : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => a * fallingFact (a - 1) r

/-- Monotonicity of `fallingFact` in the base. -/
theorem fallingFact_mono {a b : Nat} (hab : a ≤ b) : ∀ r, fallingFact a r ≤ fallingFact b r
  | 0 => Nat.le_refl 1
  | r + 1 => Nat.mul_le_mul hab (fallingFact_mono (by omega) r)

/-- Positivity of `fallingFact a r` whenever `r ≤ a`. -/
theorem fallingFact_pos {a r : Nat} (h : r ≤ a) : 0 < fallingFact a r := by
  induction r generalizing a with
  | zero => simp [fallingFact]
  | succ r ih =>
      dsimp only [fallingFact]
      exact Nat.mul_pos (by omega) (ih (by omega))

/-- Key halving bound for falling factorials: whenever `2 * c ≤ a`,
`2 ^ r * fallingFact c r ≤ fallingFact a r`. -/
theorem two_pow_mul_fallingFact_le {a c : Nat} (h : 2 * c ≤ a) :
    ∀ r, 2 ^ r * fallingFact c r ≤ fallingFact a r := by
  intro r
  induction r generalizing a c with
  | zero => simp [fallingFact]
  | succ r ih =>
      dsimp only [fallingFact]
      rw [Nat.pow_succ]
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hsub : 2 * (c - 1) ≤ a - 1 := by omega
        have hih := ih hsub
        calc 2 ^ r * 2 * (c * fallingFact (c - 1) r)
            = (2 * c) * (2 ^ r * fallingFact (c - 1) r) := by ring
          _ ≤ a * fallingFact (a - 1) r := Nat.mul_le_mul h hih

/-- All ordered injective `r`-tuples of elements drawn from a list `A`. -/
def injTuples {α : Type} [DecidableEq α] : List α → Nat → List (List α)
  | _, 0 => [[]]
  | A, r + 1 =>
      A.flatMap fun x => (injTuples (A.erase x) r).map fun tl => x :: tl

/-- Every tuple `T ∈ injTuples A r` is duplicate-free, has length `r`, and has all elements in `A`. -/
theorem mem_injTuples_iff {α : Type} [DecidableEq α] :
    ∀ {r : Nat} {A T : List α}, A.Nodup →
      (T ∈ injTuples A r ↔ T.Nodup ∧ T.length = r ∧ ∀ x ∈ T, x ∈ A)
  | 0, A, T, _ => by
      dsimp only [injTuples]
      rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨List.nodup_nil, rfl, fun _ h => nomatch h⟩
      · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | r + 1, A, T, hAnd => by
      dsimp only [injTuples]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨x, hxA, hmem⟩
        obtain ⟨tl, htl, rfl⟩ := List.mem_map.mp hmem
        obtain ⟨htlNd, htlLen, htlSub⟩ :=
          (mem_injTuples_iff (hAnd.sublist List.erase_sublist)).mp htl
        have hxNot : x ∉ tl := fun h =>
          (List.nodup_iff_mem_erase_false hAnd hxA) (htlSub x h)
        refine ⟨List.nodup_cons.mpr ⟨hxNot, htlNd⟩, by simp [htlLen], fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact hxA
        · exact List.mem_of_mem_erase (htlSub y hyt)
      · rintro ⟨hTnd, hTlen, hTsub⟩
        cases T with
        | nil => simp at hTlen
        | cons x tl =>
            obtain ⟨hxNot, htlNd⟩ := List.nodup_cons.mp hTnd
            have hxA : x ∈ A := hTsub x List.mem_cons_self
            refine ⟨x, hxA, List.mem_map.mpr ⟨tl, ?_, rfl⟩⟩
            refine (mem_injTuples_iff (hAnd.sublist List.erase_sublist)).mpr
              ⟨htlNd, by simpa using hTlen, fun y hy => ?_⟩
            have hyne : y ≠ x := fun h => hxNot (h ▸ hy)
            exact (List.mem_erase_of_ne hyne).mpr (hTsub y (List.mem_cons_of_mem x hy))
where
  List.nodup_iff_mem_erase_false {α : Type} [DecidableEq α] {A : List α} {x : α}
      (hA : A.Nodup) (hx : x ∈ A) : x ∉ A.erase x := by
    induction A with
    | nil => cases hx
    | cons a as ih =>
        obtain ⟨haNot, hasNd⟩ := List.nodup_cons.mp hA
        by_cases hax : a = x
        · subst hax; rw [List.erase_cons_head]; exact haNot
        · rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hax)]
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hax rfl
          · rcases List.mem_cons.mp hx with rfl | hxas
            · exact hax rfl
            · exact ih hasNd hxas hrest

/-- Exact cardinality of `injTuples A r` for duplicate-free `A`: `fallingFact A.length r`. -/
theorem injTuples_length {α : Type} [DecidableEq α] :
    ∀ (r : Nat) (A : List α), A.Nodup → (injTuples A r).length = fallingFact A.length r
  | 0, _, _ => rfl
  | r + 1, A, hAnd => by
      dsimp only [injTuples, fallingFact]
      have hgen : ∀ xs : List α, (∀ x ∈ xs, x ∈ A) →
          (xs.flatMap fun x => (injTuples (A.erase x) r).map fun tl => x :: tl).length =
            xs.length * fallingFact (A.length - 1) r := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x xs' ih =>
            have hxA : x ∈ A := hxs x List.mem_cons_self
            have hndE : (A.erase x).Nodup := hAnd.sublist List.erase_sublist
            have hlenE : (A.erase x).length = A.length - 1 := List.length_erase_of_mem hxA
            simp only [List.flatMap_cons, List.length_append, List.length_map,
              injTuples_length r (A.erase x) hndE, hlenE,
              ih (fun y hy => hxs y (List.mem_cons_of_mem x hy)), List.length_cons]
            rw [Nat.succ_mul, Nat.add_comm]
      exact hgen A (fun _ h => h)

/-- `injTuples A r` is duplicate-free when `A` is duplicate-free. -/
theorem injTuples_nodup {α : Type} [DecidableEq α] :
    ∀ (r : Nat) (A : List α), A.Nodup → (injTuples A r).Nodup
  | 0, _, _ => List.nodup_singleton []
  | r + 1, A, hAnd => by
      dsimp only [injTuples]
      have hgen : ∀ xs : List α, xs.Nodup → (∀ x ∈ xs, x ∈ A) →
          (xs.flatMap fun x => (injTuples (A.erase x) r).map fun tl => x :: tl).Nodup := by
        intro xs hxsNd hxsSub
        induction xs with
        | nil => exact List.nodup_nil
        | cons x xs' ih =>
            obtain ⟨hxNot, hxs'Nd⟩ := List.nodup_cons.mp hxsNd
            simp only [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨?_, ih hxs'Nd (fun y hy => hxsSub y (List.mem_cons_of_mem x hy)), ?_⟩
            · refine List.Nodup.map ?_ (injTuples_nodup r (A.erase x) (hAnd.sublist List.erase_sublist))
              intro t₁ t₂ heq; exact (List.cons.inj heq).2
            · intro a ha b hb heq
              subst heq
              obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp ha
              obtain ⟨y, hy, hb'⟩ := List.mem_flatMap.mp hb
              obtain ⟨t₂, _, hcons⟩ := List.mem_map.mp hb'
              have hyx : y = x := (List.cons.inj hcons).1
              exact hxNot (hyx ▸ hy)
      exact hgen A hAnd (fun _ h => h)

/-- **Unconditional Arbitrary-`m` `2^{⌊√n⌋}` Lower Bound for Hole-Ordered `SearchROBP`
(`holeOrdered_searchROBP_wphp_exp_lb`):**
For EVERY `n : Nat`, EVERY `m : Nat` (no bound on `m`!), and ANY hole ordering
`σ : Fin n → Nat` that is a bijection onto `{0, ..., n - 1}`, every hole-ordered `SearchROBP`
of `fwphpCNF m n` (hence of `wphpCNF m n`) has size at least `2 ^ Nat.sqrt n`. -/
theorem holeOrdered_searchROBP_wphp_exp_lb {m n : Nat} (hn : 0 < n) (σ : Fin n → Nat)
    (hσLt : ∀ j : Fin n, σ j < n) (hσInj : Function.Injective σ) :
    (∀ B : SearchROBP (fwphpCNF m n), IsHoleOrderedROBP hn σ B.nodes → 2 ^ Nat.sqrt n ≤ B.size) ∧
    (∀ B : SearchROBP (wphpCNF m n), IsHoleOrderedROBP hn σ B.nodes → 2 ^ Nat.sqrt n ≤ B.size) := by
  -- Every rank `r < n` has a unique hole `holeOfRank r : Fin n` with `σ (holeOfRank r) = r`.
  have hσSurj : ∀ r < n, ∃ j : Fin n, σ j = r := by
    have hmapNd : ((List.finRange n).map σ).Nodup :=
      List.Nodup.map hσInj (List.nodup_finRange n)
    intro r hr
    by_contra hnone
    have hsub : ∀ x ∈ (List.finRange n).map σ, x ∈ (List.range n).erase r := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      refine (List.mem_erase_of_ne ?_).mpr (List.mem_range.mpr (hσLt j))
      intro heq; exact hnone ⟨j, heq⟩
    have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hmapNd hsub
    rw [List.length_map, List.length_finRange,
      List.length_erase_of_mem (List.mem_range.mpr hr), List.length_range] at hle
    omega
  have hcore : ∀ B : SearchROBP (fwphpCNF m n),
      IsHoleOrderedROBP hn σ B.nodes → 2 ^ Nat.sqrt n ≤ B.size := by
    intro B hord
    have hrootLt : B.nodes.length - 1 < B.nodes.length := by
      have : B.nodes.length ≠ 0 := by intro h; exact B.nonempty (List.length_eq_zero_iff.mp h)
      omega
    -- Invariant for a valid prefix state `(u, t, ρ)`:
    -- `ρ` is a list matching whose holes all have rank `< t`, `u` is reached by `matchAssign ρ`
    -- from `root` with `t ≤ robpHoleLevel hn σ B.nodes u`.
    let StateInv : Nat → Nat → List (Fin m × Fin n) → Prop := fun u t ρ =>
      u < B.nodes.length ∧ t ≤ n ∧ IsListMatching ρ ∧
      (∀ pr ∈ ρ, σ pr.2 < t) ∧
      t ≤ robpHoleLevel hn σ B.nodes u ∧
      robpWalkUntil hn σ B.nodes (matchAssign ρ) t B.nodes.length (B.nodes.length - 1) = u
    -- Lemma A: No pigeon matched in `ρ` can belong to `reachPigeons B u`.
    have hdisj : ∀ {u t ρ}, StateInv u t ρ →
        ∀ p ∈ reachPigeons B u, p ∉ ρ.map Prod.fst := by
      intro u t ρ ⟨huLt, htn, _, hρLt, huLev, hwalk⟩ p hp hpm
      obtain ⟨⟨p', j⟩, hpjρ, hp'eq⟩ := List.mem_map.mp hpm
      dsimp only at hp'eq; subst p'
      obtain ⟨w, hwLt, hreach, hsink⟩ := (mem_reachPigeons_iff hn B).mp hp
      obtain ⟨a, hagree, hevU⟩ := robpReach_exists_agreeing_assign B.valid huLt hreach (matchAssign ρ)
      -- On every variable with hole rank `< t`, `a` agrees with `matchAssign ρ`!
      have hagreeLt : ∀ v : Fin (m * n), σ (decodeWphpHole hn v) < t → a v = matchAssign ρ v := by
        intro v hvLt
        apply hagree v
        intro hvQ
        have hge := holeOrdered_queried_ge_level hn σ B.valid hord huLt v hvQ
        omega
      -- Therefore walking from `root` under `a` still reaches `u`, so `eval root a = eval u a`.
      have hspecA := robpWalkUntil_spec hn σ B.valid (matchAssign ρ) t htn
        (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
      have hwalkA : robpWalkUntil hn σ B.nodes a t B.nodes.length (B.nodes.length - 1) = u := by
        rw [hspecA.2.2.2.2 a hagreeLt, hwalk]
      have hspecA' := robpWalkUntil_spec hn σ B.valid a t htn
        (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
      have hevRoot : robpEvalAt B.nodes a (B.nodes.length - 1) = wphpTotalityClause m n p := by
        rw [← hspecA'.2.2.2.1, hwalkA, hevU, robpEvalAt_sink hsink]
      have hfalse := B.correct a
      rw [hevRoot] at hfalse
      have haTrue : a (wphpVar m n p j) = true := by
        have h1 : σ (decodeWphpHole hn (wphpVar m n p j)) < t := by
          rw [decodeWphpHole_wphpVar]; exact hρLt (p, j) hpjρ
        rw [hagreeLt _ h1]
        exact (matchAssign_var ρ p j).mpr hpjρ
      have htrue : (wphpTotalityClause m n p).eval a = true := by
        refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨wphpVar m n p j, true⟩, ?_, ?_⟩
        · exact List.mem_map_of_mem (List.mem_finRange j)
        · simp [Lit.eval, haTrue]
      rw [htrue] at hfalse; cases hfalse
    -- Lemma B: `n - t + 1 ≤ (reachPigeons B u).length`.
    have hcardGe : ∀ {u t ρ}, StateInv u t ρ → n - t + 1 ≤ (reachPigeons B u).length := by
      intro u t ρ hinv
      have ⟨huLt, htn, hρM, hρLt, huLev, hwalk⟩ := hinv
      by_contra hlt
      have hle : (reachPigeons B u).length ≤ n - t := by omega
      let Hge := (List.finRange n).filter fun j => decide (t ≤ σ j)
      have hHgeLen : Hge.length = n - t := by
        have hltH : ((List.finRange n).filter fun j => decide (σ j < t)).length = t := by
          let img := ((List.finRange n).filter fun j => decide (σ j < t)).map σ
          have hnd : img.Nodup :=
            List.Nodup.map hσInj ((List.nodup_finRange n).filter _)
          have h1 : img.length ≤ t := by
            have := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ (List.range t) hnd
              fun x hx => by
                obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
                exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hj).2)
            rwa [List.length_range] at this
          have h2 : t ≤ img.length := by
            have := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset (List.range t) img
              List.nodup_range fun r hr => by
                obtain ⟨j, rfl⟩ := hσSurj r (by have := List.mem_range.mp hr; omega)
                exact List.mem_map_of_mem (List.mem_filter.mpr
                  ⟨List.mem_finRange j, decide_eq_true (List.mem_range.mp hr)⟩)
            rwa [List.length_range] at this
          rw [List.length_map] at h1 h2; omega
        have hpart : (List.finRange n).length =
            ((List.finRange n).filter fun j => decide (σ j < t)).length + Hge.length := by
          have hgen : ∀ xs : List (Fin n), xs.length =
              (xs.filter fun j => decide (σ j < t)).length +
              (xs.filter fun j => decide (t ≤ σ j)).length := by
            intro xs
            induction xs with
            | nil => simp
            | cons x xs' ih =>
                simp only [List.filter_cons, List.length_cons]
                by_cases h : σ x < t
                · have h2 : ¬(t ≤ σ x) := by omega
                  simp [h, h2, ih]; omega
                · have h2 : t ≤ σ x := by omega
                  simp [h, h2, ih]; omega
          exact hgen (List.finRange n)
        rw [List.length_finRange, hltH] at hpart; omega
      let E := (reachPigeons B u).zip Hge
      have hEfst : E.map Prod.fst = reachPigeons B u := List.map_fst_zip (by omega)
      have hEsndSub : (E.map Prod.snd).Sublist Hge := map_snd_zip_sublist _ _
      let M := ρ ++ E
      have hM : IsListMatching M := by
        refine ⟨?_, ?_⟩
        · rw [List.map_append, hEfst]
          refine List.nodup_append.mpr ⟨hρM.1, (reachPigeons_nodup_and_le B u).1, fun a ha b hb heq => ?_⟩
          subst heq; exact hdisj hinv a hb ha
        · rw [List.map_append]
          refine List.nodup_append.mpr ⟨hρM.2, ((List.nodup_finRange n).filter _).sublist hEsndSub,
            fun a ha b hb heq => ?_⟩
          subst heq
          obtain ⟨⟨p', a'⟩, hpaρ, haeq⟩ := List.mem_map.mp ha
          dsimp only at haeq; subst a'
          have h1 := hρLt (p', a) hpaρ
          dsimp only at h1
          have h2 : t ≤ σ a := of_decide_eq_true (List.mem_filter.mp (hEsndSub.subset hb)).2
          omega
      have hagreeM : ∀ v : Fin (m * n), σ (decodeWphpHole hn v) < t →
          matchAssign M v = matchAssign ρ v := by
        intro v hvLt
        let p' := decodeWphpPigeon hn v
        let j' := decodeWphpHole hn v
        have hv : v = wphpVar m n p' j' := (wphpVar_decode hn v).symm
        rw [hv]
        have hnotE : (p', j') ∉ E := fun hmem => by
          have hjH : j' ∈ Hge := hEsndSub.subset (List.mem_map_of_mem (f := Prod.snd) hmem)
          have hge : t ≤ σ j' := of_decide_eq_true (List.mem_filter.mp hjH).2
          have hvLt' : σ j' < t := hvLt
          omega
        cases h1 : matchAssign ρ (wphpVar m n p' j') with
        | true =>
            exact (matchAssign_var M p' j').mpr
              (List.mem_append_left _ ((matchAssign_var ρ p' j').mp h1))
        | false =>
            cases h2 : matchAssign M (wphpVar m n p' j') with
            | false => rfl
            | true =>
                rcases List.mem_append.mp ((matchAssign_var M p' j').mp h2) with hρin | hEin
                · have ht := (matchAssign_var ρ p' j').mpr hρin; rw [h1] at ht; cases ht
                · exact False.elim (hnotE hEin)
      have hspecρ := robpWalkUntil_spec hn σ B.valid (matchAssign ρ) t htn
        (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
      have hwalkM : robpWalkUntil hn σ B.nodes (matchAssign M) t B.nodes.length (B.nodes.length - 1) = u := by
        rw [hspecρ.2.2.2.2 (matchAssign M) hagreeM, hwalk]
      have hspecM := robpWalkUntil_spec hn σ B.valid (matchAssign M) t htn
        (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
      have hevEq : robpEvalAt B.nodes (matchAssign M) (B.nodes.length - 1) =
          robpEvalAt B.nodes (matchAssign M) u := by
        rw [← hspecM.2.2.2.1, hwalkM]
      obtain ⟨w, hwLt, hreachW, hsinkW⟩ := robpEvalAt_reaches_sink B.valid (matchAssign M) u huLt
      have hcMem : robpEvalAt B.nodes (matchAssign M) u ∈ fwphpCNF m n :=
        robpEvalAt_mem_cnf B.valid (matchAssign M) u huLt
      have hfalse := B.correct (matchAssign M)
      rw [hevEq] at hfalse
      rcases mem_fwphpCNF_cases hcMem with ⟨i, hiEq⟩ | ⟨i₁, i₂, j, hlt, hiEq⟩ | ⟨i, j₁, j₂, hlt, hiEq⟩
      · have hiIn : i ∈ reachPigeons B u :=
          (mem_reachPigeons_iff hn B).mpr ⟨w, hwLt, hreachW, hiEq ▸ hsinkW⟩
        have hcovI : i ∈ M.map Prod.fst := by
          rw [List.map_append, hEfst]; exact List.mem_append_right _ hiIn
        have htrue := critSat_totality i M hM (fun x hx => by
          rw [List.mem_singleton.mp hx]; exact hcovI)
        rw [← hiEq, hfalse] at htrue; cases htrue
      · have htrue := critSat_inj hlt j M hM (fun _ h => nomatch h)
        rw [← hiEq, hfalse] at htrue; cases htrue
      · have htrue := critSat_func i hlt M hM (fun _ h => nomatch h)
        rw [← hiEq, hfalse] at htrue; cases htrue
    -- Lemma C: One-round shrinking/covering dichotomy from `(u, t, ρ)` over `Δ` holes.
    have hround : ∀ {u t ρ Δ}, StateInv u t ρ → t + Δ ≤ n →
        2 ^ Δ ≤ B.size ∨
        ∃ (v : Nat) (ρ' : List (Fin m × Fin n)),
          StateInv v (t + Δ) ρ' ∧ 2 * (reachPigeons B v).length ≤ (reachPigeons B u).length := by
      intro u t ρ Δ hinv htΔ
      have ⟨huLt, htn, hρM, hρLt, huLev, hwalk⟩ := hinv
      classical
      let holeOf : (r : Nat) → r < n → Fin n := fun r hr => Classical.choose (hσSurj r hr)
      have hholeOf : ∀ (r : Nat) (hr : r < n), σ (holeOf r hr) = r :=
        fun r hr => Classical.choose_spec (hσSurj r hr)
      -- Map each injective `Δ`-tuple `T ∈ injTuples (reachPigeons B u) Δ` to an extended matching
      -- `ρ'` on holes `< t + Δ` and the resulting node `v`.
      have hbuildExt : ∀ (T : List (Fin m)), T.Nodup → T.length = Δ →
          (∀ p ∈ T, p ∈ reachPigeons B u) →
          ∃ (v : Nat) (ρ' : List (Fin m × Fin n)),
            StateInv v (t + Δ) ρ' ∧
            ROBPReach B.nodes u v ∧
            ∀ p ∈ T, p ∈ ρ'.map Prod.fst := by
        intro T hTnd hTlen hTsub
        let holes : List (Fin n) :=
          (List.range Δ).pmap (fun r (hr : t + r < n) => holeOf (t + r) hr)
            (fun r hr => by have := List.mem_range.mp hr; omega)
        have hholesLen : holes.length = Δ := by dsimp only [holes]; rw [List.length_pmap, List.length_range]
        have hholesNd : holes.Nodup := by
          dsimp only [holes]
          refine List.Nodup.pmap ?_ List.nodup_range
          intro r₁ hr₁ r₂ hr₂ heq
          have h1 := hholeOf (t + r₁) hr₁
          have h2 := hholeOf (t + r₂) hr₂
          rw [heq] at h1; omega
        have hholesRank : ∀ j ∈ holes, t ≤ σ j ∧ σ j < t + Δ := by
          intro j hj
          dsimp only [holes] at hj
          obtain ⟨r, hr, rfl⟩ := List.mem_pmap.mp hj
          have hr' := List.mem_range.mp hr
          rw [hholeOf (t + r) (by omega)]
          exact ⟨by omega, by omega⟩
        let E := T.zip holes
        have hEfst : E.map Prod.fst = T := List.map_fst_zip (by omega)
        have hEsnd : E.map Prod.snd = holes := List.map_snd_zip (by omega)
        let ρ' := ρ ++ E
        have hρ'M : IsListMatching ρ' := by
          refine ⟨?_, ?_⟩
          · rw [List.map_append, hEfst]
            refine List.nodup_append.mpr ⟨hρM.1, hTnd, fun a ha b hb heq => ?_⟩
            subst heq; exact hdisj hinv a (hTsub a hb) ha
          · rw [List.map_append, hEsnd]
            refine List.nodup_append.mpr ⟨hρM.2, hholesNd, fun a ha b hb heq => ?_⟩
            subst heq
            obtain ⟨⟨p', a'⟩, hpaρ, haeq⟩ := List.mem_map.mp ha
            dsimp only at haeq; subst a'
            have h1 := hρLt (p', a) hpaρ
            dsimp only at h1
            have h2 := (hholesRank a hb).1
            omega
        have hρ'Lt : ∀ pr ∈ ρ', σ pr.2 < t + Δ := by
          intro pr hpr
          rcases List.mem_append.mp hpr with h1 | h2
          · have := hρLt pr h1; omega
          · exact (hholesRank pr.2 (by rw [← hEsnd]; exact List.mem_map_of_mem h2)).2
        have hagree : ∀ v : Fin (m * n), σ (decodeWphpHole hn v) < t →
            matchAssign ρ' v = matchAssign ρ v := by
          intro v hvLt
          let p' := decodeWphpPigeon hn v
          let j' := decodeWphpHole hn v
          have hv : v = wphpVar m n p' j' := (wphpVar_decode hn v).symm
          rw [hv]
          have hnotE : (p', j') ∉ E := fun hmem => by
            have hjH : j' ∈ holes := by rw [← hEsnd]; exact List.mem_map_of_mem hmem
            have hge := (hholesRank j' hjH).1
            have hvLt' : σ j' < t := hvLt
            omega
          cases h1 : matchAssign ρ (wphpVar m n p' j') with
          | true =>
              exact (matchAssign_var ρ' p' j').mpr
                (List.mem_append_left _ ((matchAssign_var ρ p' j').mp h1))
          | false =>
              cases h2 : matchAssign ρ' (wphpVar m n p' j') with
              | false => rfl
              | true =>
                  rcases List.mem_append.mp ((matchAssign_var ρ' p' j').mp h2) with hρin | hEin
                  · have ht := (matchAssign_var ρ p' j').mpr hρin; rw [h1] at ht; cases ht
                  · exact False.elim (hnotE hEin)
        -- First walk to `t` gives `u`, and walking to `t + Δ` starts from `u`!
        let v := robpWalkUntil hn σ B.nodes (matchAssign ρ') (t + Δ) B.nodes.length (B.nodes.length - 1)
        have hspecV := robpWalkUntil_spec hn σ B.valid (matchAssign ρ') (t + Δ) htΔ
          (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
        -- Show `ROBPReach B.nodes u v`: walking to `t + Δ` passes through `u`!
        have hwalkPass : ∀ (cur fuel : Nat), cur < B.nodes.length → cur < fuel →
            ROBPReach B.nodes
              (robpWalkUntil hn σ B.nodes (matchAssign ρ') t fuel cur)
              (robpWalkUntil hn σ B.nodes (matchAssign ρ') (t + Δ) fuel cur) := by
          intro cur
          induction cur using Nat.strongRecOn with
          | ind cur ihc =>
              intro fuel hcur hlt
              cases fuel with
              | zero => omega
              | succ f =>
                  dsimp only [robpWalkUntil]
                  rcases hget : B.nodes[cur]? with _ | nd
                  · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
                  · cases nd with
                    | sink _ => exact ROBPReach.refl cur
                    | branch var iF iT =>
                        obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at B.valid hget
                        by_cases h1 : t ≤ σ (decodeWphpHole hn var)
                        · simp only [h1, ↓reduceIte]
                          by_cases h2 : t + Δ ≤ σ (decodeWphpHole hn var)
                          · simp only [h2, ↓reduceIte]; exact ROBPReach.refl cur
                          · simp only [h2, ↓reduceIte]
                            cases matchAssign ρ' var with
                            | true =>
                                simp only [↓reduceIte]
                                have hs := robpWalkUntil_spec hn σ B.valid (matchAssign ρ') (t + Δ) htΔ
                                  iT f (Nat.lt_trans hiT hcur) (by omega)
                                exact ROBPReach.stepT (v := 0) hget hs.2.1
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                have hs := robpWalkUntil_spec hn σ B.valid (matchAssign ρ') (t + Δ) htΔ
                                  iF f (Nat.lt_trans hiF hcur) (by omega)
                                exact ROBPReach.stepF (v := 0) hget hs.2.1
                        · have h2 : ¬(t + Δ ≤ σ (decodeWphpHole hn var)) := by omega
                          simp only [h1, h2, ↓reduceIte]
                          cases matchAssign ρ' var with
                          | true =>
                              simp only [↓reduceIte]
                              exact ihc iT hiT f (Nat.lt_trans hiT hcur) (by omega)
                          | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              exact ihc iF hiF f (Nat.lt_trans hiF hcur) (by omega)
        have hspecρ := robpWalkUntil_spec hn σ B.valid (matchAssign ρ) t htn
          (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
        have hwalkT : robpWalkUntil hn σ B.nodes (matchAssign ρ') t B.nodes.length (B.nodes.length - 1) = u := by
          rw [hspecρ.2.2.2.2 (matchAssign ρ') hagree, hwalk]
        have huv : ROBPReach B.nodes u v := by
          have hp := hwalkPass (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
          rwa [hwalkT] at hp
        refine ⟨v, ρ', ⟨hspecV.1, htΔ, hρ'M, hρ'Lt, hspecV.2.2.1, rfl⟩, huv, ?_⟩
        intro p hp
        rw [List.map_append, hEfst]; exact List.mem_append_right _ hp
      -- Now split on Case 1 (some tuple halves `reachPigeons`) vs Case 2 (no tuple halves).
      let A := reachPigeons B u
      have hAnd : A.Nodup := (reachPigeons_nodup_and_le B u).1
      by_cases hcase1 : ∃ T ∈ injTuples A Δ,
          ∃ (v : Nat) (ρ' : List (Fin m × Fin n)),
            StateInv v (t + Δ) ρ' ∧ 2 * (reachPigeons B v).length ≤ A.length
      · obtain ⟨_, _, v, ρ', hinv', hhalf⟩ := hcase1
        exact Or.inr ⟨v, ρ', hinv', hhalf⟩
      · left
        -- Case 2: Every `T ∈ injTuples A Δ` maps to a node `v < B.size` with
        -- `A.length < 2 * (reachPigeons B v).length` and `T` disjoint from `reachPigeons B v`!
        let coveredBy : Nat → List (List (Fin m)) := fun v =>
          (injTuples A Δ).filter fun T =>
            decide (ROBPReach B.nodes u v ∧ A.length < 2 * (reachPigeons B v).length ∧
              ∀ p ∈ T, p ∉ reachPigeons B v)
        have hallIn : ∀ T ∈ injTuples A Δ, ∃ v ∈ List.range B.size, T ∈ coveredBy v := by
          intro T hT
          obtain ⟨hTnd, hTlen, hTsub⟩ := (mem_injTuples_iff hAnd).mp hT
          obtain ⟨v, ρ', hinv', huv, hTinρ'⟩ := hbuildExt T hTnd hTlen hTsub
          have hvLt : v < B.size := hinv'.1
          have hnotHalf : A.length < 2 * (reachPigeons B v).length := by
            by_contra hle
            exact hcase1 ⟨T, hT, v, ρ', hinv', by omega⟩
          have hTdisjV : ∀ p ∈ T, p ∉ reachPigeons B v := fun p hp hpV =>
            hdisj hinv' p hpV (hTinρ' p hp)
          refine ⟨v, List.mem_range.mpr hvLt, List.mem_filter.mpr ⟨hT, decide_eq_true ⟨huv, hnotHalf, hTdisjV⟩⟩⟩
        -- Bound `(coveredBy v).length` for each `v`: `2 ^ Δ * (coveredBy v).length ≤ fallingFact A.length Δ`.
        have hcovBound : ∀ v, 2 ^ Δ * (coveredBy v).length ≤ fallingFact A.length Δ := by
          intro v
          by_cases hgood : ROBPReach B.nodes u v ∧ A.length < 2 * (reachPigeons B v).length
          · let Av := A.filter fun p => decide (p ∉ reachPigeons B v)
            have hAvNd : Av.Nodup := hAnd.filter _
            have hAvSub : ∀ T ∈ coveredBy v, T ∈ injTuples Av Δ := by
              intro T hT
              obtain ⟨hTin, hpred⟩ := List.mem_filter.mp hT
              obtain ⟨_, _, hTdisjV⟩ := of_decide_eq_true hpred
              obtain ⟨hTnd, hTlen, hTsub⟩ := (mem_injTuples_iff hAnd).mp hTin
              exact (mem_injTuples_iff hAvNd).mpr ⟨hTnd, hTlen, fun p hp =>
                List.mem_filter.mpr ⟨hTsub p hp, decide_eq_true (hTdisjV p hp)⟩⟩
            have hleCov : (coveredBy v).length ≤ fallingFact Av.length Δ := by
              rw [← injTuples_length Δ Av hAvNd]
              exact PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
                ((injTuples_nodup Δ A hAnd).filter _) hAvSub
            have hAvLen : 2 * Av.length ≤ A.length := by
              have hpart : A.length = (A.filter fun p => decide (p ∈ reachPigeons B v)).length + Av.length := by
                dsimp only [Av]
                have hgen : ∀ xs : List (Fin m), xs.length =
                    (xs.filter fun p => decide (p ∈ reachPigeons B v)).length +
                    (xs.filter fun p => decide (p ∉ reachPigeons B v)).length := by
                  intro xs
                  induction xs with
                  | nil => simp
                  | cons x xs' ih =>
                      simp only [List.filter_cons, List.length_cons]
                      by_cases h : x ∈ reachPigeons B v <;> simp [h, ih] <;> omega
                exact hgen A
              have hvSubA : (reachPigeons B v).length ≤
                  (A.filter fun p => decide (p ∈ reachPigeons B v)).length :=
                PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
                  (reachPigeons_nodup_and_le B v).1 fun p hp =>
                    List.mem_filter.mpr ⟨reachPigeons_subset_of_reach hn B hgood.1 p hp, decide_eq_true hp⟩
              omega
            exact Nat.le_trans (Nat.mul_le_mul_left _ hleCov) (two_pow_mul_fallingFact_le hAvLen Δ)
          · have hnil : coveredBy v = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro T _
              simp only [decide_eq_true_eq, not_and]
              intro h1 h2 _
              exact hgood ⟨h1, h2⟩
            rw [hnil]; simp
        -- Sum over `v ∈ List.range B.size`:
        have hsumCov : ∀ (vs : List Nat) (ts : List (List (Fin m))),
            ts.Nodup → (∀ T ∈ ts, ∃ v ∈ vs, T ∈ coveredBy v) →
            2 ^ Δ * ts.length ≤ vs.length * fallingFact A.length Δ := by
          intro vs
          induction vs with
          | nil =>
              intro ts _ hcov
              cases ts with
              | nil => simp
              | cons T _ => obtain ⟨_, h, _⟩ := hcov T List.mem_cons_self; cases h
          | cons v rest ih =>
              intro ts htsNd hcov
              let tsV := ts.filter fun T => decide (T ∈ coveredBy v)
              let tsRest := ts.filter fun T => decide (T ∉ coveredBy v)
              have hpart : ts.length = tsV.length + tsRest.length := by
                dsimp only [tsV, tsRest]
                have hgen : ∀ xs : List (List (Fin m)), xs.length =
                    (xs.filter fun T => decide (T ∈ coveredBy v)).length +
                    (xs.filter fun T => decide (T ∉ coveredBy v)).length := by
                  intro xs
                  induction xs with
                  | nil => simp
                  | cons x xs' ihx =>
                      simp only [List.filter_cons, List.length_cons]
                      by_cases h : x ∈ coveredBy v <;> simp [h, ihx] <;> omega
                exact hgen ts
              have hleV : tsV.length ≤ (coveredBy v).length :=
                PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (htsNd.filter _)
                  fun T hT => of_decide_eq_true (List.mem_filter.mp hT).2
              have hVbound : 2 ^ Δ * tsV.length ≤ fallingFact A.length Δ :=
                Nat.le_trans (Nat.mul_le_mul_left _ hleV) (hcovBound v)
              have hRbound := ih tsRest (htsNd.filter _) fun T hT => by
                obtain ⟨h1, h2⟩ := List.mem_filter.mp hT
                have hnotV : T ∉ coveredBy v := of_decide_eq_true h2
                obtain ⟨w, hw, hTw⟩ := hcov T h1
                rcases List.mem_cons.mp hw with rfl | hwr
                · exact False.elim (hnotV hTw)
                · exact ⟨w, hwr, hTw⟩
              rw [hpart, Nat.mul_add, List.length_cons, Nat.succ_mul]
              omega
        have htot := hsumCov (List.range B.size) (injTuples A Δ) (injTuples_nodup Δ A hAnd) hallIn
        rw [injTuples_length Δ A hAnd, List.length_range] at htot
        have hAlen : Δ ≤ A.length := by
          have := hcardGe hinv; dsimp only [A]; omega
        exact Nat.le_of_mul_le_mul_right htot (fallingFact_pos hAlen)
    -- Iterate Lemma C `L := Nat.sqrt n` times with step `Δ := Nat.sqrt n` (`L * Δ ≤ n`).
    let s := Nat.sqrt n
    have hss : s * s ≤ n := Nat.sqrt_le n
    have hiter : ∀ r, r ≤ s →
        2 ^ s ≤ B.size ∨
        ∃ (u : Nat) (ρ : List (Fin m × Fin n)),
          StateInv u (r * s) ρ ∧ 2 ^ r * (reachPigeons B u).length ≤ B.size := by
      intro r
      induction r with
      | zero =>
          intro _
          right
          rw [Nat.zero_mul]
          have hspec0 := robpWalkUntil_spec hn σ B.valid (matchAssign ([] : List (Fin m × Fin n)))
            0 (Nat.zero_le n) (B.nodes.length - 1) B.nodes.length hrootLt (by omega)
          let u₀ := robpWalkUntil hn σ B.nodes (matchAssign ([] : List (Fin m × Fin n)))
            0 B.nodes.length (B.nodes.length - 1)
          refine ⟨u₀, [], ⟨hspec0.1, Nat.zero_le n, ⟨List.nodup_nil, List.nodup_nil⟩,
            fun _ h => (nomatch h), hspec0.2.2.1, rfl⟩, ?_⟩
          simp only [Nat.pow_zero, Nat.one_mul]
          exact (reachPigeons_nodup_and_le B u₀).2
      | succ r ih =>
          intro hr
          rcases ih (by omega) with hdone | ⟨u, ρ, hinv, hpow⟩
          · exact Or.inl hdone
          · have htΔ : r * s + s ≤ n := by
              have : (r + 1) * s ≤ s * s := Nat.mul_le_mul_right s hr
              rw [Nat.succ_mul] at this; omega
            rcases hround hinv htΔ with hdone | ⟨v, ρ', hinv', hhalf⟩
            · exact Or.inl hdone
            · right
              refine ⟨v, ρ', ?_, ?_⟩
              · rw [Nat.succ_mul]; exact hinv'
              · rw [Nat.pow_succ]
                calc 2 ^ r * 2 * (reachPigeons B v).length
                    = 2 ^ r * (2 * (reachPigeons B v).length) := by ring
                  _ ≤ 2 ^ r * (reachPigeons B u).length := Nat.mul_le_mul_left _ hhalf
                  _ ≤ B.size := hpow
    rcases hiter s (Nat.le_refl s) with hdone | ⟨u, ρ, hinv, hpow⟩
    · exact hdone
    · have hpos : 1 ≤ (reachPigeons B u).length := by
        have := hcardGe hinv; omega
      calc 2 ^ s = 2 ^ s * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ s * (reachPigeons B u).length := Nat.mul_le_mul_left _ hpos
        _ ≤ B.size := hpow
  exact ⟨hcore, fun B hord => hcore (searchROBP_fwphp_of_wphp B) hord⟩

/-- **Unconditional Sandwich for Hole-Ordered Regular Resolution on `WPHP^m_n`
(`holeOrdered_searchROBP_wphp_sandwich`):**
For every `n ≥ 4` and `m ≥ 2 ^ bpRadius n`, hole-ordered `SearchROBP` refutations of `wphpCNF m n`
and `fwphpCNF m n` are unconditionally sandwiched between `2 ^ ⌊√n⌋` (for ALL `m`) and
`2 ^ (6 * ⌈√(n · ⌈log₂ n⌉)⌉)`. -/
theorem holeOrdered_searchROBP_wphp_sandwich (m n : Nat) (hn : 4 ≤ n)
    (hm : 2 ^ bpRadius n ≤ m) :
    (∃ B : SearchROBP (wphpCNF m n),
      IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes ∧
      2 ^ Nat.sqrt n ≤ B.size ∧ B.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∀ B : SearchROBP (fwphpCNF m n),
      IsStdHoleOrderedROBP (by omega : 0 < n) B.nodes → 2 ^ Nat.sqrt n ≤ B.size) := by
  obtain ⟨⟨B, hord, hB⟩, _, _⟩ := buss_pitassi_wphp_subexp_ub m n hn hm
  have hlb := holeOrdered_searchROBP_wphp_exp_lb (m := m) (n := n) (by omega)
    (fun j => j.val) (fun j => j.isLt) (fun _ _ h => Fin.ext h)
  exact ⟨⟨B, hord, hlb.2 B hord, hB⟩, hlb.1⟩

/-! ## Section 4: Transparent Scoped Pitassi–Raz (2004) & Razborov (2003) Arbitrary-`m` Bridges -/

/-- Scoped Pitassi–Raz (*Combinatorica* 24(3):503–524, 2004) hypothesis interface for unrestricted
(non-hole-ordered) `RegularResProof` on `fwphpCNF m n` at arbitrary `m`: states that every
unrestricted `RegularResProof (fwphpCNF m n)` has size at least `2 ^ (bpRadius n / c)` for all
`n ≥ n₀` and all `m`. -/
def PitassiRazRegularWPHPBound (c n₀ : Nat) : Prop :=
  ∀ (m n : Nat), n₀ ≤ n → ∀ π : RegularResProof (fwphpCNF m n), 2 ^ (bpRadius n / c) ≤ π.size

/-- **Scoped Tightness Theorem for Unrestricted Regular Resolution
(`pitassi_raz_regularRes_tight_sandwich_of_bound`):**
Assuming `PitassiRazRegularWPHPBound c n₀` (not proved unconditionally here for arbitrary
non-hole-ordered variable orders at `m ≥ n ^ 2`), for every `n ≥ max 4 n₀` and every
`m ≥ 2 ^ bpRadius n`, the `RegularRes` complexity of `wphpCNF m n` is tightly pinned to
`2 ^ Θ(√(n log n))`: between `2 ^ (bpRadius n / c)` and `2 ^ (6 * bpRadius n)`. -/
theorem pitassi_raz_regularRes_tight_sandwich_of_bound (c n₀ : Nat)
    (hPR : PitassiRazRegularWPHPBound c n₀) (m n : Nat) (hn4 : 4 ≤ n) (hn0 : n₀ ≤ n)
    (hm : 2 ^ bpRadius n ≤ m) :
    (∃ π : RegularResProof (wphpCNF m n),
      2 ^ (bpRadius n / c) ≤ π.size ∧ π.size ≤ 2 ^ (6 * bpRadius n)) ∧
    (∀ π : RegularResProof (wphpCNF m n), 2 ^ (bpRadius n / c) ≤ π.size) := by
  have hlbW : ∀ π : RegularResProof (wphpCNF m n), 2 ^ (bpRadius n / c) ≤ π.size := by
    intro π
    obtain ⟨B, hB⟩ := (regularRes_searchROBP_equiv (wphpCNF m n)).1 π
    obtain ⟨π', hπ'⟩ := (regularRes_searchROBP_equiv (fwphpCNF m n)).2 (searchROBP_fwphp_of_wphp B)
    have h1 := hPR m n hn0 π'
    have hsz : π'.size ≤ π.size := by
      have : (searchROBP_fwphp_of_wphp B).size = B.size := rfl
      omega
    exact Nat.le_trans h1 hsz
  obtain ⟨_, ⟨π, hπ⟩, _⟩ := buss_pitassi_wphp_subexp_ub m n hn4 hm
  exact ⟨⟨π, hlbW π, hπ⟩, hlbW⟩

/-- **Scoped Razborov (2003) Arbitrary-`m` Bridge for Regular & DAG Resolution
(`regularRes_wphp_arbitrary_m_lb_of_razborov_core`):**
Assuming `RazborovCoreBound c` (`c ≥ 1`, from `PNP.RazRazborovWPHPDAGResLB`), for every `m`, `n`,
and `r` with `c * r ^ 3 ≤ n`, every `RegularResProof` and `DAGResProof` of `wphpCNF m n` and
`fwphpCNF m n` has size at least `2 ^ r` (`2 ^ Ω(n ^ (1 / 3))`), independent of `m`. -/
theorem regularRes_wphp_arbitrary_m_lb_of_razborov_core (c : Nat) (hc : 1 ≤ c)
    (hcore : RazborovCoreBound c) (m n r : Nat) (hr : c * r ^ 3 ≤ n) :
    (∀ π : RegularResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
    (∀ π : RegularResProof (wphpCNF m n), 2 ^ r ≤ π.size) ∧
    (∀ δ : DAGResProof (wphpCNF m n), 2 ^ r ≤ δ.size) := by
  have h := raz_razborov_wphp_dagRes_exp_lb c hc hcore m n r hr
  exact ⟨fun π => h.1 (regularRes_to_dagRes π), fun π => h.2 (regularRes_to_dagRes π), h.2⟩

end PNP.PitassiRazRegularResWPHPLB
