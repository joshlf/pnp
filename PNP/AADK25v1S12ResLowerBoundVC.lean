/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AADK25v1ProofAnalysisCore

/-!
# Arteche–Atserias–de Rezende–Khaniki ('25): `S¹₂` Vertex-Cover Lower Bounds & Uniform Pudlák Circuits

This module formalizes Sections 5, 7, and 9.0 (plus Appendix B) of:
- Noel Arteche, Albert Atserias, Susanna F. de Rezende, and Erfan Khaniki,
  *"The Proof Analysis Problem"*, *FOCS 2025*,
  `doi:10.1109/focs63196.2025.00133` (open-access preprint `arXiv:2506.16956v1`, 20 June 2025).
- Supporting peer-reviewed foundations: Cook–Pitassi (*Inf. Process. Lett.* 1990,
  `doi:10.1016/0020-0190(90)90141-J`), Pudlák (*Theor. Comput. Sci.* 2003,
  `doi:10.1016/S0304-3975(02)00411-5`), Atserias–Bonet (*Inf. Comput.* 2004,
  `doi:10.1016/j.ic.2003.10.004`), and Atserias–Müller (*J. ACM* 2020,
  `doi:10.1145/3409472`).

## Module Structure

1. **Section 1 (Exact `(VC-1)`–`(VC-4)` Vertex Cover Formula, Definition 5.1):**
   Formalizes `SimpleGraphFin`, `HasVertexCover`, and `vcCNF G k` with the verbatim four clause
   families `(VC-1)`–`(VC-4)` (`(VC-3)` vertex-slot functionality `¬p_{i,j} ∨ ¬p_{i,j'}` for
   `j ≠ j'`, and `(VC-4)` guarded cross-vertex injectivity `¬v_i ∨ ¬v_{i'} ∨ ¬p_{i,j} ∨ ¬p_{i',j}`
   for `i ≠ i'`), proving exact equisatisfiability `vcCNF_sat_iff_hasVertexCover`.
2. **Section 2 (`3SAT ≤_p VC(G_φ, m(n-1))`, Two-Stage Restriction to `fPHP^n_{n-1}`, & `Corollary 5.5`):**
   Formalizes the padded 3-CNF-to-Clique-to-Vertex-Cover reduction (`Lemma 5.3` / Appendix B),
   compiles any `DAGResProof (vcCNF G (m * (n - 1)))` via `restrictRenameProof` directly into
   `DAGResProof (funcPhpCNF (n - 1))` of size `≤ π.size` agnostically of `G` (`Theorem 5.4`), and
   instantiates M1's `AgnosticResLowerBoundGen` (`Corollary 5.5` / `Corollary 5.7`).
3. **Section 3 (`Sat(φ, α)`, Pseudo-Negations `∼φ`, Jeřábek Contraposition, & `φ[2]`):**
   Formalizes `satCNF` (`(Sat-1)`–`(Sat-4)`), `Proposition 2.9`, `pseudoNegCNF` (`Lemma 7.2`),
   constructive Jeřábek contraposition in Resolution (`Lemma 7.3`), `Proposition 9.4`, and
   width-2 extensions `ext2CNF` (`Definition 9.5`).
4. **Section 4 (Uniform Depth-2 Pudlák Circuit `P(φ, α, s)`, `Theorem 7.4`, & `Lemma 9.6`):**
   Constructs the explicit polynomial-size Resolution refutation of `aadkRefCNF F s` for any
   satisfied `F`, encodes the depth-2 fan-in-2 circuit template `(7.6)`–`(7.22)` and Resolution
   verification chain `(7.23)`–`(7.27)` (`Theorem 7.4`), and proves `Lemma 9.6`.
-/

namespace PNP.AADK25v1S12ResLowerBoundVC

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF phpVar phpTotalityClause phpCNF)
open PNP.DAGResolutionWidthSize
open PNP.RRefExponentialLowerBound (clauseSat restrictLit restrictClause restrictRenameProof)
open PNP.AADK25v1ProofAnalysisCore

/-! ## Section 1: Exact `(VC-1)`–`(VC-4)` Vertex Cover Formula (Definition 5.1) -/

section VertexCoverEncoding

/-- Finite simple undirected graph on vertex set `Fin n` with irreflexive symmetric adjacency. -/
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  irrefl : ∀ i : Fin n, adj i i = false
  symm : ∀ i j : Fin n, adj i j = adj j i

/-- Graph `G : SimpleGraphFin n` has a vertex cover of size at most `k` witnessed by a cover
indicator `cover : Fin n → Bool` and an injective slot assignment `slot : Fin n → Fin k` on
covered vertices (`cover i = true`). -/
def HasVertexCover {n : Nat} (G : SimpleGraphFin n) (k : Nat) : Prop :=
  ∃ (cover : Fin n → Bool) (slot : Fin n → Fin k),
    (∀ i i' : Fin n, G.adj i i' = true → cover i = true ∨ cover i' = true) ∧
    (∀ i i' : Fin n, cover i = true → cover i' = true → slot i = slot i' → i = i')

/-- Total propositional variable count `n + n * k` of `VC(G, k)` (`v_1..v_n` plus `p_{i,j}`). -/
def vcVarCount (n k : Nat) : Nat :=
  n + n * k

/-- Vertex membership variable `v_i` in `VC(G, k)`. -/
def vcVarV {n k : Nat} (i : Fin n) : Fin (vcVarCount n k) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (n * k))⟩

/-- Pigeonhole slot variable `p_{i, j}` in `VC(G, k)` for vertex `i : Fin n` and slot `j : Fin k`. -/
def vcVarP {n k : Nat} (i : Fin n) (j : Fin k) : Fin (vcVarCount n k) :=
  ⟨n + (i.val * k + j.val), by
    dsimp only [vcVarCount]
    have h1 : i.val * k + j.val < n * k := by
      calc i.val * k + j.val < i.val * k + k := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ n * k := Nat.mul_le_mul_right k i.isLt
    omega⟩

/-- Injectivity of `vcVarV`. -/
theorem vcVarV_inj {n k : Nat} {i₁ i₂ : Fin n}
    (h : (vcVarV (k := k) i₁) = vcVarV (k := k) i₂) : i₁ = i₂ :=
  Fin.ext (by have h0 := congrArg Fin.val h; exact h0)

/-- Injectivity of `vcVarP`. -/
theorem vcVarP_inj {n k : Nat} {i₁ i₂ : Fin n} {j₁ j₂ : Fin k}
    (h : vcVarP i₁ j₁ = vcVarP i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * k + j₁.val = i₂.val * k + j₂.val := by
    have h0 := congrArg Fin.val h; dsimp only [vcVarP] at h0; omega
  have hi : i₁.val = i₂.val := by
    rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · have : (i₁.val + 1) * k ≤ i₂.val * k := Nat.mul_le_mul_right k hlt
      rw [Nat.add_mul, Nat.one_mul] at this; have := j₁.isLt; omega
    · exact heq
    · have : (i₂.val + 1) * k ≤ i₁.val * k := Nat.mul_le_mul_right k hgt
      rw [Nat.add_mul, Nat.one_mul] at this; have := j₂.isLt; omega
  have hj : j₁.val = j₂.val := by rw [hi] at hv; omega
  exact ⟨Fin.ext hi, Fin.ext hj⟩

/-- Vertex variables `vcVarV` and slot variables `vcVarP` are always disjoint. -/
theorem vcVarV_ne_vcVarP {n k : Nat} (i₁ i₂ : Fin n) (j : Fin k) :
    vcVarV (k := k) i₁ ≠ vcVarP i₂ j := by
  intro h; have h0 := congrArg Fin.val h; dsimp only [vcVarV, vcVarP] at h0
  have := i₁.isLt; omega

/-- `(VC-1)` clauses of Definition 5.1: `¬v_i ∨ ⋁_{j < k} p_{i,j}` for all `i : Fin n`. -/
def vcClauses1 (n k : Nat) : CNF (vcVarCount n k) :=
  (List.finRange n).map fun i =>
    ⟨vcVarV i, false⟩ :: (List.finRange k).map fun j => ⟨vcVarP i j, true⟩

/-- `(VC-2)` clauses of Definition 5.1: `v_i ∨ v_{i'}` for all adjacent `(i, i') ∈ E`. -/
def vcClauses2 {n : Nat} (G : SimpleGraphFin n) (k : Nat) : CNF (vcVarCount n k) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun i' => G.adj i i').map fun i' =>
      [⟨vcVarV i, true⟩, ⟨vcVarV i', true⟩]

/-- `(VC-3)` clauses of Definition 5.1: `¬p_{i,j} ∨ ¬p_{i,j'}` for all `i : Fin n` and
distinct `j, j' : Fin k` (`j ≠ j'`), enforcing single-slot functionality per vertex. -/
def vcClauses3 (n k : Nat) : CNF (vcVarCount n k) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange k).flatMap fun j =>
      ((List.finRange k).filter fun j' => decide (j ≠ j')).map fun j' =>
        [⟨vcVarP i j, false⟩, ⟨vcVarP i j', false⟩]

/-- `(VC-4)` clauses of Definition 5.1: `¬v_i ∨ ¬v_{i'} ∨ ¬p_{i,j} ∨ ¬p_{i',j}` for all
`j : Fin k` and distinct `i, i' : Fin n` (`i ≠ i'`), enforcing guarded cross-vertex injectivity. -/
def vcClauses4 (n k : Nat) : CNF (vcVarCount n k) :=
  (List.finRange k).flatMap fun j =>
    (List.finRange n).flatMap fun i =>
      ((List.finRange n).filter fun i' => decide (i ≠ i')).map fun i' =>
        [⟨vcVarV i, false⟩, ⟨vcVarV i', false⟩, ⟨vcVarP i j, false⟩, ⟨vcVarP i' j, false⟩]

/-- Full Vertex Cover CNF formula `VC(G, k)` (`Definition 5.1`, clauses `(VC-1)`–`(VC-4)`). -/
def vcCNF {n : Nat} (G : SimpleGraphFin n) (k : Nat) : CNF (vcVarCount n k) :=
  vcClauses1 n k ++ vcClauses2 G k ++ vcClauses3 n k ++ vcClauses4 n k

/-- Structural verification of Definition 5.1 `(VC-3)` and `(VC-4)`:
every `(VC-3)` clause has width `2` (functionality `¬p_{i,j} ∨ ¬p_{i,j'}` for `j ≠ j'`) and
every `(VC-4)` clause has width `4` (guarded injectivity `¬v_i ∨ ¬v_{i'} ∨ ¬p_{i,j} ∨ ¬p_{i',j}`
for `i ≠ i'`). -/
theorem vc3_vc4_exact_structure (n k : Nat) :
    (∀ c ∈ vcClauses3 n k, c.length = 2 ∧
      ∃ (i : Fin n) (j j' : Fin k), j ≠ j' ∧ c = [⟨vcVarP i j, false⟩, ⟨vcVarP i j', false⟩]) ∧
    (∀ c ∈ vcClauses4 n k, c.length = 4 ∧
      ∃ (j : Fin k) (i i' : Fin n), i ≠ i' ∧
        c = [⟨vcVarV i, false⟩, ⟨vcVarV i', false⟩, ⟨vcVarP i j, false⟩, ⟨vcVarP i' j, false⟩]) := by
  constructor
  · intro c hc
    obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp h2
    exact ⟨rfl, i, j, j', of_decide_eq_true (List.mem_filter.mp hj').2, rfl⟩
  · intro c hc
    obtain ⟨j, _, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨i', hi', rfl⟩ := List.mem_map.mp h2
    exact ⟨rfl, j, i, i', of_decide_eq_true (List.mem_filter.mp hi').2, rfl⟩

/-- **Exact Equisatisfiability of `VC(G, k)` (`vcCNF_sat_iff_hasVertexCover`):**
For any graph `G : SimpleGraphFin n` and slot budget `k ≥ 1`, `vcCNF G k` is satisfiable if and
only if `G` admits a vertex cover of size at most `k`. -/
theorem vcCNF_sat_iff_hasVertexCover {n k : Nat} (hk : 0 < k) (G : SimpleGraphFin n) :
    (∃ τ : Assignment (vcVarCount n k), CNF.eval (vcCNF G k) τ = true) ↔ HasVertexCover G k := by
  constructor
  · rintro ⟨τ, hτ⟩
    have hev := (CNF.eval_eq_true_iff (vcCNF G k) τ).mp hτ
    have hcover_slot : ∀ i : Fin n, τ (vcVarV i) = true → ∃ j : Fin k, τ (vcVarP i j) = true := by
      intro i hvi
      have hc1 : (⟨vcVarV i, false⟩ :: (List.finRange k).map fun j => ⟨vcVarP i j, true⟩) ∈ vcCNF G k := by
        simp only [vcCNF, List.mem_append]; left; left; left
        exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ τ).mp (hev _ hc1)
      rcases List.mem_cons.mp hlt_mem with rfl | htail
      · simp [Lit.eval, hvi] at hlt_ev
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail
        exact ⟨j, by simpa [Lit.eval] using hlt_ev⟩
    classical
    refine ⟨fun i => τ (vcVarV i),
      fun i => if h : τ (vcVarV i) = true then (hcover_slot i h).choose else ⟨0, hk⟩, ?_, ?_⟩
    · intro i i' hadj
      have hc2 : [⟨vcVarV (k := k) i, true⟩, ⟨vcVarV (k := k) i', true⟩] ∈ vcCNF G k := by
        simp only [vcCNF, List.mem_append]; left; left; right
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨i', List.mem_filter.mpr ⟨List.mem_finRange i', hadj⟩, rfl⟩⟩
      obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ τ).mp (hev _ hc2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt_mem
      rcases hlt_mem with rfl | rfl
      · exact Or.inl (by simpa [Lit.eval] using hlt_ev)
      · exact Or.inr (by simpa [Lit.eval] using hlt_ev)
    · intro i i' hi hi' hslot
      simp only [hi, hi', ↓reduceDIte] at hslot
      set j := (hcover_slot i hi).choose
      have hp1 : τ (vcVarP i j) = true := (hcover_slot i hi).choose_spec
      have hp2 : τ (vcVarP i' j) = true := hslot ▸ (hcover_slot i' hi').choose_spec
      by_contra hne
      have hc4 : [⟨vcVarV i, false⟩, ⟨vcVarV i', false⟩,
          ⟨vcVarP i j, false⟩, ⟨vcVarP i' j, false⟩] ∈ vcCNF G k := by
        simp only [vcCNF, List.mem_append]; right
        exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
          List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
            List.mem_map.mpr ⟨i', List.mem_filter.mpr ⟨List.mem_finRange i', decide_eq_true hne⟩, rfl⟩⟩⟩
      obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ τ).mp (hev _ hc4)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt_mem
      rcases hlt_mem with rfl | rfl | rfl | rfl
      · simp [Lit.eval, hi] at hlt_ev
      · simp [Lit.eval, hi'] at hlt_ev
      · simp [Lit.eval, hp1] at hlt_ev
      · simp [Lit.eval, hp2] at hlt_ev
  · rintro ⟨cover, slot, hedge, hinj⟩
    let τ : Assignment (vcVarCount n k) := fun v =>
      if h : v.val < n then cover ⟨v.val, h⟩
      else
        let idx := v.val - n
        have hi : idx / k < n := by
          have hv := v.isLt; dsimp only [vcVarCount] at hv
          exact (Nat.div_lt_iff_lt_mul hk).mpr (by omega)
        let i : Fin n := ⟨idx / k, hi⟩
        let j : Fin k := ⟨idx % k, Nat.mod_lt idx hk⟩
        cover i && decide (slot i = j)
    have hτV : ∀ i : Fin n, τ (vcVarV i) = cover i := by
      intro i; dsimp only [τ, vcVarV]; simp [i.isLt]
    have hτP : ∀ (i : Fin n) (j : Fin k), τ (vcVarP i j) = (cover i && decide (slot i = j)) := by
      intro i j; dsimp only [τ, vcVarP]
      have hge : ¬ (n + (i.val * k + j.val) < n) := by omega
      simp only [hge, ↓reduceDIte]
      have hdiv : (n + (i.val * k + j.val) - n) / k = i.val := by
        rw [Nat.add_sub_cancel_left, Nat.mul_comm i.val k, Nat.mul_add_div hk,
          Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (n + (i.val * k + j.val) - n) % k = j.val := by
        rw [Nat.add_sub_cancel_left, Nat.mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hi_eq : (⟨(n + (i.val * k + j.val) - n) / k, by
        have hv := (vcVarP i j).isLt; dsimp only [vcVarCount, vcVarP] at hv
        exact (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩ : Fin n) = i := Fin.ext hdiv
      have hj_eq : (⟨(n + (i.val * k + j.val) - n) % k, Nat.mod_lt _ hk⟩ : Fin k) = j :=
        Fin.ext hmod
      rw [hi_eq, hj_eq]
    refine ⟨τ, (CNF.eval_eq_true_iff (vcCNF G k) τ).mpr fun c hc => ?_⟩
    simp only [vcCNF, List.mem_append] at hc
    rcases hc with ((hc1 | hc2) | hc3) | hc4
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc1
      cases hci : cover i with
      | false =>
          refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarV i, false⟩, List.mem_cons_self, ?_⟩
          simp [Lit.eval, hτV, hci]
      | true =>
          refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarP i (slot i), true⟩,
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨slot i, List.mem_finRange _, rfl⟩), ?_⟩
          simp [Lit.eval, hτP, hci]
    · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc2
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp h1
      rcases hedge i i' (List.mem_filter.mp hi').2 with hci | hci'
      · refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarV i, true⟩, by simp, ?_⟩
        simp [Lit.eval, hτV, hci]
      · refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarV i', true⟩, by simp, ?_⟩
        simp [Lit.eval, hτV, hci']
    · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc3
      obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp h2
      have hne : j ≠ j' := of_decide_eq_true (List.mem_filter.mp hj').2
      by_cases hsj : slot i = j
      · have hne' : slot i ≠ j' := hsj ▸ hne
        refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarP i j', false⟩, by simp, ?_⟩
        simp [Lit.eval, hτP, hne']
      · refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarP i j, false⟩, by simp, ?_⟩
        simp [Lit.eval, hτP, hsj]
    · obtain ⟨j, _, h1⟩ := List.mem_flatMap.mp hc4
      obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp h2
      have hne : i ≠ i' := of_decide_eq_true (List.mem_filter.mp hi').2
      cases hci : cover i with
      | false =>
          refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarV i, false⟩, by simp, ?_⟩
          simp [Lit.eval, hτV, hci]
      | true =>
          cases hci' : cover i' with
          | false =>
              refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarV i', false⟩, by simp, ?_⟩
              simp [Lit.eval, hτV, hci']
          | true =>
              by_cases hs1 : slot i = j
              · have hs2 : slot i' ≠ j := fun h => hne (hinj i i' hci hci' (hs1.trans h.symm))
                refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarP i' j, false⟩, by simp, ?_⟩
                simp [Lit.eval, hτP, hs2]
              · refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨vcVarP i j, false⟩, by simp, ?_⟩
                simp [Lit.eval, hτP, hs1]

end VertexCoverEncoding

/-! ## Section 2: `Lemma 5.3` (`3SAT ≤_p VC`), Two-Stage Restriction to `fPHP^n_{n-1}`, & `Thm 5.4` -/

section S12VCAndCookPitassi

/-- A 3-CNF clause over `n` variables storing three literals `(ℓ₁, ℓ₂, ℓ₃)`. -/
structure Clause3 (n : Nat) where
  l1 : Lit n
  l2 : Lit n
  l3 : Lit n
  deriving DecidableEq, Repr

/-- Evaluate a `Clause3` under assignment `α`. -/
def Clause3.eval {n : Nat} (C : Clause3 n) (α : Assignment n) : Bool :=
  C.l1.eval α || C.l2.eval α || C.l3.eval α

/-- A 3-CNF formula over `n` variables. -/
abbrev CNF3 (n : Nat) := List (Clause3 n)

/-- Evaluate a `CNF3` formula under assignment `α`. -/
def evalCNF3 {n : Nat} (φ : CNF3 n) (α : Assignment n) : Bool :=
  φ.all fun C => C.eval α

/-- Convert a `CNF3 n` to a standard `CNF n`. -/
def CNF3.toCNF {n : Nat} (φ : CNF3 n) : CNF n :=
  φ.map fun C => [C.l1, C.l2, C.l3]

/-- Exact evaluation equivalence between `evalCNF3` and `CNF.eval φ.toCNF`. -/
theorem evalCNF3_eq_toCNF {n : Nat} (φ : CNF3 n) (α : Assignment n) :
    evalCNF3 φ α = CNF.eval φ.toCNF α := by
  induction φ with
  | nil => rfl
  | cons C rest ih =>
      simp only [evalCNF3, CNF3.toCNF, CNF.eval, List.all_cons, List.map_cons, Clause.eval,
        Clause3.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc] at ih ⊢
      rw [ih]

/-- Appendix B Equation `(B.1)` clause padding: weakens a 3-CNF clause `(ℓ₁, ℓ₂, ℓ₃)` to width `n`
(`r = 0 ↦ ℓ₂`, `r = 1 ↦ ℓ₃`, `2 ≤ r < n ↦ ℓ₁`). -/
def pad3ClauseToN {n : Nat} (C : Clause3 n) (r : Fin n) : Lit n :=
  if r.val = 0 then C.l2 else if r.val = 1 then C.l3 else C.l1

/-- Two literals are complementary (`x` and `¬x` on the same variable). -/
def litsComplementary {n : Nat} (a b : Lit n) : Bool :=
  decide (a.var = b.var ∧ a.sign ≠ b.sign)

/-- Vertex pair encoding `(c, r) ↦ c * n + r` in `Fin (m * n)`. -/
def blockVert {m n : Nat} (c : Fin m) (r : Fin n) : Fin (m * n) :=
  ⟨c.val * n + r.val, by
    calc c.val * n + r.val < c.val * n + n := Nat.add_lt_add_left r.isLt _
      _ = (c.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n c.isLt⟩

/-- Appendix B graph `G_φ = complement(K)` on `m * n` vertices (`3 ≤ n`): distinct vertices
`(c₁, r₁) ≠ (c₂, r₂)` are adjacent in `G_φ` iff they lie in the same clause block (`c₁ = c₂`) OR
their padded literals are complementary. -/
def satToVCGraph {n : Nat} (hn : 3 ≤ n) (φ : CNF3 n) : SimpleGraphFin (φ.length * n) where
  adj u v :=
    if u = v then false
    else
      let c₁ := u.val / n
      let r₁ : Fin n := ⟨u.val % n, Nat.mod_lt _ (by omega)⟩
      let c₂ := v.val / n
      let r₂ : Fin n := ⟨v.val % n, Nat.mod_lt _ (by omega)⟩
      if hc₁ : c₁ < φ.length then
        if hc₂ : c₂ < φ.length then
          decide (c₁ = c₂) || litsComplementary (pad3ClauseToN φ[c₁] r₁) (pad3ClauseToN φ[c₂] r₂)
        else false
      else false
  irrefl u := by simp
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      have hn0 : 0 < n := by omega
      have hc₁ : u.val / n < φ.length := (Nat.div_lt_iff_lt_mul hn0).mpr u.isLt
      have hc₂ : v.val / n < φ.length := (Nat.div_lt_iff_lt_mul hn0).mpr v.isLt
      simp only [hc₁, hc₂, ↓reduceDIte]
      congr 1
      · simp [eq_comm]
      · simp only [litsComplementary]; congr 1
        exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, Ne.symm h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, Ne.symm h2⟩⟩

/-- **Lemma 5.3 / Appendix B (`aadk25_lemma_5_3_3sat_iff_vc`):**
For every `3 ≤ n` and every `3`-CNF formula `φ : CNF3 n` with `m := φ.length` clauses, `φ` is
satisfiable if and only if `satToVCGraph hn φ` has a vertex cover of size `m * (n - 1)`. -/
theorem aadk25_lemma_5_3_3sat_iff_vc {n : Nat} (hn : 3 ≤ n) (φ : CNF3 n) :
    (∃ α : Assignment n, evalCNF3 φ α = true) ↔
      HasVertexCover (satToVCGraph hn φ) (φ.length * (n - 1)) := by
  have hn0 : 0 < n := by omega
  have hdiv_bv : ∀ (c : Fin φ.length) (r : Fin n),
      (blockVert c r).val / n = c.val ∧ (blockVert c r).val % n = r.val := by
    intro c r; dsimp only [blockVert]
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  constructor
  · rintro ⟨α, hα⟩
    have hsatC : ∀ c : Fin φ.length, ∃ r : Fin n, (pad3ClauseToN φ[c.val] r).eval α = true := by
      intro c
      have hc := List.all_eq_true.mp hα φ[c.val] (List.getElem_mem c.isLt)
      dsimp only [Clause3.eval] at hc
      rcases Bool.or_eq_true_iff.mp hc with h12 | h3
      · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
        · exact ⟨⟨2, by omega⟩, by simp [pad3ClauseToN, h1]⟩
        · exact ⟨⟨0, by omega⟩, by simp [pad3ClauseToN, h2]⟩
      · exact ⟨⟨1, by omega⟩, by simp [pad3ClauseToN, h3]⟩
    classical
    let wit : Fin φ.length → Fin n := fun c => (hsatC c).choose
    have hwit : ∀ c : Fin φ.length, (pad3ClauseToN φ[c.val] (wit c)).eval α = true :=
      fun c => (hsatC c).choose_spec
    let cover : Fin (φ.length * n) → Bool := fun u =>
      let c : Fin φ.length := ⟨u.val / n, (Nat.div_lt_iff_lt_mul hn0).mpr u.isLt⟩
      decide (u.val % n ≠ (wit c).val)
    let slot : Fin (φ.length * n) → Fin (φ.length * (n - 1)) := fun u =>
      let c : Fin φ.length := ⟨u.val / n, (Nat.div_lt_iff_lt_mul hn0).mpr u.isLt⟩
      let r := u.val % n
      let off := if r < (wit c).val then r else r - 1
      ⟨c.val * (n - 1) + off, by
        have hrm : r < n := Nat.mod_lt _ hn0
        have hoff : off < n - 1 := by
          dsimp only [off]; split_ifs with hlt
          · have := (wit c).isLt; omega
          · omega
        calc c.val * (n - 1) + off < c.val * (n - 1) + (n - 1) := Nat.add_lt_add_left hoff _
          _ = (c.val + 1) * (n - 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ φ.length * (n - 1) := Nat.mul_le_mul_right _ c.isLt⟩
    refine ⟨cover, slot, ?_, ?_⟩
    · intro u v hadj
      dsimp only [satToVCGraph] at hadj
      by_cases huv : u = v
      · simp [huv] at hadj
      · simp only [huv, ↓reduceIte] at hadj
        have hc₁ : u.val / n < φ.length := (Nat.div_lt_iff_lt_mul hn0).mpr u.isLt
        have hc₂ : v.val / n < φ.length := (Nat.div_lt_iff_lt_mul hn0).mpr v.isLt
        simp only [hc₁, hc₂, ↓reduceDIte, Bool.or_eq_true] at hadj
        by_contra hboth
        rw [not_or] at hboth
        have huF : u.val % n = (wit ⟨u.val / n, hc₁⟩).val := by
          have := hboth.1; dsimp only [cover] at this; simp at this; exact this
        have hvF : v.val % n = (wit ⟨v.val / n, hc₂⟩).val := by
          have := hboth.2; dsimp only [cover] at this; simp at this; exact this
        rcases hadj with hceq | hcomp
        · have heqC : u.val / n = v.val / n := of_decide_eq_true hceq
          have hfin : (⟨u.val / n, hc₁⟩ : Fin φ.length) = ⟨v.val / n, hc₂⟩ := Fin.ext heqC
          have hmodEq : u.val % n = v.val % n := by rw [huF, hvF, hfin]
          have hu_eq : u.val = n * (u.val / n) + u.val % n := (Nat.div_add_mod u.val n).symm
          have hv_eq : v.val = n * (v.val / n) + v.val % n := (Nat.div_add_mod v.val n).symm
          exact huv (Fin.ext (by rw [hu_eq, hv_eq, heqC, hmodEq]))
        · obtain ⟨hvar, hsign⟩ := of_decide_eq_true hcomp
          have h1 := hwit ⟨u.val / n, hc₁⟩
          have h2 := hwit ⟨v.val / n, hc₂⟩
          have hr1 : (⟨u.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = wit ⟨u.val / n, hc₁⟩ := Fin.ext huF
          have hr2 : (⟨v.val % n, Nat.mod_lt _ hn0⟩ : Fin n) = wit ⟨v.val / n, hc₂⟩ := Fin.ext hvF
          rw [← hr1] at h1; rw [← hr2] at h2
          dsimp only [Lit.eval] at h1 h2
          rw [hvar] at h1
          have hb1 : α (pad3ClauseToN φ[v.val / n] ⟨v.val % n, Nat.mod_lt _ hn0⟩).var =
              (pad3ClauseToN φ[u.val / n] ⟨u.val % n, Nat.mod_lt _ hn0⟩).sign := by
            simpa using h1
          have hb2 : α (pad3ClauseToN φ[v.val / n] ⟨v.val % n, Nat.mod_lt _ hn0⟩).var =
              (pad3ClauseToN φ[v.val / n] ⟨v.val % n, Nat.mod_lt _ hn0⟩).sign := by
            simpa using h2
          exact hsign (hb1.symm.trans hb2)
    · intro u v hu hv hsl
      have hn1 : 0 < n - 1 := by omega
      have hu_c : u.val / n < φ.length := (Nat.div_lt_iff_lt_mul hn0).mpr u.isLt
      have hv_c : v.val / n < φ.length := (Nat.div_lt_iff_lt_mul hn0).mpr v.isLt
      have hu_ne : u.val % n ≠ (wit ⟨u.val / n, hu_c⟩).val := of_decide_eq_true hu
      have hv_ne : v.val % n ≠ (wit ⟨v.val / n, hv_c⟩).val := of_decide_eq_true hv
      have hsl_val := congrArg Fin.val hsl
      dsimp only [slot] at hsl_val
      set offU := if u.val % n < (wit ⟨u.val / n, hu_c⟩).val then u.val % n else u.val % n - 1
      set offV := if v.val % n < (wit ⟨v.val / n, hv_c⟩).val then v.val % n else v.val % n - 1
      have hoffU : offU < n - 1 := by
        dsimp only [offU]; split_ifs with hlt
        · have := (wit ⟨u.val / n, hu_c⟩).isLt; omega
        · have := Nat.mod_lt u.val hn0; omega
      have hoffV : offV < n - 1 := by
        dsimp only [offV]; split_ifs with hlt
        · have := (wit ⟨v.val / n, hv_c⟩).isLt; omega
        · have := Nat.mod_lt v.val hn0; omega
      have hcEq : u.val / n = v.val / n := by
        rcases Nat.lt_trichotomy (u.val / n) (v.val / n) with hlt | heq | hgt
        · have : (u.val / n + 1) * (n - 1) ≤ (v.val / n) * (n - 1) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        · exact heq
        · have : (v.val / n + 1) * (n - 1) ≤ (u.val / n) * (n - 1) := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hoffEq : offU = offV := by rw [hcEq] at hsl_val; omega
      have hwEq : (wit ⟨u.val / n, hu_c⟩).val = (wit ⟨v.val / n, hv_c⟩).val := by
        congr 1; exact congrArg wit (Fin.ext hcEq)
      have hmodEq : u.val % n = v.val % n := by
        dsimp only [offU, offV] at hoffEq
        split_ifs at hoffEq <;> omega
      have hu_eq : u.val = n * (u.val / n) + u.val % n := (Nat.div_add_mod u.val n).symm
      have hv_eq : v.val = n * (v.val / n) + v.val % n := (Nat.div_add_mod v.val n).symm
      exact Fin.ext (by rw [hu_eq, hv_eq, hcEq, hmodEq])
  · rintro ⟨cover, slot, hedge, hinj⟩
    -- Every clause block c has at most 1 uncovered vertex, and total covered vertices ≤ m*(n-1),
    -- so EVERY clause block c has at least 1 uncovered vertex w c!
    have hex_uncov : ∀ c : Fin φ.length, ∃ r : Fin n, cover (blockVert c r) = false := by
      by_contra hnot_all
      have hex_full : ∃ c₀ : Fin φ.length, ∀ r : Fin n, cover (blockVert c₀ r) = true := by
        by_contra hno
        apply hnot_all; intro c
        by_contra hno_r
        apply hno; refine ⟨c, fun r => ?_⟩
        cases hc : cover (blockVert c r) with
        | true => rfl
        | false => exact False.elim (hno_r ⟨r, hc⟩)
      obtain ⟨c₀, hc₀⟩ := hex_full
      -- Count covered vertices across all blocks: ≥ m*(n-1) + 1, contradicting injective slot into m*(n-1)
      let covList := (List.finRange (φ.length * n)).filter cover
      have hcov_le : covList.length ≤ φ.length * (n - 1) := by
        have hnd : (covList.map slot).Nodup := by
          refine List.Nodup.map_on ?_ ((List.nodup_finRange _).filter _)
          intro x hx y hy hxy
          exact hinj x y (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2 hxy
        have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
          (covList.map slot) (List.finRange (φ.length * (n - 1))) hnd (fun _ _ => List.mem_finRange _)
        rw [List.length_map, List.length_finRange] at hle; exact hle
      have hblock_ge : ∀ c : Fin φ.length,
          n - 1 ≤ ((List.finRange n).filter fun r => cover (blockVert c r)).length := by
        intro c
        have hsplit : ∀ L : List (Fin n),
            (L.filter fun r => cover (blockVert c r)).length +
            (L.filter fun r => !cover (blockVert c r)).length = L.length := by
          intro L
          induction L with
          | nil => rfl
          | cons a as ih =>
              cases hcv : cover (blockVert c a)
              · simp only [List.filter_cons, hcv, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                  List.length_cons]; omega
              · simp only [List.filter_cons, hcv, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
                  List.length_cons]; omega
        have hsplit_n := hsplit (List.finRange n)
        have hunc : ((List.finRange n).filter fun r => !cover (blockVert c r)).length ≤ 1 := by
          by_contra hge2
          have hge : 2 ≤ ((List.finRange n).filter fun r => !cover (blockVert c r)).length := by omega
          cases hfl : (List.finRange n).filter (fun r => !cover (blockVert c r)) with
          | nil => rw [hfl] at hge; simp at hge
          | cons r₁ rest =>
              cases hrest : rest with
              | nil => rw [hfl, hrest] at hge; simp at hge
              | cons r₂ _ =>
                  have hnd := ((List.nodup_finRange n).filter (fun r => !cover (blockVert c r)))
                  rw [hfl, hrest] at hnd
                  have hne : r₁ ≠ r₂ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
                  have hr₁ : cover (blockVert c r₁) = false := by
                    have hmem : r₁ ∈ (List.finRange n).filter (fun r => !cover (blockVert c r)) := by
                      rw [hfl]; exact List.mem_cons_self
                    simpa using (List.mem_filter.mp hmem).2
                  have hr₂ : cover (blockVert c r₂) = false := by
                    have hmem : r₂ ∈ (List.finRange n).filter (fun r => !cover (blockVert c r)) := by
                      rw [hfl, hrest]; exact List.mem_cons_of_mem _ List.mem_cons_self
                    simpa using (List.mem_filter.mp hmem).2
                  have hadj : (satToVCGraph hn φ).adj (blockVert c r₁) (blockVert c r₂) = true := by
                    have hneV : blockVert c r₁ ≠ blockVert c r₂ := by
                      intro heq; have h2 := congrArg (fun x => x.val % n) heq
                      rw [(hdiv_bv c r₁).2, (hdiv_bv c r₂).2] at h2; exact hne (Fin.ext h2)
                    dsimp only [satToVCGraph]
                    simp only [hneV, ↓reduceIte, (hdiv_bv c r₁).1, (hdiv_bv c r₂).1, c.isLt, ↓reduceDIte]
                    simp
                  rcases hedge _ _ hadj with h1 | h2
                  · rw [hr₁] at h1; cases h1
                  · rw [hr₂] at h2; cases h2
        rw [List.length_finRange] at hsplit_n; omega
      have hblock_full : ((List.finRange n).filter fun r => cover (blockVert c₀ r)).length = n := by
        have : (List.finRange n).filter (fun r => cover (blockVert c₀ r)) = List.finRange n :=
          List.filter_eq_self.mpr fun r _ => hc₀ r
        rw [this, List.length_finRange]
      -- Flatten covered vertices across blocks: disjoint union embeds into covList
      let flatCov : List (Fin (φ.length * n)) :=
        (List.finRange φ.length).flatMap fun c =>
          ((List.finRange n).filter fun r => cover (blockVert c r)).map (blockVert c)
      have hflat_nd : flatCov.Nodup := by
        refine List.nodup_flatMap.mpr ⟨fun c _ => ?_, ?_⟩
        · refine List.Nodup.map ?_ ((List.nodup_finRange n).filter _)
          intro r₁ r₂ heq
          have h2 := congrArg (fun x => x.val % n) heq
          rw [(hdiv_bv c r₁).2, (hdiv_bv c r₂).2] at h2; exact Fin.ext h2
        · refine List.Pairwise.imp_of_mem (fun {c₁ c₂} _ _ hne x hx₁ hx₂ => ?_) (List.nodup_finRange _)
          obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx₁
          obtain ⟨r₂, _, heq⟩ := List.mem_map.mp hx₂
          have h1 := congrArg (fun u => u.val / n) heq
          rw [(hdiv_bv c₁ r₁).1, (hdiv_bv c₂ r₂).1] at h1
          exact hne (Fin.ext h1.symm)
      have hflat_sub : ∀ u ∈ flatCov, u ∈ covList := by
        intro u hu
        obtain ⟨c, _, hu1⟩ := List.mem_flatMap.mp hu
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu1
        exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hr).2⟩
      have hflat_le := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset flatCov covList hflat_nd hflat_sub
      have hflat_len : φ.length * (n - 1) + 1 ≤ flatCov.length := by
        have hsum_eq : flatCov.length =
            ((List.finRange φ.length).map fun c =>
              ((List.finRange n).filter fun r => cover (blockVert c r)).length).sum := by
          dsimp only [flatCov]; rw [List.length_flatMap]; congr 1
          exact List.map_congr_left fun c _ => List.length_map _
        rw [hsum_eq]
        have hsum_ge : ∀ (L : List (Fin φ.length)) (f : Fin φ.length → Nat),
            (∀ c ∈ L, n - 1 ≤ f c) → L.length * (n - 1) ≤ (L.map f).sum := by
          intro L f hge
          induction L with
          | nil => simp
          | cons b bs ihb =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              have hb := hge b List.mem_cons_self
              have hbs := ihb (fun x hx => hge x (List.mem_cons_of_mem _ hx))
              rw [Nat.add_mul, Nat.one_mul]; omega
        have haux : ∀ (L : List (Fin φ.length)) (f : Fin φ.length → Nat),
            (∀ c ∈ L, n - 1 ≤ f c) → c₀ ∈ L → f c₀ = n → L.length * (n - 1) + 1 ≤ (L.map f).sum := by
          intro L f hge hmem hfull
          induction L with
          | nil => cases hmem
          | cons a as ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              rcases List.mem_cons.mp hmem with rfl | hrest
              · have hrest_ge := hsum_ge as f (fun x hx => hge x (List.mem_cons_of_mem _ hx))
                rw [hfull, Nat.add_mul, Nat.one_mul]; omega
              · have ha := hge a List.mem_cons_self
                have hi := ih (fun x hx => hge x (List.mem_cons_of_mem _ hx)) hrest
                rw [Nat.add_mul, Nat.one_mul]; omega
        have hres := haux (List.finRange φ.length)
          (fun c => ((List.finRange n).filter fun r => cover (blockVert c r)).length)
          (fun c _ => hblock_ge c) (List.mem_finRange c₀) hblock_full
        rw [List.length_finRange] at hres; exact hres
      omega
    classical
    let wit : Fin φ.length → Fin n := fun c => (hex_uncov c).choose
    have hwit : ∀ c : Fin φ.length, cover (blockVert c (wit c)) = false :=
      fun c => (hex_uncov c).choose_spec
    let α : Assignment n := fun i =>
      (List.finRange φ.length).any fun c =>
        let ℓ := pad3ClauseToN φ[c.val] (wit c)
        decide (ℓ.var = i ∧ ℓ.sign = true)
    refine ⟨α, List.all_eq_true.mpr fun C hC => ?_⟩
    obtain ⟨cIdx, hcIdx, rfl⟩ := List.mem_iff_getElem.mp hC
    let c : Fin φ.length := ⟨cIdx, hcIdx⟩
    let ℓ := pad3ClauseToN φ[c.val] (wit c)
    have hℓ_true : ℓ.eval α = true := by
      cases hsgn : ℓ.sign with
      | true =>
          have hαv : α ℓ.var = true := by
            dsimp only [α]
            exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, decide_eq_true ⟨rfl, hsgn⟩⟩
          simp [Lit.eval, hαv, hsgn]
      | false =>
          have hαv : α ℓ.var = false := by
            by_contra hne
            have ht : α ℓ.var = true := by cases h : α ℓ.var <;> simp_all
            obtain ⟨c', _, hc'⟩ := List.any_eq_true.mp ht
            obtain ⟨hvar', hsgn'⟩ := of_decide_eq_true hc'
            have hneV : blockVert c (wit c) ≠ blockVert c' (wit c') := by
              intro heq
              have hc_eq : c = c' := Fin.ext (by
                have h1 := congrArg (fun u => u.val / n) heq
                rw [(hdiv_bv c _).1, (hdiv_bv c' _).1] at h1; exact h1)
              subst hc_eq; rw [hsgn] at hsgn'; cases hsgn'
            have hadj : (satToVCGraph hn φ).adj (blockVert c (wit c)) (blockVert c' (wit c')) = true := by
              dsimp only [satToVCGraph]
              simp only [hneV, ↓reduceIte, (hdiv_bv c _).1, (hdiv_bv c' _).1, c.isLt, c'.isLt, ↓reduceDIte]
              rw [Bool.or_eq_true]; right
              have hr1 : (⟨(blockVert c (wit c)).val % n, Nat.mod_lt _ hn0⟩ : Fin n) = wit c :=
                Fin.ext (hdiv_bv c _).2
              have hr2 : (⟨(blockVert c' (wit c')).val % n, Nat.mod_lt _ hn0⟩ : Fin n) = wit c' :=
                Fin.ext (hdiv_bv c' _).2
              rw [hr1, hr2]; exact decide_eq_true ⟨hvar'.symm, by rw [hsgn, hsgn']; decide⟩
            rcases hedge _ _ hadj with h1 | h2
            · rw [hwit c] at h1; cases h1
            · rw [hwit c'] at h2; cases h2
          simp [Lit.eval, hαv, hsgn]
    dsimp only [Clause3.eval, ℓ, c, pad3ClauseToN] at hℓ_true ⊢
    split_ifs at hℓ_true <;> simp [hℓ_true]

/-- Functional Pigeonhole Principle CNF `fPHP(k + 1, k)` over `(k + 1) * k` variables:
pigeon totality (`phpTotalityClause`), single-hole functionality (`(PHP-2)`), and hole injectivity
for all distinct pigeons `r₁ ≠ r₂` (`(PHP-3)`). -/
def funcPhpCNF (k : Nat) : CNF ((k + 1) * k) :=
  (List.finRange (k + 1)).map (phpTotalityClause k) ++
  ((List.finRange (k + 1)).flatMap fun r =>
    (List.finRange k).flatMap fun j =>
      ((List.finRange k).filter fun j' => decide (j ≠ j')).map fun j' =>
        [⟨phpVar k r j, false⟩, ⟨phpVar k r j', false⟩]) ++
  ((List.finRange k).flatMap fun j =>
    (List.finRange (k + 1)).flatMap fun r =>
      ((List.finRange (k + 1)).filter fun r' => decide (r ≠ r')).map fun r' =>
        [⟨phpVar k r j, false⟩, ⟨phpVar k r' j, false⟩])

/-- Every clause of standard `phpCNF k` is contained in `funcPhpCNF k`, hence `funcPhpCNF k` is
unconditionally unsatisfiable. -/
theorem funcPhpCNF_unsat (k : Nat) : CNF.Unsatisfiable (funcPhpCNF k) := by
  intro τ
  have hphp := PNP.PigeonholeTreeResolution.phpCNF_unsat k τ
  by_contra hne
  have htrue : CNF.eval (funcPhpCNF k) τ = true := by cases h : CNF.eval (funcPhpCNF k) τ <;> simp_all
  have hev := (CNF.eval_eq_true_iff _ τ).mp htrue
  have hsat : CNF.eval (phpCNF k) τ = true := by
    refine (CNF.eval_eq_true_iff _ τ).mpr fun c hc => ?_
    apply hev
    simp only [phpCNF, List.mem_append] at hc
    simp only [funcPhpCNF, List.mem_append]
    rcases hc with h1 | h2
    · exact Or.inl (Or.inl h1)
    · obtain ⟨i₁, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨i₂, hi₂, h4⟩ := List.mem_flatMap.mp h3
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h4
      have hlt_i : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi₂).2
      have hne' : i₁ ≠ i₂ := fun heq => Nat.lt_irrefl i₁.val (by rw [← heq] at hlt_i; exact hlt_i)
      right
      exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
        List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁,
          List.mem_map.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hne'⟩, rfl⟩⟩⟩
  rw [hsat] at hphp; cases hphp

/-- **Theorem 5.4 Two-Stage Restriction (`aadk25_theorem_5_4_vc_restricts_to_fphp`):**
For EVERY `m ≥ 1`, `k ≥ 1` (`n = k + 1`), and EVERY graph `G : SimpleGraphFin (m * (k + 1))`
(completely agnostic to whether `G` has a vertex cover!), the two-stage restriction
- `ρ : v_i ↦ 1`,
- `ρ' : p_{c*(k+1) + r, c'*k + r'} ↦ 0` (`c ≠ c'`) and `↦ p_{r, r'}` (`c = c'`)
compiles any `DAGResProof (vcCNF G (m * k))` into a `DAGResProof (funcPhpCNF k)` of size `≤ π.size`. -/
def aadk25_theorem_5_4_vc_restricts_to_fphp {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (G : SimpleGraphFin (m * (k + 1))) (π : DAGResProof (vcCNF G (m * k))) :
    { π' : DAGResProof (funcPhpCNF k) // π'.size ≤ π.size } := by
  let n := k + 1
  have hn0 : 0 < n := Nat.succ_pos k
  have hmk0 : 0 < m * k := Nat.mul_pos hm hk
  let ρ : Fin (vcVarCount (m * n) (m * k)) → Option Bool := fun v =>
    if v.val < m * n then some true
    else
      let idx := v.val - m * n
      let i := idx / (m * k)
      let j := idx % (m * k)
      if i / n = j / k then none else some false
  let ren : Fin (vcVarCount (m * n) (m * k)) → Option (Fin ((k + 1) * k)) := fun v =>
    if v.val < m * n then none
    else
      let idx := v.val - m * n
      let i := idx / (m * k)
      let j := idx % (m * k)
      if i / n = j / k then
        some (phpVar k ⟨i % n, Nat.mod_lt _ hn0⟩ ⟨j % k, Nat.mod_lt _ hk⟩)
      else none
  have hρV : ∀ i : Fin (m * n), ρ (vcVarV i) = some true := fun i => by
    dsimp only [ρ, vcVarV]; simp [i.isLt]
  have hρP : ∀ (i : Fin (m * n)) (j : Fin (m * k)),
      ρ (vcVarP i j) = (if i.val / n = j.val / k then none else some false) ∧
      ren (vcVarP i j) = (if i.val / n = j.val / k then
        some (phpVar k ⟨i.val % n, Nat.mod_lt _ hn0⟩ ⟨j.val % k, Nat.mod_lt _ hk⟩) else none) := by
    intro i j
    have hge : ¬ (m * n + (i.val * (m * k) + j.val) < m * n) := by omega
    have hsub : m * n + (i.val * (m * k) + j.val) - m * n = i.val * (m * k) + j.val := by omega
    have hdiv : (i.val * (m * k) + j.val) / (m * k) = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hmk0, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * (m * k) + j.val) % (m * k) = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    constructor <;> (dsimp only [ρ, ren, vcVarP]; simp only [hge, ↓reduceIte, hsub, hdiv, hmod])
  have htot : ∀ x, ρ x = none → (ren x).isSome = true := by
    intro x hx; dsimp only [ρ] at hx; dsimp only [ren]
    by_cases h1 : x.val < m * n
    · simp [h1] at hx
    · simp only [h1, ↓reduceIte] at hx ⊢
      by_cases h2 : (x.val - m * n) / (m * k) / n = (x.val - m * n) % (m * k) / k
      · simp [h2]
      · simp [h2] at hx
  have hax : ∀ c ∈ vcCNF G (m * k), clauseSat ρ c = true ∨ restrictClause ρ ren c ∈ funcPhpCNF k := by
    intro c hc
    simp only [vcCNF, List.mem_append] at hc
    rcases hc with ((hc1 | hc2) | hc3) | hc4
    · right
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc1
      have hci : i.val / n < m := (Nat.div_lt_iff_lt_mul hn0).mpr i.isLt
      let r : Fin (k + 1) := ⟨i.val % n, Nat.mod_lt _ hn0⟩
      have hres_eq : restrictClause ρ ren
          (⟨vcVarV i, false⟩ :: (List.finRange (m * k)).map fun j => ⟨vcVarP i j, true⟩) =
          phpTotalityClause k r := by
        simp only [restrictClause, List.filterMap_cons, restrictLit, hρV i]
        dsimp only [phpTotalityClause]
        -- FilterMap over finRange (m * k) keeps exactly indices j with j / k = i / n in ascending order
        have hstep : ∀ (L : List (Fin (m * k))),
            (L.map fun j => (⟨vcVarP i j, true⟩ : Lit (vcVarCount (m * n) (m * k)))).filterMap
              (restrictLit ρ ren) =
            (L.filter fun j => decide (i.val / n = j.val / k)).map
              fun j => ⟨phpVar k r ⟨j.val % k, Nat.mod_lt _ hk⟩, true⟩ := by
          intro L; induction L with
          | nil => rfl
          | cons j js ih =>
              simp only [List.map_cons, List.filterMap_cons, List.filter_cons, restrictLit]
              rw [(hρP i j).1, (hρP i j).2]
              by_cases heq : i.val / n = j.val / k
              · simp [heq, ih, r]
              · simp [heq, ih]
        rw [hstep]
        have hfilt : ((List.finRange (m * k)).filter fun j => decide (i.val / n = j.val / k)) =
            (List.finRange k).map fun r' => ⟨(i.val / n) * k + r'.val, by
              calc (i.val / n) * k + r'.val < (i.val / n) * k + k := Nat.add_lt_add_left r'.isLt _
                _ = (i.val / n + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ m * k := Nat.mul_le_mul_right k hci⟩ := by
          set L₁ := (List.finRange (m * k)).filter fun j => decide (i.val / n = j.val / k)
          set L₂ := (List.finRange k).map fun r' : Fin k => (⟨(i.val / n) * k + r'.val, by
            calc (i.val / n) * k + r'.val < (i.val / n) * k + k := Nat.add_lt_add_left r'.isLt _
              _ = (i.val / n + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ m * k := Nat.mul_le_mul_right k hci⟩ : Fin (m * k))
          have hlen_eq : L₁.length = L₂.length := by
            have hnd1 := (List.nodup_finRange (m * k)).filter (fun j => decide (i.val / n = j.val / k))
            have hnd2 : L₂.Nodup := List.Nodup.map
              (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (List.nodup_finRange k)
            have hs1 : ∀ x ∈ L₁, x ∈ L₂ := by
              intro x hx
              have hdiv : i.val / n = x.val / k := of_decide_eq_true (List.mem_filter.mp hx).2
              refine List.mem_map.mpr ⟨⟨x.val % k, Nat.mod_lt _ hk⟩, List.mem_finRange _, Fin.ext ?_⟩
              dsimp only; rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
            have hs2 : ∀ x ∈ L₂, x ∈ L₁ := by
              intro x hx; obtain ⟨r', _, rfl⟩ := List.mem_map.mp hx
              refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
              dsimp only
              have hq : ((i.val / n) * k + r'.val) / k = i.val / n := by
                rw [Nat.mul_comm (i.val / n) k, Nat.mul_add_div hk, Nat.div_eq_of_lt r'.isLt]
                exact Nat.add_zero _
              exact hq.symm
            have h1' := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset L₁ L₂ hnd1 hs1
            have h2' := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset L₂ L₁ hnd2 hs2
            omega
          apply List.ext_getElem hlen_eq
          intro idx h1 h2
          have hpw1 : L₁.Pairwise (fun a b => a.val < b.val) :=
            List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun a b _ _ hab => by simp [hab])
          have hL2len : L₂.length = k := by simp [L₂]
          have hlen1 : L₁.length = k := hlen_eq.trans hL2len
          have hL2_val : (L₂[idx]'h2).val = (i.val / n) * k + idx := by simp [L₂]
          have hge_idx : ∀ (t : Nat) (ht : t < L₁.length), (i.val / n) * k + t ≤ (L₁[t]'ht).val := by
            intro t; induction t with
            | zero =>
                intro ht
                have hdiv0 : i.val / n = (L₁[0]'ht).val / k :=
                  of_decide_eq_true (List.mem_filter.mp (List.getElem_mem ht)).2
                have hdm := Nat.div_add_mod (L₁[0]'ht).val k
                rw [← hdiv0, Nat.mul_comm k (i.val / n)] at hdm; omega
            | succ t ih =>
                intro ht
                have ht1 : t < L₁.length := by omega
                have hlt := List.pairwise_iff_getElem.mp hpw1 t (t + 1) ht1 ht (Nat.lt_succ_self t)
                have hih := ih ht1
                omega
          have hrev : ∀ (d : Nat) (hd : idx + d < L₁.length),
              (L₁[idx]'h1).val + d ≤ (L₁[idx + d]'hd).val := by
            intro d; induction d with
            | zero => intro _; simp
            | succ d ihd =>
                intro hd
                have hd0 : idx + d < L₁.length := by omega
                have h1' := ihd hd0
                have h2' := List.pairwise_iff_getElem.mp hpw1 (idx + d) (idx + d + 1)
                  hd0 (by omega) (Nat.lt_succ_self _)
                have heq : L₁[idx + (d + 1)]'hd = L₁[idx + d + 1]'(by omega) := by congr 1
                rw [heq]; omega
          have hlast_lt : idx + (k - 1 - idx) < L₁.length := by omega
          have hlast := hrev (k - 1 - idx) hlast_lt
          have hlast_div : i.val / n = (L₁[idx + (k - 1 - idx)]'hlast_lt).val / k :=
            of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hlast_lt)).2
          have hdm := Nat.div_add_mod (L₁[idx + (k - 1 - idx)]'hlast_lt).val k
          have hmod_lt := Nat.mod_lt (L₁[idx + (k - 1 - idx)]'hlast_lt).val hk
          rw [← hlast_div, Nat.mul_comm k (i.val / n)] at hdm
          have hge := hge_idx idx h1
          exact Fin.ext (by rw [hL2_val]; omega)
        rw [hfilt, List.map_map]
        refine List.map_congr_left fun r' _ => ?_
        have hmod : ((i.val / n) * k + r'.val) % k = r'.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r'.isLt]
        dsimp only [Function.comp_apply]
        congr 1; congr 1; exact Fin.ext hmod
      rw [hres_eq]
      simp only [funcPhpCNF, List.mem_append]; left; left
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    · left
      obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc2
      obtain ⟨i', _, rfl⟩ := List.mem_map.mp h1
      simp [clauseSat, hρV i]
    · obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc3
      obtain ⟨j, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp h2
      have hne : j ≠ j' := of_decide_eq_true (List.mem_filter.mp hj').2
      by_cases h1eq : i.val / n = j.val / k
      · by_cases h2eq : i.val / n = j'.val / k
        · right
          have hne_mod : (⟨j.val % k, Nat.mod_lt _ hk⟩ : Fin k) ≠ ⟨j'.val % k, Nat.mod_lt _ hk⟩ := by
            intro hm; apply hne; apply Fin.ext
            have hm' : j.val % k = j'.val % k := congrArg Fin.val hm
            have hdm1 := Nat.div_add_mod j.val k
            have hdm2 := Nat.div_add_mod j'.val k
            rw [← h1eq] at hdm1; rw [← h2eq] at hdm2; omega
          have hrc : restrictClause ρ ren [⟨vcVarP i j, false⟩, ⟨vcVarP i j', false⟩] =
              [⟨phpVar k ⟨i.val % n, Nat.mod_lt _ hn0⟩ ⟨j.val % k, Nat.mod_lt _ hk⟩, false⟩,
               ⟨phpVar k ⟨i.val % n, Nat.mod_lt _ hn0⟩ ⟨j'.val % k, Nat.mod_lt _ hk⟩, false⟩] := by
            have h12 : j.val / k = j'.val / k := h1eq.symm.trans h2eq
            simp only [restrictClause, List.filterMap_cons, List.filterMap_nil, restrictLit]
            simp only [(hρP i j).1, (hρP i j).2, (hρP i j').1, (hρP i j').2, h1eq, h12, ↓reduceIte]
          rw [hrc]
          simp only [funcPhpCNF, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨⟨i.val % n, Nat.mod_lt _ hn0⟩, List.mem_finRange _,
            List.mem_flatMap.mpr ⟨⟨j.val % k, Nat.mod_lt _ hk⟩, List.mem_finRange _,
              List.mem_map.mpr ⟨⟨j'.val % k, Nat.mod_lt _ hk⟩,
                List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne_mod⟩, rfl⟩⟩⟩
        · left; simp [clauseSat, (hρP i j').1, h2eq]
      · left; simp [clauseSat, (hρP i j).1, h1eq]
    · obtain ⟨j, _, h1⟩ := List.mem_flatMap.mp hc4
      obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨i', hi', rfl⟩ := List.mem_map.mp h2
      have hne : i ≠ i' := of_decide_eq_true (List.mem_filter.mp hi').2
      by_cases h1eq : i.val / n = j.val / k
      · by_cases h2eq : i'.val / n = j.val / k
        · right
          have hne_mod : (⟨i.val % n, Nat.mod_lt _ hn0⟩ : Fin (k + 1)) ≠
              ⟨i'.val % n, Nat.mod_lt _ hn0⟩ := by
            intro hm; apply hne; apply Fin.ext
            have hm' : i.val % n = i'.val % n := congrArg Fin.val hm
            have hdm1 := Nat.div_add_mod i.val n
            have hdm2 := Nat.div_add_mod i'.val n
            rw [h1eq] at hdm1; rw [h2eq] at hdm2; omega
          have hrc : restrictClause ρ ren
              [⟨vcVarV i, false⟩, ⟨vcVarV i', false⟩, ⟨vcVarP i j, false⟩, ⟨vcVarP i' j, false⟩] =
              [⟨phpVar k ⟨i.val % n, Nat.mod_lt _ hn0⟩ ⟨j.val % k, Nat.mod_lt _ hk⟩, false⟩,
               ⟨phpVar k ⟨i'.val % n, Nat.mod_lt _ hn0⟩ ⟨j.val % k, Nat.mod_lt _ hk⟩, false⟩] := by
            simp only [restrictClause, List.filterMap_cons, List.filterMap_nil, restrictLit,
              hρV i, hρV i', (hρP i j).1, (hρP i j).2, (hρP i' j).1, (hρP i' j).2, h1eq, h2eq, ↓reduceIte]
          rw [hrc]
          simp only [funcPhpCNF, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨⟨j.val % k, Nat.mod_lt _ hk⟩, List.mem_finRange _,
            List.mem_flatMap.mpr ⟨⟨i.val % n, Nat.mod_lt _ hn0⟩, List.mem_finRange _,
              List.mem_map.mpr ⟨⟨i'.val % n, Nat.mod_lt _ hn0⟩,
                List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne_mod⟩, rfl⟩⟩⟩
        · left; simp [clauseSat, (hρP i' j).1, h2eq]
      · left; simp [clauseSat, (hρP i j).1, h1eq]
  let res := restrictRenameProof ρ ren htot hax π
  exact ⟨res.1, res.2.1⟩

/-- **Theorem 5.4 & Corollary 5.5 Agnostic Lower-Bound Bridge (`aadk25_theorem_5_4_agnostic_lb`):**
For any Resolution lower bound `L(k)` on `funcPhpCNF k` (such as Haken's exponential lower bound
`2^{ε₀ k}` formalized in `PV₁` by Cook–Pitassi 1990, Theorem 5.2), EVERY graph
`G : SimpleGraphFin (m * (k + 1))` — regardless of whether `G` has a vertex cover of size `m * k`
— forces EVERY `DAGResProof (vcCNF G (m * k))` to have size at least `L(k)`. In particular, when
`s < L(k)`, `aadkRefCNF (vcCNF G (m * k)) s` is UNSATISFIABLE agnostically of `G` (the semantic
core of Theorem 5.4 / Corollary 5.5 yielding `PAP_S` `NP`-hardness in Corollary 5.7). -/
theorem aadk25_theorem_5_4_agnostic_lb {m k L : Nat} (hm : 0 < m) (hk : 0 < k)
    (hPHP : ∀ π' : DAGResProof (funcPhpCNF k), L ≤ π'.size)
    (G : SimpleGraphFin (m * (k + 1))) (π : DAGResProof (vcCNF G (m * k))) :
    L ≤ π.size := by
  let compiled := aadk25_theorem_5_4_vc_restricts_to_fphp hm hk G π
  exact le_trans (hPHP compiled.1) compiled.2

end S12VCAndCookPitassi

/-! ## Section 3: `Sat(φ, α)`, Pseudo-Negations `∼φ`, Jeřábek Contraposition (`Lemma 7.3`), & `φ[2]` -/

section SatAndPseudoNegations

/-- Variable count `n + 2 * m * n` for `Sat↾F` (`Definition 2.8`): `α_i` plus `sat^A_ℓ`. -/
def satVarCount (n m : Nat) : Nat :=
  n + 2 * m * n

/-- Assignment variable `α_i` inside `Sat↾F`. -/
def satVarAlpha {n m : Nat} (i : Fin n) : Fin (satVarCount n m) :=
  ⟨i.val, by dsimp only [satVarCount]; omega⟩

/-- Clause-satisfaction witness variable `sat^A_ℓ` inside `Sat↾F`. -/
def satVarWit {n m : Nat} (A : Fin m) (ℓ : Lit n) : Fin (satVarCount n m) :=
  ⟨n + (A.val * n + ℓ.var.val) * 2 + (if ℓ.sign then 0 else 1), by
    dsimp only [satVarCount]
    rcases ℓ with ⟨v, sgn⟩
    have h1 : A.val * n + v.val < m * n := by
      calc A.val * n + v.val < A.val * n + n := Nat.add_lt_add_left v.isLt _
        _ = (A.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ m * n := Nat.mul_le_mul_right n A.isLt
    have h2 : 2 * m * n = m * n * 2 := by rw [Nat.mul_assoc, Nat.mul_comm 2 (m * n)]
    rw [h2]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega⟩

/-- The `Sat↾F` CNF formula (`Definition 2.8`, clauses `(Sat-1)`–`(Sat-4)` restricted to `F`). -/
def satCNF {n : Nat} (F : CNF n) : CNF (satVarCount n F.length) :=
  let m := F.length
  let sat1 : CNF (satVarCount n m) :=
    (List.finRange m).flatMap fun A =>
      ((allLits n).filter fun ℓ => decide (ℓ ∉ F[A.val])).map fun ℓ =>
        [⟨satVarWit A ℓ, false⟩]
  let sat2 : CNF (satVarCount n m) :=
    (List.finRange m).flatMap fun A =>
      (List.finRange n).map fun i =>
        [⟨satVarWit A ⟨i, true⟩, false⟩, ⟨satVarAlpha i, true⟩]
  let sat3 : CNF (satVarCount n m) :=
    (List.finRange m).flatMap fun A =>
      (List.finRange n).map fun i =>
        [⟨satVarWit A ⟨i, false⟩, false⟩, ⟨satVarAlpha i, false⟩]
  let sat4 : CNF (satVarCount n m) :=
    (List.finRange m).map fun A =>
      (allLits n).map fun ℓ => ⟨satVarWit A ℓ, true⟩
  sat1 ++ sat2 ++ sat3 ++ sat4

/-- **Proposition 2.9 (`prop29_satCNF_substitution_sound`):**
Literal substitution `sat^A_ℓ ↦ ℓ` (when `ℓ ∈ F[A]`) and `sat^A_ℓ ↦ false` (when `ℓ ∉ F[A]`)
canonically extends every satisfying assignment `α` of `F` to a satisfying assignment of
`satCNF F` (Proposition 2.9). -/
theorem prop29_satCNF_substitution_sound {n : Nat} (F : CNF n) (α : Assignment n) :
    CNF.eval F α = true →
      CNF.eval (satCNF F) (fun v =>
        if h : v.val < n then α ⟨v.val, h⟩
        else
          let off := v.val - n
          let pair := off / 2
          let sgn := decide (off % 2 = 0)
          if hn : 0 < n then
            let A_val := pair / n
            let var_val := pair % n
            if hA : A_val < F.length then
              let ℓ : Lit n := ⟨⟨var_val, Nat.mod_lt _ hn⟩, sgn⟩
              decide (ℓ ∈ F[A_val]) && ℓ.eval α
            else false
          else false) = true := by
  intro hα
  let τ : Assignment (satVarCount n F.length) := fun v =>
    if h : v.val < n then α ⟨v.val, h⟩
    else
      let off := v.val - n
      let pair := off / 2
      let sgn := decide (off % 2 = 0)
      if hn : 0 < n then
        let A_val := pair / n
        let var_val := pair % n
        if hA : A_val < F.length then
          let ℓ : Lit n := ⟨⟨var_val, Nat.mod_lt _ hn⟩, sgn⟩
          decide (ℓ ∈ F[A_val]) && ℓ.eval α
        else false
      else false
  have hτ1 : ∀ i : Fin n, τ (satVarAlpha i) = α i := fun i => by dsimp only [τ, satVarAlpha]; simp [i.isLt]
  have hτ2 : ∀ (A : Fin F.length) (ℓ : Lit n), τ (satVarWit A ℓ) = (decide (ℓ ∈ F[A.val]) && ℓ.eval α) := by
    intro A ℓ; rcases ℓ with ⟨v, sgn⟩
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
    have hge : ¬ (satVarWit A ⟨v, sgn⟩).val < n := by dsimp only [satVarWit]; omega
    have h1 : (satVarWit A ⟨v, sgn⟩).val - n = (A.val * n + v.val) * 2 + (if sgn then 0 else 1) := by
      dsimp only [satVarWit]; omega
    have hpair : ((satVarWit A ⟨v, sgn⟩).val - n) / 2 = A.val * n + v.val := by
      rw [h1]; cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega
    have hsgn : decide (((satVarWit A ⟨v, sgn⟩).val - n) % 2 = 0) = sgn := by
      rw [h1]; cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hm : ((A.val * n + v.val) * 2 + 1) % 2 = 1 := by omega
        rw [hm]; rfl
      · simp only [↓reduceIte]
        have hm : ((A.val * n + v.val) * 2 + 0) % 2 = 0 := by omega
        rw [hm]; rfl
    have hA_val : (A.val * n + v.val) / n = A.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hv_val : (A.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    dsimp only [τ]
    simp only [hge, ↓reduceDIte, hpair, hsgn, hn0, hA_val, A.isLt]
    have hvfin : (⟨(A.val * n + v.val) % n, Nat.mod_lt _ hn0⟩ : Fin n) = v := Fin.ext hv_val
    rw [hvfin]
  refine (CNF.eval_eq_true_iff (satCNF F) τ).mpr fun c hc => ?_
  simp only [satCNF, List.mem_append] at hc
  rcases hc with ((hc1 | hc2) | hc3) | hc4
  · obtain ⟨A, _, h1⟩ := List.mem_flatMap.mp hc1
    obtain ⟨ℓ, hℓf, rfl⟩ := List.mem_map.mp h1
    simp [Clause.eval, Lit.eval, hτ2, of_decide_eq_true (List.mem_filter.mp hℓf).2]
  · obtain ⟨A, _, h1⟩ := List.mem_flatMap.mp hc2
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    simp only [Clause.eval, Lit.eval, hτ1, hτ2, List.any_cons, List.any_nil, Bool.or_false]
    cases α i <;> simp
  · obtain ⟨A, _, h1⟩ := List.mem_flatMap.mp hc3
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
    simp only [Clause.eval, Lit.eval, hτ1, hτ2, List.any_cons, List.any_nil, Bool.or_false]
    cases α i <;> simp
  · obtain ⟨A, _, rfl⟩ := List.mem_map.mp hc4
    obtain ⟨ℓ, hℓ_mem, hℓ_ev⟩ := (Clause.eval_eq_true_iff _ α).mp
      ((CNF.eval_eq_true_iff F α).mp hα F[A.val] (List.getElem_mem A.isLt))
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨satVarWit A ℓ, true⟩,
      List.mem_map.mpr ⟨ℓ, mem_allLits ℓ, rfl⟩, ?_⟩
    simp only [Lit.eval, hτ2, hℓ_mem, decide_true, Bool.true_and]; simpa [Lit.eval] using hℓ_ev

/-- `satCNF F` is satisfiable iff `F` is satisfiable (Definition 2.8). -/
theorem satCNF_sat_iff {n : Nat} (F : CNF n) :
    (∃ τ : Assignment (satVarCount n F.length), CNF.eval (satCNF F) τ = true) ↔
      (∃ α : Assignment n, CNF.eval F α = true) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun i => τ (satVarAlpha i), (CNF.eval_eq_true_iff F _).mpr fun c hc => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    let A : Fin F.length := ⟨idx, hidx⟩
    have hc4 : ((allLits n).map fun ℓ => ⟨satVarWit A ℓ, true⟩) ∈ satCNF F := by
      simp only [satCNF, List.mem_append]; right; exact List.mem_map.mpr ⟨A, List.mem_finRange A, rfl⟩
    obtain ⟨lt, hlt_mem, hlt_ev⟩ :=
      (Clause.eval_eq_true_iff _ τ).mp ((CNF.eval_eq_true_iff _ τ).mp hτ _ hc4)
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hlt_mem
    have hwit : τ (satVarWit A ℓ) = true := by simpa [Lit.eval] using hlt_ev
    have hℓ_mem : ℓ ∈ F[A.val] := by
      by_contra hnin
      have hc1 : [⟨satVarWit A ℓ, false⟩] ∈ satCNF F := by
        simp only [satCNF, List.mem_append]; left; left; left
        exact List.mem_flatMap.mpr ⟨A, List.mem_finRange A,
          List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hnin⟩, rfl⟩⟩
      have hev1 := (CNF.eval_eq_true_iff _ τ).mp hτ _ hc1
      simp [Clause.eval, Lit.eval, hwit] at hev1
    refine (Clause.eval_eq_true_iff _ _).mpr ⟨ℓ, hℓ_mem, ?_⟩
    cases hs : ℓ.sign with
    | true =>
        have hc2 : [⟨satVarWit A ⟨ℓ.var, true⟩, false⟩, ⟨satVarAlpha ℓ.var, true⟩] ∈ satCNF F := by
          simp only [satCNF, List.mem_append]; left; left; right
          exact List.mem_flatMap.mpr ⟨A, List.mem_finRange A, List.mem_map.mpr ⟨ℓ.var, List.mem_finRange _, rfl⟩⟩
        have hev2 := (CNF.eval_eq_true_iff _ τ).mp hτ _ hc2
        have hℓeq : ℓ = ⟨ℓ.var, true⟩ := by rcases ℓ with ⟨v, s'⟩; simp_all
        rw [hℓeq] at hwit
        simp [Clause.eval, Lit.eval, hwit] at hev2
        simp [Lit.eval, hs, hev2]
    | false =>
        have hc3 : [⟨satVarWit A ⟨ℓ.var, false⟩, false⟩, ⟨satVarAlpha ℓ.var, false⟩] ∈ satCNF F := by
          simp only [satCNF, List.mem_append]; left; right
          exact List.mem_flatMap.mpr ⟨A, List.mem_finRange A, List.mem_map.mpr ⟨ℓ.var, List.mem_finRange _, rfl⟩⟩
        have hev3 := (CNF.eval_eq_true_iff _ τ).mp hτ _ hc3
        have hℓeq : ℓ = ⟨ℓ.var, false⟩ := by rcases ℓ with ⟨v, s'⟩; simp_all
        rw [hℓeq] at hwit
        simp [Clause.eval, Lit.eval, hwit] at hev3
        simp [Lit.eval, hs, hev3]
  · rintro ⟨α, hα⟩
    exact ⟨_, prop29_satCNF_substitution_sound F α hα⟩

/-- Embed an original variable `v : Fin n` into `Fin (n + m)` (left block). -/
def liftLeftVar (n m : Nat) (v : Fin n) : Fin (n + m) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n m)⟩

/-- Extension variable `mistake_i` (`i : Fin m`) in `Fin (n + m)` (right block). -/
def mistakeVar (n m : Nat) (i : Fin m) : Fin (n + m) :=
  ⟨n + i.val, Nat.add_lt_add_left i.isLt n⟩

/-- Lift a clause over `Fin n` to `Fin (n + m)`. -/
def liftLeftClause {n : Nat} (m : Nat) (c : Clause n) : Clause (n + m) :=
  c.map fun ℓ => ⟨liftLeftVar n m ℓ.var, ℓ.sign⟩

/-- Lift a CNF over `Fin n` to `Fin (n + m)`. -/
def liftLeftCNF {n : Nat} (m : Nat) (φ : CNF n) : CNF (n + m) :=
  φ.map (liftLeftClause m)

/-- **Definition 7.1 (Pseudo-Negation `∼ψ`):**
For `ψ : CNF n` with `m := ψ.length` clauses, `pseudoNegCNF ψ : CNF (n + m)` consists of:
1. the global mistake clause `⋁_{i < m} mistake_i`, and
2. for every `i : Fin m` and literal `ℓ ∈ ψ[i]`, the clause `¬mistake_i ∨ ¬ℓ`. -/
def pseudoNegCNF {n : Nat} (ψ : CNF n) : CNF (n + ψ.length) :=
  [(List.finRange ψ.length).map fun i => ⟨mistakeVar n ψ.length i, true⟩] ++
  (List.finRange ψ.length).flatMap fun i =>
    ψ[i.val].map fun ℓ => [⟨mistakeVar n ψ.length i, false⟩, ⟨liftLeftVar n ψ.length ℓ.var, !ℓ.sign⟩]

/-- **Lemma 7.2 Part 1 (`pseudoNegCNF_equisat_neg`):**
`pseudoNegCNF ψ` is satisfiable iff `ψ` is falsifiable (`∃ α, CNF.eval ψ α = false`): every
falsifying assignment extends to `∼ψ` and every model of `∼ψ` restricts to a falsifier of `ψ`. -/
theorem pseudoNegCNF_equisat_neg {n : Nat} (ψ : CNF n) :
    (∃ τ : Assignment (n + ψ.length), CNF.eval (pseudoNegCNF ψ) τ = true) ↔
      (∃ α : Assignment n, CNF.eval ψ α = false) := by
  constructor
  · rintro ⟨τ, hτ⟩
    have hev := (CNF.eval_eq_true_iff (pseudoNegCNF ψ) τ).mp hτ
    have hmain : ((List.finRange ψ.length).map fun i => ⟨mistakeVar n ψ.length i, true⟩) ∈ pseudoNegCNF ψ := by
      simp [pseudoNegCNF]
    obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ τ).mp (hev _ hmain)
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt_mem
    have hmi : τ (mistakeVar n ψ.length i) = true := by simpa [Lit.eval] using hlt_ev
    refine ⟨fun v => τ (liftLeftVar n ψ.length v), ?_⟩
    rw [CNF.eval, List.all_eq_false]
    refine ⟨ψ[i.val], List.getElem_mem i.isLt, ?_⟩
    cases hce : Clause.eval ψ[i.val] (fun v => τ (liftLeftVar n ψ.length v)) with
    | false => simp
    | true =>
        exfalso
        obtain ⟨ℓ, hℓ_mem, hℓ_ev⟩ := (Clause.eval_eq_true_iff _ _).mp hce
        have hcl : [⟨mistakeVar n ψ.length i, false⟩,
            ⟨liftLeftVar n ψ.length ℓ.var, !ℓ.sign⟩] ∈ pseudoNegCNF ψ := by
          simp only [pseudoNegCNF, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨ℓ, hℓ_mem, rfl⟩⟩
        have hevc := (Clause.eval_eq_true_iff _ τ).mp (hev _ hcl)
        obtain ⟨lt', hlt', hlt'_ev⟩ := hevc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt'
        rcases hlt' with rfl | rfl
        · simp [Lit.eval, hmi] at hlt'_ev
        · dsimp only [Lit.eval] at hℓ_ev hlt'_ev
          cases h1 : τ (liftLeftVar n ψ.length ℓ.var) <;> cases h2 : ℓ.sign <;> simp [h1, h2] at hℓ_ev hlt'_ev
  · rintro ⟨α, hα⟩
    rw [CNF.eval, List.all_eq_false] at hα
    obtain ⟨c, hc_mem, hc_false⟩ := hα
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    let i₀ : Fin ψ.length := ⟨idx, hidx⟩
    let τ : Assignment (n + ψ.length) := fun v =>
      if h : v.val < n then α ⟨v.val, h⟩ else decide (v.val - n = i₀.val)
    have hτL : ∀ v : Fin n, τ (liftLeftVar n ψ.length v) = α v := fun v => by
      dsimp only [τ, liftLeftVar]; simp [v.isLt]
    have hτM : ∀ i : Fin ψ.length, τ (mistakeVar n ψ.length i) = decide (i = i₀) := fun i => by
      dsimp only [τ, mistakeVar]
      have hge : ¬ (n + i.val < n) := by omega
      simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      by_cases h : i = i₀
      · subst h; simp
      · have hne : i.val ≠ i₀.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    refine ⟨τ, (CNF.eval_eq_true_iff (pseudoNegCNF ψ) τ).mpr fun cl hcl => ?_⟩
    simp only [pseudoNegCNF, List.mem_append] at hcl
    rcases hcl with h1 | h2
    · rw [List.mem_singleton] at h1; subst h1
      refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨mistakeVar n ψ.length i₀, true⟩,
        List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩, ?_⟩
      simp [Lit.eval, hτM]
    · obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2
      obtain ⟨ℓ, hℓ_mem, rfl⟩ := List.mem_map.mp h3
      by_cases hi : i = i₀
      · subst hi
        have hℓf : ℓ.eval α = false := by
          cases h : ℓ.eval α with
          | false => rfl
          | true =>
              exact False.elim (hc_false ((Clause.eval_eq_true_iff ψ[i₀.val] α).mpr ⟨ℓ, hℓ_mem, h⟩))
        refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨liftLeftVar n ψ.length ℓ.var, !ℓ.sign⟩, by simp, ?_⟩
        dsimp only [Lit.eval] at hℓf ⊢; rw [hτL]
        cases h1 : α ℓ.var <;> cases h2 : ℓ.sign <;> simp [h1, h2] at hℓf ⊢
      · refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨mistakeVar n ψ.length i, false⟩, by simp, ?_⟩
        simp [Lit.eval, hτM, hi]

/-- **Lemma 7.3 Step 1 (`pseudoNeg_restrict_clause_refutation`):**
Fixing any clause index `i : Fin ψ.length`, restricting a `DAGResProof` of
`liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ` by `mistake_i ↦ 1`, `mistake_{i'} ↦ 0` (`i' ≠ i`)
compiles it into a `DAGResProof (φ ++ ψ[i].map (fun ℓ => [⟨ℓ.var, !ℓ.sign⟩]))` of size `≤ π.size`. -/
def pseudoNeg_restrict_clause_refutation {n : Nat} (φ ψ : CNF n) (i : Fin ψ.length)
    (π : DAGResProof (liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ)) :
    { π_i : DAGResProof (φ ++ ψ[i.val].map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩]) // π_i.size ≤ π.size } := by
  let ρ : Fin (n + ψ.length) → Option Bool := fun v =>
    if v.val < n then none else some (decide (v.val - n = i.val))
  let ren : Fin (n + ψ.length) → Option (Fin n) := fun v =>
    if h : v.val < n then some ⟨v.val, h⟩ else none
  have htot : ∀ x, ρ x = none → (ren x).isSome = true := by
    intro x hx; dsimp only [ρ] at hx; dsimp only [ren]
    by_cases hlt : x.val < n
    · simp [hlt]
    · simp [hlt] at hx
  have hρL : ∀ v : Fin n, ρ (liftLeftVar n ψ.length v) = none ∧ ren (liftLeftVar n ψ.length v) = some v := by
    intro v; dsimp only [ρ, ren, liftLeftVar]; simp [v.isLt]
  have hρM : ∀ j : Fin ψ.length, ρ (mistakeVar n ψ.length j) = some (decide (j = i)) := by
    intro j; dsimp only [ρ, mistakeVar]
    have hge : ¬ (n + j.val < n) := by omega
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases h : j = i
    · subst h; simp
    · have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  have hax : ∀ c ∈ liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ,
      clauseSat ρ c = true ∨ restrictClause ρ ren c ∈ (φ ++ ψ[i.val].map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩]) := by
    intro c hc
    rcases List.mem_append.mp hc with hφ | hneg
    · right
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hφ
      have hrc : restrictClause ρ ren (liftLeftClause ψ.length c₀) = c₀ := by
        clear hc hφ hc₀
        dsimp only [restrictClause, liftLeftClause]
        induction c₀ with
        | nil => rfl
        | cons ℓ ls ih =>
            simp only [List.map_cons, List.filterMap_cons, restrictLit, (hρL ℓ.var).1, (hρL ℓ.var).2]
            rw [ih]
      rw [hrc]; exact List.mem_append_left _ hc₀
    · simp only [pseudoNegCNF, List.mem_append] at hneg
      rcases hneg with hmain | hlit
      · left
        rw [List.mem_singleton] at hmain; subst hmain
        refine List.any_eq_true.mpr ⟨⟨mistakeVar n ψ.length i, true⟩,
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, by simp [hρM]⟩
      · obtain ⟨j, _, h1⟩ := List.mem_flatMap.mp hlit
        obtain ⟨ℓ, hℓ_mem, rfl⟩ := List.mem_map.mp h1
        by_cases hj : j = i
        · subst hj; right
          have hrc : restrictClause ρ ren
              [⟨mistakeVar n ψ.length j, false⟩, ⟨liftLeftVar n ψ.length ℓ.var, !ℓ.sign⟩] =
              [⟨ℓ.var, !ℓ.sign⟩] := by
            simp only [restrictClause, List.filterMap_cons, List.filterMap_nil, restrictLit,
              hρM j, (hρL ℓ.var).1, (hρL ℓ.var).2, decide_true]
          rw [hrc]; exact List.mem_append_right _ (List.mem_map.mpr ⟨ℓ, hℓ_mem, rfl⟩)
        · left
          refine List.any_eq_true.mpr ⟨⟨mistakeVar n ψ.length j, false⟩, List.mem_cons_self, by simp [hρM, hj]⟩
  let res := restrictRenameProof ρ ren htot hax π
  exact ⟨res.1, res.2.1⟩

/-- **Proposition 9.4 & Definition 9.5 (`ClosedUnderPseudoNegContraposition` & `ext2CNF`):**
A proof system `S` is closed under contraposition for pseudo-negations if refutations of `ψ` and
`φ ∧ ∼ψ` combine with polynomial blowup into a refutation of `φ`; `ext2CNF φ` (`φ[2]`) adds all
width-2 extension variables `y_{ℓ₁, ℓ₂} ↔ ℓ₁ ∧ ℓ₂` over `Lit n`. -/
def ClosedUnderPseudoNegContraposition (S : AbstractCRSystem) : Prop :=
  ∃ c k : Nat, ∀ {n : Nat} (φ ψ : CNF n) (p₁ p₂ : S.Proof),
    S.provesUnsat (.plain ψ) p₁ →
    S.provesUnsat (.plain (liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ)) p₂ →
    ∃ p : S.Proof, S.provesUnsat (.plain φ) p ∧
      S.proofSize p ≤ c * (n + φ.length + ψ.length + S.proofSize p₁ + S.proofSize p₂ + 1) ^ k

/-- Variable count `n + (2 * n) ^ 2` for `ext2CNF φ` (`φ[2]`, Definition 9.5). -/
def ext2VarCount (n : Nat) : Nat :=
  n + (2 * n) * (2 * n)

/-- Literal index in `Fin (2 * n)`: `2 * v + (if sign then 0 else 1)`. -/
def litIdx {n : Nat} (ℓ : Lit n) : Fin (2 * n) :=
  ⟨2 * ℓ.var.val + (if ℓ.sign then 0 else 1), by
    cases ℓ.sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]; omega⟩

/-- Width-2 extension variable `y_{ℓ₁, ℓ₂}` inside `ext2CNF φ` (`φ[2]`). -/
def ext2Var {n : Nat} (ℓ₁ ℓ₂ : Lit n) : Fin (ext2VarCount n) :=
  ⟨n + (litIdx ℓ₁).val * (2 * n) + (litIdx ℓ₂).val, by
    dsimp only [ext2VarCount]
    have h1 := (litIdx ℓ₁).isLt; have h2 := (litIdx ℓ₂).isLt
    have hmul : (litIdx ℓ₁).val * (2 * n) + (litIdx ℓ₂).val < (2 * n) * (2 * n) := by
      calc (litIdx ℓ₁).val * (2 * n) + (litIdx ℓ₂).val
          < (litIdx ℓ₁).val * (2 * n) + (2 * n) := Nat.add_lt_add_left h2 _
        _ = ((litIdx ℓ₁).val + 1) * (2 * n) := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_right _ h1
    omega⟩

/-- **Definition 9.5 (`ext2CNF`):**
The width-2 extension formula `φ[2] := φ ∧ Ext^2_n`, appending the three clauses encoding
`y_{ℓ₁, ℓ₂} ↔ ℓ₁ ∧ ℓ₂` (`¬y ∨ ℓ₁`, `¬y ∨ ℓ₂`, `y ∨ ¬ℓ₁ ∨ ¬ℓ₂`) for every pair of literals
`ℓ₁, ℓ₂ ∈ allLits n`. -/
def ext2CNF {n : Nat} (φ : CNF n) : CNF (ext2VarCount n) :=
  liftLeftCNF ((2 * n) * (2 * n)) φ ++
  (allLits n).flatMap fun ℓ₁ =>
    (allLits n).flatMap fun ℓ₂ =>
      let y := ext2Var ℓ₁ ℓ₂
      let x₁ := liftLeftVar n ((2 * n) * (2 * n)) ℓ₁.var
      let x₂ := liftLeftVar n ((2 * n) * (2 * n)) ℓ₂.var
      [ [⟨y, false⟩, ⟨x₁, ℓ₁.sign⟩],
        [⟨y, false⟩, ⟨x₂, ℓ₂.sign⟩],
        [⟨y, true⟩, ⟨x₁, !ℓ₁.sign⟩, ⟨x₂, !ℓ₂.sign⟩] ]

/-- `ext2CNF φ` (`φ[2]`) is equisatisfiable with `φ` (extension axioms conservatively extend every
assignment `α` by `y_{ℓ₁, ℓ₂} := ℓ₁(α) ∧ ℓ₂(α)`). -/
theorem ext2CNF_sat_iff {n : Nat} (φ : CNF n) :
    (∃ τ : Assignment (ext2VarCount n), CNF.eval (ext2CNF φ) τ = true) ↔
      (∃ α : Assignment n, CNF.eval φ α = true) := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun v => τ (liftLeftVar n ((2 * n) * (2 * n)) v), (CNF.eval_eq_true_iff φ _).mpr fun c hc => ?_⟩
    have hc' : liftLeftClause ((2 * n) * (2 * n)) c ∈ ext2CNF φ :=
      List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨lt, hlt_mem, hlt_ev⟩ := (Clause.eval_eq_true_iff _ τ).mp ((CNF.eval_eq_true_iff _ τ).mp hτ _ hc')
    obtain ⟨ℓ, hℓ_c, rfl⟩ := List.mem_map.mp hlt_mem
    exact (Clause.eval_eq_true_iff c _).mpr ⟨ℓ, hℓ_c, hlt_ev⟩
  · rintro ⟨α, hα⟩
    let evalIdx : Nat → Bool := fun k =>
      if h : k / 2 < n then (⟨⟨k / 2, h⟩, decide (k % 2 = 0)⟩ : Lit n).eval α else false
    let τ : Assignment (ext2VarCount n) := fun v =>
      if h : v.val < n then α ⟨v.val, h⟩
      else
        let off := v.val - n
        if 0 < n then evalIdx (off / (2 * n)) && evalIdx (off % (2 * n)) else false
    have hτL : ∀ v : Fin n, τ (liftLeftVar n ((2 * n) * (2 * n)) v) = α v := fun v => by
      dsimp only [τ, liftLeftVar]; simp [v.isLt]
    have hEvalIdx : ∀ ℓ : Lit n, evalIdx (litIdx ℓ).val = ℓ.eval α := by
      intro ℓ; rcases ℓ with ⟨v, sgn⟩; dsimp only [evalIdx, litIdx]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd : (2 * v.val + 1) / 2 = v.val := by omega
        have hm : (2 * v.val + 1) % 2 = 1 := by omega
        have hlt : (2 * v.val + 1) / 2 < n := by rw [hd]; exact v.isLt
        simp only [hlt, ↓reduceDIte]
        rw [hm]
        have hf : (⟨(2 * v.val + 1) / 2, hlt⟩ : Fin n) = v := Fin.ext hd
        rw [hf]; rfl
      · simp only [↓reduceIte]
        have hd : (2 * v.val + 0) / 2 = v.val := by omega
        have hm : (2 * v.val + 0) % 2 = 0 := by omega
        have hlt : (2 * v.val + 0) / 2 < n := by rw [hd]; exact v.isLt
        simp only [hlt, ↓reduceDIte]
        rw [hm]
        have hf : (⟨(2 * v.val + 0) / 2, hlt⟩ : Fin n) = v := Fin.ext hd
        rw [hf]; rfl
    have hτY : ∀ ℓ₁ ℓ₂ : Lit n, τ (ext2Var ℓ₁ ℓ₂) = (ℓ₁.eval α && ℓ₂.eval α) := by
      intro ℓ₁ ℓ₂
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ℓ₁.var.isLt
      have h2n : 0 < 2 * n := by omega
      have hge : ¬ (ext2Var ℓ₁ ℓ₂).val < n := by dsimp only [ext2Var]; omega
      have hsub : (ext2Var ℓ₁ ℓ₂).val - n = (litIdx ℓ₁).val * (2 * n) + (litIdx ℓ₂).val := by
        dsimp only [ext2Var]; omega
      have hd : ((litIdx ℓ₁).val * (2 * n) + (litIdx ℓ₂).val) / (2 * n) = (litIdx ℓ₁).val := by
        rw [Nat.mul_comm, Nat.mul_add_div h2n, Nat.div_eq_of_lt (litIdx ℓ₂).isLt, Nat.add_zero]
      have hm : ((litIdx ℓ₁).val * (2 * n) + (litIdx ℓ₂).val) % (2 * n) = (litIdx ℓ₂).val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (litIdx ℓ₂).isLt]
      dsimp only [τ]; simp only [hge, ↓reduceDIte, hsub, hn0, ↓reduceIte, hd, hm, hEvalIdx]
    refine ⟨τ, (CNF.eval_eq_true_iff (ext2CNF φ) τ).mpr fun cl hcl => ?_⟩
    rcases List.mem_append.mp hcl with hφ | hext
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
      obtain ⟨ℓ, hℓ_c, hℓ_ev⟩ := (Clause.eval_eq_true_iff c α).mp ((CNF.eval_eq_true_iff φ α).mp hα c hc)
      refine (Clause.eval_eq_true_iff _ τ).mpr ⟨⟨liftLeftVar n _ ℓ.var, ℓ.sign⟩,
        List.mem_map.mpr ⟨ℓ, hℓ_c, rfl⟩, by simpa [Lit.eval, hτL] using hℓ_ev⟩
    · obtain ⟨ℓ₁, _, h1⟩ := List.mem_flatMap.mp hext
      obtain ⟨ℓ₂, _, h2⟩ := List.mem_flatMap.mp h1
      change cl ∈ [
        [⟨ext2Var ℓ₁ ℓ₂, false⟩, ⟨liftLeftVar n ((2 * n) * (2 * n)) ℓ₁.var, ℓ₁.sign⟩],
        [⟨ext2Var ℓ₁ ℓ₂, false⟩, ⟨liftLeftVar n ((2 * n) * (2 * n)) ℓ₂.var, ℓ₂.sign⟩],
        [⟨ext2Var ℓ₁ ℓ₂, true⟩, ⟨liftLeftVar n ((2 * n) * (2 * n)) ℓ₁.var, !ℓ₁.sign⟩,
          ⟨liftLeftVar n ((2 * n) * (2 * n)) ℓ₂.var, !ℓ₂.sign⟩] ] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · simp only [Clause.eval, Lit.eval, hτY, hτL, List.any_cons, List.any_nil, Bool.or_false]
        rcases ℓ₁ with ⟨v₁, s₁⟩; rcases ℓ₂ with ⟨v₂, s₂⟩
        cases α v₁ <;> cases s₁ <;> cases α v₂ <;> cases s₂ <;> rfl
      · simp only [Clause.eval, Lit.eval, hτY, hτL, List.any_cons, List.any_nil, Bool.or_false]
        rcases ℓ₁ with ⟨v₁, s₁⟩; rcases ℓ₂ with ⟨v₂, s₂⟩
        cases α v₁ <;> cases s₁ <;> cases α v₂ <;> cases s₂ <;> rfl
      · simp only [Clause.eval, Lit.eval, hτY, hτL, List.any_cons, List.any_nil, Bool.or_false]
        rcases ℓ₁ with ⟨v₁, s₁⟩; rcases ℓ₂ with ⟨v₂, s₂⟩
        cases α v₁ <;> cases s₁ <;> cases α v₂ <;> cases s₂ <;> rfl

end SatAndPseudoNegations

/-! ## Section 4: `Lemma 7.2`, Jeřábek `Lemma 7.3`, Pudlák `Section 7.2` / `Thm 7.4`, & `Cor 5.7` Wiring -/

section ConstructiveContrapositionAndPudlak

/-! ### Reusable Valid `DAGRes` Derivation Builder (`DAGDeriv` & `peelLits`) -/

/-- Concatenation law for `dagStepsValid`: a concatenated derivation is valid iff the prefix is
valid and the suffix is valid relative to the accumulated clauses. -/
theorem dagStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ss ih =>
      rw [List.cons_append, dagStepsValid, ih, dagStepsValid, Bool.and_assoc, List.map_cons,
        List.append_assoc, List.singleton_append]

/-- Stepwise extraction from `dagStepsValid`: every step at index `i` is locally valid against the
previous derived clauses `prev ++ (steps.take i).map DAGResStep.clause`. -/
theorem dagStepsValid_step_valid {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {steps : List (DAGResStep n)} (hv : dagStepsValid cnf prev steps = true)
    {i : Nat} (hi : i < steps.length) :
    (steps[i]'hi).isValid cnf (prev ++ (steps.take i).map DAGResStep.clause) = true := by
  induction steps generalizing prev i with
  | nil => cases hi
  | cons s ss ih =>
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      cases i with
      | zero => simpa using hv.1
      | succ k =>
          have hk : k < ss.length := Nat.lt_of_succ_lt_succ hi
          have h := ih hv.2 hk
          simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using h

/-- A validated prefix of a `DAGResProof cnf`, maintaining `dagStepsValid cnf [] steps = true`
so constructive proofs (`Lemma 7.2`, `Lemma 7.3`, Pudlák `Section 7.2`, and `Theorem 7.4`) can
append axiom, weakening, and resolution steps with automatic validity and exact size tracking. -/
structure DAGDeriv {n : Nat} (cnf : CNF n) where
  -- Accumulated derivation steps.
  steps : List (DAGResStep n)
  -- Proof that `steps` forms a valid DAG Resolution derivation from `cnf`.
  valid : dagStepsValid cnf [] steps = true

/-- Derived clauses of a `DAGDeriv` (indexed identically to `steps`). -/
def DAGDeriv.clauses {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) : List (Clause n) :=
  D.steps.map DAGResStep.clause

/-- Length equality `D.clauses.length = D.steps.length`. -/
@[simp] theorem DAGDeriv.clauses_length {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) :
    D.clauses.length = D.steps.length :=
  List.length_map _

/-- Empty valid derivation over any CNF. -/
def DAGDeriv.empty {n : Nat} (cnf : CNF n) : DAGDeriv cnf :=
  ⟨[], rfl⟩

/-- Append one validated step `st` to `D : DAGDeriv cnf`. -/
def DAGDeriv.snoc {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (st : DAGResStep n)
    (hst : st.isValid cnf D.clauses = true) : DAGDeriv cnf :=
  ⟨D.steps ++ [st], by
    rw [dagStepsValid_append, D.valid, Bool.true_and, List.nil_append]
    simp only [dagStepsValid, DAGDeriv.clauses] at hst ⊢
    simp [hst]⟩

/-- Clause lookup after `DAGDeriv.snoc` at an existing index `j < D.steps.length`. -/
theorem DAGDeriv.snoc_clauses_lt {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (st : DAGResStep n)
    (hst : st.isValid cnf D.clauses = true) {j : Nat} (hj : j < D.steps.length) :
    (D.snoc st hst).clauses[j]'(by simp [DAGDeriv.snoc]; omega) =
      D.clauses[j]'(by simpa using hj) := by
  simp only [DAGDeriv.snoc, DAGDeriv.clauses, List.map_append, List.map_singleton]
  exact List.getElem_append_left (by simpa using hj)

/-- Clause lookup after `DAGDeriv.snoc` at the newly appended index `D.steps.length`. -/
theorem DAGDeriv.snoc_clauses_last {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (st : DAGResStep n)
    (hst : st.isValid cnf D.clauses = true) :
    (D.snoc st hst).clauses[D.steps.length]'(by simp [DAGDeriv.snoc]) = st.clause := by
  simp only [DAGDeriv.snoc, DAGDeriv.clauses, List.map_append, List.map_singleton]
  have hlen : (D.steps.map DAGResStep.clause).length = D.steps.length := List.length_map _
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

/-- Append an axiom clause `c ∈ cnf` to `D`. -/
def DAGDeriv.addAxiom {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (c : Clause n) (hc : c ∈ cnf) :
    DAGDeriv cnf :=
  D.snoc (.axiomClause c) (decide_eq_true hc)

/-- Existing clause preservation for `DAGDeriv.addAxiom`. -/
theorem DAGDeriv.addAxiom_clauses_lt {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (c : Clause n)
    (hc : c ∈ cnf) {j : Nat} (hj : j < D.steps.length) :
    (D.addAxiom c hc).clauses[j]'(by simp [DAGDeriv.addAxiom, DAGDeriv.snoc]; omega) =
      D.clauses[j]'(by simpa using hj) :=
  D.snoc_clauses_lt _ _ hj

/-- Last clause lookup for `DAGDeriv.addAxiom`. -/
theorem DAGDeriv.addAxiom_clauses_last {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (c : Clause n)
    (hc : c ∈ cnf) :
    (D.addAxiom c hc).clauses[D.steps.length]'(by simp [DAGDeriv.addAxiom, DAGDeriv.snoc]) = c :=
  D.snoc_clauses_last _ _

/-- Append a weakening step deriving `c` from `D.clauses[idx] ⊆ c`. -/
def DAGDeriv.addWeaken {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (idx : Nat)
    (hidx : idx < D.steps.length) (c : Clause n)
    (hsub : ∀ ℓ ∈ D.clauses[idx]'(by simpa using hidx), ℓ ∈ c) : DAGDeriv cnf :=
  D.snoc (.weaken idx c) (by
    dsimp only [DAGResStep.isValid]
    rw [List.getElem?_eq_getElem (by simpa using hidx)]
    exact List.all_eq_true.mpr fun ℓ hℓ => decide_eq_true (hsub ℓ hℓ))

/-- Existing clause preservation for `DAGDeriv.addWeaken`. -/
theorem DAGDeriv.addWeaken_clauses_lt {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (idx : Nat)
    (hidx : idx < D.steps.length) (c : Clause n)
    (hsub : ∀ ℓ ∈ D.clauses[idx]'(by simpa using hidx), ℓ ∈ c) {j : Nat} (hj : j < D.steps.length) :
    (D.addWeaken idx hidx c hsub).clauses[j]'(by simp [DAGDeriv.addWeaken, DAGDeriv.snoc]; omega) =
      D.clauses[j]'(by simpa using hj) :=
  D.snoc_clauses_lt _ _ hj

/-- Last clause lookup for `DAGDeriv.addWeaken`. -/
theorem DAGDeriv.addWeaken_clauses_last {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (idx : Nat)
    (hidx : idx < D.steps.length) (c : Clause n)
    (hsub : ∀ ℓ ∈ D.clauses[idx]'(by simpa using hidx), ℓ ∈ c) :
    (D.addWeaken idx hidx c hsub).clauses[D.steps.length]'(by simp [DAGDeriv.addWeaken, DAGDeriv.snoc]) = c :=
  D.snoc_clauses_last _ _

/-- Append a resolution step on pivot `v` between `D.clauses[iL]` (positive) and `D.clauses[iR]`
(negative) deriving clause `c`. -/
def DAGDeriv.addResolve {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (v : Fin n)
    (iL iR : Nat) (hiL : iL < D.steps.length) (hiR : iR < D.steps.length) (c : Clause n)
    (hpos : ⟨v, true⟩ ∈ D.clauses[iL]'(by simpa using hiL))
    (hneg : ⟨v, false⟩ ∈ D.clauses[iR]'(by simpa using hiR))
    (hL : ∀ ℓ ∈ D.clauses[iL]'(by simpa using hiL), ℓ = ⟨v, true⟩ ∨ ℓ ∈ c)
    (hR : ∀ ℓ ∈ D.clauses[iR]'(by simpa using hiR), ℓ = ⟨v, false⟩ ∨ ℓ ∈ c) : DAGDeriv cnf :=
  D.snoc (.resolve v iL iR c) (by
    dsimp only [DAGResStep.isValid]
    have hgL : D.clauses[iL]? = some (D.clauses[iL]'(by simpa using hiL)) :=
      List.getElem?_eq_getElem (by simpa using hiL)
    have hgR : D.clauses[iR]? = some (D.clauses[iR]'(by simpa using hiR)) :=
      List.getElem?_eq_getElem (by simpa using hiR)
    rw [hgL, hgR]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    exact ⟨⟨⟨hpos, hneg⟩, hL⟩, hR⟩)

/-- Finalize a `DAGDeriv cnf` whose last step is `[]` (or weakens an existing `[]` index) into a
`DAGResProof cnf`. -/
def DAGDeriv.finishAtNil {n : Nat} {cnf : CNF n} (D : DAGDeriv cnf) (idx : Nat)
    (hidx : idx < D.steps.length) (hnil : D.clauses[idx]'(by simpa using hidx) = []) :
    { π : DAGResProof cnf // π.size = D.steps.length + 1 } :=
  let D' := D.addWeaken idx hidx [] (fun ℓ hℓ => by rw [hnil] at hℓ; cases hℓ)
  have hne : D'.steps ≠ [] := by simp [D', DAGDeriv.addWeaken, DAGDeriv.snoc]
  ⟨⟨D'.steps, D'.valid, hne, by simp [D', DAGDeriv.addWeaken, DAGDeriv.snoc, DAGResStep.clause]⟩,
    by simp [DAGResProof.size, D', DAGDeriv.addWeaken, DAGDeriv.snoc]⟩

/-- Reusable literal-peeling combinator: given `D` with `D.clauses[curIdx] = base ++ rem` and, for
every `ℓ ∈ rem`, an already-derived index `idxOf ℓ < D.steps.length` whose clause contains
`⟨ℓ.var, !ℓ.sign⟩` and otherwise lies in `base`, appends exactly `rem.length` resolution steps
deriving `base` at the final index `D'.steps.length - 1` (while preserving all existing indices). -/
noncomputable def peelLits {n : Nat} {cnf : CNF n} (base : Clause n) (rem : Clause n)
    (D : DAGDeriv cnf) (curIdx : Nat) (hcur : curIdx < D.steps.length)
    (hcur_eq : D.clauses[curIdx]'(by simpa using hcur) = base ++ rem)
    (hkill : ∀ ℓ ∈ rem, ∃ j : Nat, ∃ hj : j < D.steps.length,
      ⟨ℓ.var, !ℓ.sign⟩ ∈ D.clauses[j]'(by simpa using hj) ∧
      ∀ u ∈ D.clauses[j]'(by simpa using hj), u = ⟨ℓ.var, !ℓ.sign⟩ ∨ u ∈ base) :
    { r : DAGDeriv cnf × Nat //
      r.1.steps.length = D.steps.length + rem.length ∧
      r.2 < r.1.steps.length ∧
      (∀ j (hj : j < D.steps.length) (hj' : j < r.1.steps.length),
        r.1.clauses[j]'(by simpa using hj') = D.clauses[j]'(by simpa using hj)) ∧
      (∀ h2 : r.2 < r.1.steps.length, r.1.clauses[r.2]'(by simpa using h2) = base) } := by
  induction rem generalizing D curIdx with
  | nil =>
      refine ⟨(D, curIdx), by simp, hcur, fun j hj _ => rfl, fun _ => ?_⟩
      simpa using hcur_eq
  | cons ℓ rest ih =>
      classical
      have hℓ_spec := hkill ℓ List.mem_cons_self
      let j := hℓ_spec.choose
      have hj : j < D.steps.length := hℓ_spec.choose_spec.choose
      have hneg := hℓ_spec.choose_spec.choose_spec.1
      have hsub := hℓ_spec.choose_spec.choose_spec.2
      have hℓ_in : ℓ ∈ D.clauses[curIdx]'(by simpa using hcur) := by rw [hcur_eq]; simp
      have hcur_sub : ∀ u ∈ D.clauses[curIdx]'(by simpa using hcur),
          u = ℓ ∨ u ∈ base ++ rest := by
        intro u hu; rw [hcur_eq] at hu
        rcases List.mem_append.mp hu with hb | hr
        · exact Or.inr (List.mem_append_left _ hb)
        · rcases List.mem_cons.mp hr with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ hrest)
      let D₁ : DAGDeriv cnf :=
        if hs : ℓ.sign = true then
          D.addResolve ℓ.var curIdx j hcur hj (base ++ rest)
            (by rcases ℓ with ⟨v, s⟩; cases hs; exact hℓ_in)
            (by rcases ℓ with ⟨v, s⟩; cases hs; exact hneg)
            (fun u hu => by rcases ℓ with ⟨v, s⟩; cases hs; exact hcur_sub u hu)
            (fun u hu => by
              rcases ℓ with ⟨v, s⟩; cases hs
              rcases hsub u hu with rfl | hb
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_left _ hb))
        else
          have hsf : ℓ.sign = false := by cases h : ℓ.sign <;> simp_all
          D.addResolve ℓ.var j curIdx hj hcur (base ++ rest)
            (by rcases ℓ with ⟨v, s⟩; cases hsf; exact hneg)
            (by rcases ℓ with ⟨v, s⟩; cases hsf; exact hℓ_in)
            (fun u hu => by
              rcases ℓ with ⟨v, s⟩; cases hsf
              rcases hsub u hu with rfl | hb
              · exact Or.inl rfl
              · exact Or.inr (List.mem_append_left _ hb))
            (fun u hu => by rcases ℓ with ⟨v, s⟩; cases hsf; exact hcur_sub u hu)
      have hD1_len : D₁.steps.length = D.steps.length + 1 := by
        dsimp only [D₁]; split_ifs <;> simp [DAGDeriv.addResolve, DAGDeriv.snoc]
      have hD1_old : ∀ k (hk : k < D.steps.length),
          D₁.clauses[k]'(by simp [hD1_len]; omega) = D.clauses[k]'(by simpa using hk) := by
        intro k hk; dsimp only [D₁]
        split_ifs <;> exact D.snoc_clauses_lt _ _ hk
      have hD1_last : D₁.clauses[D.steps.length]'(by simp [hD1_len]) = base ++ rest := by
        dsimp only [D₁]; split_ifs <;> exact D.snoc_clauses_last _ _
      have hkill_rest : ∀ ℓ' ∈ rest, ∃ j' : Nat, ∃ hj' : j' < D₁.steps.length,
          ⟨ℓ'.var, !ℓ'.sign⟩ ∈ D₁.clauses[j']'(by simpa using hj') ∧
          ∀ u ∈ D₁.clauses[j']'(by simpa using hj'), u = ⟨ℓ'.var, !ℓ'.sign⟩ ∨ u ∈ base := by
        intro ℓ' hℓ'
        obtain ⟨j', hj', hn', hs'⟩ := hkill ℓ' (List.mem_cons_of_mem _ hℓ')
        refine ⟨j', by omega, ?_, ?_⟩
        · rw [hD1_old j' hj']; exact hn'
        · intro u hu; rw [hD1_old j' hj'] at hu; exact hs' u hu
      let res := ih D₁ D.steps.length (by omega) hD1_last hkill_rest
      refine ⟨res.1, by have := res.2.1; simp only [List.length_cons]; omega, res.2.2.1, ?_, res.2.2.2.2⟩
      intro k hk hk'
      rw [res.2.2.2.1 k (by omega) hk', hD1_old k hk]

/-! ### Constructive `Lemma 7.2` (Linear-Size Refutation of `ψ ∧ ∼ψ`) -/

/-- **Lemma 7.2 Part 2 (`aadk25_lemma_7_2_pseudoNeg_linear_refutation`):**
For every CNF formula `ψ : CNF n`, `liftLeftCNF ψ.length ψ ++ pseudoNegCNF ψ` has an explicit,
constructive `DAGResProof` of linear size `≤ 2 * (ψ.map List.length).sum + 3 * ψ.length + 2`. -/
noncomputable def aadk25_lemma_7_2_pseudoNeg_linear_refutation {n : Nat} (ψ : CNF n) :
    { π : DAGResProof (liftLeftCNF ψ.length ψ ++ pseudoNegCNF ψ) //
      π.size ≤ 2 * (ψ.map List.length).sum + 3 * ψ.length + 2 } := by
  let cnf := liftLeftCNF ψ.length ψ ++ pseudoNegCNF ψ
  have buildMistakes : ∀ (L : List (Fin ψ.length)) (D : DAGDeriv cnf),
      { D' : DAGDeriv cnf //
        D.steps.length ≤ D'.steps.length ∧
        D'.steps.length ≤ D.steps.length + 2 * (L.map fun i => ψ[i.val].length).sum + 2 * L.length ∧
        (∀ j (hj : j < D.steps.length) (hj' : j < D'.steps.length),
          D'.clauses[j]'(by simpa using hj') = D.clauses[j]'(by simpa using hj)) ∧
        (∀ i ∈ L, ∃ j : Nat, ∃ hj : j < D'.steps.length,
          D'.clauses[j]'(by simpa using hj) = [⟨mistakeVar n ψ.length i, false⟩]) } := by
    intro L; induction L with
    | nil =>
        intro D; refine ⟨D, Nat.le_refl _, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
    | cons i rest ih =>
        intro D
        have hax_i : liftLeftClause ψ.length ψ[i.val] ∈ cnf :=
          List.mem_append_left _ (List.mem_map.mpr ⟨ψ[i.val], List.getElem_mem i.isLt, rfl⟩)
        let D1 := D.addAxiom (liftLeftClause ψ.length ψ[i.val]) hax_i
        have hD1_len : D1.steps.length = D.steps.length + 1 := by simp [D1, DAGDeriv.addAxiom, DAGDeriv.snoc]
        have hD1_last : D1.clauses[D.steps.length]'(by simp [hD1_len]) = liftLeftClause ψ.length ψ[i.val] :=
          D.addAxiom_clauses_last _ hax_i
        let D2 := D1.addWeaken D.steps.length (by omega)
          ([⟨mistakeVar n ψ.length i, false⟩] ++ liftLeftClause ψ.length ψ[i.val])
          (fun u hu => by rw [hD1_last] at hu; exact List.mem_append_right _ hu)
        have hD2_len : D2.steps.length = D.steps.length + 2 := by
          simp [D2, DAGDeriv.addWeaken, DAGDeriv.snoc, hD1_len]
        have hD2_last : D2.clauses[D.steps.length + 1]'(by simp [hD2_len]) =
            [⟨mistakeVar n ψ.length i, false⟩] ++ liftLeftClause ψ.length ψ[i.val] := by
          have h := D1.addWeaken_clauses_last D.steps.length (by omega)
            ([⟨mistakeVar n ψ.length i, false⟩] ++ liftLeftClause ψ.length ψ[i.val])
            (fun u hu => by rw [hD1_last] at hu; exact List.mem_append_right _ hu)
          simpa [D2, hD1_len] using h
        have addBins : ∀ (cs : Clause n) (hsub_i : ∀ ℓ ∈ cs, ℓ ∈ ψ[i.val]) (D₀ : DAGDeriv cnf),
            { D' : DAGDeriv cnf //
              D'.steps.length = D₀.steps.length + cs.length ∧
              (∀ j (hj : j < D₀.steps.length) (hj' : j < D'.steps.length),
                D'.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) ∧
              (∀ ℓ ∈ cs, ∃ j : Nat, ∃ hj : j < D'.steps.length,
                D'.clauses[j]'(by simpa using hj) =
                  [⟨mistakeVar n ψ.length i, false⟩, ⟨liftLeftVar n ψ.length ℓ.var, !ℓ.sign⟩]) } := by
          intro cs; induction cs with
          | nil => intro _ D₀; exact ⟨D₀, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
          | cons ℓ ls ihc =>
              intro hsub_i D₀
              have hmem_neg : [⟨mistakeVar n ψ.length i, false⟩, ⟨liftLeftVar n ψ.length ℓ.var, !ℓ.sign⟩] ∈ cnf := by
                refine List.mem_append_right _ ?_
                simp only [pseudoNegCNF, List.mem_append]; right
                exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
                  List.mem_map.mpr ⟨ℓ, hsub_i ℓ List.mem_cons_self, rfl⟩⟩
              let Da := D₀.addAxiom _ hmem_neg
              have hDa_len : Da.steps.length = D₀.steps.length + 1 := by simp [Da, DAGDeriv.addAxiom, DAGDeriv.snoc]
              rcases ihc (fun x hx => hsub_i x (List.mem_cons_of_mem _ hx)) Da with ⟨Dr, hDr_len, hDr_old, hDr_mem⟩
              refine ⟨Dr, by simp only [List.length_cons]; omega, ?_, ?_⟩
              · intro j hj hj'
                exact (hDr_old j (by omega) hj').trans (D₀.addAxiom_clauses_lt _ hmem_neg hj)
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hls
                · refine ⟨D₀.steps.length, by omega, ?_⟩
                  exact (hDr_old D₀.steps.length (by omega) (by omega)).trans (D₀.addAxiom_clauses_last _ hmem_neg)
                · exact hDr_mem x hls
        rcases addBins ψ[i.val] (fun _ h => h) D2 with ⟨D3, hD3_len0, hD3_old, hD3_mem⟩
        have hD3_len : D3.steps.length = D.steps.length + 2 + ψ[i.val].length := by omega
        have hD3_cur : D3.clauses[D.steps.length + 1]'(by simp [hD3_len]; omega) =
            [⟨mistakeVar n ψ.length i, false⟩] ++ liftLeftClause ψ.length ψ[i.val] := by
          rw [hD3_old (D.steps.length + 1) (by omega) (by omega), hD2_last]
        have hkill_i : ∀ lt ∈ liftLeftClause ψ.length ψ[i.val],
            ∃ j : Nat, ∃ hj : j < D3.steps.length,
              ⟨lt.var, !lt.sign⟩ ∈ D3.clauses[j]'(by simpa using hj) ∧
              ∀ u ∈ D3.clauses[j]'(by simpa using hj),
                u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ ([⟨mistakeVar n ψ.length i, false⟩] : Clause _) := by
          intro lt hlt; obtain ⟨ℓ, hℓ_mem, rfl⟩ := List.mem_map.mp hlt
          obtain ⟨j, hj, hj_eq⟩ := hD3_mem ℓ hℓ_mem
          refine ⟨j, hj, by rw [hj_eq]; simp, fun u hu => ?_⟩
          rw [hj_eq] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact Or.inr List.mem_cons_self
          · exact Or.inl rfl
        rcases peelLits [⟨mistakeVar n ψ.length i, false⟩] (liftLeftClause ψ.length ψ[i.val])
          D3 (D.steps.length + 1) (by omega) hD3_cur hkill_i with ⟨⟨D4, unitIdx⟩, hD4_len0, hunit_lt, hD4_old, hD4_eq⟩
        dsimp only at hD4_len0 hunit_lt hD4_old hD4_eq
        have hD4_len : D4.steps.length = D.steps.length + 2 * ψ[i.val].length + 2 := by
          simp only [liftLeftClause, List.length_map] at hD4_len0; omega
        rcases ih D4 with ⟨Dr, hDr_ge, hDr_le, hDr_old, hDr_mem⟩
        refine ⟨Dr, by omega, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        · intro j hj hj'
          have h1 := D.addAxiom_clauses_lt _ hax_i hj
          have h2 : D2.clauses[j]'(by simp [hD2_len]; omega) = D1.clauses[j]'(by simp [hD1_len]; omega) :=
            D1.addWeaken_clauses_lt D.steps.length (by omega) _ _ (by omega)
          exact (hDr_old j (by omega) hj').trans ((hD4_old j (by omega) (by omega)).trans
            ((hD3_old j (by omega) (by omega)).trans (h2.trans h1)))
        · intro i' hi'
          rcases List.mem_cons.mp hi' with rfl | hrest
          · refine ⟨unitIdx, by omega, ?_⟩
            exact (hDr_old unitIdx hunit_lt (by omega)).trans (hD4_eq hunit_lt)
          · exact hDr_mem i' hrest
  rcases buildMistakes (List.finRange ψ.length) (DAGDeriv.empty cnf) with ⟨Dm, _, hDm_le0, _, hDm_mem⟩
  have hsum_eq : ((List.finRange ψ.length).map fun i => ψ[i.val].length).sum = (ψ.map List.length).sum := by
    congr 1; apply List.ext_getElem (by simp); intro k h1 h2; simp
  have hDm_len : Dm.steps.length ≤ 2 * (ψ.map List.length).sum + 2 * ψ.length := by
    rw [hsum_eq, List.length_finRange] at hDm_le0; simpa [DAGDeriv.empty] using hDm_le0
  let globClause : Clause (n + ψ.length) := (List.finRange ψ.length).map fun i => ⟨mistakeVar n ψ.length i, true⟩
  have hglob_mem : globClause ∈ cnf := by
    refine List.mem_append_right _ ?_; simp [pseudoNegCNF, globClause]
  let Dg := Dm.addAxiom globClause hglob_mem
  have hDg_len : Dg.steps.length = Dm.steps.length + 1 := by simp [Dg, DAGDeriv.addAxiom, DAGDeriv.snoc]
  have hDg_last : Dg.clauses[Dm.steps.length]'(by simp [hDg_len]) = [] ++ globClause :=
    Dm.addAxiom_clauses_last globClause hglob_mem
  have hkill_g : ∀ lt ∈ globClause, ∃ j : Nat, ∃ hj : j < Dg.steps.length,
      ⟨lt.var, !lt.sign⟩ ∈ Dg.clauses[j]'(by simpa using hj) ∧
      ∀ u ∈ Dg.clauses[j]'(by simpa using hj), u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ ([] : Clause _) := by
    intro lt hlt; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
    obtain ⟨j, hj, hj_eq⟩ := hDm_mem i (List.mem_finRange i)
    refine ⟨j, by omega, by rw [Dm.addAxiom_clauses_lt _ hglob_mem hj, hj_eq]; simp, fun u hu => ?_⟩
    rw [Dm.addAxiom_clauses_lt _ hglob_mem hj, hj_eq] at hu
    simp only [List.mem_singleton] at hu; exact Or.inl hu
  rcases peelLits [] globClause Dg Dm.steps.length (by omega) hDg_last hkill_g with
    ⟨⟨Df, fIdx⟩, hDf_len, hf_lt, _, hf_eq⟩
  dsimp only at hDf_len hf_lt hf_eq
  rcases Df.finishAtNil fIdx hf_lt (hf_eq hf_lt) with ⟨π, hπ_sz⟩
  have hgl : globClause.length = ψ.length := by simp [globClause]
  exact ⟨π, by omega⟩

/-! ### Constructive Jeřábek Contraposition (`Lemma 7.3` & `Proposition 9.4`) -/

/-- A clause is tautological iff it contains some variable both positively and negatively. -/
def IsTautClause {n : Nat} (c : Clause n) : Prop :=
  ∃ v : Fin n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c

/-- Decidability of `IsTautClause`. -/
instance instDecidableIsTautClause {n : Nat} (c : Clause n) : Decidable (IsTautClause c) :=
  decidable_of_iff (∃ v ∈ List.finRange n, ⟨v, true⟩ ∈ c ∧ ⟨v, false⟩ ∈ c)
    ⟨fun ⟨v, _, h1, h2⟩ => ⟨v, h1, h2⟩, fun ⟨v, h1, h2⟩ => ⟨v, List.mem_finRange v, h1, h2⟩⟩

/-- **Lemma 7.3 Step 2 (`compileClauseRefutation`):**
For any non-tautological clause `C : Clause n`, any `DAGResProof` of
`φ ++ C.map (fun ℓ => [⟨ℓ.var, !ℓ.sign⟩])` compiles forward in at most `π_C.size` steps into a
`DAGDeriv φ` deriving a subclause of `C`. -/
noncomputable def compileClauseRefutation {n : Nat} (φ : CNF n) (C : Clause n) (hnt : ¬IsTautClause C)
    (π_C : DAGResProof (φ ++ C.map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩])) (D₀ : DAGDeriv φ) :
    { r : DAGDeriv φ × Nat //
      D₀.steps.length ≤ r.1.steps.length ∧
      r.1.steps.length ≤ D₀.steps.length + π_C.size ∧
      r.2 < r.1.steps.length ∧
      (∀ j (hj : j < D₀.steps.length) (hj' : j < r.1.steps.length),
        r.1.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) ∧
      (∀ h2 : r.2 < r.1.steps.length, ∀ u ∈ r.1.clauses[r.2]'(by simpa using h2), u ∈ C) } := by
  classical
  let cnfC := φ ++ C.map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩]
  let State (k : Nat) :=
    { p : DAGDeriv φ × List (Option Nat) //
      D₀.steps.length ≤ p.1.steps.length ∧
      p.1.steps.length ≤ D₀.steps.length + k ∧
      p.2.length = k ∧
      (∀ j (hj : j < D₀.steps.length) (hj' : j < p.1.steps.length),
        p.1.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) ∧
      (∀ t (ht : t < k) (ht' : t < π_C.steps.length) (ht2 : t < p.2.length),
        match p.2[t]'ht2 with
        | none => ∃ ℓ ∈ C, ⟨ℓ.var, !ℓ.sign⟩ ∈ (π_C.steps[t]'ht').clause
        | some idx => idx < p.1.steps.length ∧ ∀ (hidx : idx < p.1.steps.length),
            ∀ u ∈ p.1.clauses[idx]'(by simpa using hidx), u ∈ (π_C.steps[t]'ht').clause ∨ u ∈ C) }
  have run : ∀ k (hk : k ≤ π_C.steps.length), State k := by
    intro k; induction k with
    | zero =>
        intro _
        exact ⟨(D₀, []), Nat.le_refl _, by simp, rfl, fun _ _ _ => rfl, fun t ht => by cases ht⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨⟨D, tbl⟩, hDge, hDlen, hTlen, hOld, hInv⟩
        dsimp only at hDge hDlen hTlen hOld hInv
        have hk_lt : k < π_C.steps.length := hk
        let step := π_C.steps[k]'hk_lt
        let prevCl := (π_C.steps.take k).map DAGResStep.clause
        have hprev_len : prevCl.length = k := by simp [prevCl, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
        have hstep_v : step.isValid cnfC prevCl = true := by
          have hv := dagStepsValid_step_valid π_C.valid hk_lt
          rw [List.nil_append] at hv; exact hv
        have mkNext : ∀ (D' : DAGDeriv φ) (entry : Option Nat),
            D.steps.length ≤ D'.steps.length →
            D'.steps.length ≤ D.steps.length + 1 →
            (∀ j (hj : j < D.steps.length) (hj' : j < D'.steps.length),
              D'.clauses[j]'(by simpa using hj') = D.clauses[j]'(by simpa using hj)) →
            (match entry with
              | none => ∃ ℓ ∈ C, ⟨ℓ.var, !ℓ.sign⟩ ∈ step.clause
              | some idx => idx < D'.steps.length ∧ ∀ (hidx : idx < D'.steps.length),
                  ∀ u ∈ D'.clauses[idx]'(by simpa using hidx), u ∈ step.clause ∨ u ∈ C) →
            State (k + 1) := by
          intro D' entry hge' hlen' hold' hentry
          let tbl' := tbl ++ [entry]
          refine ⟨(D', tbl'), by dsimp only; omega, by dsimp only; omega, by simp [tbl', hTlen], ?_, ?_⟩
          · intro j hj hj'; dsimp only at hj' ⊢; rw [hold' j (by omega) hj', hOld j hj (by omega)]
          · intro t ht ht' ht2
            by_cases htk : t < k
            · have hget : tbl'[t]'ht2 = tbl[t]'(by omega) := List.getElem_append_left (by omega)
              dsimp only; rw [hget]
              have hi := hInv t htk ht' (by omega)
              cases htv : tbl[t]'(by omega) with
              | none => simpa [htv] using hi
              | some idx =>
                  rw [htv] at hi
                  refine ⟨by omega, fun hidx' u hu => ?_⟩
                  rw [hold' idx hi.1 hidx'] at hu; exact hi.2 hi.1 u hu
            · have hteq : t = k := by omega
              subst hteq
              have hget : tbl'[t]'ht2 = entry := by
                dsimp only [tbl']; rw [List.getElem_append_right (by omega)]; simp [hTlen]
              dsimp only; rw [hget]; exact hentry
        cases hst : step with
        | axiomClause c =>
            rw [hst] at hstep_v
            have hc_mem : c ∈ cnfC := of_decide_eq_true hstep_v
            by_cases hcφ : c ∈ φ
            · let D' := D.addAxiom c hcφ
              refine mkNext D' (some D.steps.length) (by simp [D', DAGDeriv.addAxiom, DAGDeriv.snoc])
                (by simp [D', DAGDeriv.addAxiom, DAGDeriv.snoc])
                (fun j hj _ => D.addAxiom_clauses_lt c hcφ hj)
                ⟨by simp [D', DAGDeriv.addAxiom, DAGDeriv.snoc], ?_⟩
              intro _ u hu; rw [D.addAxiom_clauses_last c hcφ] at hu
              simp only [hst, DAGResStep.clause]; exact Or.inl hu
            · refine mkNext D none (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl) ?_
              rcases List.mem_append.mp hc_mem with h1 | h2
              · exact False.elim (hcφ h1)
              · obtain ⟨ℓ, hℓC, rfl⟩ := List.mem_map.mp h2
                exact ⟨ℓ, hℓC, by simp [hst, DAGResStep.clause]⟩
        | weaken i c =>
            rw [hst] at hstep_v; dsimp only [DAGResStep.isValid] at hstep_v
            have hi_lt : i < k := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hstep_v; cases hstep_v
            have hget_prev : prevCl[i]? = some (π_C.steps[i]'(by omega)).clause := by
              rw [List.getElem?_eq_getElem (by omega)]; simp [prevCl]
            rw [hget_prev] at hstep_v
            have hsub_ic : ∀ u ∈ (π_C.steps[i]'(by omega)).clause, u ∈ c := fun u hu =>
              of_decide_eq_true (List.all_eq_true.mp hstep_v u hu)
            have hi_inv := hInv i hi_lt (by omega) (by omega)
            cases hti : tbl[i]'(by omega) with
            | none =>
                rw [hti] at hi_inv
                exact mkNext D none (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl) (by
                  obtain ⟨ℓ, hℓC, hℓin⟩ := hi_inv
                  exact ⟨ℓ, hℓC, by simp only [hst, DAGResStep.clause]; exact hsub_ic _ hℓin⟩)
            | some idx =>
                rw [hti] at hi_inv
                exact mkNext D (some idx) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                  ⟨hi_inv.1, fun hidx u hu => by
                    simp only [hst, DAGResStep.clause]
                    rcases hi_inv.2 hidx u hu with h1 | h2
                    · exact Or.inl (hsub_ic u h1)
                    · exact Or.inr h2⟩
        | resolve v iL iR c =>
            rw [hst] at hstep_v; dsimp only [DAGResStep.isValid] at hstep_v
            have hiL : iL < k := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hstep_v; cases hstep_v
            have hiR : iR < k := by
              by_contra hge
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega)] at hstep_v
              cases hstep_v
            have hgL : prevCl[iL]? = some (π_C.steps[iL]'(by omega)).clause := by
              rw [List.getElem?_eq_getElem (by omega)]; simp [prevCl]
            have hgR : prevCl[iR]? = some (π_C.steps[iR]'(by omega)).clause := by
              rw [List.getElem?_eq_getElem (by omega)]; simp [prevCl]
            rw [hgL, hgR] at hstep_v
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hstep_v
            have hsubL : ∀ u ∈ (π_C.steps[iL]'(by omega)).clause, u = ⟨v, true⟩ ∨ u ∈ c := hstep_v.1.2
            have hsubR : ∀ u ∈ (π_C.steps[iR]'(by omega)).clause, u = ⟨v, false⟩ ∨ u ∈ c := hstep_v.2
            by_cases hkill : ∃ ℓ ∈ C, ⟨ℓ.var, !ℓ.sign⟩ ∈ c
            · exact mkNext D none (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                (by simpa [hst, DAGResStep.clause] using hkill)
            · have hinvL := hInv iL hiL (by omega) (by omega)
              have hinvR := hInv iR hiR (by omega) (by omega)
              cases htL : tbl[iL]'(by omega) with
              | none =>
                  rw [htL] at hinvL
                  have hvfC : ⟨v, false⟩ ∈ C := by
                    obtain ⟨ℓ, hℓC, hℓin⟩ := hinvL
                    rcases hsubL _ hℓin with heq | hinc
                    · have : ℓ = ⟨v, false⟩ := by rcases ℓ with ⟨w, s⟩; cases s <;> simp_all
                      subst this; exact hℓC
                    · exact False.elim (hkill ⟨ℓ, hℓC, hinc⟩)
                  cases htR : tbl[iR]'(by omega) with
                  | none =>
                      rw [htR] at hinvR
                      exact False.elim (by
                        obtain ⟨ℓ', hℓ'C, hℓ'in⟩ := hinvR
                        rcases hsubR _ hℓ'in with heq' | hinc'
                        · have : ℓ' = ⟨v, true⟩ := by rcases ℓ' with ⟨w, s⟩; cases s <;> simp_all
                          subst this; exact hnt ⟨v, hℓ'C, hvfC⟩
                        · exact hkill ⟨ℓ', hℓ'C, hinc'⟩)
                  | some jR =>
                      rw [htR] at hinvR
                      refine mkNext D (some jR) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                        ⟨hinvR.1, fun hjR u hu => ?_⟩
                      simp only [hst, DAGResStep.clause]
                      rcases hinvR.2 hjR u hu with h1 | h2
                      · rcases hsubR u h1 with rfl | huc
                        · exact Or.inr hvfC
                        · exact Or.inl huc
                      · exact Or.inr h2
              | some jL =>
                  rw [htL] at hinvL
                  cases htR : tbl[iR]'(by omega) with
                  | none =>
                      rw [htR] at hinvR
                      have hvtC : ⟨v, true⟩ ∈ C := by
                        obtain ⟨ℓ', hℓ'C, hℓ'in⟩ := hinvR
                        rcases hsubR _ hℓ'in with heq' | hinc'
                        · have : ℓ' = ⟨v, true⟩ := by rcases ℓ' with ⟨w, s⟩; cases s <;> simp_all
                          subst this; exact hℓ'C
                        · exact False.elim (hkill ⟨ℓ', hℓ'C, hinc'⟩)
                      refine mkNext D (some jL) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                        ⟨hinvL.1, fun hjL u hu => ?_⟩
                      simp only [hst, DAGResStep.clause]
                      rcases hinvL.2 hjL u hu with h1 | h2
                      · rcases hsubL u h1 with rfl | huc
                        · exact Or.inr hvtC
                        · exact Or.inl huc
                      · exact Or.inr h2
                  | some jR =>
                      rw [htR] at hinvR
                      have hjL : jL < D.steps.length := hinvL.1
                      have hjR : jR < D.steps.length := hinvR.1
                      by_cases hpL : ⟨v, true⟩ ∈ D.clauses[jL]'(by simpa using hjL)
                      · by_cases hpR : ⟨v, false⟩ ∈ D.clauses[jR]'(by simpa using hjR)
                        · let cNew :=
                            ((D.clauses[jL]'(by simpa using hjL)).filter fun u => decide (u ≠ ⟨v, true⟩)) ++
                            ((D.clauses[jR]'(by simpa using hjR)).filter fun u => decide (u ≠ ⟨v, false⟩))
                          let D' := D.addResolve v jL jR hjL hjR cNew hpL hpR
                            (fun u hu => by
                              by_cases h : u = ⟨v, true⟩
                              · exact Or.inl h
                              · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true h⟩)))
                            (fun u hu => by
                              by_cases h : u = ⟨v, false⟩
                              · exact Or.inl h
                              · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true h⟩)))
                          refine mkNext D' (some D.steps.length)
                            (by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc])
                            (by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc])
                            (fun j hj _ => D.snoc_clauses_lt _ _ hj)
                            ⟨by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc], fun _ u hu => ?_⟩
                          have hlast : D'.clauses[D.steps.length]'(by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc]) =
                            cNew := D.snoc_clauses_last _ _
                          rw [hlast] at hu; simp only [hst, DAGResStep.clause]
                          rcases List.mem_append.mp hu with huL | huR
                          · obtain ⟨hu1, hne⟩ := List.mem_filter.mp huL
                            have hne' := of_decide_eq_true hne
                            rcases hinvL.2 hjL u hu1 with h1 | h2
                            · rcases hsubL u h1 with rfl | huc
                              · exact False.elim (hne' rfl)
                              · exact Or.inl huc
                            · exact Or.inr h2
                          · obtain ⟨hu1, hne⟩ := List.mem_filter.mp huR
                            have hne' := of_decide_eq_true hne
                            rcases hinvR.2 hjR u hu1 with h1 | h2
                            · rcases hsubR u h1 with rfl | huc
                              · exact False.elim (hne' rfl)
                              · exact Or.inl huc
                            · exact Or.inr h2
                        · refine mkNext D (some jR) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                            ⟨hjR, fun _ u hu => ?_⟩
                          simp only [hst, DAGResStep.clause]
                          rcases hinvR.2 hjR u hu with h1 | h2
                          · rcases hsubR u h1 with rfl | huc
                            · exact False.elim (hpR hu)
                            · exact Or.inl huc
                          · exact Or.inr h2
                      · refine mkNext D (some jL) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                          ⟨hjL, fun _ u hu => ?_⟩
                        simp only [hst, DAGResStep.clause]
                        rcases hinvL.2 hjL u hu with h1 | h2
                        · rcases hsubL u h1 with rfl | huc
                          · exact False.elim (hpL hu)
                          · exact Or.inl huc
                        · exact Or.inr h2
  let final := run π_C.steps.length (Nat.le_refl _)
  have hpos : 0 < π_C.steps.length := List.length_pos_of_ne_nil π_C.nonempty
  have hlast_idx : π_C.steps.length - 1 < π_C.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_eq : (π_C.steps[π_C.steps.length - 1]'hlast_idx).clause = [] := by
    rw [← List.getLast_eq_getElem π_C.nonempty]; exact π_C.last_nil
  have hlt_tbl : π_C.steps.length - 1 < final.1.2.length := by have := final.2.2.2.1; omega
  have hfinal_inv := final.2.2.2.2.2 (π_C.steps.length - 1) hlast_idx hlast_idx hlt_tbl
  cases htlast : final.1.2[π_C.steps.length - 1]'hlt_tbl with
  | none =>
      rw [htlast, hlast_eq] at hfinal_inv
      exact False.elim (by obtain ⟨_, _, hmem⟩ := hfinal_inv; cases hmem)
  | some idx =>
      rw [htlast, hlast_eq] at hfinal_inv
      refine ⟨(final.1.1, idx), final.2.1, final.2.2.1, hfinal_inv.1, final.2.2.2.2.1, fun h2 u hu => ?_⟩
      rcases hfinal_inv.2 h2 u hu with hnil | hC
      · cases hnil
      · exact hC

/-- **Lemma 7.3 (`aadk25_lemma_7_3_resolution_contraposition`, Emil Jeřábek):**
Given a `DAGResProof ψ` (`π_ψ`) and a `DAGResProof (liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ)`
(`π_imp`), constructively builds a `DAGResProof φ` of size
`≤ ψ.length * π_imp.size + π_ψ.size + 1` (for ALL `φ, ψ : CNF n`, even with tautological clauses
in `ψ`). -/
noncomputable def aadk25_lemma_7_3_resolution_contraposition {n : Nat} (φ ψ : CNF n)
    (π_ψ : DAGResProof ψ) (π_imp : DAGResProof (liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ)) :
    { π : DAGResProof φ // π.size ≤ ψ.length * π_imp.size + π_ψ.size + 1 } := by
  classical
  -- Phase 1: Derive a subclause of every non-tautological clause `ψ[i]` from `φ`
  have buildSubclauses : ∀ (L : List (Fin ψ.length)) (D₀ : DAGDeriv φ),
      { D' : DAGDeriv φ //
        D₀.steps.length ≤ D'.steps.length ∧
        D'.steps.length ≤ D₀.steps.length + L.length * π_imp.size ∧
        (∀ j (hj : j < D₀.steps.length) (hj' : j < D'.steps.length),
          D'.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) ∧
        (∀ i ∈ L, ¬IsTautClause ψ[i.val] → ∃ j : Nat, ∃ hj : j < D'.steps.length,
          ∀ u ∈ D'.clauses[j]'(by simpa using hj), u ∈ ψ[i.val]) } := by
    intro L; induction L with
    | nil => intro D₀; exact ⟨D₀, Nat.le_refl _, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
    | cons i rest ih =>
        intro D₀
        by_cases htaut : IsTautClause ψ[i.val]
        · let R := ih D₀
          refine ⟨R.1, R.2.1,
            by have := R.2.2.1; simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
            R.2.2.2.1, fun i' hi' hnt' => ?_⟩
          rcases List.mem_cons.mp hi' with rfl | hrest
          · exact False.elim (hnt' htaut)
          · exact R.2.2.2.2 i' hrest hnt'
        · let restricted := pseudoNeg_restrict_clause_refutation φ ψ i π_imp
          let compiled := compileClauseRefutation φ ψ[i.val] htaut restricted.1 D₀
          let R := ih compiled.1.1
          refine ⟨R.1, by have := compiled.2.1; have := R.2.1; omega, ?_, ?_, ?_⟩
          · have h1 := compiled.2.2.1; have h2 := restricted.2; have h3 := R.2.2.1
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
          · intro j hj hj'
            rw [R.2.2.2.1 j (by have := compiled.2.1; omega) hj',
              compiled.2.2.2.2.1 j hj (by have := compiled.2.1; omega)]
          · intro i' hi' hnt'
            rcases List.mem_cons.mp hi' with rfl | hrest
            · refine ⟨compiled.1.2, by have := compiled.2.2.2.1; have := R.2.1; omega, fun u hu => ?_⟩
              rw [R.2.2.2.1 compiled.1.2 compiled.2.2.2.1
                (by have := compiled.2.2.2.1; have := R.2.1; omega)] at hu
              exact compiled.2.2.2.2.2 compiled.2.2.2.1 u hu
            · exact R.2.2.2.2 i' hrest hnt'
  rcases buildSubclauses (List.finRange ψ.length) (DAGDeriv.empty φ) with ⟨D_init, _, hDinit_le0, _, hDinit_mem⟩
  have hDinit_len : D_init.steps.length ≤ ψ.length * π_imp.size := by
    rw [List.length_finRange] at hDinit_le0; simpa [DAGDeriv.empty] using hDinit_le0
  let RState (k : Nat) :=
    { p : DAGDeriv φ × List (Option Nat) //
      D_init.steps.length ≤ p.1.steps.length ∧
      p.1.steps.length ≤ D_init.steps.length + k ∧
      p.2.length = k ∧
      (∀ j (hj : j < D_init.steps.length) (hj' : j < p.1.steps.length),
        p.1.clauses[j]'(by simpa using hj') = D_init.clauses[j]'(by simpa using hj)) ∧
      (∀ t (ht : t < k) (ht' : t < π_ψ.steps.length) (ht2 : t < p.2.length),
        match p.2[t]'ht2 with
        | none => IsTautClause (π_ψ.steps[t]'ht').clause
        | some idx => idx < p.1.steps.length ∧ ∀ (hidx : idx < p.1.steps.length),
            ∀ u ∈ p.1.clauses[idx]'(by simpa using hidx), u ∈ (π_ψ.steps[t]'ht').clause) }
  have replay : ∀ k (hk : k ≤ π_ψ.steps.length), RState k := by
    intro k; induction k with
    | zero =>
        intro _
        exact ⟨(D_init, []), Nat.le_refl _, by simp, rfl, fun _ _ _ => rfl, fun t ht => by cases ht⟩
    | succ k ih =>
        intro hk
        rcases ih (Nat.le_of_succ_le hk) with ⟨⟨D, tbl⟩, hDge, hDlen, hTlen, hOldInit, hInv⟩
        dsimp only at hDge hDlen hTlen hOldInit hInv
        have hk_lt : k < π_ψ.steps.length := hk
        let step := π_ψ.steps[k]'hk_lt
        let prevCl := (π_ψ.steps.take k).map DAGResStep.clause
        have hprev_len : prevCl.length = k := by simp [prevCl, Nat.min_eq_left (Nat.le_of_lt hk_lt)]
        have hstep_v : step.isValid ψ prevCl = true := by
          have hv := dagStepsValid_step_valid π_ψ.valid hk_lt
          rw [List.nil_append] at hv; exact hv
        have mkNext : ∀ (D' : DAGDeriv φ) (entry : Option Nat),
            D.steps.length ≤ D'.steps.length →
            D'.steps.length ≤ D.steps.length + 1 →
            (∀ j (hj : j < D.steps.length) (hj' : j < D'.steps.length),
              D'.clauses[j]'(by simpa using hj') = D.clauses[j]'(by simpa using hj)) →
            (match entry with
              | none => IsTautClause step.clause
              | some idx => idx < D'.steps.length ∧ ∀ (hidx : idx < D'.steps.length),
                  ∀ u ∈ D'.clauses[idx]'(by simpa using hidx), u ∈ step.clause) →
            RState (k + 1) := by
          intro D' entry hge' hlen' hold' hentry
          let tbl' := tbl ++ [entry]
          refine ⟨(D', tbl'), by dsimp only; omega, by dsimp only; omega, by simp [tbl', hTlen], ?_,
            fun t ht ht' ht2 => ?_⟩
          · intro j hj hj'; dsimp only at hj' ⊢; rw [hold' j (by omega) hj', hOldInit j hj (by omega)]
          · by_cases htk : t < k
            · have hget : tbl'[t]'ht2 = tbl[t]'(by omega) := List.getElem_append_left (by omega)
              dsimp only; rw [hget]
              have hi := hInv t htk ht' (by omega)
              cases htv : tbl[t]'(by omega) with
              | none => simpa [htv] using hi
              | some idx =>
                  rw [htv] at hi
                  refine ⟨by omega, fun hidx' u hu => ?_⟩
                  rw [hold' idx hi.1 hidx'] at hu; exact hi.2 hi.1 u hu
            · have hteq : t = k := by omega
              subst hteq
              have hget : tbl'[t]'ht2 = entry := by
                dsimp only [tbl']; rw [List.getElem_append_right (by omega)]; simp [hTlen]
              dsimp only; rw [hget]; exact hentry
        cases hst : step with
        | axiomClause c =>
            rw [hst] at hstep_v
            have hc_mem : c ∈ ψ := of_decide_eq_true hstep_v
            by_cases htaut : IsTautClause c
            · exact mkNext D none (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                (by simpa [hst, DAGResStep.clause] using htaut)
            · have hEx := List.mem_iff_getElem.mp hc_mem
              let idx := hEx.choose
              have hidx : idx < ψ.length := hEx.choose_spec.choose
              have hceq : ψ[idx]'hidx = c := hEx.choose_spec.choose_spec
              let iFin : Fin ψ.length := ⟨idx, hidx⟩
              have hDmem := hDinit_mem iFin (List.mem_finRange iFin) (by rwa [hceq])
              let j := hDmem.choose
              have hj : j < D_init.steps.length := hDmem.choose_spec.choose
              have hsub := hDmem.choose_spec.choose_spec
              refine mkNext D (some j) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                ⟨by omega, fun hj' u hu => ?_⟩
              rw [hOldInit j hj hj'] at hu
              simp only [hst, DAGResStep.clause]; rw [← hceq]; exact hsub u hu
        | weaken i c =>
            rw [hst] at hstep_v; dsimp only [DAGResStep.isValid] at hstep_v
            have hi_lt : i < k := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hstep_v; cases hstep_v
            have hget_prev : prevCl[i]? = some (π_ψ.steps[i]'(by omega)).clause := by
              rw [List.getElem?_eq_getElem (by omega)]; simp [prevCl]
            rw [hget_prev] at hstep_v
            have hsub_ic : ∀ u ∈ (π_ψ.steps[i]'(by omega)).clause, u ∈ c := fun u hu =>
              of_decide_eq_true (List.all_eq_true.mp hstep_v u hu)
            have hi_inv := hInv i hi_lt (by omega) (by omega)
            cases hti : tbl[i]'(by omega) with
            | none =>
                rw [hti] at hi_inv
                exact mkNext D none (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl) (by
                  obtain ⟨w, hw1, hw2⟩ := hi_inv
                  exact ⟨w, by simpa [hst, DAGResStep.clause] using hsub_ic _ hw1,
                    by simpa [hst, DAGResStep.clause] using hsub_ic _ hw2⟩)
            | some idx =>
                rw [hti] at hi_inv
                exact mkNext D (some idx) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                  ⟨hi_inv.1, fun hidx u hu => by
                    simp only [hst, DAGResStep.clause]; exact hsub_ic u (hi_inv.2 hidx u hu)⟩
        | resolve v iL iR c =>
            rw [hst] at hstep_v; dsimp only [DAGResStep.isValid] at hstep_v
            have hiL : iL < k := by
              by_contra hge; rw [List.getElem?_eq_none (by omega)] at hstep_v; cases hstep_v
            have hiR : iR < k := by
              by_contra hge
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_none (by omega)] at hstep_v
              cases hstep_v
            have hgL : prevCl[iL]? = some (π_ψ.steps[iL]'(by omega)).clause := by
              rw [List.getElem?_eq_getElem (by omega)]; simp [prevCl]
            have hgR : prevCl[iR]? = some (π_ψ.steps[iR]'(by omega)).clause := by
              rw [List.getElem?_eq_getElem (by omega)]; simp [prevCl]
            rw [hgL, hgR] at hstep_v
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hstep_v
            have hsubL : ∀ u ∈ (π_ψ.steps[iL]'(by omega)).clause, u = ⟨v, true⟩ ∨ u ∈ c := hstep_v.1.2
            have hsubR : ∀ u ∈ (π_ψ.steps[iR]'(by omega)).clause, u = ⟨v, false⟩ ∨ u ∈ c := hstep_v.2
            by_cases htc : IsTautClause c
            · exact mkNext D none (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                (by simpa [hst, DAGResStep.clause] using htc)
            · have hinvL := hInv iL hiL (by omega) (by omega)
              have hinvR := hInv iR hiR (by omega) (by omega)
              cases htL : tbl[iL]'(by omega) with
              | none =>
                  rw [htL] at hinvL
                  have hvf_c : ⟨v, false⟩ ∈ c := by
                    obtain ⟨w, hw1, hw2⟩ := hinvL
                    have h2c : ⟨w, false⟩ ∈ c := by
                      rcases hsubL ⟨w, false⟩ hw2 with heq | hmem
                      · cases heq
                      · exact hmem
                    rcases hsubL ⟨w, true⟩ hw1 with heq | h1c
                    · have : w = v := congrArg Lit.var heq
                      subst this; exact h2c
                    · exact False.elim (htc ⟨w, h1c, h2c⟩)
                  have hR_sub_c : ∀ u ∈ (π_ψ.steps[iR]'(by omega)).clause, u ∈ c := fun u hu => by
                    rcases hsubR u hu with rfl | hmem
                    · exact hvf_c
                    · exact hmem
                  cases htR : tbl[iR]'(by omega) with
                  | none =>
                      rw [htR] at hinvR
                      exact False.elim (by
                        obtain ⟨w', h1', h2'⟩ := hinvR
                        exact htc ⟨w', hR_sub_c _ h1', hR_sub_c _ h2'⟩)
                  | some jR =>
                      rw [htR] at hinvR
                      exact mkNext D (some jR) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                        ⟨hinvR.1, fun hjR u hu => by
                          simp only [hst, DAGResStep.clause]; exact hR_sub_c u (hinvR.2 hjR u hu)⟩
              | some jL =>
                  rw [htL] at hinvL
                  cases htR : tbl[iR]'(by omega) with
                  | none =>
                      rw [htR] at hinvR
                      have hvt_c : ⟨v, true⟩ ∈ c := by
                        obtain ⟨w, hw1, hw2⟩ := hinvR
                        have h1c : ⟨w, true⟩ ∈ c := by
                          rcases hsubR ⟨w, true⟩ hw1 with heq | hmem
                          · cases heq
                          · exact hmem
                        rcases hsubR ⟨w, false⟩ hw2 with heq | h2c
                        · have : w = v := congrArg Lit.var heq
                          subst this; exact h1c
                        · exact False.elim (htc ⟨w, h1c, h2c⟩)
                      have hL_sub_c : ∀ u ∈ (π_ψ.steps[iL]'(by omega)).clause, u ∈ c := fun u hu => by
                        rcases hsubL u hu with rfl | hmem
                        · exact hvt_c
                        · exact hmem
                      exact mkNext D (some jL) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                        ⟨hinvL.1, fun hjL u hu => by
                          simp only [hst, DAGResStep.clause]; exact hL_sub_c u (hinvL.2 hjL u hu)⟩
                  | some jR =>
                      rw [htR] at hinvR
                      have hjL : jL < D.steps.length := hinvL.1
                      have hjR : jR < D.steps.length := hinvR.1
                      by_cases hpL : ⟨v, true⟩ ∈ D.clauses[jL]'(by simpa using hjL)
                      · by_cases hpR : ⟨v, false⟩ ∈ D.clauses[jR]'(by simpa using hjR)
                        · let cNew :=
                            ((D.clauses[jL]'(by simpa using hjL)).filter fun u => decide (u ≠ ⟨v, true⟩)) ++
                            ((D.clauses[jR]'(by simpa using hjR)).filter fun u => decide (u ≠ ⟨v, false⟩))
                          let D' := D.addResolve v jL jR hjL hjR cNew hpL hpR
                            (fun u hu => by
                              by_cases h : u = ⟨v, true⟩
                              · exact Or.inl h
                              · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hu, decide_eq_true h⟩)))
                            (fun u hu => by
                              by_cases h : u = ⟨v, false⟩
                              · exact Or.inl h
                              · exact Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true h⟩)))
                          refine mkNext D' (some D.steps.length)
                            (by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc])
                            (by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc])
                            (fun j hj _ => D.snoc_clauses_lt _ _ hj)
                            ⟨by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc], fun _ u hu => ?_⟩
                          have hlast : D'.clauses[D.steps.length]'(by simp [D', DAGDeriv.addResolve, DAGDeriv.snoc]) =
                            cNew := D.snoc_clauses_last _ _
                          rw [hlast] at hu; simp only [hst, DAGResStep.clause]
                          rcases List.mem_append.mp hu with huL | huR
                          · obtain ⟨hu1, hne⟩ := List.mem_filter.mp huL
                            have hne' := of_decide_eq_true hne
                            rcases hsubL u (hinvL.2 hjL u hu1) with rfl | huc
                            · exact False.elim (hne' rfl)
                            · exact huc
                          · obtain ⟨hu1, hne⟩ := List.mem_filter.mp huR
                            have hne' := of_decide_eq_true hne
                            rcases hsubR u (hinvR.2 hjR u hu1) with rfl | huc
                            · exact False.elim (hne' rfl)
                            · exact huc
                        · refine mkNext D (some jR) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                            ⟨hjR, fun _ u hu => ?_⟩
                          simp only [hst, DAGResStep.clause]
                          rcases hsubR u (hinvR.2 hjR u hu) with rfl | huc
                          · exact False.elim (hpR hu)
                          · exact huc
                      · refine mkNext D (some jL) (Nat.le_refl _) (Nat.le_succ _) (fun _ _ _ => rfl)
                          ⟨hjL, fun _ u hu => ?_⟩
                        simp only [hst, DAGResStep.clause]
                        rcases hsubL u (hinvL.2 hjL u hu) with rfl | huc
                        · exact False.elim (hpL hu)
                        · exact huc
  let final := replay π_ψ.steps.length (Nat.le_refl _)
  have hpos : 0 < π_ψ.steps.length := List.length_pos_of_ne_nil π_ψ.nonempty
  have hlast_idx : π_ψ.steps.length - 1 < π_ψ.steps.length := Nat.sub_lt hpos Nat.zero_lt_one
  have hlast_eq : (π_ψ.steps[π_ψ.steps.length - 1]'hlast_idx).clause = [] := by
    rw [← List.getLast_eq_getElem π_ψ.nonempty]; exact π_ψ.last_nil
  have hlt_tbl : π_ψ.steps.length - 1 < final.1.2.length := by have := final.2.2.2.1; omega
  have hfinal_inv := final.2.2.2.2.2 (π_ψ.steps.length - 1) hlast_idx hlast_idx hlt_tbl
  cases htlast : final.1.2[π_ψ.steps.length - 1]'hlt_tbl with
  | none =>
      rw [htlast, hlast_eq] at hfinal_inv
      exact False.elim (by obtain ⟨_, h1, _⟩ := hfinal_inv; cases h1)
  | some idx =>
      rw [htlast, hlast_eq] at hfinal_inv
      have hidx := hfinal_inv.1
      have hnil : final.1.1.clauses[idx]'(by simpa using hidx) = [] := by
        cases hcl : final.1.1.clauses[idx]'(by simpa using hidx) with
        | nil => rfl
        | cons u _ => exact False.elim (by have := hfinal_inv.2 hidx u (hcl ▸ List.mem_cons_self); cases this)
      let fin := final.1.1.finishAtNil idx hidx hnil
      refine ⟨fin.1, ?_⟩
      have h1 := fin.2; have h2 := final.2.2.1; have hsz : π_ψ.size = π_ψ.steps.length := rfl
      omega

/-- Semantic-tree completeness of `DAGResProof`: every unsatisfiable `CNF n` has a valid
`DAGResProof` (built by bottom-up Resolution over the `2 ^ n` truth-table leaves via `DAGDeriv`). -/
noncomputable def dagResProof_complete_of_unsat {n : Nat} (F : CNF n)
    (hu : CNF.Unsatisfiable F) : DAGResProof F := by
  classical
  -- Derive the clause `C(ρ) := [⟨i, !(ρ i)⟩ | i < k]` for any partial assignment `ρ` on `i < k`.
  have build : ∀ (rem : Nat) (hrem : rem ≤ n) (ρ : Fin (n - rem) → Bool) (D₀ : DAGDeriv F),
      ∃ r : DAGDeriv F × Nat,
        ∃ hr : r.2 < r.1.steps.length,
          (∀ j (hj : j < D₀.steps.length),
            ∃ hj' : j < r.1.steps.length, r.1.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) ∧
          r.1.clauses[r.2]'(by simpa using hr) =
            (List.finRange (n - rem)).map fun i => ⟨⟨i.val, by omega⟩, !(ρ i)⟩ := by
    intro rem; induction rem with
    | zero =>
        intro _ ρ D₀
        let α : Assignment n := fun v => ρ ⟨v.val, by have := v.isLt; omega⟩
        have hfa : CNF.eval F α = false := hu α
        rw [CNF.eval, List.all_eq_false] at hfa
        obtain ⟨c, hc_mem, hc_false⟩ := hfa
        let target : Clause n := (List.finRange (n - 0)).map fun i => ⟨⟨i.val, by omega⟩, !(ρ i)⟩
        let D1 := D₀.addAxiom c hc_mem
        have hD1_len : D1.steps.length = D₀.steps.length + 1 := by simp [D1, DAGDeriv.addAxiom, DAGDeriv.snoc]
        have hD1_last : D1.clauses[D₀.steps.length]'(by simp [hD1_len]) = c := D₀.snoc_clauses_last _ _
        have hsub : ∀ ℓ ∈ D1.clauses[D₀.steps.length]'(by simp [hD1_len]), ℓ ∈ target := by
          intro ℓ hℓ; rw [hD1_last] at hℓ
          have hℓf : ℓ.eval α = false := by
            cases hev : ℓ.eval α with
            | false => rfl
            | true => exact False.elim (hc_false ((Clause.eval_eq_true_iff c α).mpr ⟨ℓ, hℓ, hev⟩))
          rcases ℓ with ⟨v, s⟩
          refine List.mem_map.mpr ⟨⟨v.val, by have := v.isLt; omega⟩, List.mem_finRange _, ?_⟩
          dsimp only [Lit.eval, α] at hℓf ⊢
          have hv_eq : (⟨v.val, by have := v.isLt; omega⟩ : Fin (n - 0)) = v := by ext; rfl
          have hs_eq : (!ρ ⟨v.val, by have := v.isLt; omega⟩) = s := by
            rw [hv_eq]
            cases hρ : ρ v <;> cases s <;> simp_all
          exact congrArg (Lit.mk _) hs_eq
        let D2 := D1.addWeaken D₀.steps.length (by omega) target hsub
        have hD2_len : D2.steps.length = D₀.steps.length + 2 := by
          simp [D2, DAGDeriv.addWeaken, DAGDeriv.snoc, hD1_len]
        refine ⟨(D2, D₀.steps.length + 1), by simp [hD2_len], fun j hj => ⟨by dsimp only; omega, ?_⟩, ?_⟩
        · exact (D1.addWeaken_clauses_lt D₀.steps.length (by omega) target hsub (by omega)).trans
            (D₀.addAxiom_clauses_lt _ hc_mem hj)
        · have h := D1.addWeaken_clauses_last D₀.steps.length (by omega) target hsub
          have h' : D2.clauses[D1.steps.length]'(by simp [D2, DAGDeriv.addWeaken, DAGDeriv.snoc]) = target := h
          simpa [hD1_len, target] using h'
    | succ r ih =>
        intro hrem ρ D₀
        let vFin : Fin n := ⟨n - (r + 1), by omega⟩
        let ρF : Fin (n - r) → Bool := fun i =>
          if h : i.val < n - (r + 1) then ρ ⟨i.val, h⟩ else false
        let ρT : Fin (n - r) → Bool := fun i =>
          if h : i.val < n - (r + 1) then ρ ⟨i.val, h⟩ else true
        obtain ⟨⟨D1, iL⟩, hiL, hOld1, hEqL⟩ := ih (by omega) ρF D₀
        dsimp only at hiL hOld1 hEqL
        obtain ⟨⟨D2, iR⟩, hiR, hOld2, hEqR⟩ := ih (by omega) ρT D1
        dsimp only at hiR hOld2 hEqR
        obtain ⟨hiL2, hL2⟩ := hOld2 iL hiL
        let target : Clause n := (List.finRange (n - (r + 1))).map fun i => ⟨⟨i.val, by omega⟩, !(ρ i)⟩
        have hposL : ⟨vFin, true⟩ ∈ D2.clauses[iL]'(by simpa using hiL2) := by
          rw [hL2, hEqL]
          refine List.mem_map.mpr ⟨⟨n - (r + 1), by omega⟩, List.mem_finRange _, by simp [vFin, ρF]⟩
        have hnegR : ⟨vFin, false⟩ ∈ D2.clauses[iR]'(by simpa using hiR) := by
          rw [hEqR]
          refine List.mem_map.mpr ⟨⟨n - (r + 1), by omega⟩, List.mem_finRange _, by simp [vFin, ρT]⟩
        have hsubL : ∀ u ∈ D2.clauses[iL]'(by simpa using hiL2), u = ⟨vFin, true⟩ ∨ u ∈ target := by
          intro u hu; rw [hL2, hEqL] at hu
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          by_cases hlt : i.val < n - (r + 1)
          · right; refine List.mem_map.mpr ⟨⟨i.val, hlt⟩, List.mem_finRange _, by simp [ρF, hlt]⟩
          · left; have heq : i.val = n - (r + 1) := by omega
            simp [vFin, ρF, heq]
        have hsubR : ∀ u ∈ D2.clauses[iR]'(by simpa using hiR), u = ⟨vFin, false⟩ ∨ u ∈ target := by
          intro u hu; rw [hEqR] at hu
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
          by_cases hlt : i.val < n - (r + 1)
          · right; refine List.mem_map.mpr ⟨⟨i.val, hlt⟩, List.mem_finRange _, by simp [ρT, hlt]⟩
          · left; have heq : i.val = n - (r + 1) := by omega
            simp [vFin, ρT, heq]
        let D3 := D2.addResolve vFin iL iR hiL2 hiR target hposL hnegR hsubL hsubR
        have hD3_len : D3.steps.length = D2.steps.length + 1 := by simp [D3, DAGDeriv.addResolve, DAGDeriv.snoc]
        refine ⟨(D3, D2.steps.length), by simp [hD3_len], fun j hj => ?_, ?_⟩
        · obtain ⟨hj1, h1⟩ := hOld1 j hj
          obtain ⟨hj2, h2⟩ := hOld2 j hj1
          have h3 : D3.clauses[j]'(by simp [hD3_len]; omega) = D2.clauses[j]'(by simpa using hj2) := by
            simp [D3, DAGDeriv.addResolve, DAGDeriv.snoc, DAGDeriv.clauses]
            rw [List.getElem_append_left (by simp [hj2])]; simp
          exact ⟨by dsimp only; rw [hD3_len]; omega, h3.trans (h2.trans h1)⟩
        · simp [D3, DAGDeriv.addResolve, DAGDeriv.snoc, DAGDeriv.clauses, DAGResStep.clause, target]
  have hroot := build n (Nat.le_refl n) (fun i => by have := i.isLt; omega) (DAGDeriv.empty F)
  let r := hroot.choose
  have hr : r.2 < r.1.steps.length := hroot.choose_spec.choose
  have hnil : r.1.clauses[r.2]'(by simpa using hr) = [] := by
    have h := hroot.choose_spec.choose_spec.2
    have hlen : (r.1.clauses[r.2]'(by simpa using hr)).length = 0 := by rw [h]; simp
    exact List.eq_nil_of_length_eq_zero hlen
  exact (r.1.finishAtNil r.2 hr hnil).1

/-- Concrete general DAG Resolution `AbstractCRSystem` backed by `DAGResProof` (`dagResSystem`). -/
def dagResAbstractSystem : AbstractCRSystem where
  Proof := Σ (n : Nat) (F : CNF n), DAGResProof F
  proofSize p := p.2.2.size
  provesUnsat T p :=
    match T with
    | .plain (n := n) F => ∃ h : p.1 = n, (h ▸ p.2.1) = F
    | .ref (n := n) F s =>
        ∃ h : p.1 = aadkRefVarCount n F.length s, (h ▸ p.2.1) = aadkRefCNF F s
  sound := by
    intro T p hp
    cases T with
    | plain F =>
        obtain ⟨h1, h2⟩ := hp
        rcases p with ⟨n', F', π⟩; dsimp only at h1 h2; subst h1; subst h2
        exact fun α => dagRes_sound π α
    | ref F s =>
        obtain ⟨h1, h2⟩ := hp
        rcases p with ⟨n', F', π⟩; dsimp only at h1 h2; subst h1; subst h2
        exact fun α => dagRes_sound π α
  complete := by
    intro T hu
    cases T with
    | plain F => exact ⟨⟨_, F, dagResProof_complete_of_unsat F hu⟩, rfl, rfl⟩
    | ref F s => exact ⟨⟨_, aadkRefCNF F s, dagResProof_complete_of_unsat (aadkRefCNF F s) hu⟩, rfl, rfl⟩

/-- **Corollary of Lemma 7.3 (`aadk25_res_closed_under_pseudoNeg_contraposition`):**
General DAG Resolution (`dagResAbstractSystem`) is unconditionally closed under contraposition
for pseudo-negations (`ClosedUnderPseudoNegContraposition dagResAbstractSystem`), with quadratic
size bound `≤ (ψ.length * π₂.size + π₁.size + 1) ≤ (n + |φ| + |ψ| + |π₁| + |π₂| + 1)^2`. -/
theorem aadk25_res_closed_under_pseudoNeg_contraposition :
    ClosedUnderPseudoNegContraposition dagResAbstractSystem := by
  refine ⟨1, 2, fun φ ψ p₁ p₂ h₁ h₂ => ?_⟩
  rcases p₁ with ⟨n₁, F₁, r₁⟩; rcases p₂ with ⟨n₂, F₂, r₂⟩
  obtain ⟨h1a, h1b⟩ := h₁; dsimp only at h1a h1b; subst h1a; dsimp only at h1b; subst F₁
  obtain ⟨h2a, h2b⟩ := h₂; dsimp only at h2a h2b; subst h2a; dsimp only at h2b; subst F₂
  let res := aadk25_lemma_7_3_resolution_contraposition φ ψ r₁ r₂
  refine ⟨⟨_, φ, res.1⟩, ⟨rfl, rfl⟩, ?_⟩
  dsimp only [dagResAbstractSystem]
  have hle := res.2
  set B := _ + φ.length + ψ.length + r₁.size + r₂.size + 1
  have hsq : ψ.length * r₂.size + r₁.size + 1 ≤ 1 * B ^ 2 := by
    have hmul : ψ.length * r₂.size ≤ (B - 1) * (B - 1) := by apply Nat.mul_le_mul <;> omega
    have hpow : 1 * B ^ 2 = B * B := by ring
    rw [hpow]
    have hexp : (B - 1) * (B - 1) + B ≤ B * B := by
      cases B with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; nlinarith
    omega
  exact le_trans hle hsq

/-- **Proposition 9.4 (`ClosedUnderRestrictionsAndMP`):**
Abstract interface for any propositional proof system closed under clause-mistake restrictions
(yielding per-clause derivations of `φ → ψ[i]`) and modus ponens / cut combining `φ → ⋀_i ψ[i]`
with `¬ψ` into `¬φ` with polynomial blowup. -/
structure ClosedUnderRestrictionsAndMP (S : AbstractCRSystem) where
  -- Polynomial factor and degree for combining restrictions with modus ponens.
  polyC : Nat
  -- Polynomial degree.
  polyK : Nat
  -- Per-clause restriction closure (`φ ∧ ∼ψ ⊢ ⊥` implies `φ ∧ ¬ψ[i] ⊢ ⊥`).
  restrictClause : ∀ {n : Nat} (φ ψ : CNF n) (i : Fin ψ.length) (p : S.Proof),
    S.provesUnsat (.plain (liftLeftCNF ψ.length φ ++ pseudoNegCNF ψ)) p →
    ∃ p_i : S.Proof,
      S.provesUnsat (.plain (φ ++ ψ[i.val].map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩])) p_i ∧
      S.proofSize p_i ≤ polyC * (n + φ.length + ψ.length + S.proofSize p + 1) ^ polyK
  -- Parallel conjunction + modus ponens (`∀ i, φ ⊢ ψ[i]` and `ψ ⊢ ⊥` imply `φ ⊢ ⊥`).
  combineMP : ∀ {n : Nat} (φ ψ : CNF n) (p_ψ : S.Proof) (B : Nat),
    S.provesUnsat (.plain ψ) p_ψ →
    (∀ i : Fin ψ.length, ∃ p_i : S.Proof,
      S.provesUnsat (.plain (φ ++ ψ[i.val].map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩])) p_i ∧
      S.proofSize p_i ≤ B) →
    ∃ p : S.Proof, S.provesUnsat (.plain φ) p ∧
      S.proofSize p ≤ polyC * (n + φ.length + ψ.length + S.proofSize p_ψ + B + 1) ^ polyK

/-- **Proposition 9.4 (`aadk25_prop_9_4_mp_and_restrictions_give_contraposition`):**
Every proof system closed under restrictions and modus ponens (`ClosedUnderRestrictionsAndMP S`)
is closed under contraposition for pseudo-negations (`ClosedUnderPseudoNegContraposition S`). -/
theorem aadk25_prop_9_4_mp_and_restrictions_give_contraposition {S : AbstractCRSystem}
    (hMP : ClosedUnderRestrictionsAndMP S) :
    ClosedUnderPseudoNegContraposition S := by
  let c := hMP.polyC
  let k := hMP.polyK
  refine ⟨c * (c + 2) ^ k + 1, k * k + k + 1, fun {n} φ ψ p₁ p₂ h₁ h₂ => ?_⟩
  let M := n + φ.length + ψ.length + S.proofSize p₁ + S.proofSize p₂ + 1
  have hM1 : 1 ≤ M := by omega
  let B := c * M ^ k
  have hall : ∀ i : Fin ψ.length, ∃ p_i : S.Proof,
      S.provesUnsat (.plain (φ ++ ψ[i.val].map fun ℓ => [⟨ℓ.var, !ℓ.sign⟩])) p_i ∧
      S.proofSize p_i ≤ B := by
    intro i
    obtain ⟨p_i, hp_i, hsz_i⟩ := hMP.restrictClause φ ψ i p₂ h₂
    refine ⟨p_i, hp_i, le_trans hsz_i ?_⟩
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_left (by omega) k
  obtain ⟨p, hp, hsz⟩ := hMP.combineMP φ ψ p₁ B h₁ hall
  refine ⟨p, hp, le_trans hsz ?_⟩
  have hinner : n + φ.length + ψ.length + S.proofSize p₁ + B + 1 ≤ (c + 2) * M ^ (k + 1) := by
    have hMpow : M ≤ M ^ (k + 1) := by
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ (k + 1) := Nat.pow_le_pow_right hM1 (Nat.succ_pos k)
    have hMk : M ^ k ≤ M ^ (k + 1) := Nat.pow_le_pow_right hM1 (Nat.le_succ k)
    have h1 : B ≤ c * M ^ (k + 1) := Nat.mul_le_mul_left c hMk
    have h2 : n + φ.length + ψ.length + S.proofSize p₁ + 1 ≤ M := by omega
    nlinarith
  calc c * (n + φ.length + ψ.length + S.proofSize p₁ + B + 1) ^ k
      ≤ c * ((c + 2) * M ^ (k + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hinner k)
    _ = c * (c + 2) ^ k * (M ^ (k + 1)) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
    _ = c * (c + 2) ^ k * M ^ (k * k + k) := by
        rw [← Nat.pow_mul]; congr 2; ring
    _ ≤ (c * (c + 2) ^ k + 1) * M ^ (k * k + k + 1) := by
        apply Nat.mul_le_mul (Nat.le_succ _)
        exact Nat.pow_le_pow_right hM1 (Nat.le_succ _)

/-! ### Explicit Constructive Pudlák Upper Bound (`Section 7.2`, `Θ(s(m + sn²))`) -/

/-- Exact polynomial size bound `τ(n, m, s) = Θ(s(m + sn²))` for the constructive Pudlák
Resolution refutation of `aadkRefCNF F s` (Sections 7.2 & 7.4). -/
def pudlakSizeBound (n m s : Nat) : Nat :=
  (s + 1) * (3 * m + (s + 1) * (2 * n * n + 4 * n + 1) + 3 * n + 8) + 2 * n + 4

/-- Positive literals `⋁_{i < n} lit^B_{⟨i, α i⟩}` satisfied by `α` at block `B` (Section 7.2). -/
def pudlakTrueLits {n m s : Nat} (B : Fin s) (α : Assignment n) :
    Clause (aadkRefVarCount n m s) :=
  (List.finRange n).map fun i => ⟨varLit B ⟨i, α i⟩, true⟩

/-- Clause `True(B, α) := ¬enable_B ∨ ⋁_{i < n} lit^B_{⟨i, α i⟩}` of Section 7.2. -/
def pudlakTrueClause {n m s : Nat} (B : Fin s) (α : Assignment n) :
    Clause (aadkRefVarCount n m s) :=
  ⟨varEnable B, false⟩ :: pudlakTrueLits B α

private theorem mem_aadkRefCNF_ref1 {n : Nat} (F : CNF n) (s : Nat) {B' B : Fin s}
    (hlt : B'.val < B.val) (i : Fin n) {ℓ : Lit n} (hne : ℓ ≠ ⟨i, true⟩) :
    [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨varLpoint B B', false⟩,
      ⟨varLit B' ℓ, false⟩, ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; left; left; left; left; left; left
  exact List.mem_flatMap.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt, List.mem_flatMap.mpr
    ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hne⟩, rfl⟩⟩⟩

private theorem mem_aadkRefCNF_ref2 {n : Nat} (F : CNF n) (s : Nat) {B' B : Fin s}
    (hlt : B'.val < B.val) (i : Fin n) {ℓ : Lit n} (hne : ℓ ≠ ⟨i, false⟩) :
    [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨varRpoint B B', false⟩,
      ⟨varLit B' ℓ, false⟩, ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; left; left; left; left; left; right
  exact List.mem_flatMap.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt, List.mem_flatMap.mpr
    ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hne⟩, rfl⟩⟩⟩

private theorem mem_aadkRefCNF_ref3 {n : Nat} (F : CNF n) (s : Nat) (B : Fin s) (A : Fin F.length)
    {ℓ : Lit n} (hℓ : ℓ ∈ F[A.val]) :
    [⟨varEnable B, false⟩, ⟨varWeak B A, false⟩, ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; left; left; left; left; right
  exact List.mem_flatMap.mpr ⟨B, List.mem_finRange B,
    List.mem_flatMap.mpr ⟨A, List.mem_finRange A, List.mem_map.mpr ⟨ℓ, hℓ, rfl⟩⟩⟩

private theorem mem_aadkRefCNF_ref4 {n : Nat} (F : CNF n) (s : Nat) (B : Fin s) :
    (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
      (List.finRange n).map fun i => ⟨varRes B i, true⟩) ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; left; left; left; right
  exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩

private theorem mem_aadkRefCNF_ref5 {n : Nat} (F : CNF n) (s : Nat) (B : Fin s) :
    (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
      ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
        fun B' => ⟨varLpoint B B', true⟩) ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; left; left; right
  exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩

private theorem mem_aadkRefCNF_ref6 {n : Nat} (F : CNF n) (s : Nat) (B : Fin s) :
    (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
      ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
        fun B' => ⟨varRpoint B B', true⟩) ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; left; right
  exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩

private theorem mem_aadkRefCNF_ref7 {n : Nat} (F : CNF n) (s : Nat) (B : Fin s) :
    (⟨varEnable B, false⟩ :: ⟨varDerived B, true⟩ ::
      (List.finRange F.length).map fun A => ⟨varWeak B A, true⟩) ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; left; right
  exact List.mem_map.mpr ⟨B, List.mem_finRange B, rfl⟩

private theorem mem_aadkRefCNF_ref8 {n : Nat} (F : CNF n) (s : Nat) {B' B : Fin s} (hlt : B'.val < B.val) :
    [⟨varEnable B, false⟩, ⟨varLpoint B B', false⟩, ⟨varEnable B', true⟩] ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; left; right
  exact List.mem_map.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt, rfl⟩

private theorem mem_aadkRefCNF_ref9 {n : Nat} (F : CNF n) (s : Nat) {B' B : Fin s} (hlt : B'.val < B.val) :
    [⟨varEnable B, false⟩, ⟨varRpoint B B', false⟩, ⟨varEnable B', true⟩] ∈ aadkRefCNF F s := by
  simp only [aadkRefCNF, List.mem_append]; left; right
  exact List.mem_map.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hlt, rfl⟩

/-- **Constructive Pudlák Resolution Refutation of `aadkRefCNF F s` (`Section 7.2`):**
Whenever `CNF.eval F α = true`, constructively builds a `DAGResProof (aadkRefCNF F s)` following
exact Section 7.2 lines `L₁(B, A)`, `L₂(B, A)`, `R₁(B, C, i)`–`R₄(B)`, `True(B, α)`, and root
`(Ref-11)`/`(Ref-10)` of size `≤ pudlakSizeBound n F.length s` (`Θ(s(m + sn²))`). -/
noncomputable def aadk25_pudlak_refutation_upper_bound {n : Nat} (F : CNF n) (s : Nat)
    (α : Assignment n) (hα : CNF.eval F α = true) :
    { π : DAGResProof (aadkRefCNF F s) // π.size ≤ pudlakSizeBound n F.length s } := by
  classical
  let cnf := aadkRefCNF F s
  by_cases hs : 0 < s
  · -- Per-block step deriving `pudlakTrueClause B α` from all earlier `C < B`
    have blockStep : ∀ (B : Fin s) (D₀ : DAGDeriv cnf),
        (∀ C : Fin s, C.val < B.val → ∃ j : Nat, ∃ hj : j < D₀.steps.length,
          D₀.clauses[j]'(by simpa using hj) = pudlakTrueClause C α) →
        { r : DAGDeriv cnf × Nat //
          D₀.steps.length ≤ r.1.steps.length ∧
          r.1.steps.length ≤ D₀.steps.length + (3 * F.length + (s + 1) * (2 * n * n + 4 * n + 1) + 3 * n + 8) ∧
          r.2 < r.1.steps.length ∧
          (∀ j (hj : j < D₀.steps.length) (hj' : j < r.1.steps.length),
            r.1.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) ∧
          (∀ h2 : r.2 < r.1.steps.length, r.1.clauses[r.2]'(by simpa using h2) = pudlakTrueClause B α) } := by
      intro B D₀ hPrev
      let tLits := pudlakTrueLits (m := F.length) B α
      have buildL1 : ∀ (As : List (Fin F.length)) (D : DAGDeriv cnf),
          { D' : DAGDeriv cnf //
            D'.steps.length = D.steps.length + 2 * As.length ∧
            (∀ j (hj : j < D.steps.length) (hj' : j < D'.steps.length),
              D'.clauses[j]'(by simpa using hj') = D.clauses[j]'(by simpa using hj)) ∧
            (∀ A ∈ As, ∃ j : Nat, ∃ hj : j < D'.steps.length,
              D'.clauses[j]'(by simpa using hj) =
                ⟨varEnable B, false⟩ :: ⟨varWeak B A, false⟩ :: tLits) } := by
        intro As; induction As with
        | nil => intro D; exact ⟨D, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
        | cons A rest ih =>
            intro D
            have hFA := (CNF.eval_eq_true_iff F α).mp hα F[A.val] (List.getElem_mem A.isLt)
            have hex := (Clause.eval_eq_true_iff _ α).mp hFA
            let ℓ := hex.choose
            have hℓ_mem : ℓ ∈ F[A.val] := hex.choose_spec.1
            have hℓ_ev : ℓ.eval α = true := hex.choose_spec.2
            have hℓ_eq : ℓ = ⟨ℓ.var, α ℓ.var⟩ := by
              rcases ℓ with ⟨v, sg⟩; dsimp only [Lit.eval] at hℓ_ev; congr 1
              cases h1 : α v <;> cases sg <;> simp [h1] at hℓ_ev ⊢
            have hax3 := mem_aadkRefCNF_ref3 F s B A hℓ_mem
            let D1 := D.addAxiom _ hax3
            have hD1_len : D1.steps.length = D.steps.length + 1 := by simp [D1, DAGDeriv.addAxiom, DAGDeriv.snoc]
            have hD1_last : D1.clauses[D.steps.length]'(by simp [hD1_len]) =
                [⟨varEnable B, false⟩, ⟨varWeak B A, false⟩, ⟨varLit B ℓ, true⟩] := D.snoc_clauses_last _ _
            have hsub : ∀ u ∈ D1.clauses[D.steps.length]'(by simp [hD1_len]),
                u ∈ ⟨varEnable B, false⟩ :: ⟨varWeak B A, false⟩ :: tLits := by
              intro u hu; rw [hD1_last] at hu
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
              rcases hu with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · right; right; rw [hℓ_eq]; exact List.mem_map.mpr ⟨ℓ.var, List.mem_finRange _, rfl⟩
            let D2 := D1.addWeaken D.steps.length (by omega)
              (⟨varEnable B, false⟩ :: ⟨varWeak B A, false⟩ :: tLits) hsub
            have hD2_len : D2.steps.length = D.steps.length + 2 := by
              simp [D2, DAGDeriv.addWeaken, DAGDeriv.snoc, hD1_len]
            let R := ih D2
            refine ⟨R.1, by have := R.2.1; simp only [List.length_cons]; omega, ?_, ?_⟩
            · intro j hj hj'
              exact (R.2.2.1 j (by omega) hj').trans
                ((D1.addWeaken_clauses_lt _ _ _ _ (by omega)).trans (D.snoc_clauses_lt _ _ hj))
            · intro A' hA'
              rcases List.mem_cons.mp hA' with rfl | hrest
              · refine ⟨D.steps.length + 1, by have := R.2.1; omega, ?_⟩
                rw [R.2.2.1 (D.steps.length + 1) (by omega) (by have := R.2.1; omega)]
                simpa [D2, hD1_len] using D1.addWeaken_clauses_last D.steps.length (by omega) _ hsub
              · exact R.2.2.2 A' hrest
      rcases buildL1 (List.finRange F.length) D₀ with ⟨DA1, hDA1_len0, hDA1_old, hDA1_mem⟩
      have hDA1_len : DA1.steps.length = D₀.steps.length + 2 * F.length := by
        rw [List.length_finRange] at hDA1_len0; exact hDA1_len0
      let baseA : Clause (aadkRefVarCount n F.length s) :=
        ⟨varEnable B, false⟩ :: ⟨varDerived B, true⟩ :: tLits
      let weakLits : Clause (aadkRefVarCount n F.length s) :=
        (List.finRange F.length).map fun A => ⟨varWeak B A, true⟩
      have hax7 := mem_aadkRefCNF_ref7 F s B
      let DA2 := DA1.addAxiom _ hax7
      have hDA2_len : DA2.steps.length = DA1.steps.length + 1 := by simp [DA2, DAGDeriv.addAxiom, DAGDeriv.snoc]
      have hDA2_last : DA2.clauses[DA1.steps.length]'(by simp [hDA2_len]) =
          ⟨varEnable B, false⟩ :: ⟨varDerived B, true⟩ :: weakLits := DA1.addAxiom_clauses_last _ hax7
      have hsub7 : ∀ u ∈ DA2.clauses[DA1.steps.length]'(by simp [hDA2_len]), u ∈ baseA ++ weakLits := by
        intro u hu; rw [hDA2_last] at hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | hw
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_append_right _ hw
      let DA3 := DA2.addWeaken DA1.steps.length (by omega) (baseA ++ weakLits) hsub7
      have hDA3_len : DA3.steps.length = DA1.steps.length + 2 := by
        simp [DA3, DAGDeriv.addWeaken, DAGDeriv.snoc, hDA2_len]
      have hDA3_last : DA3.clauses[DA1.steps.length + 1]'(by simp [hDA3_len]) = baseA ++ weakLits := by
        have h := DA2.addWeaken_clauses_last DA1.steps.length (by omega) (baseA ++ weakLits) hsub7
        simpa [DA3, hDA2_len] using h
      have hDA3_old : ∀ j (hj : j < DA1.steps.length),
          DA3.clauses[j]'(by simp [hDA3_len]; omega) = DA1.clauses[j]'(by simpa using hj) := fun j hj =>
        (DA2.addWeaken_clauses_lt _ _ _ _ (by omega)).trans (DA1.addAxiom_clauses_lt _ hax7 hj)
      have hkillA : ∀ lt ∈ weakLits, ∃ j : Nat, ∃ hj : j < DA3.steps.length,
          ⟨lt.var, !lt.sign⟩ ∈ DA3.clauses[j]'(by simpa using hj) ∧
          ∀ u ∈ DA3.clauses[j]'(by simpa using hj), u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ baseA := by
        intro lt hlt; obtain ⟨A, _, rfl⟩ := List.mem_map.mp hlt
        obtain ⟨j, hj, hj_eq⟩ := hDA1_mem A (List.mem_finRange A)
        refine ⟨j, by omega, by rw [hDA3_old j hj, hj_eq]; simp, fun u hu => ?_⟩
        rw [hDA3_old j hj, hj_eq] at hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | ht
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      rcases peelLits baseA weakLits DA3 (DA1.steps.length + 1) (by omega) hDA3_last hkillA with
        ⟨⟨D_A, idxA⟩, hDA_len0, hidxA_lt0, hDA_old, hDA_eq⟩
      dsimp only at hDA_len0 hidxA_lt0 hDA_old hDA_eq
      have hDA_len : D_A.steps.length = D₀.steps.length + 3 * F.length + 2 := by
        have hwl : weakLits.length = F.length := by simp [weakLits]
        omega
      have hDA_old0 : ∀ j (hj : j < D₀.steps.length),
          D_A.clauses[j]'(by simp [hDA_len]; omega) = D₀.clauses[j]'(by simpa using hj) := fun j hj =>
        (hDA_old j (by omega) (by omega)).trans ((hDA3_old j (by omega)).trans (hDA1_old j hj (by omega)))
      let ltBs : List (Fin s) := (List.finRange s).filter fun C => decide (C.val < B.val)
      have hltBs_len : ltBs.length ≤ s := le_trans (List.length_filter_le _ _) (by simp)
      have buildR3 : ∀ (is : List (Fin n)) (D : DAGDeriv cnf),
          (∀ j (hj : j < D₀.steps.length),
            ∃ hj' : j < D.steps.length, D.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) →
          { D' : DAGDeriv cnf //
            D.steps.length ≤ D'.steps.length ∧
            D'.steps.length ≤ D.steps.length + is.length * (ltBs.length * (2 * n + 4) + 2) ∧
            (∀ j (hj : j < D.steps.length) (hj' : j < D'.steps.length),
              D'.clauses[j]'(by simpa using hj') = D.clauses[j]'(by simpa using hj)) ∧
            (∀ i ∈ is, ∃ j : Nat, ∃ hj : j < D'.steps.length,
              D'.clauses[j]'(by simpa using hj) =
                ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ :: ⟨varRes B i, false⟩ :: tLits) } := by
        intro is; induction is with
        | nil => intro D _; exact ⟨D, Nat.le_refl _, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
        | cons i irest ihi =>
            intro D hD_old0
            let ptrVar : Fin s → Fin (aadkRefVarCount n F.length s) :=
              fun C => if α i = false then varLpoint B C else varRpoint B C
            have buildR2 : ∀ (Cs : List (Fin s)) (hCs : ∀ C ∈ Cs, C.val < B.val) (Dc : DAGDeriv cnf),
                (∀ j (hj : j < D₀.steps.length),
                  ∃ hj' : j < Dc.steps.length,
                    Dc.clauses[j]'(by simpa using hj') = D₀.clauses[j]'(by simpa using hj)) →
                { D' : DAGDeriv cnf //
                  D'.steps.length = Dc.steps.length + Cs.length * (2 * n + 3) ∧
                  (∀ j (hj : j < Dc.steps.length) (hj' : j < D'.steps.length),
                    D'.clauses[j]'(by simpa using hj') = Dc.clauses[j]'(by simpa using hj)) ∧
                  (∀ C ∈ Cs, ∃ j : Nat, ∃ hj : j < D'.steps.length,
                    D'.clauses[j]'(by simpa using hj) =
                      ⟨varEnable B, false⟩ :: ⟨varRes B i, false⟩ :: ⟨ptrVar C, false⟩ :: tLits) } := by
              intro Cs; induction Cs with
              | nil => intro _ Dc _; exact ⟨Dc, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
              | cons C crest ihc =>
                  intro hCs Dc hDc_old0
                  have hCB : C.val < B.val := hCs C List.mem_cons_self
                  have hPrevC := hPrev C hCB
                  let jC0 := hPrevC.choose
                  have hjC0 : jC0 < D₀.steps.length := hPrevC.choose_spec.choose
                  have hjC0_eq : D₀.clauses[jC0]'(by simpa using hjC0) = pudlakTrueClause C α :=
                    hPrevC.choose_spec.choose_spec
                  have hDcC := hDc_old0 jC0 hjC0
                  have jC : jC0 < Dc.steps.length := hDcC.choose
                  have hjC_eq : Dc.clauses[jC0]'(by simpa using jC) = D₀.clauses[jC0]'(by simpa using hjC0) :=
                    hDcC.choose_spec
                  let baseC : Clause (aadkRefVarCount n F.length s) :=
                    ⟨varEnable B, false⟩ :: ⟨varEnable C, false⟩ :: ⟨varRes B i, false⟩ ::
                      ⟨ptrVar C, false⟩ :: tLits
                  let cLits := pudlakTrueLits (m := F.length) C α
                  have hsubC : ∀ u ∈ Dc.clauses[jC0]'(by simpa using jC), u ∈ baseC ++ cLits := by
                    intro u hu; rw [hjC_eq, hjC0_eq] at hu
                    rcases List.mem_cons.mp hu with rfl | ht
                    · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · exact List.mem_append_right _ ht
                  let Dc1 := Dc.addWeaken jC0 jC (baseC ++ cLits) hsubC
                  have hDc1_len : Dc1.steps.length = Dc.steps.length + 1 := by
                    simp [Dc1, DAGDeriv.addWeaken, DAGDeriv.snoc]
                  have hDc1_last : Dc1.clauses[Dc.steps.length]'(by simp [hDc1_len]) = baseC ++ cLits :=
                    Dc.snoc_clauses_last _ _
                  have addRef12 : ∀ (js : List (Fin n)) (Da : DAGDeriv cnf),
                      { D' : DAGDeriv cnf //
                        D'.steps.length = Da.steps.length + js.length ∧
                        (∀ k (hk : k < Da.steps.length) (hk' : k < D'.steps.length),
                          D'.clauses[k]'(by simpa using hk') = Da.clauses[k]'(by simpa using hk)) ∧
                        (∀ j ∈ js, ∃ k : Nat, ∃ hk : k < D'.steps.length,
                          D'.clauses[k]'(by simpa using hk) =
                            [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨ptrVar C, false⟩,
                              ⟨varLit C ⟨j, α j⟩, false⟩, ⟨varLit B ⟨j, α j⟩, true⟩]) } := by
                    intro js; induction js with
                    | nil => intro Da; exact ⟨Da, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
                    | cons j jrest ihj =>
                        intro Da
                        have hax12 : [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨ptrVar C, false⟩,
                            ⟨varLit C ⟨j, α j⟩, false⟩, ⟨varLit B ⟨j, α j⟩, true⟩] ∈ cnf := by
                          dsimp only [ptrVar]
                          cases hai : α i with
                          | false =>
                              simp only [↓reduceIte]
                              refine mem_aadkRefCNF_ref1 F s hCB i (fun heq => ?_)
                              have h1 := congrArg Lit.var heq; have h2 := congrArg Lit.sign heq
                              dsimp only at h1 h2; subst h1; rw [hai] at h2; cases h2
                          | true =>
                              simp only [Bool.true_eq_false, ↓reduceIte]
                              refine mem_aadkRefCNF_ref2 F s hCB i (fun heq => ?_)
                              have h1 := congrArg Lit.var heq; have h2 := congrArg Lit.sign heq
                              dsimp only at h1 h2; subst h1; rw [hai] at h2; cases h2
                        let Da1 := Da.addAxiom _ hax12
                        have hDa1_len : Da1.steps.length = Da.steps.length + 1 := by
                          simp [Da1, DAGDeriv.addAxiom, DAGDeriv.snoc]
                        let Rj := ihj Da1
                        refine ⟨Rj.1, (by have := Rj.2.1; simp only [List.length_cons]; omega), ?_, ?_⟩
                        · intro k hk hk'
                          exact (Rj.2.2.1 k (by omega) hk').trans (Da.snoc_clauses_lt _ _ hk)
                        · intro j' hj'
                          rcases List.mem_cons.mp hj' with rfl | hrest
                          · refine ⟨Da.steps.length, (by have := Rj.2.1; omega), ?_⟩
                            rw [Rj.2.2.1 Da.steps.length (by omega) (by have := Rj.2.1; omega)]
                            exact Da.snoc_clauses_last _ _
                          · exact Rj.2.2.2 j' hrest
                  rcases addRef12 (List.finRange n) Dc1 with ⟨Dc2, hDc2_len0, hDc2_old, hDc2_mem⟩
                  have hDc2_len : Dc2.steps.length = Dc.steps.length + 1 + n := by
                    rw [List.length_finRange] at hDc2_len0; omega
                  have hDc2_cur : Dc2.clauses[Dc.steps.length]'(by simp [hDc2_len]; omega) = baseC ++ cLits := by
                    rw [hDc2_old Dc.steps.length (by omega) (by omega), hDc1_last]
                  have hkillC : ∀ lt ∈ cLits, ∃ k : Nat, ∃ hk : k < Dc2.steps.length,
                      ⟨lt.var, !lt.sign⟩ ∈ Dc2.clauses[k]'(by simpa using hk) ∧
                      ∀ u ∈ Dc2.clauses[k]'(by simpa using hk), u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ baseC := by
                    intro lt hlt; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
                    obtain ⟨k, hk, hk_eq⟩ := hDc2_mem j (List.mem_finRange j)
                    refine ⟨k, hk, by rw [hk_eq]; simp, fun u hu => ?_⟩
                    rw [hk_eq] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl | rfl | rfl | rfl
                    · exact Or.inr List.mem_cons_self
                    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ List.mem_cons_self)))
                    · exact Or.inl rfl
                    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))
                  rcases peelLits baseC cLits Dc2 Dc.steps.length (by omega) hDc2_cur hkillC with
                    ⟨⟨Dc3, idxR1⟩, hDc3_len0, hidxR1_lt, hDc3_old, hDc3_eq⟩
                  dsimp only at hDc3_len0 hidxR1_lt hDc3_old hDc3_eq
                  have hDc3_len : Dc3.steps.length = Dc.steps.length + 1 + 2 * n := by
                    have hcl : cLits.length = n := by simp [cLits, pudlakTrueLits]
                    omega
                  have hax89 : [⟨varEnable B, false⟩, ⟨ptrVar C, false⟩, ⟨varEnable C, true⟩] ∈ cnf := by
                    dsimp only [ptrVar]; cases α i
                    · simp only [↓reduceIte]; exact mem_aadkRefCNF_ref8 F s hCB
                    · simp only [Bool.true_eq_false, ↓reduceIte]; exact mem_aadkRefCNF_ref9 F s hCB
                  let Dc4 := Dc3.addAxiom _ hax89
                  have hDc4_len : Dc4.steps.length = Dc3.steps.length + 1 := by
                    simp [Dc4, DAGDeriv.addAxiom, DAGDeriv.snoc]
                  have hDc4_ax : Dc4.clauses[Dc3.steps.length]'(by simp [hDc4_len]) =
                      [⟨varEnable B, false⟩, ⟨ptrVar C, false⟩, ⟨varEnable C, true⟩] := Dc3.snoc_clauses_last _ _
                  have hDc4_r1 : Dc4.clauses[idxR1]'(by simp [hDc4_len]; omega) = baseC :=
                    (Dc3.addAxiom_clauses_lt _ hax89 hidxR1_lt).trans (hDc3_eq hidxR1_lt)
                  let r2Cl : Clause (aadkRefVarCount n F.length s) :=
                    ⟨varEnable B, false⟩ :: ⟨varRes B i, false⟩ :: ⟨ptrVar C, false⟩ :: tLits
                  let Dc5 := Dc4.addResolve (varEnable C) Dc3.steps.length idxR1
                    (by omega) (by omega) r2Cl
                    (by rw [hDc4_ax]; simp) (by rw [hDc4_r1]; simp [baseC])
                    (fun u hu => by
                      rw [hDc4_ax] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact Or.inr List.mem_cons_self
                      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      · exact Or.inl rfl)
                    (fun u hu => by
                      rw [hDc4_r1] at hu; simp only [baseC, List.mem_cons] at hu
                      rcases hu with rfl | rfl | rfl | rfl | ht
                      · exact Or.inr List.mem_cons_self
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
                      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))))
                  have hDc5_len : Dc5.steps.length = Dc.steps.length + (2 * n + 3) := by
                    have h1 : Dc5.steps.length = Dc4.steps.length + 1 := by
                      simp [Dc5, DAGDeriv.addResolve, DAGDeriv.snoc]
                    omega
                  have hDc5_old : ∀ k (hk : k < Dc.steps.length),
                      Dc5.clauses[k]'(by simp [hDc5_len]; omega) = Dc.clauses[k]'(by simpa using hk) := fun k hk =>
                    (Dc4.snoc_clauses_lt _ _ (by omega)).trans ((Dc3.snoc_clauses_lt _ _ (by omega)).trans
                      ((hDc3_old k (by omega) (by omega)).trans ((hDc2_old k (by omega) (by omega)).trans
                        (Dc.addWeaken_clauses_lt _ _ _ _ hk))))
                  rcases ihc (fun x hx => hCs x (List.mem_cons_of_mem _ hx)) Dc5
                    (fun j hj => by
                      obtain ⟨hj1, h1⟩ := hDc_old0 j hj
                      exact ⟨by omega, (hDc5_old j hj1).trans h1⟩) with ⟨Dr, hDr_len, hDr_old, hDr_mem⟩
                  refine ⟨Dr, (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega), ?_, ?_⟩
                  · intro k hk hk'; exact (hDr_old k (by omega) hk').trans (hDc5_old k hk)
                  · intro C' hC'
                    rcases List.mem_cons.mp hC' with rfl | hrest
                    · refine ⟨Dc4.steps.length, by omega, ?_⟩
                      exact (hDr_old Dc4.steps.length (by omega) (by omega)).trans (Dc4.snoc_clauses_last _ _)
                    · exact hDr_mem C' hrest
            let R2 := buildR2 ltBs (fun C hC => of_decide_eq_true (List.mem_filter.mp hC).2) D hD_old0
            let Di1 := R2.1
            have hDi1_len : Di1.steps.length = D.steps.length + ltBs.length * (2 * n + 3) := R2.2.1
            let baseI : Clause (aadkRefVarCount n F.length s) :=
              ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ :: ⟨varRes B i, false⟩ :: tLits
            let ptrLits : Clause (aadkRefVarCount n F.length s) :=
              ltBs.map fun C => ⟨ptrVar C, true⟩
            have hax56 : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ :: ptrLits) ∈ cnf := by
              dsimp only [ptrLits, ptrVar, ltBs]
              cases α i
              · simp only [↓reduceIte]; exact mem_aadkRefCNF_ref5 F s B
              · simp only [Bool.true_eq_false, ↓reduceIte]; exact mem_aadkRefCNF_ref6 F s B
            let Di2 := Di1.addAxiom _ hax56
            have hDi2_len : Di2.steps.length = Di1.steps.length + 1 := by simp [Di2, DAGDeriv.addAxiom, DAGDeriv.snoc]
            have hDi2_last : Di2.clauses[Di1.steps.length]'(by simp [hDi2_len]) =
                ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ :: ptrLits := Di1.snoc_clauses_last _ _
            have hsub56 : ∀ u ∈ Di2.clauses[Di1.steps.length]'(by simp [hDi2_len]),
                u ∈ baseI ++ ptrLits := by
              intro u hu; rw [hDi2_last] at hu
              rcases List.mem_cons.mp hu with rfl | hu1
              · exact List.mem_append_left _ List.mem_cons_self
              · rcases List.mem_cons.mp hu1 with rfl | hu2
                · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact List.mem_append_right _ hu2
            let Di3 := Di2.addWeaken Di1.steps.length (by omega) (baseI ++ ptrLits) hsub56
            have hDi3_len : Di3.steps.length = Di1.steps.length + 2 := by
              simp [Di3, DAGDeriv.addWeaken, DAGDeriv.snoc, hDi2_len]
            have hDi3_last : Di3.clauses[Di1.steps.length + 1]'(by simp [hDi3_len]) = baseI ++ ptrLits := by
              simpa [Di3, hDi2_len] using Di2.addWeaken_clauses_last Di1.steps.length (by omega) _ hsub56
            have hDi3_old : ∀ k (hk : k < Di1.steps.length),
                Di3.clauses[k]'(by simp [hDi3_len]; omega) = Di1.clauses[k]'(by simpa using hk) := fun k hk =>
              (Di2.addWeaken_clauses_lt _ _ _ _ (by omega)).trans (Di1.snoc_clauses_lt _ _ hk)
            have hkillI : ∀ lt ∈ ptrLits, ∃ k : Nat, ∃ hk : k < Di3.steps.length,
                ⟨lt.var, !lt.sign⟩ ∈ Di3.clauses[k]'(by simpa using hk) ∧
                ∀ u ∈ Di3.clauses[k]'(by simpa using hk), u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ baseI := by
              intro lt hlt; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hlt
              obtain ⟨k, hk, hk_eq⟩ := R2.2.2.2 C hC
              refine ⟨k, by omega, by rw [hDi3_old k hk, hk_eq]; simp, fun u hu => ?_⟩
              rw [hDi3_old k hk, hk_eq] at hu; simp only [List.mem_cons] at hu
              rcases hu with rfl | rfl | rfl | ht
              · exact Or.inr List.mem_cons_self
              · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
            rcases peelLits baseI ptrLits Di3 (Di1.steps.length + 1) (by omega) hDi3_last hkillI with
              ⟨⟨Di4, idxR3⟩, hDi4_len0, hidxR3_lt, hDi4_old0, hDi4_eq⟩
            dsimp only at hDi4_len0 hidxR3_lt hDi4_old0 hDi4_eq
            have hDi4_len : Di4.steps.length = D.steps.length + (ltBs.length * (2 * n + 4) + 2) := by
              have hpl : ptrLits.length = ltBs.length := by simp [ptrLits]
              have hdist : ltBs.length * (2 * n + 3) + 2 + ltBs.length = ltBs.length * (2 * n + 4) + 2 := by ring
              omega
            have hDi4_old : ∀ k (hk : k < D.steps.length),
                Di4.clauses[k]'(by simp [hDi4_len]; omega) = D.clauses[k]'(by simpa using hk) := fun k hk =>
              (hDi4_old0 k (by omega) (by omega)).trans ((hDi3_old k (by omega)).trans (R2.2.2.1 k hk (by omega)))
            rcases ihi Di4 (fun j hj => by
              obtain ⟨hj1, h1⟩ := hD_old0 j hj
              exact ⟨by omega, (hDi4_old j hj1).trans h1⟩) with ⟨Dn, hDn_ge, hDn_le, hDn_old, hDn_mem⟩
            refine ⟨Dn, by omega,
              by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega, ?_, ?_⟩
            · intro k hk hk'; exact (hDn_old k (by omega) hk').trans (hDi4_old k hk)
            · intro i' hi'
              rcases List.mem_cons.mp hi' with rfl | hrest
              · refine ⟨idxR3, by omega, ?_⟩
                exact (hDn_old idxR3 hidxR3_lt (by omega)).trans (hDi4_eq hidxR3_lt)
              · exact hDn_mem i' hrest
      rcases buildR3 (List.finRange n) D_A (fun j hj => ⟨by omega, hDA_old0 j hj⟩) with
        ⟨DB1, hDB1_ge, hDB1_len0, hDB1_old, hDB1_mem⟩
      have hDB1_len : DB1.steps.length ≤ D_A.steps.length + n * (ltBs.length * (2 * n + 4) + 2) := by
        rw [List.length_finRange] at hDB1_len0; exact hDB1_len0
      let baseB : Clause (aadkRefVarCount n F.length s) :=
        ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ :: tLits
      let resLits : Clause (aadkRefVarCount n F.length s) :=
        (List.finRange n).map fun i => ⟨varRes B i, true⟩
      have hax4 := mem_aadkRefCNF_ref4 F s B
      let DB2 := DB1.addAxiom _ hax4
      have hDB2_len : DB2.steps.length = DB1.steps.length + 1 := by simp [DB2, DAGDeriv.addAxiom, DAGDeriv.snoc]
      have hDB2_last : DB2.clauses[DB1.steps.length]'(by simp [hDB2_len]) =
          ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ :: resLits := DB1.addAxiom_clauses_last _ hax4
      have hsub4 : ∀ u ∈ DB2.clauses[DB1.steps.length]'(by simp [hDB2_len]), u ∈ baseB ++ resLits := by
        intro u hu; rw [hDB2_last] at hu
        rcases List.mem_cons.mp hu with rfl | hu1
        · exact List.mem_append_left _ List.mem_cons_self
        · rcases List.mem_cons.mp hu1 with rfl | hu2
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_append_right _ hu2
      let DB3 := DB2.addWeaken DB1.steps.length (by omega) (baseB ++ resLits) hsub4
      have hDB3_len : DB3.steps.length = DB1.steps.length + 2 := by
        simp [DB3, DAGDeriv.addWeaken, DAGDeriv.snoc, hDB2_len]
      have hDB3_last : DB3.clauses[DB1.steps.length + 1]'(by simp [hDB3_len]) = baseB ++ resLits := by
        have h := DB2.addWeaken_clauses_last DB1.steps.length (by omega) (baseB ++ resLits) hsub4
        simpa [DB3, hDB2_len] using h
      have hDB3_old : ∀ k (hk : k < DB1.steps.length),
          DB3.clauses[k]'(by simp [hDB3_len]; omega) = DB1.clauses[k]'(by simpa using hk) := fun k hk =>
        (DB2.addWeaken_clauses_lt _ _ _ _ (by omega)).trans (DB1.addAxiom_clauses_lt _ hax4 hk)
      have hkillB : ∀ lt ∈ resLits, ∃ k : Nat, ∃ hk : k < DB3.steps.length,
          ⟨lt.var, !lt.sign⟩ ∈ DB3.clauses[k]'(by simpa using hk) ∧
          ∀ u ∈ DB3.clauses[k]'(by simpa using hk), u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ baseB := by
        intro lt hlt; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
        obtain ⟨k, hk, hk_eq⟩ := hDB1_mem i (List.mem_finRange i)
        refine ⟨k, by omega, by rw [hDB3_old k hk, hk_eq]; simp, fun u hu => ?_⟩
        rw [hDB3_old k hk, hk_eq] at hu; simp only [List.mem_cons] at hu
        rcases hu with rfl | rfl | rfl | ht
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      rcases peelLits baseB resLits DB3 (DB1.steps.length + 1) (by omega) hDB3_last hkillB with
        ⟨⟨D_B, idxB⟩, hDB_len, hidxB_lt, hDB_old, hDB_eq⟩
      dsimp only at hDB_len hidxB_lt hDB_old hDB_eq
      have hidxA_lt : idxA < D_B.steps.length := by omega
      have hidxA_eq : D_B.clauses[idxA]'(by simpa using hidxA_lt) = baseA := by
        have h1 := hDB_old idxA (by omega) hidxA_lt
        have h2 := hDB3_old idxA (by omega)
        have h3 := hDB1_old idxA hidxA_lt0 (by omega)
        rw [h1, h2, h3]; exact hDA_eq hidxA_lt0
      have hidxB_eq : D_B.clauses[idxB]'(by simpa using hidxB_lt) = baseB := hDB_eq hidxB_lt
      let D_final := D_B.addResolve (varDerived B) idxA idxB hidxA_lt hidxB_lt (pudlakTrueClause B α)
        (by rw [hidxA_eq]; simp [baseA]) (by rw [hidxB_eq]; simp [baseB])
        (fun u hu => by
          rw [hidxA_eq] at hu; rcases List.mem_cons.mp hu with rfl | h1
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp h1 with rfl | ht
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ ht))
        (fun u hu => by
          rw [hidxB_eq] at hu; rcases List.mem_cons.mp hu with rfl | h1
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp h1 with rfl | ht
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ ht))
      have hDf : D_final.steps.length = D_B.steps.length + 1 := by
        simp [D_final, DAGDeriv.addResolve, DAGDeriv.snoc]
      refine ⟨(D_final, D_B.steps.length), by dsimp only; omega, ?_, by dsimp only; omega, ?_, ?_⟩
      · have hrl : resLits.length = n := by simp [resLits]
        have hmul : n * (ltBs.length * (2 * n + 4) + 2) ≤ (s + 1) * (2 * n * n + 4 * n + 1) + 2 * n := by
          have hlt' : ltBs.length ≤ s + 1 := Nat.le_succ_of_le hltBs_len
          have h2 : n * (ltBs.length * (2 * n + 4)) ≤ n * ((s + 1) * (2 * n + 4)) :=
            Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ hlt')
          have h3 : n * ((s + 1) * (2 * n + 4)) = (s + 1) * (2 * n * n + 4 * n) := by ring
          nlinarith
        dsimp only; omega
      · intro j hj _
        have h1 := hDA_old0 j hj
        have h2 := hDB1_old j (by omega) (by omega)
        have h3 := hDB3_old j (by omega)
        have h4 := hDB_old j (by omega) (by omega)
        have h5 : D_final.clauses[j]'(by simp [hDf]; omega) = D_B.clauses[j]'(by simp; omega) := by
          simp [D_final, DAGDeriv.addResolve, DAGDeriv.snoc, DAGDeriv.clauses]
          rw [List.getElem_append_left (by simp; omega)]; simp
        exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
      · intro _; simp [D_final, DAGDeriv.addResolve, DAGDeriv.snoc, DAGDeriv.clauses, DAGResStep.clause]
    let stepCap := 3 * F.length + (s + 1) * (2 * n * n + 4 * n + 1) + 3 * n + 8
    have runBlocks : ∀ k (hk : k ≤ s),
        { D : DAGDeriv cnf //
          D.steps.length ≤ k * stepCap ∧
          ∀ C : Fin s, C.val < k → ∃ j : Nat, ∃ hj : j < D.steps.length,
            D.clauses[j]'(by simpa using hj) = pudlakTrueClause C α } := by
      intro k; induction k with
      | zero => intro _; exact ⟨DAGDeriv.empty cnf, by simp [DAGDeriv.empty], fun _ h => by cases h⟩
      | succ k ih =>
          intro hk
          rcases ih (Nat.le_of_succ_le hk) with ⟨Dprev, hDprev_le, hDprev_mem⟩
          let B : Fin s := ⟨k, hk⟩
          rcases blockStep B Dprev hDprev_mem with ⟨⟨Dnxt, idxNxt⟩, hge, hle, hidxN, hold, heqN⟩
          dsimp only at hge hle hidxN hold heqN
          refine ⟨Dnxt, ?_, fun C hC => ?_⟩
          · rw [Nat.add_mul, Nat.one_mul]; omega
          · by_cases hCk : C.val < k
            · obtain ⟨j, hj, hj_eq⟩ := hDprev_mem C hCk
              exact ⟨j, by omega, (hold j hj (by omega)).trans hj_eq⟩
            · have hCeq : C = B := Fin.ext (by dsimp only [B]; omega)
              subst hCeq; exact ⟨idxNxt, hidxN, heqN hidxN⟩
    rcases runBlocks s (Nat.le_refl s) with ⟨DAll, hAll_le, hAll_mem⟩
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    have hRootEx := hAll_mem lastB (Nat.sub_lt hs Nat.zero_lt_one)
    let jRoot := hRootEx.choose
    have hjRoot : jRoot < DAll.steps.length := hRootEx.choose_spec.choose
    have hjRoot_eq : DAll.clauses[jRoot]'(by simpa using hjRoot) = pudlakTrueClause lastB α :=
      hRootEx.choose_spec.choose_spec
    have hax11 : [⟨varEnable lastB, true⟩] ∈ cnf := by
      simp only [cnf, aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
      right; right; exact List.mem_singleton_self _
    let Dr1 := DAll.addAxiom _ hax11
    have hDr1_len : Dr1.steps.length = DAll.steps.length + 1 := by simp [Dr1, DAGDeriv.addAxiom, DAGDeriv.snoc]
    have hDr1_ax : Dr1.clauses[DAll.steps.length]'(by simp [hDr1_len]) = [⟨varEnable lastB, true⟩] :=
      DAll.addAxiom_clauses_last _ hax11
    have hDr1_rt : Dr1.clauses[jRoot]'(by simp [hDr1_len]; omega) = pudlakTrueClause lastB α :=
      (DAll.addAxiom_clauses_lt _ hax11 hjRoot).trans hjRoot_eq
    let rLits := pudlakTrueLits (m := F.length) lastB α
    let Dr2 := Dr1.addResolve (varEnable lastB) DAll.steps.length jRoot (by omega) (by omega)
      ([] ++ rLits) (by rw [hDr1_ax]; simp) (by rw [hDr1_rt]; simp [pudlakTrueClause])
      (fun u hu => by rw [hDr1_ax] at hu; simp only [List.mem_singleton] at hu; exact Or.inl hu)
      (fun u hu => by
        rw [hDr1_rt] at hu; rcases List.mem_cons.mp hu with rfl | ht
        · exact Or.inl rfl
        · exact Or.inr ht)
    have hDr2_len : Dr2.steps.length = DAll.steps.length + 2 := by
      simp [Dr2, DAGDeriv.addResolve, DAGDeriv.snoc, hDr1_len]
    have hDr2_last : Dr2.clauses[DAll.steps.length + 1]'(by simp [hDr2_len]) = [] ++ rLits := by
      simpa [Dr2, DAGDeriv.addResolve, DAGResStep.clause, hDr1_len] using Dr1.snoc_clauses_last _ _
    have addRef10 : ∀ (is : List (Fin n)) (Da : DAGDeriv cnf),
        { D' : DAGDeriv cnf //
          D'.steps.length = Da.steps.length + is.length ∧
          (∀ k (hk : k < Da.steps.length) (hk' : k < D'.steps.length),
            D'.clauses[k]'(by simpa using hk') = Da.clauses[k]'(by simpa using hk)) ∧
          (∀ i ∈ is, ∃ k : Nat, ∃ hk : k < D'.steps.length,
            D'.clauses[k]'(by simpa using hk) = [⟨varLit lastB ⟨i, α i⟩, false⟩]) } := by
      intro is; induction is with
      | nil => intro Da; exact ⟨Da, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
      | cons i irest ih =>
          intro Da
          have hax10 : [⟨varLit lastB ⟨i, α i⟩, false⟩] ∈ cnf := by
            simp only [cnf, aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
            right; left; exact List.mem_map.mpr ⟨⟨i, α i⟩, mem_allLits _, rfl⟩
          let Da1 := Da.addAxiom _ hax10
          have hDa1_len : Da1.steps.length = Da.steps.length + 1 := by
            simp [Da1, DAGDeriv.addAxiom, DAGDeriv.snoc]
          rcases ih Da1 with ⟨Dr, hDr_len, hDr_old, hDr_mem⟩
          refine ⟨Dr, (by simp only [List.length_cons]; omega), ?_, ?_⟩
          · intro k hk hk'; exact (hDr_old k (by omega) hk').trans (Da.addAxiom_clauses_lt _ hax10 hk)
          · intro i' hi'
            rcases List.mem_cons.mp hi' with rfl | hrest
            · refine ⟨Da.steps.length, (by omega), ?_⟩
              exact (hDr_old Da.steps.length (by omega) (by omega)).trans (Da.addAxiom_clauses_last _ hax10)
            · exact hDr_mem i' hrest
    rcases addRef10 (List.finRange n) Dr2 with ⟨Dr3, hDr3_len0, hDr3_old, hDr3_mem⟩
    have hDr3_len : Dr3.steps.length = DAll.steps.length + 2 + n := by
      rw [List.length_finRange] at hDr3_len0; omega
    have hDr3_cur : Dr3.clauses[DAll.steps.length + 1]'(by simp [hDr3_len]; omega) = [] ++ rLits := by
      rw [hDr3_old (DAll.steps.length + 1) (by omega) (by omega), hDr2_last]
    have hkillR : ∀ lt ∈ rLits, ∃ k : Nat, ∃ hk : k < Dr3.steps.length,
        ⟨lt.var, !lt.sign⟩ ∈ Dr3.clauses[k]'(by simpa using hk) ∧
        ∀ u ∈ Dr3.clauses[k]'(by simpa using hk), u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ ([] : Clause _) := by
      intro lt hlt; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
      obtain ⟨k, hk, hk_eq⟩ := hDr3_mem i (List.mem_finRange i)
      refine ⟨k, hk, by rw [hk_eq]; simp, fun u hu => ?_⟩
      rw [hk_eq] at hu; simp only [List.mem_singleton] at hu; exact Or.inl hu
    rcases peelLits [] rLits Dr3 (DAll.steps.length + 1) (by omega) hDr3_cur hkillR with
      ⟨⟨Df, fIdx⟩, hDf_len, hf_lt, _, hf_eq⟩
    dsimp only at hDf_len hf_lt hf_eq
    rcases Df.finishAtNil fIdx hf_lt (hf_eq hf_lt) with ⟨π, hπ_sz⟩
    refine ⟨π, ?_⟩; have hrl : rLits.length = n := by simp [rLits, pudlakTrueLits]
    have hsc : (s + 1) * stepCap = s * stepCap + stepCap := by ring
    change π.size ≤ (s + 1) * stepCap + 2 * n + 4; omega
  · have hnil_mem : ([] : Clause (aadkRefVarCount n F.length s)) ∈ cnf := by
      simp only [cnf, aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
      right; exact List.mem_singleton_self _
    let D0 := (DAGDeriv.empty cnf).addAxiom [] hnil_mem
    have hne : D0.steps ≠ [] := by simp [D0, DAGDeriv.addAxiom, DAGDeriv.snoc]
    refine ⟨⟨D0.steps, D0.valid, hne, by simp [D0, DAGDeriv.addAxiom, DAGDeriv.snoc, DAGResStep.clause]⟩, ?_⟩
    simp [DAGResProof.size, D0, DAGDeriv.addAxiom, DAGDeriv.snoc, DAGDeriv.empty, pudlakSizeBound]

/-! ### Depth-2 Fan-In-2 Circuit (`Section 7.3`), Uniform `Theorem 7.4`, & Concrete `Cor 5.7` Wiring -/

/-- A depth-2 fan-in-at-most-2 Boolean gate over input indices `(a-lit, α)`, matching Section 7.3
Equations `(7.6)`–`(7.22)` (`const`, single literal, or conjunction of two literals). -/
inductive Depth2FanIn2Gate where
  -- Constant gate `0` or `1` (template clauses `(7.6)`, `(7.9)`, `(7.13)`–`(7.14)`).
  | const (b : Bool)
  -- Single-input literal gate `±α_i` (`(7.8)`, `(7.10)`, `(7.15)`–`(7.20)`).
  | lit (idx : Nat) (sign : Bool)
  -- Fan-in-2 conjunction gate `ℓ₁ ∧ ℓ₂` (`(7.12)` `a-lit ∧ ±α`, `(7.21)`–`(7.22)` `±α_i ∧ ±α_j`).
  | and2 (idx₁ : Nat) (sign₁ : Bool) (idx₂ : Nat) (sign₂ : Bool)
  deriving DecidableEq, Repr

/-- Number of input variables consulted by a `Depth2FanIn2Gate` (always `≤ 2`). -/
def Depth2FanIn2Gate.fanIn : Depth2FanIn2Gate → Nat
  | .const _ => 0
  | .lit _ _ => 1
  | .and2 _ _ _ _ => 2

/-- Every gate in Section 7.3 Equations `(7.6)`–`(7.22)` has fan-in at most `2` (so fixing `φ`
eliminates all `a-lit` inputs and embeds every gate of `π = P↾φ(α)` into width-2 extensions
`ext2CNF φ`, the exact key observation of Section 7.3 and Lemma 9.6). -/
theorem depth2FanIn2Gate_fanIn_le_two (g : Depth2FanIn2Gate) : g.fanIn ≤ 2 := by
  cases g <;> simp [Depth2FanIn2Gate.fanIn]

/-- Variable count `5 * n + 1` for the local `(7.23)`–`(7.27)` Resolution chain at fixed `(B, A)`:
`0 .. n-1`: `α_i`; `n .. 3*n-1`: `sat^A_ℓ`; `3*n .. 5*n-1`: `weak^L_{(Ref-3, B, A, ℓ)}`;
`5*n`: `mistake_c`. -/
def satChainVarCount (n : Nat) : Nat := 5 * n + 1

/-- Index of `α_i` in `satChainVarCount n`. -/
def scAlpha {n : Nat} (i : Fin n) : Fin (satChainVarCount n) :=
  ⟨i.val, by dsimp only [satChainVarCount]; omega⟩

/-- Index of `sat^A_ℓ` in `satChainVarCount n`. -/
def scSat {n : Nat} (ℓ : Lit n) : Fin (satChainVarCount n) :=
  ⟨n + (litIdx ℓ).val, by
    dsimp only [satChainVarCount]; have := (litIdx ℓ).isLt; omega⟩

/-- Index of `weak^L_{(Ref-3, B, A, ℓ)}` in `satChainVarCount n`. -/
def scWeak {n : Nat} (ℓ : Lit n) : Fin (satChainVarCount n) :=
  ⟨3 * n + (litIdx ℓ).val, by
    dsimp only [satChainVarCount]; have := (litIdx ℓ).isLt; omega⟩

/-- Index of `mistake_c` in `satChainVarCount n`. -/
def scMistake (n : Nat) : Fin (satChainVarCount n) :=
  ⟨5 * n, by dsimp only [satChainVarCount]; omega⟩

/-- The exact `(7.23)`–`(7.27)` local CNF slice for clause `A` of `F` (fixed `F`, so `a-lit^A_ℓ` is
evaluated to `true`/`false`): `(Sat-1)`–`(Sat-4)` for `A`, the `(7.23)`–`(7.24)` circuit clauses
for `ℓ ∈ F[A]`, and `¬mistake_c ∨ ¬weak^L_ℓ` from `∼Ref_t` plus `[mistake_c]` to refute. -/
def satChainCNF {n : Nat} (cA : Clause n) : CNF (satChainVarCount n) :=
  -- `(Sat-1)`: `¬sat^A_ℓ` for `ℓ ∉ cA`
  (((allLits n).filter fun ℓ => decide (ℓ ∉ cA)).map fun ℓ => [⟨scSat ℓ, false⟩]) ++
  -- `(Sat-2)` and `(Sat-3)`: `¬sat^A_{x_i} ∨ α_i` and `¬sat^A_{¬x_i} ∨ ¬α_i`
  ((List.finRange n).map fun i => [⟨scSat ⟨i, true⟩, false⟩, ⟨scAlpha i, true⟩]) ++
  ((List.finRange n).map fun i => [⟨scSat ⟨i, false⟩, false⟩, ⟨scAlpha i, false⟩]) ++
  -- `(Sat-4)`: `⋁_{ℓ ∈ allLits n} sat^A_ℓ`
  [((allLits n).map fun ℓ => ⟨scSat ℓ, true⟩)] ++
  -- `(7.23)`–`(7.24)` restricted to `cA`: `weak^L_ℓ ∨ ¬α(ℓ)` for `ℓ ∈ cA`
  (((allLits n).filter fun ℓ => decide (ℓ ∈ cA)).map fun ℓ =>
    [⟨scWeak ℓ, true⟩, ⟨scAlpha ℓ.var, !ℓ.sign⟩]) ++
  -- `∼Ref_t` clauses for `(Ref-7)`: `¬mistake_c ∨ ¬weak^L_ℓ`
  ((allLits n).map fun ℓ => [⟨scMistake n, false⟩, ⟨scWeak ℓ, false⟩]) ++
  -- Negation of goal `¬mistake_c`
  [[⟨scMistake n, true⟩]]

/-- **Theorem 7.4 Key Resolution Chain `(7.23)`–`(7.27)` (`aadk25_theorem_7_4_sat_chain_res`):**
Constructively executes the exact Section 7.4 derivation of `(7.25)` (`weak^L_{x_j} ∨ ¬sat^A_{x_j}`
— wait: resolving `(7.23)` with `(Sat-2)` gives `¬sat^A_{x_j} ∨ weak^L_{x_j}`), `(7.26)`, `(7.27)`,
and `¬mistake_c` in linear size `≤ 12 * n + 8` DAG Resolution steps for EVERY clause `cA : Clause n`! -/
noncomputable def aadk25_theorem_7_4_sat_chain_res {n : Nat} (cA : Clause n) :
    { π : DAGResProof (satChainCNF cA) // π.size ≤ 12 * n + 8 } := by
  let cnf := satChainCNF cA
  -- Step 1: For every `ℓ ∈ allLits n`, derive `[⟨scSat ℓ, false⟩, ⟨scMistake n, false⟩]`
  have buildPerLit : ∀ (L : List (Lit n)) (D : DAGDeriv cnf),
      { D' : DAGDeriv cnf //
        D.steps.length ≤ D'.steps.length ∧
        D'.steps.length ≤ D.steps.length + 5 * L.length ∧
        (∀ k (hk : k < D.steps.length) (hk' : k < D'.steps.length),
          D'.clauses[k]'(by simpa using hk') = D.clauses[k]'(by simpa using hk)) ∧
        (∀ ℓ ∈ L, ∃ k : Nat, ∃ hk : k < D'.steps.length,
          D'.clauses[k]'(by simpa using hk) = [⟨scSat ℓ, false⟩, ⟨scMistake n, false⟩]) } := by
    intro L; induction L with
    | nil => intro D; exact ⟨D, Nat.le_refl _, by simp, fun _ _ _ => rfl, fun _ h => by cases h⟩
    | cons ℓ rest ih =>
        intro D
        by_cases hℓ : ℓ ∈ cA
        · have hax23 : [⟨scSat ℓ, false⟩, ⟨scAlpha ℓ.var, ℓ.sign⟩] ∈ cnf := by
            rcases ℓ with ⟨v, sg⟩
            cases sg
            · simp only [cnf, satChainCNF, List.mem_append]; left; left; left; left; right
              exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
            · simp only [cnf, satChainCNF, List.mem_append]; left; left; left; left; left; right
              exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
          have hax723 : [⟨scWeak ℓ, true⟩, ⟨scAlpha ℓ.var, !ℓ.sign⟩] ∈ cnf := by
            simp only [cnf, satChainCNF, List.mem_append]; left; left; right
            exact List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hℓ⟩, rfl⟩
          have haxM : [⟨scMistake n, false⟩, ⟨scWeak ℓ, false⟩] ∈ cnf := by
            simp only [cnf, satChainCNF, List.mem_append]; left; right
            exact List.mem_map.mpr ⟨ℓ, mem_allLits ℓ, rfl⟩
          let D1 := D.addAxiom _ hax23
          let D2 := D1.addAxiom _ hax723
          have hD1_len : D1.steps.length = D.steps.length + 1 := by simp [D1, DAGDeriv.addAxiom, DAGDeriv.snoc]
          have hD2_len : D2.steps.length = D.steps.length + 2 := by
            simp [D2, DAGDeriv.addAxiom, DAGDeriv.snoc, hD1_len]
          have hD2_1 : D2.clauses[D.steps.length]'(by simp [hD2_len]) =
              [⟨scSat ℓ, false⟩, ⟨scAlpha ℓ.var, ℓ.sign⟩] :=
            (D1.snoc_clauses_lt _ _ (by omega)).trans (D.snoc_clauses_last _ _)
          have hD2_2 : D2.clauses[D.steps.length + 1]'(by simp [hD2_len]) =
              [⟨scWeak ℓ, true⟩, ⟨scAlpha ℓ.var, !ℓ.sign⟩] := by
            simpa [D2, DAGDeriv.addAxiom, DAGResStep.clause, hD1_len] using D1.snoc_clauses_last _ _
          let cl25 : Clause (satChainVarCount n) := [⟨scSat ℓ, false⟩, ⟨scWeak ℓ, true⟩]
          let D3 : DAGDeriv cnf :=
            if hs : ℓ.sign = true then
              D2.addResolve (scAlpha ℓ.var) D.steps.length (D.steps.length + 1) (by omega) (by omega) cl25
                (by rw [hD2_1, hs]; simp) (by rw [hD2_2, hs]; simp)
                (fun u hu => by
                  rw [hD2_1, hs] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inr List.mem_cons_self
                  · exact Or.inl rfl)
                (fun u hu => by
                  rw [hD2_2, hs] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact Or.inl rfl)
            else
              have hsf : ℓ.sign = false := by cases h : ℓ.sign <;> simp_all
              D2.addResolve (scAlpha ℓ.var) (D.steps.length + 1) D.steps.length (by omega) (by omega) cl25
                (by rw [hD2_2, hsf]; simp) (by rw [hD2_1, hsf]; simp)
                (fun u hu => by
                  rw [hD2_2, hsf] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact Or.inl rfl)
                (fun u hu => by
                  rw [hD2_1, hsf] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Or.inr List.mem_cons_self
                  · exact Or.inl rfl)
          have hD3_len : D3.steps.length = D.steps.length + 3 := by
            dsimp only [D3]; split_ifs <;> simp [DAGDeriv.addResolve, DAGDeriv.snoc, hD2_len]
          have hD3_last : D3.clauses[D.steps.length + 2]'(by simp [hD3_len]) = cl25 := by
            dsimp only [D3]; split_ifs <;>
              simpa [DAGDeriv.addResolve, DAGResStep.clause, hD2_len] using D2.snoc_clauses_last _ _
          have hD3_old : ∀ k (hk : k < D.steps.length),
              D3.clauses[k]'(by simp [hD3_len]; omega) = D.clauses[k]'(by simpa using hk) := by
            intro k hk
            have h1 := D.addAxiom_clauses_lt _ hax23 hk
            have h2 := D1.addAxiom_clauses_lt _ hax723 (j := k) (by rw [hD1_len]; omega)
            have h3 : D3.clauses[k]'(by simp [hD3_len]; omega) = D2.clauses[k]'(by simp [hD2_len]; omega) := by
              dsimp only [D3]; split_ifs <;> exact D2.snoc_clauses_lt _ _ (by omega)
            exact h3.trans (h2.trans h1)
          let D4 := D3.addAxiom _ haxM
          have hD4_len : D4.steps.length = D.steps.length + 4 := by
            simp [D4, DAGDeriv.addAxiom, DAGDeriv.snoc, hD3_len]
          have hD4_25 : D4.clauses[D.steps.length + 2]'(by simp [hD4_len]) = cl25 :=
            (D3.snoc_clauses_lt _ _ (by omega)).trans hD3_last
          have hD4_M : D4.clauses[D.steps.length + 3]'(by simp [hD4_len]) =
              [⟨scMistake n, false⟩, ⟨scWeak ℓ, false⟩] := by
            simpa [D4, DAGDeriv.addAxiom, DAGResStep.clause, hD3_len] using D3.snoc_clauses_last _ _
          let D5 := D4.addResolve (scWeak ℓ) (D.steps.length + 2) (D.steps.length + 3)
            (by omega) (by omega) [⟨scSat ℓ, false⟩, ⟨scMistake n, false⟩]
            (by rw [hD4_25]; simp [cl25]) (by rw [hD4_M]; simp)
            (fun u hu => by
              rw [hD4_25] at hu; simp only [cl25, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact Or.inr List.mem_cons_self
              · exact Or.inl rfl)
            (fun u hu => by
              rw [hD4_M] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact Or.inl rfl)
          have hD5_len : D5.steps.length = D.steps.length + 5 := by
            simp [D5, DAGDeriv.addResolve, DAGDeriv.snoc, hD4_len]
          let R := ih D5
          refine ⟨R.1, by have := R.2.1; omega,
            by have := R.2.2.1; simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro k hk hk'
            exact (R.2.2.2.1 k (by omega) hk').trans
              ((D4.snoc_clauses_lt _ _ (by omega)).trans
                ((D3.snoc_clauses_lt _ _ (by omega)).trans (hD3_old k hk)))
          · intro ℓ' hℓ'
            rcases List.mem_cons.mp hℓ' with rfl | hrest
            · refine ⟨D.steps.length + 4, by have := R.2.1; omega, ?_⟩
              rw [R.2.2.2.1 (D.steps.length + 4) (by omega) (by have := R.2.1; omega)]
              simpa [D5, DAGDeriv.addResolve, DAGResStep.clause, hD4_len] using D4.snoc_clauses_last _ _
            · exact R.2.2.2.2 ℓ' hrest
        · have hax1 : [⟨scSat ℓ, false⟩] ∈ cnf := by
            simp only [cnf, satChainCNF, List.mem_append]; left; left; left; left; left; left
            exact List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr ⟨mem_allLits ℓ, decide_eq_true hℓ⟩, rfl⟩
          let D1 := D.addAxiom _ hax1
          have hD1_len : D1.steps.length = D.steps.length + 1 := by simp [D1, DAGDeriv.addAxiom, DAGDeriv.snoc]
          have hD1_last : D1.clauses[D.steps.length]'(by simp [hD1_len]) = [⟨scSat ℓ, false⟩] :=
            D.snoc_clauses_last _ _
          let D2 := D1.addWeaken D.steps.length (by omega) [⟨scSat ℓ, false⟩, ⟨scMistake n, false⟩]
            (fun u hu => by rw [hD1_last] at hu; simp only [List.mem_singleton] at hu; simp [hu])
          have hD2_len : D2.steps.length = D.steps.length + 2 := by
            simp [D2, DAGDeriv.addWeaken, DAGDeriv.snoc, hD1_len]
          let R := ih D2
          refine ⟨R.1, by have := R.2.1; omega,
            by have := R.2.2.1; simp only [List.length_cons]; omega, ?_, ?_⟩
          · intro k hk hk'
            exact (R.2.2.2.1 k (by omega) hk').trans
              ((D1.snoc_clauses_lt _ _ (by omega)).trans (D.snoc_clauses_lt _ _ hk))
          · intro ℓ' hℓ'
            rcases List.mem_cons.mp hℓ' with rfl | hrest
            · refine ⟨D.steps.length + 1, by have := R.2.1; omega, ?_⟩
              rw [R.2.2.2.1 (D.steps.length + 1) (by omega) (by have := R.2.1; omega)]
              simpa [D2, DAGDeriv.addWeaken, DAGResStep.clause, hD1_len] using D1.snoc_clauses_last _ _
            · exact R.2.2.2.2 ℓ' hrest
  rcases buildPerLit (allLits n) (DAGDeriv.empty cnf) with ⟨D1, _, hD1_le0, _, hD1_mem⟩
  have hall_len : (AADK25v1ProofAnalysisCore.allLits n).length = 2 * n := by
    dsimp only [AADK25v1ProofAnalysisCore.allLits]
    have h : ∀ (L : List (Fin n)),
        (L.flatMap fun i => ([⟨i, true⟩, ⟨i, false⟩] : List (Lit n))).length = 2 * L.length := by
      intro L; induction L with
      | nil => rfl
      | cons a as ih => simp [ih]; omega
    rw [h, List.length_finRange]
  have hD1_len : D1.steps.length ≤ 10 * n := by
    rw [hall_len] at hD1_le0; simp only [DAGDeriv.empty, List.length_nil] at hD1_le0; omega
  let satLits : Clause (satChainVarCount n) := (allLits n).map fun ℓ => ⟨scSat ℓ, true⟩
  have hax4 : satLits ∈ cnf := by
    simp only [cnf, satChainCNF, List.mem_append]; left; left; left; right; exact List.mem_singleton_self _
  let D2 := D1.addAxiom satLits hax4
  have hD2_len : D2.steps.length = D1.steps.length + 1 := by simp [D2, DAGDeriv.addAxiom, DAGDeriv.snoc]
  have hD2_last : D2.clauses[D1.steps.length]'(by simp [hD2_len]) = satLits := D1.addAxiom_clauses_last _ hax4
  let D3 := D2.addWeaken D1.steps.length (by omega) ([⟨scMistake n, false⟩] ++ satLits)
    (fun u hu => by rw [hD2_last] at hu; exact List.mem_append_right _ hu)
  have hD3_len : D3.steps.length = D1.steps.length + 2 := by simp [D3, DAGDeriv.addWeaken, DAGDeriv.snoc, hD2_len]
  have hD3_last : D3.clauses[D1.steps.length + 1]'(by simp [hD3_len]) = [⟨scMistake n, false⟩] ++ satLits := by
    have h := D2.addWeaken_clauses_last D1.steps.length (by omega) ([⟨scMistake n, false⟩] ++ satLits)
      (fun u hu => by rw [hD2_last] at hu; exact List.mem_append_right _ hu)
    simpa [D3, hD2_len] using h
  have hD3_old : ∀ k (hk : k < D1.steps.length),
      D3.clauses[k]'(by simp [hD3_len]; omega) = D1.clauses[k]'(by simpa using hk) := fun k hk =>
    (D2.addWeaken_clauses_lt _ _ _ _ (by omega)).trans (D1.addAxiom_clauses_lt _ hax4 hk)
  have hkillS : ∀ lt ∈ satLits, ∃ k : Nat, ∃ hk : k < D3.steps.length,
      ⟨lt.var, !lt.sign⟩ ∈ D3.clauses[k]'(by simpa using hk) ∧
      ∀ u ∈ D3.clauses[k]'(by simpa using hk),
        u = ⟨lt.var, !lt.sign⟩ ∨ u ∈ ([⟨scMistake n, false⟩] : Clause _) := by
    intro lt hlt; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hlt
    obtain ⟨k, hk, hk_eq⟩ := hD1_mem ℓ (mem_allLits ℓ)
    refine ⟨k, by omega, by rw [hD3_old k hk, hk_eq]; simp, fun u hu => ?_⟩
    rw [hD3_old k hk, hk_eq] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr List.mem_cons_self
  rcases peelLits [⟨scMistake n, false⟩] satLits D3 (D1.steps.length + 1) (by omega) hD3_last hkillS with
    ⟨⟨D4, idxNegM⟩, hD4_len, hidxM_lt, _, hD4_eq⟩
  dsimp only at hD4_len hidxM_lt hD4_eq
  have haxPosM : [⟨scMistake n, true⟩] ∈ cnf := by
    simp only [cnf, satChainCNF, List.mem_append]; right; exact List.mem_singleton_self _
  let D5 := D4.addAxiom _ haxPosM
  have hD5_len : D5.steps.length = D4.steps.length + 1 := by simp [D5, DAGDeriv.addAxiom, DAGDeriv.snoc]
  have hD5_pos : D5.clauses[D4.steps.length]'(by simp [hD5_len]) = [⟨scMistake n, true⟩] :=
    D4.addAxiom_clauses_last _ haxPosM
  have hD5_neg : D5.clauses[idxNegM]'(by simp [hD5_len]; omega) =
      [⟨scMistake n, false⟩] := (D4.addAxiom_clauses_lt _ haxPosM hidxM_lt).trans (hD4_eq hidxM_lt)
  let D6 := D5.addResolve (scMistake n) D4.steps.length idxNegM (by omega) (by omega) []
    (by rw [hD5_pos]; simp) (by rw [hD5_neg]; simp)
    (fun u hu => by rw [hD5_pos] at hu; simp only [List.mem_singleton] at hu; exact Or.inl hu)
    (fun u hu => by rw [hD5_neg] at hu; simp only [List.mem_singleton] at hu; exact Or.inl hu)
  have hD6_len : D6.steps.length = D5.steps.length + 1 := by simp [D6, DAGDeriv.addResolve, DAGDeriv.snoc]
  have hne : D6.steps ≠ [] := by simp [D6, DAGDeriv.addResolve, DAGDeriv.snoc]
  refine ⟨⟨D6.steps, D6.valid, hne, by simp [D6, DAGDeriv.addResolve, DAGDeriv.snoc, DAGResStep.clause]⟩, ?_⟩
  have hsl : satLits.length = 2 * n := by simp [satLits, hall_len]
  simp only [DAGResProof.size]; omega

/-- **Theorem 7.4 (`aadk25_theorem_7_4_pudlak_uniform_res`, Pudlák's Upper Bound in Resolution):**
Synthesizes the three constructive components of Sections 7.2–7.4 for every `n, m, s`:
1. `pudlakSizeBound n m s = Θ(s(m + sn²))` uniformly bounds the explicit `DAGResProof` of
   `aadkRefCNF F s` whenever `CNF.eval F α = true`;
2. Every gate of the circuit `π = P(φ, α, s)` in Equations `(7.6)`–`(7.22)` is a
   `Depth2FanIn2Gate` of fan-in `≤ 2`;
3. For every clause `cA` of `F`, the `(7.23)`–`(7.27)` Resolution derivation derives `¬mistake_c`
   in `≤ 12 * n + 8` steps. -/
theorem aadk25_theorem_7_4_pudlak_uniform_res {n : Nat} (F : CNF n) (s : Nat) :
    (∀ α : Assignment n, CNF.eval F α = true →
      ∃ π : DAGResProof (aadkRefCNF F s), π.size ≤ pudlakSizeBound n F.length s) ∧
    (∀ g : Depth2FanIn2Gate, g.fanIn ≤ 2) ∧
    (∀ cA ∈ F, ∃ π : DAGResProof (satChainCNF cA), π.size ≤ 12 * n + 8) := by
  refine ⟨fun α hα => ⟨(aadk25_pudlak_refutation_upper_bound F s α hα).1,
      (aadk25_pudlak_refutation_upper_bound F s α hα).2⟩,
    depth2FanIn2Gate_fanIn_le_two, fun cA _ =>
      ⟨(aadk25_theorem_7_4_sat_chain_res cA).1, (aadk25_theorem_7_4_sat_chain_res cA).2⟩⟩

/-- **Concrete `Corollary 5.7` Wiring (`aadk25_corollary_5_7_concrete_vc_wiring`):**
Packages Appendix B `satToVCGraph`, Definition 5.1 `vcCNF G (m * (n - 1))` (`(VC-1)`–`(VC-4)`),
Lemma 5.3, `vcCNF_sat_iff_hasVertexCover`, and Theorem 5.4's agnostic `funcPhpCNF` restriction lower
bound into `Corollary 5.7`: for `n ≥ 3`, 3-CNF `φ`, `EF`-proofs at `sFn` (Corollary 5.5 via
Cook–Pitassi '90), and `S ≥_p EF`, 3-SAT reduces to `InPAP S sFn` and every `DAGResProof` of
`vcCNF (satToVCGraph hn φ) (φ.length * (n - 1))` has size at least the minimum `funcPhpCNF (n - 1)`
refutation size. -/
theorem aadk25_corollary_5_7_concrete_vc_wiring {EF S : AbstractCRSystem} {sFn : Nat → Nat}
    (hsim : S.PSimulates EF)
    (hCor55 : ∀ {n : Nat} (hn : 3 ≤ n) (φ : CNF3 n),
      ∃ p : EF.Proof, EF.provesUnsat
        (.ref (vcCNF (satToVCGraph hn φ) (φ.length * (n - 1)))
          (sFn (vcVarCount (φ.length * n) (φ.length * (n - 1))))) p)
    {n : Nat} (hn : 3 ≤ n) (φ : CNF3 n) (hm : 0 < φ.length) :
    (∃ p : EF.Proof,
      ((∃ α : Assignment n, evalCNF3 φ α = true) ↔
        InPAP S sFn (vcCNF (satToVCGraph hn φ) (φ.length * (n - 1)))
          (hsim.tr (.ref (vcCNF (satToVCGraph hn φ) (φ.length * (n - 1)))
            (sFn (vcVarCount (φ.length * n) (φ.length * (n - 1))))) p)
          (sFn (vcVarCount (φ.length * n) (φ.length * (n - 1)))))) ∧
    (∀ {L : Nat}, (∀ π' : DAGResProof (funcPhpCNF (n - 1)), L ≤ π'.size) →
      ∀ π : DAGResProof (vcCNF (satToVCGraph hn φ) (φ.length * (n - 1))), L ≤ π.size) := by
  obtain ⟨p, hp⟩ := hCor55 hn φ
  have heq : (∃ α : Assignment n, evalCNF3 φ α = true) ↔
      (∃ τ : Assignment (vcVarCount (φ.length * n) (φ.length * (n - 1))),
        CNF.eval (vcCNF (satToVCGraph hn φ) (φ.length * (n - 1))) τ = true) := by
    rw [aadk25_lemma_5_3_3sat_iff_vc hn φ, ← vcCNF_sat_iff_hasVertexCover (Nat.mul_pos hm (by omega))]
  refine ⟨⟨p, ⟨fun hs => ⟨Nat.le_refl _, heq.mp hs, hsim.preserves _ p hp⟩, fun ⟨_, ht, _⟩ => heq.mpr ht⟩⟩,
    fun hPHP π => ?_⟩
  have hn_eq : (n - 1) + 1 = n := by omega
  have hcast : ∀ (a b : Nat) (hab : a = b) (G₁ : SimpleGraphFin a) (k : Nat) (p₁ : DAGResProof (vcCNF G₁ k)),
      ∃ p₂ : DAGResProof (vcCNF (hab ▸ G₁) k), p₂.size = p₁.size := by
    intro a b hab; subst hab; intro G₁ k p₁; exact ⟨p₁, rfl⟩
  obtain ⟨p₂, hsz₂⟩ := hcast _ _ (congrArg (φ.length * ·) hn_eq.symm) (satToVCGraph hn φ) (φ.length * (n - 1)) π
  have hlb := aadk25_theorem_5_4_agnostic_lb hm (by omega) hPHP
    ((congrArg (φ.length * ·) hn_eq.symm) ▸ satToVCGraph hn φ) p₂
  omega
end ConstructiveContrapositionAndPudlak
end PNP.AADK25v1S12ResLowerBoundVC
