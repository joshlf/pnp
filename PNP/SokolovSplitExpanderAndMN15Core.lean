/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FourierBasisReverseSwitchCore
import PNP.SparseExpanderClosureAndFilterCore
import PNP.OntoAndBijectivePHPCore
import PNP.ABSRWBoundaryExpansion
import PNP.PCRSizeDegreeTradeoff
import PNP.FLMNVPCRVsPCSeparation

/-!
# Split-Expander `{±1}` `SOS` vs. `PCR` Exponential Separation & Mikša–Nordström `FPHP` Core

Formalizes:

1. **Mikša–Nordström (*CCC* '15) Sparse Graph `FPHP` Exponential `PCR` Lower Bounds (`Section 1`):**
   - `graphPHPCNF` / `graphFPHPCNF` (without `Onto` axioms), `(U, V)_E`-respectful boundary
     expansion & closure, `BoolMLPoly F N` `DegLex` ideal reduction `R_G` with private-hole
     invariance (`mn15_thm_3_8`, `mn15_cor_3_29`, `mn15_thm_4_9`), and an explicit bounded-degree
     `(n / 1000, 12, 4)`-boundary expander (`MaxDegree 24`) via `injLists` + finite counting
     (`mn15_thm_4_10` giving `2 ^ Ω(n)` `PCR` size over every `[Field F]`).
2. **Sokolov (*STOC* '20, §§5–6) `Split_x`, `[GHP02]` `SOS_{±1}` Upper Bounds & Separation (`Section 2`):**
   - `xorSplitML` and `sokolov_sos_xorSplit_lift` lifting `SOS_{±1}` refutations across `XOR_2`.
   - Explicit `[GHP02]` constant-degree linear-size `RealSoSRefutation` → `FourierSoSProof ℝ` upper
     bounds on `graphFPHPCNF` and `xorSubstCNF (graphFPHPCNF G)` (`ghp_graphFPHP_realSoS_ub`,
     `ghp_graphFPHP_fourierSoS_ub`, `ghp_xorSubst_graphFPHP_fourierSoS_ub`).
   - Unconditional `Ω(n)` degree / `qDeg` and sublinear-degree `exp(Ω(n))` `PCR^F_{±1}` lower bounds
     (`sokolov_thm_5_10`, `sokolov_fourierPCR_qDeg_lb`, `sokolov_cor_5_11`, `sokolov_thm_6_3`) and
     the complete `SOS_{±1}` vs. `PCR` / `PCR^F_{±1}` separation theorem (`sokolov_thm_6_6`).

## References

- Dmitry Sokolov (*STOC* '20, `doi:10.1145/3357713.3384288`).
- Matej Mikša and Jakob Nordström (*CCC* '15, `doi:10.4230/LIPIcs.CCC.2015.467`).
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (*Moscow Math. J.* '02).
-/

set_option autoImplicit false

namespace PNP.SokolovSplitExpanderAndMN15Core

open Classical in
attribute [local instance] Classical.propDecidable

open Finset BigOperators
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations (pcr_p_simulates_pc)
open PNP.PCRMultilinearizationCore (cnfMaxLen length_le_cnfMaxLen)
open PNP.PCRSizeDegreeTradeoff (pcr_degree_to_monomial_size_lb)
open PNP.PCXORSubstitutionCore
open PNP.BerkholzPCSoSSASeparationCore
open PNP.FourierBasisQuadRepProofCore
open PNP.SokolovGadgetSymmetrySoSLB
open PNP.FourierBasisReverseSwitchCore
open PNP.SparseExpanderClosureAndFilterCore
open PNP.OntoAndBijectivePHPCore
open PNP.ABSRWGenerator
open PNP.FLMNVPCRVsPCSeparation (flmnv_xorSubst_pcr_size_lb flmnv_xorSubst_pcr_exp_size_lb_of_pc_deg)

private theorem foldl_max_le_iff_sokolov {α : Type} (xs : List α) (f : α → Nat) (B : Nat) :
    (xs.map f).foldl max 0 ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  suffices h : ∀ init : Nat, (xs.map f).foldl max init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B by
    simpa [Nat.zero_le] using h 0
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
      intro init; simp only [List.map_cons, List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max init (f x)), Nat.max_le]; tauto

private theorem list_sum_map_le_mul {α : Type} (f : α → Nat) (M : Nat)
    (xs : List α) (h : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ M * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ,
        Nat.add_comm (M * xs.length) M]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ## Section 1: Mikša–Nordström (`CCC` '15) Sparse Graph `FPHP` Exponential `PCR` Lower Bounds -/

section MiksaNordstromSparseFPHP

/-! ### Part 2A: Sparse Graph `PHP` / `FPHP` Formulas & Boundary-Graph Bridge -/

/-- Sparse graph relational Pigeonhole Principle CNF (`graphPHPCNF G`, without `Onto` clauses):
pigeon totality `⋁_{e ∈ ∂(i)} x_e` plus hole injectivity `¬x_{e₁} ∨ ¬x_{e₂}`. -/
def graphPHPCNF {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  graphTotalityClauses G ++ graphHoleInjClauses G

/-- Sparse graph functional Pigeonhole Principle CNF (`graphFPHPCNF G`, without `Onto` clauses):
pigeon totality, hole injectivity, and pigeon functionality `¬x_{e₁} ∨ ¬x_{e₂}`. -/
def graphFPHPCNF {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  graphTotalityClauses G ++ graphHoleInjClauses G ++ graphFuncClauses G

/-- Every clause of `graphPHPCNF G` belongs to `graphFPHPCNF G`. -/
theorem graphPHPCNF_subset_graphFPHPCNF {L R : Nat} (G : BipartitePHPGraph L R) :
    ∀ c ∈ graphPHPCNF G, c ∈ graphFPHPCNF G :=
  fun _ hc => List.mem_append_left _ hc

/-- Every clause of `graphFPHPCNF G` belongs to `graphBijectivePHPCNF G`. -/
theorem graphFPHPCNF_subset_graphBijectivePHPCNF {L R : Nat} (G : BipartitePHPGraph L R) :
    ∀ c ∈ graphFPHPCNF G, c ∈ graphBijectivePHPCNF G :=
  fun _ hc => List.mem_append_left _ hc

private def findTrueEdgePHP {n : Nat} (a : Assignment n) : List (Fin n) → Option (Fin n)
  | [] => none
  | e :: es => if a e then some e else findTrueEdgePHP a es

private theorem findTrueEdgePHP_of_clause {n : Nat} (a : Assignment n) :
    ∀ es : List (Fin n), Clause.eval (es.map fun e => (⟨e, true⟩ : Lit n)) a = true →
      ∃ e : Fin n, findTrueEdgePHP a es = some e ∧ e ∈ es ∧ a e = true
  | [], h => by cases h
  | e :: es, h => by
      by_cases hae : a e = true
      · exact ⟨e, by simp [findTrueEdgePHP, hae], List.mem_cons_self, hae⟩
      · have hes : Clause.eval (es.map fun e => (⟨e, true⟩ : Lit n)) a = true := by
          simp only [List.map_cons, Clause.eval_cons, Lit.eval, hae, beq_true, Bool.false_or] at h
          exact h
        obtain ⟨e', he', hm, ha'⟩ := findTrueEdgePHP_of_clause a es hes
        exact ⟨e', by simp [findTrueEdgePHP, hae, he'], List.mem_cons_of_mem _ hm, ha'⟩

/-- Choice-free unsatisfiability of `graphPHPCNF G` (`[propext, Quot.sound]`) whenever `R < L`. -/
theorem graphPHPCNF_unsat {L R : Nat} (G : BipartitePHPGraph L R) (hRL : R < L) :
    (graphPHPCNF G).Unsatisfiable := by
  intro a; cases hev : (graphPHPCNF G).eval a with
  | false => rfl
  | true =>
      exfalso
      have htot : ∀ i : Fin L, ∃ e : Fin G.numEdges,
          findTrueEdgePHP a (G.pigeonEdges i) = some e ∧ G.src e = i ∧ a e = true := fun i => by
        have hmem : ((G.pigeonEdges i).map fun e => (⟨e, true⟩ : Lit G.numEdges)) ∈ graphPHPCNF G :=
          List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        obtain ⟨e, hf, hm, ha⟩ := findTrueEdgePHP_of_clause a (G.pigeonEdges i)
          ((CNF.eval_eq_true_iff _ a).mp hev _ hmem)
        exact ⟨e, hf, (G.mem_pigeonEdges_iff i e).mp hm, ha⟩
      let fEdge : Fin L → Fin G.numEdges := fun i =>
        match findTrueEdgePHP a (G.pigeonEdges i) with
        | some e => e
        | none => ⟨0, by obtain ⟨e, _⟩ := htot i; exact Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt⟩
      have hf_spec : ∀ i : Fin L, G.src (fEdge i) = i ∧ a (fEdge i) = true := fun i => by
        obtain ⟨e, hf, hs, ha⟩ := htot i; rw [show fEdge i = e by simp [fEdge, hf]]; exact ⟨hs, ha⟩
      have hf_inj : Function.Injective (fun i => G.dst (fEdge i)) := fun i₁ i₂ hfeq => by
        have hinj : (pairwiseNegClauses (G.holeEdges (G.dst (fEdge i₁)))).eval a = true :=
          (CNF.eval_eq_true_iff _ a).mpr fun c hc => (CNF.eval_eq_true_iff _ a).mp hev _
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨G.dst (fEdge i₁), List.mem_finRange _, hc⟩))
        have heq_e := mem_pairwiseNegClauses_unique hinj
          ((G.mem_holeEdges_iff (G.dst (fEdge i₁)) (fEdge i₁)).mpr rfl)
          ((G.mem_holeEdges_iff (G.dst (fEdge i₁)) (fEdge i₂)).mpr hfeq.symm)
          (hf_spec i₁).2 (hf_spec i₂).2
        rw [← (hf_spec i₁).1, ← (hf_spec i₂).1, heq_e]
      have hlen := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
        ((List.finRange L).map fun i => G.dst (fEdge i)) (List.finRange R)
        ((List.nodup_finRange L).map hf_inj) fun x _ => List.mem_finRange x
      simp only [List.length_map, List.length_finRange] at hlen; omega

/-- Choice-free unsatisfiability of `graphFPHPCNF G` whenever `R < L`. -/
theorem graphFPHPCNF_unsat {L R : Nat} (G : BipartitePHPGraph L R) (hRL : R < L) :
    (graphFPHPCNF G).Unsatisfiable := fun a => by
  cases hev : (graphFPHPCNF G).eval a with
  | false => rfl
  | true =>
      have hphp : (graphPHPCNF G).eval a = true := (CNF.eval_eq_true_iff _ a).mpr fun c hc =>
        (CNF.eval_eq_true_iff _ a).mp hev c (graphPHPCNF_subset_graphFPHPCNF G c hc)
      exact absurd ((graphPHPCNF_unsat G hRL a).symm.trans hphp) Bool.false_ne_true

/-- Maximum clause width of `graphFPHPCNF G` is at most `max Δ 2` when `G.MaxDegree Δ`. -/
theorem graphFPHPCNF_width_le {L R Δ : Nat} {G : BipartitePHPGraph L R} (hdeg : G.MaxDegree Δ) :
    ∀ c ∈ graphFPHPCNF G, c.length ≤ max Δ 2 :=
  fun c hc => graphBijectivePHPCNF_width_le hdeg c (graphFPHPCNF_subset_graphBijectivePHPCNF G c hc)

/-- `cnfMaxLen (graphFPHPCNF G) ≤ max Δ 2` whenever `G.MaxDegree Δ`. -/
theorem cnfMaxLen_graphFPHPCNF_le {L R Δ : Nat} {G : BipartitePHPGraph L R}
    (hdeg : G.MaxDegree Δ) : cnfMaxLen (graphFPHPCNF G) ≤ max Δ 2 :=
  PNP.PCRMultilinearizationCore.cnfMaxLen_le_of_all (graphFPHPCNF_width_le hdeg)

/-- Literal-weighted `cnfSize` bound for `graphFPHPCNF G` when `G.MaxDegree Δ`. -/
theorem cnfSize_graphFPHPCNF_le {L R Δ : Nat} {G : BipartitePHPGraph L R}
    (hdeg : G.MaxDegree Δ) :
    cnfSize (graphFPHPCNF G) ≤ (L + R) * (1 + Δ * Δ) * (max Δ 2 + 1) := by
  have h1 : (graphTotalityClauses G).length = L := by simp [graphTotalityClauses]
  have h2 : (graphHoleInjClauses G).length ≤ R * (Δ * Δ) := by
    simpa [graphHoleInjClauses] using PNP.BussFregePHP.length_flatMap_le
      (fun j : Fin R => pairwiseNegClauses (G.holeEdges j)) (Δ * Δ) (List.finRange R)
      fun j _ => Nat.le_trans (pairwiseNegClauses_count_le _) (Nat.mul_le_mul (hdeg.2 j) (hdeg.2 j))
  have h3 : (graphFuncClauses G).length ≤ L * (Δ * Δ) := by
    simpa [graphFuncClauses] using PNP.BussFregePHP.length_flatMap_le
      (fun i : Fin L => pairwiseNegClauses (G.pigeonEdges i)) (Δ * Δ) (List.finRange L)
      fun i _ => Nat.le_trans (pairwiseNegClauses_count_le _) (Nat.mul_le_mul (hdeg.1 i) (hdeg.1 i))
  have hlen : (graphFPHPCNF G).length ≤ (L + R) * (1 + Δ * Δ) := by
    unfold graphFPHPCNF; simp only [List.length_append, h1]; nlinarith
  exact le_trans (PNP.BussFregePHP.cnfSize_le (max Δ 2 + 1) _ fun c hc =>
    Nat.succ_le_succ (graphFPHPCNF_width_le hdeg c hc)) (Nat.mul_le_mul_right _ hlen)

/-- Canonical conversion of `BipartitePHPGraph L R` into `BipartiteGraph L R`. -/
def phpToBipartiteGraph {L R : Nat} (G : BipartitePHPGraph L R) : BipartiteGraph L R :=
  fun i => Finset.univ.filter fun j => G.adj i j = true

/-- Membership in `phpToBipartiteGraph G i` iff there is an edge connecting `i` and `j`. -/
theorem mem_phpToBipartiteGraph_iff {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) (j : Fin R) :
    j ∈ phpToBipartiteGraph G i ↔ ∃ e : Fin G.numEdges, G.src e = i ∧ G.dst e = j := by
  simp only [phpToBipartiteGraph, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hadj => let ⟨e, he⟩ := G.exists_edgeOf_of_adj hadj; ⟨e, (G.edgeOf_some_iff i j e).mp he⟩,
    fun ⟨e, hs, hd⟩ => hs ▸ hd ▸ G.adj_src_dst e⟩

/-- Left degree in `phpToBipartiteGraph G` equals `(G.pigeonEdges i).length`. -/
theorem card_phpToBipartiteGraph_eq {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) : (phpToBipartiteGraph G i).card = (G.pigeonEdges i).length := by
  rw [← List.toFinset_card_of_nodup (G.pigeonEdges_nodup i)]
  refine (Finset.card_bij (fun e _ => G.dst e) ?_ ?_ ?_).symm
  · intro e he; rw [List.mem_toFinset, G.mem_pigeonEdges_iff] at he
    exact (mem_phpToBipartiteGraph_iff G i _).mpr ⟨e, he, rfl⟩
  · intro e₁ he₁ e₂ he₂ hd; rw [List.mem_toFinset, G.mem_pigeonEdges_iff] at he₁ he₂
    exact G.src_dst_inj (he₁.trans he₂.symm) hd
  · intro j hj; obtain ⟨e, hs, hd⟩ := (mem_phpToBipartiteGraph_iff G i j).mp hj
    exact ⟨e, List.mem_toFinset.mpr ((G.mem_pigeonEdges_iff i e).mpr hs), hd⟩

/-! ### Part 2B: `BoolMLPoly F N`, `DegLex` Ordering, and Ideal Reduction `remIdeal` -/

/-- Multilinear Boolean (`x_e^2 = x_e`) polynomial ring `F[x_0, ..., x_{N-1}] / ⟨x_e^2 - x_e⟩`,
with monomial basis indexed by `Finset (Fin N)` and multiplication `mono S * mono T = mono (S ∪ T)`. -/
@[ext]
structure BoolMLPoly (F : Type) (N : Nat) where
  -- Coefficient of the squarefree `{0, 1}` monomial `∏_{e ∈ M} x_e`.
  coeff : Finset (Fin N) → F

namespace BoolMLPoly

section AlgebraInsts
variable {F : Type} [CommRing F] {N : Nat}

/-- Zero polynomial in `BoolMLPoly F N`. -/
def zero : BoolMLPoly F N := ⟨fun _ => 0⟩
/-- Scalar constant polynomial in `BoolMLPoly F N`. -/
def C (r : F) : BoolMLPoly F N := ⟨fun M => if M = ∅ then r else 0⟩
/-- Basis monomial `∏_{e ∈ M} x_e` in `BoolMLPoly F N`. -/
def mono (M : Finset (Fin N)) : BoolMLPoly F N := ⟨fun T => if T = M then 1 else 0⟩
/-- Single variable `x_e = mono {e}` in `BoolMLPoly F N`. -/
def var (e : Fin N) : BoolMLPoly F N := mono {e}
/-- Addition in `BoolMLPoly F N`. -/
def add (p q : BoolMLPoly F N) : BoolMLPoly F N := ⟨fun M => p.coeff M + q.coeff M⟩
/-- Additive negation in `BoolMLPoly F N`. -/
def neg (p : BoolMLPoly F N) : BoolMLPoly F N := ⟨fun M => -p.coeff M⟩
/-- Scalar multiplication in `BoolMLPoly F N`. -/
def smul (r : F) (p : BoolMLPoly F N) : BoolMLPoly F N := ⟨fun M => r * p.coeff M⟩
/-- Multilinear Boolean product (`mono S * mono T = mono (S ∪ T)`). -/
def mul (p q : BoolMLPoly F N) : BoolMLPoly F N :=
  ⟨fun M => ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
    if S ∪ T = M then p.coeff S * q.coeff T else 0⟩

private def nsmul_bml (k : Nat) (p : BoolMLPoly F N) : BoolMLPoly F N := smul (k : F) p
private def zsmul_bml (k : Int) (p : BoolMLPoly F N) : BoolMLPoly F N := smul (k : F) p

private lemma mul_assoc_coeff (p q r : BoolMLPoly F N) (M : Finset (Fin N)) :
    (mul (mul p q) r).coeff M = (mul p (mul q r)).coeff M := by
  dsimp only [mul]
  have hL1 : ∀ S D : Finset (Fin N),
      (if S ∪ D = M then (∑ A, ∑ B, if A ∪ B = S then p.coeff A * q.coeff B else 0) * r.coeff D else 0) =
      ∑ A, ∑ B, if A ∪ B = S ∧ S ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0 := fun S D => by
    by_cases hSD : S ∪ D = M
    · simp only [hSD, ↓reduceIte, Finset.sum_mul, and_true]; refine Finset.sum_congr rfl fun A _ =>
        Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
    · simp [hSD]
  have hR1 : ∀ A S : Finset (Fin N),
      (if A ∪ S = M then p.coeff A * ∑ B, ∑ D, if B ∪ D = S then q.coeff B * r.coeff D else 0 else 0) =
      ∑ B, ∑ D, if B ∪ D = S ∧ A ∪ S = M then p.coeff A * q.coeff B * r.coeff D else 0 := fun A S => by
    by_cases hAS : A ∪ S = M
    · simp only [hAS, ↓reduceIte, Finset.mul_sum, and_true]; refine Finset.sum_congr rfl fun B _ =>
        Finset.sum_congr rfl fun D _ => by split_ifs <;> simp [mul_assoc]
    · simp [hAS]
  have hL : (∑ S, ∑ D, ∑ A, ∑ B, if A ∪ B = S ∧ S ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0) =
      ∑ A, ∑ B, ∑ D, if A ∪ B ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0 := by
    calc _ = ∑ S, ∑ A, ∑ B, ∑ D, if A ∪ B = S ∧ S ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0 :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ A, ∑ B, ∑ D, ∑ S,
            if S = A ∪ B then (if A ∪ B ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0) else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun S _ => by
                  by_cases h1 : S = A ∪ B
                  · subst h1; simp
                  · simp [h1, Ne.symm h1]
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
  have hR : (∑ A, ∑ S, ∑ B, ∑ D, if B ∪ D = S ∧ A ∪ S = M then p.coeff A * q.coeff B * r.coeff D else 0) =
      ∑ A, ∑ B, ∑ D, if A ∪ B ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0 := by
    calc _ = ∑ A, ∑ B, ∑ D, ∑ S,
            if S = B ∪ D then (if A ∪ B ∪ D = M then p.coeff A * q.coeff B * r.coeff D else 0) else 0 :=
            Finset.sum_congr rfl fun A _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun B _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun S _ => by
                  by_cases h1 : S = B ∪ D
                  · subst h1; simp [Finset.union_assoc]
                  · simp [h1, Ne.symm h1]
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
  rw [Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun D _ => hL1 S D, hL, ← hR]
  exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun S _ => (hR1 A S).symm

private lemma nsmul_zero_bml (a : BoolMLPoly F N) : nsmul_bml 0 a = zero := by ext M; simp [nsmul_bml, smul, zero]
private lemma nsmul_succ_bml (k : Nat) (a : BoolMLPoly F N) : nsmul_bml (k + 1) a = add (nsmul_bml k a) a := by
  ext M; dsimp only [nsmul_bml, add, smul]; push_cast; ring
private lemma zsmul_zero_bml (a : BoolMLPoly F N) : zsmul_bml 0 a = zero := by ext M; simp [zsmul_bml, smul, zero]
private lemma zsmul_succ_bml (k : Nat) (a : BoolMLPoly F N) :
    zsmul_bml (Int.ofNat k.succ) a = add (zsmul_bml (Int.ofNat k) a) a := by
  ext M; dsimp only [zsmul_bml, add, smul]
  rw [show ((Int.ofNat (k + 1) : Int) : F) = (k : F) + 1 by simp [Int.ofNat_eq_natCast],
    show ((Int.ofNat k : Int) : F) = (k : F) by simp [Int.ofNat_eq_natCast]]; ring
private lemma zsmul_neg_bml (k : Nat) (a : BoolMLPoly F N) :
    zsmul_bml (Int.negSucc k) a = neg (zsmul_bml (k.succ : Int) a) := by
  ext M; dsimp only [zsmul_bml, neg, smul]; rw [Int.cast_negSucc]; push_cast; ring
private lemma one_mul_bml (a : BoolMLPoly F N) : mul (C 1) a = a := by
  ext M; dsimp only [mul, C]
  rw [Finset.sum_eq_single ∅]
  · simp only [↓reduceIte, one_mul, Finset.empty_union]
    rw [Finset.sum_ite_eq' Finset.univ M a.coeff]; simp
  · intro S _ hS; exact Finset.sum_eq_zero fun T _ => by simp [hS]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma mul_comm_bml (a b : BoolMLPoly F N) : mul a b = mul b a := by
  ext M; dsimp only [mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun S _ => by
    rw [Finset.union_comm]; split_ifs <;> simp [mul_comm]
private lemma mul_one_bml (a : BoolMLPoly F N) : mul a (C 1) = a := by rw [mul_comm_bml, one_mul_bml]
private lemma zero_mul_bml (a : BoolMLPoly F N) : mul zero a = zero := by ext M; simp [mul, zero]
private lemma mul_zero_bml (a : BoolMLPoly F N) : mul a zero = zero := by ext M; simp [mul, zero]
private lemma natCast_zero_bml : (C ((0 : Nat) : F) : BoolMLPoly F N) = zero := by ext M; simp [C, zero]
private lemma natCast_succ_bml (k : Nat) :
    (C ((k + 1 : Nat) : F) : BoolMLPoly F N) = add (C (k : F)) (C 1) := by
  ext M; dsimp only [C, add]; split_ifs <;> simp [Nat.cast_add]
private lemma intCast_negSucc_bml (k : Nat) :
    (C ((Int.negSucc k : Int) : F) : BoolMLPoly F N) = neg (C ((k.succ : Nat) : F)) := by
  ext M; dsimp only [C, neg]; rw [Int.cast_negSucc]; split_ifs <;> simp
private lemma C_mul_C_bml (a b : F) : (C (a * b) : BoolMLPoly F N) = mul (C a) (C b) := by
  ext M; dsimp only [mul, C]
  rw [Finset.sum_eq_single ∅]
  · simp only [↓reduceIte, Finset.empty_union, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ M (fun T => if T = ∅ then a * b else 0)]; simp
  · intro S _ hS; exact Finset.sum_eq_zero fun T _ => by simp [hS]
  · intro h; exact absurd (Finset.mem_univ _) h
private lemma smul_eq_C_mul_bml (r : F) (p : BoolMLPoly F N) : smul r p = mul (C r) p := by
  ext M; dsimp only [mul, C, smul]
  rw [Finset.sum_eq_single ∅]
  · simp only [↓reduceIte, Finset.empty_union]
    rw [Finset.sum_ite_eq' Finset.univ M (fun T => r * p.coeff T)]; simp
  · intro S _ hS; exact Finset.sum_eq_zero fun T _ => by simp [hS]
  · intro h; exact absurd (Finset.mem_univ _) h

instance : CommRing (BoolMLPoly F N) where
  add := add
  add_assoc a b c := by ext M; exact add_assoc _ _ _
  zero := zero
  zero_add a := by ext M; exact zero_add _
  add_zero a := by ext M; exact add_zero _
  nsmul := nsmul_bml
  nsmul_zero := nsmul_zero_bml
  nsmul_succ := nsmul_succ_bml
  zsmul := zsmul_bml
  zsmul_zero' := zsmul_zero_bml
  zsmul_succ' := zsmul_succ_bml
  zsmul_neg' := zsmul_neg_bml
  neg := neg
  sub p q := add p (neg q)
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := by ext M; exact neg_add_cancel _
  add_comm a b := by ext M; exact add_comm _ _
  mul := mul
  mul_assoc a b c := by ext M; exact mul_assoc_coeff a b c M
  one := C 1
  one_mul := one_mul_bml
  mul_comm := mul_comm_bml
  mul_one := mul_one_bml
  zero_mul := zero_mul_bml
  mul_zero := mul_zero_bml
  left_distrib a b c := by
    ext M; change (mul a (add b c)).coeff M = (add (mul a b) (mul a c)).coeff M
    dsimp only [mul, add]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [mul_add]
  right_distrib a b c := by
    ext M; change (mul (add a b) c).coeff M = (add (mul a c) (mul b c)).coeff M
    dsimp only [mul, add]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp [add_mul]
  natCast k := C (k : F)
  natCast_zero := natCast_zero_bml
  natCast_succ := natCast_succ_bml
  intCast k := C (k : F)
  intCast_ofNat k := by change (C ((k : Int) : F) : BoolMLPoly F N) = C (k : F); simp
  intCast_negSucc := intCast_negSucc_bml

instance : Algebra F (BoolMLPoly F N) where
  smul := smul
  algebraMap :=
    { toFun := C
      map_one' := rfl
      map_mul' := fun a b => by change (C (a * b) : BoolMLPoly F N) = mul (C a) (C b); exact C_mul_C_bml a b
      map_zero' := by ext M; change (C (0 : F) : BoolMLPoly F N).coeff M = zero.coeff M; simp [C, zero]
      map_add' := fun a b => by ext M; change (C (a + b) : BoolMLPoly F N).coeff M = (add (C a) (C b)).coeff M
                                dsimp only [C, add]; split_ifs <;> simp }
  commutes' r p := by change mul (C r) p = mul p (C r); exact mul_comm_bml _ _
  smul_def' r p := by change smul r p = mul (C r) p; exact smul_eq_C_mul_bml r p

@[simp] private lemma zero_coeff (M : Finset (Fin N)) : (0 : BoolMLPoly F N).coeff M = 0 := rfl
@[simp] private lemma one_coeff (M : Finset (Fin N)) :
    (1 : BoolMLPoly F N).coeff M = if M = ∅ then 1 else 0 := rfl
@[simp] private lemma C_coeff (r : F) (M : Finset (Fin N)) :
    (C r : BoolMLPoly F N).coeff M = if M = ∅ then r else 0 := rfl
@[simp] private lemma mono_coeff (S M : Finset (Fin N)) :
    (mono S : BoolMLPoly F N).coeff M = if M = S then 1 else 0 := rfl
@[simp] private lemma add_coeff (p q : BoolMLPoly F N) (M : Finset (Fin N)) :
    (p + q).coeff M = p.coeff M + q.coeff M := rfl
@[simp] private lemma neg_coeff (p : BoolMLPoly F N) (M : Finset (Fin N)) : (-p).coeff M = -p.coeff M := rfl
@[simp] private lemma sub_coeff (p q : BoolMLPoly F N) (M : Finset (Fin N)) :
    (p - q).coeff M = p.coeff M - q.coeff M := (sub_eq_add_neg _ _).symm
@[simp] private lemma smul_coeff (r : F) (p : BoolMLPoly F N) (M : Finset (Fin N)) :
    (r • p).coeff M = r * p.coeff M := rfl
private lemma mul_coeff (p q : BoolMLPoly F N) (M : Finset (Fin N)) :
    (p * q).coeff M = ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
      if S ∪ T = M then p.coeff S * q.coeff T else 0 := rfl
private lemma algebraMap_eq_C (r : F) : algebraMap F (BoolMLPoly F N) r = C r := rfl

private lemma mono_mul_mono (S T : Finset (Fin N)) :
    (mono S : BoolMLPoly F N) * mono T = mono (S ∪ T) := by
  ext M; rw [mul_coeff, Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single T]
    · simp [eq_comm]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro X _ hX; exact Finset.sum_eq_zero fun x _ => by simp [hX]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma var_sq (e : Fin N) : (var e : BoolMLPoly F N) * var e = var e := by
  simp [var, mono_mul_mono]

private lemma mono_eq_prod_var (S : Finset (Fin N)) :
    (mono S : BoolMLPoly F N) = ∏ e ∈ S, var e := by
  induction S using Finset.induction_on with
  | empty => ext M; simp
  | @insert e T he ih => rw [Finset.prod_insert he, ← ih, var, mono_mul_mono, Finset.singleton_union]

/-- Finite support of `p : BoolMLPoly F N`. -/
noncomputable def supp (p : BoolMLPoly F N) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun M => p.coeff M ≠ 0

@[simp] private lemma mem_supp_iff {p : BoolMLPoly F N} {M : Finset (Fin N)} :
    M ∈ p.supp ↔ p.coeff M ≠ 0 := by simp [supp]

/-- Maximum monomial degree appearing in `p.supp`. -/
noncomputable def deg (p : BoolMLPoly F N) : Nat := p.supp.sup Finset.card

private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → BoolMLPoly F N) (T : Finset (Fin N)) :
    (∑ i ∈ s, f i).coeff T = ∑ i ∈ s, (f i).coeff T := by
  induction s using Finset.induction_on with
  | empty => simp | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma as_sum_supp (p : BoolMLPoly F N) : p = ∑ M ∈ p.supp, p.coeff M • mono M := by
  ext T; rw [coeff_sum_finset]
  by_cases hT : T ∈ p.supp
  · rw [Finset.sum_eq_single T]
    · simp
    · intro M _ hne; simp [Ne.symm hne]
    · intro hn; exact absurd hT hn
  · rw [mem_supp_iff, not_not] at hT; rw [hT]; symm
    exact Finset.sum_eq_zero fun M hM => by
      have hne : T ≠ M := fun he => by subst he; exact (mem_supp_iff.mp hM) hT
      simp [hne]

private lemma deg_mono_le (M : Finset (Fin N)) : (mono M : BoolMLPoly F N).deg ≤ M.card :=
  Finset.sup_le fun T hT => by
    rw [mem_supp_iff, mono_coeff] at hT
    by_cases h : T = M
    · subst h; exact le_rfl
    · simp [h] at hT

private lemma deg_add_le (p q : BoolMLPoly F N) : (p + q).deg ≤ max p.deg q.deg :=
  Finset.sup_le fun M hM => by
    rw [mem_supp_iff, add_coeff] at hM
    by_cases hp : p.coeff M = 0
    · exact le_trans (Finset.le_sup (mem_supp_iff.mpr fun h => hM (by simp [hp, h]))) (le_max_right _ _)
    · exact le_trans (Finset.le_sup (mem_supp_iff.mpr hp)) (le_max_left _ _)

private lemma deg_smul_le (r : F) (p : BoolMLPoly F N) : (r • p).deg ≤ p.deg :=
  Finset.sup_le fun M hM => by rw [mem_supp_iff, smul_coeff] at hM
                               exact Finset.le_sup (mem_supp_iff.mpr fun h => hM (by simp [h]))

private lemma deg_mul_le (p q : BoolMLPoly F N) : (p * q).deg ≤ p.deg + q.deg :=
  Finset.sup_le fun M hM => by
    rw [mem_supp_iff, mul_coeff] at hM
    have hex : ∃ S T : Finset (Fin N), S ∪ T = M ∧ p.coeff S ≠ 0 ∧ q.coeff T ≠ 0 := by
      by_contra hno; push Not at hno; apply hM
      refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun T _ => ?_
      split_ifs with heq
      · by_cases hp0 : p.coeff S = 0 <;> simp [hp0, (hno S T heq)]
      · rfl
    obtain ⟨S, T, rfl, hpS, hqT⟩ := hex
    exact le_trans (Finset.card_union_le S T)
      (Nat.add_le_add (Finset.le_sup (mem_supp_iff.mpr hpS)) (Finset.le_sup (mem_supp_iff.mpr hqT)))

end AlgebraInsts
end BoolMLPoly

private theorem prod_union_eq_mul_of_sq {A : Type} [CommRing A] {N : Nat}
    (f : Fin N → A) (hf : ∀ e, f e * f e = f e) (S T : Finset (Fin N)) :
    (∏ e ∈ S, f e) * (∏ e ∈ T, f e) = ∏ e ∈ S ∪ T, f e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
      rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
      by_cases haST : a ∈ S' ∪ T
      · rw [Finset.insert_eq_of_mem haST, ← Finset.mul_prod_erase (S' ∪ T) f haST, ← mul_assoc, hf a]
      · rw [Finset.prod_insert haST]

private noncomputable def boolMLAlgHom {F A : Type} [CommRing F] [CommRing A] [Algebra F A]
    {N : Nat} (f : Fin N → A) (hf : ∀ e, f e * f e = f e) : BoolMLPoly F N →ₐ[F] A where
  toFun p := ∑ M ∈ p.supp, p.coeff M • ∏ e ∈ M, f e
  map_one' := by
    have hall : (∑ M ∈ (1 : BoolMLPoly F N).supp, (1 : BoolMLPoly F N).coeff M • ∏ e ∈ M, f e) =
        ∑ M : Finset (Fin N), (1 : BoolMLPoly F N).coeff M • ∏ e ∈ M, f e :=
      Finset.sum_subset (Finset.subset_univ _) fun M _ hM => by
        rw [BoolMLPoly.mem_supp_iff, not_not] at hM; rw [hM, zero_smul]
    rw [hall, Finset.sum_eq_single ∅]
    · simp
    · intro M _ hne; simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  map_mul' p q := by
    have hall : ∀ r : BoolMLPoly F N,
        (∑ M ∈ r.supp, r.coeff M • ∏ e ∈ M, f e) = ∑ M : Finset (Fin N), r.coeff M • ∏ e ∈ M, f e :=
      fun r => Finset.sum_subset (Finset.subset_univ _) fun M _ hM => by
        rw [BoolMLPoly.mem_supp_iff, not_not] at hM; rw [hM, zero_smul]
    rw [hall (p * q), hall p, hall q, Finset.sum_mul]
    have h1 : ∀ M : Finset (Fin N), ((p * q).coeff M) • (∏ e ∈ M, f e) =
        ∑ S : Finset (Fin N), ∑ T : Finset (Fin N),
          if S ∪ T = M then (p.coeff S * q.coeff T) • ∏ e ∈ S ∪ T, f e else 0 := fun M => by
      rw [BoolMLPoly.mul_coeff, Finset.sum_smul]; refine Finset.sum_congr rfl fun S _ => by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun T _ => by
          by_cases h : S ∪ T = M
          · subst h; simp
          · simp [h]
    calc ∑ M, (p * q).coeff M • ∏ e ∈ M, f e
        = ∑ M, ∑ S, ∑ T, if S ∪ T = M then (p.coeff S * q.coeff T) • ∏ e ∈ S ∪ T, f e else 0 :=
          Finset.sum_congr rfl fun M _ => h1 M
      _ = ∑ S, ∑ T, ∑ M, if S ∪ T = M then (p.coeff S * q.coeff T) • ∏ e ∈ S ∪ T, f e else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ = ∑ S, ∑ T, (p.coeff S * q.coeff T) • ∏ e ∈ S ∪ T, f e :=
          Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ∑ S, (p.coeff S • ∏ e ∈ S, f e) * ∑ T, q.coeff T • ∏ e ∈ T, f e :=
          Finset.sum_congr rfl fun S _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by
              rw [smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, prod_union_eq_mul_of_sq f hf S T]
  map_zero' := by simp
  map_add' p q := by
    have hall : ∀ r : BoolMLPoly F N,
        (∑ M ∈ r.supp, r.coeff M • ∏ e ∈ M, f e) = ∑ M : Finset (Fin N), r.coeff M • ∏ e ∈ M, f e :=
      fun r => Finset.sum_subset (Finset.subset_univ _) fun M _ hM => by
        rw [BoolMLPoly.mem_supp_iff, not_not] at hM; rw [hM, zero_smul]
    rw [hall (p + q), hall p, hall q, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun M _ => by simp [add_smul]
  commutes' r := by
    rw [BoolMLPoly.algebraMap_eq_C]
    have hall : (∑ M ∈ (BoolMLPoly.C r : BoolMLPoly F N).supp,
          (BoolMLPoly.C r : BoolMLPoly F N).coeff M • ∏ e ∈ M, f e) =
        ∑ M : Finset (Fin N), (BoolMLPoly.C r : BoolMLPoly F N).coeff M • ∏ e ∈ M, f e :=
      Finset.sum_subset (Finset.subset_univ _) fun M _ hM => by
        rw [BoolMLPoly.mem_supp_iff, not_not] at hM; rw [hM, zero_smul]
    rw [hall, Finset.sum_eq_single ∅]
    · simp [Algebra.algebraMap_eq_smul_one]
    · intro M _ hne; simp [hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn

private lemma boolMLAlgHom_var {F A : Type} [CommRing F] [CommRing A] [Algebra F A] {N : Nat}
    (f : Fin N → A) (hf : ∀ e, f e * f e = f e) (e : Fin N) :
    boolMLAlgHom (F := F) f hf (BoolMLPoly.var e) = f e := by
  dsimp only [boolMLAlgHom, AlgHom.coe_mk, RingHom.coe_mk]
  have hall : (∑ M ∈ (BoolMLPoly.var e : BoolMLPoly F N).supp,
        (BoolMLPoly.var e : BoolMLPoly F N).coeff M • ∏ x ∈ M, f x) =
      ∑ M : Finset (Fin N), (BoolMLPoly.var e : BoolMLPoly F N).coeff M • ∏ x ∈ M, f x :=
    Finset.sum_subset (Finset.subset_univ _) fun M _ hM => by
      rw [BoolMLPoly.mem_supp_iff, not_not] at hM; rw [hM, zero_smul]
  change (∑ M ∈ (BoolMLPoly.var e : BoolMLPoly F N).supp, _) = f e
  rw [hall, Finset.sum_eq_single {e}]
  · simp [BoolMLPoly.var]
  · intro M _ hne; simp [BoolMLPoly.var, hne]
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Canonical `F`-algebra quotient homomorphism `MvPolynomial (Fin N) F →ₐ[F] BoolMLPoly F N`
mapping `X e ↦ var e` and killing `X e^2 - X e`. -/
noncomputable def mvToBoolML (F : Type) [CommRing F] (N : Nat) :
    MvPolynomial (Fin N) F →ₐ[F] BoolMLPoly F N :=
  MvPolynomial.aeval BoolMLPoly.var

@[simp] private theorem mvToBoolML_X (F : Type) [CommRing F] {N : Nat} (e : Fin N) :
    mvToBoolML F N (MvPolynomial.X e) = BoolMLPoly.var e := MvPolynomial.aeval_X _ e

private theorem mvToBoolML_C (F : Type) [CommRing F] {N : Nat} (r : F) :
    mvToBoolML F N (MvPolynomial.C r) = BoolMLPoly.C r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, BoolMLPoly.algebraMap_eq_C]

private theorem mvToBoolML_boolAx (F : Type) [CommRing F] {N : Nat} (e : Fin N) :
    mvToBoolML F N (MvPolynomial.X e ^ 2 - MvPolynomial.X e) = 0 := by
  simp [pow_two, BoolMLPoly.var_sq]

private theorem boolML_var_pow_succ {F : Type} [CommRing F] {N : Nat} (e : Fin N) :
    ∀ k : Nat, (BoolMLPoly.var e : BoolMLPoly F N) ^ (k + 1) = BoolMLPoly.var e
  | 0 => pow_one _
  | k + 1 => by rw [pow_succ, boolML_var_pow_succ e k, BoolMLPoly.var_sq]

private theorem deg_mvToBoolML_le {F : Type} [CommRing F] {N : Nat}
    (p : MvPolynomial (Fin N) F) : (mvToBoolML F N p).deg ≤ polyDeg p := by
  suffices h : ∀ T : Finset (Fin N →₀ Nat), (∀ μ ∈ T, μ ∈ p.support) →
      (mvToBoolML F N (∑ μ ∈ T, MvPolynomial.monomial μ (p.coeff μ))).deg ≤ polyDeg p by
    nth_rw 1 [MvPolynomial.as_sum p]; exact h p.support fun _ hμ => hμ
  intro T hT; induction T using Finset.induction_on with
  | empty => simp [BoolMLPoly.deg]
  | @insert μ S hμ ih =>
      rw [Finset.sum_insert hμ, map_add]
      refine le_trans (BoolMLPoly.deg_add_le _ _) (max_le ?_ (ih fun ν hν => hT ν (Finset.mem_insert_of_mem hν)))
      have hm : MvPolynomial.monomial μ (p.coeff μ) =
          MvPolynomial.C (p.coeff μ) * ∏ e ∈ μ.support, (MvPolynomial.X e : MvPolynomial (Fin N) F) ^ μ e := by
        rw [MvPolynomial.monomial_eq]; rfl
      rw [hm, map_mul, mvToBoolML_C, map_prod, show BoolMLPoly.C (p.coeff μ) = p.coeff μ • (1 : BoolMLPoly F N) by
        ext M; simp, smul_mul_assoc, one_mul]
      refine le_trans (BoolMLPoly.deg_smul_le _ _) ?_
      have hpos : ∀ T' : Finset (Fin N), (∀ e ∈ T', μ e ≠ 0) →
          (∏ e ∈ T', mvToBoolML F N (MvPolynomial.X e ^ μ e)).deg ≤ ∑ e ∈ T', μ e := fun T' hT' => by
        induction T' using Finset.induction_on with
        | empty => simp [BoolMLPoly.deg]
        | @insert e S' he ih' =>
            rw [Finset.prod_insert he, Finset.sum_insert he, map_pow, mvToBoolML_X]
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hT' e (Finset.mem_insert_self e S'))
            rw [hk, Nat.succ_eq_add_one, boolML_var_pow_succ]
            exact le_trans (BoolMLPoly.deg_mul_le _ _) (Nat.add_le_add
              (le_trans (BoolMLPoly.deg_mono_le {e}) (by simp)) (ih' fun x hx => hT' x (Finset.mem_insert_of_mem hx)))
      exact le_trans (hpos μ.support fun e he => Finsupp.mem_support_iff.mp he)
        (Finset.le_sup (f := fun ν : Fin N →₀ Nat => ν.sum fun _ v => v) (hT μ (Finset.mem_insert_self μ S)))

private theorem mvToBoolML_clausePoly_pos (F : Type) [CommRing F] {N : Nat} (es : List (Fin N)) :
    mvToBoolML F N (clausePoly F (es.map fun e => ⟨e, true⟩)) =
      (es.map fun e => (1 : BoolMLPoly F N) - BoolMLPoly.var e).prod := by
  dsimp only [clausePoly]; rw [map_list_prod]; congr 1
  simp only [List.map_map]; exact List.map_congr_left fun e _ => by simp [litPoly]

private theorem mvToBoolML_clausePoly_negPair (F : Type) [CommRing F] {N : Nat} (e₁ e₂ : Fin N) :
    mvToBoolML F N (clausePoly F [⟨e₁, false⟩, ⟨e₂, false⟩]) = BoolMLPoly.var e₁ * BoolMLPoly.var e₂ := by
  simp [clausePoly, litPoly]

private def degLexKey {N : Nat} (M : Finset (Fin N)) : Nat :=
  M.card * 2 ^ N + ∑ e ∈ M, 2 ^ e.val

private theorem sum_two_pow_lt_two_pow : ∀ (S : Finset Nat) (K : Nat),
    (∀ x ∈ S, x < K) → ∑ x ∈ S, 2 ^ x < 2 ^ K
  | S, 0, hK => by
      have h0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Nat.not_lt_zero x (hK x hx)
      subst h0; simp
  | S, k + 1, hK => by
      by_cases hk : k ∈ S
      · rw [← Finset.add_sum_erase S (fun x => 2 ^ x) hk, Nat.pow_succ, Nat.mul_two]
        have hlt := sum_two_pow_lt_two_pow (S.erase k) k fun x hx => by
          have hm := Finset.mem_erase.mp hx; have := hK x hm.2; omega
        omega
      · have hlt := sum_two_pow_lt_two_pow S k fun x hx => by
          have := hK x hx; have hne : x ≠ k := fun h => hk (h ▸ hx); omega
        rw [Nat.pow_succ, Nat.mul_two]; have : (0 : Nat) < 2 ^ k := Nat.one_le_two_pow; omega

private theorem sum_two_pow_lt_of_max_diff {A B : Finset Nat} {m : Nat}
    (hmB : m ∈ B) (hmA : m ∉ A) (hhi : ∀ k, m < k → (k ∈ A ↔ k ∈ B)) :
    ∑ x ∈ A, 2 ^ x < ∑ x ∈ B, 2 ^ x := by
  have hA : A = A.filter (· < m) ∪ A.filter (m < ·) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hx; rcases lt_trichotomy x m with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact absurd hx hmA
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB : B = (B.filter (· < m) ∪ B.filter (m < ·)) ∪ {m} := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]; constructor
    · intro hx; rcases lt_trichotomy x m with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx, hlt⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hx, hgt⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | rfl) <;> assumption
  have hdA : Disjoint (A.filter (· < m)) (A.filter (m < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => Nat.lt_asymm h1 h2
  have hdB1 : Disjoint (B.filter (· < m)) (B.filter (m < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => Nat.lt_asymm h1 h2
  have hdB2 : Disjoint (B.filter (· < m) ∪ B.filter (m < ·)) {m} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]; omega
  have hfilt : A.filter (m < ·) = B.filter (m < ·) := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(hhi x h.2).mp h.1, h.2⟩, fun h => ⟨(hhi x h.2).mpr h.1, h.2⟩⟩
  have hlt := sum_two_pow_lt_two_pow (A.filter (· < m)) m fun x hx => (Finset.mem_filter.mp hx).2
  rw [hA, Finset.sum_union hdA, hfilt]; nth_rw 2 [hB]
  rw [Finset.sum_union hdB2, Finset.sum_union hdB1, Finset.sum_singleton]; omega

private theorem sum_fin_two_pow_lt {N : Nat} (M : Finset (Fin N)) : ∑ e ∈ M, 2 ^ e.val < 2 ^ N := by
  rw [← Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  exact sum_two_pow_lt_two_pow _ N fun x hx => by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx; exact e.isLt

private theorem degLexKey_injective {N : Nat} : Function.Injective (@degLexKey N) := by
  intro M₁ M₂ h; dsimp only [degLexKey] at h
  have hcard_lt : ∀ {A B : Finset (Fin N)},
      A.card * 2 ^ N + ∑ e ∈ A, 2 ^ e.val = B.card * 2 ^ N + ∑ e ∈ B, 2 ^ e.val → A.card ≤ B.card := by
    intro A B heq; by_contra hgt; push Not at hgt
    have hm : (B.card + 1) * 2 ^ N ≤ A.card * 2 ^ N := Nat.mul_le_mul_right _ hgt
    have hlt2 := Nat.add_lt_add_left (sum_fin_two_pow_lt B) (B.card * 2 ^ N)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hcard : M₁.card = M₂.card := Nat.le_antisymm (hcard_lt h) (hcard_lt h.symm)
  have hsum : ∑ x ∈ M₁.image Fin.val, 2 ^ x = ∑ x ∈ M₂.image Fin.val, 2 ^ x := by
    have ha : ∑ e ∈ M₁, 2 ^ e.val = ∑ x ∈ M₁.image Fin.val, 2 ^ x :=
      (Finset.sum_image fun _ _ _ _ he => Fin.ext he).symm
    have hb : ∑ e ∈ M₂, 2 ^ e.val = ∑ x ∈ M₂.image Fin.val, 2 ^ x :=
      (Finset.sum_image fun _ _ _ _ he => Fin.ext he).symm
    rw [hcard] at h; exact ha.symm.trans ((Nat.add_left_cancel h).trans hb)
  by_contra hne
  have hsdf : (symmDiff (M₁.image Fin.val) (M₂.image Fin.val)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; apply hne
    have him := symmDiff_eq_bot.mp (he.trans Finset.bot_eq_empty.symm)
    ext e; have this := Finset.ext_iff.mp him e.val; simp only [Finset.mem_image] at this
    constructor <;> intro hm
    · obtain ⟨e', he', heq⟩ := this.mp ⟨e, hm, rfl⟩; exact Fin.ext heq ▸ he'
    · obtain ⟨e', he', heq⟩ := this.mpr ⟨e, hm, rfl⟩; exact Fin.ext heq ▸ he'
  let m := (symmDiff (M₁.image Fin.val) (M₂.image Fin.val)).max' hsdf
  have hhi : ∀ k, m < k → (k ∈ M₁.image Fin.val ↔ k ∈ M₂.image Fin.val) := fun k hk => by
    by_contra hiff
    exact absurd hk (Nat.not_lt_of_ge (Finset.le_max' _ k (by simp only [Finset.mem_symmDiff]; tauto)))
  rcases Finset.mem_symmDiff.mp (Finset.max'_mem _ hsdf) with ⟨h1', h2'⟩ | ⟨h2', h1'⟩
  · exact Nat.ne_of_lt (sum_two_pow_lt_of_max_diff h1' h2' fun k hk => (hhi k hk).symm) hsum.symm
  · exact Nat.ne_of_lt (sum_two_pow_lt_of_max_diff h2' h1' hhi) hsum

private theorem degLexKey_lt_of_ssubset {N : Nat} {A B : Finset (Fin N)} (hAB : A ⊂ B) :
    degLexKey A < degLexKey B := by
  have h1 := sum_fin_two_pow_lt A; dsimp only [degLexKey]
  have hmul : (A.card + 1) * 2 ^ N ≤ B.card * 2 ^ N := Nat.mul_le_mul_right _ (Finset.card_lt_card hAB)
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega

private noncomputable def rKey {F : Type} [CommRing F] {N : Nat} (p : BoolMLPoly F N) : Nat :=
  ∑ M ∈ p.supp, 2 ^ degLexKey M

private theorem rKey_eq_sum_keys {F : Type} [CommRing F] {N : Nat} (p : BoolMLPoly F N) :
    rKey p = ∑ k ∈ p.supp.image degLexKey, 2 ^ k :=
  (Finset.sum_image fun _ _ _ _ h => degLexKey_injective h).symm

private theorem rKey_pos_of_ne_zero {F : Type} [CommRing F] {N : Nat} {p : BoolMLPoly F N}
    (hp : p ≠ 0) : 1 ≤ rKey p := by
  have hne : p.supp.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => hp (by
    ext M; by_contra hc
    have hM : M ∈ p.supp := BoolMLPoly.mem_supp_iff.mpr (by simpa using hc)
    rw [h0] at hM; exact Finset.notMem_empty M hM)
  obtain ⟨M, hM⟩ := hne; rw [rKey_eq_sum_keys]
  exact le_trans Nat.one_le_two_pow (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem _ hM))

private theorem rKey_lt_of_max_diff {F : Type} [CommRing F] {N : Nat}
    {p q : BoolMLPoly F N} {M : Finset (Fin N)} (hMq : M ∈ q.supp) (hMp : M ∉ p.supp)
    (hhi : ∀ K, degLexKey M < degLexKey K → (K ∈ p.supp ↔ K ∈ q.supp)) : rKey p < rKey q := by
  rw [rKey_eq_sum_keys, rKey_eq_sum_keys]
  refine sum_two_pow_lt_of_max_diff (Finset.mem_image_of_mem _ hMq) ?_ fun k hk => ?_
  · intro hm; obtain ⟨K, hK, heq⟩ := Finset.mem_image.mp hm; exact hMp (degLexKey_injective heq ▸ hK)
  · simp only [Finset.mem_image]
    exact ⟨fun ⟨K, hKp, heq⟩ => ⟨K, (hhi K (heq ▸ hk)).mp hKp, heq⟩,
      fun ⟨K, hKq, heq⟩ => ⟨K, (hhi K (heq ▸ hk)).mpr hKq, heq⟩⟩

private theorem rKey_lt_of_monomial_map {F : Type} [Field F] {N : Nat}
    (q : BoolMLPoly F N) (P : Finset (Fin N) → Prop) (f : Finset (Fin N) → BoolMLPoly F N)
    (hp_fix : ∀ M, P M → f M = BoolMLPoly.mono M)
    (hp_drop : ∀ M, ¬ P M → f M = 0 ∨ ∃ M', P M' ∧ f M = BoolMLPoly.mono M' ∧ degLexKey M' < degLexKey M)
    (hnot_all : ∃ M ∈ q.supp, ¬ P M) :
    rKey (∑ M ∈ q.supp, q.coeff M • f M) < rKey q := by
  let p' := ∑ M ∈ q.supp, q.coeff M • f M; let bad := q.supp.filter fun M => ¬ P M
  have hbad_ne : bad.Nonempty := let ⟨M, hMq, hnP⟩ := hnot_all; ⟨M, Finset.mem_filter.mpr ⟨hMq, hnP⟩⟩
  obtain ⟨M₀, hM₀, hM₀_max⟩ := Finset.exists_max_image bad degLexKey hbad_ne
  have hM₀_q := (Finset.mem_filter.mp hM₀).1; have hM₀_nP := (Finset.mem_filter.mp hM₀).2
  have hp'_coeff : ∀ K, p'.coeff K = ∑ M ∈ q.supp, q.coeff M * (f M).coeff K := fun K => by
    dsimp only [p']; rw [BoolMLPoly.coeff_sum_finset]; simp [BoolMLPoly.smul_coeff]
  have hp'_P : ∀ K ∈ p'.supp, P K := fun K hK => by
    rw [BoolMLPoly.mem_supp_iff, hp'_coeff] at hK; by_contra hnPK; apply hK
    refine Finset.sum_eq_zero fun M _ => ?_
    by_cases hPM : P M
    · rw [hp_fix M hPM, BoolMLPoly.mono_coeff]; simp [show K ≠ M from fun h => hnPK (h ▸ hPM)]
    · rcases hp_drop M hPM with hf0 | ⟨M', hPM', hfM, _⟩
      · simp [hf0]
      · rw [hfM, BoolMLPoly.mono_coeff]; simp [show K ≠ M' from fun h => hnPK (h ▸ hPM')]
  refine rKey_lt_of_max_diff hM₀_q (fun hm => hM₀_nP (hp'_P M₀ hm)) fun K hK => ?_
  have hc_eq : P K → p'.coeff K = q.coeff K := fun hPK => by
    rw [hp'_coeff]
    have hterm : ∀ M ∈ q.supp, q.coeff M * (f M).coeff K = if M = K then q.coeff K else 0 := fun M hMq => by
      by_cases hPM : P M
      · rw [hp_fix M hPM, BoolMLPoly.mono_coeff]
        by_cases hMK : M = K
        · subst hMK; simp
        · simp [hMK, Ne.symm hMK]
      · have hMle := hM₀_max M (Finset.mem_filter.mpr ⟨hMq, hPM⟩)
        have hne : M ≠ K := fun h => Nat.not_lt_of_ge hMle (h ▸ hK)
        simp only [hne, ↓reduceIte]
        rcases hp_drop M hPM with hf0 | ⟨M', _, hfM, hlt⟩
        · simp [hf0]
        · rw [hfM, BoolMLPoly.mono_coeff]
          simp [show K ≠ M' from fun h => Nat.not_lt_of_ge hMle (lt_trans hK (h ▸ hlt))]
    rw [Finset.sum_congr rfl hterm]
    by_cases hKq : K ∈ q.supp
    · simp [hKq]
    · simp only [Finset.sum_ite_eq', hKq, ↓reduceIte]; rw [BoolMLPoly.mem_supp_iff, not_not] at hKq; exact hKq.symm
  have hPK_of_q : K ∈ q.supp → P K := fun hKq => by
    by_contra hnPK; exact absurd hK (Nat.not_lt_of_ge (hM₀_max K (Finset.mem_filter.mpr ⟨hKq, hnPK⟩)))
  exact ⟨fun hKp => BoolMLPoly.mem_supp_iff.mpr (by rw [← hc_eq (hp'_P K hKp)]; exact BoolMLPoly.mem_supp_iff.mp hKp),
    fun hKq => BoolMLPoly.mem_supp_iff.mpr (by rw [hc_eq (hPK_of_q hKq)]; exact BoolMLPoly.mem_supp_iff.mp hKq)⟩

private noncomputable def remIdeal {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) (p : BoolMLPoly F N) : BoolMLPoly F N :=
  Classical.choose (Nat.find_spec (⟨rKey p, p, by simp, rfl⟩ :
    ∃ k : Nat, ∃ q : BoolMLPoly F N, q - p ∈ I ∧ rKey q = k))

private theorem remIdeal_spec {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) (p : BoolMLPoly F N) :
    remIdeal I p - p ∈ I ∧ ∀ q, q - p ∈ I → rKey (remIdeal I p) ≤ rKey q := by
  let ex : ∃ k : Nat, ∃ q : BoolMLPoly F N, q - p ∈ I ∧ rKey q = k := ⟨rKey p, p, by simp, rfl⟩
  have h1 := Classical.choose_spec (Nat.find_spec ex)
  exact ⟨h1.1, fun q hq => by
    change rKey (Classical.choose (Nat.find_spec ex)) ≤ rKey q; rw [h1.2]; exact Nat.find_min' ex ⟨q, hq, rfl⟩⟩

private theorem isMin_rKey_iff_not_lm {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) {p q : BoolMLPoly F N} (hq : q - p ∈ I) :
    (∀ q', q' - p ∈ I → rKey q ≤ rKey q') ↔
      ∀ h ∈ I, h ≠ 0 → ∀ M ∈ h.supp, (∀ K ∈ h.supp, degLexKey K ≤ degLexKey M) → M ∉ q.supp := by
  constructor
  · intro hmin h hh _ M hMh hMmax hMq
    rw [BoolMLPoly.mem_supp_iff] at hMh hMq
    let q' := q - (q.coeff M / h.coeff M) • h
    have hq'p : q' - p ∈ I := by
      rw [show q' - p = (q - p) - BoolMLPoly.C (q.coeff M / h.coeff M) * h by
        dsimp only [q']; rw [← BoolMLPoly.algebraMap_eq_C, Algebra.smul_def]; ring]
      exact I.sub_mem hq (I.mul_mem_left _ hh)
    have hMq' : M ∉ q'.supp := by
      rw [BoolMLPoly.mem_supp_iff, not_not]; dsimp only [q']
      rw [BoolMLPoly.sub_coeff, BoolMLPoly.smul_coeff, div_mul_cancel₀ _ hMh, sub_self]
    have hlt := rKey_lt_of_max_diff (BoolMLPoly.mem_supp_iff.mpr hMq) hMq' fun K hK => by
      have hK0 : h.coeff K = 0 := by
        by_contra hc; exact Nat.not_lt_of_ge (hMmax K (BoolMLPoly.mem_supp_iff.mpr hc)) hK
      simp [BoolMLPoly.mem_supp_iff, q', hK0]
    exact absurd hlt (Nat.not_lt_of_ge (hmin q' hq'p))
  · intro hnot q' hq'p; by_contra hgt; push Not at hgt
    have hne : q - q' ≠ 0 := fun h0 => Nat.lt_irrefl _ (sub_eq_zero.mp h0 ▸ hgt)
    let h := q - q'; have hhI : h ∈ I := by rw [show h = (q - p) - (q' - p) by ring]; exact I.sub_mem hq hq'p
    have hsne : h.supp.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => hne (by
      ext K; by_contra hc; have hK : K ∈ h.supp := BoolMLPoly.mem_supp_iff.mpr hc
      rw [h0] at hK; exact Finset.notMem_empty K hK)
    obtain ⟨M, hMh, hMmax⟩ := Finset.exists_max_image h.supp degLexKey hsne
    have hMnq := hnot h hhI hne M hMh hMmax
    have hMq' : M ∈ q'.supp := by
      rw [BoolMLPoly.mem_supp_iff] at hMh ⊢
      have hq0 : q.coeff M = 0 := by by_contra hc; exact hMnq (BoolMLPoly.mem_supp_iff.mpr hc)
      dsimp only [h] at hMh; rwa [BoolMLPoly.sub_coeff, hq0, zero_sub, neg_ne_zero] at hMh
    have hlt := rKey_lt_of_max_diff hMq' hMnq fun K hK => by
      have hK0 : h.coeff K = 0 := by
        by_contra hc; exact Nat.not_lt_of_ge (hMmax K (by rwa [BoolMLPoly.mem_supp_iff])) hK
      simp only [BoolMLPoly.mem_supp_iff, ne_eq]
      rw [show q.coeff K = q'.coeff K from sub_eq_zero.mp (by simpa [h] using hK0)]
    exact absurd (lt_trans hgt hlt) (Nat.lt_irrefl _)

private theorem remIdeal_unique {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) {p q : BoolMLPoly F N}
    (hq : q - p ∈ I) (hmin : ∀ q', q' - p ∈ I → rKey q ≤ rKey q') : q = remIdeal I p := by
  have hr := remIdeal_spec I p; by_contra hne
  let h := q - remIdeal I p; have hhz : h ≠ 0 := fun h0 => hne (sub_eq_zero.mp h0)
  have hhI : h ∈ I := by rw [show h = (q - p) - (remIdeal I p - p) by ring]; exact I.sub_mem hq hr.1
  have hsne : h.supp.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => hhz (by
    ext K; by_contra hc; have hK : K ∈ h.supp := BoolMLPoly.mem_supp_iff.mpr hc
    rw [h0] at hK; exact Finset.notMem_empty K hK)
  obtain ⟨M, hMh, hMmax⟩ := Finset.exists_max_image h.supp degLexKey hsne
  have h1 := (isMin_rKey_iff_not_lm I hq).mp hmin h hhI hhz M hMh hMmax
  have h2 := (isMin_rKey_iff_not_lm I hr.1).mp hr.2 h hhI hhz M hMh hMmax
  have hq0 : q.coeff M = 0 := by by_contra hc; exact h1 (BoolMLPoly.mem_supp_iff.mpr hc)
  have hr0 : (remIdeal I p).coeff M = 0 := by by_contra hc; exact h2 (BoolMLPoly.mem_supp_iff.mpr hc)
  rw [BoolMLPoly.mem_supp_iff] at hMh; dsimp only [h] at hMh; rw [BoolMLPoly.sub_coeff, hq0, hr0, sub_zero] at hMh
  exact hMh rfl

private theorem remIdeal_add {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) (p₁ p₂ : BoolMLPoly F N) :
    remIdeal I (p₁ + p₂) = remIdeal I p₁ + remIdeal I p₂ := by
  have h₁ := remIdeal_spec I p₁; have h₂ := remIdeal_spec I p₂
  have hsub : (remIdeal I p₁ + remIdeal I p₂) - (p₁ + p₂) ∈ I := by
    rw [show (remIdeal I p₁ + remIdeal I p₂) - (p₁ + p₂) = (remIdeal I p₁ - p₁) + (remIdeal I p₂ - p₂) by ring]
    exact I.add_mem h₁.1 h₂.1
  symm; apply remIdeal_unique I hsub
  rw [isMin_rKey_iff_not_lm I hsub]; intro h hhI hnz M hMh hMmax hm
  have hm1 := (isMin_rKey_iff_not_lm I h₁.1).mp h₁.2 h hhI hnz M hMh hMmax
  have hm2 := (isMin_rKey_iff_not_lm I h₂.1).mp h₂.2 h hhI hnz M hMh hMmax
  rw [BoolMLPoly.mem_supp_iff, BoolMLPoly.add_coeff] at hm
  have hc1 : (remIdeal I p₁).coeff M = 0 := by by_contra hc; exact hm1 (BoolMLPoly.mem_supp_iff.mpr hc)
  have hc2 : (remIdeal I p₂).coeff M = 0 := by by_contra hc; exact hm2 (BoolMLPoly.mem_supp_iff.mpr hc)
  rw [hc1, hc2, add_zero] at hm; exact hm rfl

private theorem remIdeal_smul {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) (c : F) (p : BoolMLPoly F N) :
    remIdeal I (c • p) = c • remIdeal I p := by
  have h₁ := remIdeal_spec I p
  have hsub : c • remIdeal I p - c • p ∈ I := by
    rw [← smul_sub, Algebra.smul_def]; exact I.mul_mem_left _ h₁.1
  symm; apply remIdeal_unique I hsub
  rw [isMin_rKey_iff_not_lm I hsub]; intro h hhI hnz M hMh hMmax hm
  have hm1 := (isMin_rKey_iff_not_lm I h₁.1).mp h₁.2 h hhI hnz M hMh hMmax
  rw [BoolMLPoly.mem_supp_iff, BoolMLPoly.smul_coeff] at hm
  have hc1 : (remIdeal I p).coeff M = 0 := by by_contra hc; exact hm1 (BoolMLPoly.mem_supp_iff.mpr hc)
  rw [hc1, mul_zero] at hm; exact hm rfl

private theorem remIdeal_eq_of_sub_mem {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) {p₁ p₂ : BoolMLPoly F N} (h : p₁ - p₂ ∈ I) :
    remIdeal I p₁ = remIdeal I p₂ := by
  have hr₁ := remIdeal_spec I p₁
  have hsub : remIdeal I p₁ - p₂ ∈ I := by
    rw [show remIdeal I p₁ - p₂ = (remIdeal I p₁ - p₁) + (p₁ - p₂) by ring]; exact I.add_mem hr₁.1 h
  exact remIdeal_unique I hsub fun q hq =>
    hr₁.2 q (by rw [show q - p₁ = (q - p₂) - (p₁ - p₂) by ring]; exact I.sub_mem hq h)

private theorem remIdeal_mem_eq_zero {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) {p : BoolMLPoly F N} (hp : p ∈ I) : remIdeal I p = 0 := by
  symm; exact remIdeal_unique I (by rw [zero_sub]; exact I.neg_mem hp) fun _ _ => by
    have h0 : (0 : BoolMLPoly F N).supp = ∅ := by ext M; simp
    simp [rKey, h0]

private theorem remIdeal_one {F : Type} [Field F] {N : Nat}
    {I : Ideal (BoolMLPoly F N)} (h1 : (1 : BoolMLPoly F N) ∉ I) :
    remIdeal I 1 = 1 := by
  symm; refine remIdeal_unique I (by simp) fun q hq => ?_
  have hqz : q ≠ 0 := fun h0 => h1 (by rw [h0, zero_sub] at hq; simpa using I.neg_mem hq)
  have hs1 : (1 : BoolMLPoly F N).supp = {∅} := by ext M; simp [BoolMLPoly.mem_supp_iff]
  have hr1 : rKey (1 : BoolMLPoly F N) = 1 := by rw [rKey, hs1, Finset.sum_singleton]; simp [degLexKey]
  rw [hr1]; exact rKey_pos_of_ne_zero hqz

private theorem deg_remIdeal_le {F : Type} [Field F] {N : Nat}
    (I : Ideal (BoolMLPoly F N)) (p : BoolMLPoly F N) : (remIdeal I p).deg ≤ p.deg := by
  have hmin := (remIdeal_spec I p).2 p (by simp)
  apply Finset.sup_le; intro M hM; by_contra hgt; push Not at hgt
  have hlt : ∀ k ∈ p.supp.image degLexKey, k < degLexKey M := fun k hk => by
    obtain ⟨M', hM', rfl⟩ := Finset.mem_image.mp hk
    have hM'd : M'.card ≤ p.deg := Finset.le_sup hM'
    have h1 := sum_fin_two_pow_lt M'; dsimp only [degLexKey]
    have hmul : (M'.card + 1) * 2 ^ N ≤ M.card * 2 ^ N := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hrp := sum_two_pow_lt_two_pow (p.supp.image degLexKey) (degLexKey M) hlt
  rw [← rKey_eq_sum_keys] at hrp
  have hrq : 2 ^ degLexKey M ≤ rKey (remIdeal I p) := by
    rw [rKey_eq_sum_keys]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem _ hM)
  exact absurd (lt_of_lt_of_le hrp hrq) (Nat.not_lt_of_ge hmin)

/-! ### Part 2C: Graph Ideal `I_G(C)`, Closed-Set Remainder Invariance, & `mn15_thm_3_8` / `mn15_thm_4_9` -/

section Part2CReduction
open BoolMLPoly

private noncomputable def edgesOf {L R : Nat} (G : BipartitePHPGraph L R)
    (C : Finset (Fin L)) : Finset (Fin G.numEdges) :=
  Finset.univ.filter fun e => G.src e ∈ C

private noncomputable def totAx (F : Type) [CommRing F] {L R : Nat}
    (G : BipartitePHPGraph L R) (i : Fin L) : BoolMLPoly F G.numEdges :=
  (1 : BoolMLPoly F G.numEdges) - ∑ e ∈ (G.pigeonEdges i).toFinset, var e

private noncomputable def graphIdealGens (F : Type) [CommRing F] {L R : Nat}
    (G : BipartitePHPGraph L R) (C : Finset (Fin L)) : Set (BoolMLPoly F G.numEdges) :=
  {p | (∃ i ∈ C, p = totAx F G i) ∨
       (∃ e₁ e₂ : Fin G.numEdges, G.src e₁ ∈ C ∧ G.src e₂ ∈ C ∧ e₁ ≠ e₂ ∧
         (G.src e₁ = G.src e₂ ∨ G.dst e₁ = G.dst e₂) ∧ p = var e₁ * var e₂)}

private noncomputable def graphIdeal (F : Type) [CommRing F] {L R : Nat}
    (G : BipartitePHPGraph L R) (C : Finset (Fin L)) : Ideal (BoolMLPoly F G.numEdges) :=
  Ideal.span (graphIdealGens F G C)

private theorem graphIdeal_mono (F : Type) [CommRing F] {L R : Nat}
    (G : BipartitePHPGraph L R) {C₁ C₂ : Finset (Fin L)} (hsub : C₁ ⊆ C₂) :
    graphIdeal F G C₁ ≤ graphIdeal F G C₂ :=
  Ideal.span_mono fun _ hp => hp.elim (fun ⟨i, hi, h⟩ => Or.inl ⟨i, hsub hi, h⟩)
    fun ⟨e₁, e₂, h1, h2, hne, hor, h⟩ => Or.inr ⟨e₁, e₂, hsub h1, hsub h2, hne, hor, h⟩

private theorem choose_privEdges {L R : Nat} (G : BipartitePHPGraph L R)
    (U : Finset (Fin R)) (D : Finset (Fin L))
    (hpeel : ∀ D' ⊆ D, (1 : ℝ) * (D'.card : ℝ) ≤
      (((phpToBipartiteGraph G).boundary D' \ U).card : ℝ)) :
    ∃ (H : Fin L → Finset (Fin R)) (privEdge : ∀ i : Fin L, i ∈ D → Fin G.numEdges),
      (∀ i, i ∈ D → H i ⊆ phpToBipartiteGraph G i \ U) ∧
      (∀ i, i ∈ D → ∀ j, j ∈ D → i ≠ j → Disjoint (H i) (H j)) ∧
      (∀ i (hi : i ∈ D), G.src (privEdge i hi) = i ∧ G.dst (privEdge i hi) ∈ H i) := by
  obtain ⟨H, hHsub, hHcard, hHdisj⟩ := peeling_disjoint_private_holes (phpToBipartiteGraph G) U 1 D hpeel
  have hpriv : ∀ i : Fin L, i ∈ D → ∃ e : Fin G.numEdges, G.src e = i ∧ G.dst e ∈ H i := fun i hi => by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by exact_mod_cast (hHcard i hi : (1 : ℝ) ≤ _))
    obtain ⟨e, hs, hd⟩ := (mem_phpToBipartiteGraph_iff G i j).mp (Finset.mem_sdiff.mp (hHsub i hi hj)).1
    exact ⟨e, hs, hd ▸ hj⟩
  choose privEdge hsrc hH using hpriv
  exact ⟨H, privEdge, hHsub, hHdisj, fun i hi => ⟨hsrc i hi, hH i hi⟩⟩

private theorem totAx_supp_subset (F : Type) [CommRing F] {L R : Nat}
    (G : BipartitePHPGraph L R) {B : Finset (Fin L)} {i : Fin L} (hiB : i ∈ B) :
    ∀ M ∈ (totAx F G i).supp, M ⊆ edgesOf G B := fun M hM e he => by
  rw [mem_supp_iff] at hM; rw [edgesOf, Finset.mem_filter]
  by_cases hs : G.src e = i
  · exact ⟨Finset.mem_univ _, hs ▸ hiB⟩
  · exfalso; apply hM
    have h1c : (1 : BoolMLPoly F G.numEdges).coeff M = 0 := by
      have hne' : M ≠ ∅ := fun h0 => by rw [h0] at he; exact Finset.notMem_empty e he
      simp [hne']
    have hsc : (∑ e' ∈ (G.pigeonEdges i).toFinset, (var e' : BoolMLPoly F G.numEdges)).coeff M = 0 := by
      rw [coeff_sum_finset]; refine Finset.sum_eq_zero fun e' he' => ?_
      dsimp only [var]; rw [mono_coeff]; split_ifs with h0
      · rw [h0, Finset.mem_singleton] at he; subst he
        exact absurd ((G.mem_pigeonEdges_iff i e).mp (List.mem_toFinset.mp he')) hs
      · rfl
    rw [totAx, sub_coeff, h1c, hsc, sub_zero]

private theorem boolMLAlgHom_totAx_priv_zero {F A : Type} [Field F] [CommRing A] [Algebra F A]
    {L R : Nat} (G : BipartitePHPGraph L R) {D : Finset (Fin L)}
    (privEdge : ∀ i : Fin L, i ∈ D → Fin G.numEdges) (hsrc : ∀ i hi, G.src (privEdge i hi) = i)
    (f : Fin G.numEdges → A) (hf : ∀ e, f e * f e = f e)
    (hf1 : ∀ (i : Fin L) (hi : i ∈ D), f (privEdge i hi) = 1)
    (hf0 : ∀ (i : Fin L) (hi : i ∈ D) (e : Fin G.numEdges), G.src e = i → e ≠ privEdge i hi → f e = 0)
    {i : Fin L} (hiD : i ∈ D) :
    boolMLAlgHom (F := F) f hf (totAx F G i) = 0 := by
  dsimp only [totAx]; rw [map_sub, map_one, map_sum]
  have hmem : privEdge i hiD ∈ (G.pigeonEdges i).toFinset :=
    List.mem_toFinset.mpr ((G.mem_pigeonEdges_iff i _).mpr (hsrc i hiD))
  rw [Finset.sum_eq_single (privEdge i hiD)]
  · rw [boolMLAlgHom_var, hf1 i hiD, sub_self]
  · intro e he hne; rw [boolMLAlgHom_var]; rw [List.mem_toFinset, G.mem_pigeonEdges_iff] at he
    exact hf0 i hiD e he hne
  · intro hn; exact absurd hmem hn

private theorem boolMLAlgHom_fix {F : Type} [CommRing F] {N : Nat}
    (φ : BoolMLPoly F N →ₐ[F] BoolMLPoly F N) {f : Fin N → BoolMLPoly F N}
    (hvar : ∀ e, φ (var e) = f e) {S : Finset (Fin N)}
    {q : BoolMLPoly F N} (hf : ∀ M ∈ q.supp, M ⊆ S) (hfe : ∀ e ∈ S, f e = var e) :
    φ q = q := by
  conv_lhs => rw [as_sum_supp q, map_sum]
  conv_rhs => rw [as_sum_supp q]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [map_smul]; congr 1; rw [mono_eq_prod_var, map_prod]
  exact Finset.prod_congr rfl fun e he => by rw [hvar, hfe e (hf M hM he)]

private theorem one_notMem_graphIdeal_of_peeling {F : Type} [Field F] {L R : Nat}
    (G : BipartitePHPGraph L R) {B : Finset (Fin L)}
    (hpeel : ∀ B' ⊆ B, (B'.card : ℝ) ≤ (((phpToBipartiteGraph G).boundary B').card : ℝ)) :
    (1 : BoolMLPoly F G.numEdges) ∉ graphIdeal F G B := by
  obtain ⟨H, privEdge, _, hHdisj, hspec⟩ := choose_privEdges G ∅ B (fun D' hD' => by simpa using hpeel D' hD')
  have hp_eq : ∀ {x y : Fin L} (hx : x ∈ B) (hy : y ∈ B), x = y → privEdge x hx = privEdge y hy :=
    fun _ _ h => by subst h; rfl
  let a : Fin G.numEdges → F := fun e =>
    if h : G.src e ∈ B then if e = privEdge (G.src e) h then 1 else 0 else 0
  have ha_sq : ∀ e, a e * a e = a e := fun e => by dsimp only [a]; split_ifs <;> simp
  let ev : BoolMLPoly F G.numEdges →ₐ[F] F := boolMLAlgHom a ha_sq
  have hker : graphIdeal F G B ≤ RingHom.ker ev.toRingHom := Ideal.span_le.mpr fun p hp => by
    rcases hp with ⟨i, hi, rfl⟩ | ⟨e₁, e₂, h1, h2, hne, hor, rfl⟩
    · exact boolMLAlgHom_totAx_priv_zero G privEdge (fun j hj => (hspec j hj).1) a ha_sq
        (fun j hj => by
          have hs : G.src (privEdge j hj) ∈ B := (hspec j hj).1.symm ▸ hj
          dsimp only [a]; split_ifs with hB
          · rfl
          · exact absurd (hp_eq hs hj (hspec j hj).1).symm hB)
        (fun j hj e he hne => by
          have hs : G.src e ∈ B := he.symm ▸ hj
          dsimp only [a]; split_ifs with hE
          · exact absurd (hE.trans (hp_eq hs hj he)) hne
          · rfl) hi
    · change ev (var e₁ * var e₂) = 0; rw [map_mul, boolMLAlgHom_var, boolMLAlgHom_var]
      by_cases h1p : e₁ = privEdge (G.src e₁) h1
      · by_cases h2p : e₂ = privEdge (G.src e₂) h2
        · exfalso; rcases hor with hs | hd
          · exact hne (h1p.trans ((hp_eq h1 h2 hs).trans h2p.symm))
          · have hj₁ : G.dst e₁ ∈ H (G.src e₁) := (congrArg G.dst h1p).symm ▸ (hspec _ h1).2
            have hj₂ : G.dst e₂ ∈ H (G.src e₂) := (congrArg G.dst h2p).symm ▸ (hspec _ h2).2
            exact Finset.disjoint_left.mp (hHdisj _ h1 _ h2 (fun hs => hne (G.src_dst_inj hs hd))) hj₁ (hd ▸ hj₂)
        · have ha2 : a e₂ = 0 := by dsimp only [a]; split_ifs; rfl
          rw [ha2, mul_zero]
      · have ha1 : a e₁ = 0 := by dsimp only [a]; split_ifs; rfl
        rw [ha1, zero_mul]
  intro h1I; have := hker h1I; simp at this

private theorem remIdeal_graphIdeal_supp_subset {F : Type} [Field F] {L R : Nat}
    (G : BipartitePHPGraph L R) (B : Finset (Fin L)) {p : BoolMLPoly F G.numEdges}
    (hp : ∀ M ∈ p.supp, M ⊆ edgesOf G B) :
    ∀ M ∈ (remIdeal (graphIdeal F G B) p).supp, M ⊆ edgesOf G B := by
  let f : Fin G.numEdges → BoolMLPoly F G.numEdges := fun e => if e ∈ edgesOf G B then var e else 0
  have hfsq : ∀ e, f e * f e = f e := fun e => by dsimp only [f]; split_ifs <;> simp [var_sq]
  have hf_in : ∀ e, G.src e ∈ B → f e = var e := fun e he => by
    have hE : e ∈ edgesOf G B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    dsimp only [f]; split_ifs; rfl
  let π := boolMLAlgHom (F := F) f hfsq
  have hπ_id : graphIdeal F G B ≤ Ideal.comap π.toRingHom (graphIdeal F G B) := Ideal.span_le.mpr fun g hg => by
    change π g ∈ graphIdeal F G B
    rcases hg with ⟨i, hi, rfl⟩ | ⟨e₁, e₂, h1, h2, hne, hor, rfl⟩
    · rw [boolMLAlgHom_fix π (boolMLAlgHom_var f hfsq) (totAx_supp_subset F G hi) fun e he => by simp [f, he]]
      exact Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)
    · rw [map_mul, boolMLAlgHom_var, boolMLAlgHom_var, hf_in e₁ h1, hf_in e₂ h2]
      exact Ideal.subset_span (Or.inr ⟨e₁, e₂, h1, h2, hne, hor, rfl⟩)
  let q := remIdeal (graphIdeal F G B) p; have hq := remIdeal_spec (graphIdeal F G B) p
  by_contra hnot; push Not at hnot
  have hdrop : rKey (π q) < rKey q := by
    change rKey (∑ M ∈ q.supp, q.coeff M • ∏ e ∈ M, f e) < rKey q
    refine rKey_lt_of_monomial_map q (fun M => M ⊆ edgesOf G B) (fun M => ∏ e ∈ M, f e)
      (fun M hPM => by rw [mono_eq_prod_var]; exact Finset.prod_congr rfl fun e he => by simp [f, hPM he])
      (fun M hnPM => by
        left; obtain ⟨e, heM, hneB⟩ := Finset.not_subset.mp hnPM
        rw [← Finset.mul_prod_erase M f heM]; simp [f, hneB]) hnot
  have hπp : π p = p := boolMLAlgHom_fix π (boolMLAlgHom_var f hfsq) hp fun e he => by simp [f, he]
  have hmem : π q - p ∈ graphIdeal F G B := by
    have h1 := hπ_id hq.1; change π (q - p) ∈ graphIdeal F G B at h1; rwa [map_sub, hπp] at h1
  exact absurd hdrop (Nat.not_lt_of_ge (hq.2 (π q) hmem))

private theorem remIdeal_graphIdeal_closure_invariant {F : Type} [Field F] {L R r Δ : Nat}
    {c : ℝ} {G : BipartitePHPGraph L R}
    (_hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c) (_hc4 : (4 : ℝ) ≤ c)
    {T D : Finset (Fin L)} (hT : T.card ≤ r)
    (hB_le : (bipartiteClosure (phpToBipartiteGraph G) r 1 T).card ≤ r / 2)
    (hdisj : Disjoint (bipartiteClosure (phpToBipartiteGraph G) r 1 T) D) (hD_le : D.card ≤ r / 2)
    {p : BoolMLPoly F G.numEdges}
    (hp_supp : ∀ M ∈ p.supp, M ⊆ edgesOf G (bipartiteClosure (phpToBipartiteGraph G) r 1 T)) :
    remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 T ∪ D)) p =
      remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 T)) p := by
  let B := bipartiteClosure (phpToBipartiteGraph G) r 1 T
  have hres : ∀ D' ⊆ D, (1 : ℝ) * (D'.card : ℝ) ≤
      (((phpToBipartiteGraph G).boundary D' \ (phpToBipartiteGraph G).nhbd B).card : ℝ) := fun D' hD' =>
    bipartiteClosure_residual_boundary_expander (phpToBipartiteGraph G) zero_lt_one hT hB_le
      (Disjoint.mono_right hD' hdisj) (le_trans (Finset.card_le_card hD') hD_le)
  obtain ⟨H, privEdge, hHsub, hHdisj, hspec⟩ := choose_privEdges G ((phpToBipartiteGraph G).nhbd B) D hres
  have hp_eq : ∀ {x y : Fin L} (hx : x ∈ D) (hy : y ∈ D), x = y → privEdge x hx = privEdge y hy :=
    fun _ _ h => by subst h; rfl
  let fMap : Fin G.numEdges → BoolMLPoly F G.numEdges := fun e =>
    if e ∈ edgesOf G B then var e
    else if hD : G.src e ∈ D then if e = privEdge (G.src e) hD then 1 else 0 else 0
  have hf_sq : ∀ e, fMap e * fMap e = fMap e := fun e => by dsimp only [fMap]; split_ifs <;> simp [var_sq]
  have hfB : ∀ e, G.src e ∈ B → fMap e = var e := fun e he => by
    have hE : e ∈ edgesOf G B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
    dsimp only [fMap]; split_ifs; rfl
  have hfD1 : ∀ (j : Fin L) (hj : j ∈ D), fMap (privEdge j hj) = 1 := fun j hj => by
    have hnin : privEdge j hj ∉ edgesOf G B := fun hm =>
      Finset.disjoint_right.mp hdisj hj ((hspec j hj).1 ▸ (Finset.mem_filter.mp hm).2)
    have hs : G.src (privEdge j hj) ∈ D := (hspec j hj).1.symm ▸ hj
    dsimp only [fMap]; split_ifs with hE
    · rfl
    · exact absurd (hp_eq hs hj (hspec j hj).1).symm hE
  have hfD0 : ∀ (e : Fin G.numEdges) (he : G.src e ∈ D), e ≠ privEdge (G.src e) he → fMap e = 0 :=
    fun e he hne => by
      have hnin : e ∉ edgesOf G B := fun hm => Finset.disjoint_right.mp hdisj he (Finset.mem_filter.mp hm).2
      dsimp only [fMap]; split_ifs; rfl
  let πMap := boolMLAlgHom (F := F) fMap hf_sq
  have hπ_fix : ∀ {q : BoolMLPoly F G.numEdges}, (∀ M ∈ q.supp, M ⊆ edgesOf G B) → πMap q = q :=
    fun hq => boolMLAlgHom_fix πMap (boolMLAlgHom_var fMap hf_sq) hq fun e he => by simp [fMap, he]
  have hπ_ideal : ∀ h ∈ graphIdeal F G (B ∪ D), πMap h ∈ graphIdeal F G B := by
    change graphIdeal F G (B ∪ D) ≤ Ideal.comap πMap.toRingHom (graphIdeal F G B)
    refine Ideal.span_le.mpr fun g hg => ?_; change πMap g ∈ graphIdeal F G B
    rcases hg with ⟨i, hi, rfl⟩ | ⟨e₁, e₂, h1, h2, hne, hor, rfl⟩
    · rcases Finset.mem_union.mp hi with hiB | hiD
      · rw [hπ_fix (totAx_supp_subset F G hiB)]; exact Ideal.subset_span (Or.inl ⟨i, hiB, rfl⟩)
      · rw [boolMLAlgHom_totAx_priv_zero G privEdge (fun j hj => (hspec j hj).1) fMap hf_sq hfD1
          (fun j hj e he hne => hfD0 e (he.symm ▸ hj) fun h => hne (h.trans (hp_eq (he.symm ▸ hj) hj he))) hiD]
        exact zero_mem _
    · rw [map_mul, boolMLAlgHom_var, boolMLAlgHom_var]
      have hbad : ∀ {u v : Fin G.numEdges} {huB : G.src u ∈ B} {hvD : G.src v ∈ D},
          u ≠ v → (G.src u = G.src v ∨ G.dst u = G.dst v) → fMap v = 0 := fun {u v huB hvD} _ hor' =>
        hfD0 v hvD fun heq => by
          have hj₂ : G.dst v ∈ H (G.src v) := (congrArg G.dst heq).symm ▸ (hspec _ hvD).2
          have hnot := (Finset.mem_sdiff.mp (hHsub _ hvD hj₂)).2
          rcases hor' with hs | hd
          · exact Finset.disjoint_right.mp hdisj hvD (hs ▸ huB)
          · exact hnot (hd ▸ mem_nhbd_iff.mpr ⟨G.src u, huB, (mem_phpToBipartiteGraph_iff G _ _).mpr ⟨u, rfl, rfl⟩⟩)
      rcases Finset.mem_union.mp h1 with h1B | h1D <;> rcases Finset.mem_union.mp h2 with h2B | h2D
      · rw [hfB e₁ h1B, hfB e₂ h2B]; exact Ideal.subset_span (Or.inr ⟨e₁, e₂, h1B, h2B, hne, hor, rfl⟩)
      · rw [hbad (huB := h1B) (hvD := h2D) hne hor, mul_zero]; exact zero_mem _
      · rw [hbad (huB := h2B) (hvD := h1D) hne.symm (hor.imp Eq.symm Eq.symm), zero_mul]; exact zero_mem _
      · by_cases h1p : e₁ = privEdge (G.src e₁) h1D
        · by_cases h2p : e₂ = privEdge (G.src e₂) h2D
          · exfalso; rcases hor with hs | hd
            · exact hne (h1p.trans ((hp_eq h1D h2D hs).trans h2p.symm))
            · have hj₁ : G.dst e₁ ∈ H (G.src e₁) := (congrArg G.dst h1p).symm ▸ (hspec _ h1D).2
              have hj₂ : G.dst e₂ ∈ H (G.src e₂) := (congrArg G.dst h2p).symm ▸ (hspec _ h2D).2
              exact Finset.disjoint_left.mp (hHdisj _ h1D _ h2D (fun hs => hne (G.src_dst_inj hs hd))) hj₁ (hd ▸ hj₂)
          · rw [hfD0 e₂ h2D h2p, mul_zero]; exact zero_mem _
        · rw [hfD0 e₁ h1D h1p, zero_mul]; exact zero_mem _
  let q := remIdeal (graphIdeal F G (B ∪ D)) p; have hq_spec := remIdeal_spec (graphIdeal F G (B ∪ D)) p
  have hq_supp : ∀ M ∈ q.supp, M ⊆ edgesOf G B := by
    by_contra hnot; push Not at hnot
    have hdrop : rKey (πMap q) < rKey q := by
      change rKey (∑ M ∈ q.supp, q.coeff M • ∏ e ∈ M, fMap e) < rKey q
      refine rKey_lt_of_monomial_map q (fun M => M ⊆ edgesOf G B) (fun M => ∏ e ∈ M, fMap e)
        (fun M hPM => by rw [mono_eq_prod_var]; exact Finset.prod_congr rfl fun e he => by simp [fMap, hPM he])
        (fun M hnPM => by
          by_cases hall : ∀ e ∈ M, e ∈ edgesOf G B ∨ ∃ hD : G.src e ∈ D, e = privEdge (G.src e) hD
          · right; refine ⟨M ∩ edgesOf G B, Finset.inter_subset_right, ?_, ?_⟩
            · have h1 : ∏ e ∈ M ∩ edgesOf G B, fMap e = ∏ e ∈ M ∩ edgesOf G B, var e :=
                Finset.prod_congr rfl fun e he => by simp [fMap, (Finset.mem_inter.mp he).2]
              have h2 : ∏ e ∈ M \ edgesOf G B, fMap e = 1 := Finset.prod_eq_one fun e he => by
                obtain ⟨heM, hnin⟩ := Finset.mem_sdiff.mp he
                obtain ⟨hD, hp⟩ := (hall e heM).resolve_left hnin
                rw [hp]; exact hfD1 (G.src e) hD
              have hd : Disjoint (M ∩ edgesOf G B) (M \ edgesOf G B) :=
                Finset.disjoint_left.mpr fun _ hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
              have hprod : ∏ e ∈ M, fMap e = (∏ e ∈ M ∩ edgesOf G B, fMap e) * ∏ e ∈ M \ edgesOf G B, fMap e := by
                rw [← Finset.prod_union hd, show (M ∩ edgesOf G B) ∪ (M \ edgesOf G B) = M from by
                  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto]
              rw [hprod, h1, h2, mul_one, ← mono_eq_prod_var]
            · exact degLexKey_lt_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left, fun heq => hnPM (heq ▸ Finset.inter_subset_right)⟩)
          · left; push Not at hall; obtain ⟨e, heM, hnotB, hnotD⟩ := hall
            rw [← Finset.mul_prod_erase M fMap heM]
            have hfz : fMap e = 0 := by
              by_cases hD : G.src e ∈ D
              · exact hfD0 e hD (hnotD hD)
              · simp only [fMap, hnotB, ↓reduceIte, hD, ↓reduceDIte]
            rw [hfz, zero_mul]) hnot
    have hπ_mem : πMap q - p ∈ graphIdeal F G B := by
      have h1 := hπ_ideal (q - p) hq_spec.1; rwa [map_sub, hπ_fix hp_supp] at h1
    exact absurd hdrop (Nat.not_lt_of_ge (hq_spec.2 (πMap q) ((graphIdeal_mono F G Finset.subset_union_left) hπ_mem)))
  have hB_le' : remIdeal (graphIdeal F G B) p - p ∈ graphIdeal F G (B ∪ D) :=
    graphIdeal_mono F G Finset.subset_union_left (remIdeal_spec (graphIdeal F G B) p).1
  have hqB_mem : q - p ∈ graphIdeal F G B := by
    have h1 := hπ_ideal (q - p) hq_spec.1; rwa [map_sub, hπ_fix hp_supp, hπ_fix hq_supp] at h1
  have hB_spec := remIdeal_spec (graphIdeal F G B) p
  have hmin_eq := Nat.le_antisymm (hB_spec.2 q hqB_mem) (hq_spec.2 _ hB_le')
  symm; exact remIdeal_unique (graphIdeal F G (B ∪ D)) hB_le' fun q' hq' => hmin_eq ▸ hq_spec.2 q' hq'

private noncomputable def mn15R {F : Type} [Field F] {L R : Nat} (r : Nat)
    (G : BipartitePHPGraph L R) : BoolMLPoly F G.numEdges →ₗ[F] BoolMLPoly F G.numEdges where
  toFun p := ∑ M ∈ p.supp, p.coeff M •
    remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M)
  map_add' p q := by
    have hsum : ∀ (u : BoolMLPoly F G.numEdges) (T : Finset (Finset (Fin G.numEdges))), u.supp ⊆ T →
        (∑ M ∈ u.supp, u.coeff M •
          remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M)) =
        ∑ M ∈ T, u.coeff M •
          remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M) :=
      fun u T hT => Finset.sum_subset hT fun M _ hM => by rw [mem_supp_iff, not_not] at hM; simp [hM]
    let T := p.supp ∪ q.supp ∪ (p + q).supp
    rw [hsum (p + q) T Finset.subset_union_right,
      hsum p T (Finset.subset_union_left.trans Finset.subset_union_left),
      hsum q T (Finset.subset_union_right.trans Finset.subset_union_left), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun M _ => by simp [add_smul]
  map_smul' c p := by
    dsimp only [RingHom.id_apply]
    have hsum : (∑ M ∈ (c • p).supp, (c • p).coeff M •
          remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M)) =
        ∑ M ∈ p.supp, (c • p).coeff M •
          remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M) :=
      Finset.sum_subset (fun M hM => by
        rw [mem_supp_iff, smul_coeff] at hM; exact mem_supp_iff.mpr fun h0 => hM (by simp [h0]))
        fun M _ hM => by rw [mem_supp_iff, not_not] at hM; simp [hM]
    rw [hsum, Finset.smul_sum]; exact Finset.sum_congr rfl fun M _ => by simp [smul_smul]

private theorem mn15R_mono {F : Type} [Field F] {L R : Nat} (r : Nat)
    (G : BipartitePHPGraph L R) (M : Finset (Fin G.numEdges)) :
    mn15R (F := F) r G (mono M) =
      remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M) := by
  dsimp only [mn15R, LinearMap.coe_mk, AddHom.coe_mk]
  have hall : (∑ K ∈ (mono M : BoolMLPoly F G.numEdges).supp, _) =
      ∑ K : Finset (Fin G.numEdges), (mono M : BoolMLPoly F G.numEdges).coeff K •
        remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (K.image G.src))) (mono K) :=
    Finset.sum_subset (Finset.subset_univ _) fun K _ hK => by
      rw [mem_supp_iff, not_not] at hK; rw [hK, zero_smul]
  rw [hall, Finset.sum_eq_single M]
  · simp
  · intro K _ hne; simp [hne]
  · intro hn; exact absurd (Finset.mem_univ _) hn

private theorem mn15R_one {F : Type} [Field F] {L R r Δ : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc1 : (1 : ℝ) ≤ c) : mn15R (F := F) r G 1 = 1 := by
  have h1m : (1 : BoolMLPoly F G.numEdges) = mono ∅ := by ext M; simp
  rw [h1m, mn15R_mono, show (∅ : Finset (Fin G.numEdges)).image G.src = ∅ from rfl,
    bipartiteClosure_empty hexp zero_lt_one hc1]
  exact remIdeal_one (one_notMem_graphIdeal_of_peeling (F := F) G fun B' hB' => by
    have he := Finset.subset_empty.mp hB'; subst he; simp [boundary_empty])

private theorem card_bipartiteClosure_le_div_four {L R r Δ : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc4 : (4 : ℝ) ≤ c) {U T : Finset (Fin L)} (hUT : U ⊆ T) (hT : T.card ≤ r)
    (hΔT : 4 * (Δ * T.card) ≤ 3 * r) :
    (bipartiteClosure (phpToBipartiteGraph G) r 1 U).card ≤ r / 4 := by
  have h1 := bipartiteClosure_card_le hexp zero_lt_one (le_trans (Finset.card_le_card hUT) hT)
  have h3 : (3 : ℝ) * ((bipartiteClosure (phpToBipartiteGraph G) r 1 U).card : ℝ) ≤
      (Δ : ℝ) * (T.card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      (le_trans h1 (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hUT) (Nat.cast_nonneg _)))
  have hnat : 3 * (bipartiteClosure (phpToBipartiteGraph G) r 1 U).card ≤ Δ * T.card := by exact_mod_cast h3
  omega

private theorem mn15R_eq_remIdeal_of_subset {F : Type} [Field F] {L R r Δ : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc4 : (4 : ℝ) ≤ c) {T : Finset (Fin L)} (hT : T.card ≤ r) (hΔT : 4 * (Δ * T.card) ≤ 3 * r)
    {p : BoolMLPoly F G.numEdges} (hp : ∀ M ∈ p.supp, M.image G.src ⊆ T) :
    mn15R (F := F) r G p = remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 T)) p := by
  let B_T := bipartiteClosure (phpToBipartiteGraph G) r 1 T
  have hBT_le : B_T.card ≤ r / 4 := card_bipartiteClosure_le_div_four hexp hc4 Subset.rfl hT hΔT
  have hmono : ∀ M ∈ p.supp,
      remIdeal (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 (M.image G.src))) (mono M) =
        remIdeal (graphIdeal F G B_T) (mono M) := fun M hM => by
    let T_M := M.image G.src; let B_M := bipartiteClosure (phpToBipartiteGraph G) r 1 T_M
    have hTM_le : T_M.card ≤ r := le_trans (Finset.card_le_card (hp M hM)) hT
    have hBM_le : B_M.card ≤ r / 4 := card_bipartiteClosure_le_div_four hexp hc4 (hp M hM) hT hΔT
    have hM_sub : ∀ (U : Finset (Fin L)), T_M ⊆ U → ∀ K ∈ (mono M : BoolMLPoly F G.numEdges).supp,
        K ⊆ edgesOf G (bipartiteClosure (phpToBipartiteGraph G) r 1 U) := fun U hMU K hK => by
      have hKM : K = M := by rw [mem_supp_iff, mono_coeff] at hK; by_contra h; exact hK (by simp [h])
      subst hKM; intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        subset_bipartiteClosure (phpToBipartiteGraph G) r 1 U (hMU (Finset.mem_image_of_mem _ he))⟩
    have hB_u1 := remIdeal_graphIdeal_closure_invariant (F := F) hexp hc4 hTM_le
      (show B_M.card ≤ r / 2 by omega) (disjoint_sdiff_self_right : Disjoint B_M (B_T \ B_M))
      (le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega)) (hM_sub T_M Subset.rfl)
    have hB_u2 := remIdeal_graphIdeal_closure_invariant (F := F) hexp hc4 hT
      (show B_T.card ≤ r / 2 by omega) (disjoint_sdiff_self_right : Disjoint B_T (B_M \ B_T))
      (le_trans (Finset.card_le_card Finset.sdiff_subset) (by omega)) (hM_sub T (hp M hM))
    rw [Finset.union_sdiff_self_eq_union] at hB_u1 hB_u2; rw [Finset.union_comm] at hB_u2
    exact hB_u1.symm.trans hB_u2
  dsimp only [mn15R, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun M hM => by rw [hmono M hM, ← remIdeal_smul]]
  have hsum_rem : ∀ S : Finset (Finset (Fin G.numEdges)),
      remIdeal (graphIdeal F G B_T) (∑ M ∈ S, p.coeff M • mono M) =
        ∑ M ∈ S, remIdeal (graphIdeal F G B_T) (p.coeff M • mono M) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp [remIdeal_mem_eq_zero _ (zero_mem _)]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, remIdeal_add, ih]
  rw [← hsum_rem p.supp, ← as_sum_supp p]

private theorem supp_var_mul_exists {F : Type} [CommRing F] {N : Nat}
    (e : Fin N) (p : BoolMLPoly F N) {K : Finset (Fin N)} (hK : K ∈ (var e * p).supp) :
    ∃ M ∈ p.supp, K = insert e M := by
  have heq : var e * p = ∑ M ∈ p.supp, p.coeff M • (mono (insert e M) : BoolMLPoly F N) := by
    conv_lhs => rw [as_sum_supp p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun M _ => by rw [Algebra.mul_smul_comm, var, mono_mul_mono, Finset.singleton_union]
  rw [heq, mem_supp_iff, coeff_sum_finset] at hK; by_contra hno; push Not at hno; apply hK
  exact Finset.sum_eq_zero fun M hM => by
    rw [smul_coeff, mono_coeff]; simp [show K ≠ insert e M from fun h => hno M hM h]

private theorem mn15R_mul_eq {F : Type} [Field F] {L R r Δ d : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc4 : (4 : ℝ) ≤ c) (h2r : 2 ≤ r) (hdr : d ≤ r) (hΔd : 4 * (3 * Δ + Δ ^ 2 * d) ≤ 9 * r)
    (e : Fin G.numEdges) {p : BoolMLPoly F G.numEdges} (hdeg : p.deg + 1 ≤ d) :
    mn15R (F := F) r G (var e * p) = mn15R (F := F) r G (var e * mn15R (F := F) r G p) := by
  have hmono : ∀ M ∈ p.supp,
      mn15R (F := F) r G (var e * mono M) = mn15R (F := F) r G (var e * mn15R (F := F) r G (mono M)) :=
    fun M hM => by
      let T_M := M.image G.src; let B_M := bipartiteClosure (phpToBipartiteGraph G) r 1 T_M
      let T_comb := insert (G.src e) B_M
      have hMd : M.card ≤ d := by have := Finset.le_sup (f := Finset.card) hM; change M.card ≤ p.deg at this; omega
      have hTM_le : T_M.card ≤ r := le_trans Finset.card_image_le (le_trans hMd hdr)
      have hBM_bd : 3 * B_M.card ≤ Δ * d := by
        have h1 := bipartiteClosure_card_le hexp zero_lt_one hTM_le
        have h3 : (3 : ℝ) * (B_M.card : ℝ) ≤ (Δ : ℝ) * (T_M.card : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) h1
        exact le_trans (by exact_mod_cast h3) (Nat.mul_le_mul_left Δ (le_trans Finset.card_image_le hMd))
      have hΔT : 4 * (Δ * T_comb.card) ≤ 3 * r := by
        have htc : T_comb.card ≤ 1 + B_M.card := by
          simpa [T_comb, Nat.add_comm] using Finset.card_insert_le (G.src e) B_M
        by_cases hΔ0 : Δ = 0
        · simp [hΔ0]
        · have h3_mul : 3 * (4 * (Δ * T_comb.card)) ≤ 3 * (3 * r) := calc
            3 * (4 * (Δ * T_comb.card)) = 4 * Δ * (3 * T_comb.card) := by ring
            _ ≤ 4 * Δ * (3 + 3 * B_M.card) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ 4 * Δ * (3 + Δ * d) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hBM_bd 3)
            _ = 4 * (3 * Δ + Δ ^ 2 * d) := by ring
            _ ≤ 9 * r := hΔd
            _ = 3 * (3 * r) := by ring
          omega
      have hTc_le : T_comb.card ≤ r := by
        by_cases hΔ0 : Δ = 0
        · simp only [hΔ0, Nat.zero_mul, Nat.le_zero] at hBM_bd
          have hB0 : B_M.card = 0 := by omega
          have htc := Finset.card_insert_le (G.src e) B_M; change T_comb.card ≤ B_M.card + 1 at htc; omega
        · have := Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left T_comb.card (Nat.pos_of_ne_zero hΔ0))) hΔT
          omega
      let q_M := remIdeal (graphIdeal F G B_M) (mono M)
      have hqM_supp : ∀ N ∈ q_M.supp, N ⊆ edgesOf G B_M := remIdeal_graphIdeal_supp_subset G B_M fun N hN => by
        rw [mem_supp_iff, mono_coeff] at hN; split_ifs at hN with hNM
        · subst hNM; exact fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            subset_bipartiteClosure (phpToBipartiteGraph G) r 1 T_M (Finset.mem_image_of_mem _ hu)⟩
        · simp at hN
      have hsupp_l : ∀ K ∈ (var e * mono M : BoolMLPoly F G.numEdges).supp, K.image G.src ⊆ T_comb := fun K hK => by
        obtain ⟨N, hN, rfl⟩ := supp_var_mul_exists e (mono M) hK
        have hNM : N = M := by rw [mem_supp_iff, mono_coeff] at hN; split_ifs at hN with h; exact h; simp at hN
        subst hNM; rw [Finset.image_insert]
        exact Finset.insert_subset_insert _ (subset_bipartiteClosure (phpToBipartiteGraph G) r 1 T_M)
      have hsupp_r : ∀ K ∈ (var e * q_M : BoolMLPoly F G.numEdges).supp, K.image G.src ⊆ T_comb := fun K hK => by
        obtain ⟨N, hN, rfl⟩ := supp_var_mul_exists e q_M hK
        rw [Finset.image_insert]; refine Finset.insert_subset_insert _ fun x hx => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp (hqM_supp N hN hu)).2
      rw [mn15R_mono, mn15R_eq_remIdeal_of_subset hexp hc4 hTc_le hΔT hsupp_l,
        mn15R_eq_remIdeal_of_subset hexp hc4 hTc_le hΔT hsupp_r]
      refine remIdeal_eq_of_sub_mem _ ?_
      rw [show var e * mono M - var e * q_M = -(var e * (q_M - mono M)) by ring]
      exact (graphIdeal F G (bipartiteClosure (phpToBipartiteGraph G) r 1 T_comb)).neg_mem
        (Ideal.mul_mem_left _ _ (graphIdeal_mono F G ((Finset.subset_insert _ _).trans
          (subset_bipartiteClosure (phpToBipartiteGraph G) r 1 T_comb))
          (remIdeal_spec (graphIdeal F G B_M) (mono M)).1))
  conv_lhs => rw [as_sum_supp p, Finset.mul_sum, map_sum]
  conv_rhs => rw [as_sum_supp p, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Algebra.mul_smul_comm, map_smul, map_smul, Algebra.mul_smul_comm, map_smul, hmono M hM]

private theorem prod_one_sub_sub_totAx_mem {F : Type} [CommRing F] {L R : Nat}
    (G : BipartitePHPGraph L R) (i : Fin L) :
    ∀ S : Finset (Fin G.numEdges), (∀ e ∈ S, G.src e = i) →
      (∏ e ∈ S, ((1 : BoolMLPoly F G.numEdges) - var e)) - (1 - ∑ e ∈ S, var e) ∈ graphIdeal F G {i}
  | S, hS => by
      induction S using Finset.induction_on with
      | empty => simp [zero_mem]
      | @insert e₀ S' he₀ ih =>
          have ih' := ih fun e he => hS e (Finset.mem_insert_of_mem he)
          rw [Finset.prod_insert he₀, Finset.sum_insert he₀]
          have hpair : ∑ e ∈ S', var e₀ * (var e : BoolMLPoly F G.numEdges) ∈ graphIdeal F G {i} :=
            Ideal.sum_mem _ fun e he => Ideal.subset_span (Or.inr ⟨e₀, e,
              Finset.mem_singleton.mpr (hS e₀ (Finset.mem_insert_self _ _)),
              Finset.mem_singleton.mpr (hS e (Finset.mem_insert_of_mem he)), fun h => he₀ (h ▸ he),
              Or.inl ((hS e₀ (Finset.mem_insert_self _ _)).trans (hS e (Finset.mem_insert_of_mem he)).symm), rfl⟩)
          have heq : (1 - var e₀) * ∏ e ∈ S', (1 - var e) - (1 - (var e₀ + ∑ e ∈ S', var e)) =
              (1 - var e₀) * (∏ e ∈ S', (1 - var e) - (1 - ∑ e ∈ S', var e)) +
                ∑ e ∈ S', (var e₀ : BoolMLPoly F G.numEdges) * var e := by rw [← Finset.mul_sum]; ring
          rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih') hpair

private theorem mem_pairwiseNegClauses_distinct {N : Nat} :
    ∀ {l : List (Fin N)}, l.Nodup → ∀ {cl : Clause N}, cl ∈ pairwiseNegClauses l →
      ∃ e₁ e₂ : Fin N, e₁ ∈ l ∧ e₂ ∈ l ∧ e₁ ≠ e₂ ∧ cl = [⟨e₁, false⟩, ⟨e₂, false⟩]
  | [], _, _, hc => nomatch hc
  | u :: us, hnd, _, hc => by
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_append.mp hc with hhead | htail
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hhead
        exact ⟨u, v, List.mem_cons_self, List.mem_cons_of_mem _ hv, fun h => hnd'.1 (h ▸ hv), rfl⟩
      · obtain ⟨e₁, e₂, h1, h2, hne, rfl⟩ := mem_pairwiseNegClauses_distinct hnd'.2 htail
        exact ⟨e₁, e₂, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hne, rfl⟩

private theorem list_prod_map_toFinset {α β : Type*} [DecidableEq α] [CommMonoid β]
    (f : α → β) : ∀ {l : List α}, l.Nodup → (l.map f).prod = ∏ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: as, hnd => by
      have h := List.nodup_cons.mp hnd
      rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert (by simpa using h.1),
        list_prod_map_toFinset f h.2]

private theorem prod_one_sub_var_supp_subset {F : Type} [CommRing F] {N : Nat} :
    ∀ S : Finset (Fin N), ∀ M ∈ (∏ e ∈ S, ((1 : BoolMLPoly F N) - var e)).supp, M ⊆ S := by
  intro S; induction S using Finset.induction_on with
  | empty =>
      intro M hM; rw [Finset.prod_empty, mem_supp_iff, one_coeff] at hM
      by_cases h : M = ∅
      · subst h; exact Subset.rfl
      · simp [h] at hM
  | @insert e' S' he' ih =>
      intro M hM; rw [Finset.prod_insert he', one_sub_mul] at hM
      have hex : M ∈ (∏ e ∈ S', ((1 : BoolMLPoly F N) - var e)).supp ∨
          M ∈ (var e' * ∏ e ∈ S', ((1 : BoolMLPoly F N) - var e)).supp := by
        rw [mem_supp_iff, sub_coeff] at hM; by_contra hno; push Not at hno
        have h1 := mem_supp_iff.not.mp hno.1; have h2 := mem_supp_iff.not.mp hno.2
        simp only [not_not] at h1 h2; apply hM; rw [h1, h2, sub_zero]
      rcases hex with h1 | h2
      · exact (ih M h1).trans (Finset.subset_insert _ _)
      · obtain ⟨K, hK, rfl⟩ := supp_var_mul_exists e' _ h2; exact Finset.insert_subset_insert _ (ih K hK)

private theorem mn15R_clausePoly_mem_zero {F : Type} [Field F] {L R r Δ : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc4 : (4 : ℝ) ≤ c) (h2r : 2 ≤ r) (hΔ2 : 4 * (Δ * 2) ≤ 3 * r)
    {cl : Clause G.numEdges} (hcl : cl ∈ graphFPHPCNF G) :
    mn15R (F := F) r G (mvToBoolML F G.numEdges (clausePoly F cl)) = 0 := by
  have hzero_in : ∀ (T : Finset (Fin L)) (q : BoolMLPoly F G.numEdges),
      T.card ≤ 2 → (∀ M ∈ q.supp, M.image G.src ⊆ T) → q ∈ graphIdeal F G T →
      mn15R (F := F) r G q = 0 := fun T q hT2 hq_sub hq_id => by
    have hΔT : 4 * (Δ * T.card) ≤ 3 * r := le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left Δ hT2)) hΔ2
    rw [mn15R_eq_remIdeal_of_subset hexp hc4 (le_trans hT2 h2r) hΔT hq_sub]
    exact remIdeal_mem_eq_zero _ (graphIdeal_mono F G (subset_bipartiteClosure _ _ _ T) hq_id)
  have hneg_zero : ∀ {e₁ e₂ : Fin G.numEdges}, e₁ ≠ e₂ →
      (G.src e₁ = G.src e₂ ∨ G.dst e₁ = G.dst e₂) →
      mn15R (F := F) r G (mvToBoolML F G.numEdges (clausePoly F [⟨e₁, false⟩, ⟨e₂, false⟩])) = 0 :=
    fun {e₁ e₂} hne hor => by
      rw [mvToBoolML_clausePoly_negPair]
      refine hzero_in {G.src e₁, G.src e₂} _ Finset.card_le_two (fun M hM => ?_)
        (Ideal.subset_span (Or.inr ⟨e₁, e₂, Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hor, rfl⟩))
      rw [var, var, mono_mul_mono, mem_supp_iff, mono_coeff] at hM
      have hMe : M = {e₁, e₂} := by by_contra h; exact hM (by simp [h])
      subst hMe; rw [Finset.image_insert, Finset.image_singleton]
  rcases List.mem_append.mp hcl with h1 | hfunc
  · rcases List.mem_append.mp h1 with htot | hinj
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      rw [mvToBoolML_clausePoly_pos, list_prod_map_toFinset _ (G.pigeonEdges_nodup i)]
      refine hzero_in {i} _ (by simp) (fun M hM x hx => ?_) ?_
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_singleton.mpr ((G.mem_pigeonEdges_iff i e).mp
          (List.mem_toFinset.mp (prod_one_sub_var_supp_subset _ M hM he)))
      · rw [show (∏ e ∈ (G.pigeonEdges i).toFinset, ((1 : BoolMLPoly F G.numEdges) - var e)) =
            ((∏ e ∈ (G.pigeonEdges i).toFinset, (1 - var e)) - totAx F G i) + totAx F G i by ring]
        exact Ideal.add_mem _ (prod_one_sub_sub_totAx_mem G i _ fun e' he' =>
          (G.mem_pigeonEdges_iff i e').mp (List.mem_toFinset.mp he'))
          (Ideal.subset_span (Or.inl ⟨i, Finset.mem_singleton_self i, rfl⟩))
    · obtain ⟨j, _, hc_mem⟩ := List.mem_flatMap.mp hinj
      obtain ⟨e₁, e₂, h1', h2', hne, rfl⟩ := mem_pairwiseNegClauses_distinct (G.holeEdges_nodup j) hc_mem
      exact hneg_zero hne (Or.inr (((G.mem_holeEdges_iff j e₁).mp h1').trans ((G.mem_holeEdges_iff j e₂).mp h2').symm))
  · obtain ⟨i, _, hc_mem⟩ := List.mem_flatMap.mp hfunc
    obtain ⟨e₁, e₂, h1', h2', hne, rfl⟩ := mem_pairwiseNegClauses_distinct (G.pigeonEdges_nodup i) hc_mem
    exact hneg_zero hne (Or.inl
      (((G.mem_pigeonEdges_iff i e₁).mp h1').trans ((G.mem_pigeonEdges_iff i e₂).mp h2').symm))

/-- **Mikša–Nordström (*CCC* '15, Theorem 3.8):** Over EVERY field `F`, any `PC_F` refutation of
`graphFPHPCNF G` on an `(r, Δ, c)`-boundary expander (`c ≥ 4`) requires degree `> d` whenever
`4 * (3 * Δ + Δ ^ 2 * d) ≤ 9 * r`, `4 * (Δ * 2) ≤ 3 * r`, `d ≤ r`, and `2 ≤ r`. -/
theorem mn15_thm_3_8 (F : Type) [Field F] {L R r Δ d : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc4 : (4 : ℝ) ≤ c) (h2r : 2 ≤ r) (hdr : d ≤ r) (hΔd : 4 * (3 * Δ + Δ ^ 2 * d) ≤ 9 * r)
    (hΔ2 : 4 * (Δ * 2) ≤ 3 * r) (π : PCProof F ((graphFPHPCNF G).map (clausePoly F))) :
    d + 1 ≤ π.deg := by
  by_contra hlt; push Not at hlt; have hd : π.deg ≤ d := by omega
  let axioms := (graphFPHPCNF G).map (clausePoly F)
  have hstep : ∀ (ss : List (PCStep F G.numEdges)) (acc : List (MvPolynomial (Fin G.numEdges) F)),
      (∀ q ∈ acc, mn15R (F := F) r G (mvToBoolML F G.numEdges q) = 0) →
      (∀ q ∈ pcLinesAux axioms acc ss, polyDeg q ≤ d) →
      ∀ q ∈ pcLinesAux axioms acc ss, mn15R (F := F) r G (mvToBoolML F G.numEdges q) = 0 := by
    intro ss; induction ss with
    | nil => intro acc hacc _ q hq; exact hacc q hq
    | cons s rest ih =>
        intro acc hacc hdeg q hq
        let p_new := pcEvalStep axioms acc s
        have hdeg_new : polyDeg p_new ≤ d :=
          hdeg p_new (pcLinesAux_prefix_mem axioms (acc ++ [p_new]) rest p_new (by simp))
        have hget : ∀ idx, mn15R (F := F) r G (mvToBoolML F G.numEdges (acc.getD idx 0)) = 0 := fun idx => by
          by_cases hi : idx < acc.length
          · exact hacc (acc.getD idx 0) (by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact List.getElem_mem hi)
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
              Option.getD_none, map_zero, map_zero]
        have hp_zero : mn15R (F := F) r G (mvToBoolML F G.numEdges p_new) = 0 := by
          cases s with
          | axiomStep idx =>
              dsimp only [p_new, pcEvalStep]; by_cases hidx : idx < axioms.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                obtain ⟨cl, hcl_mem, heq⟩ := List.mem_map.mp (List.getElem_mem hidx)
                rw [← heq]; exact mn15R_clausePoly_mem_zero hexp hc4 h2r hΔ2 hcl_mem
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero, map_zero]
          | boolStep v => dsimp only [p_new, pcEvalStep]; rw [mvToBoolML_boolAx, map_zero]
          | lincomb α idx₁ β idx₂ =>
              dsimp only [p_new, pcEvalStep]
              rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, hget idx₁, hget idx₂,
                smul_zero, smul_zero, add_zero]
          | mulVar idx v =>
              dsimp only [p_new, pcEvalStep]
              by_cases hi : idx < acc.length
              · by_cases h0 : acc.getD idx 0 = 0
                · rw [h0, mul_zero, map_zero, map_zero]
                · have hdeg_i : polyDeg (acc.getD idx 0) + 1 ≤ d := by
                    obtain ⟨m, hm, hm_max⟩ := Finset.exists_mem_eq_sup (acc.getD idx 0).support
                      (MvPolynomial.support_nonempty.mpr h0) fun s => s.sum fun _ e => e
                    let m' := Finsupp.single v 1 + m
                    have hm' : m' ∈ (MvPolynomial.X v * acc.getD idx 0).support := by
                      rw [MvPolynomial.mem_support_iff, ← pow_one (MvPolynomial.X v), MvPolynomial.X_pow_eq_monomial,
                        MvPolynomial.coeff_monomial_mul]
                      simpa [m'] using MvPolynomial.mem_support_iff.mp hm
                    have hle := Finset.le_sup (f := fun s : Fin G.numEdges →₀ Nat => s.sum fun _ e => e) hm'
                    have hsum : m'.sum (fun _ e => e) = 1 + m.sum fun _ e => e := by
                      dsimp only [m']
                      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
                    change polyDeg (acc.getD idx 0) = m.sum fun _ e => e at hm_max
                    have hpd : polyDeg (MvPolynomial.X v * acc.getD idx 0) ≤ d := hdeg_new
                    change m'.sum (fun _ e => e) ≤ polyDeg (MvPolynomial.X v * acc.getD idx 0) at hle; omega
                  rw [map_mul, mvToBoolML_X, mn15R_mul_eq hexp hc4 h2r hdr hΔd v
                    (le_trans (Nat.add_le_add_right (deg_mvToBoolML_le _) 1) hdeg_i), hget idx, mul_zero, map_zero]
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero, map_zero]
        refine ih (acc ++ [p_new]) (fun r hr => ?_) hdeg q hq
        rcases List.mem_append.mp hr with ha | hs
        · exact hacc r ha
        · rw [List.mem_singleton.mp hs]; exact hp_zero
  have hall := hstep π.steps [] (fun _ h => nomatch h) fun q hq =>
    le_trans ((foldl_max_le_iff_sokolov (pcLines axioms π.steps) polyDeg π.deg).mp le_rfl q hq) hd
  have h01 := hall 1 (List.mem_of_getLast? π.last_one)
  rw [map_one, mn15R_one hexp (by linarith)] at h01
  have hc0 := congrArg (fun p : BoolMLPoly F G.numEdges => p.coeff ∅) h01; simp at hc0

/-- **Mikša–Nordström (*CCC* '15, Corollary 3.29):** Over EVERY field `F`, every `PCRProof F`
refutation of `graphFPHPCNF G` on an `(r, Δ, c)`-boundary expander (`c ≥ 4`) requires degree `> d`. -/
theorem mn15_cor_3_29 (F : Type) [Field F] {L R r Δ d : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hc4 : (4 : ℝ) ≤ c) (h2r : 2 ≤ r) (hdr : d ≤ r) (hΔd : 4 * (3 * Δ + Δ ^ 2 * d) ≤ 9 * r)
    (hΔ2 : 4 * (Δ * 2) ≤ 3 * r) (π : PCRProof F (graphFPHPCNF G)) : d + 1 ≤ π.deg := by
  obtain ⟨π', hdeg, _⟩ := pcr_to_pc (fun _ : Fin G.numEdges => (0 : Fin 1)) π
  exact le_trans (mn15_thm_3_8 F hexp hc4 h2r hdr hΔd hΔ2 π') hdeg

/-- **Mikša–Nordström (*CCC* '15, Theorem 4.9):** Over EVERY field `F`, if `G` is a bounded-degree
`(r, Δ, c)`-boundary expander (`c ≥ 4`), then every `PCRProof F (graphFPHPCNF G)` satisfies
the exponential monomial size lower bound `2 ^ ((d - max Δ 2) ^ 2 / (8 * G.numEdges)) ≤ π.size`. -/
theorem mn15_thm_4_9 (F : Type) [Field F] {L R r Δ d : Nat} {c : ℝ}
    {G : BipartitePHPGraph L R} (hexp : IsBipartiteBoundaryExpander (phpToBipartiteGraph G) r Δ c)
    (hdegG : G.MaxDegree Δ) (hc4 : (4 : ℝ) ≤ c) (h2r : 2 ≤ r) (hdr : d ≤ r)
    (hΔd : 4 * (3 * Δ + Δ ^ 2 * d) ≤ 9 * r) (hΔ2 : 4 * (Δ * 2) ≤ 3 * r)
    (π : PCRProof F (graphFPHPCNF G)) : 2 ^ ((d - max Δ 2) ^ 2 / (8 * G.numEdges)) ≤ π.size := by
  have h1 := pcr_degree_to_monomial_size_lb (mn15_cor_3_29 F hexp hc4 h2r hdr hΔd hΔ2) π
  have hml := cnfMaxLen_graphFPHPCNF_le hdegG
  exact le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2))) h1

end Part2CReduction

/-! ### Part 2D: Explicit Bounded-Degree Boundary Expander `explicitBoundaryGraph` (`mn15_thm_4_10`) -/

private def injLists {α : Type} [DecidableEq α] : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, U => U.flatMap fun a => (injLists k (U.erase a)).map (a :: ·)

private theorem injLists_props {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (U : List α), U.Nodup → ∀ {xs : List α}, xs ∈ injLists k U →
      xs.length = k ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∈ U
  | 0, _, _, _, h => by simp only [injLists, List.mem_singleton] at h; subst h; simp
  | k + 1, U, hUnd, _, h => by
      simp only [injLists, List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, haU, ys, hys, rfl⟩ := h
      obtain ⟨hlen, hnd, hmem⟩ := injLists_props k (U.erase a) (hUnd.erase a) hys
      have han : a ∉ ys := fun ha => (List.Nodup.mem_erase_iff hUnd).mp (hmem a ha) |>.1 rfl
      refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨han, hnd⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'; exact haU; exact List.mem_of_mem_erase (hmem x hx')

private theorem injLists_nodup {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (U : List α), U.Nodup → (injLists k U).Nodup
  | 0, _, _ => List.nodup_singleton []
  | k + 1, U, hUnd => by
      have hflat : ∀ V : List α, V.Nodup →
          (V.flatMap fun a => (injLists k (U.erase a)).map (a :: ·)).Nodup := by
        intro V hV; induction V with
        | nil => exact List.nodup_nil
        | cons u us ihu =>
            obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hV; rw [List.flatMap_cons]
            refine List.nodup_append.mpr
              ⟨(injLists_nodup k (U.erase u) (hUnd.erase u)).map (fun _ _ h => (List.cons.inj h).2),
                ihu hus_nd, fun _ hx _ hy hxy => ?_⟩
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
            obtain ⟨v, hv, hy'⟩ := List.mem_flatMap.mp hy
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy'
            exact hu_nin ((List.cons.inj hxy).1 ▸ hv)
      exact hflat U hUnd

private theorem fallPow_succ_left (m b : Nat) : fallPow m (b + 1) = m * fallPow (m - 1) b := by
  induction b with
  | zero => simp [fallPow]
  | succ b ih => rw [fallPow, ih, fallPow, Nat.mul_assoc]; rw [show m - 1 - b = m - (b + 1) by omega]

private theorem fallPow_add (n a : Nat) : ∀ b : Nat, fallPow n (a + b) = fallPow n a * fallPow (n - a) b
  | 0 => by simp [fallPow]
  | b + 1 => by
      rw [Nat.add_succ, fallPow, fallPow_add n a b, fallPow, Nat.mul_assoc]
      rw [show n - a - b = n - (a + b) by omega]

private theorem fallPow_le_of_le {m n : Nat} (h : m ≤ n) : ∀ k : Nat, fallPow m k ≤ fallPow n k
  | 0 => le_rfl
  | k + 1 => Nat.mul_le_mul (fallPow_le_of_le h k) (Nat.sub_le_sub_right h k)

private theorem exists_mem_not_mem_of_length_lt {α : Type} (U B : List α)
    (hU : U.Nodup) (hlt : B.length < U.length) : ∃ x ∈ U, x ∉ B := by
  by_contra hno; push Not at hno
  exact absurd (PNP.PigeonholeTreeResolution.nodup_length_le_of_subset U B hU hno) (Nat.not_le_of_gt hlt)

private theorem nodup_of_sublist' {α : Type} : ∀ {s U : List α}, s.Sublist U → U.Nodup → s.Nodup
  | _, _, .slnil, _ => List.nodup_nil
  | _, _, .cons _ h, hU => nodup_of_sublist' h (List.nodup_cons.mp hU).2
  | _, _, .cons_cons _ h, hU =>
      let ⟨ha, hU'⟩ := List.nodup_cons.mp hU
      List.nodup_cons.mpr ⟨fun hm => ha (h.subset hm), nodup_of_sublist' h hU'⟩

private theorem exists_mem_subsetsOfLen_of_toFinset {α : Type} [DecidableEq α]
    (U : List α) (hU : U.Nodup) (S : Finset α) (hSU : ∀ x ∈ S, x ∈ U) :
    ∃ SL ∈ subsetsOfLen S.card U, SL.toFinset = S := by
  let SL := U.filter fun x => decide (x ∈ S)
  have hnd : SL.Nodup := nodup_of_sublist' List.filter_sublist hU
  have heq : SL.toFinset = S := by
    ext x; simp only [SL, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨hSU x hx, hx⟩⟩
  have hlen : SL.length = S.card := by rw [← List.toFinset_card_of_nodup hnd, heq]
  exact ⟨SL, (mem_subsetsOfLen_iff S.card U SL).mpr ⟨hlen, List.filter_sublist⟩, heq⟩

private theorem list_sum_map_toFinset {α : Type} [DecidableEq α]
    (U : List α) (hUnd : U.Nodup) (f : α → Nat) : (U.map f).sum = ∑ a ∈ U.toFinset, f a := by
  induction U with
  | nil => simp
  | cons x xs ih =>
      have hnd := List.nodup_cons.mp hUnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (fun h => hnd.1 (List.mem_toFinset.mp h)), ih hnd.2]

private theorem injLists_length {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (U : List α), U.Nodup → (injLists k U).length = fallPow U.length k
  | 0, _, _ => rfl
  | k + 1, U, hUnd => by
      simp only [injLists, List.length_flatMap, List.length_map]
      have hmap : U.map (fun a => (injLists k (U.erase a)).length) =
          U.map (fun _ => fallPow (U.length - 1) k) :=
        List.map_congr_left fun a ha => by
          rw [injLists_length k (U.erase a) (hUnd.erase a), List.length_erase_of_mem ha]
      rw [hmap, list_sum_map_toFinset U hUnd, Finset.sum_const, List.toFinset_card_of_nodup hUnd,
        smul_eq_mul, ← fallPow_succ_left]

private noncomputable def allAtIn {α : Type} [DecidableEq α] (J : Finset α) (B : Finset Nat) (xs : List α) : Bool :=
  decide (∀ i ∈ B, match xs[i]? with | some x => x ∈ J | none => False)

private theorem injLists_filter_length {α : Type} [DecidableEq α] :
    ∀ (k : Nat) (U : List α), U.Nodup → k ≤ U.length →
      ∀ (J : Finset α), J ⊆ U.toFinset → ∀ (B : Finset Nat), (∀ i ∈ B, i < k) →
      ((injLists k U).filter (allAtIn J B)).length =
        fallPow J.card B.card * fallPow (U.length - B.card) (k - B.card)
  | 0, U, _, _, J, _, B, hBk => by
      have hB : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero i (hBk i hi)
      subst hB; simp [injLists, allAtIn, fallPow]
  | k + 1, U, hUnd, hkU, J, hJU, B, hBk => by
      let B' := (B.erase 0).image (· - 1)
      have hB'_card : B'.card = if 0 ∈ B then B.card - 1 else B.card := by
        dsimp only [B']
        rw [Finset.card_image_of_injOn (fun x hx y hy _ => by
          have := (Finset.mem_erase.mp hx).1; have := (Finset.mem_erase.mp hy).1; omega)]
        by_cases h0 : 0 ∈ B <;> simp [h0, Finset.card_erase_of_mem]
      have hB'_lt : ∀ j ∈ B', j < k := fun j hj => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        have := hBk i (Finset.mem_erase.mp hi).2; have := (Finset.mem_erase.mp hi).1; omega
      have hB_le : B.card ≤ k + 1 :=
        le_trans (Finset.card_le_card fun i hi => Finset.mem_range.mpr (hBk i hi)) (Finset.card_range (k + 1)).le
      have hsplit : ∀ (a : α) (ys : List α), ys ∈ injLists k (U.erase a) →
          (allAtIn J B (a :: ys) =
            decide ((0 ∈ B → a ∈ J) ∧ (∀ j ∈ B', match ys[j]? with | some x => x ∈ J | none => False))) := by
        intro a ys _; apply Bool.eq_iff_iff.mpr; simp only [allAtIn, decide_eq_true_eq]; constructor
        · intro hall; refine ⟨fun h0 => by simpa using hall 0 h0, fun j hj => ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; have hi' := Finset.mem_erase.mp hi
          have h1 := hall i hi'.2; rwa [show i = (i - 1) + 1 by omega, List.getElem?_cons_succ] at h1
        · rintro ⟨h0, hrest⟩ i hi; cases i with
          | zero => exact h0 hi
          | succ j => exact hrest j (Finset.mem_image.mpr ⟨j + 1, Finset.mem_erase.mpr ⟨by omega, hi⟩, rfl⟩)
      have hfilt_flat : ((injLists (k + 1) U).filter (allAtIn J B)).length =
          (U.map fun a => ((injLists k (U.erase a)).filter fun ys => allAtIn J B (a :: ys)).length).sum := by
        rw [injLists, List.filter_flatMap, List.length_flatMap]; congr 1
        refine List.map_congr_left fun a _ => ?_; rw [List.filter_map, List.length_map]; rfl
      rw [hfilt_flat]
      have hterm : ∀ a ∈ U, ((injLists k (U.erase a)).filter fun ys => allAtIn J B (a :: ys)).length =
          if 0 ∈ B then
            if a ∈ J then fallPow (J.card - 1) (B.card - 1) * fallPow (U.length - B.card) (k + 1 - B.card)
            else 0
          else (if a ∈ J then fallPow (J.card - 1) B.card else fallPow J.card B.card) *
              fallPow (U.length - 1 - B.card) (k - B.card) := fun a haU => by
        have ha_len : (U.erase a).length = U.length - 1 := List.length_erase_of_mem haU
        have hJ'_sub : (if a ∈ J then J.erase a else J) ⊆ (U.erase a).toFinset := fun x hx => by
          rw [List.mem_toFinset]; refine (List.Nodup.mem_erase_iff hUnd).mpr ⟨?_, ?_⟩
          · split_ifs at hx with haJ; exact (Finset.mem_erase.mp hx).1; exact fun h => haJ (h ▸ hx)
          · rw [← List.mem_toFinset]; apply hJU; split_ifs at hx; exact Finset.mem_of_mem_erase hx; exact hx
        have ih := injLists_filter_length k (U.erase a) (hUnd.erase a) (by omega)
          (if a ∈ J then J.erase a else J) hJ'_sub B' hB'_lt
        have hcong : (0 ∈ B → a ∈ J) →
            ((injLists k (U.erase a)).filter fun ys => allAtIn J B (a :: ys)).length =
              ((injLists k (U.erase a)).filter (allAtIn (if a ∈ J then J.erase a else J) B')).length := fun h0 => by
          congr 1; refine List.filter_congr fun ys hys => ?_
          rw [hsplit a ys hys, allAtIn]; simp only [eq_true h0, true_and]; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          have ha_ny : a ∉ ys := fun h =>
            (List.Nodup.mem_erase_iff hUnd).mp ((injLists_props k (U.erase a) (hUnd.erase a) hys).2.2 a h) |>.1 rfl
          constructor
          · intro hall j hj; cases hget : ys[j]? with
            | none => have := hall j hj; simp [hget] at this
            | some x =>
                have hxJ := hall j hj; simp only [hget] at hxJ ⊢
                split_ifs
                · exact Finset.mem_erase.mpr ⟨fun h => ha_ny (h ▸ List.mem_of_getElem? hget), hxJ⟩
                · exact hxJ
          · intro hall j hj; cases hget : ys[j]? with
            | none => have := hall j hj; simp [hget] at this
            | some x =>
                have hxJ := hall j hj; simp only [hget] at hxJ ⊢
                split_ifs at hxJ
                · exact Finset.mem_of_mem_erase hxJ
                · exact hxJ
        by_cases h0 : 0 ∈ B <;> by_cases haJ : a ∈ J
        · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
          rw [hcong (fun _ => haJ)]; simp only [h0, haJ, ↓reduceIte] at ih ⊢
          rw [ih, hB'_card]; simp only [h0, ↓reduceIte, ha_len, Finset.card_erase_of_mem haJ]
          rw [show U.length - 1 - (B.card - 1) = U.length - B.card by omega,
            show k - (B.card - 1) = k + 1 - B.card by omega]
        · simp only [h0, haJ, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro ys hys; rw [hsplit a ys hys]; simp [h0, haJ]
        · rw [hcong (fun h => absurd h h0)]; simp only [h0, ↓reduceIte, haJ] at ih ⊢
          rw [ih, hB'_card]; simp [h0, ha_len, Finset.card_erase_of_mem haJ]
        · rw [hcong (fun h => absurd h h0)]; simp only [h0, ↓reduceIte, haJ] at ih ⊢
          rw [ih, hB'_card]; simp [h0, ha_len]
      rw [congrArg List.sum (List.map_congr_left hterm), list_sum_map_toFinset U hUnd]
      have heq_len : U.toFinset.card = U.length := List.toFinset_card_of_nodup hUnd
      by_cases h0 : 0 ∈ B
      · simp only [h0, ↓reduceIte]; rw [← Finset.sum_sdiff hJU]
        have hz : ∑ x ∈ U.toFinset \ J, (if x ∈ J then
            fallPow (J.card - 1) (B.card - 1) * fallPow (U.length - B.card) (k + 1 - B.card) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by simp [(Finset.mem_sdiff.mp hx).2]
        have h1 : ∑ x ∈ J, (if x ∈ J then
            fallPow (J.card - 1) (B.card - 1) * fallPow (U.length - B.card) (k + 1 - B.card) else 0) =
            J.card * (fallPow (J.card - 1) (B.card - 1) * fallPow (U.length - B.card) (k + 1 - B.card)) := by
          rw [show (∑ x ∈ J, if x ∈ J then
              fallPow (J.card - 1) (B.card - 1) * fallPow (U.length - B.card) (k + 1 - B.card) else 0) =
              ∑ _x ∈ J, fallPow (J.card - 1) (B.card - 1) * fallPow (U.length - B.card) (k + 1 - B.card) from
            Finset.sum_congr rfl fun x hx => by simp [hx], Finset.sum_const, smul_eq_mul]
        rw [hz, zero_add, h1, ← Nat.mul_assoc, ← fallPow_succ_left, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨0, h0⟩)]
      · simp only [h0, ↓reduceIte]; rw [← Finset.sum_sdiff hJU]
        have h1 : ∑ x ∈ J, (if x ∈ J then fallPow (J.card - 1) B.card else fallPow J.card B.card) *
            fallPow (U.length - 1 - B.card) (k - B.card) =
            J.card * fallPow (J.card - 1) B.card * fallPow (U.length - 1 - B.card) (k - B.card) := by
          rw [show (∑ x ∈ J, (if x ∈ J then fallPow (J.card - 1) B.card else fallPow J.card B.card) *
              fallPow (U.length - 1 - B.card) (k - B.card)) =
              ∑ _x ∈ J, fallPow (J.card - 1) B.card * fallPow (U.length - 1 - B.card) (k - B.card) from
            Finset.sum_congr rfl fun x hx => by simp [hx], Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
        have h2 : ∑ x ∈ U.toFinset \ J, (if x ∈ J then fallPow (J.card - 1) B.card else fallPow J.card B.card) *
            fallPow (U.length - 1 - B.card) (k - B.card) =
            (U.length - J.card) * fallPow J.card B.card * fallPow (U.length - 1 - B.card) (k - B.card) := by
          rw [show (∑ x ∈ U.toFinset \ J, (if x ∈ J then fallPow (J.card - 1) B.card else fallPow J.card B.card) *
              fallPow (U.length - 1 - B.card) (k - B.card)) =
              ∑ _x ∈ U.toFinset \ J, fallPow J.card B.card * fallPow (U.length - 1 - B.card) (k - B.card) from
            Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_sdiff.mp hx).2],
            Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hJU, heq_len, Nat.mul_assoc]
        rw [h1, h2, ← Nat.add_mul, add_comm ((U.length - J.card) * fallPow J.card B.card),
          ← fallPow_succ_left]
        have hsum_coef : fallPow J.card (B.card + 1) + (U.length - J.card) * fallPow J.card B.card =
            fallPow J.card B.card * (U.length - B.card) := by
          by_cases hBJ : B.card ≤ J.card
          · have hJU' : J.card ≤ U.length := by rw [← heq_len]; exact Finset.card_le_card hJU
            rw [fallPow]; zify [hBJ, hJU', le_trans hBJ hJU']; ring
          · have hlt : J.card < B.card := by omega
            rw [fallPow_eq_fact_mul_choose J.card B.card, fallPow_eq_fact_mul_choose J.card (B.card + 1),
              Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [hsum_coef, Nat.mul_assoc]; congr 1
        have hBk' : B.card ≤ k := le_trans (Finset.card_le_card fun i hi =>
          Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h => h0 (h ▸ hi), hBk i hi⟩) (by simp)
        rw [show U.length - 1 - B.card = U.length - B.card - 1 by omega,
          show k + 1 - B.card = (k - B.card) + 1 by omega, fallPow_succ_left]

private def foldN {n : Nat} (hn : 0 < n) (y : Fin (n + 1)) : Fin n :=
  if hy : y.val < n then ⟨y.val, hy⟩ else ⟨0, hn⟩

private def permLists (m : Nat) : List (List (Fin m)) := injLists m (List.finRange m)

private def graphTuples (n : Nat) : List (List (List (Fin (n + 1)))) :=
  allTuples (permLists (n + 1)) 12

private def tupleToGraph {n : Nat} (hn : 0 < n) (σs : List (List (Fin (n + 1)))) :
    BipartitePHPGraph (n + 1) n where
  adj i j := decide (∃ k : Fin 12, foldN hn ((σs.getD k.val []).getD i.val ⟨0, Nat.succ_pos n⟩) = j)

private theorem tupleToGraph_left_deg {n : Nat} (hn : 0 < n)
    (σs : List (List (Fin (n + 1)))) (i : Fin (n + 1)) :
    (phpToBipartiteGraph (tupleToGraph hn σs) i).card ≤ 12 := by
  have hsub : phpToBipartiteGraph (tupleToGraph hn σs) i ⊆
      (Finset.univ : Finset (Fin 12)).image fun k =>
        foldN hn ((σs.getD k.val []).getD i.val ⟨0, Nat.succ_pos n⟩) := fun j hj => by
    obtain ⟨k, hk⟩ := of_decide_eq_true (Finset.mem_filter.mp hj).2
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))

private theorem tupleToGraph_maxDegree {n : Nat} (hn : 0 < n)
    {σs : List (List (Fin (n + 1)))} (hσ : σs ∈ graphTuples n) :
    (tupleToGraph hn σs).MaxDegree 24 := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [← card_phpToBipartiteGraph_eq]
    exact le_trans (tupleToGraph_left_deg hn σs i) (by decide)
  · rw [← List.toFinset_card_of_nodup ((tupleToGraph hn σs).holeEdges_nodup j)]
    have hmap : ((tupleToGraph hn σs).holeEdges j).toFinset.card ≤
        (Finset.univ.filter fun i : Fin (n + 1) => (tupleToGraph hn σs).adj i j = true).card :=
      Finset.card_le_card_of_injOn (fun e => (tupleToGraph hn σs).src e)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((BipartitePHPGraph.mem_holeEdges_iff _ j e).mp (List.mem_toFinset.mp he)) ▸
            (tupleToGraph hn σs).adj_src_dst e⟩)
        (fun e₁ he₁ e₂ he₂ hs => (tupleToGraph hn σs).src_dst_inj hs
          (((BipartitePHPGraph.mem_holeEdges_iff _ j e₁).mp (List.mem_toFinset.mp he₁)).trans
            ((BipartitePHPGraph.mem_holeEdges_iff _ j e₂).mp (List.mem_toFinset.mp he₂)).symm))
    refine le_trans hmap ?_
    have hσ_spec := (mem_allTuples_iff (permLists (n + 1)) 12 σs).mp hσ
    let decode : Fin 12 × Bool → Fin (n + 1) := fun kb =>
      let y : Fin (n + 1) := if kb.2 then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else ⟨n, Nat.lt_succ_self n⟩
      match (σs.getD kb.1.val []).findIdx? (· == y) with
      | some idx => if h : idx < n + 1 then ⟨idx, h⟩ else ⟨0, Nat.succ_pos n⟩
      | none => ⟨0, Nat.succ_pos n⟩
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) => (tupleToGraph hn σs).adj i j = true) ⊆
        (Finset.univ : Finset (Fin 12 × Bool)).image decode := fun i hi => by
      obtain ⟨k, hk⟩ := of_decide_eq_true (Finset.mem_filter.mp hi).2
      have hmemk : σs.getD k.val [] ∈ permLists (n + 1) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hσ_spec.1]; exact k.isLt), Option.getD_some]
        exact hσ_spec.2 _ (List.getElem_mem _)
      have hp := injLists_props (n + 1) (List.finRange (n + 1)) (List.nodup_finRange _) hmemk
      let p := σs.getD k.val []; have hil : i.val < p.length := by rw [hp.1]; exact i.isLt
      let y := p.getD i.val ⟨0, Nat.succ_pos n⟩
      have hy_eq : y = p[i.val]'hil := by
        dsimp only [y]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
      have hy_val : y = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∨ y = ⟨n, Nat.lt_succ_self n⟩ := by
        change foldN hn y = j at hk; dsimp only [foldN] at hk
        split_ifs at hk with hyn
        · left; exact Fin.ext (@congrArg (Fin n) Nat _ _ Fin.val hk)
        · right; exact Fin.ext (by
            have h1 : y.val < n + 1 := y.isLt; have h2 : ¬ y.val < n := hyn; change y.val = n; omega)
      have hfind : p.findIdx? (· == y) = some i.val := by
        rw [List.findIdx?_eq_some_iff_getElem]; refine ⟨hil, by rw [← hy_eq]; simp, fun t ht hty => ?_⟩
        have heq : (⟨t, lt_trans ht hil⟩ : Fin p.length) = ⟨i.val, hil⟩ :=
          List.nodup_iff_injective_getElem.mp hp.2.1 ((beq_iff_eq.mp hty).trans hy_eq)
        exact Nat.ne_of_lt ht (congrArg Fin.val heq)
      rcases hy_val with htrue | hfalse
      · refine Finset.mem_image.mpr ⟨(k, true), Finset.mem_univ _, ?_⟩
        have harg : (if (k, true).2 = true then (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))
            else ⟨n, Nat.lt_succ_self n⟩) = y := by rw [htrue]; simp
        dsimp only [decode]; rw [harg, hfind]; dsimp only; split_ifs with hlt; rfl; exact absurd i.isLt hlt
      · refine Finset.mem_image.mpr ⟨(k, false), Finset.mem_univ _, ?_⟩
        have harg : (if (k, false).2 = true then (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))
            else ⟨n, Nat.lt_succ_self n⟩) = y := by rw [hfalse]; simp
        dsimp only [decode]; rw [harg, hfind]; dsimp only; split_ifs with hlt; rfl; exact absurd i.isLt hlt
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by decide))

private theorem filter_all_mem_allTuples_length {α : Type} (xs : List α) (p : α → Bool) :
    ∀ k : Nat, ((allTuples xs k).filter fun ys => ys.all p).length = (xs.filter p).length ^ k
  | 0 => by rw [allTuples, List.filter_cons]; simp
  | k + 1 => by
      simp only [allTuples, List.filter_flatMap, List.length_flatMap, List.filter_map,
        Function.comp_def, List.length_map, List.all_cons, Nat.pow_succ]
      have hterm : ∀ a ∈ xs, ((allTuples xs k).filter fun ys => p a && ys.all p).length =
          if p a then (xs.filter p).length ^ k else 0 := fun a _ => by
        by_cases ha : p a
        · simp only [ha, Bool.true_and, ↓reduceIte]; exact filter_all_mem_allTuples_length xs p k
        · simp [ha]
      rw [congrArg List.sum (List.map_congr_left hterm)]
      generalize (xs.filter p).length ^ k = c
      clear hterm; induction xs with
      | nil => simp
      | cons a xs ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases ha : p a
          · simp only [ha, ↓reduceIte, List.length_cons, ih]; ring
          · simp only [ha, Bool.false_eq_true, ↓reduceIte, zero_add, ih]

private theorem exists_good_graphTuple (n : Nat) (hn : 1000 ≤ n) :
    ∃ σs ∈ graphTuples n,
      ∀ S : Finset (Fin (n + 1)), 1 ≤ S.card → S.card ≤ n / 1000 →
        8 * S.card < ((phpToBipartiteGraph (tupleToGraph (by omega) σs)).nhbd S).card := by
  have hn0 : 0 < n := by omega
  let Ω := (fallPow (n + 1) (n + 1)) ^ 12
  have hΩ_eq : (graphTuples n).length = Ω := by
    rw [graphTuples, allTuples_length, permLists, injLists_length _ _ (List.nodup_finRange _), List.length_finRange]
  have hΩ_pos : 0 < Ω := by
    dsimp only [Ω]; rw [fallPow_eq_fact_mul_choose, Nat.choose_self, Nat.mul_one]
    exact Nat.pow_pos (Nat.factorial_pos _)
  let foldPre : Finset (Fin n) → Finset (Fin (n + 1)) := fun J => Finset.univ.filter fun y => foldN hn0 y ∈ J
  have hfp_card : ∀ J : Finset (Fin n), (foldPre J).card ≤ J.card + 1 := fun J => by
    have hsub : foldPre J ⊆ (J.image fun j : Fin n => (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1))) ∪
        {⟨n, Nat.lt_succ_self n⟩} := fun y hy => by
      have hyJ := (Finset.mem_filter.mp hy).2
      dsimp only [foldN] at hyJ; split_ifs at hyJ with hyn
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨y.val, hyn⟩, hyJ, by ext; rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (Fin.ext (by have := y.isLt; simp; omega)))
    exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add Finset.card_image_le (by simp)))
  let badAtLevel (s : Nat) : List (List (List (Fin (n + 1)))) :=
    (subsetsOfLen s (List.finRange (n + 1))).flatMap fun S =>
      (subsetsOfLen (8 * s) (List.finRange n)).flatMap fun J =>
        (graphTuples n).filter fun σs => σs.all (allAtIn (foldPre J.toFinset) (S.toFinset.image Fin.val))
  have hbad_le : ∀ s : Nat, 1 ≤ s → 1000 * s ≤ n → 2 ^ s * (badAtLevel s).length ≤ Ω := fun s hs hsn => by
    have hsingle : ∀ (S : List (Fin (n + 1))) (J : List (Fin n)),
        S ∈ subsetsOfLen s (List.finRange (n + 1)) → J ∈ subsetsOfLen (8 * s) (List.finRange n) →
        ((graphTuples n).filter fun σs => σs.all (allAtIn (foldPre J.toFinset) (S.toFinset.image Fin.val))).length ≤
        (fallPow (9 * s) s * fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := fun S J hS hJ => by
      have hS_spec := (mem_subsetsOfLen_iff s (List.finRange (n + 1)) S).mp hS
      have hJ_spec := (mem_subsetsOfLen_iff (8 * s) (List.finRange n) J).mp hJ
      have hSnd := nodup_of_sublist' hS_spec.2 (List.nodup_finRange _)
      have hJnd := nodup_of_sublist' hJ_spec.2 (List.nodup_finRange _)
      rw [graphTuples, filter_all_mem_allTuples_length, permLists,
        injLists_filter_length (n + 1) (List.finRange (n + 1)) (List.nodup_finRange _)
          (by simp) (foldPre J.toFinset) (fun x _ => by simp) (S.toFinset.image Fin.val)
          (fun i hi => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi; simp [v.isLt])]
      refine Nat.pow_le_pow_left ?_ 12
      have hB_card : (S.toFinset.image Fin.val).card = s := by
        rw [Finset.card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup hSnd, hS_spec.1]
      have hfp : (foldPre J.toFinset).card ≤ 9 * s := by
        have := hfp_card J.toFinset; rw [List.toFinset_card_of_nodup hJnd, hJ_spec.1] at this; omega
      rw [hB_card, List.length_finRange]; exact Nat.mul_le_mul_right _ (fallPow_le_of_le hfp _)
    have hlen_bad : (badAtLevel s).length ≤
        Nat.choose (n + 1) s * Nat.choose n (8 * s) *
          (fallPow (9 * s) s * fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := by
      dsimp only [badAtLevel]; rw [List.length_flatMap]
      have h1 : ∀ S ∈ subsetsOfLen s (List.finRange (n + 1)),
          ((subsetsOfLen (8 * s) (List.finRange n)).flatMap fun J =>
            (graphTuples n).filter fun σs =>
              σs.all (allAtIn (foldPre J.toFinset) (S.toFinset.image Fin.val))).length ≤
          Nat.choose n (8 * s) * (fallPow (9 * s) s * fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := fun S hS => by
        rw [List.length_flatMap]
        refine le_trans (list_sum_map_le_mul _ _ _ fun J hJ => hsingle S J hS hJ) ?_
        rw [subsetsOfLen_length, List.length_finRange, Nat.mul_comm]
      refine le_trans (list_sum_map_le_mul _ _ _ h1) ?_
      rw [subsetsOfLen_length, List.length_finRange, Nat.mul_comm, Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_left (2 ^ s) hlen_bad) ?_
    have hΩ_fac : Ω = (fallPow (n + 1) s * fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := by
      dsimp only [Ω]; rw [← fallPow_add (n + 1) s (n + 1 - s), Nat.add_sub_cancel' (by omega)]
    rw [hΩ_fac]
    suffices hred : 2 ^ s * Nat.choose (n + 1) s * Nat.choose n (8 * s) * (fallPow (9 * s) s) ^ 12 ≤
        (fallPow (n + 1) s) ^ 12 by
      calc 2 ^ s * (Nat.choose (n + 1) s * Nat.choose n (8 * s) *
              (fallPow (9 * s) s * fallPow (n + 1 - s) (n + 1 - s)) ^ 12)
          = (2 ^ s * Nat.choose (n + 1) s * Nat.choose n (8 * s) * (fallPow (9 * s) s) ^ 12) *
              (fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := by rw [Nat.mul_pow]; ring
        _ ≤ (fallPow (n + 1) s) ^ 12 * (fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := Nat.mul_le_mul_right _ hred
        _ = (fallPow (n + 1) s * fallPow (n + 1 - s) (n + 1 - s)) ^ 12 := (Nat.mul_pow _ _ 12).symm
    have hrat := Nat.pow_le_pow_left (fallPow_mul_pow_le (show 9 * s ≤ n + 1 by omega) s) 12
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hrat
    simp only [Nat.mul_comm s 12] at hrat
    have hc1 := choose_mul_self_pow_le (n + 1) s
    have hc2 : Nat.choose n (8 * s) * (8 * s) ^ (8 * s) ≤ (3 * (n + 1)) ^ (8 * s) :=
      le_trans (choose_mul_self_pow_le n (8 * s)) (Nat.pow_le_pow_left (by omega) _)
    have hpos : 0 < s ^ s * (8 * s) ^ (8 * s) * (n + 1) ^ (12 * s) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hs) (Nat.pow_pos (by omega))) (Nat.pow_pos (Nat.succ_pos n))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    have hconst : (2 * 3 ^ 9 * 9 ^ 12) ^ s * s ^ (3 * s) ≤ 8 ^ (8 * s) * (n + 1) ^ (3 * s) := by
      have hs_pow := Nat.pow_le_pow_left (show 2 * 3 ^ 9 * 9 ^ 12 ≤ 8 ^ 8 * 1000 ^ 3 by decide) s
      rw [Nat.mul_pow (8 ^ 8) (1000 ^ 3) s, ← Nat.pow_mul 8 8 s, ← Nat.pow_mul 1000 3 s] at hs_pow
      have h1000s : 1000 ^ (3 * s) * s ^ (3 * s) ≤ (n + 1) ^ (3 * s) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      calc (2 * 3 ^ 9 * 9 ^ 12) ^ s * s ^ (3 * s)
          ≤ (8 ^ (8 * s) * 1000 ^ (3 * s)) * s ^ (3 * s) := Nat.mul_le_mul_right _ hs_pow
        _ = 8 ^ (8 * s) * (1000 ^ (3 * s) * s ^ (3 * s)) := by ring
        _ ≤ 8 ^ (8 * s) * (n + 1) ^ (3 * s) := Nat.mul_le_mul_left _ h1000s
    have h3 : 3 ^ s * 3 ^ (8 * s) = 3 ^ (9 * s) := by rw [← Nat.pow_add, show s + 8 * s = 9 * s by omega]
    have hn1 : (n + 1) ^ s * (n + 1) ^ (8 * s) = (n + 1) ^ (9 * s) := by
      rw [← Nat.pow_add, show s + 8 * s = 9 * s by omega]
    have hs1 : s ^ (3 * s) * s ^ (9 * s) = s ^ (12 * s) := by
      rw [← Nat.pow_add, show 3 * s + 9 * s = 12 * s by omega]
    have hn2 : (n + 1) ^ (3 * s) * (n + 1) ^ (9 * s) = (n + 1) ^ (12 * s) := by
      rw [← Nat.pow_add, show 3 * s + 9 * s = 12 * s by omega]
    have hs2 : s ^ s * s ^ (8 * s) = s ^ (9 * s) := by rw [← Nat.pow_add, show s + 8 * s = 9 * s by omega]
    calc (2 ^ s * Nat.choose (n + 1) s * Nat.choose n (8 * s) * (fallPow (9 * s) s) ^ 12) *
          (s ^ s * (8 * s) ^ (8 * s) * (n + 1) ^ (12 * s))
        = 2 ^ s * (Nat.choose (n + 1) s * s ^ s) * (Nat.choose n (8 * s) * (8 * s) ^ (8 * s)) *
            ((fallPow (9 * s) s) ^ 12 * (n + 1) ^ (12 * s)) := by ring
      _ ≤ 2 ^ s * (3 * (n + 1)) ^ s * (3 * (n + 1)) ^ (8 * s) *
            ((9 * s) ^ (12 * s) * (fallPow (n + 1) s) ^ 12) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hc2) hrat
      _ = ((2 * 3 ^ 9 * 9 ^ 12) ^ s * s ^ (3 * s)) *
            (s ^ (9 * s) * (n + 1) ^ (9 * s) * (fallPow (n + 1) s) ^ 12) := by
          simp only [Nat.mul_pow, ← Nat.pow_mul]
          calc 2 ^ s * (3 ^ s * (n + 1) ^ s) * (3 ^ (8 * s) * (n + 1) ^ (8 * s)) *
                (9 ^ (12 * s) * s ^ (12 * s) * (fallPow (n + 1) s) ^ 12)
              = 2 ^ s * (3 ^ s * 3 ^ (8 * s)) * ((n + 1) ^ s * (n + 1) ^ (8 * s)) *
                  9 ^ (12 * s) * s ^ (12 * s) * (fallPow (n + 1) s) ^ 12 := by ring
            _ = 2 ^ s * 3 ^ (9 * s) * (n + 1) ^ (9 * s) * 9 ^ (12 * s) *
                  (s ^ (3 * s) * s ^ (9 * s)) * (fallPow (n + 1) s) ^ 12 := by rw [h3, hn1, hs1]
            _ = _ := by ring
      _ ≤ (8 ^ (8 * s) * (n + 1) ^ (3 * s)) *
            (s ^ (9 * s) * (n + 1) ^ (9 * s) * (fallPow (n + 1) s) ^ 12) := Nat.mul_le_mul_right _ hconst
      _ = (fallPow (n + 1) s) ^ 12 * (s ^ s * (8 * s) ^ (8 * s) * (n + 1) ^ (12 * s)) := by
          rw [Nat.mul_pow 8 s (8 * s)]
          calc 8 ^ (8 * s) * (n + 1) ^ (3 * s) * (s ^ (9 * s) * (n + 1) ^ (9 * s) * (fallPow (n + 1) s) ^ 12)
              = 8 ^ (8 * s) * ((n + 1) ^ (3 * s) * (n + 1) ^ (9 * s)) *
                  s ^ (9 * s) * (fallPow (n + 1) s) ^ 12 := by ring
            _ = 8 ^ (8 * s) * (n + 1) ^ (12 * s) * (s ^ s * s ^ (8 * s)) *
                  (fallPow (n + 1) s) ^ 12 := by rw [hn2, ← hs2]
            _ = _ := by ring
  let K := n / 1000; let allBad := (List.range K).flatMap fun i => badAtLevel (i + 1)
  have hsum_bad : 2 ^ K * allBad.length ≤ (2 ^ K - 1) * Ω := by
    have hbd : ∀ m ≤ K, 2 ^ m * ((List.range m).map fun i => (badAtLevel (i + 1)).length).sum ≤ (2 ^ m - 1) * Ω := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
            Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]
          have h1 := Nat.mul_le_mul_left 2 (ih (Nat.le_of_succ_le hm))
          have hmK : m + 1 ≤ n / 1000 := hm
          have h2 := hbad_le (m + 1) (by omega) (by omega); have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
          rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2] at h2
          calc 2 * 2 ^ m * (((List.range m).map fun i => (badAtLevel (i + 1)).length).sum +
                  (badAtLevel (m + 1)).length)
              = 2 * (2 ^ m * ((List.range m).map fun i => (badAtLevel (i + 1)).length).sum) +
                  2 * 2 ^ m * (badAtLevel (m + 1)).length := by ring
            _ ≤ 2 * ((2 ^ m - 1) * Ω) + Ω := Nat.add_le_add h1 h2
            _ = (2 * 2 ^ m - 1) * Ω := by
                rw [show 2 * ((2 ^ m - 1) * Ω) + Ω = (2 * (2 ^ m - 1) + 1) * Ω by ring,
                  show 2 * (2 ^ m - 1) + 1 = 2 * 2 ^ m - 1 by omega]
    simpa only [allBad, List.length_flatMap, Function.comp_def] using hbd K le_rfl
  have hlt : allBad.length < (graphTuples n).length := by
    rw [hΩ_eq]; have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    by_contra hnot; push Not at hnot
    have h1' : 2 ^ K * Ω ≤ (2 ^ K - 1) * Ω := le_trans (Nat.mul_le_mul_left _ hnot) hsum_bad
    have h2' : (2 ^ K - 1) * Ω + Ω = 2 ^ K * Ω := by
      calc (2 ^ K - 1) * Ω + Ω = (2 ^ K - 1 + 1) * Ω := by ring
        _ = 2 ^ K * Ω := by rw [Nat.sub_add_cancel h1]
    omega
  have hgt_nd : (graphTuples n).Nodup := allTuples_nodup (injLists_nodup (n + 1) _ (List.nodup_finRange _)) 12
  obtain ⟨σs, hσ, hnot⟩ := exists_mem_not_mem_of_length_lt (graphTuples n) allBad hgt_nd hlt
  refine ⟨σs, hσ, fun S hS1 hSK => ?_⟩; by_contra hnh; push Not at hnh
  have h8S : 8 * S.card ≤ n := by omega
  obtain ⟨extra, hex_sub, hex_card⟩ := Finset.exists_subset_card_eq
    (show 8 * S.card - ((phpToBipartiteGraph (tupleToGraph hn0 σs)).nhbd S).card ≤
      (Finset.univ \ (phpToBipartiteGraph (tupleToGraph hn0 σs)).nhbd S).card by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  let J := (phpToBipartiteGraph (tupleToGraph hn0 σs)).nhbd S ∪ extra
  have hJ_card : J.card = 8 * S.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp (hex_sub hx2)).2 hx1), hex_card]; omega
  obtain ⟨SL, hSL, hSL_eq⟩ := exists_mem_subsetsOfLen_of_toFinset (List.finRange (n + 1)) (List.nodup_finRange _)
    S (fun x _ => by simp)
  obtain ⟨JL, hJL, hJL_eq⟩ := exists_mem_subsetsOfLen_of_toFinset (List.finRange n) (List.nodup_finRange _)
    J (fun x _ => by simp)
  rw [hJ_card] at hJL
  have hbad_mem : σs ∈ allBad := by
    refine List.mem_flatMap.mpr ⟨S.card - 1, List.mem_range.mpr (by omega), ?_⟩
    rw [show S.card - 1 + 1 = S.card by omega]
    refine List.mem_flatMap.mpr ⟨SL, hSL, List.mem_flatMap.mpr ⟨JL, hJL, List.mem_filter.mpr ⟨hσ, ?_⟩⟩⟩
    rw [List.all_eq_true]; intro p hp; simp only [allAtIn, decide_eq_true_eq]; intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi; rw [hSL_eq] at hu
    have hk_ex : ∃ k : Fin 12, σs.getD k.val [] = p := by
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hp
      have hlen : σs.length = 12 := ((mem_allTuples_iff (permLists (n + 1)) 12 σs).mp hσ).1
      exact ⟨⟨k, by omega⟩, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, hk_eq]⟩
    obtain ⟨k, rfl⟩ := hk_ex
    have hp_mem : σs.getD k.val [] ∈ permLists (n + 1) := by
      have hm := (mem_allTuples_iff (permLists (n + 1)) 12 σs).mp hσ
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hm.1]; exact k.isLt), Option.getD_some]
      exact hm.2 _ (List.getElem_mem _)
    have hp_len := (injLists_props (n + 1) (List.finRange (n + 1)) (List.nodup_finRange _) hp_mem).1
    rw [List.getElem?_eq_getElem (by rw [hp_len]; exact u.isLt)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hJL_eq]; apply Finset.mem_union_left; rw [mem_nhbd_iff]; refine ⟨u, hu, ?_⟩
    dsimp only [phpToBipartiteGraph, tupleToGraph]
    rw [Finset.mem_filter, decide_eq_true_eq]; refine ⟨Finset.mem_univ _, k, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hp_len]; exact u.isLt), Option.getD_some]
  exact hnot hbad_mem

/-- Explicit bounded-degree `(n / 1000, 12, 4)`-boundary expander `BipartitePHPGraph (n + 1) n`
(`MaxDegree 24`, left degree `≤ 12`, right degree `≤ 24`) for all `n ≥ 1000`. -/
noncomputable def explicitBoundaryGraph (n : Nat) (hn : 1000 ≤ n) : BipartitePHPGraph (n + 1) n :=
  tupleToGraph (by omega) (Classical.choose (exists_good_graphTuple n hn))

/-- `explicitBoundaryGraph n hn` has `MaxDegree 24` (`left deg ≤ 12`, `right deg ≤ 24`). -/
theorem explicitBoundaryGraph_maxDegree (n : Nat) (hn : 1000 ≤ n) :
    (explicitBoundaryGraph n hn).MaxDegree 24 :=
  tupleToGraph_maxDegree (by omega) (Classical.choose_spec (exists_good_graphTuple n hn)).1

/-- Left degree in `phpToBipartiteGraph (explicitBoundaryGraph n hn)` is at most `12`. -/
theorem explicitBoundaryGraph_left_deg (n : Nat) (hn : 1000 ≤ n) (i : Fin (n + 1)) :
    (phpToBipartiteGraph (explicitBoundaryGraph n hn) i).card ≤ 12 :=
  tupleToGraph_left_deg (by omega) _ i

/-- `phpToBipartiteGraph (explicitBoundaryGraph n hn)` is an `(n / 1000, 12, 4)`-boundary expander. -/
theorem explicitBoundaryGraph_isExpander (n : Nat) (hn : 1000 ≤ n) :
    IsBipartiteBoundaryExpander (phpToBipartiteGraph (explicitBoundaryGraph n hn)) (n / 1000) 12 4 := by
  refine ⟨explicitBoundaryGraph_left_deg n hn, fun S hS => ?_⟩
  by_cases hS0 : S = ∅
  · subst hS0; simp [boundary_empty]
  · have hnh := (Classical.choose_spec (exists_good_graphTuple n hn)).2 S
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)) hS
    change 8 * S.card < ((phpToBipartiteGraph (explicitBoundaryGraph n hn)).nhbd S).card at hnh
    have h2m := two_mul_nhbd_le_sum_deg_add_boundary (phpToBipartiteGraph (explicitBoundaryGraph n hn)) S
    have hsum : ∑ i ∈ S, (phpToBipartiteGraph (explicitBoundaryGraph n hn) i).card ≤ 12 * S.card :=
      le_trans (Finset.sum_le_sum fun i _ => explicitBoundaryGraph_left_deg n hn i) (by simp [Nat.mul_comm])
    have h4 : 4 * S.card ≤ ((phpToBipartiteGraph (explicitBoundaryGraph n hn)).boundary S).card := by omega
    exact_mod_cast h4

/-- **Mikša–Nordström (*CCC* '15, Theorem 4.10):** Over **EVERY `[Field F]`** and every
`n ≥ 80000`, `graphFPHPCNF (explicitBoundaryGraph n hn)` is an unsatisfiable constant-width (`≤ 12`)
polynomial-size CNF requiring `PC_F` and `PCR_F` degree `> n / 80000` and `PCR_F` monomial size
`≥ 2 ^ ((n / 80000 - 12) ^ 2 / (96 * (n + 1)))` (`2 ^ (n / 3000000000000) ≤ π.size` for `n ≥ 3 * 10^{12}`). -/
theorem mn15_thm_4_10 (F : Type) [Field F] {n : Nat} (hn : 80000 ≤ n) :
    let hn' : 1000 ≤ n := by omega
    let G := explicitBoundaryGraph n hn'
    (graphFPHPCNF G).Unsatisfiable ∧
    cnfMaxLen (graphFPHPCNF G) ≤ 12 ∧
    G.numEdges ≤ 12 * (n + 1) ∧
    (∀ π : PCProof F ((graphFPHPCNF G).map (clausePoly F)), n / 80000 + 1 ≤ π.deg) ∧
    (∀ π : PCRProof F (graphFPHPCNF G),
      n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 80000 - 12) ^ 2 / (96 * (n + 1))) ≤ π.size) := by
  intro hn' G
  have hexp := explicitBoundaryGraph_isExpander n hn'; have hleft := explicitBoundaryGraph_left_deg n hn'
  let r := n / 1000; let d := n / 80000
  have h2r : 2 ≤ r := by dsimp only [r]; omega
  have hdr : d ≤ r := by dsimp only [r, d]; omega
  have hΔd : 4 * (3 * 12 + 12 ^ 2 * d) ≤ 9 * r := by dsimp only [r, d]; omega
  have hΔ2 : 4 * (12 * 2) ≤ 3 * r := by dsimp only [r]; omega
  have hnumE : G.numEdges ≤ 12 * (n + 1) := by
    have hsub : (Finset.univ : Finset (Fin G.numEdges)) ⊆
        (Finset.univ : Finset (Fin (n + 1))).biUnion fun i => (G.pigeonEdges i).toFinset :=
      fun e _ => Finset.mem_biUnion.mpr ⟨G.src e, Finset.mem_univ _,
        List.mem_toFinset.mpr ((G.mem_pigeonEdges_iff _ _).mpr rfl)⟩
    calc G.numEdges = (Finset.univ : Finset (Fin G.numEdges)).card := by simp
      _ ≤ ((Finset.univ : Finset (Fin (n + 1))).biUnion fun i => (G.pigeonEdges i).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin (n + 1), (G.pigeonEdges i).toFinset.card := Finset.card_biUnion_le
      _ = ∑ i : Fin (n + 1), (phpToBipartiteGraph G i).card := Finset.sum_congr rfl fun i _ => by
          rw [List.toFinset_card_of_nodup (G.pigeonEdges_nodup i), card_phpToBipartiteGraph_eq]
      _ ≤ 12 * (n + 1) := le_trans (Finset.sum_le_sum fun i _ => hleft i) (by simp [Nat.mul_comm])
  have hml : cnfMaxLen (graphFPHPCNF G) ≤ 12 := PNP.PCRMultilinearizationCore.cnfMaxLen_le_of_all fun cl hcl => by
    rcases List.mem_append.mp hcl with h1 | hfunc
    · rcases List.mem_append.mp h1 with htot | hinj
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot; simpa [card_phpToBipartiteGraph_eq] using hleft i
      · obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hinj
        obtain ⟨_, _, _, _, _, rfl⟩ := mem_pairwiseNegClauses_distinct (G.holeEdges_nodup j) hc; simp
    · obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hfunc
      obtain ⟨_, _, _, _, _, rfl⟩ := mem_pairwiseNegClauses_distinct (G.pigeonEdges_nodup i) hc; simp
  refine ⟨graphFPHPCNF_unsat G (Nat.lt_succ_self n), hml, hnumE,
    mn15_thm_3_8 F hexp le_rfl h2r hdr hΔd hΔ2, fun π =>
      ⟨mn15_cor_3_29 F hexp le_rfl h2r hdr hΔd hΔ2 π, ?_⟩⟩
  have hsz := pcr_degree_to_monomial_size_lb (mn15_cor_3_29 F hexp le_rfl h2r hdr hΔd hΔ2) π
  have hexp_le : (n / 80000 - 12) ^ 2 / (96 * (n + 1)) ≤
      (d + 1 - (cnfMaxLen (graphFPHPCNF G) + 1)) ^ 2 / (8 * G.numEdges) := by
    by_cases h0 : 8 * G.numEdges = 0
    · exfalso; have hnil : G.pigeonEdges 0 = [] := by
        cases hpe : G.pigeonEdges 0 with
        | nil => rfl
        | cons e _ => exact Fin.elim0 ((show G.numEdges = 0 by omega) ▸ e)
      have hhd : ((graphFPHPCNF G).map (clausePoly F)).getD 0 0 = 1 := by
        simp [graphFPHPCNF, graphTotalityClauses, List.finRange_succ, hnil, clausePoly]
      let π0 : PCProof F ((graphFPHPCNF G).map (clausePoly F)) :=
        ⟨[.axiomStep 0], by simp only [pcLines, pcLinesAux, pcEvalStep]; rw [hhd]; rfl⟩
      have hdeg0 : π0.deg = 0 := by
        dsimp only [PCProof.deg, π0]
        simp only [pcLines, pcLinesAux, pcEvalStep]; rw [hhd]; simp [polyDeg]
      have hlb0 := mn15_thm_3_8 F hexp le_rfl h2r hdr hΔd hΔ2 π0; dsimp only [d] at hlb0; omega
    · exact le_trans (Nat.div_le_div_left (by omega : 8 * G.numEdges ≤ 96 * (n + 1)) (Nat.pos_of_ne_zero h0))
        (Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2))
  exact le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hsz

end MiksaNordstromSparseFPHP


/-! ## Section 2: Sokolov (`STOC` '20, §§5–6) `Split_x`, `[GHP02]` `SOS_{±1}` Upper Bounds & Separation -/

section SokolovSplitAndGHP

open FourierMLPoly

/-- Split monomial image `S ↦ {xorL v, xorR v : v ∈ S}` under Sokolov's `Split_x` (`XOR_2`) map. -/
def xorSplitSet {n : Nat} (S : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  S.image xorL ∪ S.image xorR

/-- Inverse projection sending `U ⊆ Fin (2 * n)` to the original variables touched by `U`. -/
def xorUnsplitSet {n : Nat} (U : Finset (Fin (2 * n))) : Finset (Fin n) :=
  U.image xorPairOf

private theorem mem_xorSplitSet_iff {n : Nat} (S : Finset (Fin n)) (u : Fin (2 * n)) :
    u ∈ xorSplitSet S ↔ xorPairOf u ∈ S := by
  simp only [xorSplitSet, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · rwa [xorPairOf_xorL]
    · rwa [xorPairOf_xorR]
  · intro hu
    by_cases he : u.val % 2 = 0
    · left; refine ⟨xorPairOf u, hu, Fin.ext ?_⟩; dsimp only [xorL, xorPairOf]; omega
    · right; refine ⟨xorPairOf u, hu, Fin.ext ?_⟩; dsimp only [xorR, xorPairOf]; omega

private theorem xorUnsplitSet_xorSplitSet {n : Nat} (S : Finset (Fin n)) :
    xorUnsplitSet (xorSplitSet S) = S := by
  ext v; simp only [xorUnsplitSet, Finset.mem_image, mem_xorSplitSet_iff]
  exact ⟨fun ⟨_, hu, h⟩ => h ▸ hu, fun hv => ⟨xorL v, by rwa [xorPairOf_xorL], xorPairOf_xorL v⟩⟩

private theorem xorSplitSet_injective {n : Nat} : Function.Injective (@xorSplitSet n) := by
  intro S T h
  have := congrArg xorUnsplitSet h
  rwa [xorUnsplitSet_xorSplitSet, xorUnsplitSet_xorSplitSet] at this

/-- Cardinality doubles under `xorSplitSet`: `|xorSplitSet S| = 2 * |S|`. -/
@[simp] theorem card_xorSplitSet {n : Nat} (S : Finset (Fin n)) :
    (xorSplitSet S).card = 2 * S.card := by
  have hd : Disjoint (S.image xorL) (S.image xorR) :=
    Finset.disjoint_left.mpr fun u h1 h2 => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
      exact xorL_ne_xorR a b hb.symm
  rw [xorSplitSet, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ xorL_injective,
    Finset.card_image_of_injective _ xorR_injective, two_mul]

private theorem xorSplitSet_symmDiff {n : Nat} (S T : Finset (Fin n)) :
    xorSplitSet (symmDiff S T) = symmDiff (xorSplitSet S) (xorSplitSet T) := by
  ext u; simp only [Finset.mem_symmDiff, mem_xorSplitSet_iff]

private theorem xorSplitSet_empty {n : Nat} : xorSplitSet (∅ : Finset (Fin n)) = ∅ := by
  ext u; simp [mem_xorSplitSet_iff]

private theorem xorSplitSet_singleton {n : Nat} (v : Fin n) :
    xorSplitSet ({v} : Finset (Fin n)) = symmDiff {xorL v} {xorR v} := by
  ext u; simp only [xorSplitSet, Finset.image_singleton, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_symmDiff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, xorL_ne_xorR v v⟩
    · exact Or.inr ⟨rfl, xorR_ne_xorL v v⟩
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl

private def xorSplitMLFun {R : Type} [CommRing R] {n : Nat} (p : FourierMLPoly R n) :
    FourierMLPoly R (2 * n) where
  coeff U := if U = xorSplitSet (xorUnsplitSet U) then p.coeff (xorUnsplitSet U) else 0

private theorem xorSplitMLFun_add {R : Type} [CommRing R] {n : Nat} (p q : FourierMLPoly R n) :
    xorSplitMLFun (p + q) = xorSplitMLFun p + xorSplitMLFun q := by
  ext U; dsimp only [xorSplitMLFun, add_coeff]; split_ifs <;> simp

private theorem xorSplitMLFun_smul {R : Type} [CommRing R] {n : Nat} (r : R) (p : FourierMLPoly R n) :
    xorSplitMLFun (r • p) = r • xorSplitMLFun p := by
  ext U; dsimp only [xorSplitMLFun, smul_coeff]; split_ifs <;> simp

private theorem xorSplitMLFun_zero {R : Type} [CommRing R] {n : Nat} :
    xorSplitMLFun (0 : FourierMLPoly R n) = 0 := by
  ext U; dsimp only [xorSplitMLFun, zero_coeff]; split_ifs <;> rfl

private theorem xorSplitMLFun_sum {R : Type} [CommRing R] {n : Nat} {ι : Type*}
    (s : Finset ι) (f : ι → FourierMLPoly R n) :
    xorSplitMLFun (∑ i ∈ s, f i) = ∑ i ∈ s, xorSplitMLFun (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [xorSplitMLFun_zero]
  | @insert a rest ha ih => rw [Finset.sum_insert ha, xorSplitMLFun_add, ih, Finset.sum_insert ha]

private theorem list_sum_flatMap {α β R : Type} [AddCommMonoid R]
    (xs : List α) (f : α → List β) (g : β → R) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem xorSplitMLFun_mono {R : Type} [CommRing R] {n : Nat} (T : Finset (Fin n)) :
    xorSplitMLFun (mono T : FourierMLPoly R n) = mono (xorSplitSet T) := by
  ext U; dsimp only [xorSplitMLFun, mono_coeff]
  split_ifs with hU h1 h2 h2 h2
  · rfl
  · exact absurd (by rw [hU, h1]) h2
  · exact absurd (by rw [h2, xorUnsplitSet_xorSplitSet]) h1
  · rfl
  · exact absurd (by rw [h2, xorUnsplitSet_xorSplitSet]) hU
  · rfl

private theorem xorSplitMLFun_one {R : Type} [CommRing R] {n : Nat} :
    xorSplitMLFun (1 : FourierMLPoly R n) = 1 := by
  have h1 : (1 : FourierMLPoly R n) = mono ∅ := by ext S; simp [one_coeff, mono_coeff]
  have h2 : (1 : FourierMLPoly R (2 * n)) = mono ∅ := by ext S; simp [one_coeff, mono_coeff]
  rw [h1, xorSplitMLFun_mono, xorSplitSet_empty, h2]

private theorem xorSplitMLFun_mul {R : Type} [CommRing R] {n : Nat} (p q : FourierMLPoly R n) :
    xorSplitMLFun (p * q) = xorSplitMLFun p * xorSplitMLFun q := by
  have hxp : ∀ r : FourierMLPoly R n,
      xorSplitMLFun r = ∑ S : Finset (Fin n), r.coeff S • mono (xorSplitSet S) := fun r => by
    conv_lhs => rw [as_sum r]
    rw [xorSplitMLFun_sum]
    refine Finset.sum_congr rfl fun S _ => by rw [xorSplitMLFun_smul, xorSplitMLFun_mono]
  have hmul_sum : p * q = ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
      (p.coeff S * q.coeff T) • mono (symmDiff S T) := by
    conv_lhs => rw [as_sum p, as_sum q]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => by
      rw [smul_mul_smul_comm, mono_mul_mono]
  rw [hmul_sum, xorSplitMLFun_sum]
  conv_rhs => rw [hxp p, hxp q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [xorSplitMLFun_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => by
    rw [xorSplitMLFun_smul, xorSplitMLFun_mono, xorSplitSet_symmDiff, ← mono_mul_mono,
      smul_mul_smul_comm]

/-- Sokolov's `Split_x` (`XOR_2`) `{±1}` algebra homomorphism
`FourierMLPoly R n →ₐ[R] FourierMLPoly R (2 * n)` sending `Y_v ↦ Y_{L,v} · Y_{R,v}`. -/
noncomputable def xorSplitML (R : Type) [CommRing R] (n : Nat) :
    FourierMLPoly R n →ₐ[R] FourierMLPoly R (2 * n) where
  toFun := xorSplitMLFun
  map_one' := xorSplitMLFun_one
  map_mul' := xorSplitMLFun_mul
  map_zero' := xorSplitMLFun_zero
  map_add' := xorSplitMLFun_add
  commutes' r := by
    rw [algebraMap_eq_C, algebraMap_eq_C]
    have hC : ∀ {m : Nat}, (C r : FourierMLPoly R m) = r • (1 : FourierMLPoly R m) := fun {m} => by
      ext S; simp [C_coeff, smul_coeff, one_coeff]
    rw [hC, hC, xorSplitMLFun_smul, xorSplitMLFun_one]

/-- `xorSplitML` maps each variable `var v` to the XOR product `var (xorL v) * var (xorR v)`. -/
@[simp] theorem xorSplitML_var {R : Type} [CommRing R] {n : Nat} (v : Fin n) :
    xorSplitML R n (var v) = var (xorL v) * var (xorR v) := by
  change xorSplitMLFun (mono {v}) = mono {xorL v} * mono {xorR v}
  rw [xorSplitMLFun_mono, mono_mul_mono, xorSplitSet_singleton]

/-- Support of `xorSplitML R n p` is the exact injective image `p.supp.image xorSplitSet`. -/
theorem supp_xorSplitML {R : Type} [CommRing R] {n : Nat} (p : FourierMLPoly R n) :
    (xorSplitML R n p).supp = p.supp.image xorSplitSet := by
  ext U
  simp only [mem_supp_iff, Finset.mem_image]
  change (if U = xorSplitSet (xorUnsplitSet U) then p.coeff (xorUnsplitSet U) else 0) ≠ 0 ↔ _
  constructor
  · intro h
    split_ifs at h with hU
    · exact ⟨xorUnsplitSet U, h, hU.symm⟩
    · exact absurd rfl h
  · rintro ⟨S, hS, rfl⟩
    rw [xorUnsplitSet_xorSplitSet]; simpa using hS

/-- `xorSplitML` exactly doubles polynomial degree: `(xorSplitML R n p).deg = 2 * p.deg`. -/
@[simp] theorem deg_xorSplitML {R : Type} [CommRing R] {n : Nat} (p : FourierMLPoly R n) :
    (xorSplitML R n p).deg = 2 * p.deg := by
  dsimp only [FourierMLPoly.deg]
  rw [supp_xorSplitML, Finset.sup_image]
  have hfn : (Finset.card ∘ @xorSplitSet n) = fun S => 2 * S.card := by
    funext S; exact card_xorSplitSet S
  rw [hfn]
  exact le_antisymm
    (Finset.sup_le fun S hS => Nat.mul_le_mul_left 2 (Finset.le_sup (f := Finset.card) hS))
    (by
      by_cases h0 : p.supp = ∅
      · simp [h0]
      · obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image p.supp Finset.card
          (Finset.nonempty_iff_ne_empty.mpr h0)
        have hsup : p.supp.sup Finset.card ≤ S.card := Finset.sup_le fun T hT => hmax T hT
        exact le_trans (Nat.mul_le_mul_left 2 hsup)
          (Finset.le_sup (f := fun T : Finset (Fin n) => 2 * T.card) hS))

/-- `xorSplitML` preserves monomial size identically: `(xorSplitML R n p).msize = p.msize`. -/
@[simp] theorem msize_xorSplitML {R : Type} [CommRing R] {n : Nat} (p : FourierMLPoly R n) :
    (xorSplitML R n p).msize = p.msize := by
  dsimp only [FourierMLPoly.msize]
  rw [supp_xorSplitML, Finset.card_image_of_injective _ xorSplitSet_injective]

private theorem xorSplitML_comp_mvToFourierML {R : Type} [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) :
    xorSplitML R n (mvToFourierML R n f) = mvToFourierML R (2 * n) (xorFourierSubstHom R n f) := by
  have hhom : (xorSplitML R n).comp (mvToFourierML R n) =
      (mvToFourierML R (2 * n)).comp (xorFourierSubstHom R n) := by
    apply MvPolynomial.algHom_ext; intro v
    simp [AlgHom.comp_apply, xorFourierSubstHom, map_mul]
  exact congrArg (fun φ => φ f) hhom

/-- Exact `{±1}` clause-sum lift under `xorSplitML`: over any field with `2 ≠ 0`,
`xorSplitML F n (mlClause F c) = ((xorSubstClause c).map (mlClause F)).sum`. -/
theorem xorSplitML_mlClause {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (c : Clause n) :
    xorSplitML F n (mlClause F c) = ((xorSubstClause c).map (mlClause F)).sum := by
  rw [mlClause_eq_boolToFourierML h2 c, boolToFourierML, AlgHom.comp_apply,
    boolToFourierHom_clausePoly h2 c, xorSplitML_comp_mvToFourierML,
    ← sum_boolToFourierHom_xorSubstClause h2 c, map_list_sum, List.map_map]
  congr 1; refine List.map_congr_left fun d _ => ?_
  exact (mlClause_eq_boolToFourierML h2 d).symm

private theorem deg_mlClause_le {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (c : Clause n) :
    (mlClause F c).deg ≤ c.length := by
  rw [mlClause_eq_boolToFourierML h2 c, boolToFourierML, AlgHom.comp_apply]
  exact le_trans (deg_mvToFourierML_le _)
    (le_trans (polyDeg_boolToFourierHom_le F _) (PNP.AlgebraicProofCore.polyDeg_clausePoly_le F c))

/-- **Sokolov `Split_x` (`XOR_2`) `SOS_{±1}` Lifting (`sokolov_sos_xorSplit_lift`):**
Every `FourierSoSProof F (cnf.map (mlClause F)) []` over an ordered field lifts via `xorSplitML`
to a `FourierSoSProof F ((xorSubstCNF cnf).map (mlClause F)) []` of degree at most
`2 * π.deg + 2 * cnfMaxLen cnf` and size at most `π.size * 2 ^ cnfMaxLen cnf`. -/
theorem sokolov_sos_xorSplit_lift {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : Nat} {cnf : CNF n} (π : FourierSoSProof F (cnf.map (mlClause F)) []) :
    ∃ π' : FourierSoSProof F ((xorSubstCNF cnf).map (mlClause F)) [],
      π'.deg ≤ 2 * π.deg + 2 * cnfMaxLen cnf ∧ π'.size ≤ π.size * 2 ^ cnfMaxLen cnf := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  let xs := xorSubstCNF cnf
  let φ := xorSplitML F n
  let eqTerms' : List (Nat × FourierMLPoly F (2 * n)) :=
    π.eqTerms.flatMap fun t =>
      if h : t.1 < cnf.length then
        (xorSubstClause cnf[t.1]).map fun d => (xs.idxOf d, φ t.2)
      else []
  let sqTerms' : List (FourierSoSSqTerm F (2 * n)) :=
    π.sqTerms.map fun t => ⟨t.coeff, t.coeff_nonneg, none, φ t.poly⟩
  have heqValid' : ∀ u ∈ eqTerms', u.1 < (xs.map (mlClause F)).length := by
    intro u hu
    obtain ⟨t, ht, hu'⟩ := List.mem_flatMap.mp hu
    have hlt : t.1 < cnf.length := by simpa using π.eqValid t ht
    simp only [hlt, ↓reduceDIte, List.mem_map] at hu'
    obtain ⟨d, hd, rfl⟩ := hu'
    rw [List.length_map]
    exact List.idxOf_lt_length_iff.mpr (List.mem_flatMap.mpr ⟨cnf[t.1], List.getElem_mem hlt, hd⟩)
  have hsum_eq : (eqTerms'.map fun u => u.2 * (xs.map (mlClause F)).getD u.1 0).sum =
      φ (π.eqTerms.map fun t => t.2 * (cnf.map (mlClause F)).getD t.1 0).sum := by
    dsimp only [eqTerms']
    rw [list_sum_flatMap, map_list_sum, List.map_map]
    congr 1; refine List.map_congr_left fun t ht => ?_
    have hlt : t.1 < cnf.length := by simpa using π.eqValid t ht
    simp only [hlt, ↓reduceDIte, List.map_map, Function.comp_def]
    have hget_c : (cnf.map (mlClause F)).getD t.1 0 = mlClause F cnf[t.1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    rw [hget_c, map_mul, xorSplitML_mlClause h2 cnf[t.1]]
    have hmul_l : ∀ ds : List (Clause (2 * n)), (∀ d ∈ ds, d ∈ xs) →
        (ds.map fun d => φ t.2 * (xs.map (mlClause F)).getD (xs.idxOf d) 0).sum =
          φ t.2 * (ds.map (mlClause F)).sum := fun ds hds => by
      induction ds with
      | nil => simp
      | cons d rest ih =>
          have hd_in : d ∈ xs := hds d List.mem_cons_self
          have hidx : xs.idxOf d < xs.length := List.idxOf_lt_length_iff.mpr hd_in
          have hget_d : (xs.map (mlClause F)).getD (xs.idxOf d) 0 = mlClause F d := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some,
              List.getElem_idxOf hidx]
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hget_d,
            ih fun e he => hds e (List.mem_cons_of_mem _ he), mul_add]
    exact hmul_l (xorSubstClause cnf[t.1]) fun d hd =>
      List.mem_flatMap.mpr ⟨cnf[t.1], List.getElem_mem hlt, hd⟩
  let π' : FourierSoSProof F (xs.map (mlClause F)) [] :=
    { eqTerms := eqTerms'
      eqValid := heqValid'
      sqTerms := sqTerms'
      sqValid := fun t ht _ h => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht; cases h
      sum_eq_neg_one := by
        rw [hsum_eq]
        dsimp only [sqTerms']; rw [List.map_map]
        have hpi : (π.eqTerms.map fun t => t.2 * (cnf.map (mlClause F)).getD t.1 0).sum +
            (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * (1 : FourierMLPoly F n))).sum = -1 := by
          rw [← π.sum_eq_neg_one]; congr 2; refine List.map_congr_left fun t ht => ?_
          cases hidx : t.ineqIdx with
          | none => rfl
          | some v => exact absurd (π.sqValid t ht v hidx) (by simp)
        have hsq_g : (π.sqTerms.map fun t => t.coeff • (φ t.poly ^ 2 * 1)).sum =
            φ (π.sqTerms.map fun t => t.coeff • (t.poly ^ 2 * (1 : FourierMLPoly F n))).sum := by
          rw [map_list_sum, List.map_map]; congr 1
          refine List.map_congr_left fun t _ => by
            simp only [Function.comp_def, map_smul, map_mul, map_pow, map_one]
        change φ _ + (π.sqTerms.map fun t => t.coeff • (φ t.poly ^ 2 * 1)).sum = -1
        rw [hsq_g, ← map_add, hpi, map_neg, map_one] }
  refine ⟨π', ?_, ?_⟩
  · rw [π'.deg_le_iff]
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨t, ht, hu'⟩ := List.mem_flatMap.mp hu
      have hlt : t.1 < cnf.length := by simpa using π.eqValid t ht
      simp only [hlt, ↓reduceDIte, List.mem_map] at hu'
      obtain ⟨d, hd, rfl⟩ := hu'
      have hidx : xs.idxOf d < xs.length :=
        List.idxOf_lt_length_iff.mpr (List.mem_flatMap.mpr ⟨cnf[t.1], List.getElem_mem hlt, hd⟩)
      have hget_d : (xs.map (mlClause F)).getD (xs.idxOf d) 0 = mlClause F d := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some,
          List.getElem_idxOf hidx]
      have hπd := ((π.deg_le_iff π.deg).mp le_rfl).1 t ht
      have hdl : d.length = 2 * cnf[t.1].length := xorSubstClause_clause_length hd
      have hcl : cnf[t.1].length ≤ cnfMaxLen cnf := length_le_cnfMaxLen (List.getElem_mem hlt)
      have hmd : (mlClause F d).deg ≤ d.length := deg_mlClause_le h2 d
      dsimp only; rw [hget_d, deg_xorSplitML]; omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
      have hπd := ((π.deg_le_iff π.deg).mp le_rfl).2 t ht
      have hnone : t.ineqIdx = none := by
        cases hidx : t.ineqIdx with
        | none => rfl
        | some v => exact absurd (π.sqValid t ht v hidx) (by simp)
      dsimp only [ineqAt] at hπd ⊢; rw [hnone] at hπd; dsimp only at hπd ⊢
      rw [deg_one, add_zero] at hπd ⊢; rw [deg_xorSplitML]; omega
  · dsimp only [FourierSoSProof.size, π']
    have heq_sz : (eqTerms'.map fun u => u.2.msize).sum ≤
        (π.eqTerms.map fun t => t.2.msize).sum * 2 ^ cnfMaxLen cnf := by
      dsimp only [eqTerms']; rw [list_sum_flatMap]
      suffices h : ∀ ts : List (Nat × FourierMLPoly F n), (∀ t ∈ ts, t.1 < cnf.length) →
          (ts.map fun t => ((if h : t.1 < cnf.length then
            (xorSubstClause cnf[t.1]).map fun d => (xs.idxOf d, φ t.2) else []).map
              fun u => u.2.msize).sum).sum ≤
          (ts.map fun t => t.2.msize).sum * 2 ^ cnfMaxLen cnf from
        h π.eqTerms fun t ht => by simpa using π.eqValid t ht
      intro ts hts; induction ts with
      | nil => simp
      | cons t rest ih =>
          have hlt := hts t List.mem_cons_self
          have ihr := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
          simp only [List.map_cons, List.sum_cons, hlt, ↓reduceDIte, List.map_map,
            Function.comp_def, φ, msize_xorSplitML, Nat.add_mul]
          have hlen : (xorSubstClause cnf[t.1]).length ≤ 2 ^ cnfMaxLen cnf := by
            rw [xorSubstClause_length]
            exact Nat.pow_le_pow_right (by decide) (length_le_cnfMaxLen (List.getElem_mem hlt))
          have hconst : ((xorSubstClause cnf[t.1]).map fun _ => t.2.msize).sum =
              (xorSubstClause cnf[t.1]).length * t.2.msize := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul]
          rw [hconst, Nat.mul_comm (xorSubstClause cnf[t.1]).length]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hlen) ihr
    have hsq_sz : (sqTerms'.map fun t => t.poly.msize).sum =
        (π.sqTerms.map fun t => t.poly.msize).sum := by
      dsimp only [sqTerms']; rw [List.map_map]; congr 1
      refine List.map_congr_left fun t _ => by simp [φ]
    have h1pow : 1 ≤ 2 ^ cnfMaxLen cnf := Nat.one_le_two_pow
    rw [hsq_sz, Nat.add_mul, Nat.add_mul, one_mul]
    have hsq_le : (π.sqTerms.map fun t => t.poly.msize).sum ≤
        (π.sqTerms.map fun t => t.poly.msize).sum * 2 ^ cnfMaxLen cnf :=
      Nat.le_mul_of_pos_right _ h1pow
    omega

/-! ### `[GHP02]` Explicit Constant-Degree Linear-Size `RealSoSRefutation` & `FourierSoSProof` -/

private theorem ghp_hole_sos_id {N : Nat} : ∀ l : List (Fin N),
    let S : MvPolynomial (Fin N) ℝ := (l.map MvPolynomial.X).sum
    (1 - S) ^ 2 +
      (l.map fun e => (-1 : MvPolynomial (Fin N) ℝ) * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)).sum +
      ((pairwiseNegClauses l).map fun c => (-2 : MvPolynomial (Fin N) ℝ) * clausePoly ℝ c).sum =
      1 - S
  | [] => by simp [pairwiseNegClauses]
  | u :: us => by
      have ih := ghp_hole_sos_id us
      have hpair : ∀ xs : List (Fin N),
          ((xs.map fun v => ([⟨u, false⟩, ⟨v, false⟩] : Clause N)).map
            fun c => (-2 : MvPolynomial (Fin N) ℝ) * clausePoly ℝ c).sum =
          (-2 : MvPolynomial (Fin N) ℝ) * MvPolynomial.X u * (xs.map MvPolynomial.X).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons v vs ihv =>
            rw [List.map_cons, List.map_cons, List.sum_cons, ihv, List.map_cons, List.sum_cons]
            simp only [clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons,
              List.prod_nil, mul_one, Bool.false_eq_true, ↓reduceIte]
            ring
      dsimp only at ih ⊢
      simp only [pairwiseNegClauses, List.map_cons, List.sum_cons, List.map_append,
        List.sum_append, hpair us]
      linear_combination ih

private noncomputable def totalityPairMults {N : Nat} :
    List (Fin N) → List (Clause N × MvPolynomial (Fin N) ℝ)
  | [] => []
  | u :: us =>
      (us.map fun v => ([⟨u, false⟩, ⟨v, false⟩], (-1 : MvPolynomial (Fin N) ℝ))) ++
      ((totalityPairMults us).map fun p => (p.1, (1 - MvPolynomial.X u) * p.2))

private theorem ghp_pigeon_totality_id {N : Nat} : ∀ l : List (Fin N),
    clausePoly ℝ (l.map fun e => (⟨e, true⟩ : Lit N)) +
      ((totalityPairMults l).map fun p => p.2 * clausePoly ℝ p.1).sum =
      1 - (l.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℝ)).sum
  | [] => by simp [totalityPairMults, clausePoly]
  | u :: us => by
      have ih := ghp_pigeon_totality_id us
      have hhead : ∀ xs : List (Fin N),
          ((xs.map fun v => (([⟨u, false⟩, ⟨v, false⟩] : Clause N), (-1 : MvPolynomial (Fin N) ℝ))).map
            fun p => p.2 * clausePoly ℝ p.1).sum =
          -(MvPolynomial.X u * (xs.map MvPolynomial.X).sum) := by
        intro xs; induction xs with
        | nil => simp
        | cons v vs ihv =>
            rw [List.map_cons, List.map_cons, List.sum_cons, ihv, List.map_cons, List.sum_cons]
            simp only [clausePoly, litPoly, List.map_cons, List.map_nil, List.prod_cons,
              List.prod_nil, mul_one, Bool.false_eq_true, ↓reduceIte]
            ring
      have htail : ∀ ps : List (Clause N × MvPolynomial (Fin N) ℝ),
          ((ps.map fun p => (p.1, (1 - MvPolynomial.X u) * p.2)).map
            fun p => p.2 * clausePoly ℝ p.1).sum =
          (1 - MvPolynomial.X u) * (ps.map fun p => p.2 * clausePoly ℝ p.1).sum := by
        intro ps; induction ps with
        | nil => simp
        | cons p rest ihp =>
            simp only [List.map_cons, List.sum_cons, ihp]; ring
      have hcl : clausePoly ℝ ((u :: us).map fun e => (⟨e, true⟩ : Lit N)) =
          (1 - MvPolynomial.X u) * clausePoly ℝ (us.map fun e => (⟨e, true⟩ : Lit N)) := by
        simp [clausePoly, litPoly]
      rw [hcl]
      simp only [totalityPairMults, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        hhead us, htail]
      linear_combination (1 - MvPolynomial.X u) * ih

private theorem polyDeg_one_sub_X_le {N : Nat} (u : Fin N) :
    polyDeg ((1 : MvPolynomial (Fin N) ℝ) - MvPolynomial.X u) ≤ 1 := by
  rw [sub_eq_add_neg]
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
  rw [MvPolynomial.totalDegree_neg]
  exact PNP.AlgebraicProofCore.polyDeg_X_le u

private theorem polySize_one_sub_X_le {N : Nat} (u : Fin N) :
    polySize ((1 : MvPolynomial (Fin N) ℝ) - MvPolynomial.X u) ≤ 2 := by
  rw [sub_eq_add_neg]
  have h1 : polySize (1 : MvPolynomial (Fin N) ℝ) ≤ 1 := by
    rw [← MvPolynomial.C_1]; exact polySize_C_le 1
  exact le_trans (polySize_add_le _ _) (by rw [polySize_neg]; exact Nat.add_le_add h1 (polySize_X_le u))

private theorem totalityPairMults_spec {N : Nat} : ∀ l : List (Fin N),
    (totalityPairMults l).length ≤ l.length ^ 2 ∧
    ∀ p ∈ totalityPairMults l,
      p.1 ∈ pairwiseNegClauses l ∧ polyDeg p.2 + 2 ≤ l.length ∧ polySize p.2 ≤ 2 ^ l.length
  | [] => ⟨by simp [totalityPairMults], fun _ h => nomatch h⟩
  | u :: us => by
      obtain ⟨hlen, hspec⟩ := totalityPairMults_spec us
      refine ⟨?_, ?_⟩
      · simp only [totalityPairMults, List.length_append, List.length_map, List.length_cons]
        have hsq : (us.length + 1) ^ 2 = us.length ^ 2 + 2 * us.length + 1 := by ring
        omega
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h1
          have hus_pos : 1 ≤ us.length := List.length_pos_of_mem hv
          refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩), ?_, ?_⟩
          · have hd : polyDeg (-1 : MvPolynomial (Fin N) ℝ) = 0 := by
              rw [show (-1 : MvPolynomial (Fin N) ℝ) = MvPolynomial.C (-1) by simp]; simp [polyDeg]
            simp only [hd, List.length_cons]; omega
          · have hs : polySize (-1 : MvPolynomial (Fin N) ℝ) ≤ 1 := by
              rw [show (-1 : MvPolynomial (Fin N) ℝ) = MvPolynomial.C (-1) by simp]; exact polySize_C_le (-1)
            exact le_trans hs Nat.one_le_two_pow
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
          obtain ⟨hmem, hdeg, hsz⟩ := hspec q hq
          refine ⟨List.mem_append_right _ hmem, ?_, ?_⟩
          · have hm := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u) q.2
            have h1x := polyDeg_one_sub_X_le u
            dsimp only [polyDeg] at hm h1x hdeg ⊢; simp only [List.length_cons]; omega
          · have hm := polySize_mul_le (1 - MvPolynomial.X u) q.2
            have h1x := polySize_one_sub_X_le u
            rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
            exact le_trans hm (Nat.mul_le_mul h1x hsz)

private theorem sum_pigeonEdges_eq_sum_holeEdges {L R : Nat} (G : BipartitePHPGraph L R) :
    ((List.finRange L).map fun i =>
        ((G.pigeonEdges i).map (MvPolynomial.X : Fin G.numEdges → MvPolynomial (Fin G.numEdges) ℝ)).sum).sum =
    ((List.finRange R).map fun j =>
        ((G.holeEdges j).map (MvPolynomial.X : Fin G.numEdges → MvPolynomial (Fin G.numEdges) ℝ)).sum).sum := by
  have hp : ((List.finRange L).map fun i =>
        ((G.pigeonEdges i).map (MvPolynomial.X : Fin G.numEdges → MvPolynomial (Fin G.numEdges) ℝ)).sum).sum =
      ∑ e : Fin G.numEdges, (MvPolynomial.X e : MvPolynomial (Fin G.numEdges) ℝ) := by
    rw [← Fin.sum_univ_def]
    calc ∑ i : Fin L, ((G.pigeonEdges i).map (MvPolynomial.X : Fin G.numEdges → MvPolynomial (Fin G.numEdges) ℝ)).sum
        = ∑ i : Fin L, ∑ e ∈ (G.pigeonEdges i).toFinset, MvPolynomial.X e :=
          Finset.sum_congr rfl fun i _ => (List.sum_toFinset _ (G.pigeonEdges_nodup i)).symm
      _ = ∑ i : Fin L, ∑ e ∈ Finset.univ.filter (fun e : Fin G.numEdges => G.src e = i), MvPolynomial.X e :=
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr (by ext e; simp [G.mem_pigeonEdges_iff]) fun _ _ => rfl
      _ = ∑ e : Fin G.numEdges, MvPolynomial.X e :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hh : ((List.finRange R).map fun j =>
        ((G.holeEdges j).map (MvPolynomial.X : Fin G.numEdges → MvPolynomial (Fin G.numEdges) ℝ)).sum).sum =
      ∑ e : Fin G.numEdges, (MvPolynomial.X e : MvPolynomial (Fin G.numEdges) ℝ) := by
    rw [← Fin.sum_univ_def]
    calc ∑ j : Fin R, ((G.holeEdges j).map (MvPolynomial.X : Fin G.numEdges → MvPolynomial (Fin G.numEdges) ℝ)).sum
        = ∑ j : Fin R, ∑ e ∈ (G.holeEdges j).toFinset, MvPolynomial.X e :=
          Finset.sum_congr rfl fun j _ => (List.sum_toFinset _ (G.holeEdges_nodup j)).symm
      _ = ∑ j : Fin R, ∑ e ∈ Finset.univ.filter (fun e : Fin G.numEdges => G.dst e = j), MvPolynomial.X e :=
          Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr (by ext e; simp [G.mem_holeEdges_iff]) fun _ _ => rfl
      _ = ∑ e : Fin G.numEdges, MvPolynomial.X e :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  rw [hp, hh]

private theorem polyDeg_sum_X_le {N : Nat} (l : List (Fin N)) :
    polyDeg ((l.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℝ)).sum) ≤ 1 := by
  induction l with
  | nil => simp [polyDeg]
  | cons e es ih =>
      rw [List.map_cons, List.sum_cons]
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (PNP.AlgebraicProofCore.polyDeg_X_le e) ih)

private theorem polySize_list_sum_X_le {N : Nat} (l : List (Fin N)) :
    polySize ((l.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℝ)).sum) ≤ l.length := by
  induction l with
  | nil => simp [polySize]
  | cons e es ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have := polySize_add_le (MvPolynomial.X e : MvPolynomial (Fin N) ℝ) (es.map MvPolynomial.X).sum
      have hx := polySize_X_le (R := ℝ) e
      omega

private theorem pairwiseNegClauses_length_le {N : Nat} : ∀ l : List (Fin N),
    (pairwiseNegClauses l).length ≤ l.length ^ 2
  | [] => by simp [pairwiseNegClauses]
  | _ :: us => by
      have ih := pairwiseNegClauses_length_le us
      simp only [pairwiseNegClauses, List.length_append, List.length_map, List.length_cons]
      have hsq : (us.length + 1) ^ 2 = us.length ^ 2 + 2 * us.length + 1 := by ring
      omega

/-- **Grigoriev–Hirsch–Pasechnik (`[GHP02]`) Explicit `RealSoSRefutation` Upper Bound on Sparse
Graph `FPHP` (`ghp_graphFPHP_realSoS_ub`):**
For every bipartite graph `G : BipartitePHPGraph L R` with `R < L`, left degrees `≤ Δ_L`, and
right degrees `≤ Δ_R`, `graphFPHPCNF G` admits an explicit `RealSoSRefutation` of degree
`≤ max Δ_L 2` and size `≤ L * (Δ_L ^ 2 * 2 ^ Δ_L + 1) + R * (Δ_R + 1 + Δ_R ^ 2) + G.numEdges + 1`. -/
theorem ghp_graphFPHP_realSoS_ub {L R Δ_L Δ_R : Nat} (G : BipartitePHPGraph L R)
    (hRL : R < L) (hL : ∀ i : Fin L, (G.pigeonEdges i).length ≤ Δ_L)
    (hR : ∀ j : Fin R, (G.holeEdges j).length ≤ Δ_R) :
    ∃ π : RealSoSRefutation ((graphFPHPCNF G).map (clausePoly ℝ)),
      π.deg ≤ max Δ_L 2 ∧
      realSoSSize π ≤ L * (Δ_L ^ 2 * 2 ^ Δ_L + 1) + R * (Δ_R + 1 + Δ_R ^ 2) + G.numEdges + 1 := by
  let cnf := graphFPHPCNF G
  let α : ℝ := ((L - R : Nat) : ℝ)⁻¹
  have hLR_pos : (0 : ℝ) < ((L - R : Nat) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hRL
  have hα_pos : 0 < α := inv_pos.mpr hLR_pos
  have hα_mul : α * ((R : ℝ) - (L : ℝ)) = -1 := by
    have hsub : (R : ℝ) - (L : ℝ) = -((L - R : Nat) : ℝ) := by
      have hle : R ≤ L := le_of_lt hRL
      rw [Nat.cast_sub hle]; ring
    rw [hsub, mul_neg, inv_mul_cancel₀ (ne_of_gt hLR_pos)]
  let sqTerms : List (RealSoSSqTerm G.numEdges) :=
    (List.finRange R).map fun j =>
      ⟨α, le_of_lt hα_pos, 1 - ((G.holeEdges j).map MvPolynomial.X).sum⟩
  let holeAxTerms : List (Nat × MvPolynomial (Fin G.numEdges) ℝ) :=
    (List.finRange R).flatMap fun j =>
      (pairwiseNegClauses (G.holeEdges j)).map fun c => (cnf.idxOf c, MvPolynomial.C (-2 * α))
  let pigTotTerms : List (Nat × MvPolynomial (Fin G.numEdges) ℝ) :=
    (List.finRange L).map fun i =>
      (cnf.idxOf ((G.pigeonEdges i).map fun e => ⟨e, true⟩), MvPolynomial.C (-α))
  let pigFuncTerms : List (Nat × MvPolynomial (Fin G.numEdges) ℝ) :=
    (List.finRange L).flatMap fun i =>
      (totalityPairMults (G.pigeonEdges i)).map fun p => (cnf.idxOf p.1, MvPolynomial.C (-α) * p.2)
  let axTerms := holeAxTerms ++ pigTotTerms ++ pigFuncTerms
  let boolTerms : List (Fin G.numEdges × MvPolynomial (Fin G.numEdges) ℝ) :=
    (List.finRange R).flatMap fun j => (G.holeEdges j).map fun e => (e, MvPolynomial.C (-α))
  have hhole_mem : ∀ (j : Fin R) (c : Clause G.numEdges),
      c ∈ pairwiseNegClauses (G.holeEdges j) → c ∈ cnf := fun j c hc =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩))
  have htot_mem : ∀ i : Fin L, ((G.pigeonEdges i).map fun e => (⟨e, true⟩ : Lit G.numEdges)) ∈ cnf := fun i =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
  have hfunc_mem : ∀ (i : Fin L) (c : Clause G.numEdges),
      c ∈ pairwiseNegClauses (G.pigeonEdges i) → c ∈ cnf := fun i c hc =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)
  have hget_c : ∀ {c : Clause G.numEdges}, c ∈ cnf →
      (cnf.map (clausePoly ℝ)).getD (cnf.idxOf c) 0 = clausePoly ℝ c := fun {c} hc => by
    have hidx : cnf.idxOf c < cnf.length := List.idxOf_lt_length_iff.mpr hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some, List.getElem_idxOf hidx]
  have haxValid : ∀ t ∈ axTerms, t.1 < (cnf.map (clausePoly ℝ)).length := by
    intro t ht; rw [List.length_map]
    rcases List.mem_append.mp ht with h1 | h3
    · rcases List.mem_append.mp h1 with h1a | h2
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h1a
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
        exact List.idxOf_lt_length_iff.mpr (hhole_mem j c hc)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
        exact List.idxOf_lt_length_iff.mpr (htot_mem i)
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h3
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact List.idxOf_lt_length_iff.mpr (hfunc_mem i p.1 ((totalityPairMults_spec _).2 p hp).1)
  have hsum_id : (sqTerms.map fun t => t.coeff • (t.poly ^ 2)).sum +
      (axTerms.map fun t => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0).sum +
      (boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum = -1 := by
    have hmul_sum : ∀ {α' : Type} (c : MvPolynomial (Fin G.numEdges) ℝ)
        (xs : List α') (f : α' → MvPolynomial (Fin G.numEdges) ℝ),
        (xs.map fun x => c * f x).sum = c * (xs.map f).sum := fun c xs f => by
      induction xs with
      | nil => simp
      | cons x rest ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, mul_add]
    have hsq_rw : (sqTerms.map fun t => t.coeff • (t.poly ^ 2)).sum =
        MvPolynomial.C α * ((List.finRange R).map fun j =>
          (1 - ((G.holeEdges j).map MvPolynomial.X).sum) ^ 2).sum := by
      dsimp only [sqTerms]; rw [List.map_map, ← hmul_sum]; congr 1
      refine List.map_congr_left fun j _ => by simp [MvPolynomial.smul_eq_C_mul]
    have hbool_rw : (boolTerms.map fun t => t.2 * (MvPolynomial.X t.1 ^ 2 - MvPolynomial.X t.1)).sum =
        MvPolynomial.C α * ((List.finRange R).map fun j =>
          ((G.holeEdges j).map fun e =>
            (-1 : MvPolynomial (Fin G.numEdges) ℝ) * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)).sum).sum := by
      dsimp only [boolTerms]; rw [list_sum_flatMap, ← hmul_sum]; congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [List.map_map, ← hmul_sum]; congr 1
      refine List.map_congr_left fun e _ => by
        simp only [Function.comp_def, map_neg]; ring
    have hhole_rw : (holeAxTerms.map fun t => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0).sum =
        MvPolynomial.C α * ((List.finRange R).map fun j =>
          ((pairwiseNegClauses (G.holeEdges j)).map fun c =>
            (-2 : MvPolynomial (Fin G.numEdges) ℝ) * clausePoly ℝ c).sum).sum := by
      dsimp only [holeAxTerms]; rw [list_sum_flatMap, ← hmul_sum]; congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [List.map_map]
      rw [show (pairwiseNegClauses (G.holeEdges j)).map
            ((fun t : Nat × MvPolynomial (Fin G.numEdges) ℝ => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0) ∘
              fun c => (cnf.idxOf c, MvPolynomial.C (-2 * α))) =
          (pairwiseNegClauses (G.holeEdges j)).map fun c =>
            MvPolynomial.C α * ((-2 : MvPolynomial (Fin G.numEdges) ℝ) * clausePoly ℝ c) from
        List.map_congr_left fun c hc => by
          dsimp only [Function.comp_def]; rw [hget_c (hhole_mem j c hc)]
          rw [map_mul, map_neg, map_ofNat]; ring]
      exact hmul_sum _ _ _
    have htot_rw : (pigTotTerms.map fun t => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0).sum =
        MvPolynomial.C (-α) * ((List.finRange L).map fun i =>
          clausePoly ℝ ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).sum := by
      dsimp only [pigTotTerms]; rw [List.map_map]
      rw [show (List.finRange L).map
            ((fun t : Nat × MvPolynomial (Fin G.numEdges) ℝ => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0) ∘
              fun i => (cnf.idxOf ((G.pigeonEdges i).map fun e => ⟨e, true⟩), MvPolynomial.C (-α))) =
          (List.finRange L).map fun i =>
            MvPolynomial.C (-α) * clausePoly ℝ ((G.pigeonEdges i).map fun e => ⟨e, true⟩) from
        List.map_congr_left fun i _ => by
          dsimp only [Function.comp_def]; rw [hget_c (htot_mem i)]]
      exact hmul_sum _ _ _
    have hfunc_rw : (pigFuncTerms.map fun t => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0).sum =
        MvPolynomial.C (-α) * ((List.finRange L).map fun i =>
          ((totalityPairMults (G.pigeonEdges i)).map fun p => p.2 * clausePoly ℝ p.1).sum).sum := by
      dsimp only [pigFuncTerms]; rw [list_sum_flatMap, ← hmul_sum]; congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [List.map_map]
      rw [show (totalityPairMults (G.pigeonEdges i)).map
            ((fun t : Nat × MvPolynomial (Fin G.numEdges) ℝ => t.2 * (cnf.map (clausePoly ℝ)).getD t.1 0) ∘
              fun p => (cnf.idxOf p.1, MvPolynomial.C (-α) * p.2)) =
          (totalityPairMults (G.pigeonEdges i)).map fun p =>
            MvPolynomial.C (-α) * (p.2 * clausePoly ℝ p.1) from
        List.map_congr_left fun p hp => by
          dsimp only [Function.comp_def]
          rw [hget_c (hfunc_mem i p.1 ((totalityPairMults_spec _).2 p hp).1)]; ring]
      exact hmul_sum _ _ _
    have hsum_add : ∀ {α' : Type} (xs : List α') (f g : α' → MvPolynomial (Fin G.numEdges) ℝ),
        (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum := fun xs f g => by
      induction xs with
      | nil => simp
      | cons x rest ih => simp only [List.map_cons, List.sum_cons]; linear_combination ih
    have hholes : ((List.finRange R).map fun j => (1 - ((G.holeEdges j).map MvPolynomial.X).sum) ^ 2).sum +
        ((List.finRange R).map fun j => ((G.holeEdges j).map fun e =>
          (-1 : MvPolynomial (Fin G.numEdges) ℝ) * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)).sum).sum +
        ((List.finRange R).map fun j => ((pairwiseNegClauses (G.holeEdges j)).map fun c =>
          (-2 : MvPolynomial (Fin G.numEdges) ℝ) * clausePoly ℝ c).sum).sum =
        MvPolynomial.C (R : ℝ) -
          ((List.finRange R).map fun j => ((G.holeEdges j).map MvPolynomial.X).sum).sum := by
      rw [hsum_add, hsum_add]
      have hcongr : ((List.finRange R).map fun j =>
          (1 - ((G.holeEdges j).map MvPolynomial.X).sum) ^ 2 +
          ((G.holeEdges j).map fun e => (-1 : MvPolynomial (Fin G.numEdges) ℝ) *
            (MvPolynomial.X e ^ 2 - MvPolynomial.X e)).sum +
          ((pairwiseNegClauses (G.holeEdges j)).map fun c =>
            (-2 : MvPolynomial (Fin G.numEdges) ℝ) * clausePoly ℝ c).sum).sum =
          ((List.finRange R).map fun j =>
            (1 : MvPolynomial (Fin G.numEdges) ℝ) - ((G.holeEdges j).map MvPolynomial.X).sum).sum :=
        congrArg List.sum (List.map_congr_left fun j _ => ghp_hole_sos_id (G.holeEdges j))
      rw [hcongr]
      have hsub : ∀ {α' : Type} (xs : List α') (f : α' → MvPolynomial (Fin G.numEdges) ℝ),
          (xs.map fun x => (1 : MvPolynomial (Fin G.numEdges) ℝ) - f x).sum =
            MvPolynomial.C (xs.length : ℝ) - (xs.map f).sum := fun xs f => by
        induction xs with
        | nil => simp
        | cons x rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              map_add, map_one, ih]; ring
      simpa using hsub (List.finRange R) (fun j => ((G.holeEdges j).map MvPolynomial.X).sum)
    have hpigs : ((List.finRange L).map fun i =>
          clausePoly ℝ ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).sum +
        ((List.finRange L).map fun i =>
          ((totalityPairMults (G.pigeonEdges i)).map fun p => p.2 * clausePoly ℝ p.1).sum).sum =
        MvPolynomial.C (L : ℝ) -
          ((List.finRange L).map fun i => ((G.pigeonEdges i).map MvPolynomial.X).sum).sum := by
      rw [hsum_add]
      have hcongr : ((List.finRange L).map fun i =>
          clausePoly ℝ ((G.pigeonEdges i).map fun e => ⟨e, true⟩) +
          ((totalityPairMults (G.pigeonEdges i)).map fun p => p.2 * clausePoly ℝ p.1).sum).sum =
          ((List.finRange L).map fun i =>
            (1 : MvPolynomial (Fin G.numEdges) ℝ) - ((G.pigeonEdges i).map MvPolynomial.X).sum).sum :=
        congrArg List.sum (List.map_congr_left fun i _ => ghp_pigeon_totality_id (G.pigeonEdges i))
      rw [hcongr]
      have hsub : ∀ {α' : Type} (xs : List α') (f : α' → MvPolynomial (Fin G.numEdges) ℝ),
          (xs.map fun x => (1 : MvPolynomial (Fin G.numEdges) ℝ) - f x).sum =
            MvPolynomial.C (xs.length : ℝ) - (xs.map f).sum := fun xs f => by
        induction xs with
        | nil => simp
        | cons x rest ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              map_add, map_one, ih]; ring
      simpa using hsub (List.finRange L) (fun i => ((G.pigeonEdges i).map MvPolynomial.X).sum)
    dsimp only [axTerms]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
      hsq_rw, hhole_rw, htot_rw, hfunc_rw, hbool_rw]
    have hcomb : MvPolynomial.C α * ((List.finRange R).map fun j =>
            (1 - ((G.holeEdges j).map MvPolynomial.X).sum) ^ 2).sum +
          (MvPolynomial.C α * ((List.finRange R).map fun j =>
            ((pairwiseNegClauses (G.holeEdges j)).map fun c =>
              (-2 : MvPolynomial (Fin G.numEdges) ℝ) * clausePoly ℝ c).sum).sum +
           MvPolynomial.C (-α) * ((List.finRange L).map fun i =>
            clausePoly ℝ ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).sum +
           MvPolynomial.C (-α) * ((List.finRange L).map fun i =>
            ((totalityPairMults (G.pigeonEdges i)).map fun p => p.2 * clausePoly ℝ p.1).sum).sum) +
          MvPolynomial.C α * ((List.finRange R).map fun j =>
            ((G.holeEdges j).map fun e =>
              (-1 : MvPolynomial (Fin G.numEdges) ℝ) * (MvPolynomial.X e ^ 2 - MvPolynomial.X e)).sum).sum =
        MvPolynomial.C α * (MvPolynomial.C (R : ℝ) - MvPolynomial.C (L : ℝ)) := by
      have h1 : MvPolynomial.C (-α) = -(MvPolynomial.C α : MvPolynomial (Fin G.numEdges) ℝ) := map_neg _ _
      rw [h1]
      linear_combination MvPolynomial.C α * hholes - MvPolynomial.C α * hpigs +
        MvPolynomial.C α * sum_pigeonEdges_eq_sum_holeEdges G
    rw [hcomb, ← map_sub, ← map_mul, hα_mul, map_neg, map_one]
  let π : RealSoSRefutation (cnf.map (clausePoly ℝ)) :=
    { sqTerms := sqTerms, axTerms := axTerms, axValid := haxValid, boolTerms := boolTerms,
      sum_eq_neg_one := hsum_id }
  refine ⟨π, ?_, ?_⟩
  · dsimp only [RealSoSRefutation.deg, π]
    refine max_le ((foldl_max_le_iff_sokolov _ _ _).mpr fun t ht => ?_)
      (max_le ((foldl_max_le_iff_sokolov _ _ _).mpr fun t ht => ?_)
        ((foldl_max_le_iff_sokolov _ _ _).mpr fun t ht => ?_))
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      have h1 : polyDeg ((1 : MvPolynomial (Fin G.numEdges) ℝ) - ((G.holeEdges j).map MvPolynomial.X).sum) ≤ 1 := by
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        rw [MvPolynomial.totalDegree_neg]
        exact polyDeg_sum_X_le _
      dsimp only; omega
    · rcases List.mem_append.mp ht with h1 | h3
      · rcases List.mem_append.mp h1 with h1a | h2
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h1a
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
          rw [hget_c (hhole_mem j c hc)]
          have hcd : polyDeg (clausePoly ℝ c) ≤ 2 :=
            le_trans (PNP.AlgebraicProofCore.polyDeg_clausePoly_le ℝ c)
              (by rw [pairwiseNegClauses_length _ c hc])
          dsimp only; simp only [polyDeg, MvPolynomial.totalDegree_C, zero_add]
          exact le_trans hcd (le_max_right _ _)
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h2
          rw [hget_c (htot_mem i)]
          have hcd : polyDeg (clausePoly ℝ ((G.pigeonEdges i).map fun e => ⟨e, true⟩)) ≤ Δ_L :=
            le_trans (PNP.AlgebraicProofCore.polyDeg_clausePoly_le ℝ _) (by simpa using hL i)
          dsimp only; simp only [polyDeg, MvPolynomial.totalDegree_C, zero_add]
          exact le_trans hcd (le_max_left _ _)
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h3
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        obtain ⟨hmem, hdeg, _⟩ := (totalityPairMults_spec (G.pigeonEdges i)).2 p hp
        rw [hget_c (hfunc_mem i p.1 hmem)]
        have hcd : polyDeg (clausePoly ℝ p.1) ≤ 2 :=
          le_trans (PNP.AlgebraicProofCore.polyDeg_clausePoly_le ℝ p.1)
            (by rw [pairwiseNegClauses_length _ p.1 hmem])
        have hmd : polyDeg (MvPolynomial.C (-α) * p.2) ≤ polyDeg p.2 :=
          le_trans (MvPolynomial.totalDegree_mul _ _) (by simp [polyDeg])
        have hLi := hL i
        dsimp only; omega
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hj
      dsimp only; simp only [polyDeg, MvPolynomial.totalDegree_C, zero_add]
      exact le_max_right _ _
  · dsimp only [realSoSSize, π, axTerms]
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hsq_sz : (sqTerms.map fun t => polySize t.poly).sum ≤ R * (Δ_R + 1) := by
      dsimp only [sqTerms]; rw [List.map_map]
      have h1 := list_sum_map_le_mul (fun j : Fin R =>
          polySize ((1 : MvPolynomial (Fin G.numEdges) ℝ) - ((G.holeEdges j).map MvPolynomial.X).sum))
        (Δ_R + 1) (List.finRange R) fun j _ => by
          rw [sub_eq_add_neg]
          have h1c : polySize (1 : MvPolynomial (Fin G.numEdges) ℝ) ≤ 1 := by
            rw [← MvPolynomial.C_1]; exact polySize_C_le 1
          have hadd := polySize_add_le (1 : MvPolynomial (Fin G.numEdges) ℝ)
            (-((G.holeEdges j).map MvPolynomial.X).sum)
          rw [polySize_neg] at hadd
          have hsum := polySize_list_sum_X_le (G.holeEdges j)
          have hRj := hR j; omega
      simpa [Function.comp_def, Nat.mul_comm] using h1
    have hhole_sz : (holeAxTerms.map fun t => polySize t.2).sum ≤ R * Δ_R ^ 2 := by
      dsimp only [holeAxTerms]; rw [list_sum_flatMap]
      have h1 := list_sum_map_le_mul (fun j : Fin R =>
          (((pairwiseNegClauses (G.holeEdges j)).map fun c =>
            (cnf.idxOf c, MvPolynomial.C (-2 * α))).map fun t => polySize t.2).sum)
        (Δ_R ^ 2) (List.finRange R) fun j _ => by
          rw [List.map_map]
          have hb := list_sum_map_le_mul (fun _ : Clause G.numEdges =>
              polySize (MvPolynomial.C (-2 * α) : MvPolynomial (Fin G.numEdges) ℝ))
            1 (pairwiseNegClauses (G.holeEdges j)) fun _ _ => polySize_C_le _
          rw [one_mul] at hb
          exact le_trans hb (le_trans (pairwiseNegClauses_length_le _) (Nat.pow_le_pow_left (hR j) 2))
      simpa [Nat.mul_comm] using h1
    have htot_sz : (pigTotTerms.map fun t => polySize t.2).sum ≤ L := by
      dsimp only [pigTotTerms]; rw [List.map_map]
      have h1 := list_sum_map_le_mul (fun _ : Fin L =>
          polySize (MvPolynomial.C (-α) : MvPolynomial (Fin G.numEdges) ℝ))
        1 (List.finRange L) fun _ _ => polySize_C_le _
      rw [one_mul, List.length_finRange] at h1; exact h1
    have hfunc_sz : (pigFuncTerms.map fun t => polySize t.2).sum ≤ L * (Δ_L ^ 2 * 2 ^ Δ_L) := by
      dsimp only [pigFuncTerms]; rw [list_sum_flatMap]
      have h1 := list_sum_map_le_mul (fun i : Fin L =>
          (((totalityPairMults (G.pigeonEdges i)).map fun p =>
            (cnf.idxOf p.1, MvPolynomial.C (-α) * p.2)).map fun t => polySize t.2).sum)
        (Δ_L ^ 2 * 2 ^ Δ_L) (List.finRange L) fun i _ => by
          rw [List.map_map]
          have hspec := totalityPairMults_spec (G.pigeonEdges i)
          have hb := list_sum_map_le_mul
            (fun p : Clause G.numEdges × MvPolynomial (Fin G.numEdges) ℝ =>
              polySize (MvPolynomial.C (-α) * p.2))
            (2 ^ Δ_L) (totalityPairMults (G.pigeonEdges i)) fun p hp => by
              have hps := (hspec.2 p hp).2.2
              have hm := polySize_mul_le (MvPolynomial.C (-α)) p.2
              have hc := polySize_C_le (R := ℝ) (n := G.numEdges) (-α)
              exact le_trans hm (le_trans (Nat.mul_le_mul hc hps)
                (by rw [one_mul]; exact Nat.pow_le_pow_right (by decide) (hL i)))
          rw [Nat.mul_comm (2 ^ Δ_L)] at hb
          exact le_trans hb (Nat.mul_le_mul_right _
            (le_trans hspec.1 (Nat.pow_le_pow_left (hL i) 2)))
      simpa [Nat.mul_comm] using h1
    have hbool_sz : (boolTerms.map fun t => polySize t.2).sum ≤ G.numEdges := by
      dsimp only [boolTerms]; rw [list_sum_flatMap]
      have hstep : ((List.finRange R).map fun j =>
          (((G.holeEdges j).map fun e => (e, (MvPolynomial.C (-α) : MvPolynomial (Fin G.numEdges) ℝ))).map
            fun t => polySize t.2).sum).sum ≤
          ((List.finRange R).map fun j => (G.holeEdges j).length).sum := by
        have hle_map : ∀ (xs : List (Fin R)) (f g : Fin R → Nat), (∀ x ∈ xs, f x ≤ g x) →
            (xs.map f).sum ≤ (xs.map g).sum := fun xs f g hfg => by
          induction xs with
          | nil => simp
          | cons x rest ih =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hfg x List.mem_cons_self) (ih fun y hy => hfg y (List.mem_cons_of_mem _ hy))
        refine hle_map (List.finRange R) _ _ fun j _ => ?_
        rw [List.map_map]
        have hb := list_sum_map_le_mul (fun _ : Fin G.numEdges =>
            polySize (MvPolynomial.C (-α) : MvPolynomial (Fin G.numEdges) ℝ))
          1 (G.holeEdges j) fun _ _ => polySize_C_le _
        rw [one_mul] at hb; exact hb
      have hcard : ((List.finRange R).map fun j => (G.holeEdges j).length).sum = G.numEdges := by
        rw [← Fin.sum_univ_def]
        calc ∑ j : Fin R, (G.holeEdges j).length
            = ∑ j : Fin R, (G.holeEdges j).toFinset.card :=
              Finset.sum_congr rfl fun j _ => (List.toFinset_card_of_nodup (G.holeEdges_nodup j)).symm
          _ = ∑ j : Fin R, (Finset.univ.filter (fun e : Fin G.numEdges => G.dst e = j)).card :=
              Finset.sum_congr rfl fun j _ =>
                congrArg Finset.card (by ext e; simp [G.mem_holeEdges_iff])
          _ = (Finset.univ : Finset (Fin G.numEdges)).card :=
              Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _) |>.symm
          _ = G.numEdges := by simp
      omega
    have hmul_L : L * (Δ_L ^ 2 * 2 ^ Δ_L + 1) = L * (Δ_L ^ 2 * 2 ^ Δ_L) + L := by ring
    have hmul_R : R * (Δ_R + 1 + Δ_R ^ 2) = R * (Δ_R + 1) + R * Δ_R ^ 2 := by ring
    omega

/-- Explicit `O(1)`-degree (`≤ 12`), `O(n)`-size (`≤ (n + 1) * 2 ^ 32`) `FourierSoSProof ℝ`
refutation of `graphFPHPCNF (explicitBoundaryGraph n hn)` via `[GHP02]` +
`bool_to_fourier_sos_cnf_switch`. -/
theorem ghp_graphFPHP_fourierSoS_ub (n : Nat) (hn : 1000 ≤ n) :
    ∃ π : FourierSoSProof ℝ ((graphFPHPCNF (explicitBoundaryGraph n hn)).map (mlClause ℝ)) [],
      π.deg ≤ 12 ∧ π.size ≤ (n + 1) * 2 ^ 32 := by
  let G := explicitBoundaryGraph n hn
  have hL : ∀ i : Fin (n + 1), (G.pigeonEdges i).length ≤ 12 := fun i => by
    have := explicitBoundaryGraph_left_deg n hn i
    rwa [card_phpToBipartiteGraph_eq] at this
  have hR : ∀ j : Fin n, (G.holeEdges j).length ≤ 24 := (explicitBoundaryGraph_maxDegree n hn).2
  have hnumE : G.numEdges ≤ 12 * (n + 1) := by
    have hsub : (Finset.univ : Finset (Fin G.numEdges)) ⊆
        (Finset.univ : Finset (Fin (n + 1))).biUnion fun i => (G.pigeonEdges i).toFinset :=
      fun e _ => Finset.mem_biUnion.mpr ⟨G.src e, Finset.mem_univ _,
        List.mem_toFinset.mpr ((G.mem_pigeonEdges_iff _ _).mpr rfl)⟩
    calc G.numEdges = (Finset.univ : Finset (Fin G.numEdges)).card := by simp
      _ ≤ ((Finset.univ : Finset (Fin (n + 1))).biUnion fun i => (G.pigeonEdges i).toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin (n + 1), (G.pigeonEdges i).toFinset.card := Finset.card_biUnion_le
      _ = ∑ i : Fin (n + 1), (G.pigeonEdges i).length :=
          Finset.sum_congr rfl fun i _ => List.toFinset_card_of_nodup (G.pigeonEdges_nodup i)
      _ ≤ 12 * (n + 1) := le_trans (Finset.sum_le_sum fun i _ => hL i) (by simp [Nat.mul_comm])
  obtain ⟨π₀, hdeg₀, hsz₀⟩ := ghp_graphFPHP_realSoS_ub G (Nat.lt_succ_self n) hL hR
  obtain ⟨π, hdeg, _, hsz⟩ := bool_to_fourier_sos_cnf_switch π₀
  refine ⟨π, le_trans hdeg (le_trans hdeg₀ (by decide)), ?_⟩
  have hsz_lin : realSoSSize π₀ ≤ (n + 1) * 2 ^ 20 := by
    have h12 : 12 ^ 2 * 2 ^ 12 + 1 = 589825 := by decide
    have h24 : 24 + 1 + 24 ^ 2 = 601 := by decide
    have h20 : 2 ^ 20 = 1048576 := by decide
    rw [h12, h24] at hsz₀; rw [h20]; omega
  calc π.size ≤ realSoSSize π₀ * 2 ^ π₀.deg := hsz
    _ ≤ ((n + 1) * 2 ^ 20) * 2 ^ 12 :=
        Nat.mul_le_mul hsz_lin (Nat.pow_le_pow_right (by decide) (le_trans hdeg₀ (by decide)))
    _ = (n + 1) * 2 ^ 32 := by ring

/-- Explicit `O(1)`-degree (`≤ 48`), `O(n)`-size (`≤ (n + 1) * 2 ^ 44`) `FourierSoSProof ℝ`
refutation of `xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn))` via `[GHP02]` +
`sokolov_sos_xorSplit_lift`. -/
theorem ghp_xorSubst_graphFPHP_fourierSoS_ub (n : Nat) (hn : 1000 ≤ n) :
    ∃ π : FourierSoSProof ℝ
        ((xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn))).map (mlClause ℝ)) [],
      π.deg ≤ 48 ∧ π.size ≤ (n + 1) * 2 ^ 44 := by
  let G := explicitBoundaryGraph n hn
  have hL : ∀ i : Fin (n + 1), (G.pigeonEdges i).length ≤ 12 := fun i => by
    have := explicitBoundaryGraph_left_deg n hn i
    rwa [card_phpToBipartiteGraph_eq] at this
  have hml : cnfMaxLen (graphFPHPCNF G) ≤ 12 :=
    PNP.PCRMultilinearizationCore.cnfMaxLen_le_of_all fun cl hcl => by
      rcases List.mem_append.mp hcl with h1 | hfunc
      · rcases List.mem_append.mp h1 with htot | hinj
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot; simpa using hL i
        · obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hinj
          rw [pairwiseNegClauses_length _ cl hc]; decide
      · obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hfunc
        rw [pairwiseNegClauses_length _ cl hc]; decide
  obtain ⟨π₀, hdeg₀, hsz₀⟩ := ghp_graphFPHP_fourierSoS_ub n hn
  obtain ⟨π, hdeg, hsz⟩ := sokolov_sos_xorSplit_lift π₀
  dsimp only [G] at hml
  refine ⟨π, by omega, ?_⟩
  calc π.size ≤ π₀.size * 2 ^ cnfMaxLen (graphFPHPCNF G) := hsz
    _ ≤ ((n + 1) * 2 ^ 32) * 2 ^ 12 :=
        Nat.mul_le_mul hsz₀ (Nat.pow_le_pow_right (by decide) hml)
    _ = (n + 1) * 2 ^ 44 := by ring

/-! ### Sokolov (*STOC* '20, §§5–6) `PCR` / `PCR^F_{±1}` Lower Bounds & Master Separation -/

/-- **Sokolov Theorem 5.10 (`sokolov_thm_5_10`):** Over every field `F` with `(2 : F) ≠ 0` and
every `n ≥ 2000000`, every `{±1}` quotient `PCR` refutation `FourierPCRMLProof F` of either
`graphFPHPCNF (explicitBoundaryGraph n hn)` or `xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn))`
requires linear degree `≥ n / 80000`. -/
theorem sokolov_thm_5_10 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (hn : 2000000 ≤ n) :
    let hn' : 1000 ≤ n := by omega
    let G := explicitBoundaryGraph n hn'
    (∀ π : FourierPCRMLProof F ((graphFPHPCNF G).map (mlClause F)), n / 80000 ≤ π.deg) ∧
    (∀ π : FourierPCRMLProof F ((xorSubstCNF (graphFPHPCNF G)).map (mlClause F)),
      n / 80000 ≤ π.deg) := by
  intro hn' G
  obtain ⟨_, hml, _, hPC, _⟩ := mn15_thm_4_10 F (by omega : 80000 ≤ n)
  dsimp only [G] at *
  refine ⟨fun π => ?_, fun π => ?_⟩
  · have hlb := fourierPCRML_deg_lb_of_pc_deg_lb h2 (W := n / 80000 + 1) (by omega) hPC π
    omega
  · obtain ⟨π_pc, hdeg_pc, _⟩ := fourierPCRML_to_pc_switch h2 π
    obtain ⟨π₀, hdeg₀⟩ := flmnv_xorSubst_pc_degree_pullback π_pc
    have hlb := hPC π₀
    have hml_x : cnfMaxLen (xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn'))) ≤ 24 :=
      le_trans (cnfMaxLen_xorSubstCNF_le _) (by omega)
    omega

/-- **Unconditional Linear `{±1}` Quadratic-Representation Degree Lower Bound
(`sokolov_fourierPCR_qDeg_lb`):** Over every field `F` with `(2 : F) ≠ 0` and `n ≥ 4000000`,
every `FourierPCRMLProof F` of `graphFPHPCNF G` or `xorSubstCNF (graphFPHPCNF G)` has lazy
quadratic degree `π.qDeg ≥ n / 160000`. -/
theorem sokolov_fourierPCR_qDeg_lb (F : Type) [Field F] (h2 : (2 : F) ≠ 0)
    {n : Nat} (hn : 4000000 ≤ n) :
    let hn' : 1000 ≤ n := by omega
    let G := explicitBoundaryGraph n hn'
    (∀ π : FourierPCRMLProof F ((graphFPHPCNF G).map (mlClause F)), n / 160000 ≤ π.qDeg) ∧
    (∀ π : FourierPCRMLProof F ((xorSubstCNF (graphFPHPCNF G)).map (mlClause F)),
      n / 160000 ≤ π.qDeg) := by
  intro hn' G
  obtain ⟨_, hml, _, _, _⟩ := mn15_thm_4_10 F (by omega : 80000 ≤ n)
  obtain ⟨hdeg1, hdeg2⟩ := sokolov_thm_5_10 F h2 (by omega : 2000000 ≤ n)
  dsimp only [G] at *
  have hax1 : ∀ f ∈ (graphFPHPCNF (explicitBoundaryGraph n hn')).map (mlClause F), f.deg ≤ 12 := fun f hf => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact le_trans (deg_mlClause_le h2 c) (le_trans (length_le_cnfMaxLen hc) hml)
  have hax2 : ∀ f ∈ (xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn'))).map (mlClause F),
      f.deg ≤ 24 := fun f hf => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    exact le_trans (deg_mlClause_le h2 c)
      (le_trans (length_le_cnfMaxLen hc) (le_trans (cnfMaxLen_xorSubstCNF_le _) (by omega)))
  refine ⟨fun π => ?_, fun π => ?_⟩
  · obtain ⟨π', hdeg', _⟩ := pcr_qDeg_le_implies_deg_le_two_mul hax1 π le_rfl
    have hlb := hdeg1 π'; omega
  · obtain ⟨π', hdeg', _⟩ := pcr_qDeg_le_implies_deg_le_two_mul hax2 π le_rfl
    have hlb := hdeg2 π'; omega

/-- **Sokolov Corollary 5.11 / FLMNV-MN15 Linear-Exponent `PCR` Size Lower Bound
(`sokolov_cor_5_11`):** Over **EVERY `[Field F]`** (including characteristic `2`) and every
`n ≥ 1600000`, `xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn))` is an unsatisfiable
constant-width (`≤ 24`), linear-variable (`≤ 24 * (n + 1)`) CNF requiring `PCRProof F` degree
`≥ n / 80000 + 1` and linear-exponent monomial size `≥ 2 ^ ((n / 160000 - 1) / 3)`. -/
theorem sokolov_cor_5_11 (F : Type) [Field F] {n : Nat} (hn : 1600000 ≤ n) :
    let hn' : 1000 ≤ n := by omega
    let G := explicitBoundaryGraph n hn'
    (xorSubstCNF (graphFPHPCNF G)).Unsatisfiable ∧
    cnfMaxLen (xorSubstCNF (graphFPHPCNF G)) ≤ 24 ∧
    2 * G.numEdges ≤ 24 * (n + 1) ∧
    (∀ π : PCRProof F (xorSubstCNF (graphFPHPCNF G)),
      n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 160000 - 1) / 3) ≤ π.size) := by
  intro hn' G
  obtain ⟨hunsat, hml, hnumE, hPC, hPCR⟩ := mn15_thm_4_10 F (by omega : 80000 ≤ n)
  dsimp only [G] at *
  refine ⟨(xorSubst_unsat_iff _).mpr hunsat,
    le_trans (cnfMaxLen_xorSubstCNF_le _) (by omega), by omega, fun π => ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨π₀, hdeg₀⟩ := PNP.FLMNVPCRVsPCSeparation.flmnv_xorSubst_pcr_to_pcr_deg_le _ π
    exact le_trans (hPCR π₀).1 hdeg₀
  · let L := n / 160000 - 1
    exact flmnv_xorSubst_pcr_exp_size_lb_of_pc_deg (L := L) (graphFPHPCNF (explicitBoundaryGraph n hn'))
      (by dsimp only [L]; omega)
      (fun π₀ => by have := hPC π₀; dsimp only [L]; omega) π

/-- **Sokolov Theorem 6.3 (`sokolov_thm_6_3`):** Over every field `F` with `(2 : F) ≠ 0`, there
exist universal simulation constants `c k : Nat` such that for all `n ≥ 1600000`, every `{±1}`
quotient `PCR` refutation `π : FourierPCRMLProof F ((xorSubstCNF (graphFPHPCNF G)).map (mlClause F))`
satisfies the linear-exponent size-degree lower bound
`2 ^ ((n / 160000 - 1) / 3) ≤ c * (((2 * G.numEdges + 1) ^ 2 * (π.deg + 28) * (π.size + 2) ^ 3 *`
`2 ^ (2 * π.deg + 150) + 1) + cnfSize (xorSubstCNF (graphFPHPCNF G)) + 2 * G.numEdges + 2) ^ k`,
forcing `2 ^ Ω(n)` monomial size for all sublinear-degree refutations. -/
theorem sokolov_thm_6_3 (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ c k : Nat, ∀ {n : Nat} (hn : 1600000 ≤ n),
      let hn' : 1000 ≤ n := by omega
      let G := explicitBoundaryGraph n hn'
      let F_xor := xorSubstCNF (graphFPHPCNF G)
      ∀ π : FourierPCRMLProof F (F_xor.map (mlClause F)),
        2 ^ ((n / 160000 - 1) / 3) ≤
          c * (((2 * G.numEdges + 1) ^ 2 * (π.deg + 28) * (π.size + 2) ^ 3 *
            2 ^ (2 * π.deg + 150) + 1) + cnfSize F_xor + 2 * G.numEdges + 2) ^ k := by
  obtain ⟨c, k, hsim⟩ := fourierPCRML_size_lb_of_pcr_size_lb F h2
  refine ⟨c, k, ?_⟩
  intro n hn hn' G F_xor π
  obtain ⟨_, hml, _, hPCR⟩ := sokolov_cor_5_11 F hn
  dsimp only [F_xor, G] at *
  have h1 := hsim (E := (n / 160000 - 1) / 3) (cnf := xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn')))
    (fun π₀ => (hPCR π₀).2) π
  refine le_trans h1 (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ k))
  have hpow : 2 ^ (2 * π.deg + 6 * cnfMaxLen (xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn'))) + 6) ≤
      2 ^ (2 * π.deg + 150) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hmul : (2 * (explicitBoundaryGraph n hn').numEdges + 1) ^ 2 *
        (π.deg + cnfMaxLen (xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn'))) + 4) *
        (π.size + 2) ^ 3 *
        2 ^ (2 * π.deg + 6 * cnfMaxLen (xorSubstCNF (graphFPHPCNF (explicitBoundaryGraph n hn'))) + 6) ≤
      (2 * (explicitBoundaryGraph n hn').numEdges + 1) ^ 2 * (π.deg + 28) * (π.size + 2) ^ 3 *
        2 ^ (2 * π.deg + 150) :=
    Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hpow
  omega

/-- **Master `SOS_{±1}` vs. `PCR` / `PCR^F_{±1}` Separation (`sokolov_thm_6_6`, Sokolov *STOC* '20
Theorem 6.6 + Mikša–Nordström *CCC* '15 Theorem 4.10 + `[GHP02]`):**
For every `n ≥ 4000000`, the explicit constant-width linear-size CNF family
`F_n := graphFPHPCNF (explicitBoundaryGraph n hn)` and its `XOR_2`-lifted counterpart
`F_n ∘ XOR_2 := xorSubstCNF F_n` simultaneously exhibit:
1. Unsatisfiability, constant width (`≤ 12` / `≤ 24`), and `O(n)` variable count;
2. **`SOS_{±1}` upper bound (`[GHP02]`):** `O(1)`-degree (`≤ 12` / `≤ 48`), `O(n)`-size
   (`≤ (n + 1) * 2 ^ 32` / `≤ (n + 1) * 2 ^ 44`) `FourierSoSProof ℝ` refutations;
3. **`PCR` lower bound (every `[Field F]`):** unconditional `Ω(n)` degree and `2 ^ Ω(n)` monomial
   size (`2 ^ ((n / 160000 - 1) / 3)` on `F_n ∘ XOR_2`);
4. **`PCR^F_{±1}` lower bound (every `[Field F]` with `2 ≠ 0`):** unconditional `Ω(n)` degree
   (`≥ n / 80000`) and quadratic degree (`π.qDeg ≥ n / 160000`), plus the linear-exponent
   size-degree tradeoff `sokolov_thm_6_3`. -/
theorem sokolov_thm_6_6 {n : Nat} (hn : 4000000 ≤ n) :
    let hn' : 1000 ≤ n := by omega
    let G := explicitBoundaryGraph n hn'
    let F_n := graphFPHPCNF G
    let F_xor := xorSubstCNF F_n
    (F_n.Unsatisfiable ∧ F_xor.Unsatisfiable ∧ cnfMaxLen F_n ≤ 12 ∧ cnfMaxLen F_xor ≤ 24 ∧
      G.numEdges ≤ 12 * (n + 1)) ∧
    ((∃ π : FourierSoSProof ℝ (F_n.map (mlClause ℝ)) [], π.deg ≤ 12 ∧ π.size ≤ (n + 1) * 2 ^ 32) ∧
      (∃ π : FourierSoSProof ℝ (F_xor.map (mlClause ℝ)) [],
        π.deg ≤ 48 ∧ π.size ≤ (n + 1) * 2 ^ 44)) ∧
    (∀ (F : Type) [Field F],
      (∀ π : PCRProof F F_n,
        n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 80000 - 12) ^ 2 / (96 * (n + 1))) ≤ π.size) ∧
      (∀ π : PCRProof F F_xor,
        n / 80000 + 1 ≤ π.deg ∧ 2 ^ ((n / 160000 - 1) / 3) ≤ π.size)) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      (∀ π : FourierPCRMLProof F (F_n.map (mlClause F)),
        n / 80000 ≤ π.deg ∧ n / 160000 ≤ π.qDeg) ∧
      (∀ π : FourierPCRMLProof F (F_xor.map (mlClause F)),
        n / 80000 ≤ π.deg ∧ n / 160000 ≤ π.qDeg)) := by
  intro hn' G F_n F_xor
  obtain ⟨hunsat_n, hml_n, hnumE, _, _⟩ := mn15_thm_4_10 ℚ (by omega : 80000 ≤ n)
  obtain ⟨hunsat_x, hml_x, _, _⟩ := sokolov_cor_5_11 ℚ (by omega : 1600000 ≤ n)
  refine ⟨⟨hunsat_n, hunsat_x, hml_n, hml_x, hnumE⟩,
    ⟨ghp_graphFPHP_fourierSoS_ub n hn', ghp_xorSubst_graphFPHP_fourierSoS_ub n hn'⟩,
    fun F _ => ⟨(mn15_thm_4_10 F (by omega : 80000 ≤ n)).2.2.2.2,
      (sokolov_cor_5_11 F (by omega : 1600000 ≤ n)).2.2.2⟩,
    fun F _ h2 => ?_⟩
  obtain ⟨hd1, hd2⟩ := sokolov_thm_5_10 F h2 (by omega : 2000000 ≤ n)
  obtain ⟨hq1, hq2⟩ := sokolov_fourierPCR_qDeg_lb F h2 hn
  exact ⟨fun π => ⟨hd1 π, hq1 π⟩, fun π => ⟨hd2 π, hq2 π⟩⟩

end SokolovSplitAndGHP

end PNP.SokolovSplitExpanderAndMN15Core
