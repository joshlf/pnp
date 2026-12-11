/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3FormulaDualityCore
import PNP.UniversalDepth2ApproxAndAC0pCorrelationCore
import PNP.WidthReducedCodingAndParityFormulaLBTheorem
import PNP.HeytingFPBinaryBridge
import PNP.OptimalProofSystems
import PNP.GrandBarrierSynthesis

/-!
# `Hir17` Depth-3 Formula Duality, `AC⁰[p]` Correlation, & `Parity_n` Atlas

Synthesizes the full `Hir17` formalization (`https://arxiv.org/abs/1705.03588`; ECCC `TR17-092`,
`https://eccc.weizmann.ac.il/report/2017/092/`) across zero-Mathlib `Init` types (`0` direct
Mathlib imports):

1. **Exact Small-Cube Witnesses (`Section 1`):**
   - `Parity_3`: proves `L_3(Parity_3) = 4`, `D(Parity_3) = 1 / 4` (attained by the uniform
     distribution on `Parity_3⁻¹(1)`), via an explicit 4-clause CNF witness and one-sided CNF
     trichotomy combined with `hir17_theorem_6_duality`.
   - `Maj_3`: proves `L_3^+(Maj_3) = 3`, `D^+(Maj_3) = 1 / 3`, and hitting-set ratio
     `T(3, 2) = 1` via an explicit 3-clause monotone CNF and middle-slice correlation bound
     combined with `hir17_theorem_6_monotone_duality` and
     `hir17_corollary_11_hypergraph_hitting_ratio`.
2. **Physical `Type 0` Clocked `BinaryMachine` & Proof-System Anchors (`Section 2`):**
   - Proves `BMPolyTimeFn` computability of word parity `w.foldl xor false` via
     `core_loopBits_bounded` and `corePolyTimeFn_iff_bmPolyTimeFn`, and anchors to
     `OptimalProofSystems.certified_enumerator_sound`.
3. **Unconditional `Hir17` Master Atlas & Isolated `Peano` Barrier Synthesis (`Section 3`):**
   - Bundles `Theorem 6`, `Corollary 9`, `Proposition 10`, `Corollary 11`, `Lemma 16`,
     `Theorem 15`, `Theorem 4`, `Theorem 22`, `Corollary 23`, `Theorem 24`, and the quadratic
     `Ω(s² / log s)` depth-3 circuit-vs-formula separation without any arithmetic consistency
     assumption (`Peano`-free).
   - Pairs the unconditional `Hir17` atlas with
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under explicit
     `[Entailment.Consistent Peano]` isolation.
-/

namespace PNP.Hir17Depth3DualityAtlas

open PNP.IPZSparsificationCore
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Depth3FormulaDualityCore
open PNP.UniversalDepth2ApproxAndAC0pCorrelationCore
open PNP.WidthReducedCodingAndParityFormulaLBTheorem
open PNP.HeytingRefutationLattice (fstWord sndWord)
open PNP.HeytingFPBinaryBridge
open PNP.OptimalProofSystems
open PNP.GrandBarrierSynthesis
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Concrete `Parity_3` (`L_3 = 4, D = 1/4`) & `Maj_3` (`L_3^+ = 3, D^+ = 1/3`) Witnesses -/

section SmallCubeWitnesses

private def c3 (b0 b1 b2 : Bool) : Cube 3 := fun i =>
  match i with
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2

private theorem fin3_cases (i : Fin 3) :
    i = ⟨0, by decide⟩ ∨ i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ := by
  rcases i with ⟨v, hv⟩
  rcases v with _ | _ | _ | v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exfalso; omega

private theorem cube3_cases (x : Cube 3) :
    (x = c3 false false false ∨ x = c3 false true true ∨
      x = c3 true false true ∨ x = c3 true true false) ∨
    (x = c3 true false false ∨ x = c3 false true false ∨
      x = c3 false false true ∨ x = c3 true true true) := by
  have hmk : ∀ b0 b1 b2, x ⟨0, by decide⟩ = b0 → x ⟨1, by decide⟩ = b1 →
      x ⟨2, by decide⟩ = b2 → x = c3 b0 b1 b2 := by
    intro b0 b1 b2 h0 h1 h2
    funext ⟨k, hk⟩
    rcases k with _ | _ | _ | k
    · exact h0
    · exact h1
    · exact h2
    · exfalso; omega
  cases h0 : x ⟨0, by decide⟩ <;> cases h1 : x ⟨1, by decide⟩ <;> cases h2 : x ⟨2, by decide⟩
  · exact Or.inl (Or.inl (hmk _ _ _ h0 h1 h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hmk _ _ _ h0 h1 h2))))
  · exact Or.inr (Or.inr (Or.inl (hmk _ _ _ h0 h1 h2)))
  · exact Or.inl (Or.inr (Or.inl (hmk _ _ _ h0 h1 h2)))
  · exact Or.inr (Or.inl (hmk _ _ _ h0 h1 h2))
  · exact Or.inl (Or.inr (Or.inr (Or.inl (hmk _ _ _ h0 h1 h2))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (hmk _ _ _ h0 h1 h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hmk _ _ _ h0 h1 h2))))

private theorem cube3_even_of_parity_false {e : Cube 3} (he : parityBool 3 e = false) :
    e = c3 false false false ∨ e = c3 false true true ∨
      e = c3 true false true ∨ e = c3 true true false := by
  rcases cube3_cases e with h | h
  · exact h
  · exfalso
    rcases h with rfl | rfl | rfl | rfl
    · rw [show parityBool 3 (c3 true false false) = true by decide] at he; cases he
    · rw [show parityBool 3 (c3 false true false) = true by decide] at he; cases he
    · rw [show parityBool 3 (c3 false false true) = true by decide] at he; cases he
    · rw [show parityBool 3 (c3 true true true) = true by decide] at he; cases he

/-- Explicit 4-clause CNF computing `Parity_3` (`(x₀∨x₁∨x₂)∧(x₀∨¬x₁∨¬x₂)∧(¬x₀∨x₁∨¬x₂)∧(¬x₀∨¬x₁∨x₂)`). -/
def parity3CNF : CNF 3 :=
  { ({⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, true⟩, ⟨⟨2, by decide⟩, true⟩} : Clause 3),
    ({⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, false⟩, ⟨⟨2, by decide⟩, false⟩} : Clause 3),
    ({⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, true⟩, ⟨⟨2, by decide⟩, false⟩} : Clause 3),
    ({⟨⟨0, by decide⟩, false⟩, ⟨⟨1, by decide⟩, false⟩, ⟨⟨2, by decide⟩, true⟩} : Clause 3) }

/-- `parity3CNF` has cardinality at most `4` and `[parity3CNF]` computes `parityBool 3`. -/
theorem parity3CNF_spec :
    parity3CNF.card ≤ 4 ∧ ∀ x : Cube 3, d3Eval [parity3CNF] x = parityBool 3 x := by
  refine ⟨?_, fun x => ?_⟩
  · have h4 : parity3CNF.card ≤ 4 := by decide
    exact h4
  · have hsingle : d3Eval [parity3CNF] x = cnfEval parity3CNF x := by
      simp [d3Eval]
    rw [hsingle, Bool.eq_iff_iff, cnfEval_eq_true_iff]
    rcases cube3_cases x with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
      · simp only [cnfHolds, clauseHolds, parity3CNF, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        decide

private theorem card_support_parity3 : Fintype.card (Support (parityBool 3)) = 4 := by
  rw [Fintype.card_subtype]
  decide

private theorem nonTaut3_clause_kills_two_even {C : Clause 3} (hnt : IsNonTautClause C)
    {e₁ e₂ : Cube 3} (he1p : parityBool 3 e₁ = false) (he2p : parityBool 3 e₂ = false)
    (hne : e₁ ≠ e₂) (hf1 : ¬ clauseHolds e₁ C) (hf2 : ¬ clauseHolds e₂ C) :
    C.card ≤ 1 := by
  have h1 : ∀ l ∈ C, e₁ l.var ≠ l.val := fun l hl heq => hf1 ⟨l, hl, heq⟩
  have h2 : ∀ l ∈ C, e₂ l.var ≠ l.val := fun l hl heq => hf2 ⟨l, hl, heq⟩
  have hdiff : ∃ i j : Fin 3, i ≠ j ∧ e₁ i ≠ e₂ i ∧ e₁ j ≠ e₂ j := by
    rcases cube3_even_of_parity_false he1p with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false he2p with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact absurd rfl hne
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · exact absurd rfl hne
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by decide, by decide, by decide⟩
    · exact absurd rfl hne
  obtain ⟨i, j, hij, hdi, hdj⟩ := hdiff
  have hvar_sub : C.image Lit.var ⊆ ({i, j}ᶜ : Finset (Fin 3)) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
    rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    rintro (hvi | hvj)
    · have ha := h1 l hl
      have hb := h2 l hl
      rw [hvi] at ha hb
      cases hx1 : e₁ i <;> cases hx2 : e₂ i <;> cases hlval : l.val <;> simp_all
    · have ha := h1 l hl
      have hb := h2 l hl
      rw [hvj] at ha hb
      cases hx1 : e₁ j <;> cases hx2 : e₂ j <;> cases hlval : l.val <;> simp_all
  have hc_compl : ({i, j}ᶜ : Finset (Fin 3)).card ≤ 1 := by
    have hu : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hij
    rw [Finset.card_compl, Fintype.card_fin, hu]
  exact ((nonTautClause_var_card hnt).1.symm.le).trans
    ((Finset.card_le_card hvar_sub).trans hc_compl)

private theorem exists_clause_covering_card_le {n : Nat} {E : Finset (Cube n)} {ϕ : CNF n}
    (hfail : ∀ e ∈ E, cnfEval ϕ e = false)
    (hinj : ∀ C ∈ ϕ, ∀ e₁ ∈ E, ∀ e₂ ∈ E,
      ¬ clauseHolds e₁ C → ¬ clauseHolds e₂ C → e₁ = e₂) :
    E.card ≤ ϕ.card := by
  classical
  have hex : ∀ e ∈ E, ∃ C ∈ ϕ, ¬ clauseHolds e C := by
    intro e he
    have hfl := hfail e he
    rw [← Bool.not_eq_true, cnfEval_eq_true_iff] at hfl
    have hnot : ¬ ∀ C ∈ ϕ, clauseHolds e C := hfl
    by_contra hnone
    apply hnot
    intro C hC
    by_contra hc
    exact hnone ⟨C, hC, hc⟩
  let pick : Cube n → Clause n := fun e =>
    if h : ∃ C ∈ ϕ, ¬ clauseHolds e C then Classical.choose h else ∅
  refine Finset.card_le_card_of_injOn pick (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_)
  · have h := hex e he
    dsimp only [pick]
    simp only [h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  · have h1 := hex e₁ he₁
    have h2 := hex e₂ he₂
    dsimp only [pick] at heq
    simp only [h1, h2, ↓reduceDIte] at heq
    have hc1 := Classical.choose_spec h1
    have hc2 := Classical.choose_spec h2
    exact hinj _ hc1.1 e₁ he₁ e₂ he₂ hc1.2 (heq ▸ hc2.2)

private theorem filter_parity3_lit_card_eq2 (l₀ : Lit 3) :
    (Finset.univ.filter fun x : Cube 3 => parityBool 3 x = true ∧ x l₀.var = l₀.val).card = 2 := by
  rcases l₀ with ⟨i, b⟩
  rcases fin3_cases i with rfl | rfl | rfl <;> cases b <;> decide

private theorem filter_even3_lit_card_eq2 (l₀ : Lit 3) :
    (Finset.univ.filter fun x : Cube 3 => parityBool 3 x = false ∧ x l₀.var = l₀.val).card = 2 := by
  rcases l₀ with ⟨i, b⟩
  rcases fin3_cases i with rfl | rfl | rfl <;> cases b <;> decide

private theorem two_even_agree_two_coords {a b : Fin 3} (hab : a ≠ b) {u v : Cube 3}
    (hu : parityBool 3 u = false) (hv : parityBool 3 v = false)
    (hua : u a = v a) (hub : u b = v b) : u = v := by
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases fin3_cases b with rfl | rfl | rfl
  · exact absurd rfl hab
  · rcases cube3_even_of_parity_false hu with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hua hub; decide)
  · rcases cube3_even_of_parity_false hu with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hua hub; decide)
  · rcases cube3_even_of_parity_false hu with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hua hub; decide)
  · exact absurd rfl hab
  · rcases cube3_even_of_parity_false hu with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hua hub; decide)
  · rcases cube3_even_of_parity_false hu with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hua hub; decide)
  · rcases cube3_even_of_parity_false hu with rfl | rfl | rfl | rfl <;>
      rcases cube3_even_of_parity_false hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hua hub; decide)
  · exact absurd rfl hab

private theorem parity3_one_sided_acc_le_card (ϕ : CNF 3) (h1 : IsOneSidedCNF (parityBool 3) ϕ) :
    (Finset.univ.filter fun u : Support (parityBool 3) => cnfEval ϕ u.1 = true).card ≤ ϕ.card := by
  classical
  let ϕ' := stripTautCNF ϕ
  have hspec := stripTautCNF_spec ϕ
  have heq_acc : (Finset.univ.filter fun u : Support (parityBool 3) => cnfEval ϕ u.1 = true).card =
      (Finset.univ.filter fun u : Support (parityBool 3) => cnfEval ϕ' u.1 = true).card := by
    congr 1; apply Finset.ext; intro u; simp [ϕ', hspec.2.2]
  rw [heq_acc]
  let acc := (Finset.univ.filter fun u : Support (parityBool 3) => cnfEval ϕ' u.1 = true).card
  change acc ≤ ϕ.card
  suffices hle' : acc ≤ ϕ'.card from hle'.trans hspec.1
  have hacc_le4 : acc ≤ 4 := by
    calc
      acc ≤ (Finset.univ : Finset (Support (parityBool 3))).card := Finset.card_filter_le _ _
      _ = 4 := by rw [Finset.card_univ, card_support_parity3]
  by_cases hacc0 : acc = 0
  · rw [hacc0]; exact Nat.zero_le _
  have hnoEmpty : (∅ : Clause 3) ∉ ϕ' := by
    intro hmem
    have hzero : acc = 0 := by
      dsimp only [acc]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u _ htr
      obtain ⟨l, hl, _⟩ := (cnfEval_eq_true_iff ϕ' u.1).mp htr ∅ hmem
      exact Finset.notMem_empty l hl
    exact hacc0 hzero
  have h1' : IsOneSidedCNF (parityBool 3) ϕ' := fun x hx =>
    h1 x ((hspec.2.2 x) ▸ hx)
  let evens : Finset (Cube 3) := Finset.univ.filter fun x : Cube 3 => parityBool 3 x = false
  have hevens_card : evens.card = 4 := by decide
  have hevens_false : ∀ e ∈ evens, cnfEval ϕ' e = false := by
    intro e he
    rw [← Bool.not_eq_true]
    intro htr
    have hpe := h1' e htr
    have hpf := (Finset.mem_filter.mp he).2
    rw [hpf] at hpe; cases hpe
  by_cases hsmall : ∃ C ∈ ϕ', C.card ≤ 1
  · obtain ⟨C₀, hC₀mem, hC₀card⟩ := hsmall
    have hC₀_eq1 : C₀.card = 1 := by
      have : C₀.card ≠ 0 := fun h0 => hnoEmpty ((Finset.card_eq_zero.mp h0) ▸ hC₀mem)
      omega
    obtain ⟨l₀, rfl⟩ := Finset.card_eq_one.mp hC₀_eq1
    have hl₀_eq : ∀ u : Support (parityBool 3), cnfEval ϕ' u.1 = true → u.1 l₀.var = l₀.val := by
      intro u hu
      obtain ⟨l, hl, hlu⟩ := (cnfEval_eq_true_iff ϕ' u.1).mp hu {l₀} hC₀mem
      rcases Finset.mem_singleton.mp hl with rfl
      exact hlu
    have hacc_le2 : acc ≤ 2 := by
      let tgt := Finset.univ.filter fun x : Cube 3 => parityBool 3 x = true ∧ x l₀.var = l₀.val
      have hinj : acc ≤ tgt.card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hl₀_eq u (Finset.mem_filter.mp hu).2⟩
      exact hinj.trans_eq (filter_parity3_lit_card_eq2 l₀)
    let evens2 := Finset.univ.filter fun e : Cube 3 => parityBool 3 e = false ∧ e l₀.var = l₀.val
    have hevens2_card : evens2.card = 2 := filter_even3_lit_card_eq2 l₀
    let ϕ'' := ϕ'.erase {l₀}
    have hfail2 : ∀ e ∈ evens2, cnfEval ϕ'' e = false := by
      intro e he
      have hev : e ∈ evens := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
      have hfl := hevens_false e hev
      rw [← Bool.not_eq_true, cnfEval_eq_true_iff] at hfl ⊢
      intro hall
      apply hfl
      intro C hC
      by_cases hEq : C = {l₀}
      · subst hEq
        exact ⟨l₀, Finset.mem_singleton_self _, (Finset.mem_filter.mp he).2.2⟩
      · exact hall C (Finset.mem_erase.mpr ⟨hEq, hC⟩)
    have hinj2 : ∀ C ∈ ϕ'', ∀ e₁ ∈ evens2, ∀ e₂ ∈ evens2,
        ¬ clauseHolds e₁ C → ¬ clauseHolds e₂ C → e₁ = e₂ := by
      intro C hC e₁ he1 e₂ he2 hf1 hf2
      by_contra hne
      have hCmem : C ∈ ϕ' := Finset.mem_of_mem_erase hC
      have hCnt : IsNonTautClause C := hspec.2.1 C hCmem
      have he1p : parityBool 3 e₁ = false := (Finset.mem_filter.mp he1).2.1
      have he2p : parityBool 3 e₂ = false := (Finset.mem_filter.mp he2).2.1
      have hC_le1 : C.card ≤ 1 := nonTaut3_clause_kills_two_even hCnt he1p he2p hne hf1 hf2
      have hC_eq1 : C.card = 1 := by
        have : C.card ≠ 0 := fun h0 => hnoEmpty ((Finset.card_eq_zero.mp h0) ▸ hCmem)
        omega
      obtain ⟨l₁, rfl⟩ := Finset.card_eq_one.mp hC_eq1
      have h1e : e₁ l₁.var ≠ l₁.val := fun h => hf1 ⟨l₁, Finset.mem_singleton_self _, h⟩
      have h2e : e₂ l₁.var ≠ l₁.val := fun h => hf2 ⟨l₁, Finset.mem_singleton_self _, h⟩
      have hvar_eq : l₁.var = l₀.var := by
        by_contra hvn
        have he1_ev := (Finset.mem_filter.mp he1).2.1
        have he2_ev := (Finset.mem_filter.mp he2).2.1
        have he1_l0 := (Finset.mem_filter.mp he1).2.2
        have he2_l0 := (Finset.mem_filter.mp he2).2.2
        have heq_l1 : e₁ l₁.var = e₂ l₁.var := by
          cases a : e₁ l₁.var <;> cases b : e₂ l₁.var <;> cases c : l₁.val <;> simp_all
        exact hne (two_even_agree_two_coords (Ne.symm hvn) he1_ev he2_ev
          (he1_l0.trans he2_l0.symm) heq_l1)
      have hval_eq : l₁.val = !(l₀.val) := by
        have he1_l0 := (Finset.mem_filter.mp he1).2.2
        rw [← hvar_eq] at he1_l0
        have hneq : l₁.val ≠ l₀.val := fun h => h1e (he1_l0.trans h.symm)
        cases h0 : l₀.val <;> cases h1 : l₁.val <;> simp_all
      have hzero : acc = 0 := by
        dsimp only [acc]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hu
        have hu1 := hl₀_eq u hu
        obtain ⟨l, hl, hlu⟩ := (cnfEval_eq_true_iff ϕ' u.1).mp hu {l₁} (Finset.mem_of_mem_erase hC)
        rcases Finset.mem_singleton.mp hl with rfl
        rw [hvar_eq, hval_eq, hu1] at hlu
        have hnot : ∀ b : Bool, b ≠ !b := by decide
        exact absurd hlu (hnot l₀.val)
      exact hacc0 hzero
    have hcard_er : evens2.card ≤ ϕ''.card := exists_clause_covering_card_le hfail2 hinj2
    have hcard_add : ϕ''.card + 1 = ϕ'.card := Finset.card_erase_add_one hC₀mem
    omega
  · have hnoSmall : ∀ C ∈ ϕ', ¬ C.card ≤ 1 := fun C hC hle => hsmall ⟨C, hC, hle⟩
    have hinj4 : ∀ C ∈ ϕ', ∀ e₁ ∈ evens, ∀ e₂ ∈ evens,
        ¬ clauseHolds e₁ C → ¬ clauseHolds e₂ C → e₁ = e₂ := by
      intro C hC e₁ he1 e₂ he2 hf1 hf2
      by_contra hne
      have hle1 := nonTaut3_clause_kills_two_even (hspec.2.1 C hC)
        (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2 hne hf1 hf2
      exact hnoSmall C hC hle1
    have h4le : evens.card ≤ ϕ'.card := exists_clause_covering_card_le hevens_false hinj4
    omega

private theorem corrPerSize_le_inv_of_acc_le_card {n : Nat} {f : Cube n → Bool}
    {μ : Support f → ℝ} (ϕ : CNF n) (k : Nat) (hk : 1 ≤ k) (h1 : 1 ≤ ϕ.card)
    (hacc : (Finset.univ.filter fun u : Support f => cnfEval ϕ u.1 = true).card ≤ ϕ.card)
    (hsum : Finset.sum Finset.univ (fun u : Support f => if cnfEval ϕ u.1 then μ u else 0) ≤
      ((Finset.univ.filter fun u : Support f => cnfEval ϕ u.1 = true).card : ℝ) * (k : ℝ)⁻¹) :
    corrPerSize μ ϕ ≤ (k : ℝ)⁻¹ := by
  have hcne : ϕ.card ≠ 0 := by omega
  have hϕpos : (0 : ℝ) < (ϕ.card : ℝ) := Nat.cast_pos.mpr h1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkinv : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hkpos.le
  dsimp only [corrPerSize]
  simp only [hcne, ↓reduceIte]
  rw [div_le_iff₀ hϕpos, mul_comm (k : ℝ)⁻¹ (ϕ.card : ℝ)]
  have hcast : ((Finset.univ.filter fun u : Support f => cnfEval ϕ u.1 = true).card : ℝ) ≤
      (ϕ.card : ℝ) := Nat.cast_le.mpr hacc
  exact hsum.trans (mul_le_mul_of_nonneg_right hcast hkinv)

private theorem duality_exact_nat_and_inv {n : Nat} {C : CNF n → Prop} {f : Cube n → Bool}
    (hcov : ClassCovers C f) (hnc : IsNonConst f) {μ : Support f → ℝ}
    (hopt : maxCorrPerSizeClass C f μ = minMaxCorrPerSizeClass C f)
    {k : Nat} (hk : 1 ≤ k) (hubL3 : L3Class C f ≤ k)
    (hleCorr : ∀ ϕ : CNF n, C ϕ → IsOneSidedCNF f ϕ → corrPerSize μ ϕ ≤ (k : ℝ)⁻¹) :
    L3Class C f = k ∧ minMaxCorrPerSizeClass C f = (k : ℝ)⁻¹ := by
  have hDpos : 0 < minMaxCorrPerSizeClass C f := minMaxCorrPerSizeClass_pos hcov hnc
  have hduality := hir17_theorem_6_class_duality hcov hnc
  have hmax_le : maxCorrPerSizeClass C f μ ≤ (k : ℝ)⁻¹ := by
    rw [maxCorrPerSizeClass]
    refine csSup_le ?_ ?_
    · obtain ⟨ϕ₀, hC0, h10, _⟩ := hcov (Classical.choose hnc.2) (Classical.choose_spec hnc.2)
      exact ⟨corrPerSize μ ϕ₀, ϕ₀, hC0, h10, rfl⟩
    · rintro r ⟨ϕ, hC, h1, rfl⟩
      exact hleCorr ϕ hC h1
  have hD_le : minMaxCorrPerSizeClass C f ≤ (k : ℝ)⁻¹ := hopt ▸ hmax_le
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_le_inv : (k : ℝ) ≤ (minMaxCorrPerSizeClass C f)⁻¹ := by
    have h1 : (k : ℝ) * minMaxCorrPerSizeClass C f ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hD_le hkpos.le
      rwa [mul_inv_cancel₀ hkpos.ne'] at hmul
    rw [inv_eq_one_div, le_div_iff₀ hDpos]
    exact h1
  have hk_le_L3R : (k : ℝ) ≤ (L3Class C f : ℝ) := hk_le_inv.trans hduality.1
  have hk_le_L3 : k ≤ L3Class C f := Nat.cast_le.mp hk_le_L3R
  have hL3eq : L3Class C f = k := Nat.le_antisymm hubL3 hk_le_L3
  have hinv_le_k : (minMaxCorrPerSizeClass C f)⁻¹ ≤ (k : ℝ) := by
    rw [hL3eq] at hduality
    exact hduality.1
  have hk_inv_le_D : (k : ℝ)⁻¹ ≤ minMaxCorrPerSizeClass C f := by
    have h1 : (minMaxCorrPerSizeClass C f)⁻¹ * minMaxCorrPerSizeClass C f = 1 :=
      inv_mul_cancel₀ hDpos.ne'
    have h2 : (1 : ℝ) ≤ minMaxCorrPerSizeClass C f * (k : ℝ) := by
      rw [mul_comm]
      calc
        (1 : ℝ) = (minMaxCorrPerSizeClass C f)⁻¹ * minMaxCorrPerSizeClass C f := h1.symm
        _ ≤ (k : ℝ) * minMaxCorrPerSizeClass C f :=
            mul_le_mul_of_nonneg_right hinv_le_k hDpos.le
    rw [inv_eq_one_div, div_le_iff₀ hkpos]
    exact h2
  exact ⟨hL3eq, le_antisymm hD_le hk_inv_le_D⟩

/-- **Exact `Parity_3` Duality Witness (`L_3(Parity_3) = 4` & `D(Parity_3) = 1 / 4`):**
Witnessed explicitly by the 4-clause CNF `parity3CNF` and the uniform distribution on
`Parity_3⁻¹(1)`. -/
theorem parity3_duality_witness :
    L3 (parityBool 3) = 4 ∧
    minMaxCorrPerSize (parityBool 3) = (4 : ℝ)⁻¹ ∧
    maxCorrPerSize (parityBool 3) (unifDist (Support (parityBool 3))) = (4 : ℝ)⁻¹ := by
  have hnc : IsNonConst (parityBool 3) :=
    ⟨⟨c3 false false false, by decide⟩, ⟨c3 true false false, by decide⟩⟩
  obtain ⟨μ, hμEq, _, hμOpt⟩ := hir17_corollary_9_parity_hard_dist (n := 3) (by decide)
  rw [hμEq] at hμOpt
  have hL3ub : L3 (parityBool 3) ≤ 4 :=
    (L3_le_d3Size parity3CNF_spec.2).trans (by
      simpa [d3Size] using parity3CNF_spec.1)
  have hres := duality_exact_nat_and_inv (allCNF_classCovers (parityBool 3)) hnc hμOpt
    (k := 4) (by decide) hL3ub fun ϕ _ h1 => by
      have hcard1 : 1 ≤ ϕ.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1
      have hacc := parity3_one_sided_acc_le_card ϕ h1
      refine corrPerSize_le_inv_of_acc_le_card ϕ 4 (by decide) hcard1 hacc ?_
      have hsum_eq : Finset.sum Finset.univ (fun u : Support (parityBool 3) =>
          if cnfEval ϕ u.1 then unifDist (Support (parityBool 3)) u else 0) =
          ((Finset.univ.filter fun u : Support (parityBool 3) => cnfEval ϕ u.1 = true).card : ℝ) *
            (4 : ℝ)⁻¹ := by
        have hstep : (fun u : Support (parityBool 3) =>
            if cnfEval ϕ u.1 then unifDist (Support (parityBool 3)) u else 0) =
            (fun u : Support (parityBool 3) => if cnfEval ϕ u.1 = true then (4 : ℝ)⁻¹ else 0) := by
          funext u
          dsimp only [unifDist]
          rw [card_support_parity3]
          cases cnfEval ϕ u.1 <;> rfl
        rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact le_of_eq hsum_eq
  exact ⟨hres.1, hres.2, hμOpt.trans hres.2⟩

/-- Explicit 3-clause monotone CNF computing `Maj_3`: `(x₀ ∨ x₁) ∧ (x₀ ∨ x₂) ∧ (x₁ ∨ x₂)`. -/
def maj3CNF : CNF 3 :=
  { ({⟨⟨0, by decide⟩, true⟩, ⟨⟨1, by decide⟩, true⟩} : Clause 3),
    ({⟨⟨0, by decide⟩, true⟩, ⟨⟨2, by decide⟩, true⟩} : Clause 3),
    ({⟨⟨1, by decide⟩, true⟩, ⟨⟨2, by decide⟩, true⟩} : Clause 3) }

/-- `maj3CNF` is monotone, has cardinality `3`, and `[maj3CNF]` computes `majBool 3`. -/
theorem maj3CNF_spec :
    IsMonotoneCNF maj3CNF ∧ maj3CNF.card ≤ 3 ∧ ∀ x : Cube 3, d3Eval [maj3CNF] x = majBool 3 x := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · intro C hC l hl
    simp only [maj3CNF, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl <;> rfl
  · have h3 : maj3CNF.card ≤ 3 := by decide
    exact h3
  · have hsingle : d3Eval [maj3CNF] x = cnfEval maj3CNF x := by simp [d3Eval]
    rw [hsingle, Bool.eq_iff_iff, cnfEval_eq_true_iff]
    rcases cube3_cases x with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;>
      · simp only [cnfHolds, clauseHolds, maj3CNF, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
        decide

private theorem maj3_one_sided_slice2_le_card (ϕ : CNF 3) (hmono : IsMonotoneCNF ϕ)
    (h1 : IsOneSidedCNF (majBool 3) ϕ) :
    ((hammingSlice 3 2).filter fun x => cnfEval ϕ x = true).card ≤ ϕ.card := by
  classical
  let ϕ' := stripTautCNF ϕ
  have hspec := stripTautCNF_spec ϕ
  have heq : ((hammingSlice 3 2).filter fun x => cnfEval ϕ x = true).card =
      ((hammingSlice 3 2).filter fun x => cnfEval ϕ' x = true).card := by
    congr 1; apply Finset.ext; intro x; simp [ϕ', hspec.2.2]
  rw [heq]
  let acc := ((hammingSlice 3 2).filter fun x => cnfEval ϕ' x = true).card
  change acc ≤ ϕ.card
  suffices hle' : acc ≤ ϕ'.card from hle'.trans hspec.1
  have hacc_le3 : acc ≤ 3 := by
    calc
      acc ≤ (hammingSlice 3 2).card := Finset.card_filter_le _ _
      _ = 3 := by rw [card_hammingSlice]; decide
  by_cases hacc0 : acc = 0
  · rw [hacc0]; exact Nat.zero_le _
  have hnoEmpty : (∅ : Clause 3) ∉ ϕ' := by
    intro hmem
    have hzero : acc = 0 := by
      dsimp only [acc]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ htr
      obtain ⟨l, hl, _⟩ := (cnfEval_eq_true_iff ϕ' x).mp htr ∅ hmem
      exact Finset.notMem_empty l hl
    exact hacc0 hzero
  have hmono' : IsMonotoneCNF ϕ' := fun C hC => hmono C (Finset.mem_filter.mp hC).1
  have h1' : IsOneSidedCNF (majBool 3) ϕ' := fun x hx => h1 x ((hspec.2.2 x) ▸ hx)
  let w1 : Finset (Cube 3) := {c3 true false false, c3 false true false, c3 false false true}
  have hw1_card : w1.card = 3 := by decide
  have hw1_fail : ∀ e ∈ w1, cnfEval ϕ' e = false := by
    intro e he
    rw [← Bool.not_eq_true]
    intro htr
    have hmj := h1' e htr
    have hfl : majBool 3 e = false := by
      simp only [w1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> decide
    rw [hfl] at hmj; cases hmj
  by_cases hkill2 : ∃ C ∈ ϕ', ∃ e₁ ∈ w1, ∃ e₂ ∈ w1,
      e₁ ≠ e₂ ∧ ¬ clauseHolds e₁ C ∧ ¬ clauseHolds e₂ C
  · obtain ⟨C, hC, e₁, he1, e₂, he2, hne, hf1, hf2⟩ := hkill2
    have hCpos : ∀ l ∈ C, l.val = true := hmono' C hC
    have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h0 => hnoEmpty (h0 ▸ hC)
    have hC_unit : ∃ k : Fin 3, C = {⟨k, true⟩} ∧ ∃ e₃ ∈ w1, e₃ k = true := by
      simp only [w1, Finset.mem_insert, Finset.mem_singleton] at he1 he2
      rcases he1 with rfl | rfl | rfl <;> rcases he2 with rfl | rfl | rfl
      · exact absurd rfl hne
      · refine ⟨⟨2, by decide⟩, ?_, c3 false false true, ?_, by rfl⟩
        · apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hC_ne, fun l hl => ?_⟩
          have hvt := hCpos l hl
          rcases l with ⟨v, bv⟩; dsimp only at hvt; subst hvt
          rcases fin3_cases v with rfl | rfl | rfl
          · exfalso; exact hf1 ⟨⟨⟨0, by decide⟩, true⟩, hl, rfl⟩
          · exfalso; exact hf2 ⟨⟨⟨1, by decide⟩, true⟩, hl, rfl⟩
          · rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine ⟨⟨1, by decide⟩, ?_, c3 false true false, ?_, by rfl⟩
        · apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hC_ne, fun l hl => ?_⟩
          have hvt := hCpos l hl
          rcases l with ⟨v, bv⟩; dsimp only at hvt; subst hvt
          rcases fin3_cases v with rfl | rfl | rfl
          · exfalso; exact hf1 ⟨⟨⟨0, by decide⟩, true⟩, hl, rfl⟩
          · rfl
          · exfalso; exact hf2 ⟨⟨⟨2, by decide⟩, true⟩, hl, rfl⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine ⟨⟨2, by decide⟩, ?_, c3 false false true, ?_, by rfl⟩
        · apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hC_ne, fun l hl => ?_⟩
          have hvt := hCpos l hl
          rcases l with ⟨v, bv⟩; dsimp only at hvt; subst hvt
          rcases fin3_cases v with rfl | rfl | rfl
          · exfalso; exact hf2 ⟨⟨⟨0, by decide⟩, true⟩, hl, rfl⟩
          · exfalso; exact hf1 ⟨⟨⟨1, by decide⟩, true⟩, hl, rfl⟩
          · rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact absurd rfl hne
      · refine ⟨⟨0, by decide⟩, ?_, c3 true false false, Finset.mem_insert_self _ _, by rfl⟩
        apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hC_ne, fun l hl => ?_⟩
        have hvt := hCpos l hl
        rcases l with ⟨v, bv⟩; dsimp only at hvt; subst hvt
        rcases fin3_cases v with rfl | rfl | rfl
        · rfl
        · exfalso; exact hf1 ⟨⟨⟨1, by decide⟩, true⟩, hl, rfl⟩
        · exfalso; exact hf2 ⟨⟨⟨2, by decide⟩, true⟩, hl, rfl⟩
      · refine ⟨⟨1, by decide⟩, ?_, c3 false true false, ?_, by rfl⟩
        · apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hC_ne, fun l hl => ?_⟩
          have hvt := hCpos l hl
          rcases l with ⟨v, bv⟩; dsimp only at hvt; subst hvt
          rcases fin3_cases v with rfl | rfl | rfl
          · exfalso; exact hf2 ⟨⟨⟨0, by decide⟩, true⟩, hl, rfl⟩
          · rfl
          · exfalso; exact hf1 ⟨⟨⟨2, by decide⟩, true⟩, hl, rfl⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · refine ⟨⟨0, by decide⟩, ?_, c3 true false false, Finset.mem_insert_self _ _, by rfl⟩
        apply Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hC_ne, fun l hl => ?_⟩
        have hvt := hCpos l hl
        rcases l with ⟨v, bv⟩; dsimp only at hvt; subst hvt
        rcases fin3_cases v with rfl | rfl | rfl
        · rfl
        · exfalso; exact hf2 ⟨⟨⟨1, by decide⟩, true⟩, hl, rfl⟩
        · exfalso; exact hf1 ⟨⟨⟨2, by decide⟩, true⟩, hl, rfl⟩
      · exact absurd rfl hne
    obtain ⟨k, hCeq, e₃, he3_mem, he3k⟩ := hC_unit
    have hfl3 := hw1_fail e₃ he3_mem
    rw [← Bool.not_eq_true, cnfEval_eq_true_iff] at hfl3
    have hexC' : ∃ C' ∈ ϕ', ¬ clauseHolds e₃ C' := by
      by_contra hnone
      apply hfl3
      intro D hD
      by_contra hd
      exact hnone ⟨D, hD, hd⟩
    obtain ⟨C', hC'mem, hC'fail⟩ := hexC'
    have hC'ne : C' ≠ C := fun hEq => by
      subst hEq; rw [hCeq] at hC'fail
      exact hC'fail ⟨⟨k, true⟩, Finset.mem_singleton_self _, he3k⟩
    have hϕ'2 : 2 ≤ ϕ'.card := by
      have hsub : ({C, C'} : Finset (Clause 3)) ⊆ ϕ' :=
        Finset.insert_subset_iff.mpr ⟨hC, Finset.singleton_subset_iff.mpr hC'mem⟩
      exact (Finset.card_pair hC'ne.symm).symm.le.trans (Finset.card_le_card hsub)
    have hacc_le2 : acc ≤ 2 := by
      let S2 := (hammingSlice 3 2).filter fun x => x k = true
      have hsub : (hammingSlice 3 2).filter (fun x => cnfEval ϕ' x = true) ⊆ S2 := by
        intro x hx
        have hxs := (Finset.mem_filter.mp hx).1
        have hxe := (Finset.mem_filter.mp hx).2
        have hxC := (cnfEval_eq_true_iff ϕ' x).mp hxe C hC
        rw [hCeq] at hxC
        obtain ⟨l, hl, hxl⟩ := hxC
        rcases Finset.mem_singleton.mp hl with rfl
        exact Finset.mem_filter.mpr ⟨hxs, hxl⟩
      have hS2_le2 : S2.card ≤ 2 := by
        rcases fin3_cases k with rfl | rfl | rfl <;> exact Nat.le_of_eq (by decide)
      exact (Finset.card_le_card hsub).trans hS2_le2
    exact hacc_le2.trans hϕ'2
  · have hinj3 : ∀ C ∈ ϕ', ∀ e₁ ∈ w1, ∀ e₂ ∈ w1,
        ¬ clauseHolds e₁ C → ¬ clauseHolds e₂ C → e₁ = e₂ := by
      intro C hC e₁ he1 e₂ he2 hf1 hf2
      by_contra hne
      exact hkill2 ⟨C, hC, e₁, he1, e₂, he2, hne, hf1, hf2⟩
    have h3le : w1.card ≤ ϕ'.card := exists_clause_covering_card_le hw1_fail hinj3
    omega

/-- **Exact Monotone `Maj_3` Duality Witness (`L_3^+(Maj_3) = 3`, `D^+(Maj_3) = 1 / 3`,
and `T(3, 2) = 1`):**
Witnessed explicitly by `maj3CNF` and `middleSliceDist 3` via `Proposition 10` and `Corollary 11`. -/
theorem maj3_duality_witness :
    L3Plus (majBool 3) = 3 ∧
    minMaxCorrPerSizeMono (majBool 3) = (3 : ℝ)⁻¹ ∧
    maxHittingRatio 3 2 = 1 := by
  have hnc : IsNonConst (majBool 3) :=
    ⟨⟨c3 false false false, by decide⟩, ⟨c3 true true true, by decide⟩⟩
  have hmono : PNP.KRWMonotoneVsNonMonotoneBarrier.IsMonotone (majBool 3) := by
    intro x y hle
    have hhw : hammingWeight x ≤ hammingWeight y := by
      dsimp only [hammingWeight]
      refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Bool.eq_true_of_true_le ((Finset.mem_filter.mp hi).2 ▸ hle i)⟩
    dsimp only [majBool]
    by_cases hx : 3 ≤ 2 * hammingWeight x
    · simp [hx, show 3 ≤ 2 * hammingWeight y by omega]
    · cases decide (3 ≤ 2 * hammingWeight y) <;> simp [hx]
  have hprop10 := hir17_proposition_10_maj_hard_dist (n := 3) (by decide)
  have hL3ub : L3Plus (majBool 3) ≤ 3 :=
    (L3Plus_le_d3Size (fun F hF => by
      simp only [List.mem_singleton] at hF; subst hF; exact maj3CNF_spec.1)
      maj3CNF_spec.2.2).trans (by simpa [d3Size] using maj3CNF_spec.2.1)
  have hres := duality_exact_nat_and_inv (monoCNF_classCovers hmono) hnc hprop10
    (k := 3) (by decide) hL3ub fun ϕ hCmono h1 => by
      have hcard1 : 1 ≤ ϕ.card := oneSidedCNF_nonempty_of_exists_false hnc.1 h1
      have hacc_slice := maj3_one_sided_slice2_le_card ϕ hCmono h1
      have hsum_eq : Finset.sum Finset.univ (fun u : Support (majBool 3) =>
          if cnfEval ϕ u.1 then middleSliceDist 3 u else 0) =
          (((hammingSlice 3 2).filter fun x => cnfEval ϕ x = true).card : ℝ) * (3 : ℝ)⁻¹ := by
        have hbij : (Finset.univ.filter fun u : Support (majBool 3) =>
            cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = 2).card =
            ((hammingSlice 3 2).filter fun x => cnfEval ϕ x = true).card := by
          refine Finset.card_bij (fun u _ => u.1)
            (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hu).2.2⟩, (Finset.mem_filter.mp hu).2.1⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun x hx => ?_)
          have hhw : hammingWeight x = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hmj : majBool 3 x = true := by dsimp only [majBool]; rw [hhw]; decide
          exact ⟨⟨x, hmj⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hhw⟩, rfl⟩
        have hcard_slice : (hammingSlice 3 2).card = 3 := by
          rw [card_hammingSlice]; decide
        have hstep : (fun u : Support (majBool 3) =>
            if cnfEval ϕ u.1 then middleSliceDist 3 u else 0) =
            (fun u : Support (majBool 3) =>
              if cnfEval ϕ u.1 = true ∧ hammingWeight u.1 = 2 then (3 : ℝ)⁻¹ else 0) := by
          funext u
          dsimp only [middleSliceDist]
          rw [show (3 + 1) / 2 = 2 by rfl, hcard_slice]
          cases cnfEval ϕ u.1 <;> by_cases h2 : hammingWeight u.1 = 2 <;> simp [h2]
        rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hbij]
      have hcne : ϕ.card ≠ 0 := by omega
      have hϕpos : (0 : ℝ) < (ϕ.card : ℝ) := Nat.cast_pos.mpr hcard1
      have h3inv : (0 : ℝ) ≤ (3 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg 3)
      dsimp only [corrPerSize]
      simp only [hcne, ↓reduceIte]
      rw [div_le_iff₀ hϕpos, Nat.cast_ofNat, mul_comm (3 : ℝ)⁻¹ (ϕ.card : ℝ), hsum_eq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hacc_slice) h3inv
  have hcor11 := hir17_corollary_11_hypergraph_hitting_ratio (n := 3) (by decide)
  have hT_eq : maxHittingRatio 3 2 = 1 := by
    have h1 := hcor11.1
    rw [show (3 + 1) / 2 = 2 by rfl] at h1
    change maxHittingRatio 3 2 = (Nat.choose 3 2 : ℝ) * minMaxCorrPerSizeClass IsMonotoneCNF
      (majBool 3) at h1
    rw [h1, hres.2, show Nat.choose 3 2 = 3 by decide]
    exact mul_inv_cancel₀ (Nat.cast_pos.mpr (by decide : 0 < 3)).ne'
  exact ⟨hres.1, hres.2, hT_eq⟩

end SmallCubeWitnesses

/-! ## Section 2: Clocked `Type 0` Parity Transducer & Proof-System Anchors -/

section Type0ClockedParity

/-- Word-level parity accumulator `w.foldl xor false`. -/
def parityWord (w : Word) : Bool :=
  w.foldl xor false

private def parityStepFn (b : Bool) (acc _u : Word) : Word :=
  [xor (acc.headD false) b]

private theorem parityStepFn_foldl (u : Word) (b : Bool) :
    u.foldl (fun a b' => parityStepFn b' a u) [b] = [u.foldl xor b] := by
  induction u generalizing b with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons, parityStepFn, List.headD_cons]
      exact ih (xor b x)

/-- Word-parity evaluation `[parityWord w]` is polynomial-time computable on physical
clocked 3-symbol `BinaryMachine` transducers (`BMPolyTimeFn`). -/
theorem parityWord_bmPolyTimeFn : BMPolyTimeFn (fun w => [parityWord w]) := by
  have hbit : CorePolyTimeFn (fun p => [((fstWord p).headD false)]) := by
    refine (core_eq (core_comp core_headBit core_fst) (core_const [true])).of_eq fun p => ?_
    cases h : fstWord p with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hacc : CorePolyTimeFn (fun p => [((fstWord (sndWord p)).headD false)]) := by
    refine (core_eq (core_comp core_headBit (core_fst_of core_snd))
      (core_const [true])).of_eq fun p => ?_
    cases h : fstWord (sndWord p) with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      parityStepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    refine (core_iteBool hbit
      (core_iteBool hacc (core_const [false]) (core_const [true]))
      (core_iteBool hacc (core_const [true]) (core_const [false]))).of_eq fun p => ?_
    dsimp only [parityStepFn]
    cases h1 : (fstWord p).headD false <;> cases h2 : (fstWord (sndWord p)).headD false <;> rfl
  have hcore : CorePolyTimeFn (fun u => u.foldl (fun a b => parityStepFn b a u) [false]) :=
    core_loopBits_bounded core_id (core_const [false]) hstep (fun _ acc => acc.length ≤ 1) 1 0
      (fun _ => le_rfl)
      (fun u _ acc hlen => ⟨hlen.trans (by simp), by simp [parityStepFn]⟩)
  have hcore_par : CorePolyTimeFn (fun w => [parityWord w]) :=
    hcore.of_eq fun w => parityStepFn_foldl w false
  exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore_par

/-- Pair the `Type 0` parity transducer (`parityWord_bmPolyTimeFn`) with `OptimalProofSystems`
soundness (`certified_enumerator_sound`) and `CookReckhowVerifier` soundness. -/
theorem hir17_certified_proof_bridge :
    BMPolyTimeFn (fun w => [parityWord w]) ∧
    (∀ x pf' : Word, certifiedUniversalAccepts x pf' = true → coSatWord x = true) ∧
    (∀ (V : CookReckhowVerifier) (x pf : Word),
      V.accepts x pf = true → PNP.SATCertificate.satWord x = false) :=
  ⟨parityWord_bmPolyTimeFn, certified_enumerator_sound, fun V _ _ h => V.sound_unsat h⟩

end Type0ClockedParity

/-! ## Section 3: Unconditional `Hir17` Master Atlas & Isolated `Peano` Barrier Synthesis -/

section MasterAtlas

/-- **Unconditional `Hir17` Master Atlas (`Peano`-free):**
Assembles every core theorem of `Hir17` (`https://arxiv.org/abs/1705.03588`; ECCC `TR17-092`,
`https://eccc.weizmann.ac.il/report/2017/092/`) without any consistency assumption on `Peano`:
1. Exact small-cube witnesses (`Parity_3` and `Maj_3`) and LP/Set-Cover duality (`Theorem 6`).
2. Lupanov `Lemma 16` (`L_3(f) ≤ 2^{n+3}/n`, `[Hir17-E1]`), tight universal CNF approximators
   (`Theorem 15`, `[Hir17-E4]`), and `AC⁰[p]` one-sided `Parity_n` correlation (`Theorem 4`,
   `[Hir17-E6]`).
3. Width-reduced `[PPZ97]` coding (`Theorem 22`, `[Hir17-E3]`), tight `Parity_n` depth-3 formula
   bounds (`Theorem 24`, `[Hir17-E2]`), and the quadratic `Ω(s² / log s)` depth-3
   circuit-vs-formula separation (`s² ≤ 18432 · log₂(s) · L_3(Parity_n)` for `n ≥ 16`).
4. Clocked `Type 0` word-parity computation (`BMPolyTimeFn`). -/
theorem hir17_unconditional_master_atlas :
    (L3 (parityBool 3) = 4 ∧ minMaxCorrPerSize (parityBool 3) = (4 : ℝ)⁻¹) ∧
    (L3Plus (majBool 3) = 3 ∧ minMaxCorrPerSizeMono (majBool 3) = (3 : ℝ)⁻¹ ∧
      maxHittingRatio 3 2 = 1) ∧
    (∀ {n : Nat} {f : Cube n → Bool}, IsNonConst f →
      (minMaxCorrPerSize f)⁻¹ ≤ (L3 f : ℝ) ∧
      (L3 f : ℝ) ≤ (1 + (n : ℝ) * Real.log 2) * (minMaxCorrPerSize f)⁻¹) ∧
    (∀ {n : Nat}, 4 ≤ n → ∀ f : Cube n → Bool, (L3 f : ℝ) ≤ (2 : ℝ) ^ (n + 3) / (n : ℝ)) ∧
    (∀ {n : Nat}, 4 ≤ n → ∀ f : Cube n → Bool, (∃ x1 : Cube n, f x1 = true) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ ϕ : CNF n,
        IsOneSidedCNF f ϕ ∧ ε ≤ uniformSupportProb f ϕ ∧
        (ϕ.card : ℝ) ≤ ε * (2 ^ (n + 3) : ℝ) / (n : ℝ)) ∧
    (∀ {n : Nat}, 11 ≤ n →
      1 ≤ (2 ^ (n - 7) : ℝ) / (n : ℝ) ∧
      ∃ f : Cube n → Bool, IsNonConst f ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ ϕ : CNF n,
          IsOneSidedCNF f ϕ → ε ≤ uniformSupportProb f ϕ →
          ε * (2 ^ (n - 7) : ℝ) / (n : ℝ) ≤ (ϕ.card : ℝ)) ∧
    (∀ {p d : Nat} [Fact p.Prime], p ≠ 2 →
      ∃ N₀ : Nat, ∀ {n : Nat}, N₀ ≤ n →
        ∀ C : AC0pLitCircuit n p, C.depth ≤ d →
          (∀ x : Cube n, C.eval x = true → parityBool n x = true) →
          ((Finset.univ.filter fun x : Cube n => C.eval x = parityBool n x).card : ℝ) /
              ((2 ^ n : Nat) : ℝ) ≤
            1 / 2 + (C.size : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((1 : ℝ) / (3 * ((d : ℝ) + 1)))))) ∧
    (∀ (n s : Nat) (ϕ : CNF n), ϕ.card ≤ 2 ^ s →
      ((isoSatCNF ϕ).card : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (L3 (parityBool n) : ℝ) ∧
      2 ^ (2 * Nat.sqrt n) ≤ 32 * L3 (parityBool n)) ∧
    (∀ {n : Nat}, 16 ≤ n →
      ((balancedParityCircuit n).size : ℝ) ^ 2 ≤
        18432 * Real.logb 2 ((balancedParityCircuit n).size : ℝ) * (L3 (parityBool n) : ℝ)) ∧
    BMPolyTimeFn (fun w => [parityWord w]) := by
  refine ⟨⟨parity3_duality_witness.1, parity3_duality_witness.2.1⟩, maj3_duality_witness,
    fun hnc => hir17_theorem_6_duality hnc,
    fun hn f => (hir17_lemma_16_lupanov_depth3 hn f).2,
    fun hn f hx => hir17_theorem_15_universal_cnf_approx.1 hn f hx,
    fun hn => hir17_theorem_15_universal_cnf_approx.2 hn,
    fun hp2 => hir17_theorem_4_ac0p_exp_correlation hp2,
    fun n s ϕ hcard => hir17_theorem_22_width_reduced_coding n s ϕ hcard,
    fun hn => ⟨(hir17_theorem_24_parity_l3_bounds hn).1,
      (hir17_theorem_24_parity_l3_bounds hn).2.1⟩,
    fun hn => (hir17_depth3_circuit_vs_formula_separation hn).2.2.2,
    parityWord_bmPolyTimeFn⟩

/-- **`Hir17` + Four-Barrier & Escape-Route Synthesis (`[Entailment.Consistent Peano]`):**
Isolates the conditional `[Entailment.Consistent Peano]` four-barrier context from
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` cleanly alongside the
unconditional `Hir17` master atlas (`hir17_unconditional_master_atlas`). -/
theorem hir17_with_grand_barrier_synthesis [Entailment.Consistent Peano] :
    (L3 (parityBool 3) = 4 ∧ minMaxCorrPerSize (parityBool 3) = (4 : ℝ)⁻¹ ∧
      L3Plus (majBool 3) = 3 ∧ minMaxCorrPerSizeMono (majBool 3) = (3 : ℝ)⁻¹ ∧
      maxHittingRatio 3 2 = 1) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (L3 (parityBool n) : ℝ) ∧
      2 ^ (2 * Nat.sqrt n) ≤ 32 * L3 (parityBool n)) ∧
    (∀ {n : Nat}, 16 ≤ n →
      ((balancedParityCircuit n).size : ℝ) ^ 2 ≤
        18432 * Real.logb 2 ((balancedParityCircuit n).size : ℝ) * (L3 (parityBool n) : ℝ)) ∧
    BMPolyTimeFn (fun w => [parityWord w]) ∧
    (∀ x pf' : Word, certifiedUniversalAccepts x pf' = true → coSatWord x = true) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) := by
  have hatlas := hir17_unconditional_master_atlas
  have hgbar := four_barrier_and_escape_route_synthesis
  refine ⟨⟨hatlas.1.1, hatlas.1.2, hatlas.2.1.1, hatlas.2.1.2.1, hatlas.2.1.2.2⟩,
    hatlas.2.2.2.2.2.2.2.2.1, hatlas.2.2.2.2.2.2.2.2.2.1, hatlas.2.2.2.2.2.2.2.2.2.2,
    certified_enumerator_sound, hgbar.1⟩

end MasterAtlas

end PNP.Hir17Depth3DualityAtlas
