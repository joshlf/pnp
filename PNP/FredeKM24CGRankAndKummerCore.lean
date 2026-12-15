/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FredeKM24CyclicTransversalCore
import PNP.PY84PolytopeFacetsAndCriticalityCore
import PNP.SATCertificate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Cyclic Transversal Polytopes: Expressive Power (`§3`), CG Rank Obstructions, and Kummer Bounds

Formalizes Section 3 of Timo Frede, Volker Kaibel, & Matthias Merkert, *"Binary Cyclic
Transversal Polytopes"* (`arXiv:2404.06088v1` / *SIAM J. Discrete Math.* 2025,
`10.1137/24m1652027`) strictly within pure rational/integer/natural arithmetic (`0-Real`, `0-MT`,
`0-Heyt`, `0-BB`, zero Bertrand's postulate):

1. **`k`-SAT Satisfiability Polytopes & Universality (`Def 3.1`, `Thm 3.2`, `Cors 3.3–3.4`,
   `Thm 3.6`):**
   - `KSATLiteral`, `KSATClause`, `KSATFormula`, and `satPolytope`.
   - `satBlockConfig`: maps every `k`-SAT formula (`2 ≤ k`) in `q` variables and `p` clauses to
     a binary block configuration of length `2 * q + p`, block size at most `2 ^ k - 1`, and
     exact projection extension `thm_3_2_satPolytope_isProjExt` (`IsProjExt (satPolytope φ)
     (CTP (satBlockConfig φ))`) plus `cor_3_3_threeSat_ctp`.
   - Tseitin clause-splitting `kSatTo3Sat` (`cor_3_4_kSat_reduces_to_threeSat_ctp`) reducing
     arbitrary `k`-SAT formulas to `3`-SAT and hence to `CTP` with block size at most `7`.
   - `dagTo3CNF` coupled with `PNP.SATCertificate.tableauDAG` (`thm_3_6_np_verifier_proj_ctp`,
     `thm_3_6_inNP_reduces_to_ctp`), proving Cook–Levin universality for `CTP` with block size
     at most `7`.
2. **Combinatorial Polytopes (`Rem 3.7`, `Thms 3.8–3.9`, `Cor 3.10`):**
   - Direct affine isomorphisms `AffIso` onto `ctpFin` for Set Packing `PACK`
     (`thm_3_8_pack_affIso_ctpFin`), Stable Set `STAB(G)` (`thm_3_8_stab_affIso_ctpFin`),
     Matching `M(G)` (`thm_3_9_matching_affIso_ctpFin`), and Perfect Matching `PM(G)`
     (`cor_3_10_perfMatching_affIso_ctpFin`).
3. **Chvátal–Gomory Closure & Midpoint `2^k` Obstruction (`Thm 3.11`, `Rem 3.12`):**
   - Pure-`ℚ` floor/ceiling (`ratFloor`, `ratCeil`) and Chvátal–Gomory closure `cgStep`/`cgIter`,
     proving integer soundness and affine-integral preservation (`Rem 3.7` link).
   - Extreme-point carrier characterization (`thm_3_11_affIso_ctp_midpoint_pow_two`): in any
     polytope `AffIso` to a `CTP(B)`, the carrier set of vertices supporting the midpoint
     `(1 / 2) • (u + v)` of two vertices always has cardinality `2 ^ k` and central point
     symmetry (`rem_3_12_central_symmetry`).
4. **Repaired `Cor 3.13` (Pure-`ℕ` Kummer/Legendre), `Ex 3.14` Cross-Polytope, `Ex 3.15` `TSP`:**
   - Pure-`ℕ` proof of `not_exists_pow_two_centralBinom` (`2 ≤ r → ¬ ∃ k, C(2r, r) = 2 ^ k`) via
     Mathlib's `sub_one_mul_padicValNat_choose_eq_sub_sum_digits'` (`Kummer`), `Nat.digit_sum_le`,
     and `2 ^ r < C(2r, r)`, refuting `CTP` affine representability of `U_{r, 2r}` for all `r ≥ 2`
     (`cor_3_13_hypersimplex_not_affIso_ctp`) alongside the sharp `r = 1` counterexample witness
     `u12_affIso_ctpFin` (`C(2, 1) = 2`).
   - Non-`CTP` proofs for cross-polytopes `Q_d` with `2 * d ≠ 2 ^ k` (`ex_3_14_crossPolytope_dim3`)
     and `TSP(5)` (`12` tours averaging to `(1 / 2) • 1`, `ex_3_15_tsp5_not_affIso_ctp`), contrasted
     with positive `AffIso` witnesses `tsp3_affIso_ctpFin` (`1` tour) and `tsp4_affIso_ctpFin`
     (`3` tours forming a `2`-simplex).
-/

namespace PNP.FredeKM24CGRankAndKummerCore

open scoped BigOperators
open PNP.FredeKM24CyclicTransversalCore
open PNP.PY84DPFacets PNP.PY84DPClassAndReductionCore PNP.PY84ExactCliqueJoinCore
open PNP.BinaryMachine (Program evaluate)

/-! ## Section 1: `k`-SAT Polytopes, `Thm 3.2`, `Cors 3.3–3.4`, & `Thm 3.6` (`tableauDAG`) -/

/-- A Boolean literal on `q` variables: variable index `var : Fin q` and polarity `pos : Bool`
(`true` for positive `b`, `false` for negated `¬b`). -/
@[ext] structure KSATLiteral (q : ℕ) where
  -- Variable index in `Fin q`.
  var : Fin q
  -- Polarity (`true` = positive literal, `false` = negated literal).
  pos : Bool
  deriving DecidableEq

/-- Evaluate a literal under assignment `x : Fin q → Bool`. -/
def evalLit {q : ℕ} (x : Fin q → Bool) (l : KSATLiteral q) : Bool :=
  (x l.var == l.pos)

/-- A `k`-SAT clause on `q` variables: a non-empty list of at most `k` literals with pairwise
distinct variables. -/
@[ext] structure KSATClause (q k : ℕ) where
  -- Literals in the disjunction.
  lits : List (KSATLiteral q)
  -- At least one literal.
  nonempty : 0 < lits.length
  -- At most `k` literals.
  le_k : lits.length ≤ k
  -- All literals in the clause refer to distinct variables.
  nodup_vars : (lits.map KSATLiteral.var).Nodup

/-- Evaluate a clause under assignment `x : Fin q → Bool` (disjunction of its literals). -/
def evalClause {q k : ℕ} (x : Fin q → Bool) (C : KSATClause q k) : Bool :=
  C.lits.any (evalLit x)

/-- A `k`-SAT formula on `q` variables as a finite list of `k`-SAT clauses. -/
@[ext] structure KSATFormula (q k : ℕ) where
  -- Conjunction of clauses.
  clauses : List (KSATClause q k)

/-- Evaluate a `k`-SAT formula under assignment `x : Fin q → Bool`. -/
def evalFormula {q k : ℕ} (x : Fin q → Bool) (φ : KSATFormula q k) : Bool :=
  φ.clauses.all (evalClause x)

/-- Predicate asserting that `φ` is satisfiable. -/
def KSATFormula.IsSatisfiable {q k : ℕ} (φ : KSATFormula q k) : Prop :=
  ∃ x : Fin q → Bool, evalFormula x φ = true

/-- Boolean-to-`ℚ` characteristic vector `x ↦ (if x v then 1 else 0)` in `Fin q → ℚ`. -/
def boolToRatVec {q : ℕ} (x : Fin q → Bool) : Fin q → ℚ :=
  fun v => if x v then 1 else 0

/-- Satisfiability polytope `P(φ) = conv{x ∈ {0, 1}^q | φ(x) = 1}` of `φ`. -/
def satPolytope {q k : ℕ} (φ : KSATFormula q k) : Set (Fin q → ℚ) :=
  convexHull ℚ {v : Fin q → ℚ | ∃ x : Fin q → Bool, evalFormula x φ = true ∧ v = boolToRatVec x}

/-- Equivalence between `CTP B` and `ctpFin B`. -/
theorem ctp_affIso_ctpFin {d n : ℕ} (B : BlockConfig d n) : AffIso (CTP B) (ctpFin B) := by
  refine ⟨(toFinVec B).toAffineMap, (toFinVec B).symm.toAffineMap, ?_, ?_⟩
  · intro x hx; exact ⟨Set.mem_image_of_mem _ hx, by simp⟩
  · rintro y ⟨x, hx, rfl⟩; exact ⟨by simpa using hx, by simp⟩

/-- Total number of literal occurrences across all clauses of `φ`. -/
def totalLitOccs {q k : ℕ} (φ : KSATFormula q k) : ℕ :=
  ∑ i : Fin φ.clauses.length, φ.clauses[i].lits.length

/-- Coordinate space index for `satBlockConfig φ`: one coordinate per variable in `Fin q` plus
one coordinate per literal occurrence `(i, j)`. -/
abbrev SatCoord {q k : ℕ} (φ : KSATFormula q k) : Type :=
  Fin q ⊕ (i : Fin φ.clauses.length) × Fin φ.clauses[i].lits.length

/-- Block index space for `satBlockConfig φ`: `q` variable blocks, `q` twin blocks, and `p`
clause blocks. -/
abbrev SatBlockIdx {q k : ℕ} (φ : KSATFormula q k) : Type :=
  Fin q ⊕ Fin q ⊕ Fin φ.clauses.length

/-- Ambient dimension `d = q + totalLitOccs φ` for `satBlockConfig φ`. -/
def satDim {q k : ℕ} (φ : KSATFormula q k) : ℕ :=
  Fintype.card (SatCoord φ)

/-- Length `n = 2 * q + φ.clauses.length` for `satBlockConfig φ`. -/
def satLen {q k : ℕ} (φ : KSATFormula q k) : ℕ :=
  Fintype.card (SatBlockIdx φ)

/-- Formula relating `satDim φ` to `q + totalLitOccs φ`. -/
theorem satDim_eq {q k : ℕ} (φ : KSATFormula q k) :
    satDim φ = q + totalLitOccs φ := by
  simp [satDim, totalLitOccs]

/-- Formula relating `satLen φ` to `2 * q + φ.clauses.length`. -/
theorem satLen_eq {q k : ℕ} (φ : KSATFormula q k) :
    satLen φ = 2 * q + φ.clauses.length := by
  simp [satLen]; ring

/-- Canonical equivalence indexing `SatCoord φ` into `Fin (satDim φ)`. -/
noncomputable def satCoordEquiv {q k : ℕ} (φ : KSATFormula q k) :
    SatCoord φ ≃ Fin (satDim φ) :=
  Fintype.equivFin (SatCoord φ)

/-- Canonical equivalence indexing `SatBlockIdx φ` into `Fin (satLen φ)`. -/
noncomputable def satBlockEquiv {q k : ℕ} (φ : KSATFormula q k) :
    SatBlockIdx φ ≃ Fin (satLen φ) :=
  Fintype.equivFin (SatBlockIdx φ)

/-- Vector in `𝔽₂^{satDim φ}` assigned to variable `v` taking truth value `b : Bool`. -/
noncomputable def satVarVec {q k : ℕ} (φ : KSATFormula q k) (v : Fin q) (b : Bool) :
    F2Vec (satDim φ) :=
  fun r => match (satCoordEquiv φ).symm r with
    | Sum.inl v' => if v' = v ∧ b = true then 1 else 0
    | Sum.inr ⟨i, j⟩ =>
        if φ.clauses[i].lits[j].var = v ∧ φ.clauses[i].lits[j].pos = b then 1 else 0

/-- Evaluation of `satVarVec` on a `Sum.inl` variable coordinate. -/
@[simp] theorem satVarVec_inl {q k : ℕ} (φ : KSATFormula q k) (v v' : Fin q) (b : Bool) :
    satVarVec φ v b (satCoordEquiv φ (Sum.inl v')) = if v' = v ∧ b = true then 1 else 0 := by
  simp [satVarVec]

/-- Evaluation of `satVarVec` on a `Sum.inr` literal-occurrence coordinate. -/
@[simp] theorem satVarVec_inr {q k : ℕ} (φ : KSATFormula q k) (v : Fin q) (b : Bool)
    (i : Fin φ.clauses.length) (j : Fin φ.clauses[i].lits.length) :
    satVarVec φ v b (satCoordEquiv φ (Sum.inr ⟨i, j⟩)) =
      if φ.clauses[i].lits[j].var = v ∧ φ.clauses[i].lits[j].pos = b then 1 else 0 := by
  simp [satVarVec]

/-- The `true` and `false` vectors of variable `v` are always distinct. -/
theorem satVarVec_true_ne_false {q k : ℕ} (φ : KSATFormula q k) (v : Fin q) :
    satVarVec φ v true ≠ satVarVec φ v false := by
  intro h
  have h0 := congrFun h (satCoordEquiv φ (Sum.inl v))
  simp at h0

/-- Vector in `𝔽₂^{satDim φ}` supported on clause `i`'s literal occurrences with bit-pattern `u`. -/
noncomputable def satClauseVec {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length)
    (u : Fin φ.clauses[i].lits.length → ZMod 2) : F2Vec (satDim φ) :=
  fun r => match (satCoordEquiv φ).symm r with
    | Sum.inl _ => 0
    | Sum.inr ⟨i', j'⟩ => if h : i' = i then u (Fin.cast (by subst h; rfl) j') else 0

/-- Evaluation of `satClauseVec` on a `Sum.inl` coordinate. -/
@[simp] theorem satClauseVec_inl {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length)
    (u : Fin φ.clauses[i].lits.length → ZMod 2) (v : Fin q) :
    satClauseVec φ i u (satCoordEquiv φ (Sum.inl v)) = 0 := by
  simp [satClauseVec]

/-- Evaluation of `satClauseVec` on a `Sum.inr` coordinate in the same clause `i`. -/
@[simp] theorem satClauseVec_inr_same {q k : ℕ} (φ : KSATFormula q k)
    (i : Fin φ.clauses.length) (u : Fin φ.clauses[i].lits.length → ZMod 2)
    (j : Fin φ.clauses[i].lits.length) :
    satClauseVec φ i u (satCoordEquiv φ (Sum.inr ⟨i, j⟩)) = u j := by
  simp [satClauseVec]

/-- Evaluation of `satClauseVec` on a `Sum.inr` coordinate in a different clause `i' ≠ i`. -/
@[simp] theorem satClauseVec_inr_ne {q k : ℕ} (φ : KSATFormula q k)
    {i i' : Fin φ.clauses.length} (hne : i' ≠ i)
    (u : Fin φ.clauses[i].lits.length → ZMod 2) (j' : Fin φ.clauses[i'].lits.length) :
    satClauseVec φ i u (satCoordEquiv φ (Sum.inr ⟨i', j'⟩)) = 0 := by
  simp [satClauseVec, hne]

/-- Injectivity of `satClauseVec φ i`. -/
theorem satClauseVec_injective {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length) :
    Function.Injective (satClauseVec φ i) := fun _ _ h =>
  funext fun j => by simpa using congrFun h (satCoordEquiv φ (Sum.inr ⟨i, j⟩))

/-- Finite set of all nonzero clause patterns `satClauseVec φ i u` (`u ≠ 0`) for clause `i`. -/
noncomputable def satClauseBlock {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length) :
    Finset (F2Vec (satDim φ)) :=
  ((Finset.univ : Finset (Fin φ.clauses[i].lits.length → ZMod 2)).erase 0).image
    (satClauseVec φ i)

/-- Cardinality of `satClauseBlock φ i` equals `2 ^ l_i - 1`. -/
theorem satClauseBlock_card {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length) :
    (satClauseBlock φ i).card = 2 ^ φ.clauses[i].lits.length - 1 := by
  unfold satClauseBlock
  rw [Finset.card_image_of_injective _ (satClauseVec_injective φ i),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- Non-emptiness of `satClauseBlock φ i`. -/
theorem satClauseBlock_nonempty {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length) :
    (satClauseBlock φ i).Nonempty := by
  have hu : (fun _ : Fin φ.clauses[i].lits.length => (1 : ZMod 2)) ≠ 0 := fun h0 =>
    absurd (congrFun h0 ⟨0, φ.clauses[i].nonempty⟩) one_ne_zero
  exact ⟨satClauseVec φ i _, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩)⟩

/-- Binary block configuration `B(φ)` in `𝔽₂^{satDim φ}` of length `satLen φ` representing `φ`
(`Theorem 3.2`). -/
noncomputable def satBlockConfig {q k : ℕ} (φ : KSATFormula q k) :
    BlockConfig (satDim φ) (satLen φ) where
  blocks idx := match (satBlockEquiv φ).symm idx with
    | Sum.inl v => {satVarVec φ v false, satVarVec φ v true}
    | Sum.inr (Sum.inl v) => {0, f2Unit (satCoordEquiv φ (Sum.inl v))}
    | Sum.inr (Sum.inr i) => satClauseBlock φ i
  nonempty idx := by
    rcases (satBlockEquiv φ).symm idx with v | (v | i)
    · exact ⟨satVarVec φ v false, by simp⟩
    · exact ⟨0, by simp⟩
    · exact satClauseBlock_nonempty φ i

/-- Block-size upper bound for `satBlockConfig φ`: for `2 ≤ k`, every block has cardinality at
most `2 ^ k - 1`. -/
theorem satBlockConfig_maxCard_le {q k : ℕ} (hk : 2 ≤ k) (φ : KSATFormula q k) :
    ∀ idx : Fin (satLen φ), ((satBlockConfig φ).blocks idx).card ≤ 2 ^ k - 1 := fun idx => by
  have h3 : 3 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
  dsimp [satBlockConfig]; rcases (satBlockEquiv φ).symm idx with v | (v | i)
  · exact le_trans (Finset.card_le_two) (by omega)
  · exact le_trans (Finset.card_le_two) (by omega)
  · rw [satClauseBlock_card]
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) φ.clauses[i].le_k; omega

/-- Total size bound `(satBlockConfig φ).size ≤ 4 * q + (2 ^ k - 1) * φ.clauses.length` for
`2 ≤ k`. -/
theorem satBlockConfig_size_le {q k : ℕ} (_hk : 2 ≤ k) (φ : KSATFormula q k) :
    (satBlockConfig φ).size ≤ 4 * q + (2 ^ k - 1) * φ.clauses.length := by
  unfold BlockConfig.size
  rw [← (satBlockEquiv φ).sum_comp fun s => ((satBlockConfig φ).blocks s).card]
  have hsimp : ∀ s : SatBlockIdx φ, ((satBlockConfig φ).blocks (satBlockEquiv φ s)).card ≤ match s with
        | Sum.inl _ => 2 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => 2 ^ k - 1 := fun s => by
    dsimp [satBlockConfig]; rw [Equiv.symm_apply_apply]; rcases s with v | (v | i)
    · exact Finset.card_le_two
    · exact Finset.card_le_two
    · rw [satClauseBlock_card]
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) φ.clauses[i].le_k) 1
  calc ∑ s : SatBlockIdx φ, ((satBlockConfig φ).blocks (satBlockEquiv φ s)).card
      ≤ ∑ s : SatBlockIdx φ, match s with
          | Sum.inl _ => 2 | Sum.inr (Sum.inl _) => 2 | Sum.inr (Sum.inr _) => 2 ^ k - 1 :=
        Finset.sum_le_sum fun s _ => hsimp s
    _ = (∑ _ : Fin q, 2) + ((∑ _ : Fin q, 2) + ∑ _ : Fin φ.clauses.length, (2 ^ k - 1)) := by
        simp [Fintype.sum_sum_type]
    _ = 4 * q + (2 ^ k - 1) * φ.clauses.length := by simp [Finset.sum_const]; ring

/-- Helper constructing the cyclic transversal of `satBlockConfig φ` induced by assignment `x`. -/
noncomputable def satAssignToTransversal {q k : ℕ} (φ : KSATFormula q k)
    (x : Fin q → Bool) : Fin (satLen φ) → F2Vec (satDim φ) :=
  fun idx => match (satBlockEquiv φ).symm idx with
    | Sum.inl v => satVarVec φ v (x v)
    | Sum.inr (Sum.inl v) => if x v then f2Unit (satCoordEquiv φ (Sum.inl v)) else 0
    | Sum.inr (Sum.inr i) =>
        satClauseVec φ i fun j =>
          if evalLit x (φ.clauses[i].lits[j]) then 1 else 0

/-- If `x` satisfies `φ`, then `satAssignToTransversal φ x` lies in `CT (satBlockConfig φ)`. -/
theorem satAssignToTransversal_mem_ct {q k : ℕ} (φ : KSATFormula q k)
    {x : Fin q → Bool} (hx : evalFormula x φ = true) :
    satAssignToTransversal φ x ∈ CT (satBlockConfig φ) := by
  refine ⟨fun idx => ?_, ?_⟩
  · rcases h : (satBlockEquiv φ).symm idx with v | (v | i)
    · simp only [satAssignToTransversal, satBlockConfig, h]
      cases hxv : x v <;> simp
    · simp only [satAssignToTransversal, satBlockConfig, h]
      cases hxv : x v <;> simp
    · simp only [satAssignToTransversal, satBlockConfig, h, satClauseBlock, Finset.mem_image,
        Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun j => if evalLit x (φ.clauses[i].lits[j]) then 1 else 0, ?_, rfl⟩
      have hCi : evalClause x (φ.clauses[i]) = true := by
        have hmem : φ.clauses[i] ∈ φ.clauses := List.getElem_mem i.isLt
        exact (List.all_eq_true.mp hx) _ hmem
      rcases List.any_eq_true.mp hCi with ⟨l, hlmem, hlit⟩
      rcases List.mem_iff_getElem.mp hlmem with ⟨j0, hj0, hlj0⟩
      intro h0
      have hlit0 : evalLit x φ.clauses[i].lits[j0] = true := by rw [hlj0]; exact hlit
      have hz : (if evalLit x φ.clauses[i].lits[j0] = true then (1 : ZMod 2) else 0) = 0 :=
        congrFun h0 ⟨j0, hj0⟩
      rw [hlit0] at hz; exact absurd hz (by decide)
  · unfold FredeKM24CyclicTransversalCore.IsCyclic
    ext r
    simp only [Finset.sum_apply, Pi.zero_apply]
    rw [← (satBlockEquiv φ).sum_comp fun c => satAssignToTransversal φ x c r]
    have hs : ∀ s : SatBlockIdx φ,
        satAssignToTransversal φ x (satBlockEquiv φ s) r =
          match s with
          | Sum.inl v => satVarVec φ v (x v) r
          | Sum.inr (Sum.inl v) => if x v then f2Unit (satCoordEquiv φ (Sum.inl v)) r else 0
          | Sum.inr (Sum.inr i) => satClauseVec φ i (fun j =>
              if evalLit x (φ.clauses[i].lits[j]) then 1 else 0) r := fun s => by
      rcases s with v | (v | i) <;> simp [satAssignToTransversal]; try (split_ifs <;> rfl)
    simp_rw [hs, Fintype.sum_sum_type]
    obtain ⟨c, rfl⟩ := (satCoordEquiv φ).surjective r
    rcases c with v0 | ⟨i0, j0⟩
    · have h1 : (∑ v : Fin q, satVarVec φ v (x v) (satCoordEquiv φ (Sum.inl v0))) =
          if x v0 then 1 else 0 := by
        rw [Finset.sum_eq_single v0]
        · simp
        · intro v _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ v0) h
      have h2 : (∑ v : Fin q, (if x v then f2Unit (satCoordEquiv φ (Sum.inl v))
            (satCoordEquiv φ (Sum.inl v0)) else 0)) = if x v0 then 1 else 0 := by
        rw [Finset.sum_eq_single v0]
        · cases x v0 <;> simp [f2Unit]
        · intro v _ hne; split_ifs <;> simp [f2Unit, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ v0) h
      have h3 : (∑ i : Fin φ.clauses.length, satClauseVec φ i
            (fun j => if evalLit x (φ.clauses[i].lits[j]) then 1 else 0)
            (satCoordEquiv φ (Sum.inl v0))) = 0 := by simp
      rw [h1, h2, h3, add_zero]; cases x v0 <;> decide
    · have h1 : (∑ v : Fin q, satVarVec φ v (x v)
            (satCoordEquiv φ (Sum.inr ⟨i0, j0⟩))) =
          if evalLit x φ.clauses[i0].lits[j0] then 1 else 0 := by
        rw [Finset.sum_eq_single φ.clauses[i0].lits[j0].var]
        · unfold satVarVec; rw [Equiv.symm_apply_apply]; dsimp only [evalLit]
          simp only [true_and, beq_iff_eq]
          exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
        · intro v _ hne
          unfold satVarVec; rw [Equiv.symm_apply_apply]; dsimp
          exact ite_eq_right_iff.mpr fun h => absurd (by simpa using h.1.symm) hne
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have h2 : (∑ v : Fin q, (if x v then f2Unit (satCoordEquiv φ (Sum.inl v))
            (satCoordEquiv φ (Sum.inr ⟨i0, j0⟩)) else 0)) = 0 :=
        Finset.sum_eq_zero fun v _ => by
          by_cases hx : x v = true
          · simp only [hx, ↓reduceIte, f2Unit]
            exact Pi.single_eq_of_ne ((satCoordEquiv φ).injective.ne (by simp)).symm 1
          · simp [hx]
      have h3 : (∑ i : Fin φ.clauses.length, satClauseVec φ i
            (fun j => if evalLit x (φ.clauses[i].lits[j]) then 1 else 0)
            (satCoordEquiv φ (Sum.inr ⟨i0, j0⟩))) =
          if evalLit x φ.clauses[i0].lits[j0] then 1 else 0 := by
        rw [Finset.sum_eq_single i0]
        · unfold satClauseVec; rw [Equiv.symm_apply_apply]; simp
        · intro i _ hne; exact satClauseVec_inr_ne φ (Ne.symm hne) _ j0
        · intro hnot; exact absurd (Finset.mem_univ i0) hnot
      rw [h1, h2, h3, zero_add]; cases evalLit x φ.clauses[i0].lits[j0] <;> decide

/-- Any cyclic transversal `ξ ∈ CT (satBlockConfig φ)` induces a unique satisfying assignment `x`
with `ξ = satAssignToTransversal φ x`. -/
theorem satBlockConfig_ct_eq_assign {q k : ℕ} (φ : KSATFormula q k)
    {ξ : Fin (satLen φ) → F2Vec (satDim φ)} (hξ : ξ ∈ CT (satBlockConfig φ)) :
    ∃! x : Fin q → Bool, evalFormula x φ = true ∧ ξ = satAssignToTransversal φ x := by
  let x : Fin q → Bool := fun v =>
    decide (ξ (satBlockEquiv φ (Sum.inl v)) = satVarVec φ v true)
  have hvar : ∀ v : Fin q, ξ (satBlockEquiv φ (Sum.inl v)) = satVarVec φ v (x v) := fun v => by
    have hm := hξ.1 (satBlockEquiv φ (Sum.inl v))
    dsimp [satBlockConfig] at hm
    rw [Equiv.symm_apply_apply] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    by_cases ht : ξ (satBlockEquiv φ (Sum.inl v)) = satVarVec φ v true
    · simp [x, ht]
    · rcases hm with hf | htr
      · simp [x, hf, (satVarVec_true_ne_false φ v).symm]
      · exact absurd htr ht
  have htwin : ∀ v : Fin q, ξ (satBlockEquiv φ (Sum.inr (Sum.inl v))) =
      if x v then f2Unit (satCoordEquiv φ (Sum.inl v)) else 0 := fun v => by
    have hm := hξ.1 (satBlockEquiv φ (Sum.inr (Sum.inl v)))
    dsimp [satBlockConfig] at hm
    rw [Equiv.symm_apply_apply] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hc := congrFun hξ.2 (satCoordEquiv φ (Sum.inl v))
    simp only [Finset.sum_apply, Pi.zero_apply] at hc
    rw [← (satBlockEquiv φ).sum_comp fun c => ξ c _] at hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
    have hsum1 : (∑ v' : Fin q, ξ (satBlockEquiv φ (Sum.inl v'))
          (satCoordEquiv φ (Sum.inl v))) = if x v then 1 else 0 := by
      rw [Finset.sum_eq_single v]
      · rw [hvar v]; simp
      · intro v' _ hne; rw [hvar v']; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    have hsum2 : (∑ v' : Fin q, ξ (satBlockEquiv φ (Sum.inr (Sum.inl v')))
          (satCoordEquiv φ (Sum.inl v))) =
        ξ (satBlockEquiv φ (Sum.inr (Sum.inl v))) (satCoordEquiv φ (Sum.inl v)) := by
      rw [Finset.sum_eq_single v]
      · intro v' _ hne
        have hm' := hξ.1 (satBlockEquiv φ (Sum.inr (Sum.inl v')))
        dsimp [satBlockConfig] at hm'
        rw [Equiv.symm_apply_apply] at hm'
        rcases Finset.mem_insert.mp hm' with h0 | hu
        · rw [h0]; rfl
        · rw [Finset.mem_singleton.mp hu]
          simp [f2Unit, Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    have hsum3 : (∑ i : Fin φ.clauses.length, ξ (satBlockEquiv φ (Sum.inr (Sum.inr i)))
          (satCoordEquiv φ (Sum.inl v))) = 0 := Finset.sum_eq_zero fun i _ => by
      have hm' := hξ.1 (satBlockEquiv φ (Sum.inr (Sum.inr i))); dsimp [satBlockConfig] at hm'
      rw [Equiv.symm_apply_apply] at hm'; rcases Finset.mem_image.mp hm' with ⟨u, _, hu'⟩; rw [← hu']; simp
    rw [hsum1, hsum2, hsum3, add_zero] at hc
    rcases hm with h0 | hu <;> [rw [h0] at hc ⊢; rw [hu] at hc ⊢]
    · cases hxv : x v <;> simp [hxv] at hc ⊢
    · cases hxv : x v <;> simp [hxv, f2Unit] at hc ⊢
  have hcl : ∀ i : Fin φ.clauses.length, evalClause x (φ.clauses[i]) = true ∧
      ξ (satBlockEquiv φ (Sum.inr (Sum.inr i))) =
        satClauseVec φ i fun j => if evalLit x (φ.clauses[i].lits[j]) then 1 else 0 := fun i => by
    have hm := hξ.1 (satBlockEquiv φ (Sum.inr (Sum.inr i))); dsimp [satBlockConfig] at hm
    rw [Equiv.symm_apply_apply] at hm; rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
    have hu_nz : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have hu_eq : u = fun j => if evalLit x (φ.clauses[i].lits[j]) then 1 else 0 := by
      ext j; have hc := congrFun hξ.2 (satCoordEquiv φ (Sum.inr ⟨i, j⟩))
      simp only [Finset.sum_apply, Pi.zero_apply] at hc
      rw [← (satBlockEquiv φ).sum_comp fun c => ξ c _, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
      have h1 : (∑ v : Fin q, ξ (satBlockEquiv φ (Sum.inl v)) (satCoordEquiv φ (Sum.inr ⟨i, j⟩))) =
          if evalLit x (φ.clauses[i].lits[j]) then 1 else 0 := by
        rw [Finset.sum_eq_single φ.clauses[i].lits[j].var]
        · rw [hvar]; unfold satVarVec; rw [Equiv.symm_apply_apply]; dsimp only [evalLit]
          simp only [true_and, beq_iff_eq]; exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
        · intro v _ hne; rw [hvar]; unfold satVarVec; rw [Equiv.symm_apply_apply]; dsimp
          exact ite_eq_right_iff.mpr fun h => absurd (by simpa using h.1.symm) hne
        · exact fun h => absurd (Finset.mem_univ _) h
      have h2 : (∑ v : Fin q, ξ (satBlockEquiv φ (Sum.inr (Sum.inl v)))
            (satCoordEquiv φ (Sum.inr ⟨i, j⟩))) = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [htwin v]; split_ifs <;> simp [f2Unit]
      have h3 : (∑ i' : Fin φ.clauses.length, ξ (satBlockEquiv φ (Sum.inr (Sum.inr i')))
            (satCoordEquiv φ (Sum.inr ⟨i, j⟩))) = u j := by
        rw [Finset.sum_eq_single i]
        · rw [← heq]; simp
        · intro i' _ hne
          have hm' := hξ.1 (satBlockEquiv φ (Sum.inr (Sum.inr i'))); dsimp [satBlockConfig] at hm'
          rw [Equiv.symm_apply_apply] at hm'; rcases Finset.mem_image.mp hm' with ⟨u', _, hu'⟩
          rw [← hu', satClauseVec_inr_ne φ hne.symm]
        · exact fun h => absurd (Finset.mem_univ i) h
      rw [h1, h2, h3, zero_add] at hc
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ hc
    have hsatC : evalClause x (φ.clauses[i]) = true := by
      by_contra hfalse; apply hu_nz; ext j; rw [hu_eq]
      have hl : evalLit x (φ.clauses[i].lits[j]) = false :=
        Bool.eq_false_iff.mpr fun htr => hfalse <| List.any_eq_true.mpr ⟨_, List.getElem_mem j.isLt, htr⟩
      change (if evalLit x φ.clauses[i].lits[j] = true then (1 : ZMod 2) else 0) = 0; rw [hl]; rfl
    exact ⟨hsatC, by rw [← heq, hu_eq]⟩
  refine ⟨x, ⟨List.all_eq_true.mpr fun C hC => ?_, ?_⟩, ?_⟩
  · rcases List.mem_iff_getElem.mp hC with ⟨i, hi, rfl⟩; exact (hcl ⟨i, hi⟩).1
  · ext idx; rw [← (satBlockEquiv φ).apply_symm_apply idx]
    rcases (satBlockEquiv φ).symm idx with v | (v | i)
    · simp [satAssignToTransversal, hvar v]
    · simp [satAssignToTransversal, htwin v]
    · simp [satAssignToTransversal, (hcl i).2]
  · rintro y ⟨_, hyeq⟩; ext v
    have hc := congrFun hyeq (satBlockEquiv φ (Sum.inl v))
    have heqv : satAssignToTransversal φ y (satBlockEquiv φ (Sum.inl v)) = satVarVec φ v (y v) := by
      simp [satAssignToTransversal]
    have hvar' : satVarVec φ v (x v) = satVarVec φ v (y v) := by rw [← hvar v, hc, heqv]
    have hne := satVarVec_true_ne_false φ v; cases hxv : x v <;> cases hyv : y v <;> simp_all

/-- **Theorem 3.2 (`k`-SAT satisfiability polytopes as `CTP` projections):**
For every `k`-SAT formula `φ` (`k ≥ 2`) in `q` variables, `satPolytope φ` is an affine projection
(`IsProjExt`) of `CTP (satBlockConfig φ)`. -/
theorem thm_3_2_satPolytope_isProjExt {q k : ℕ} (φ : KSATFormula q k) :
    IsProjExt (satPolytope φ) (CTP (satBlockConfig φ)) := by
  let B := satBlockConfig φ
  let π : BVec B →ᵃ[ℚ] (Fin q → ℚ) :=
    ({ toFun := fun y v => bEval B y (satBlockEquiv φ (Sum.inl v)) (satVarVec φ v true)
       map_add' := fun y z => by
         ext v; by_cases h : satVarVec φ v true ∈ B.blocks (satBlockEquiv φ (Sum.inl v)) <;> simp [bEval, h]
       map_smul' := fun r y => by
         ext v; by_cases h : satVarVec φ v true ∈ B.blocks (satBlockEquiv φ (Sum.inl v)) <;> simp [bEval, h] } :
        BVec B →ₗ[ℚ] (Fin q → ℚ)).toAffineMap
  refine ⟨π, ?_⟩
  unfold CTP satPolytope
  rw [π.image_convexHull, ← Set.image_comp]
  congr 1
  ext w
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    obtain ⟨x, ⟨hx, hEq⟩, _⟩ := satBlockConfig_ct_eq_assign φ hξ
    refine ⟨x, hx, ?_⟩
    ext v
    have hvmem : satVarVec φ v true ∈ B.blocks (satBlockEquiv φ (Sum.inl v)) := by
      simp [B, satBlockConfig]
    have hxi : ξ (satBlockEquiv φ (Sum.inl v)) = satVarVec φ v (x v) := by
      rw [hEq]; simp [satAssignToTransversal]
    dsimp [π]; rw [bEval_mem B _ _ hvmem]; unfold incidenceVec boolToRatVec; rw [hxi]
    cases x v <;> simp [satVarVec_true_ne_false φ v |>.symm]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨satAssignToTransversal φ x, satAssignToTransversal_mem_ct φ hx, ?_⟩
    ext v
    have hvmem : satVarVec φ v true ∈ B.blocks (satBlockEquiv φ (Sum.inl v)) := by
      simp [B, satBlockConfig]
    dsimp [π]; rw [bEval_mem B _ _ hvmem]; unfold incidenceVec boolToRatVec
    have hxi : satAssignToTransversal φ x (satBlockEquiv φ (Sum.inl v)) = satVarVec φ v (x v) := by
      simp [satAssignToTransversal]
    rw [hxi]
    cases x v <;> simp [satVarVec_true_ne_false φ v |>.symm]

/-- **`Theorem 3.2` (`ctpFin` version):** `satPolytope φ` is an affine projection of
`ctpFin (satBlockConfig φ)`. -/
theorem thm_3_2_satPolytope_isProjExt_ctpFin {q k : ℕ} (φ : KSATFormula q k) :
    IsProjExt (satPolytope φ) (ctpFin (satBlockConfig φ)) :=
  (thm_3_2_satPolytope_isProjExt φ).trans (ctp_affIso_ctpFin _).isProjExt

/-- **Satisfiability equivalence (`Theorem 3.2` / `Corollary 3.3`):** `φ` is satisfiable iff
`CT (satBlockConfig φ)` is non-empty. -/
theorem satFormula_isSatisfiable_iff_ct_nonempty {q k : ℕ} (φ : KSATFormula q k) :
    φ.IsSatisfiable ↔ (CT (satBlockConfig φ)).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨satAssignToTransversal φ x, satAssignToTransversal_mem_ct φ hx⟩
  · rintro ⟨ξ, hξ⟩
    obtain ⟨x, ⟨hx, _⟩, _⟩ := satBlockConfig_ct_eq_assign φ hξ
    exact ⟨x, hx⟩

/-- **Corollary 3.3 (`3`-SAT specialization):** Every `3`-SAT formula `φ` reduces in polynomial
size (`size ≤ 4 * q + 7 * φ.clauses.length`, block size `≤ 7`) to `CTP (satBlockConfig φ)`
with `IsProjExt (satPolytope φ) (ctpFin (satBlockConfig φ))` and exact satisfiability equivalence. -/
theorem cor_3_3_threeSat_ctp {q : ℕ} (φ : KSATFormula q 3) :
    IsProjExt (satPolytope φ) (ctpFin (satBlockConfig φ)) ∧
      (∀ idx, ((satBlockConfig φ).blocks idx).card ≤ 7) ∧
      (satBlockConfig φ).size ≤ 4 * q + 7 * φ.clauses.length ∧
      (φ.IsSatisfiable ↔ (CT (satBlockConfig φ)).Nonempty) :=
  ⟨thm_3_2_satPolytope_isProjExt_ctpFin φ,
    by simpa using satBlockConfig_maxCard_le (by decide : 2 ≤ 3) φ,
    by simpa using satBlockConfig_size_le (by decide : 2 ≤ 3) φ,
    satFormula_isSatisfiable_iff_ct_nonempty φ⟩

/-! ### Tseitin Clause-Splitting (`Corollary 3.4`) and Circuit-to-`3`-SAT (`Theorem 3.6`) -/

/-- Auxiliary chain variable count needed to split a single `k`-clause into `3`-SAT clauses. -/
def clauseAuxVars {q k : ℕ} (C : KSATClause q k) : ℕ :=
  C.lits.length - 3

/-- Total fresh Tseitin chain variables used across `φ.clauses` (`Corollary 3.4`). -/
def formulaAuxVars {q k : ℕ} (φ : KSATFormula q k) : ℕ :=
  (φ.clauses.map clauseAuxVars).sum

/-- Total auxiliary variables `≤ totalLitOccs φ`. -/
theorem formulaAuxVars_le_totalLitOccs {q k : ℕ} (φ : KSATFormula q k) :
    formulaAuxVars φ ≤ totalLitOccs φ := by
  unfold formulaAuxVars totalLitOccs
  have hsum : (φ.clauses.map clauseAuxVars).sum =
      ∑ i : Fin φ.clauses.length, clauseAuxVars φ.clauses[i] := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i hi1 hi2 => by simp
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ 3

/-- Helper lifting a literal from `Fin q` into `Fin (q + m)`. -/
private def liftLit {q m : ℕ} (l : KSATLiteral q) : KSATLiteral (q + m) :=
  ⟨Fin.castAdd m l.var, l.pos⟩

/-- Explicit non-dependent Tseitin clause-splitter using exact index bounds (`Corollary 3.4`):
splits any `k`-clause `C` with auxiliary variables at `[off, off + C.lits.length - 3)`. -/
def splitClauseAt {q k m : ℕ} (C : KSATClause q k) (off : ℕ) (hq : q ≤ off)
    (hoff : off + (C.lits.length - 3) ≤ q + m) : List (KSATClause (q + m) 3) :=
  if h3 : C.lits.length ≤ 3 then
    [⟨C.lits.map (liftLit (m := m)), by simpa using C.nonempty, by simpa using h3, by
      have hmap : (C.lits.map (liftLit (m := m))).map KSATLiteral.var =
          (C.lits.map KSATLiteral.var).map (Fin.castAdd m) := by simp only [List.map_map]; rfl
      rw [hmap]
      exact C.nodup_vars.map fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩]
  else
    /- `C.lits.length ≥ 4`: let `L = C.lits.length`, create `L - 2` clauses using `L - 3` aux vars. -/
    let L := C.lits.length
    let nAux := L - 3
    /- Middle/head helper by index `j : Fin (L - 2)`: -/
    (List.finRange (L - 2)).map fun j =>
      if hj0 : j.val = 0 then
        let l0 := liftLit (m := m) (C.lits[0]'(by omega))
        let l1 := liftLit (m := m) (C.lits[1]'(by omega))
        let z0 : KSATLiteral (q + m) := ⟨⟨off, by omega⟩, true⟩
        have hnd : ([l0, l1, z0].map KSATLiteral.var).Nodup := by
          have h01 : (C.lits[0]'(by omega)).var ≠ (C.lits[1]'(by omega)).var := by
            intro heq
            have hi := (C.nodup_vars.getElem_inj_iff (i := 0) (j := 1)
              (hi := by rw [List.length_map]; omega)
              (hj := by rw [List.length_map]; omega)).mp (by
                rw [List.getElem_map, List.getElem_map]; exact heq)
            omega
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, l0, l1, z0, liftLit, Fin.ext_iff, Fin.val_castAdd]
          refine ⟨?_, ?_, ?_⟩
          · rintro (h | h)
            · exact h01 (Fin.ext h)
            · have := (C.lits[0]'(by omega)).var.isLt; omega
          · intro h; have := (C.lits[1]'(by omega)).var.isLt; omega
          · simp
        ⟨[l0, l1, z0], by simp, by simp, hnd⟩
      else if hjLast : j.val + 1 = L - 2 then
        let nz : KSATLiteral (q + m) := ⟨⟨off + (L - 4), by omega⟩, false⟩
        let la := liftLit (m := m) (C.lits[L - 2]'(by omega))
        let lb := liftLit (m := m) (C.lits[L - 1]'(by omega))
        have hnd : ([nz, la, lb].map KSATLiteral.var).Nodup := by
          have hab : (C.lits[L - 2]'(by omega)).var ≠ (C.lits[L - 1]'(by omega)).var := by
            intro heq
            have hi := (C.nodup_vars.getElem_inj_iff (i := L - 2) (j := L - 1)
              (hi := by rw [List.length_map]; omega)
              (hj := by rw [List.length_map]; omega)).mp (by
                rw [List.getElem_map, List.getElem_map]; exact heq)
            omega
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, nz, la, lb, liftLit, Fin.ext_iff, Fin.val_castAdd]
          refine ⟨?_, ?_, ?_⟩
          · rintro (h | h)
            · have := (C.lits[L - 2]'(by omega)).var.isLt; omega
            · have := (C.lits[L - 1]'(by omega)).var.isLt; omega
          · intro h; exact hab (Fin.ext h)
          · simp
        ⟨[nz, la, lb], by simp, by simp, hnd⟩
      else
        let nz : KSATLiteral (q + m) := ⟨⟨off + (j.val - 1), by omega⟩, false⟩
        let lm := liftLit (m := m) (C.lits[j.val + 1]'(by omega))
        let zj : KSATLiteral (q + m) := ⟨⟨off + j.val, by omega⟩, true⟩
        have hnd : ([nz, lm, zj].map KSATLiteral.var).Nodup := by
          simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, nz, lm, zj, liftLit, Fin.ext_iff, Fin.val_castAdd]
          refine ⟨?_, ?_, ?_⟩
          · rintro (h | h)
            · have := (C.lits[j.val + 1]'(by omega)).var.isLt; omega
            · omega
          · intro h; have := (C.lits[j.val + 1]'(by omega)).var.isLt; omega
          · simp
        ⟨[nz, lm, zj], by simp, by simp, hnd⟩

/-- Evaluation soundness and completeness of `splitClauseAt`: for any `a : Fin (q + m) → Bool`
restricting to `x v := a (Fin.castAdd m v)`, satisfying all generated `3`-clauses implies
`evalClause x C = true`. -/
theorem splitClauseAt_sound {q k m : ℕ} (C : KSATClause q k) (off : ℕ) (hq : q ≤ off)
    (hoff : off + (C.lits.length - 3) ≤ q + m) (a : Fin (q + m) → Bool)
    (ha : ∀ c ∈ splitClauseAt C off hq hoff, evalClause a c = true) :
    evalClause (fun v => a (Fin.castAdd m v)) C = true := by
  let x : Fin q → Bool := fun v => a (Fin.castAdd m v)
  by_cases h3 : C.lits.length ≤ 3
  · simp only [splitClauseAt, h3, ↓reduceDIte, List.mem_singleton] at ha
    have hc := ha _ rfl; simp only [evalClause, List.any_map] at hc; exact hc
  · by_contra hfalse
    have hnone : ∀ (j : ℕ) (hj : j < C.lits.length), evalLit x (C.lits[j]'hj) = false := fun j hj => by
      by_contra htr
      have htr' : evalLit x (C.lits[j]'hj) = true := by cases h : evalLit x (C.lits[j]'hj) <;> simp_all
      exact hfalse (List.any_eq_true.mpr ⟨_, List.getElem_mem hj, htr'⟩)
    let L := C.lits.length
    have hchain : ∀ (j : ℕ) (hj : j < L - 3), a ⟨off + j, by omega⟩ = true := fun j hj => by
      induction j with
      | zero =>
          have hc := ha _ (by
            simp only [splitClauseAt, h3, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨0, by omega⟩, rfl⟩)
          simp only [↓reduceDIte, evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, liftLit] at hc
          have hl0 := hnone 0 (by omega); have hl1 := hnone 1 (by omega)
          dsimp only [evalLit] at hl0 hl1; rw [hl0, hl1] at hc; simpa using hc
      | succ j ih =>
          have hprev := ih (by omega)
          have hc := ha _ (by
            simp only [splitClauseAt, h3, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
            exact ⟨⟨j + 1, by omega⟩, rfl⟩)
          have hne0 : (j + 1 : ℕ) ≠ 0 := by omega
          have hneLast : (j + 1 : ℕ) + 1 ≠ L - 2 := by omega
          simp only [hne0, hneLast, L, ↓reduceDIte, evalClause, List.any_cons, List.any_nil,
            Bool.or_false, evalLit, liftLit, Nat.add_sub_cancel] at hc
          have hnz : (a ⟨off + j, by omega⟩ == false) = false := by simp [hprev]
          have hlm := hnone (j + 1 + 1) (by omega); dsimp only [evalLit] at hlm
          rw [hnz, hlm] at hc; simpa [Nat.add_zero] using hc
    have hlast := ha _ (by
      simp only [splitClauseAt, h3, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
      exact ⟨⟨L - 3, by omega⟩, rfl⟩)
    have hne0 : L - 3 ≠ 0 := by omega
    have hlastEq : L - 3 + 1 = L - 2 := by omega
    simp only [hne0, hlastEq, L, ↓reduceDIte, evalClause, List.any_cons, List.any_nil,
      Bool.or_false, evalLit, liftLit] at hlast
    have hnz : (a ⟨off + (L - 4), by omega⟩ == false) = false := by simp [hchain (L - 4) (by omega)]
    have hla : (a (Fin.castAdd m (C.lits[L - 2]'(by omega)).var) ==
        (C.lits[L - 2]'(by omega)).pos) = false := hnone (L - 2) (by omega)
    have hlb : (a (Fin.castAdd m (C.lits[L - 1]'(by omega)).var) ==
        (C.lits[L - 1]'(by omega)).pos) = false := hnone (L - 1) (by omega)
    dsimp only [L] at hnz hla hlb; rw [hnz, hla, hlb] at hlast; simp at hlast

/-- Completeness of `splitClauseAt`: whenever `x` satisfies `C`, setting auxiliary variable
`off + j` to `false` iff some literal at index `≤ j + 1` is true satisfies all generated
`3`-clauses while only modifying indices in `[off, off + C.lits.length - 3)`. -/
def splitClauseWitness {q k : ℕ} (C : KSATClause q k) (off : ℕ) (x : Fin q → Bool)
    (i : ℕ) : Bool :=
  let j := i - off
  !((List.finRange (j + 2)).any fun r =>
    if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false)

/-- Proof that `splitClauseWitness` satisfies all clauses emitted by `splitClauseAt`. -/
theorem splitClauseAt_complete {q k m : ℕ} (C : KSATClause q k) (off : ℕ) (hq : q ≤ off)
    (hoff : off + (C.lits.length - 3) ≤ q + m) (a : Fin (q + m) → Bool)
    (_ha_low : ∀ v : Fin q, a (Fin.castAdd m v) = a ⟨v.val, by omega⟩)
    (ha_win : ∀ (j : ℕ) (hj : j < C.lits.length - 3),
      a ⟨off + j, by omega⟩ = splitClauseWitness C off (fun v => a (Fin.castAdd m v)) (off + j))
    (hC : evalClause (fun v => a (Fin.castAdd m v)) C = true) :
    ∀ c ∈ splitClauseAt C off hq hoff, evalClause a c = true := by
  let x : Fin q → Bool := fun v => a (Fin.castAdd m v)
  by_cases h3 : C.lits.length ≤ 3
  · simp only [splitClauseAt, h3, ↓reduceDIte, List.mem_singleton]
    rintro c rfl
    simp only [evalClause, List.any_map]
    exact (by simpa only [evalClause, liftLit] using hC :
      C.lits.any (evalLit fun v => a (Fin.castAdd m v)) = true)
  · simp only [splitClauseAt, h3, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
    rintro c ⟨j, rfl⟩
    let L := C.lits.length
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceDIte]
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, liftLit]
      have hz := ha_win 0 (by omega)
      simp only [Nat.add_zero] at hz
      rw [hz]
      have h02 : (List.finRange 2).any (fun r =>
          if hr : r.val < L then evalLit x (C.lits[r.val]'hr) else false) =
          (evalLit x (C.lits[0]'(by omega)) || evalLit x (C.lits[1]'(by omega))) := by
        have hfr : List.finRange 2 = [0, 1] := rfl
        have h0L : 0 < C.lits.length := by omega
        have h1L : 1 < C.lits.length := by omega
        rw [hfr]; simp [h0L, h1L, L]
      have hsz : (splitClauseWitness C off x off == true) =
          !(evalLit x (C.lits[0]'(by omega)) || evalLit x (C.lits[1]'(by omega))) := by
        dsimp only [splitClauseWitness]
        rw [Nat.sub_self, zero_add]
        dsimp only [L] at h02
        rw [h02]
        cases (evalLit x (C.lits[0]'(by omega)) || evalLit x (C.lits[1]'(by omega))) <;> rfl
      dsimp only [x, evalLit] at hsz
      rw [← Bool.or_assoc, hsz]
      exact Bool.or_not_self _
    · by_cases hjLast : j.val + 1 = L - 2
      · simp only [hj0, hjLast, L, ↓reduceDIte]
        simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, liftLit]
        have hz := ha_win (L - 4) (by omega)
        dsimp only [L] at hz
        rw [hz]
        simp only [splitClauseWitness]
        rw [Nat.add_sub_cancel_left]
        have hpref : (List.finRange (C.lits.length - 4 + 2)).any (fun r =>
            if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) = true ∨
            evalLit x (C.lits[C.lits.length - 2]'(by omega)) = true ∨
            evalLit x (C.lits[C.lits.length - 1]'(by omega)) = true := by
          rcases List.any_eq_true.mp hC with ⟨l, hlmem, hlit⟩
          rcases List.mem_iff_getElem.mp hlmem with ⟨r, hr, rfl⟩
          have hr_cases : r < C.lits.length - 2 ∨ r = C.lits.length - 2 ∨ r = C.lits.length - 1 := by omega
          rcases hr_cases with hlt | heq2 | heq1
          · left
            refine List.any_eq_true.mpr ⟨⟨r, by omega⟩, List.mem_finRange _, ?_⟩
            simpa [hr] using hlit
          · right; left; subst heq2; exact hlit
          · right; right; subst heq1; exact hlit
        rcases hpref with h1 | h2 | h3'
        · rw [h1]; rfl
        · rw [show (a (Fin.castAdd m (C.lits[C.lits.length - 2]'(by omega)).var) ==
              (C.lits[C.lits.length - 2]'(by omega)).pos) = true from h2]
          simp
        · rw [show (a (Fin.castAdd m (C.lits[C.lits.length - 1]'(by omega)).var) ==
              (C.lits[C.lits.length - 1]'(by omega)).pos) = true from h3']
          simp
      · simp only [hj0, hjLast, L, ↓reduceDIte]
        simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, liftLit]
        have hz1 := ha_win (j.val - 1) (by omega)
        have hz2 := ha_win j.val (by omega)
        rw [hz1, hz2]
        simp only [splitClauseWitness]
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
        have hstep : (List.finRange (j.val + 2)).any (fun r =>
            if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) =
            ((List.finRange (j.val - 1 + 2)).any (fun r =>
              if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) ||
              evalLit x (C.lits[j.val + 1]'(by omega))) := by
          have hjeq : j.val - 1 + 2 = j.val + 1 := by omega
          rw [hjeq, List.finRange_succ_last, List.any_append]
          simp only [List.any_cons, List.any_nil, Bool.or_false, Fin.val_last]
          have hcongr : (List.map Fin.castSucc (List.finRange (j.val + 1))).any (fun r =>
              if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) =
              (List.finRange (j.val + 1)).any (fun r =>
                if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) := by
            rw [List.any_map]; rfl
          rw [hcongr]
          have hltL : j.val + 1 < C.lits.length := by omega
          simp [hltL]
        have hnot1 : ((!((List.finRange (j.val - 1 + 2)).any fun r =>
            if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false)) == false) =
            ((List.finRange (j.val - 1 + 2)).any fun r =>
              if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) := by
          cases ((List.finRange (j.val - 1 + 2)).any _) <;> rfl
        have hnot2 : ((!((List.finRange (j.val + 2)).any fun r =>
            if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false)) == true) =
            !((List.finRange (j.val + 2)).any fun r =>
              if hr : r.val < C.lits.length then evalLit x (C.lits[r.val]'hr) else false) := by
          cases ((List.finRange (j.val + 2)).any _) <;> rfl
        dsimp only [x, evalLit] at hnot1 hnot2 hstep ⊢
        rw [← Bool.or_assoc, hnot1, hnot2, hstep]
        exact Bool.or_not_self _

/-- Starting auxiliary offset for clause index `i` in `φ.clauses`. -/
def clauseAuxOffset {q k : ℕ} (φ : KSATFormula q k) (i : ℕ) : ℕ :=
  q + ((φ.clauses.take i).map clauseAuxVars).sum

/-- Monotonicity bound for `clauseAuxOffset`: `clauseAuxOffset φ i + clauseAuxVars C ≤ q + formulaAuxVars φ`. -/
theorem clauseAuxOffset_bound {q k : ℕ} (φ : KSATFormula q k) (i : Fin φ.clauses.length) :
    clauseAuxOffset φ i + clauseAuxVars φ.clauses[i] ≤ q + formulaAuxVars φ := by
  unfold clauseAuxOffset formulaAuxVars
  have htake : (φ.clauses.take (i.val + 1)).map clauseAuxVars =
      (φ.clauses.take i.val).map clauseAuxVars ++ [clauseAuxVars φ.clauses[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, List.map_append]
    rfl
  have hsum : ((φ.clauses.take i.val).map clauseAuxVars).sum + clauseAuxVars φ.clauses[i] =
      ((φ.clauses.take (i.val + 1)).map clauseAuxVars).sum := by
    rw [htake, List.sum_append]; simp
  have hle : ((φ.clauses.take (i.val + 1)).map clauseAuxVars).sum ≤
      (φ.clauses.map clauseAuxVars).sum := by
    conv_rhs => rw [← List.take_append_drop (i.val + 1) φ.clauses, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  omega

/-- Tseitin reduction from an arbitrary `k`-SAT formula `φ` to an equisatisfiable `3`-SAT
formula over `q + formulaAuxVars φ` variables (`Corollary 3.4`). -/
def kSatTo3Sat {q k : ℕ} (φ : KSATFormula q k) : KSATFormula (q + formulaAuxVars φ) 3 where
  clauses := (List.finRange φ.clauses.length).flatMap fun i : Fin φ.clauses.length =>
    splitClauseAt (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
      (Nat.le_add_right q _) (clauseAuxOffset_bound φ i)

/-- Clause-count bound for `kSatTo3Sat φ`: at most `φ.clauses.length + formulaAuxVars φ ≤
φ.clauses.length + totalLitOccs φ` clauses. -/
theorem kSatTo3Sat_clauses_length_le {q k : ℕ} (φ : KSATFormula q k) :
    (kSatTo3Sat φ).clauses.length ≤ φ.clauses.length + formulaAuxVars φ := by
  unfold kSatTo3Sat
  rw [List.length_flatMap]
  have hcl : ∀ i : Fin φ.clauses.length,
      (splitClauseAt (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
        (Nat.le_add_right q _) (clauseAuxOffset_bound φ i)).length ≤
        1 + clauseAuxVars (φ.clauses[i.val]'i.isLt) := fun i => by
    unfold splitClauseAt
    split_ifs with h3
    · simp
    · simp only [List.length_map, List.length_finRange, clauseAuxVars]
      omega
  have hsum_le : ∀ l : List (Fin φ.clauses.length),
      (l.map fun i => (splitClauseAt (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
        (Nat.le_add_right q _) (clauseAuxOffset_bound φ i)).length).sum ≤
        (l.map fun i => 1 + clauseAuxVars φ.clauses[i]).sum := fun l => by
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (hcl a) ih
  calc ((List.finRange φ.clauses.length).map fun i =>
        (splitClauseAt (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
          (Nat.le_add_right q _) (clauseAuxOffset_bound φ i)).length).sum
      ≤ ((List.finRange φ.clauses.length).map fun i => 1 + clauseAuxVars φ.clauses[i]).sum :=
          hsum_le _
    _ = φ.clauses.length + formulaAuxVars φ := by
          unfold formulaAuxVars
          have hmap : (φ.clauses.map clauseAuxVars).sum =
              ((List.finRange φ.clauses.length).map fun i => clauseAuxVars φ.clauses[i]).sum := by
            congr 1
            exact List.ext_getElem (by simp) fun i hi1 hi2 => by simp
          rw [hmap]
          have hsplit : ∀ (l : List (Fin φ.clauses.length)),
              (l.map fun i => 1 + clauseAuxVars φ.clauses[i]).sum =
                l.length + (l.map fun i => clauseAuxVars φ.clauses[i]).sum := fun l => by
            induction l with
            | nil => simp
            | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
          rw [hsplit (List.finRange φ.clauses.length), List.length_finRange]

/-- Explicit witness extending any satisfying assignment `x : Fin q → Bool` of `φ` to
`Fin (q + formulaAuxVars φ) → Bool`. -/
def kSatTo3SatWitness {q k : ℕ} (φ : KSATFormula q k) (x : Fin q → Bool) :
    Fin (q + formulaAuxVars φ) → Bool := fun idx =>
  if hq : idx.val < q then x ⟨idx.val, hq⟩
  else
    match (List.finRange φ.clauses.length).find? fun i : Fin φ.clauses.length =>
        decide (clauseAuxOffset φ i.val ≤ idx.val ∧
          idx.val < clauseAuxOffset φ i.val + clauseAuxVars (φ.clauses[i.val]'i.isLt)) with
    | some i => splitClauseWitness (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val) x idx.val
    | none => false

/-- Disjointness of auxiliary variable intervals across distinct clauses. -/
private theorem clauseAuxOffset_disjoint {q k : ℕ} (φ : KSATFormula q k)
    {i i' : Fin φ.clauses.length} (hlt : i.val < i'.val) :
    clauseAuxOffset φ i + clauseAuxVars φ.clauses[i] ≤ clauseAuxOffset φ i' := by
  unfold clauseAuxOffset
  have htake : (φ.clauses.take (i.val + 1)).map clauseAuxVars =
      (φ.clauses.take i.val).map clauseAuxVars ++ [clauseAuxVars φ.clauses[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, List.map_append]
    rfl
  have hle : ((φ.clauses.take (i.val + 1)).map clauseAuxVars).sum ≤
      ((φ.clauses.take i'.val).map clauseAuxVars).sum := by
    have hsplit : φ.clauses.take i'.val =
        φ.clauses.take (i.val + 1) ++ (φ.clauses.take i'.val).drop (i.val + 1) := by
      rw [← List.take_append_drop (i.val + 1) (φ.clauses.take i'.val)]
      simp [List.take_take, Nat.min_eq_left hlt]
    rw [hsplit, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  rw [htake, List.sum_append] at hle
  simp only [List.sum_singleton] at hle
  omega

/-- Auxiliary theorem: `kSatTo3SatWitness` recovers `x` on the original variables `Fin q` and
provides the Tseitin witness for every clause `i`. -/
theorem kSatTo3SatWitness_spec {q k : ℕ} (φ : KSATFormula q k) (x : Fin q → Bool)
    (hx : evalFormula x φ = true) :
    (∀ v : Fin q, kSatTo3SatWitness φ x (Fin.castAdd (formulaAuxVars φ) v) = x v) ∧
      evalFormula (kSatTo3SatWitness φ x) (kSatTo3Sat φ) = true := by
  let a := kSatTo3SatWitness φ x
  have hlow : ∀ v : Fin q, a (Fin.castAdd (formulaAuxVars φ) v) = x v := fun v => by
    simp [a, kSatTo3SatWitness, v.isLt]
  refine ⟨hlow, ?_⟩
  rw [evalFormula, List.all_eq_true]
  intro c hc
  simp only [kSatTo3Sat, List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ⟨i, hci⟩
  have hCi : evalClause (fun v => a (Fin.castAdd (formulaAuxVars φ) v)) φ.clauses[i] = true := by
    simpa [hlow] using (List.all_eq_true.mp hx) _ (List.getElem_mem i.isLt)
  refine splitClauseAt_complete (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
    (Nat.le_add_right q _) (clauseAuxOffset_bound φ i) a (fun _ => rfl) (fun j hj => ?_) hCi c hci
  have hnotq : ¬(clauseAuxOffset φ i.val + j < q) := by
    have := Nat.le_add_right q ((φ.clauses.take i.val).map clauseAuxVars).sum
    change q ≤ clauseAuxOffset φ i.val at this
    omega
  have hfind : (List.finRange φ.clauses.length).find? (fun i' : Fin φ.clauses.length =>
      decide (clauseAuxOffset φ i'.val ≤ clauseAuxOffset φ i.val + j ∧
        clauseAuxOffset φ i.val + j <
          clauseAuxOffset φ i'.val + clauseAuxVars (φ.clauses[i'.val]'i'.isLt))) = some i := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, i.val, by simp [i.isLt], by simp, fun m hm => ?_⟩
    · simp only [decide_eq_true_eq]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by simpa [clauseAuxVars] using hj) _⟩
    · simp only [List.getElem_finRange, Fin.val_cast]
      have hdisj := clauseAuxOffset_disjoint φ (i := ⟨m, by omega⟩) (i' := i) hm
      change clauseAuxOffset φ m + clauseAuxVars (φ.clauses[m]'(by omega)) ≤
        clauseAuxOffset φ i.val at hdisj
      dsimp only [clauseAuxVars] at hdisj
      rw [Bool.not_eq_true', decide_eq_false_iff_not]; intro ⟨_, hlt⟩
      dsimp only [clauseAuxVars] at hlt; omega
  have hbd := clauseAuxOffset_bound φ i
  change clauseAuxOffset φ i.val + clauseAuxVars (φ.clauses[i.val]'i.isLt) ≤
    q + formulaAuxVars φ at hbd
  dsimp only [clauseAuxVars] at hbd
  have hL : a ⟨clauseAuxOffset φ i.val + j, by omega⟩ =
      splitClauseWitness (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
        x (clauseAuxOffset φ i.val + j) := by
    dsimp [a, kSatTo3SatWitness]; rw [dite_eq_right_iff.mpr fun h => absurd h hnotq, hfind]
  have hR : splitClauseWitness (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
      (fun v => a (Fin.castAdd (formulaAuxVars φ) v)) (clauseAuxOffset φ i.val + j) =
      splitClauseWitness (φ.clauses[i.val]'i.isLt) (clauseAuxOffset φ i.val)
        x (clauseAuxOffset φ i.val + j) := by
    congr 1; ext v; exact hlow v
  exact hL.trans hR.symm

/-- **Corollary 3.4 (`k`-SAT to `3`-SAT and `CTP` with block size `≤ 7`):**
For every `k`-SAT formula `φ` (`2 ≤ k`), `satPolytope φ` is an affine projection (`IsProjExt`) of
`satPolytope (kSatTo3Sat φ)` and hence of `ctpFin (satBlockConfig (kSatTo3Sat φ))`, whose blocks
all have cardinality at most `7`, with polynomial size `≤ 4 * (q + aux) + 7 * (p + aux)` (`aux ≤
totalLitOccs φ`). -/
theorem cor_3_4_kSat_reduces_to_threeSat_ctp {q k : ℕ} (φ : KSATFormula q k) :
    IsProjExt (satPolytope φ) (ctpFin (satBlockConfig (kSatTo3Sat φ))) ∧
      (∀ idx, ((satBlockConfig (kSatTo3Sat φ)).blocks idx).card ≤ 7) ∧
      ((satBlockConfig (kSatTo3Sat φ)).size ≤
        4 * (q + formulaAuxVars φ) + 7 * (φ.clauses.length + formulaAuxVars φ)) ∧
      (φ.IsSatisfiable ↔ (CT (satBlockConfig (kSatTo3Sat φ))).Nonempty) := by
  let ψ := kSatTo3Sat φ
  let π : (Fin (q + formulaAuxVars φ) → ℚ) →ᵃ[ℚ] (Fin q → ℚ) :=
    ({ toFun := fun y v => y (Fin.castAdd (formulaAuxVars φ) v)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
        (Fin (q + formulaAuxVars φ) → ℚ) →ₗ[ℚ] (Fin q → ℚ)).toAffineMap
  have hProj3 : IsProjExt (satPolytope φ) (satPolytope ψ) := by
    refine ⟨π, ?_⟩
    unfold satPolytope
    rw [π.image_convexHull]
    congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨fun v => a (Fin.castAdd (formulaAuxVars φ) v), ?_, rfl⟩
      rw [evalFormula, List.all_eq_true]
      intro C hC
      rcases List.mem_iff_getElem.mp hC with ⟨i, hi, rfl⟩
      refine splitClauseAt_sound (φ.clauses[i]) (clauseAuxOffset φ i)
        (Nat.le_add_right q _) (clauseAuxOffset_bound φ ⟨i, hi⟩) a fun c hci => ?_
      refine (List.all_eq_true.mp ha) c ?_
      simp only [ψ, kSatTo3Sat, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨⟨i, hi⟩, hci⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hlow, hsat⟩ := kSatTo3SatWitness_spec φ x hx
      refine ⟨boolToRatVec (kSatTo3SatWitness φ x), ⟨kSatTo3SatWitness φ x, hsat, rfl⟩, ?_⟩
      ext v
      simp [π, boolToRatVec, hlow v]
  have h3 := cor_3_3_threeSat_ctp ψ
  refine ⟨hProj3.trans h3.1, h3.2.1, le_trans h3.2.2.1 ?_, ?_⟩
  · have hcl : ψ.clauses.length ≤ φ.clauses.length + formulaAuxVars φ :=
      kSatTo3Sat_clauses_length_le φ
    omega
  · constructor
    · rintro ⟨x, hx⟩
      exact h3.2.2.2.mp ⟨kSatTo3SatWitness φ x, (kSatTo3SatWitness_spec φ x hx).2⟩
    · intro hne
      obtain ⟨a, ha⟩ := h3.2.2.2.mpr hne
      refine ⟨fun v => a (Fin.castAdd (formulaAuxVars φ) v), ?_⟩
      rw [evalFormula, List.all_eq_true]
      intro C hC
      rcases List.mem_iff_getElem.mp hC with ⟨i, hi, rfl⟩
      refine splitClauseAt_sound (φ.clauses[i]) (clauseAuxOffset φ i)
        (Nat.le_add_right q _) (clauseAuxOffset_bound φ ⟨i, hi⟩) a fun c hci => ?_
      refine (List.all_eq_true.mp ha) c ?_
      simp only [ψ, kSatTo3Sat, List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨⟨i, hi⟩, hci⟩

/-- Convert a single `BGate` at wire `k < N` into at most `3` Tseitin `3`-SAT clauses over
`Fin N`. -/
def bGateToClauses (N k : ℕ) (hk : k < N) (g : SATCertificate.BGate)
    (hwf : SATCertificate.wfGate k g) : List (KSATClause N 3) :=
  let vk : Fin N := ⟨k, hk⟩
  match hg1 : g.1 with
  | 0 => [⟨[⟨vk, false⟩], by simp, by simp, by simp⟩]
  | 1 => [⟨[⟨vk, true⟩], by simp, by simp, by simp⟩]
  | 2 =>
      let ha : g.2.1 < k := by simpa [SATCertificate.wfGate, hg1] using hwf
      let va : Fin N := ⟨g.2.1, lt_trans ha hk⟩
      have hne : va ≠ vk := by simp [va, vk, Fin.ext_iff]; omega
      [ ⟨[⟨va, true⟩, ⟨vk, true⟩], by simp, by simp, by simp [hne]⟩,
        ⟨[⟨va, false⟩, ⟨vk, false⟩], by simp, by simp, by simp [hne]⟩ ]
  | _ + 3 =>
      let hab : g.2.1 < k ∧ g.2.2 < k := by simpa [SATCertificate.wfGate, hg1] using hwf
      let va : Fin N := ⟨g.2.1, lt_trans hab.1 hk⟩
      let vb : Fin N := ⟨g.2.2, lt_trans hab.2 hk⟩
      have hnak : va ≠ vk := by simp [va, vk, Fin.ext_iff]; omega
      have hnbk : vb ≠ vk := by simp [vb, vk, Fin.ext_iff]; omega
      if heq : g.2.1 = g.2.2 then
        [ ⟨[⟨va, false⟩, ⟨vk, true⟩], by simp, by simp, by simp [hnak]⟩,
          ⟨[⟨va, true⟩, ⟨vk, false⟩], by simp, by simp, by simp [hnak]⟩ ]
      else
        have hnab : va ≠ vb := by simp [va, vb, Fin.ext_iff]; omega
        [ ⟨[⟨va, false⟩, ⟨vb, false⟩, ⟨vk, true⟩], by simp, by simp,
            by simp [hnab, hnak, hnbk]⟩,
          ⟨[⟨va, true⟩, ⟨vk, false⟩], by simp, by simp, by simp [hnak]⟩,
          ⟨[⟨vb, true⟩, ⟨vk, false⟩], by simp, by simp, by simp [hnbk]⟩ ]

/-- `bGateToClauses` emits at most `3` clauses. -/
theorem bGateToClauses_length_le (N k : ℕ) (hk : k < N) (g : SATCertificate.BGate)
    (hwf : SATCertificate.wfGate k g) : (bGateToClauses N k hk g hwf).length ≤ 3 := by
  unfold bGateToClauses
  split <;> simp_all
  · split_ifs <;> simp

/-- Soundness/completeness of `bGateToClauses`: whenever `z u = wireVal vals u` for all `u < k`,
`z vk = evalGate vals g` iff all clauses of `bGateToClauses N k hk g hwf` hold under `z`. -/
theorem bGateToClauses_iff (N k : ℕ) (hk : k < N) (g : SATCertificate.BGate)
    (hwf : SATCertificate.wfGate k g) (vals : SATCertificate.Word) (z : Fin N → Bool)
    (hz : ∀ (u : ℕ) (hu : u < k), z ⟨u, lt_trans hu hk⟩ = SATCertificate.wireVal vals u) :
    (∀ c ∈ bGateToClauses N k hk g hwf, evalClause z c = true) ↔
      z ⟨k, hk⟩ = SATCertificate.evalGate vals g := by
  unfold bGateToClauses SATCertificate.evalGate; split
  next hg1 => simp [hg1, evalClause, evalLit]
  next hg1 => simp [hg1, evalClause, evalLit]
  next hg1 =>
    have ha : g.2.1 < k := by simpa [SATCertificate.wfGate, hg1] using hwf
    simp only [hg1, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, hz g.2.1 ha]
    cases SATCertificate.wireVal vals g.2.1 <;> cases z ⟨k, hk⟩ <;> decide
  next hg1 =>
    have hab : g.2.1 < k ∧ g.2.2 < k := by simpa [SATCertificate.wfGate, hg1] using hwf
    have hza := hz g.2.1 hab.1; have hzb := hz g.2.2 hab.2; simp only [hg1]
    split_ifs with heq
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
        evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, hza]
      have hzb' : SATCertificate.wireVal vals g.2.1 = SATCertificate.wireVal vals g.2.2 := by
        rw [← hza, show (⟨g.2.1, lt_trans hab.1 hk⟩ : Fin N) = ⟨g.2.2, lt_trans hab.2 hk⟩ from Fin.ext heq, hzb]
      rw [← hzb']; cases SATCertificate.wireVal vals g.2.1 <;> cases z ⟨k, hk⟩ <;> decide
    · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
        evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, hza, hzb]
      cases SATCertificate.wireVal vals g.2.1 <;> cases SATCertificate.wireVal vals g.2.2 <;> cases z ⟨k, hk⟩ <;> decide

/-- Recursively emit Tseitin `3`-SAT clauses for all gates in a well-formed DAG `gs`. -/
def dagGateClauses (m N : ℕ) : (gs : List SATCertificate.BGate) →
    SATCertificate.wfDAG m gs → m + gs.length ≤ N → List (KSATClause N 3)
  | [], _, _ => []
  | g :: gs, hwf, hN =>
      bGateToClauses N (m + gs.length) (by simp only [List.length_cons] at hN; omega) g hwf.2 ++
        dagGateClauses m N gs hwf.1 (by simp only [List.length_cons] at hN; omega)

/-- Clause-count bound for `dagGateClauses`. -/
theorem dagGateClauses_length_le (m N : ℕ) (gs : List SATCertificate.BGate)
    (hwf : SATCertificate.wfDAG m gs) (hN : m + gs.length ≤ N) :
    (dagGateClauses m N gs hwf hN).length ≤ 3 * gs.length := by
  induction gs with
  | nil => simp [dagGateClauses]
  | cons g gs ih =>
      simp only [dagGateClauses, List.length_append, List.length_cons]
      have h1 := bGateToClauses_length_le N (m + gs.length)
        (by simp only [List.length_cons] at hN; omega) g hwf.2
      have h2 := ih hwf.1 (by simp only [List.length_cons] at hN; omega); omega

/-- Length invariant of `SATCertificate.evalDAG`: `(evalDAG w gs).length = w.length + gs.length`. -/
theorem evalDAG_length (w : SATCertificate.Word) (gs : List SATCertificate.BGate) :
    (SATCertificate.evalDAG w gs).length = w.length + gs.length := by
  induction gs with
  | nil => simp [SATCertificate.evalDAG]
  | cons g gs ih => simp [SATCertificate.evalDAG, ih, List.length_append, Nat.add_assoc]

/-- Prefix-stability of `wireVal` under `evalDAG`: extending `vals` preserves wires `< vals.length`. -/
theorem wireVal_append_lt {vals rest : SATCertificate.Word} {u : ℕ} (hu : u < vals.length) :
    SATCertificate.wireVal (vals ++ rest) u = SATCertificate.wireVal vals u := by
  simp [SATCertificate.wireVal, List.getElem?_append_left hu]

/-- Evaluation formula for `wireVal (evalDAG w gs) u` across all wires `u < m + gs.length`. -/
theorem wireVal_evalDAG_cons_lt {w : SATCertificate.Word} {g : SATCertificate.BGate}
    {gs : List SATCertificate.BGate} {u : ℕ} (hu : u < w.length + gs.length) :
    SATCertificate.wireVal (SATCertificate.evalDAG w (g :: gs)) u =
      SATCertificate.wireVal (SATCertificate.evalDAG w gs) u :=
  wireVal_append_lt (by rw [evalDAG_length]; exact hu)

/-- Evaluation formula for the newly added gate wire `m + gs.length`. -/
theorem wireVal_evalDAG_cons_last {w : SATCertificate.Word} {g : SATCertificate.BGate}
    {gs : List SATCertificate.BGate} :
    SATCertificate.wireVal (SATCertificate.evalDAG w (g :: gs)) (w.length + gs.length) =
      SATCertificate.evalGate (SATCertificate.evalDAG w gs) g := by
  change SATCertificate.wireVal (SATCertificate.evalDAG w gs ++
      [SATCertificate.evalGate (SATCertificate.evalDAG w gs) g]) (w.length + gs.length) = _
  simp [SATCertificate.wireVal, evalDAG_length w gs]

/-- Soundness and completeness of `dagGateClauses`: an assignment `z : Fin N → Bool` agrees with
input `w` (`w.length = m`) and satisfies `dagGateClauses` iff `z ⟨u, _⟩ = wireVal (evalDAG w gs) u`
for every wire `u < m + gs.length`. -/
theorem dagGateClauses_iff (m N : ℕ) (gs : List SATCertificate.BGate)
    (hwf : SATCertificate.wfDAG m gs) (hN : m + gs.length ≤ N) (w : SATCertificate.Word)
    (hw : w.length = m) (z : Fin N → Bool)
    (hz_in : ∀ (u : ℕ) (hu : u < m), z ⟨u, by omega⟩ = SATCertificate.wireVal w u) :
    (∀ c ∈ dagGateClauses m N gs hwf hN, evalClause z c = true) ↔
      ∀ (u : ℕ) (hu : u < m + gs.length),
        z ⟨u, lt_of_lt_of_le hu hN⟩ = SATCertificate.wireVal (SATCertificate.evalDAG w gs) u := by
  induction gs with
  | nil =>
      simp only [dagGateClauses, List.not_mem_nil, false_implies, List.length_nil, Nat.add_zero,
        SATCertificate.evalDAG]
      exact ⟨fun _ => hz_in, fun _ _ => trivial⟩
  | cons g gs ih =>
      have hN' : m + gs.length ≤ N := by simp only [List.length_cons] at hN; omega
      have hih := ih hwf.1 hN' hz_in
      simp only [dagGateClauses, List.mem_append, List.length_cons]
      constructor
      · intro hall u hu
        have htail := hih.mp (fun c hc => hall c (Or.inr hc))
        have hg := (bGateToClauses_iff N (m + gs.length)
          (by simp only [List.length_cons] at hN; omega)
          g hwf.2 (SATCertificate.evalDAG w gs) z htail).mp (fun c hc => hall c (Or.inl hc))
        by_cases hlt : u < m + gs.length
        · rw [htail u hlt, wireVal_evalDAG_cons_lt (by omega)]
        · have hueq : u = m + gs.length := by omega
          subst hueq
          rw [hg, ← hw, wireVal_evalDAG_cons_last]
      · intro hall c hc
        have hprev : ∀ (u : ℕ) (hu : u < m + gs.length),
            z ⟨u, lt_of_lt_of_le hu hN'⟩ =
              SATCertificate.wireVal (SATCertificate.evalDAG w gs) u := fun u hu => by
          rw [hall u (by omega), wireVal_evalDAG_cons_lt (by omega)]
        rcases hc with h1 | h2
        · refine (bGateToClauses_iff N (m + gs.length)
            (by simp only [List.length_cons] at hN; omega)
            g hwf.2 (SATCertificate.evalDAG w gs) z hprev).mpr ?_ c h1
          rw [hall (m + gs.length) (by omega), ← hw, wireVal_evalDAG_cons_last]
        · exact hih.mpr hprev c h2

/-- Full Tseitin `3`-SAT formula for a well-formed DAG `(gs, out)` asserting `out` evaluates to
`true`. -/
def dagTo3CNF (m : ℕ) (gs : List SATCertificate.BGate) (out : ℕ)
    (hwf : SATCertificate.wfDAG m gs) (hout : out < m + gs.length) :
    KSATFormula (m + gs.length) 3 where
  clauses := ⟨[⟨⟨out, hout⟩, true⟩], by simp, by simp, by simp⟩ ::
    dagGateClauses m (m + gs.length) gs hwf (le_refl _)

/-- Clause-count bound for `dagTo3CNF`: at most `3 * gs.length + 1` clauses. -/
theorem dagTo3CNF_clauses_length_le (m : ℕ) (gs : List SATCertificate.BGate) (out : ℕ)
    (hwf : SATCertificate.wfDAG m gs) (hout : out < m + gs.length) :
    (dagTo3CNF m gs out hwf hout).clauses.length ≤ 3 * gs.length + 1 := by
  simp only [dagTo3CNF, List.length_cons]
  have hle := dagGateClauses_length_le m (m + gs.length) gs hwf (le_refl _)
  omega

/-- Exact correspondence between DAG evaluation on `w` (`w.length = m`) and extensions to
satisfying assignments of `dagTo3CNF`. -/
theorem dagTo3CNF_eval_iff (m : ℕ) (gs : List SATCertificate.BGate) (out : ℕ)
    (hwf : SATCertificate.wfDAG m gs) (hout : out < m + gs.length)
    (w : SATCertificate.Word) (hw : w.length = m) :
    SATCertificate.wireVal (SATCertificate.evalDAG w gs) out = true ↔
      ∃ z : Fin (m + gs.length) → Bool,
        (∀ i : Fin m, z (Fin.castAdd gs.length i) = w[i.val]'(by omega)) ∧
        evalFormula z (dagTo3CNF m gs out hwf hout) = true := by
  have hz_in_equiv : ∀ z : Fin (m + gs.length) → Bool,
      (∀ i : Fin m, z (Fin.castAdd gs.length i) = w[i.val]'(by omega)) ↔
      (∀ (u : ℕ) (hu : u < m), z ⟨u, by omega⟩ = SATCertificate.wireVal w u) := fun z =>
    ⟨fun h u hu => by
      simpa [SATCertificate.wireVal, List.getElem?_eq_getElem (by omega : u < w.length)] using h ⟨u, hu⟩,
     fun h i => by
      rw [show Fin.castAdd gs.length i = ⟨i.val, by omega⟩ from rfl, h i.val i.isLt]
      simp [SATCertificate.wireVal, List.getElem?_eq_getElem (by omega : i.val < w.length)]⟩
  constructor
  · intro hout_true
    let z : Fin (m + gs.length) → Bool := fun idx => SATCertificate.wireVal (SATCertificate.evalDAG w gs) idx.val
    have hzin : ∀ (u : ℕ) (hu : u < m), z ⟨u, by omega⟩ = SATCertificate.wireVal w u := fun u hu => by
      have : ∀ (k : ℕ) (gs' : List SATCertificate.BGate), u < w.length →
          SATCertificate.wireVal (SATCertificate.evalDAG w gs') u = SATCertificate.wireVal w u := fun _ gs' huw => by
        induction gs' with | nil => rfl | cons g' gs'' ih => rw [wireVal_evalDAG_cons_lt (by omega), ih]
      exact this 0 gs (by omega)
    refine ⟨z, (hz_in_equiv z).mpr hzin, ?_⟩
    rw [evalFormula, List.all_eq_true]; intro c hc
    simp only [dagTo3CNF, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simpa [evalClause, evalLit, z] using hout_true
    · exact (dagGateClauses_iff m (m + gs.length) gs hwf (le_refl _) w hw z hzin).mpr
        (fun u hu => rfl) c hc
  · rintro ⟨z, hz_in, hsat⟩
    have hzin := (hz_in_equiv z).mp hz_in
    have hall := List.all_eq_true.mp hsat
    have hgates := (dagGateClauses_iff m (m + gs.length) gs hwf (le_refl _) w hw z hzin).mp
      fun c hc => hall c (by simp [dagTo3CNF, hc])
    have hout_eq := hall ⟨[⟨⟨out, hout⟩, true⟩], by simp, by simp, by simp⟩ (by simp [dagTo3CNF])
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, beq_true] at hout_eq
    rw [← hgates out hout]; exact hout_eq

/-- Accepted `q`-bit decision polytope of a bounded-time `Program` verifier `p` on
fixed prefix `y`, witness length `W`, and step bound `T`. -/
def npVerifierPolytope (p : Program) (y : SATCertificate.Word)
    (q W T : ℕ) : Set (Fin q → ℚ) :=
  convexHull ℚ {v : Fin q → ℚ | ∃ (x : Fin q → Bool) (w : SATCertificate.Word),
    w.length = W ∧ evaluate p (y ++ (List.ofFn x ++ w)) T = some true ∧
      v = boolToRatVec x}

/-- Block configuration `B` representing `npVerifierPolytope p y q W T` via
`SATCertificate.tableauDAG` and `dagTo3CNF` (`Theorem 3.6`). -/
noncomputable def npVerifier3SAT (p : Program) (y : SATCertificate.Word)
    (q W T : ℕ) : KSATFormula (q + W + (SATCertificate.tableauDAG p y (q + W) T).1.length) 3 :=
  let dag := SATCertificate.tableauDAG p y (q + W) T
  have hspec := SATCertificate.tableauDAG_spec p y (q + W) T
  dagTo3CNF (q + W) dag.1 dag.2 hspec.1 hspec.2.1

/-- **Theorem 3.6 (Universality of `CTP` for `NP` verifiers via `SATCertificate.tableauDAG`):**
For any TM program `p`, instance prefix `y`, decision width `q`, witness width `W`, and time bound
`T`, `npVerifierPolytope p y q W T` is an affine projection (`IsProjExt`) of `ctpFin (satBlockConfig
(npVerifier3SAT p y q W T))`, with every block of cardinality at most `7` and polynomial size
bounded by a cubic polynomial in `p.length + y.length + q + W + T + 1`. -/
theorem thm_3_6_np_verifier_proj_ctp (p : Program) (y : SATCertificate.Word)
    (q W T : ℕ) :
    let ψ := npVerifier3SAT p y q W T
    let B := satBlockConfig ψ
    IsProjExt (npVerifierPolytope p y q W T) (ctpFin B) ∧
      (∀ idx, (B.blocks idx).card ≤ 7) ∧
      B.size ≤ 4 * (q + W + (SATCertificate.tableauDAG p y (q + W) T).1.length) +
        7 * (3 * (SATCertificate.tableauDAG p y (q + W) T).1.length + 1) ∧
      (SATCertificate.tableauDAG p y (q + W) T).1.length ≤
        1320 * (p.length + y.length + (q + W) + T + 1) ^ 3 := by
  dsimp only
  let dag := SATCertificate.tableauDAG p y (q + W) T
  have hspec := SATCertificate.tableauDAG_spec p y (q + W) T
  let ψ := npVerifier3SAT p y q W T
  let π : (Fin (q + W + dag.1.length) → ℚ) →ᵃ[ℚ] (Fin q → ℚ) :=
    ({ toFun := fun z v => z (Fin.castAdd dag.1.length (Fin.castAdd W v))
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } :
        (Fin (q + W + dag.1.length) → ℚ) →ₗ[ℚ] (Fin q → ℚ)).toAffineMap
  have hProj : IsProjExt (npVerifierPolytope p y q W T) (satPolytope ψ) := by
    refine ⟨π, ?_⟩; unfold npVerifierPolytope satPolytope; rw [π.image_convexHull]; congr 1; ext v; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      let x : Fin q → Bool := fun i => z (Fin.castAdd dag.1.length (Fin.castAdd W i))
      let w : SATCertificate.Word := List.ofFn fun j : Fin W => z (Fin.castAdd dag.1.length (Fin.natAdd q j))
      let fullWord : SATCertificate.Word := List.ofFn x ++ w
      have hlen_w : w.length = W := List.length_ofFn
      have hlen_full : fullWord.length = q + W := by simp [fullWord, hlen_w]
      have hz_full : ∀ i : Fin (q + W), z (Fin.castAdd dag.1.length i) = fullWord[i.val]'(by omega) := fun i => by
        by_cases hi : i.val < q
        · dsimp [fullWord, x]; rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]; congr 1
        · have hge : (List.ofFn x).length ≤ i.val := by simp; omega
          dsimp [fullWord, w]; rw [List.getElem_append_right hge, List.getElem_ofFn]; congr 1; ext; simp; omega
      have hwire := (dagTo3CNF_eval_iff (q + W) dag.1 dag.2 hspec.1 hspec.2.1 fullWord hlen_full).mpr ⟨z, hz_full, hz⟩
      exact ⟨x, w, hlen_w, (hspec.2.2.2 fullWord hlen_full).mp hwire, by ext i; simp [π, boolToRatVec, x]⟩
    · rintro ⟨x, w, hw, hev, rfl⟩
      let fullWord : SATCertificate.Word := List.ofFn x ++ w
      have hlen_full : fullWord.length = q + W := by simp [fullWord, hw]
      obtain ⟨z, hz_in, hz_sat⟩ := (dagTo3CNF_eval_iff (q + W) dag.1 dag.2 hspec.1 hspec.2.1
        fullWord hlen_full).mp ((hspec.2.2.2 fullWord hlen_full).mpr hev)
      refine ⟨boolToRatVec z, ⟨z, hz_sat, rfl⟩, ?_⟩; ext i
      have hiq : i.val < (List.ofFn x).length := by simp
      have hget : fullWord[(Fin.castAdd W i).val]'(by omega) = x i := by
        dsimp [fullWord]; rw [List.getElem_append_left hiq, List.getElem_ofFn]
      dsimp [π, boolToRatVec]; rw [hz_in (Fin.castAdd W i), hget]
  have h3 := cor_3_3_threeSat_ctp ψ
  refine ⟨hProj.trans h3.1, h3.2.1, le_trans h3.2.2.1 ?_, hspec.2.2.1⟩
  have hcl : ψ.clauses.length ≤ 3 * (SATCertificate.tableauDAG p y (q + W) T).1.length + 1 :=
    dagTo3CNF_clauses_length_le (q + W) dag.1 dag.2 hspec.1 hspec.2.1
  omega

/-- **Theorem 3.6 (General `InNP` decision reduction to `CT` emptiness):**
Every `NP` language `L` yields polynomial-size `3`-SAT-derived block configurations of max block
size at most `7` whose cyclic transversal emptiness decides `L`. -/
theorem thm_3_6_inNP_reduces_to_ctp {L : SATCertificate.Word → Bool} (hL : SATCertificate.InNP L) :
    ∃ (p : Program) (cw kw ct kt : ℕ),
      ∀ y : SATCertificate.Word,
        let W := cw * (y.length + 1) ^ kw
        let T := ct * (y.length + 1) ^ kt
        let ψ := npVerifier3SAT p y 0 W T
        (L y = true ↔ (CT (satBlockConfig ψ)).Nonempty) ∧
          (∀ idx, ((satBlockConfig ψ).blocks idx).card ≤ 7) ∧
          (SATCertificate.tableauDAG p y (0 + W) T).1.length ≤
            1320 * (p.length + y.length + W + T + 1) ^ 3 := by
  rcases hL with ⟨p, cw, kw, ct, kt, hspecL⟩; refine ⟨p, cw, kw, ct, kt, fun y => ?_⟩; dsimp only
  let W := cw * (y.length + 1) ^ kw; let T := ct * (y.length + 1) ^ kt
  have hth := thm_3_6_np_verifier_proj_ctp p y 0 W T; let ψ := npVerifier3SAT p y 0 W T
  have hLiff : L y = true ↔ (CT (satBlockConfig ψ)).Nonempty := by
    rw [hspecL y, ← satFormula_isSatisfiable_iff_ct_nonempty ψ]; constructor
    · rintro ⟨w, hw, hev⟩
      have hspec := SATCertificate.tableauDAG_spec p y (0 + W) T
      have hfull : (w : SATCertificate.Word).length = 0 + W := by omega
      obtain ⟨z, _, hzsat⟩ := (dagTo3CNF_eval_iff (0 + W) _ _ hspec.1 hspec.2.1 w hfull).mp
        ((hspec.2.2.2 w hfull).mpr hev)
      exact ⟨z, hzsat⟩
    · rintro ⟨z, hzsat⟩
      have hspec := SATCertificate.tableauDAG_spec p y (0 + W) T
      let w : SATCertificate.Word := List.ofFn fun j : Fin W => z (Fin.castAdd _ (Fin.natAdd 0 j))
      have hw : w.length = 0 + W := by simp [w]
      have hzin : ∀ i : Fin (0 + W), z (Fin.castAdd _ i) = w[i.val]'(by omega) := fun i => by
        dsimp [w]; rw [List.getElem_ofFn]; congr 1; ext; simp
      exact ⟨w, by simpa using hw, (hspec.2.2.2 w hw).mp
        ((dagTo3CNF_eval_iff (0 + W) _ _ hspec.1 hspec.2.1 w hw).mpr ⟨z, hzin, hzsat⟩)⟩
  exact ⟨hLiff, hth.2.1, by simpa using hth.2.2.2⟩

/-! ## Section 2: Combinatorial Polytopes (`PACK`, `STAB`, `M`, `PM`) (`Rem 3.7`, `Thms 3.8–3.9`, `Cor 3.10`) -/

/-- Set packing instance with `q` subsets of universe `Fin U`. -/
structure SetPackingInst (U q : ℕ) where
  -- Collection of `q` subsets of `Fin U`.
  sets : Fin q → Finset (Fin U)

/-- Predicate asserting `S ⊆ Fin q` is a valid set packing (every element of `Fin U` lies in at
most one selected set). -/
def SetPackingInst.IsPacking {U q : ℕ} (inst : SetPackingInst U q) (S : Finset (Fin q)) : Prop :=
  ∀ u : Fin U, (S.filter fun j => u ∈ inst.sets j).card ≤ 1

/-- Set packing polytope `PACK(inst) ⊆ ℚ^q`. -/
def packPolytope {U q : ℕ} (inst : SetPackingInst U q) : Set (Fin q → ℚ) :=
  convexHull ℚ {v : Fin q → ℚ | ∃ S : Finset (Fin q), inst.IsPacking S ∧ v = indVec S}

/-- Coordinate space for `packBlockConfig inst`: `q` indicator coordinates plus one occurrence
coordinate `(u, j)` whenever `u ∈ inst.sets j`. -/
abbrev PackCoord {U q : ℕ} (inst : SetPackingInst U q) : Type :=
  Fin q ⊕ {p : Fin U × Fin q // p.1 ∈ inst.sets p.2}

/-- Block index space for `packBlockConfig inst`: `q` set blocks, `q` twin blocks, and `U`
element blocks. -/
abbrev PackBlockIdx (U q : ℕ) : Type :=
  Fin q ⊕ Fin q ⊕ Fin U

/-- Ambient dimension of `packBlockConfig inst`. -/
def packDim {U q : ℕ} (inst : SetPackingInst U q) : ℕ :=
  Fintype.card (PackCoord inst)

/-- Length of `packBlockConfig inst`. -/
def packLen (U q : ℕ) : ℕ :=
  Fintype.card (PackBlockIdx U q)

/-- Coordinate equivalence for `packBlockConfig`. -/
noncomputable def packCoordEquiv {U q : ℕ} (inst : SetPackingInst U q) :
    PackCoord inst ≃ Fin (packDim inst) :=
  Fintype.equivFin (PackCoord inst)

/-- Block equivalence for `packBlockConfig`. -/
noncomputable def packBlockEquiv (U q : ℕ) :
    PackBlockIdx U q ≃ Fin (packLen U q) :=
  Fintype.equivFin (PackBlockIdx U q)

/-- Incidence vector in `𝔽₂^{packDim inst}` for selecting set `j : Fin q`. -/
noncomputable def packSetVec {U q : ℕ} (inst : SetPackingInst U q) (j : Fin q) :
    F2Vec (packDim inst) :=
  fun r => match (packCoordEquiv inst).symm r with
    | Sum.inl j' => if j' = j then 1 else 0
    | Sum.inr ⟨p, _⟩ => if p.2 = j then 1 else 0

/-- Evaluation of `packSetVec` at `Sum.inl`. -/
@[simp] theorem packSetVec_inl {U q : ℕ} (inst : SetPackingInst U q) (j j' : Fin q) :
    packSetVec inst j (packCoordEquiv inst (Sum.inl j')) = if j' = j then 1 else 0 := by
  simp [packSetVec]

/-- Evaluation of `packSetVec` at `Sum.inr`. -/
@[simp] theorem packSetVec_inr {U q : ℕ} (inst : SetPackingInst U q) (j : Fin q)
    (p : Fin U × Fin q) (hp : p.1 ∈ inst.sets p.2) :
    packSetVec inst j (packCoordEquiv inst (Sum.inr ⟨p, hp⟩)) = if p.2 = j then 1 else 0 := by
  simp [packSetVec]

/-- `packSetVec inst j` is always nonzero. -/
theorem packSetVec_ne_zero {U q : ℕ} (inst : SetPackingInst U q) (j : Fin q) :
    packSetVec inst j ≠ 0 := by
  intro h0
  have h1 := congrFun h0 (packCoordEquiv inst (Sum.inl j))
  simp at h1

/-- Element block vector for element `u ∈ Fin U` matched with set `j` (`u ∈ sets j`). -/
noncomputable def packEltVec {U q : ℕ} (inst : SetPackingInst U q) (u : Fin U) (j : Fin q)
    (huj : u ∈ inst.sets j) : F2Vec (packDim inst) :=
  f2Unit (packCoordEquiv inst (Sum.inr ⟨(u, j), huj⟩))

/-- Block of element `u`: `{0} ∪ {packEltVec inst u j _ | u ∈ inst.sets j}` (cardinality
`deg(u) + 1`). -/
noncomputable def packEltBlock {U q : ℕ} (inst : SetPackingInst U q) (u : Fin U) :
    Finset (F2Vec (packDim inst)) :=
  insert 0 ((Finset.univ : Finset {j : Fin q // u ∈ inst.sets j}).image fun j =>
    packEltVec inst u j.1 j.2)

/-- Binary block configuration representing `PACK(inst)` (`Theorem 3.8`). -/
noncomputable def packBlockConfig {U q : ℕ} (inst : SetPackingInst U q) :
    BlockConfig (packDim inst) (packLen U q) where
  blocks idx := match (packBlockEquiv U q).symm idx with
    | Sum.inl j => {0, packSetVec inst j}
    | Sum.inr (Sum.inl j) => {0, f2Unit (packCoordEquiv inst (Sum.inl j))}
    | Sum.inr (Sum.inr u) => packEltBlock inst u
  nonempty idx := by
    rcases (packBlockEquiv U q).symm idx with j | (j | u) <;> simp [packEltBlock]

/-- Injectivity of standard basis vectors `f2Unit` in `𝔽₂^d`. -/
private theorem f2Unit_injective {d : ℕ} : Function.Injective (f2Unit (d := d)) := by
  intro i j h
  have hc := congrFun h i
  by_contra hne
  simp [f2Unit, hne] at hc

/-- Injectivity of `packEltVec` in the set index `j` for fixed element `u`. -/
private theorem packEltVec_inj {U q : ℕ} (inst : SetPackingInst U q) (u : Fin U)
    {j₁ j₂ : Fin q} {h1 : u ∈ inst.sets j₁} {h2 : u ∈ inst.sets j₂}
    (heq : packEltVec inst u j₁ h1 = packEltVec inst u j₂ h2) : j₁ = j₂ := by
  have hc := congrFun heq (packCoordEquiv inst (Sum.inr ⟨(u, j₁), h1⟩))
  by_contra hne
  simp [packEltVec, f2Unit, Ne.symm hne] at hc

/-- **Theorem 3.8 (`PACK` affine isomorphism):** `packPolytope inst` is affinely isomorphic
(`AffIso`) to `ctpFin (packBlockConfig inst)`. -/
theorem thm_3_8_pack_affIso_ctpFin {U q : ℕ} (inst : SetPackingInst U q) :
    AffIso (packPolytope inst) (ctpFin (packBlockConfig inst)) := by
  let B := packBlockConfig inst
  let eB := packBlockEquiv U q
  let eC := packCoordEquiv inst
  let inc (u : Fin U) : Finset (Fin q) := Finset.univ.filter fun j => u ∈ inst.sets j
  let fLin : (Fin q → ℚ) →ₗ[ℚ] BVec B := {
    toFun := fun x c => match eB.symm c.1 with
      | Sum.inl j => if c.2.1 = 0 then -x j else x j
      | Sum.inr (Sum.inl j) => if c.2.1 = 0 then -x j else x j
      | Sum.inr (Sum.inr u) =>
          if c.2.1 = 0 then -(∑ j ∈ inc u, x j)
          else ∑ j ∈ inc u, if h : u ∈ inst.sets j then
            (if c.2.1 = packEltVec inst u j h then x j else 0) else 0
    map_add' := fun x y => by
      ext c; simp only [Pi.add_apply]; rcases eB.symm c.1 with j | (j | u) <;> dsimp
      · split_ifs <;> ring
      · split_ifs <;> ring
      · split_ifs with h0
        · rw [Finset.sum_add_distrib]; ring
        · simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    map_smul' := fun r x => by
      ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rcases eB.symm c.1 with j | (j | u) <;> dsimp
      · split_ifs <;> ring
      · split_ifs <;> ring
      · split_ifs with h0
        · rw [mul_neg, Finset.mul_sum]
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring }
  let f : (Fin q → ℚ) →ᵃ[ℚ] BVec B := {
    toFun := fun x c => match eB.symm c.1 with
      | Sum.inl j => if c.2.1 = 0 then 1 - x j else x j
      | Sum.inr (Sum.inl j) => if c.2.1 = 0 then 1 - x j else x j
      | Sum.inr (Sum.inr u) =>
          if c.2.1 = 0 then 1 - ∑ j ∈ inc u, x j
          else ∑ j ∈ inc u, if h : u ∈ inst.sets j then
            (if c.2.1 = packEltVec inst u j h then x j else 0) else 0
    linear := fLin
    map_vadd' := fun v x => by
      ext c; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, fLin]
      rcases eB.symm c.1 with j | (j | u) <;> dsimp
      · split_ifs <;> ring
      · split_ifs <;> ring
      · split_ifs with h0
        · rw [Finset.sum_add_distrib]; ring
        · simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring }
  let gLin : BVec B →ₗ[ℚ] (Fin q → ℚ) := {
    toFun := fun y j => bEval B y (eB (Sum.inl j)) (packSetVec inst j)
    map_add' := fun _ _ => by ext j; by_cases h : packSetVec inst j ∈ B.blocks (eB (Sum.inl j)) <;> simp [bEval, h]
    map_smul' := fun _ _ => by ext j; by_cases h : packSetVec inst j ∈ B.blocks (eB (Sum.inl j)) <;> simp [bEval, h] }
  let packToCT (S : Finset (Fin q)) : Fin (packLen U q) → F2Vec (packDim inst) :=
    fun idx => match eB.symm idx with
      | Sum.inl j => if j ∈ S then packSetVec inst j else 0
      | Sum.inr (Sum.inl j) => if j ∈ S then f2Unit (eC (Sum.inl j)) else 0
      | Sum.inr (Sum.inr u) => match (S.filter fun j => u ∈ inst.sets j).toList with
          | [] => 0
          | j :: _ => if h : u ∈ inst.sets j then packEltVec inst u j h else 0
  have hpack_mem : ∀ {S}, inst.IsPacking S → packToCT S ∈ CT B := fun {S} hS => by
    refine ⟨fun idx => ?_, ?_⟩
    · dsimp [packToCT, B, packBlockConfig]
      rcases eB.symm idx with j | (j | u)
      · by_cases hj : j ∈ S <;> simp [hj]
      · by_cases hj : j ∈ S <;> simp [hj, eC]
      · cases hl : (S.filter fun j => u ∈ inst.sets j).toList with
        | nil => simp [hl, packEltBlock]
        | cons j js =>
            have huj := (Finset.mem_filter.mp (Finset.mem_toList.mp (by rw [hl]; exact List.mem_cons_self))).2
            simp only [hl, huj, ↓reduceDIte, packEltBlock, Finset.mem_insert, Finset.mem_image,
              Finset.mem_univ, true_and]
            exact Or.inr ⟨⟨j, huj⟩, rfl⟩
    · unfold FredeKM24CyclicTransversalCore.IsCyclic
      ext r; simp only [Finset.sum_apply, Pi.zero_apply]
      rw [← eB.sum_comp fun c => packToCT S c r, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hsr_inl : ∀ j : Fin q, packToCT S (eB (Sum.inl j)) r =
          if j ∈ S then packSetVec inst j r else 0 := fun j => by
        dsimp [packToCT]; rw [eB.symm_apply_apply]; dsimp only; by_cases hj : j ∈ S <;> simp [hj]
      have hsr_tinl : ∀ j : Fin q, packToCT S (eB (Sum.inr (Sum.inl j))) r =
          if j ∈ S then f2Unit (eC (Sum.inl j)) r else 0 := fun j => by
        dsimp [packToCT]; rw [eB.symm_apply_apply]; dsimp only; by_cases hj : j ∈ S <;> simp [hj]
      have hsr_elt : ∀ u : Fin U, packToCT S (eB (Sum.inr (Sum.inr u))) r =
          match (S.filter fun j => u ∈ inst.sets j).toList with
          | [] => 0 | j :: _ => if h : u ∈ inst.sets j then packEltVec inst u j h r else 0 := fun u => by
        dsimp [packToCT]; rw [eB.symm_apply_apply]; dsimp only
        rcases (S.filter fun j => u ∈ inst.sets j).toList with _ | ⟨j, _⟩
        · rfl
        · by_cases h : u ∈ inst.sets j <;> simp [h]
      simp_rw [hsr_inl, hsr_tinl, hsr_elt]
      obtain ⟨c, rfl⟩ := eC.surjective r
      rcases c with j0 | ⟨⟨u0, j0⟩, huj0⟩
      · have h1 : (∑ j : Fin q, (if j ∈ S then packSetVec inst j (eC (Sum.inl j0)) else 0)) =
            if j0 ∈ S then 1 else 0 := by
          rw [Finset.sum_eq_single j0]
          · by_cases hj : j0 ∈ S <;> simp [hj, packSetVec, eC]
          · intro j _ hne; by_cases hj : j ∈ S <;> simp [hj, packSetVec, eC, Ne.symm hne]
          · exact fun h => absurd (Finset.mem_univ j0) h
        have h2 : (∑ j : Fin q, (if j ∈ S then f2Unit (eC (Sum.inl j)) (eC (Sum.inl j0)) else 0)) =
            if j0 ∈ S then 1 else 0 := by
          rw [Finset.sum_eq_single j0]
          · by_cases hj : j0 ∈ S <;> simp [hj, f2Unit]
          · intro j _ hne; by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte, f2Unit]
              exact Pi.single_eq_of_ne (Ne.symm (eC.injective.ne (Sum.inl_injective.ne hne))) 1
            · simp [hj]
          · exact fun h => absurd (Finset.mem_univ j0) h
        have h3 : (∑ u : Fin U, (match (S.filter fun j => u ∈ inst.sets j).toList with
            | [] => 0 | j :: _ => if h : u ∈ inst.sets j then
                packEltVec inst u j h (eC (Sum.inl j0)) else 0)) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            cases (S.filter fun j => u ∈ inst.sets j).toList with
            | nil => rfl
            | cons j _ =>
                dsimp; split_ifs with huj
                · exact Pi.single_eq_of_ne (eC.injective.ne Sum.inl_ne_inr) 1
                · rfl
        rw [h1, h2, h3, add_zero]; by_cases hj : j0 ∈ S <;> simp [hj]; decide
      · have h1 : (∑ j : Fin q, (if j ∈ S then packSetVec inst j (eC (Sum.inr ⟨(u0, j0), huj0⟩)) else 0)) =
            if j0 ∈ S then 1 else 0 := by
          rw [Finset.sum_eq_single j0]
          · by_cases hj : j0 ∈ S <;> simp [hj, packSetVec, eC]
          · intro j _ hne; by_cases hj : j ∈ S <;> simp [hj, packSetVec, eC, Ne.symm hne]
          · exact fun h => absurd (Finset.mem_univ j0) h
        have h2 : (∑ j : Fin q, (if j ∈ S then f2Unit (eC (Sum.inl j))
              (eC (Sum.inr ⟨(u0, j0), huj0⟩)) else 0)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            by_cases hj : j ∈ S
            · simp only [hj, ↓reduceIte, f2Unit]
              exact Pi.single_eq_of_ne (eC.injective.ne Sum.inr_ne_inl) 1
            · simp [hj]
        have h3 : (∑ u : Fin U, (match (S.filter fun j => u ∈ inst.sets j).toList with
            | [] => 0 | j :: _ => if h : u ∈ inst.sets j then
                packEltVec inst u j h (eC (Sum.inr ⟨(u0, j0), huj0⟩)) else 0)) =
            if j0 ∈ S then 1 else 0 := by
          rw [Finset.sum_eq_single u0]
          · cases hl : (S.filter fun j => u0 ∈ inst.sets j).toList with
            | nil =>
                have hnot : j0 ∉ S := fun hj => by
                  have hp : j0 ∈ S.filter (fun j => u0 ∈ inst.sets j) := Finset.mem_filter.mpr ⟨hj, huj0⟩
                  have hm := Finset.mem_toList.mpr hp; rw [hl] at hm; simp at hm
                simp [hnot]
            | cons j _ =>
                have hm := Finset.mem_filter.mp (Finset.mem_toList.mp (by rw [hl]; exact List.mem_cons_self))
                dsimp; simp only [hm.2, ↓reduceDIte, packEltVec, f2Unit, eC]
                by_cases hjS : j0 ∈ S
                · have hj_eq := Finset.card_le_one.mp (hS u0) j (Finset.mem_filter.mpr hm)
                    j0 (Finset.mem_filter.mpr ⟨hjS, huj0⟩)
                  subst hj_eq; simp [hjS]
                · have hne : j0 ≠ j := fun h => hjS (h ▸ hm.1)
                  simp only [hjS, ↓reduceIte]
                  exact Pi.single_eq_of_ne
                    (fun h => hne (congrArg (fun x => x.1.2) (Sum.inr.inj (eC.injective h)))) 1
          · intro u _ hne
            cases (S.filter fun j => u ∈ inst.sets j).toList with
            | nil => rfl
            | cons j _ =>
                dsimp; split_ifs with huj
                · exact Pi.single_eq_of_ne
                    (fun h => hne (congrArg (fun x => x.1.1) (Sum.inr.inj (eC.injective h))).symm) 1
                · rfl
          · exact fun h => absurd (Finset.mem_univ u0) h
        rw [h1, h2, h3, zero_add]; by_cases hj : j0 ∈ S <;> simp [hj]; decide
  have hf_eq : ∀ {S}, inst.IsPacking S → f (indVec S) = incidenceVec B (packToCT S) := fun {S} hS => by
    ext ⟨idx, ⟨ω, hω⟩⟩; simp only [f, AffineMap.coe_mk, incidenceVec]
    rcases hdec : eB.symm idx with j | (j | u)
    · have hω' : ω = 0 ∨ ω = packSetVec inst j := by simpa [B, packBlockConfig, eB, hdec] using hω
      have hne := packSetVec_ne_zero inst j
      rcases hω' with rfl | rfl <;> by_cases hjS : j ∈ S <;>
        simp [packToCT, eB, hdec, indVec, hjS, hne, hne.symm]
    · have hω' : ω = 0 ∨ ω = f2Unit (eC (Sum.inl j)) := by simpa [B, packBlockConfig, eB, hdec] using hω
      have hne : f2Unit (eC (Sum.inl j)) ≠ 0 :=
        fun h0 => absurd (congrFun h0 (eC (Sum.inl j))) (by simp [f2Unit])
      rcases hω' with rfl | rfl <;> by_cases hjS : j ∈ S <;>
        simp [packToCT, eB, hdec, indVec, hjS, hne, hne.symm]
    · have hω' : ω = 0 ∨ ∃ j', ∃ huj' : u ∈ inst.sets j', ω = packEltVec inst u j' huj' := by
        simpa [B, packBlockConfig, packEltBlock, eB, hdec, Finset.mem_image,
          Finset.mem_univ, true_and, Subtype.exists, eq_comm] using hω
      by_cases hzero : (S.filter fun j => u ∈ inst.sets j) = ∅
      · have hsum0 : (∑ j ∈ inc u, indVec S j) = 0 := Finset.sum_eq_zero fun j hj => by
          have hjS : j ∉ S := fun h => by
            have hp : j ∈ S.filter (fun j => u ∈ inst.sets j) := Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hj).2⟩
            rw [hzero] at hp; simp at hp
          simp [indVec, hjS]
        have hl0 : (S.filter fun j => u ∈ inst.sets j).toList = [] := by simp [hzero]
        rcases hω' with rfl | ⟨j', huj', rfl⟩
        · simp [packToCT, eB, hdec, hl0, hsum0]
        · have hpe : packEltVec inst u j' huj' ≠ 0 := fun h0 =>
            absurd (congrFun h0 (eC (Sum.inr ⟨(u, j'), huj'⟩))) (by simp [packEltVec, f2Unit, eC])
          have hsum_j : (∑ j ∈ inc u, if h : u ∈ inst.sets j then
              (if packEltVec inst u j' huj' = packEltVec inst u j h then indVec S j else 0) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              split_ifs with huj heq
              · have := packEltVec_inj inst u heq; subst this
                have hj'not : j' ∉ S := fun h => by
                  have hp : j' ∈ S.filter (fun j => u ∈ inst.sets j) := Finset.mem_filter.mpr ⟨h, huj'⟩
                  rw [hzero] at hp; simp at hp
                simp [indVec, hj'not]
              · rfl
              · rfl
          simp [packToCT, eB, hdec, hl0, hpe, hpe.symm, hsum_j]
      · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
        have hm0 := Finset.mem_filter.mp hj0
        have hsing : S.filter (fun j => u ∈ inst.sets j) = {j0} := Finset.ext fun j =>
          ⟨fun hj => Finset.mem_singleton.mpr (Finset.card_le_one.mp (hS u) j hj j0 hj0),
           fun hj => (Finset.mem_singleton.mp hj) ▸ hj0⟩
        have hl1 : (S.filter fun j => u ∈ inst.sets j).toList = [j0] := by simp [hsing]
        have hsum1 : (∑ j ∈ inc u, indVec S j) = 1 := by
          rw [Finset.sum_eq_single j0]
          · simp [indVec, hm0.1]
          · intro j hj hne
            have hjS : j ∉ S := fun h => by
              have hp : j ∈ S.filter (fun j => u ∈ inst.sets j) :=
                Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hj).2⟩
              rw [hsing, Finset.mem_singleton] at hp; exact hne hp
            simp [indVec, hjS]
          · exact fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0.2⟩ : j0 ∈ inc u) h
        have hpe0 : packEltVec inst u j0 hm0.2 ≠ 0 := fun h0 =>
          absurd (congrFun h0 (eC (Sum.inr ⟨(u, j0), hm0.2⟩))) (by simp [packEltVec, f2Unit, eC])
        rcases hω' with rfl | ⟨j', huj', rfl⟩
        · simp [packToCT, eB, hdec, hl1, hm0.2, hsum1, hpe0]
        · have hpe' : packEltVec inst u j' huj' ≠ 0 := fun h0 =>
            absurd (congrFun h0 (eC (Sum.inr ⟨(u, j'), huj'⟩))) (by simp [packEltVec, f2Unit, eC])
          have hsum_j : (∑ j ∈ inc u, if h : u ∈ inst.sets j then
              (if packEltVec inst u j' huj' = packEltVec inst u j h then indVec S j else 0) else 0) = indVec S j' := by
            rw [Finset.sum_eq_single j']
            · simp [huj']
            · intro j _ hne; split_ifs with huj heq
              · exact absurd (packEltVec_inj inst u heq) hne.symm
              · rfl
              · rfl
            · exact fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huj'⟩ : j' ∈ inc u) h
          simp only [packToCT, eB, hdec, hl1, hm0.2, ↓reduceDIte, hsum_j]
          by_cases hj'j0 : j' = j0
          · subst hj'j0; simp [indVec, hm0.1, hpe0]
          · have hj'not : j' ∉ S := fun h => by
              have hp : j' ∈ S.filter (fun j => u ∈ inst.sets j) := Finset.mem_filter.mpr ⟨h, huj'⟩
              rw [hsing, Finset.mem_singleton] at hp; exact hj'j0 hp
            have hne_vec : packEltVec inst u j0 hm0.2 ≠ packEltVec inst u j' huj' :=
              fun heq => hj'j0 (packEltVec_inj inst u heq).symm
            simp [indVec, hj'not, hne_vec, hpe']
  have hg_eq : ∀ {S}, gLin (incidenceVec B (packToCT S)) = indVec S := fun {S} => by
    ext j
    have hmem : packSetVec inst j ∈ B.blocks (eB (Sum.inl j)) := by simp [B, packBlockConfig, eB]
    simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, bEval_mem B _ _ hmem, incidenceVec,
      packToCT, eB, Equiv.symm_apply_apply, indVec]
    by_cases hjS : j ∈ S
    · simp [hjS]
    · simp [hjS, (packSetVec_ne_zero inst j).symm]
  have hIsoCTP : AffIso (packPolytope inst) (CTP B) := by
    refine affIso_convexHull_of_gens f gLin.toAffineMap ?_ ?_
    · rintro _ ⟨S, hS, rfl⟩
      exact ⟨⟨packToCT S, hpack_mem hS, (hf_eq hS).symm⟩, by rw [hf_eq hS]; exact hg_eq⟩
    · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
      let S : Finset (Fin q) := Finset.univ.filter fun j => ξ (eB (Sum.inl j)) = packSetVec inst j
      have hvar : ∀ j : Fin q, ξ (eB (Sum.inl j)) = if j ∈ S then packSetVec inst j else 0 := fun j => by
        have hm := hξT (eB (Sum.inl j)); dsimp [B, packBlockConfig, eB] at hm; rw [Equiv.symm_apply_apply] at hm
        rcases Finset.mem_insert.mp hm with h0 | hs
        · have hnot : j ∉ S := fun hj => (packSetVec_ne_zero inst j).symm (h0.symm.trans (Finset.mem_filter.mp hj).2)
          simp only [hnot, ↓reduceIte]; exact h0
        · have hs' : ξ (eB (Sum.inl j)) = packSetVec inst j := Finset.mem_singleton.mp hs
          simp [S, hs']
      have htwin : ∀ j : Fin q, ξ (eB (Sum.inr (Sum.inl j))) =
          if j ∈ S then f2Unit (eC (Sum.inl j)) else 0 := fun j => by
        have hm := hξT (eB (Sum.inr (Sum.inl j)))
        dsimp [B, packBlockConfig, eB] at hm; rw [Equiv.symm_apply_apply] at hm
        have hc := congrFun hξC (eC (Sum.inl j)); simp only [Finset.sum_apply, Pi.zero_apply] at hc
        rw [← eB.sum_comp fun c => ξ c (eC (Sum.inl j)), Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
        have h1 : (∑ j' : Fin q, ξ (eB (Sum.inl j')) (eC (Sum.inl j))) = if j ∈ S then 1 else 0 := by
          rw [Finset.sum_eq_single j]
          · rw [hvar j]; by_cases hjS : j ∈ S <;> simp [hjS, packSetVec, eC]
          · intro j' _ hne; rw [hvar j']; by_cases hjS : j' ∈ S <;> simp [hjS, packSetVec, eC, hne.symm]
          · exact fun h => absurd (Finset.mem_univ j) h
        have h2 : (∑ j' : Fin q, ξ (eB (Sum.inr (Sum.inl j'))) (eC (Sum.inl j))) =
            ξ (eB (Sum.inr (Sum.inl j))) (eC (Sum.inl j)) := by
          rw [Finset.sum_eq_single j]
          · intro j' _ hne
            have hm' := hξT (eB (Sum.inr (Sum.inl j')))
            dsimp [B, packBlockConfig, eB] at hm'; rw [Equiv.symm_apply_apply] at hm'
            rcases Finset.mem_insert.mp hm' with h0 | hu
            · rw [h0]; rfl
            · rw [Finset.mem_singleton.mp hu]; dsimp only [f2Unit]
              exact Pi.single_eq_of_ne (Ne.symm (eC.injective.ne (Sum.inl_injective.ne hne))) 1
          · exact fun h => absurd (Finset.mem_univ j) h
        have h3 : (∑ u : Fin U, ξ (eB (Sum.inr (Sum.inr u))) (eC (Sum.inl j))) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hm' := hξT (eB (Sum.inr (Sum.inr u)))
            dsimp [B, packBlockConfig, packEltBlock, eB] at hm'; rw [Equiv.symm_apply_apply] at hm'
            rcases Finset.mem_insert.mp hm' with h0 | himg
            · rw [h0]; rfl
            · rcases Finset.mem_image.mp himg with ⟨p, _, hpeq⟩; rw [← hpeq]
              exact Pi.single_eq_of_ne (eC.injective.ne Sum.inl_ne_inr) 1
        rw [h1, h2, h3, add_zero] at hc
        rcases Finset.mem_insert.mp hm with h0 | hu
        · rw [h0] at hc ⊢; by_cases hjS : j ∈ S <;> simp [hjS] at hc ⊢
        · rw [Finset.mem_singleton.mp hu] at hc ⊢
          by_cases hjS : j ∈ S
          · simp only [hjS, ↓reduceIte]; rfl
          · exfalso; simp [hjS, f2Unit, eC] at hc
      have hcoord : ∀ u j, (huj : u ∈ inst.sets j) →
          ((if j ∈ S then (1 : ZMod 2) else 0) +
            ξ (eB (Sum.inr (Sum.inr u))) (eC (Sum.inr ⟨(u, j), huj⟩))) = 0 := fun u j huj => by
        have hc := congrFun hξC (eC (Sum.inr ⟨(u, j), huj⟩))
        simp only [Finset.sum_apply, Pi.zero_apply] at hc
        rw [← eB.sum_comp fun c => ξ c _, Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
        have h1 : (∑ j' : Fin q, ξ (eB (Sum.inl j')) (eC (Sum.inr ⟨(u, j), huj⟩))) = if j ∈ S then 1 else 0 := by
          rw [Finset.sum_eq_single j]
          · rw [hvar j]; by_cases hjS : j ∈ S <;> simp [hjS, packSetVec, eC]
          · intro j' _ hne; rw [hvar j']; by_cases hjS : j' ∈ S <;> simp [hjS, packSetVec, eC, hne.symm]
          · exact fun h => absurd (Finset.mem_univ j) h
        have h2 : (∑ j' : Fin q, ξ (eB (Sum.inr (Sum.inl j'))) (eC (Sum.inr ⟨(u, j), huj⟩))) = 0 :=
          Finset.sum_eq_zero fun j' _ => by
            rw [htwin j']; by_cases hjS : j' ∈ S
            · simp only [hjS, ↓reduceIte, f2Unit]
              exact Pi.single_eq_of_ne (eC.injective.ne Sum.inr_ne_inl) 1
            · simp [hjS]
        have h3 : (∑ u' : Fin U, ξ (eB (Sum.inr (Sum.inr u'))) (eC (Sum.inr ⟨(u, j), huj⟩))) =
            ξ (eB (Sum.inr (Sum.inr u))) (eC (Sum.inr ⟨(u, j), huj⟩)) := by
          rw [Finset.sum_eq_single u]
          · intro u' _ hne
            have hm' := hξT (eB (Sum.inr (Sum.inr u')))
            dsimp [B, packBlockConfig, packEltBlock, eB] at hm'; rw [Equiv.symm_apply_apply] at hm'
            rcases Finset.mem_insert.mp hm' with h0 | himg
            · rw [h0]; rfl
            · rcases Finset.mem_image.mp himg with ⟨p, _, hpeq⟩; rw [← hpeq]
              exact Pi.single_eq_of_ne
                (fun h => hne (congrArg (fun x => x.1.1) (Sum.inr.inj (eC.injective h))).symm) 1
          · exact fun h => absurd (Finset.mem_univ u) h
        simpa [h1, h2, h3, add_zero] using hc
      have hS_pack : inst.IsPacking S := fun u => by
        have hm := hξT (eB (Sum.inr (Sum.inr u)))
        dsimp [B, packBlockConfig, packEltBlock, eB] at hm; rw [Equiv.symm_apply_apply] at hm
        rcases Finset.mem_insert.mp hm with h0 | himg
        · have hnone : S.filter (fun j => u ∈ inst.sets j) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
              have hco := hcoord u j (Finset.mem_filter.mp hj).2
              rw [h0] at hco; simp [(Finset.mem_filter.mp hj).1] at hco
          simp [hnone]
        · rcases Finset.mem_image.mp himg with ⟨p, _, hpeq⟩
          refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
          have hstep : ∀ j, j ∈ S.filter (fun j => u ∈ inst.sets j) → j = p.1 := fun j hj => by
            have hc := hcoord u j (Finset.mem_filter.mp hj).2; rw [← hpeq] at hc
            by_contra hne; have hne' : (p.1 : Fin q) ≠ j := fun h => hne h.symm
            simp [(Finset.mem_filter.mp hj).1, packEltVec, f2Unit, eC, hne'] at hc
          exact (hstep j1 hj1).trans (hstep j2 hj2).symm
      have hxi_eq : ξ = packToCT S := by
        funext idx; obtain ⟨s, rfl⟩ := eB.surjective idx
        rcases s with j | (j | u)
        · simp [packToCT, eB, hvar j]
        · simp [packToCT, eB, htwin j]
        · dsimp [packToCT]; rw [eB.symm_apply_apply]; dsimp
          have hm := hξT (eB (Sum.inr (Sum.inr u)))
          dsimp [B, packBlockConfig, packEltBlock, eB] at hm; rw [Equiv.symm_apply_apply] at hm
          by_cases hzero : (S.filter fun j => u ∈ inst.sets j) = ∅
          · rw [show (S.filter fun j => u ∈ inst.sets j).toList = [] by simp [hzero]]
            rcases Finset.mem_insert.mp hm with h0 | himg
            · rw [h0]
            · rcases Finset.mem_image.mp himg with ⟨p, _, hpeq⟩
              have hco := hcoord u p.1 p.2
              have hpnot : p.1 ∉ S := fun h => by
                have hp : p.1 ∈ S.filter (fun j => u ∈ inst.sets j) := Finset.mem_filter.mpr ⟨h, p.2⟩
                rw [hzero] at hp; simp at hp
              rw [← hpeq] at hco; simp [hpnot, packEltVec, f2Unit, eC] at hco
          · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hzero
            have hsing : S.filter (fun j => u ∈ inst.sets j) = {j0} := Finset.ext fun j =>
              ⟨fun hj => Finset.mem_singleton.mpr (Finset.card_le_one.mp (hS_pack u) j hj j0 hj0),
               fun hj => (Finset.mem_singleton.mp hj) ▸ hj0⟩
            have hm0 := Finset.mem_filter.mp hj0
            rw [show (S.filter fun j => u ∈ inst.sets j).toList = [j0] by simp [hsing]]
            dsimp; simp only [hm0.2, ↓reduceDIte]
            rcases Finset.mem_insert.mp hm with h0 | himg
            · exfalso; have hco := hcoord u j0 hm0.2; rw [h0] at hco; simp [hm0.1] at hco
            · rcases Finset.mem_image.mp himg with ⟨p, _, hpeq⟩
              have hco := hcoord u j0 hm0.2; rw [← hpeq] at hco
              by_cases hpj : p.1 = j0
              · subst hpj; rw [← hpeq]
              · simp [hm0.1, packEltVec, f2Unit, eC, hpj] at hco
      refine ⟨⟨S, hS_pack, by rw [hxi_eq, LinearMap.coe_toAffineMap, hg_eq]⟩, ?_⟩
      change f (gLin (incidenceVec B ξ)) = incidenceVec B ξ; rw [hxi_eq, hg_eq, hf_eq hS_pack]
  exact hIsoCTP.trans (ctp_affIso_ctpFin B)

/-- Canonical ordered list of undirected edges `(u, v)` (`u < v`) of `G : FinGraph`. -/
def graphEdges (G : FinGraph) : List (Fin G.n × Fin G.n) :=
  (List.finRange G.n).flatMap fun u =>
    (List.finRange G.n).filterMap fun v =>
      if u < v ∧ G.hasEdge u.val v.val = true then some (u, v) else none

/-- Endpoint membership characterization for `graphEdges G`. -/
theorem mem_graphEdges_iff (G : FinGraph) (p : Fin G.n × Fin G.n) :
    p ∈ graphEdges G ↔ p.1 < p.2 ∧ G.hasEdge p.1.val p.2.val = true := by
  simp only [graphEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨u, v, huv, rfl⟩; exact huv
  · intro hp; exact ⟨p.1, p.2, hp, rfl⟩

/-- Every pair in `graphEdges G` has `p.1 ≠ p.2`. -/
theorem graphEdges_ne {G : FinGraph} {p : Fin G.n × Fin G.n} (hp : p ∈ graphEdges G) :
    p.1 ≠ p.2 :=
  ne_of_lt ((mem_graphEdges_iff G p).mp hp).1

/-- Stable-set (`STAB(G)`) polytope of `G : FinGraph` (`indSetVerts G` from `PY84`). -/
def stabPolytope (G : FinGraph) : Set (Fin G.n → ℚ) :=
  convexHull ℚ (indSetVerts G)

/-- Set-packing instance representing `STAB(G)`: universe = `Fin (graphEdges G).length`, sets =
edges incident to vertex `v`. -/
def stabPackingInst (G : FinGraph) : SetPackingInst (graphEdges G).length G.n where
  sets v := let edges := graphEdges G
    Finset.univ.filter fun e => edges[e].1 = v ∨ edges[e].2 = v

/-- Equivalence between `G.isIndSet S` and `(stabPackingInst G).IsPacking S`. -/
theorem isIndSet_iff_stabPacking (G : FinGraph) (S : Finset (Fin G.n)) :
    G.isIndSet S ↔ (stabPackingInst G).IsPacking S := by
  let edges := graphEdges G
  constructor
  · intro hInd e
    rw [Finset.card_le_one]
    intro u hu v hv
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have he := (mem_graphEdges_iff G edges[e]).mp (List.getElem_mem e.isLt)
    have hadj : G.hasEdge edges[e].1.val edges[e].2.val = true := he.2
    have hu2 : edges[e].1 = u ∨ edges[e].2 = u := (Finset.mem_filter.mp hu'.2).2
    have hv2 : edges[e].1 = v ∨ edges[e].2 = v := (Finset.mem_filter.mp hv'.2).2
    rcases hu2 with rfl | rfl <;> rcases hv2 with hv1 | hv2
    · exact hv1
    · exact Bool.noConfusion ((hv2 ▸ hadj).symm.trans (hInd _ hu'.1 _ hv'.1))
    · exact Bool.noConfusion ((hv1 ▸ hadj).symm.trans (hInd _ hv'.1 _ hu'.1))
    · exact hv2
  · intro hPack u hu v hv
    by_contra huv
    have huv' : G.hasEdge u.val v.val = true := Bool.eq_true_of_not_eq_false huv
    have hne : u ≠ v := fun heq => by subst heq; simp [FinGraph.hasEdge_self] at huv'
    have hkill : ∀ (a b : Fin G.n), a < b → G.hasEdge a.val b.val = true → a ∈ S → b ∈ S → False :=
        fun a b hlt he ha hb => by
      rcases List.mem_iff_getElem.mp ((mem_graphEdges_iff G (a, b)).mpr ⟨hlt, he⟩) with ⟨e, he', heq⟩
      have haM : a ∈ S.filter fun w => ⟨e, he'⟩ ∈ (stabPackingInst G).sets w :=
        Finset.mem_filter.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (congrArg Prod.fst heq)⟩⟩
      have hbM : b ∈ S.filter fun w => ⟨e, he'⟩ ∈ (stabPackingInst G).sets w :=
        Finset.mem_filter.mpr ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (congrArg Prod.snd heq)⟩⟩
      exact ne_of_lt hlt (Finset.card_le_one.mp (hPack ⟨e, he'⟩) a haM b hbM)
    exact (lt_or_gt_of_ne hne).elim (fun hlt => hkill u v hlt huv' hu hv)
      (fun hgt => hkill v u hgt ((G.hasEdge_symm u.val v.val).symm.trans huv') hv hu)

/-- **Theorem 3.8 (`STAB(G)` affine isomorphism):** `stabPolytope G` is affinely isomorphic
to `ctpFin (packBlockConfig (stabPackingInst G))` with every block of size at most `3`. -/
theorem thm_3_8_stab_affIso_ctpFin (G : FinGraph) :
    AffIso (stabPolytope G) (ctpFin (packBlockConfig (stabPackingInst G))) ∧
      ∀ idx, ((packBlockConfig (stabPackingInst G)).blocks idx).card ≤ 3 := by
  have hpeq : stabPolytope G = packPolytope (stabPackingInst G) := by
    unfold stabPolytope packPolytope indSetVerts; congr 1; ext x; simp [isIndSet_iff_stabPacking]
  refine ⟨hpeq ▸ thm_3_8_pack_affIso_ctpFin (stabPackingInst G), fun idx => ?_⟩
  dsimp [packBlockConfig]; rcases (packBlockEquiv (graphEdges G).length G.n).symm idx with j | (j | e)
  · exact le_trans Finset.card_le_two (by decide)
  · exact le_trans Finset.card_le_two (by decide)
  · unfold packEltBlock
    have hle1 := Finset.card_insert_le (0 : F2Vec (packDim (stabPackingInst G)))
      ((Finset.univ : Finset {j : Fin G.n // e ∈ (stabPackingInst G).sets j}).image
        fun j => packEltVec (stabPackingInst G) e j.1 j.2)
    have hle2 : ((Finset.univ : Finset {j : Fin G.n // e ∈ (stabPackingInst G).sets j}).image
        fun j => packEltVec (stabPackingInst G) e j.1 j.2).card ≤
        (Finset.univ.filter fun v : Fin G.n => e ∈ (stabPackingInst G).sets v).card := by
      have hc := Finset.card_image_le (s := (Finset.univ : Finset {j : Fin G.n // e ∈ (stabPackingInst G).sets j}))
        (f := fun j => packEltVec (stabPackingInst G) e j.1 j.2)
      rwa [Finset.card_univ, Fintype.card_subtype] at hc
    let edges := graphEdges G
    have hle3 : (Finset.univ.filter fun v : Fin G.n => e ∈ (stabPackingInst G).sets v).card ≤ 2 := by
      refine le_trans (Finset.card_le_card (t := {edges[e].1, edges[e].2}) fun v hv => ?_) Finset.card_le_two
      simp only [stabPackingInst, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).mpr <| hv.elim
        (fun h1 => Or.inl (by change edges[e].1 = v at h1; exact h1.symm))
        (fun h2 => Or.inr (by change edges[e].2 = v at h2; exact h2.symm))
    exact Nat.le_trans hle1 (Nat.add_le_add_right (Nat.le_trans hle2 hle3) 1)

/-- Predicate asserting edge subset `M ⊆ Fin (graphEdges G).length` is a matching of `G`. -/
def IsMatching (G : FinGraph) (M : Finset (Fin (graphEdges G).length)) : Prop :=
  let edges := graphEdges G
  ∀ v : Fin G.n, (M.filter fun e => edges[e].1 = v ∨ edges[e].2 = v).card ≤ 1

/-- Predicate asserting edge subset `M` is a perfect matching of `G`. -/
def IsPerfectMatching (G : FinGraph) (M : Finset (Fin (graphEdges G).length)) : Prop :=
  let edges := graphEdges G
  ∀ v : Fin G.n, (M.filter fun e => edges[e].1 = v ∨ edges[e].2 = v).card = 1

/-- Matching polytope `M(G) ⊆ ℚ^E`. -/
def matchingPolytope (G : FinGraph) : Set (Fin (graphEdges G).length → ℚ) :=
  convexHull ℚ {x | ∃ M, IsMatching G M ∧ x = indVec M}

/-- Perfect matching polytope `PM(G) ⊆ ℚ^E`. -/
def perfMatchingPolytope (G : FinGraph) : Set (Fin (graphEdges G).length → ℚ) :=
  convexHull ℚ {x | ∃ M, IsPerfectMatching G M ∧ x = indVec M}

/-- Set-packing instance representing `M(G)`: universe = vertices `Fin G.n`, sets =
edge endpoint pairs `{u, v}` (`Theorem 3.9`). -/
def matchPackingInst (G : FinGraph) : SetPackingInst G.n (graphEdges G).length where
  sets e := let edges := graphEdges G; {edges[e].1, edges[e].2}

/-- Equivalence between `IsMatching G M` and `(matchPackingInst G).IsPacking M`. -/
theorem isMatching_iff_matchPacking (G : FinGraph)
    (M : Finset (Fin (graphEdges G).length)) :
    IsMatching G M ↔ (matchPackingInst G).IsPacking M := by
  let edges := graphEdges G
  refine forall_congr' fun v => ?_
  have heqv : (M.filter fun e => edges[e].1 = v ∨ edges[e].2 = v) =
      (M.filter fun e => v ∈ (matchPackingInst G).sets e) := by
    ext e; simp [matchPackingInst, edges, eq_comm]
  rw [heqv]

/-- **Theorem 3.9 (`M(G)` affine isomorphism):** `matchingPolytope G` is affinely isomorphic to
`ctpFin (packBlockConfig (matchPackingInst G))` with block sizes bounded by `max 2 (Δ(G) + 1)`. -/
theorem thm_3_9_matching_affIso_ctpFin (G : FinGraph) :
    AffIso (matchingPolytope G) (ctpFin (packBlockConfig (matchPackingInst G))) := by
  have hpeq : matchingPolytope G = packPolytope (matchPackingInst G) := by
    unfold matchingPolytope packPolytope
    congr 1; ext x; simp [isMatching_iff_matchPacking]
  exact hpeq ▸ thm_3_8_pack_affIso_ctpFin (matchPackingInst G)

/-- Vertex-incidence block configuration `B_PM(G)` for graphs without isolated vertices
(`Corollary 3.10`): vertex `v` has block `{e_e | v ∈ e}`. -/
def perfMatchBlockConfig (G : FinGraph)
    (hnoIso : ∀ v : Fin G.n, ∃ w : Fin G.n, G.hasEdge v.val w.val = true) :
    BlockConfig (graphEdges G).length G.n where
  blocks v := let edges := graphEdges G
    (Finset.univ.filter fun e : Fin (graphEdges G).length =>
      edges[e].1 = v ∨ edges[e].2 = v).image f2Unit
  nonempty v := by
    let edges := graphEdges G
    obtain ⟨w, hvw⟩ := hnoIso v
    have hne : v ≠ w := fun heq => by subst heq; simp [FinGraph.hasEdge_self] at hvw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases List.mem_iff_getElem.mp ((mem_graphEdges_iff G (v, w)).mpr ⟨hlt, hvw⟩) with ⟨e, he, heq⟩
      exact ⟨f2Unit ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl (by simp [heq])⟩)⟩
    · have hvw' : G.hasEdge w.val v.val = true := (G.hasEdge_symm v.val w.val).symm.trans hvw
      rcases List.mem_iff_getElem.mp ((mem_graphEdges_iff G (w, v)).mpr ⟨hgt, hvw'⟩) with
        ⟨e, he, heq⟩
      exact ⟨f2Unit ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inr (by simp [heq])⟩)⟩

/-- **Corollary 3.10 (`PM(G)` affine isomorphism):** When `G` has no isolated vertices,
`perfMatchingPolytope G` is affinely isomorphic to `ctpFin (perfMatchBlockConfig G hnoIso)`. -/
theorem cor_3_10_perfMatching_affIso_ctpFin (G : FinGraph)
    (hnoIso : ∀ v : Fin G.n, ∃ w : Fin G.n, G.hasEdge v.val w.val = true) :
    AffIso (perfMatchingPolytope G) (ctpFin (perfMatchBlockConfig G hnoIso)) := by
  let B := perfMatchBlockConfig G hnoIso
  let edges := graphEdges G
  let incEdges (v : Fin G.n) : Finset (Fin (graphEdges G).length) :=
    Finset.univ.filter fun e => edges[e].1 = v ∨ edges[e].2 = v
  let fLin : (Fin (graphEdges G).length → ℚ) →ₗ[ℚ] BVec B := {
    toFun := fun x c => ∑ e ∈ incEdges c.1, if c.2.1 = f2Unit e then x e else 0
    map_add' := fun x y => by
      ext c; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    map_smul' := fun r x => by
      ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring }
  let gLin : BVec B →ₗ[ℚ] (Fin (graphEdges G).length → ℚ) := {
    toFun := fun y e => bEval B y edges[e].1 (f2Unit e)
    map_add' := fun _ _ => by ext e; by_cases h : f2Unit e ∈ B.blocks edges[e.val].1 <;> simp [bEval, h]
    map_smul' := fun _ _ => by ext e; by_cases h : f2Unit e ∈ B.blocks edges[e.val].1 <;> simp [bEval, h] }
  let pmToCT (M : Finset (Fin (graphEdges G).length)) (hM : IsPerfectMatching G M) :
      Fin G.n → F2Vec (graphEdges G).length := fun v =>
    f2Unit (Classical.choose (Finset.card_eq_one.mp (hM v)))
  have hpm_mem : ∀ {M} (hM : IsPerfectMatching G M), pmToCT M hM ∈ CT B := fun {M} hM => by
    have huniq : ∀ v, (Classical.choose (Finset.card_eq_one.mp (hM v))) ∈ M ∧
        (edges[Classical.choose (Finset.card_eq_one.mp (hM v))].1 = v ∨
         edges[Classical.choose (Finset.card_eq_one.mp (hM v))].2 = v) := fun v => by
      have hs := Classical.choose_spec (Finset.card_eq_one.mp (hM v))
      exact Finset.mem_filter.mp (hs.symm ▸ Finset.mem_singleton_self _)
    refine ⟨fun v => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (huniq v).2⟩), ?_⟩
    unfold FredeKM24CyclicTransversalCore.IsCyclic; ext e; simp only [Finset.sum_apply, Pi.zero_apply]
    have he := (mem_graphEdges_iff G edges[e]).mp (List.getElem_mem e.isLt)
    have heval : ∀ v : Fin G.n, pmToCT M hM v e =
        if e ∈ M ∧ (edges[e].1 = v ∨ edges[e].2 = v) then 1 else 0 := fun v => by
      have hs := Classical.choose_spec (Finset.card_eq_one.mp (hM v))
      change M.filter (fun e' => edges[e'].1 = v ∨ edges[e'].2 = v) = _ at hs
      by_cases hc : e ∈ M ∧ (edges[e].1 = v ∨ edges[e].2 = v)
      · have hmem := Finset.mem_singleton.mp (hs ▸ Finset.mem_filter.mpr hc)
        have hpm1 : pmToCT M hM v e = 1 := by simp [pmToCT, ← hmem, f2Unit]
        rw [hpm1]; split_ifs; rfl
      · have hne : Classical.choose (Finset.card_eq_one.mp (hM v)) ≠ e := fun h => hc (h ▸ huniq v)
        simp only [pmToCT, hc, ↓reduceIte, f2Unit, Pi.single_eq_of_ne hne.symm]
    simp_rw [heval]; rw [Finset.sum_eq_add edges[e].1 edges[e].2 (ne_of_lt he.1)]
    · by_cases hm : e ∈ M <;> simp [hm]; decide
    · intro v _ hv
      have hmem : ¬(e ∈ M ∧ (edges[e].1 = v ∨ edges[e].2 = v)) :=
        fun ⟨_, h⟩ => h.elim (fun h1 => hv.1 h1.symm) (fun h2 => hv.2 h2.symm)
      simp only [hmem, ↓reduceIte]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  have hf_eq : ∀ {M} (hM : IsPerfectMatching G M), fLin (indVec M) = incidenceVec B (pmToCT M hM) := fun {M} hM => by
    ext ⟨v, ⟨ω, hω⟩⟩
    have hω' := hω; dsimp [B, perfMatchBlockConfig] at hω'
    rcases Finset.mem_image.mp hω' with ⟨e, hev, rfl⟩
    simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec]
    have hsum : (∑ e' ∈ incEdges v, if f2Unit e = f2Unit e' then indVec M e' else 0) = indVec M e := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [f2Unit_injective.ne_iff.mpr (Ne.symm hne)]
      · intro h
        have hev' : e ∈ incEdges v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hev).2⟩
        exact absurd hev' h
    rw [hsum]
    have hs := Classical.choose_spec (Finset.card_eq_one.mp (hM v))
    change M.filter (fun e' => edges[e'].1 = v ∨ edges[e'].2 = v) = _ at hs
    by_cases hc : e = Classical.choose (Finset.card_eq_one.mp (hM v))
    · have hm := Finset.mem_filter.mp (hs.symm ▸ Finset.mem_singleton.mpr hc)
      simp [pmToCT, ← hc, indVec, hm.1]
    · have heM : e ∉ M := fun h =>
        hc (Finset.mem_singleton.mp (hs ▸ Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hev).2⟩))
      simp [pmToCT, indVec, heM, f2Unit_injective.ne_iff.mpr (Ne.symm hc)]
  have hg_eq : ∀ {M} (hM : IsPerfectMatching G M), gLin (incidenceVec B (pmToCT M hM)) = indVec M := fun {M} hM => by
    ext e
    have hmem : f2Unit e ∈ B.blocks edges[e].1 :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
    simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, bEval_mem B _ _ hmem, incidenceVec, pmToCT, indVec]
    have hs := Classical.choose_spec (Finset.card_eq_one.mp (hM edges[e].1))
    change M.filter (fun e' => edges[e'].1 = edges[e].1 ∨ edges[e'].2 = edges[e].1) = _ at hs
    by_cases hm : e ∈ M
    · have hmem' := Finset.mem_singleton.mp (hs ▸ Finset.mem_filter.mpr ⟨hm, Or.inl rfl⟩)
      simp [hm, ← hmem']
    · have hne : Classical.choose (Finset.card_eq_one.mp (hM edges[e].1)) ≠ e :=
        fun h => hm (h ▸ (Finset.mem_filter.mp (hs.symm ▸ Finset.mem_singleton_self _)).1)
      simp [hm, f2Unit_injective.ne_iff.mpr hne]
  have hIso : AffIso (perfMatchingPolytope G) (CTP B) := by
    refine affIso_convexHull_of_gens fLin.toAffineMap gLin.toAffineMap ?_ ?_
    · rintro _ ⟨M, hM, rfl⟩
      exact ⟨⟨pmToCT M hM, hpm_mem hM, by simpa using (hf_eq hM).symm⟩, by simpa [hf_eq hM] using hg_eq hM⟩
    · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
      let M : Finset (Fin (graphEdges G).length) := Finset.univ.filter fun e => ξ edges[e].1 = f2Unit e
      have heqv_ends : ∀ e, ξ edges[e].2 = f2Unit e ↔ e ∈ M := fun e => by
        have he := (mem_graphEdges_iff G edges[e]).mp (List.getElem_mem e.isLt)
        have hc := congrFun hξC e; simp only [Finset.sum_apply, Pi.zero_apply] at hc
        rw [Finset.sum_eq_add edges[e].1 edges[e].2 (ne_of_lt he.1)] at hc
        · have h1 := hξT edges[e].1; dsimp [B, perfMatchBlockConfig] at h1
          have h2 := hξT edges[e].2; dsimp [B, perfMatchBlockConfig] at h2
          rcases Finset.mem_image.mp h1 with ⟨e1, _, he1⟩
          rcases Finset.mem_image.mp h2 with ⟨e2, _, he2⟩
          change f2Unit e1 = ξ edges[e].1 at he1; change f2Unit e2 = ξ edges[e].2 at he2
          rw [← he1, ← he2] at hc
          by_cases h1 : e1 = e <;> by_cases h2 : e2 = e
          · subst h1; subst h2; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, he1.symm, he2.symm]
          · subst h1; exfalso
            rw [f2Unit, Pi.single_eq_same, f2Unit, Pi.single_eq_of_ne (Ne.symm h2)] at hc; exact absurd hc (by decide)
          · subst h2; exfalso
            rw [f2Unit, Pi.single_eq_of_ne (Ne.symm h1), f2Unit, Pi.single_eq_same] at hc; exact absurd hc (by decide)
          · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]; rw [← he1, ← he2]
            simp [f2Unit_injective.eq_iff, h1, h2]
        · intro v _ hv
          have hv' := hξT v; dsimp [B, perfMatchBlockConfig] at hv'
          rcases Finset.mem_image.mp hv' with ⟨e', he', he'eq⟩
          have he'v := (Finset.mem_filter.mp he').2
          have hne : e' ≠ e := fun h => by
            subst h; exact he'v.elim
              (fun h1 => hv.1 (by change edges[e'].1 = v at h1; exact h1.symm))
              (fun h2 => hv.2 (by change edges[e'].2 = v at h2; exact h2.symm))
          rw [← he'eq, f2Unit, Pi.single_eq_of_ne hne.symm]
        · exact fun h => absurd (Finset.mem_univ _) h
        · exact fun h => absurd (Finset.mem_univ _) h
      have hPM : IsPerfectMatching G M := fun v => by
        have hv0 := hξT v; dsimp [B, perfMatchBlockConfig] at hv0
        rcases Finset.mem_image.mp hv0 with ⟨e0, he0, he0eq⟩
        have he0v := (Finset.mem_filter.mp he0).2
        have he0M : e0 ∈ M := he0v.elim
          (fun h1 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show edges[e0].1 = v from h1, ← he0eq]⟩)
          (fun h2 => (heqv_ends e0).mp (by rw [show edges[e0].2 = v from h2, ← he0eq]))
        refine Finset.card_eq_one.mpr ⟨e0, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨he0M, he0v⟩, fun e he => ?_⟩⟩
        have he' := Finset.mem_filter.mp he
        have heeq : ξ v = f2Unit e := he'.2.elim
          (fun h1 => by rw [← show edges[e].1 = v from h1]; exact (Finset.mem_filter.mp he'.1).2)
          (fun h2 => by rw [← show edges[e].2 = v from h2]; exact (heqv_ends e).mpr he'.1)
        exact (f2Unit_injective (he0eq.trans heeq)).symm
      have hxi_eq : ξ = pmToCT M hPM := by
        funext v; dsimp [pmToCT]
        let c := Classical.choose (Finset.card_eq_one.mp (hPM v))
        have hs := Classical.choose_spec (Finset.card_eq_one.mp (hPM v))
        change M.filter (fun e => edges[e].1 = v ∨ edges[e].2 = v) = {c} at hs
        have hm := Finset.mem_filter.mp (hs.symm ▸ Finset.mem_singleton_self c)
        change ξ v = f2Unit c
        rcases hm.2 with h1 | h2
        · rw [← show edges[c].1 = v from h1]; exact ((Finset.mem_filter.mp hm.1).2 : ξ edges[c].1 = f2Unit c)
        · rw [← show edges[c].2 = v from h2]; exact (heqv_ends c).mpr hm.1
      refine ⟨⟨M, hPM, by rw [hxi_eq, LinearMap.coe_toAffineMap, hg_eq hPM]⟩, ?_⟩
      change fLin (gLin (incidenceVec B ξ)) = incidenceVec B ξ; rw [hxi_eq, hg_eq hPM, hf_eq hPM]
  exact hIso.trans (ctp_affIso_ctpFin B)

/-! ## Section 3: Pure-`ℚ` Chvátal–Gomory Closure & Midpoint `2^k` Obstruction (`Thm 3.11`, `Rem 3.12`) -/

/-- Exact rational floor `⌊q⌋ : ℤ` computed directly via Euclidean division `q.num.ediv q.den`
(zero `Real`). -/
def ratFloor (q : ℚ) : ℤ :=
  q.num.ediv q.den

/-- Exact rational ceiling `⌈q⌉ : ℤ := -⌊-q⌋`. -/
def ratCeil (q : ℚ) : ℤ :=
  -ratFloor (-q)

/-- Lower bound `(ratFloor q : ℚ) ≤ q`. -/
theorem ratFloor_le (q : ℚ) : (ratFloor q : ℚ) ≤ q := by
  have hden_pos : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.den_pos
  have hdiv : (q.den : ℤ) * ratFloor q + q.num % (q.den : ℤ) = q.num :=
    Int.mul_ediv_add_emod q.num q.den
  have hrem := Int.emod_nonneg q.num (ne_of_gt hden_pos)
  have hmul : (q.den : ℤ) * ratFloor q ≤ q.num := by linarith
  have hmulq : ((q.den : ℚ) * (ratFloor q : ℚ)) ≤ (q.num : ℚ) := by exact_mod_cast hmul
  nth_rw 2 [← Rat.num_div_den q]
  rw [le_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
  linarith

/-- Strict upper bound `q < (ratFloor q : ℚ) + 1`. -/
theorem lt_ratFloor_add_one (q : ℚ) : q < (ratFloor q : ℚ) + 1 := by
  have hden_pos : (0 : ℤ) < q.den := Int.natCast_pos.mpr q.den_pos
  have hdiv : (q.den : ℤ) * ratFloor q + q.num % (q.den : ℤ) = q.num :=
    Int.mul_ediv_add_emod q.num q.den
  have hrem := Int.emod_lt_of_pos q.num hden_pos
  have hmul : q.num < (q.den : ℤ) * (ratFloor q + 1) := by linarith
  have hmulq : (q.num : ℚ) < (q.den : ℚ) * ((ratFloor q : ℚ) + 1) := by exact_mod_cast hmul
  nth_rw 1 [← Rat.num_div_den q]
  rw [div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)]
  linarith

/-- `ratFloor` of an integer cast is itself. -/
@[simp] theorem ratFloor_intCast (z : ℤ) : ratFloor (z : ℚ) = z := by
  rw [ratFloor, Rat.num_intCast, Rat.den_intCast]; exact Int.ediv_one z

/-- Upper bound `q ≤ (ratCeil q : ℚ)`. -/
theorem le_ratCeil (q : ℚ) : q ≤ (ratCeil q : ℚ) := by
  have := ratFloor_le (-q)
  unfold ratCeil
  push_cast
  linarith

/-- Strict lower bound `(ratCeil q : ℚ) - 1 < q`. -/
theorem ratCeil_sub_one_lt (q : ℚ) : (ratCeil q : ℚ) - 1 < q := by
  have := lt_ratFloor_add_one (-q)
  unfold ratCeil
  push_cast
  linarith

/-- Pure-`ℚ` one-round Chvátal–Gomory closure `P'` of a subset `P ⊆ ℚ^N`: preserves all valid
integer-coefficient linear inequalities after rounding the right-hand side down with `ratFloor`. -/
def cgStep {N : ℕ} (P : Set (Fin N → ℚ)) : Set (Fin N → ℚ) :=
  {x ∈ P | ∀ (c : Fin N → ℤ) (β : ℚ),
    (∀ y ∈ P, (∑ j : Fin N, (c j : ℚ) * y j) ≤ β) →
    (∑ j : Fin N, (c j : ℚ) * x j) ≤ (ratFloor β : ℚ)}

/-- Iterated `k`-th Chvátal–Gomory closure `P^{(k)}` (`k : ℕ`). -/
def cgIter {N : ℕ} (k : ℕ) (P : Set (Fin N → ℚ)) : Set (Fin N → ℚ) :=
  cgStep^[k] P

/-- Monotonicity: `cgStep P ⊆ P`. -/
theorem cgStep_subset {N : ℕ} (P : Set (Fin N → ℚ)) : cgStep P ⊆ P :=
  fun _ hx => hx.1

/-- Integer soundness (`Rem 3.7`): every integer point in `P` survives `cgStep P`, and hence
survives `cgIter k P` for every `k : ℕ`. -/
theorem integerPoints_subset_cgStep {N : ℕ} (P : Set (Fin N → ℚ)) :
    P ∩ RationalPolyhedronBitSizeCore.integerPoints N ⊆ cgStep P := by
  rintro x ⟨hxP, z, rfl⟩
  refine ⟨hxP, fun c β hvalid => ?_⟩
  have hle : (∑ j : Fin N, (c j : ℚ) * (z j : ℚ)) ≤ β := hvalid _ hxP
  have hlt := lt_of_le_of_lt hle (lt_ratFloor_add_one β)
  have hint : (∑ j : Fin N, c j * z j) < ratFloor β + 1 := by exact_mod_cast hlt
  have hlez : (∑ j : Fin N, c j * z j) ≤ ratFloor β := Int.lt_add_one_iff.mp hint
  simpa using (Int.cast_le (R := ℚ)).mpr hlez

/-- `integerHull P ⊆ cgIter k P` for every `k : ℕ` whenever `cgStep P` is convex. -/
theorem cgIter_preserves_integerPoints {N : ℕ} (k : ℕ) (P : Set (Fin N → ℚ)) :
    P ∩ RationalPolyhedronBitSizeCore.integerPoints N ⊆ cgIter k P := by
  induction k with
  | zero => intro x hx; exact hx.1
  | succ k ih =>
      intro x hx
      rw [cgIter, Function.iterate_succ_apply']
      exact integerPoints_subset_cgStep (cgIter k P) ⟨ih hx, hx.2⟩

/-- **Remark 3.7 (Affine-integral map preservation under `cgStep`):** Any integer affine map
`x ↦ A *ᵥ x + b` satisfies `(fun x => A *ᵥ x + b) '' cgStep P ⊆ cgStep ((fun x => A *ᵥ x + b) '' P)`. -/
theorem intAffine_image_cgStep_subset {N M : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (P : Set (Fin N → ℚ)) :
    (fun x : Fin N → ℚ => fun i => (∑ j, (A i j : ℚ) * x j) + (b i : ℚ)) '' cgStep P ⊆
      cgStep ((fun x : Fin N → ℚ => fun i => (∑ j, (A i j : ℚ) * x j) + (b i : ℚ)) '' P) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨⟨x, hx.1, rfl⟩, fun c β hvalid => ?_⟩
  let c' : Fin N → ℤ := fun j => ∑ i : Fin M, c i * A i j
  let shift : ℤ := ∑ i : Fin M, c i * b i
  have hdecomp : ∀ y : Fin N → ℚ,
      (∑ i : Fin M, (c i : ℚ) * ((∑ j, (A i j : ℚ) * y j) + (b i : ℚ))) =
        (∑ j : Fin N, (c' j : ℚ) * y j) + (shift : ℚ) := fun y => by
    simp only [c', shift, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hvalid' : ∀ y ∈ P, (∑ j : Fin N, (c' j : ℚ) * y j) ≤ β - (shift : ℚ) := fun y hy => by
    have hv := hvalid _ ⟨y, hy, rfl⟩
    rw [hdecomp y] at hv
    linarith
  have hx_cut := hx.2 c' (β - (shift : ℚ)) hvalid'
  have hfloor : ratFloor (β - (shift : ℚ)) = ratFloor β - shift := by
    have h1 := ratFloor_le (β - (shift : ℚ)); have h2 := lt_ratFloor_add_one (β - (shift : ℚ))
    have h3 := ratFloor_le β; have h4 := lt_ratFloor_add_one β
    have hlt1 : (ratFloor (β - (shift : ℚ)) : ℚ) < (ratFloor β - shift : ℤ) + 1 := by push_cast; linarith
    have hlt2 : (ratFloor β - shift : ℤ) < (ratFloor (β - (shift : ℚ)) : ℚ) + 1 := by push_cast; linarith
    have ha : ratFloor (β - (shift : ℚ)) < (ratFloor β - shift) + 1 := by exact_mod_cast hlt1
    have hb : ratFloor β - shift < ratFloor (β - (shift : ℚ)) + 1 := by exact_mod_cast hlt2
    omega
  rw [hdecomp x]; rw [hfloor] at hx_cut; push_cast at hx_cut; linarith

/-- Predicate asserting `u` is an extreme point of convex set `P ⊆ E`. -/
def IsExtremePoint {E : Type*} [AddCommGroup E] [Module ℚ E] (P : Set E) (u : E) : Prop :=
  u ∈ P ∧ ∀ ⦃a b : E⦄ ⦃t : ℚ⦄, a ∈ P → b ∈ P → 0 < t → t < 1 →
    t • a + (1 - t) • b = u → a = u ∧ b = u

/-- Any `{0, 1}`-valued vector in `S ⊆ [0, 1]^I` is an extreme point of `convexHull ℚ S`. -/
theorem zero_one_mem_isExtremePoint {I : Type*} (S : Set (I → ℚ))
    (h01 : ∀ w ∈ S, ∀ j : I, 0 ≤ w j ∧ w j ≤ 1)
    {u : I → ℚ} (huS : u ∈ S) (hu01 : ∀ j : I, u j = 0 ∨ u j = 1) :
    IsExtremePoint (convexHull ℚ S) u := by
  have hbox : ∀ x ∈ convexHull ℚ S, ∀ j : I, 0 ≤ x j ∧ x j ≤ 1 := fun x hx j =>
    convexHull_min h01 (fun a ha b hb α β hα hβ hsum k =>
      ⟨add_nonneg (mul_nonneg hα (ha k).1) (mul_nonneg hβ (hb k).1), by
        change α * a k + β * b k ≤ 1; nlinarith [(ha k).2, (hb k).2]⟩) hx j
  refine ⟨subset_convexHull ℚ S huS, fun a b t ha hb ht0 ht1 hcomb => ?_⟩
  have heq : ∀ j, a j = u j ∧ b j = u j := fun j => by
    have hj := congrFun hcomb j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
    have ha' := hbox a ha j; have hb' := hbox b hb j
    rcases hu01 j with h0 | h1
    · rw [h0] at hj
      have hta0 : t * a j = 0 := by nlinarith [ha'.1, hb'.1]
      have htb0 : (1 - t) * b j = 0 := by nlinarith [ha'.1, hb'.1]
      exact ⟨((mul_eq_zero.mp hta0).resolve_left (ne_of_gt ht0)).trans h0.symm,
        ((mul_eq_zero.mp htb0).resolve_left (by linarith)).trans h0.symm⟩
    · rw [h1] at hj
      have ha1 : t * (1 - a j) = 0 := by nlinarith [ha'.2, hb'.2]
      have hb1 : (1 - t) * (1 - b j) = 0 := by nlinarith [ha'.2, hb'.2]
      have ha_eq : a j = 1 := by nlinarith [(mul_eq_zero.mp ha1).resolve_left (ne_of_gt ht0)]
      have hb_eq : b j = 1 := by nlinarith [(mul_eq_zero.mp hb1).resolve_left (by linarith)]
      exact ⟨ha_eq.trans h1.symm, hb_eq.trans h1.symm⟩
  exact ⟨funext fun j => (heq j).1, funext fun j => (heq j).2⟩

/-- Every cyclic transversal incidence vector is an extreme point of `CTP B`. -/
theorem incidenceVec_isExtremePoint {d n : ℕ} (B : BlockConfig d n)
    {ξ : Fin n → F2Vec d} (hξ : ξ ∈ CT B) :
    IsExtremePoint (CTP B) (incidenceVec B ξ) := by
  refine zero_one_mem_isExtremePoint (incidenceVec B '' CT B) ?_ (Set.mem_image_of_mem _ hξ) ?_
  · rintro _ ⟨η, _, rfl⟩ c; unfold incidenceVec; split_ifs <;> norm_num
  · intro c; unfold incidenceVec; split_ifs <;> simp

/-- Every extreme point of `convexHull ℚ S` lies in `S` when `S` is finite. -/
theorem extremePoint_mem_of_finite {E : Type*} [AddCommGroup E] [Module ℚ E] [DecidableEq E]
    (S : Finset E) {u : E} (hu : IsExtremePoint (convexHull ℚ (S : Set E)) u) :
    u ∈ S := by
  have hu_mem : u ∈ (S : Set E) → u ∈ S := fun h => h
  obtain ⟨w, hw0, hw1, hsum⟩ := (Finset.mem_convexHull' (R := ℚ) (s := S) (x := u)).mp hu.1
  by_contra hnot
  have hw_nz : ∃ v ∈ S, 0 < w v := by
    by_contra hnone
    have hall0 : ∀ v ∈ S, w v = 0 := fun v hv =>
      le_antisymm (not_lt.mp fun hlt => hnone ⟨v, hv, hlt⟩) (hw0 v hv)
    have hs0 : S.sum w = 0 := Finset.sum_eq_zero hall0
    linarith [hs0, hw1]
  obtain ⟨v0, hv0S, hv0pos⟩ := hw_nz
  have hne : v0 ≠ u := fun h => hnot (h ▸ hv0S)
  rcases eq_or_lt_of_le (show w v0 ≤ 1 by
    calc w v0 ≤ ∑ v ∈ S, w v := Finset.single_le_sum hw0 hv0S
      _ = 1 := hw1) with hv01 | hv0lt
  · have hrest0 : ∀ v ∈ S.erase v0, w v = 0 := fun v hv => by
      have hge := hw0 v (Finset.mem_of_mem_erase hv)
      have hle : ∑ v' ∈ S.erase v0, w v' = 0 := by
        have := Finset.add_sum_erase S w hv0S
        linarith
      exact le_antisymm
        (le_trans (Finset.single_le_sum (fun x hx => hw0 x (Finset.mem_of_mem_erase hx)) hv)
          (le_of_eq hle)) hge
    have hsum_eq : ∑ y ∈ S, w y • y = v0 := by
      rw [← Finset.add_sum_erase S _ hv0S,
        Finset.sum_eq_zero (fun v hv => by simp [hrest0 v hv]), add_zero, hv01, one_smul]
    exact hne (hsum_eq.symm.trans hsum)
  · let t := w v0
    let S' := S.erase v0
    let w' : E → ℚ := fun v => w v / (1 - t)
    have ht1 : 0 < 1 - t := sub_pos.mpr hv0lt
    have hw'0 : ∀ v ∈ S', 0 ≤ w' v := fun v hv =>
      div_nonneg (hw0 v (Finset.mem_of_mem_erase hv)) (le_of_lt ht1)
    have hw'1 : S'.sum w' = 1 := by
      simp only [w', div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hsumS' : S'.sum w = 1 - t := by
        have := Finset.add_sum_erase S w hv0S
        linarith
      rw [hsumS', mul_inv_cancel₀ (ne_of_gt ht1)]
    let b := S'.centerMass w' id
    have hb : b ∈ convexHull ℚ (S : Set E) := by
      refine Finset.centerMass_mem_convexHull _ hw'0 (by rw [hw'1]; norm_num) ?_
      intro v hv; exact Finset.mem_coe.mpr (Finset.mem_of_mem_erase hv)
    have ha : v0 ∈ convexHull ℚ (S : Set E) := subset_convexHull ℚ _ hv0S
    have hcomb : t • v0 + (1 - t) • b = u := by
      dsimp only [b]
      have hsplit : ∑ y ∈ S, w y • y = w v0 • v0 + ∑ v ∈ S', w v • v := by
        simpa [S'] using (Finset.add_sum_erase S (fun y => w y • y) hv0S).symm
      rw [← hsum, hsplit, Finset.centerMass_eq_of_sum_1 _ _ hw'1, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [id, smul_smul]
      rw [mul_div_cancel₀ _ (ne_of_gt ht1)]
    have heq := (hu.2 ha hb hv0pos hv0lt hcomb).1
    exact hne heq

/-- Carrier set of vertices in finite generator set `Verts` appearing with strictly positive
weight in some representation of `m`. -/
def carrierFinset {E : Type*} [AddCommGroup E] [Module ℚ E] [DecidableEq E]
    (Verts : Finset E) (m : E) : Set E :=
  {w ∈ (Verts : Set E) | ∃ (t : ℚ) (z : E), z ∈ convexHull ℚ (Verts : Set E) ∧
    0 < t ∧ t ≤ 1 ∧ t • w + (1 - t) • z = m}

private theorem affineMap_comb {A C : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup C] [Module ℚ C] (φ : A →ᵃ[ℚ] C) (t : ℚ) (w z : A) :
    φ (t • w + (1 - t) • z) = t • φ w + (1 - t) • φ z := by
  have ha : t • w + (1 - t) • z = AffineMap.lineMap z w t := by
    rw [AffineMap.lineMap_apply_module]; module
  have hb : t • φ w + (1 - t) • φ z = AffineMap.lineMap (φ z) (φ w) t := by
    rw [AffineMap.lineMap_apply_module]; module
  rw [ha, AffineMap.apply_lineMap, ← hb]

/-- Transport of `IsExtremePoint` across an affine isomorphism pair `(f, g)`. -/
theorem affineIsoPair_isExtremePoint {E F : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] {P : Set E} {Q : Set F}
    (f : E →ᵃ[ℚ] F) (g : F →ᵃ[ℚ] E)
    (h1 : ∀ x ∈ P, f x ∈ Q ∧ g (f x) = x) (h2 : ∀ y ∈ Q, g y ∈ P ∧ f (g y) = y)
    {u : E} (hu : IsExtremePoint P u) : IsExtremePoint Q (f u) := by
  refine ⟨(h1 u hu.1).1, fun a b t ha hb ht0 ht1 hcomb => ?_⟩
  have hga := h2 a ha
  have hgb := h2 b hb
  have hline : AffineMap.lineMap b a t = t • a + (1 - t) • b := by
    rw [AffineMap.lineMap_apply_module]; module
  have hres := congrArg g (hline.symm ▸ hcomb)
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, (h1 u hu.1).2] at hres
  have hlin : t • g a + (1 - t) • g b = u := by rw [← hres]; module
  have heq := hu.2 hga.1 hgb.1 ht0 ht1 hlin
  have ha_eq := congrArg f heq.1
  have hb_eq := congrArg f heq.2
  rw [hga.2] at ha_eq
  rw [hgb.2] at hb_eq
  exact ⟨ha_eq, hb_eq⟩

open Classical in
/-- **Theorem 3.11 (Core `CTP(B)` midpoint carrier characterization):** For any `ξ₁, ξ₂ ∈ CT B`,
the carrier of `m = (1/2) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)` inside `incidenceVec B '' ctFinset B`
is in bijection with `{b : Fin n → ZMod 2 | (∀ i, ξ₁ i = ξ₂ i → b i = 0) ∧ ∑ i, b i • (ξ₂ i - ξ₁ i) = 0}`,
and therefore has cardinality `2 ^ k` for some `k : ℕ`. -/
theorem thm_3_11_ctp_midpoint_carrier_pow_two {d n : ℕ} (B : BlockConfig d n)
    {ξ₁ ξ₂ : Fin n → F2Vec d} (hξ₁ : ξ₁ ∈ CT B) (hξ₂ : ξ₂ ∈ CT B) :
    let Verts := (ctFinset B).image (incidenceVec B)
    let m := (1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)
    ∃ k : ℕ, (Finset.univ.filter fun w : Verts => w.1 ∈ carrierFinset Verts m).card = 2 ^ k := by
  dsimp only
  let Verts := (ctFinset B).image (incidenceVec B)
  let m := (1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)
  have hVerts_eq : (Verts : Set (BVec B)) = incidenceVec B '' CT B := by
    ext x; simp only [Verts, Finset.mem_coe, Finset.mem_image, mem_ctFinset_iff, Set.mem_image]; rfl
  /- Subspace `K ⊆ Fin n → ZMod 2` of choices flipping from `ξ₁ i` to `ξ₂ i`. -/
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) × F2Vec d := {
    toFun := fun b => (fun i => if ξ₁ i = ξ₂ i then b i else 0, ∑ i : Fin n, b i • (ξ₂ i - ξ₁ i))
    map_add' := fun a b => by
      ext i
      · simp; split_ifs <;> rfl
      · simp [add_smul, Finset.sum_add_distrib]
    map_smul' := fun r b => by
      ext i
      · simp
      · simp [smul_smul, Finset.smul_sum] }
  let K := LinearMap.ker φ
  let sel : K → (Fin n → F2Vec d) := fun b i => if b.1 i = 1 then ξ₂ i else ξ₁ i
  have hsel_mem : ∀ b : K, sel b ∈ CT B := fun b => by
    refine ⟨fun i => by by_cases hb : b.1 i = 1 <;> simp [sel, hb, hξ₁.1 i, hξ₂.1 i], ?_⟩
    unfold FredeKM24CyclicTransversalCore.IsCyclic
    have hsum_eq : (∑ i : Fin n, sel b i) = (∑ i : Fin n, ξ₁ i) + ∑ i : Fin n, b.1 i • (ξ₂ i - ξ₁ i) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq_zero_or_one (b.1 i) with h0 | h1
      · simp [sel, h0]
      · simp only [sel, h1, ↓reduceIte, one_smul]; abel
    rw [hsum_eq, hξ₁.2, zero_add]; exact congrArg Prod.snd (LinearMap.mem_ker.mp b.2)
  have hsel_inj : Function.Injective (fun b : K => incidenceVec B (sel b)) := fun b₁ b₂ h => by
    ext i; by_cases heq : ξ₁ i = ξ₂ i
    · have hk1 := congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp b₁.2)) i
      have hk2 := congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp b₂.2)) i
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, heq, ↓reduceIte] at hk1 hk2; exact hk1.trans hk2.symm
    · have hi1 := congrFun h ⟨i, ⟨ξ₂ i, hξ₂.1 i⟩⟩; simp only [incidenceVec, sel] at hi1
      rcases zmod2_eq_zero_or_one (b₁.1 i) with h10 | h11 <;>
        rcases zmod2_eq_zero_or_one (b₂.1 i) with h20 | h21 <;> simp_all
  let F := Finset.univ.filter fun w : Verts => w.1 ∈ carrierFinset Verts m
  have hbij : ∃ e : K ≃ F, True := by
    refine ⟨Equiv.ofBijective (fun b => ⟨⟨incidenceVec B (sel b), ?_⟩, ?_⟩) ⟨?_, ?_⟩, trivial⟩
    · exact Finset.mem_image_of_mem _ ((mem_ctFinset_iff B _).mpr (hsel_mem b))
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image_of_mem _ ((mem_ctFinset_iff B _).mpr (hsel_mem b)),
        1 / 2, incidenceVec B (fun i => ξ₁ i + ξ₂ i - sel b i), ?_, by norm_num, by norm_num, ?_⟩
      · have hcomp_mem : (fun i => ξ₁ i + ξ₂ i - sel b i) ∈ CT B := by
          refine ⟨fun i => by by_cases hb : b.1 i = 1 <;>
            simp [sel, hb, add_sub_cancel_right, add_sub_cancel_left, hξ₁.1 i, hξ₂.1 i], ?_⟩
          unfold FredeKM24CyclicTransversalCore.IsCyclic; simp_rw [f2_sub_eq_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hξ₁.2, hξ₂.2, (hsel_mem b).2, zero_add, zero_add]
        exact subset_convexHull ℚ _ (hVerts_eq ▸ Set.mem_image_of_mem _ hcomp_mem)
      · ext ⟨i, ⟨ω, hω⟩⟩; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, incidenceVec]
        by_cases hb : b.1 i = 1 <;> by_cases h12 : ξ₁ i = ξ₂ i
        · simp [sel, hb, h12]; split_ifs <;> ring
        · by_cases hω1 : ω = ξ₁ i
          · subst hω1; simp [sel, hb, Ne.symm h12]; ring
          · by_cases hω2 : ω = ξ₂ i
            · subst hω2; simp [sel, hb, h12]
            · simp [sel, hb, Ne.symm hω1, Ne.symm hω2]
        · simp [sel, hb, h12]; split_ifs <;> ring
        · by_cases hω1 : ω = ξ₁ i
          · subst hω1; simp [sel, hb, Ne.symm h12]
          · by_cases hω2 : ω = ξ₂ i
            · subst hω2; simp [sel, hb, h12]; ring
            · simp [sel, hb, Ne.symm hω1, Ne.symm hω2]
    · exact fun b₁ b₂ h => hsel_inj (congrArg (fun x => x.1.1) h)
    · rintro ⟨⟨w, hwV⟩, hwF⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, carrierFinset, Finset.mem_coe] at hwF
      rcases hwF with ⟨_, t, z, hz_hull, ht0, ht1, hcomb⟩
      rcases (hVerts_eq ▸ Finset.mem_coe.mpr hwV : w ∈ incidenceVec B '' CT B) with ⟨η, hη, rfl⟩
      have hz_nonneg : ∀ c, 0 ≤ z c := fun c => tp_nonneg (ctp_subset_tp B (by simpa [CTP, hVerts_eq] using hz_hull)) c
      have hsub : ∀ i : Fin n, η i = ξ₁ i ∨ η i = ξ₂ i := fun i => by
        by_contra hnot; push Not at hnot
        have hc := congrFun hcomb ⟨i, ⟨η i, hη.1 i⟩⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m, incidenceVec, hnot.1.symm,
          hnot.2.symm, ↓reduceIte, add_zero, mul_zero] at hc
        have hmul : 0 ≤ (1 - t) * z ⟨i, ⟨η i, hη.1 i⟩⟩ := mul_nonneg (by linarith) (hz_nonneg _)
        linarith
      let bfun : Fin n → ZMod 2 := fun i => if ξ₁ i = ξ₂ i then 0 else if η i = ξ₂ i then 1 else 0
      have hb_ker : bfun ∈ K := by
        rw [LinearMap.mem_ker]; ext i
        · simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero, Pi.zero_apply, bfun]; split_ifs <;> rfl
        · have hterm : ∀ i : Fin n, bfun i • (ξ₂ i - ξ₁ i) = η i - ξ₁ i := fun i => by
            rcases hsub i with h1 | h2
            · by_cases h12 : ξ₁ i = ξ₂ i <;> simp [bfun, h1, h12]
            · by_cases h12 : ξ₁ i = ξ₂ i <;> simp [bfun, h2, h12]
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero, Pi.zero_apply]
          simp_rw [hterm, Finset.sum_sub_distrib]
          rw [show (∑ i, η i) = 0 from hη.2, show (∑ i, ξ₁ i) = 0 from hξ₁.2, sub_zero]; rfl
      refine ⟨⟨bfun, hb_ker⟩, ?_⟩
      ext c; change incidenceVec B (sel ⟨bfun, hb_ker⟩) c = incidenceVec B η c
      rw [show sel ⟨bfun, hb_ker⟩ = η from funext fun i => by
        rcases hsub i with h1 | h2
        · by_cases h12 : ξ₁ i = ξ₂ i <;> simp [sel, bfun, h1, h12]
        · by_cases h12 : ξ₁ i = ξ₂ i <;> simp [sel, bfun, h2, h12]]
  rcases hbij with ⟨e, _⟩
  let _inst : Fintype K := Fintype.ofFinite K
  have hcard : F.card = Fintype.card K := (Fintype.card_coe F).symm.trans (Fintype.card_congr e).symm
  have hpow : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    let b := Module.finBasis (ZMod 2) K
    rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact ⟨Module.finrank (ZMod 2) K, hcard.trans hpow⟩

open Classical in
/-- **Theorem 3.11 (General `AffIso` obstruction):** If `P = convexHull ℚ Verts` is affinely
isomorphic to `CTP B` (or `ctpFin B`), and every element of `Verts` is an extreme point of `P`,
then for any `u, v ∈ Verts`, the carrier set of `(1 / 2) • (u + v)` inside `Verts` has cardinality
`2 ^ k` for some `k : ℕ`. -/
theorem thm_3_11_affIso_ctp_midpoint_pow_two {E : Type*} [AddCommGroup E] [Module ℚ E]
    [DecidableEq E] (Verts : Finset E)
    (hExt : ∀ w ∈ Verts, IsExtremePoint (convexHull ℚ (Verts : Set E)) w)
    {d n : ℕ} (B : BlockConfig d n) (hIso : AffIso (convexHull ℚ (Verts : Set E)) (CTP B))
    {u v : E} (hu : u ∈ Verts) (hv : v ∈ Verts) :
    let m := (1 / 2 : ℚ) • (u + v)
    ∃ k : ℕ, (Finset.univ.filter fun w : Verts => w.1 ∈ carrierFinset Verts m).card = 2 ^ k := by
  dsimp only
  rcases hIso with ⟨f, g, h1, h2⟩
  let VertsB := (ctFinset B).image (incidenceVec B)
  have hVertsB_eq : (VertsB : Set (BVec B)) = incidenceVec B '' CT B := by
    ext x; simp only [VertsB, Finset.mem_coe, Finset.mem_image, mem_ctFinset_iff, Set.mem_image]; rfl
  have hmap_mem : ∀ w ∈ Verts, f w ∈ VertsB := fun w hw => by
    have he := affineIsoPair_isExtremePoint f g h1 h2 (hExt w hw)
    rw [show CTP B = convexHull ℚ (VertsB : Set (BVec B)) by unfold CTP; rw [hVertsB_eq]] at he
    exact extremePoint_mem_of_finite VertsB he
  have hinv_mem : ∀ y ∈ VertsB, g y ∈ Verts := fun y hy => by
    have hyCT : y ∈ incidenceVec B '' CT B := hVertsB_eq ▸ Finset.mem_coe.mpr hy
    rcases hyCT with ⟨η, hη, rfl⟩
    exact extremePoint_mem_of_finite Verts
      (affineIsoPair_isExtremePoint g f h2 h1 (incidenceVec_isExtremePoint B hη))
  rcases (hVertsB_eq ▸ Finset.mem_coe.mpr (hmap_mem u hu)) with ⟨ξ₁, hξ₁, hξ₁eq⟩
  rcases (hVertsB_eq ▸ Finset.mem_coe.mpr (hmap_mem v hv)) with ⟨ξ₂, hξ₂, hξ₂eq⟩
  let m := (1 / 2 : ℚ) • (u + v)
  let mB := (1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)
  have hmB : f m = mB := by
    have hsplit : m = (1 / 2 : ℚ) • u + (1 - 1 / 2 : ℚ) • v := by simp only [m]; module
    rw [hsplit, affineMap_comb f (1 / 2) u v]
    simp only [mB, hξ₁eq, hξ₂eq]; module
  let F := Finset.univ.filter fun w : Verts => w.1 ∈ carrierFinset Verts m
  let FB := Finset.univ.filter fun w : VertsB => w.1 ∈ carrierFinset VertsB mB
  have hbij : ∃ e : F ≃ FB, True := by
    refine ⟨{
      toFun := fun ⟨⟨w, hwV⟩, hwF⟩ => ⟨⟨f w, hmap_mem w hwV⟩, ?_⟩
      invFun := fun ⟨⟨y, hyV⟩, hyF⟩ => ⟨⟨g y, hinv_mem y hyV⟩, ?_⟩
      left_inv := fun ⟨⟨w, hwV⟩, _⟩ => Subtype.ext (Subtype.ext (h1 w (subset_convexHull ℚ _ hwV)).2)
      right_inv := fun ⟨⟨y, hyV⟩, _⟩ =>
        Subtype.ext (Subtype.ext (h2 y (subset_convexHull ℚ _ (hVertsB_eq ▸ Finset.mem_coe.mpr hyV))).2) },
      trivial⟩
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, carrierFinset, Finset.mem_coe] at hwF
      rcases hwF with ⟨_, t, z, hz, ht0, ht1, hcomb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_mem w hwV, t, f z, ?_, ht0, ht1, ?_⟩
      · change f z ∈ convexHull ℚ (VertsB : Set (BVec B)); rw [hVertsB_eq]; exact (h1 z hz).1
      · rw [← affineMap_comb f, hcomb, hmB]
    · simp only [FB, Finset.mem_filter, Finset.mem_univ, true_and, carrierFinset, Finset.mem_coe] at hyF
      rcases hyF with ⟨_, t, z, hz, ht0, ht1, hcomb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv_mem y hyV, t, g z,
        (h2 z (by simpa [CTP, hVertsB_eq] using hz)).1, ht0, ht1, ?_⟩
      rw [← affineMap_comb g, hcomb, ← hmB]
      exact (h1 m (by
        rw [show m = (1 / 2 : ℚ) • u + (1 - 1 / 2 : ℚ) • v by simp only [m]; module]
        exact convex_convexHull ℚ _ (subset_convexHull ℚ _ hu) (subset_convexHull ℚ _ hv)
          (by norm_num) (by norm_num) (by norm_num))).2
  rcases hbij with ⟨e, _⟩
  obtain ⟨k, hk⟩ := thm_3_11_ctp_midpoint_carrier_pow_two B hξ₁ hξ₂
  refine ⟨k, ?_⟩
  have hc : F.card = FB.card := (Fintype.card_coe F).symm.trans ((Fintype.card_congr e).trans (Fintype.card_coe FB))
  exact hc.trans hk

open Classical in
/-- Corollary of `Theorem 3.11` for `ctpFin B`: transfers identically through `ctp_affIso_ctpFin`. -/
theorem thm_3_11_affIso_ctpFin_midpoint_pow_two {E : Type*} [AddCommGroup E] [Module ℚ E]
    [DecidableEq E] (Verts : Finset E)
    (hExt : ∀ w ∈ Verts, IsExtremePoint (convexHull ℚ (Verts : Set E)) w)
    {d n : ℕ} (B : BlockConfig d n) (hIso : AffIso (convexHull ℚ (Verts : Set E)) (ctpFin B))
    {u v : E} (hu : u ∈ Verts) (hv : v ∈ Verts) :
    let m := (1 / 2 : ℚ) • (u + v)
    ∃ k : ℕ, (Finset.univ.filter fun w : Verts => w.1 ∈ carrierFinset Verts m).card = 2 ^ k :=
  thm_3_11_affIso_ctp_midpoint_pow_two Verts hExt B (hIso.trans (ctp_affIso_ctpFin B).symm) hu hv

/-- **Remark 3.12 (Central symmetry around midpoints in `CTP B`):** Every vertex `w` in the
carrier of midpoint `m = (1 / 2) • (χ(ξ₁) + χ(ξ₂))` pairs with an involutive partner `2m - w`
also in `Verts` and in the carrier. -/
theorem rem_3_12_central_symmetry {d n : ℕ} (B : BlockConfig d n)
    {ξ₁ ξ₂ : Fin n → F2Vec d} (hξ₁ : ξ₁ ∈ CT B) (hξ₂ : ξ₂ ∈ CT B)
    {w : BVec B} (hw : w ∈ carrierFinset ((ctFinset B).image (incidenceVec B))
      ((1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂))) :
    (2 : ℚ) • ((1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)) - w ∈
      carrierFinset ((ctFinset B).image (incidenceVec B))
        ((1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)) := by
  let Verts := (ctFinset B).image (incidenceVec B)
  let m := (1 / 2 : ℚ) • (incidenceVec B ξ₁ + incidenceVec B ξ₂)
  rcases hw with ⟨hwV, t, z, hz, ht0, ht1, hcomb⟩
  have hVerts_eq : (Verts : Set (BVec B)) = incidenceVec B '' CT B := by
    ext x; simp only [Verts, Finset.mem_coe, Finset.mem_image, mem_ctFinset_iff, Set.mem_image]; rfl
  rcases hVerts_eq ▸ Finset.mem_coe.mpr hwV with ⟨η, hη, rfl⟩
  have hz_tp : z ∈ TP B := ctp_subset_tp B (by
    change z ∈ convexHull ℚ (Verts : Set (BVec B)) at hz
    unfold CTP; rwa [← hVerts_eq])
  have hsub : ∀ i : Fin n, η i = ξ₁ i ∨ η i = ξ₂ i := fun i => by
    by_contra hnot; push Not at hnot
    have hc := congrFun hcomb ⟨i, ⟨η i, hη.1 i⟩⟩
    have hmul : 0 ≤ (1 - t) * z ⟨i, ⟨η i, hη.1 i⟩⟩ :=
      mul_nonneg (by linarith) (tp_nonneg hz_tp _)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, incidenceVec,
      ↓reduceIte, hnot.1.symm, hnot.2.symm, add_zero, mul_one, mul_zero] at hc
    linarith
  let η' : Fin n → F2Vec d := fun i => ξ₁ i + ξ₂ i - η i
  have hη' : η' ∈ CT B := by
    refine ⟨fun i => ?_, ?_⟩
    · rcases hsub i with h | h
      · have : η' i = ξ₂ i := by simp only [η', h]; abel
        simp [this, hξ₂.1 i]
      · have : η' i = ξ₁ i := by simp only [η', h]; abel
        simp [this, hξ₁.1 i]
    · unfold FredeKM24CyclicTransversalCore.IsCyclic
      simp_rw [η', f2_sub_eq_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hξ₁.2, hξ₂.2, hη.2, zero_add, zero_add]
  have heq_partner : (2 : ℚ) • m - incidenceVec B η = incidenceVec B η' := by
    ext ⟨i, ⟨ω, _⟩⟩
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, m, incidenceVec]
    rcases hsub i with h1 | h2
    · have hη1 : η' i = ξ₂ i := by dsimp [η']; rw [h1]; abel
      rw [h1, hη1]
      by_cases hω1 : ω = ξ₁ i <;> by_cases hω2 : ω = ξ₂ i <;> simp_all
    · have hη2 : η' i = ξ₁ i := by dsimp [η']; rw [h2]; abel
      rw [h2, hη2]
      by_cases hω1 : ω = ξ₁ i <;> by_cases hω2 : ω = ξ₂ i <;> simp_all
  rw [heq_partner]
  refine ⟨by rw [hVerts_eq]; exact Set.mem_image_of_mem _ hη', 1 / 2, incidenceVec B η,
    subset_convexHull ℚ _ (by rw [hVerts_eq]; exact Set.mem_image_of_mem _ hη),
    by norm_num, by norm_num, ?_⟩
  ext c
  have hp := congrFun heq_partner c
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp
  change (1 / 2 : ℚ) * incidenceVec B η' c + (1 - 1 / 2 : ℚ) * incidenceVec B η c = m c
  linarith

/-! ## Section 4: Pure-`ℕ` Kummer/Legendre (`Cor 3.13`), `Ex 3.14` Cross-Polytope, `Ex 3.15` `TSP` -/

/-- Central binomial recurrence identity in `ℕ`:
`(r + 1) * C(2 * (r + 1), r + 1) = 2 * (2 * r + 1) * C(2 * r, r)`. -/
theorem succ_mul_centralBinom_succ (r : ℕ) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 : Nat.choose (2 * (r + 1)) (r + 1) = 2 * Nat.choose (2 * r + 1) r := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by ring, Nat.choose_succ_succ (2 * r + 1) r,
      Nat.choose_symm_of_eq_add (by ring : 2 * r + 1 = r + (r + 1))]
    simp only [Nat.succ_eq_add_one]
    ring
  have h2 := Nat.add_one_mul_choose_eq (2 * r) r
  rw [Nat.choose_symm_of_eq_add (by ring : 2 * r + 1 = (r + 1) + r)] at h2
  rw [h1]
  calc (r + 1) * (2 * Nat.choose (2 * r + 1) r)
      = 2 * (Nat.choose (2 * r + 1) r * (r + 1)) := by ring
    _ = 2 * ((2 * r + 1) * Nat.choose (2 * r) r) := by rw [← h2]
    _ = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by ring

/-- Strict exponential lower bound `2 ^ r < C(2r, r)` for all `r ≥ 2` (`0-Real`). -/
theorem two_pow_lt_centralBinom {r : ℕ} (hr : 2 ≤ r) : 2 ^ r < Nat.choose (2 * r) r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk_pos : 0 < k + 1 := Nat.succ_pos k
      have hmul : (k + 1) * 2 ^ (k + 1) < (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) := by
        rw [succ_mul_centralBinom_succ k]
        have hstep : 2 * (k + 1) ≤ 2 * (2 * k + 1) := by omega
        calc (k + 1) * 2 ^ (k + 1)
            = (2 * (k + 1)) * 2 ^ k := by rw [pow_succ]; ring
          _ < (2 * (k + 1)) * Nat.choose (2 * k) k := Nat.mul_lt_mul_of_pos_left ih (by omega)
          _ ≤ (2 * (2 * k + 1)) * Nat.choose (2 * k) k := Nat.mul_le_mul_right _ hstep
      exact Nat.lt_of_mul_lt_mul_left hmul

/-- Exact Kummer valuation bound in `ℕ`: `padicValNat 2 (C(2r, r)) = popcount(r) ≤ r`
for all `r ≥ 1` (zero `Real`, zero Bertrand). -/
theorem padicValNat_two_centralBinom_le {r : ℕ} (hr : 1 ≤ r) :
    padicValNat 2 (Nat.choose (2 * r) r) ≤ r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := 2) (k := r) (n := r)
  simp only [Nat.reduceSub, one_mul, ← two_mul] at hk
  have hdig : (Nat.digits 2 (2 * r)).sum = (Nat.digits 2 r).sum := by
    rw [Nat.digits_base_mul (by decide : 1 < 2) (hr : 0 < r), List.sum_cons, zero_add]
  have hsum : padicValNat 2 (Nat.choose (2 * r) r) = (Nat.digits 2 r).sum := by
    rw [hk, hdig]; omega
  rw [hsum]
  exact Nat.digit_sum_le 2 r

/-- **Pure-`ℕ` Kummer non-power-of-two theorem (repaired `Corollary 3.13`):**
For every `r ≥ 2`, `C(2r, r)` is NOT a power of `2` (`¬ ∃ k, Nat.choose (2 * r) r = 2 ^ k`). -/
theorem not_exists_pow_two_centralBinom {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ k : ℕ, Nat.choose (2 * r) r = 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rintro ⟨k, hk⟩
  have hval : padicValNat 2 (Nat.choose (2 * r) r) = k := by
    rw [hk, padicValNat.prime_pow]
  have hle_r : k ≤ r := by
    rw [← hval]
    exact padicValNat_two_centralBinom_le (by omega)
  have hpow : Nat.choose (2 * r) r ≤ 2 ^ r := by
    rw [hk]
    exact Nat.pow_le_pow_right (by decide) hle_r
  exact not_lt_of_ge hpow (two_pow_lt_centralBinom hr)

/-- Vertices of the uniform matroid / hypersimplex polytope `U_{r, 2r}`: indicator vectors of all
`r`-element subsets of `Fin (2 * r)`. -/
def uVerts (r : ℕ) : Finset (Fin (2 * r) → ℚ) :=
  (Finset.univ.powersetCard r).image indVec

/-- Hypersimplex polytope `U_{r, 2r} = conv(uVerts r) ⊆ ℚ^{2r}`. -/
def uPolytope (r : ℕ) : Set (Fin (2 * r) → ℚ) :=
  convexHull ℚ (uVerts r : Set (Fin (2 * r) → ℚ))

/-- Injectivity of `indVec` on finite subsets of `Fin N`. -/
theorem indVec_injective {N : ℕ} : Function.Injective (indVec (n := N)) := by
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [indVec, hS, hT] at hi ⊢

/-- Cardinality of `uVerts r` equals `Nat.choose (2 * r) r`. -/
theorem uVerts_card (r : ℕ) : (uVerts r).card = Nat.choose (2 * r) r := by
  unfold uVerts
  rw [Finset.card_image_of_injective _ indVec_injective, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Every vertex in `uVerts r` is an extreme point of `uPolytope r`. -/
theorem uVerts_isExtremePoint (r : ℕ) {w : Fin (2 * r) → ℚ} (hw : w ∈ uVerts r) :
    IsExtremePoint (uPolytope r) w := by
  rcases Finset.mem_image.mp hw with ⟨S, _, rfl⟩
  unfold uPolytope
  refine zero_one_mem_isExtremePoint (I := Fin (2 * r))
    (uVerts r : Set (Fin (2 * r) → ℚ)) ?_ (Finset.mem_coe.mpr hw) ?_
  · intro u hu j
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨T, _, rfl⟩
    unfold indVec; split_ifs <;> norm_num
  · intro j; unfold indVec; split_ifs <;> simp

open Classical in
/-- **Repaired Corollary 3.13 (`U_{r, 2r}` not `AffIso` to any `CTP` for `r ≥ 2`):**
For every `r ≥ 2`, `uPolytope r` is NOT affinely isomorphic to `CTP B` (nor `ctpFin B`) for any
binary block configuration `B`. -/
theorem cor_3_13_hypersimplex_not_affIso_ctp {r : ℕ} (hr : 2 ≤ r) {d n : ℕ}
    (B : BlockConfig d n) : ¬ Nonempty (AffIso (uPolytope r) (CTP B)) := by
  rintro ⟨hIso⟩
  let S₀ : Finset (Fin (2 * r)) := Finset.univ.filter fun j => j.val < r
  let S₁ : Finset (Fin (2 * r)) := Finset.univ.filter fun j => r ≤ j.val
  let f0 : Fin r ↪ Fin (2 * r) :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left r (by decide))⟩,
      fun a b h => Fin.ext (congrArg (Fin.val (n := 2 * r)) h)⟩
  let f1 : Fin r ↪ Fin (2 * r) :=
    ⟨fun i => ⟨r + i.val, by have := i.isLt; omega⟩,
      fun a b h => Fin.ext (Nat.add_left_cancel (n := r) (congrArg (Fin.val (n := 2 * r)) h))⟩
  have hS₀_card : S₀.card = r := by
    have hbij : S₀ = Finset.univ.map f0 := by
      ext j
      simp only [S₀, f0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS₁_card : S₁.card = r := by
    have hbij : S₁ = Finset.univ.map f1 := by
      ext j
      simp only [S₁, f1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj => ⟨⟨j.val - r, by have := j.isLt; omega⟩,
          Fin.ext (by change r + (j.val - r) = j.val; exact Nat.add_sub_of_le hj)⟩,
        fun ⟨i, hi⟩ => by rw [← hi]; change r ≤ r + i.val; omega⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hu : indVec S₀ ∈ uVerts r :=
    Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩)
  have hv : indVec S₁ ∈ uVerts r :=
    Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₁_card⟩)
  let m := (1 / 2 : ℚ) • (indVec S₀ + indVec S₁)
  have hm_const : m = fun _ => 1 / 2 := by
    ext j
    simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul, indVec, S₀, S₁, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hj : j.val < r <;> simp [hj, show ¬ (r ≤ j.val) ↔ j.val < r from not_le]
  have hall_carrier : ∀ w : uVerts r, w.1 ∈ carrierFinset (uVerts r) m := fun ⟨w, hw⟩ => by
    rcases Finset.mem_image.mp hw with ⟨S, hS, rfl⟩
    have hScard := (Finset.mem_powersetCard.mp hS).2
    have hcomp_card : Sᶜ.card = r := by
      rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
    have hcomp_mem : indVec (Sᶜ) ∈ uVerts r :=
      Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcomp_card⟩)
    refine ⟨hw, 1 / 2, indVec (Sᶜ), subset_convexHull ℚ _ hcomp_mem, by norm_num, by norm_num, ?_⟩
    rw [hm_const]
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, indVec, Finset.mem_compl]
    by_cases hj : j ∈ S <;> simp [hj]; ring
  obtain ⟨k, hk⟩ := thm_3_11_affIso_ctp_midpoint_pow_two (uVerts r)
    (fun w hw => uVerts_isExtremePoint r hw) B hIso hu hv
  have hfilter : (Finset.univ.filter fun w : uVerts r => w.1 ∈ carrierFinset (uVerts r) m) =
      Finset.univ := Finset.filter_eq_self.mpr fun w _ => hall_carrier w
  rw [hfilter, Finset.card_univ, Fintype.card_coe, uVerts_card r] at hk
  exact not_exists_pow_two_centralBinom hr ⟨k, hk⟩

/-- **`ctpFin` version of Repaired Corollary 3.13:** `uPolytope r` is not `AffIso` to `ctpFin B`
for any `r ≥ 2`. -/
theorem cor_3_13_hypersimplex_not_affIso_ctpFin {r : ℕ} (hr : 2 ≤ r) {d n : ℕ}
    (B : BlockConfig d n) : ¬ Nonempty (AffIso (uPolytope r) (ctpFin B)) := by
  rintro ⟨h⟩
  exact cor_3_13_hypersimplex_not_affIso_ctp hr B ⟨h.trans (ctp_affIso_ctpFin B).symm⟩

/-- **Sharp `r = 1` Counterexample Witness to unguarded `Cor 3.13`:**
At `r = 1`, `C(2, 1) = 2 = 2 ^ 1`, and `U_{1, 2}` IS affinely isomorphic to `CTP (fullBlockConfig 1 2)`
and `ctpFin (fullBlockConfig 1 2)`. -/
theorem cor_3_13_r_eq_1_counterexample :
    Nat.choose (2 * 1) 1 = 2 ^ 1 ∧
      Nonempty (AffIso (uPolytope 1) (CTP (fullBlockConfig 1 2))) ∧
      Nonempty (AffIso (uPolytope 1) (ctpFin (fullBlockConfig 1 2))) := by
  refine ⟨by decide, ?_⟩
  let B := fullBlockConfig 1 2
  let ω0 : F2Vec 1 := 0
  let ω1 : F2Vec 1 := fun _ => 1
  have hω_ne : ω0 ≠ ω1 := by intro h; exact absurd (congrFun h 0) (by decide)
  let fLin : (Fin 2 → ℚ) →ₗ[ℚ] BVec B := {
    toFun := fun x c =>
      if c.2.1 = ω0 then x 0 else x 1
    map_add' := fun x y => by ext c; dsimp; split_ifs <;> rfl
    map_smul' := fun r x => by ext c; dsimp; split_ifs <;> rfl }
  have h0mem : ω0 ∈ B.blocks 0 := by simp [B, fullBlockConfig]
  have h1mem : ω1 ∈ B.blocks 0 := by simp [B, fullBlockConfig]
  let gLin : BVec B →ₗ[ℚ] (Fin 2 → ℚ) := {
    toFun := fun y j =>
      if j = 0 then bEval B y 0 ω0 else bEval B y 0 ω1
    map_add' := fun x y => by ext j; dsimp; split_ifs <;> simp [bEval, h0mem, h1mem]
    map_smul' := fun r x => by ext j; dsimp; split_ifs <;> simp [bEval, h0mem, h1mem] }
  have hIso : AffIso (uPolytope 1) (CTP B) := by
    refine affIso_convexHull_of_gens fLin.toAffineMap gLin.toAffineMap ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, uVerts, Finset.mem_image, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at hx
      rcases hx with ⟨S, hScard, rfl⟩
      rcases Finset.card_eq_one.mp hScard with ⟨i0, rfl⟩
      let ξ : Fin 2 → F2Vec 1 := fun _ => if i0 = 0 then ω0 else ω1
      have hξT : B.IsTransversal ξ := fun _ => by simp [B, fullBlockConfig]
      have hξC : FredeKM24CyclicTransversalCore.IsCyclic ξ := by
        ext k; fin_cases k; dsimp [ξ]; simp only [Finset.sum_apply, Fin.sum_univ_two]
        fin_cases i0 <;> simp <;> decide
      refine ⟨⟨ξ, ⟨hξT, hξC⟩, ?_⟩, ?_⟩
      · ext ⟨i, ⟨ω, _⟩⟩
        have hω : ω = ω0 ∨ ω = ω1 := by
          rcases zmod2_eq_zero_or_one (ω 0) with h | h
          · left; ext k; fin_cases k; exact h
          · right; ext k; fin_cases k; exact h
        simp only [LinearMap.coe_toAffineMap, fLin, LinearMap.coe_mk, AddHom.coe_mk,
          incidenceVec, ξ]
        fin_cases i0 <;> rcases hω with rfl | rfl <;> simp [indVec, hω_ne, hω_ne.symm]
      · ext j
        simp only [gLin, fLin, LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk,
          bEval_mem B _ _ h0mem, bEval_mem B _ _ h1mem]
        fin_cases j
        · simp
        · simp [hω_ne.symm]
    · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
      have hsum := congrFun hξC 0
      simp only [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two] at hsum
      have hξ_eq : ξ 0 = ξ 1 := by
        ext k; fin_cases k
        have h' := congrArg (· + ξ 1 0) hsum
        rw [add_assoc, (by decide : ∀ x : ZMod 2, x + x = 0), add_zero, zero_add] at h'
        exact h'
      have h01 : ξ 0 = ω0 ∨ ξ 0 = ω1 := by
        rcases zmod2_eq_zero_or_one (ξ 0 0) with h | h
        · left; ext k; fin_cases k; exact h
        · right; ext k; fin_cases k; exact h
      let S : Finset (Fin 2) := if ξ 0 = ω0 then {0} else {1}
      have hS_card : S.card = 1 := by dsimp [S]; split_ifs <;> simp
      have hS_mem : indVec S ∈ uVerts 1 := Finset.mem_image_of_mem _
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩)
      have hg : gLin (incidenceVec B ξ) = indVec S := by
        ext j
        simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, bEval_mem B _ _ h0mem,
          bEval_mem B _ _ h1mem, incidenceVec, S]
        rcases h01 with h | h <;> fin_cases j <;> simp [h, hω_ne, hω_ne.symm, indVec]
      refine ⟨Finset.mem_coe.mpr (by rw [LinearMap.coe_toAffineMap, hg]; exact hS_mem), ?_⟩
      change fLin (gLin (incidenceVec B ξ)) = incidenceVec B ξ
      rw [hg]
      ext ⟨i, ⟨ω, _⟩⟩
      have hω : ω = ω0 ∨ ω = ω1 := by
        rcases zmod2_eq_zero_or_one (ω 0) with h | h
        · left; ext k; fin_cases k; exact h
        · right; ext k; fin_cases k; exact h
      have hξi : ξ i = ξ 0 := by fin_cases i <;> simp [hξ_eq]
      simp only [fLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, hξi, S]
      rcases h01 with h | h <;> rcases hω with rfl | rfl <;>
        simp [h, ω0, ω1, hω_ne, hω_ne.symm, indVec]
  exact ⟨⟨hIso⟩, ⟨hIso.trans (ctp_affIso_ctpFin B)⟩⟩

/-- Scaled standard basis vector `(if j = i then c else 0)` in `ℚ^d`. -/
private def cpUnit (d : ℕ) (c : ℚ) (i j : Fin d) : ℚ :=
  if j = i then c else 0

private theorem cpUnit_injective (d : ℕ) {c : ℚ} (hc : c ≠ 0) : Function.Injective (cpUnit d c) := by
  intro a b h
  have ha := congrFun h a
  by_contra hne
  simp [cpUnit, hne, hc] at ha

/-- Cross-polytope vertex set `{±e_i | i : Fin d}` in `ℚ^d`. -/
def crossPolyVerts (d : ℕ) : Finset (Fin d → ℚ) :=
  (Finset.univ.map ⟨cpUnit d 1, cpUnit_injective d one_ne_zero⟩) ∪
    (Finset.univ.map ⟨cpUnit d (-1), cpUnit_injective d (by norm_num)⟩)

/-- Cross-polytope `Q_d = conv{±e_i | i < d} ⊆ ℚ^d` (`Example 3.14`). -/
def crossPolytope (d : ℕ) : Set (Fin d → ℚ) :=
  convexHull ℚ (crossPolyVerts d : Set (Fin d → ℚ))

/-- Exact cardinality `(crossPolyVerts d).card = 2 * d`. -/
theorem crossPolyVerts_card (d : ℕ) : (crossPolyVerts d).card = 2 * d := by
  unfold crossPolyVerts
  rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_fin, two_mul]
  rw [Finset.disjoint_left]
  rintro x hx1 hx2
  rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
  rcases Finset.mem_map.mp hx2 with ⟨k, _, hk⟩
  have h := congrFun hk i
  by_cases hik : i = k <;> (simp [cpUnit, hik] at h; try norm_num at h)

private theorem crossPoly_sign_isExtremePoint (d : ℕ)
    (hbound : ∀ x ∈ crossPolytope d, ∀ j : Fin d, -1 ≤ x j ∧ x j ≤ 1)
    (hother_vanish : ∀ (i0 j : Fin d), i0 ≠ j → ∀ x ∈ crossPolytope d, |x i0| + |x j| ≤ 1)
    (s : ℚ) (hs1 : s = 1 ∨ s = -1) (i0 : Fin d) (hw : cpUnit d s i0 ∈ crossPolyVerts d) :
    IsExtremePoint (crossPolytope d) (cpUnit d s i0) := by
  refine ⟨subset_convexHull ℚ _ hw, fun a b t ha hb ht0 ht1 hcomb => ?_⟩
  have hi0 := congrFun hcomb i0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cpUnit, ↓reduceIte] at hi0
  have ha' := hbound a ha i0; have hb' := hbound b hb i0; have h1_pos : 0 < 1 - t := by linarith
  have hEq : a i0 = s ∧ b i0 = s := by
    rcases hs1 with rfl | rfl <;> exact ⟨by nlinarith, by nlinarith⟩
  have hother : ∀ j : Fin d, j ≠ i0 → a j = 0 ∧ b j = 0 := fun j hj => by
    have ha_abs := hother_vanish i0 j hj.symm a ha
    have hb_abs := hother_vanish i0 j hj.symm b hb
    have hsi : |s| = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    rw [hEq.1, hsi] at ha_abs; rw [hEq.2, hsi] at hb_abs
    exact ⟨abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)),
      abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))⟩
  exact ⟨funext fun j => if hj : j = i0 then by simp [cpUnit, hj, hEq.1] else by simp [cpUnit, hj, (hother j hj).1],
    funext fun j => if hj : j = i0 then by simp [cpUnit, hj, hEq.2] else by simp [cpUnit, hj, (hother j hj).2]⟩

/-- Every vertex of `crossPolyVerts d` is an extreme point of `crossPolytope d`. -/
theorem crossPolyVerts_isExtremePoint (d : ℕ) {w : Fin d → ℚ} (hw : w ∈ crossPolyVerts d) :
    IsExtremePoint (crossPolytope d) w := by
  have hbound : ∀ x ∈ crossPolytope d, ∀ j : Fin d, -1 ≤ x j ∧ x j ≤ 1 := fun x hx j => by
    let T : Set (Fin d → ℚ) := {y | -1 ≤ y j ∧ y j ≤ 1}
    have hconv : Convex ℚ T := fun a ha b hb α β hα hβ hsum => by
      simp only [T, Set.mem_ofPred_eq] at ha hb ⊢
      exact ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ha.1, hb.1],
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [ha.2, hb.2]⟩
    refine convexHull_min (fun u hu => ?_) hconv hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with h1 | h2 <;>
      rcases Finset.mem_map.mp (by assumption) with ⟨i, _, rfl⟩ <;>
      simp only [T, Set.mem_ofPred_eq, Function.Embedding.coeFn_mk, cpUnit] <;>
      by_cases hj : j = i <;> simp [hj]
  have hother_vanish : ∀ (i0 j : Fin d), i0 ≠ j → ∀ x ∈ crossPolytope d,
      |x i0| + |x j| ≤ 1 := fun i0 j hj x hx => by
    let T : Set (Fin d → ℚ) := {y | |y i0| + |y j| ≤ 1}
    have hconv : Convex ℚ T := fun u hu v hv α β hα hβ hsum => by
      simp only [T, Set.mem_ofPred_eq] at hu hv ⊢
      have htri1 := abs_add_le (α * u i0) (β * v i0)
      have htri2 := abs_add_le (α * u j) (β * v j)
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ] at htri1 htri2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [htri1, htri2, hu, hv]
    refine convexHull_min (fun u hu => ?_) hconv hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu1 | hu2 <;>
      rcases Finset.mem_map.mp (by assumption) with ⟨k, _, rfl⟩ <;>
      simp only [T, Set.mem_ofPred_eq, Function.Embedding.coeFn_mk, cpUnit] <;>
      by_cases hki : i0 = k <;> by_cases hkj : j = k <;>
        first
        | exact absurd (hki.trans hkj.symm) hj
        | (simp [hki, hkj]; try norm_num)
  rcases Finset.mem_union.mp hw with hpos | hneg
  · rcases Finset.mem_map.mp hpos with ⟨i0, _, rfl⟩
    exact crossPoly_sign_isExtremePoint d hbound hother_vanish 1 (Or.inl rfl) i0 hw
  · rcases Finset.mem_map.mp hneg with ⟨i0, _, rfl⟩
    exact crossPoly_sign_isExtremePoint d hbound hother_vanish (-1) (Or.inr rfl) i0 hw

open Classical in
/-- **Example 3.14 (`Cross-polytope`):** If `d ≥ 1` and `2 * d` is not a power of `2` (for
instance `d = 3`, `2 * 3 = 6`), then `crossPolytope d` is NOT affinely isomorphic to `CTP B`
for any binary block configuration `B`. -/
theorem ex_3_14_crossPolytope_not_affIso_ctp {d : ℕ} (hd : 1 ≤ d)
    (hnotpow : ¬ ∃ k : ℕ, 2 * d = 2 ^ k) {m n : ℕ} (B : BlockConfig m n) :
    ¬ Nonempty (AffIso (crossPolytope d) (CTP B)) := by
  rintro ⟨hIso⟩
  let i0 : Fin d := ⟨0, hd⟩
  have hp_mem : cpUnit d 1 i0 ∈ crossPolyVerts d :=
    Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
  have hm_mem : cpUnit d (-1) i0 ∈ crossPolyVerts d :=
    Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
  have hmid0 : (1 / 2 : ℚ) • (cpUnit d 1 i0 + cpUnit d (-1) i0) = 0 := by
    ext j; simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, cpUnit]; split_ifs <;> ring
  obtain ⟨k, hk⟩ := thm_3_11_affIso_ctp_midpoint_pow_two (crossPolyVerts d)
    (fun w hw => crossPolyVerts_isExtremePoint d hw) B hIso hp_mem hm_mem
  have hall : ∀ w : crossPolyVerts d,
      w.1 ∈ carrierFinset (crossPolyVerts d)
        ((1 / 2 : ℚ) • (cpUnit d 1 i0 + cpUnit d (-1) i0)) := fun ⟨w, hw⟩ => by
    rw [hmid0]
    rcases Finset.mem_union.mp hw with h1 | h2
    · rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
      have hpart : cpUnit d (-1) i ∈ crossPolyVerts d :=
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      refine ⟨hw, 1 / 2, cpUnit d (-1) i, subset_convexHull ℚ _ hpart, by norm_num, by norm_num, ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Function.Embedding.coeFn_mk, cpUnit]
      split_ifs <;> ring
    · rcases Finset.mem_map.mp h2 with ⟨i, _, rfl⟩
      have hpart : cpUnit d 1 i ∈ crossPolyVerts d :=
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      refine ⟨hw, 1 / 2, cpUnit d 1 i, subset_convexHull ℚ _ hpart, by norm_num, by norm_num, ?_⟩
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Function.Embedding.coeFn_mk, cpUnit]
      split_ifs <;> ring
  have hfilter : (Finset.univ.filter fun w : crossPolyVerts d =>
      w.1 ∈ carrierFinset (crossPolyVerts d)
        ((1 / 2 : ℚ) • (cpUnit d 1 i0 + cpUnit d (-1) i0))) = Finset.univ :=
    Finset.filter_eq_self.mpr fun w _ => hall w
  rw [hfilter, Finset.card_univ, Fintype.card_coe, crossPolyVerts_card d] at hk
  exact hnotpow ⟨k, hk⟩

/-- Concrete `d = 3` (`octahedron`, `6` vertices) non-`CTP` witness for `Example 3.14`. -/
theorem ex_3_14_crossPolytope_dim3 {m n : ℕ} (B : BlockConfig m n) :
    ¬ Nonempty (AffIso (crossPolytope 3) (CTP B)) := by
  refine ex_3_14_crossPolytope_not_affIso_ctp (by decide) ?_ B
  rintro ⟨k, hk⟩
  have hnot : ¬ (2 ^ k = 6) := by
    match k with
    | 0 | 1 | 2 => decide
    | k + 3 =>
        have h8 : 8 ≤ 2 ^ (k + 3) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  exact hnot hk.symm

/-- Canonical list of undirected edges `(u, v)` (`u < v`) of the complete graph `K_n`. -/
def completeEdges (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v =>
      if u < v then some (u, v) else none

/-- Canonical undirected edge representation `canonicalPair (a, b) := (min a b, max a b)`. -/
def canonicalPair {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a ≤ b then (a, b) else (b, a)

/-- Undirected edge list of a cycle specified by vertex order `cs : List (Fin n)`. -/
def cycleEdgeList {n : ℕ} (cs : List (Fin n)) : List (Fin n × Fin n) :=
  (cs.zip (cs.rotate 1)).map fun p => canonicalPair p.1 p.2

/-- Characteristic `{0, 1}` incidence vector of cycle `cs` over `Fin (completeEdges n).length`. -/
def tourVec {n : ℕ} (cs : List (Fin n)) : Fin (completeEdges n).length → ℚ :=
  fun e => if (let ce := completeEdges n; ce[e]) ∈ cycleEdgeList cs then 1 else 0

/-- All canonical Hamiltonian cycle vertex lists `[0, ...]` (`c[1] < c[n-1]`) for `TSP(3)`,
`TSP(4)`, and `TSP(5)` (`Example 3.15`). -/
def tspTours : (n : ℕ) → List (List (Fin n))
  | 3 => [[0, 1, 2]]
  | 4 => [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3]]
  | 5 =>
      [ [0, 1, 2, 3, 4], [0, 1, 2, 4, 3], [0, 1, 3, 2, 4], [0, 1, 3, 4, 2],
        [0, 1, 4, 2, 3], [0, 1, 4, 3, 2], [0, 2, 1, 3, 4], [0, 2, 1, 4, 3],
        [0, 2, 3, 1, 4], [0, 2, 4, 1, 3], [0, 3, 1, 2, 4], [0, 3, 2, 1, 4] ]
  | _ => []

/-- Symmetric traveling salesperson polytope `TSP(n)` for `n ∈ {3, 4, 5}` (`Example 3.15`). -/
def tspPolytope (n : ℕ) : Set (Fin (completeEdges n).length → ℚ) :=
  convexHull ℚ ((tspTours n).map tourVec).toFinset

/-- Decidable Boolean check for edge-membership of a cycle in `completeEdges 5`. -/
private def tourBit5 (cs : List (Fin 5)) (e : Fin (completeEdges 5).length) : Bool :=
  decide ((let ce := completeEdges 5; ce[e]) ∈ cycleEdgeList cs)

/-- Agreement of `tourBit5` and `tourVec` on `K_5`. -/
private theorem tourVec5_eq_bit (cs : List (Fin 5)) (e : Fin (completeEdges 5).length) :
    tourVec cs e = if tourBit5 cs e then 1 else 0 := by
  simp only [tourVec, tourBit5, decide_eq_true_eq]

/-- Exact edge counts and pairwise distinctness of all `12` tours of `TSP(5)` (`0-BB`). -/
theorem tsp5_combinatorial_facts :
    (tspTours 5).length = 12 ∧
      ((tspTours 5).map (fun cs => List.ofFn (tourBit5 cs))).Nodup ∧
      (∀ e : Fin (completeEdges 5).length,
        ((tspTours 5).map (fun cs => if tourBit5 cs e then (1 : ℕ) else 0)).sum = 6) ∧
      (∀ e : Fin (completeEdges 5).length,
        (tourBit5 [0, 1, 2, 3, 4] e && !tourBit5 [0, 2, 4, 1, 3] e) ||
          (!tourBit5 [0, 1, 2, 3, 4] e && tourBit5 [0, 2, 4, 1, 3] e) = true) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- `TSP(3)` has a single Hamiltonian tour and is affinely isomorphic to `CTP (fullBlockConfig 1 1)`. -/
theorem tsp3_affIso_ctpFin :
    Nonempty (AffIso (tspPolytope 3) (ctpFin (fullBlockConfig 1 1))) := by
  have h1 : tspPolytope 3 = {tourVec ([0, 1, 2] : List (Fin 3))} := by
    unfold tspPolytope tspTours
    simp [List.map, List.toFinset_cons, List.toFinset_nil, convexHull_singleton]
  have hct : CT (fullBlockConfig 1 1) = {fun _ => 0} := by
    ext ξ
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [Set.mem_singleton_iff]
      ext i k; fin_cases i; fin_cases k
      simpa [FredeKM24CyclicTransversalCore.IsCyclic] using congrFun h.2 0
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact ⟨fun i => by simp [fullBlockConfig],
        by ext k; simp⟩
  have h2 : CTP (fullBlockConfig 1 1) = {incidenceVec (fullBlockConfig 1 1) (fun _ => 0)} := by
    unfold CTP; rw [hct, Set.image_singleton, convexHull_singleton]
  let f : (Fin (completeEdges 3).length → ℚ) →ᵃ[ℚ] BVec (fullBlockConfig 1 1) :=
    AffineMap.const ℚ _ (incidenceVec (fullBlockConfig 1 1) (fun _ => 0))
  let g : BVec (fullBlockConfig 1 1) →ᵃ[ℚ] (Fin (completeEdges 3).length → ℚ) :=
    AffineMap.const ℚ _ (tourVec ([0, 1, 2] : List (Fin 3)))
  have hIso : AffIso (tspPolytope 3) (CTP (fullBlockConfig 1 1)) := by
    refine ⟨f, g, ?_, ?_⟩
    · intro x hx; rw [h1, Set.mem_singleton_iff] at hx; subst hx
      refine ⟨by rw [h2]; exact Set.mem_singleton _, rfl⟩
    · intro y hy; rw [h2, Set.mem_singleton_iff] at hy; subst hy
      refine ⟨by rw [h1]; exact Set.mem_singleton _, rfl⟩
  exact ⟨hIso.trans (ctp_affIso_ctpFin _)⟩

/-- `TSP(4)` has `3` distinct tours forming a `2`-simplex, hence is affinely isomorphic to a `CTP`
(`3`-element block configuration `{ (0,0), (1,0), (0,1) }^2` in `𝔽₂²`). -/
theorem tsp4_affIso_ctpFin :
    ∃ (B : BlockConfig 2 2), Nonempty (AffIso (tspPolytope 4) (ctpFin B)) := by
  let v0 : F2Vec 2 := 0
  let v1 : F2Vec 2 := ![1, 0]
  let v2 : F2Vec 2 := ![0, 1]
  have h01 : v0 ≠ v1 := by intro h; exact absurd (congrFun h 0) (by decide)
  have h02 : v0 ≠ v2 := by intro h; exact absurd (congrFun h 1) (by decide)
  have h12 : v1 ≠ v2 := by intro h; exact absurd (congrFun h 0) (by decide)
  let B : BlockConfig 2 2 := {
    blocks := fun _ => {v0, v1, v2}
    nonempty := fun _ => ⟨v0, by simp⟩ }
  refine ⟨B, ?_⟩
  let t0 : Fin (completeEdges 4).length → ℚ := tourVec [0, 1, 2, 3]
  let t1 : Fin (completeEdges 4).length → ℚ := tourVec [0, 1, 3, 2]
  let t2 : Fin (completeEdges 4).length → ℚ := tourVec [0, 2, 1, 3]
  have hdiff : ∃ e1 e2 : Fin (completeEdges 4).length,
      (t0 e1 = 1 ∧ t1 e1 = 0 ∧ t2 e1 = 1) ∧
      (t0 e2 = 1 ∧ t1 e2 = 1 ∧ t2 e2 = 0) := by
    have hcheck : ∃ e1 e2 : Fin (completeEdges 4).length,
        (decide ((let ce := completeEdges 4; ce[e1]) ∈ cycleEdgeList ([0, 1, 2, 3] : List (Fin 4))) = true ∧
         decide ((let ce := completeEdges 4; ce[e1]) ∈ cycleEdgeList ([0, 1, 3, 2] : List (Fin 4))) = false ∧
         decide ((let ce := completeEdges 4; ce[e1]) ∈ cycleEdgeList ([0, 2, 1, 3] : List (Fin 4))) = true) ∧
        (decide ((let ce := completeEdges 4; ce[e2]) ∈ cycleEdgeList ([0, 1, 2, 3] : List (Fin 4))) = true ∧
         decide ((let ce := completeEdges 4; ce[e2]) ∈ cycleEdgeList ([0, 1, 3, 2] : List (Fin 4))) = true ∧
         decide ((let ce := completeEdges 4; ce[e2]) ∈ cycleEdgeList ([0, 2, 1, 3] : List (Fin 4))) = false) := by
      decide
    rcases hcheck with ⟨e1, e2, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩⟩
    exact ⟨e1, e2,
      ⟨by dsimp only [t0, tourVec]; exact ite_eq_left_iff.mpr fun h => absurd (of_decide_eq_true a1) h,
       by dsimp only [t1, tourVec]; exact ite_eq_right_iff.mpr fun h => absurd h (of_decide_eq_false a2),
       by dsimp only [t2, tourVec]; exact ite_eq_left_iff.mpr fun h => absurd (of_decide_eq_true a3) h⟩,
      ⟨by dsimp only [t0, tourVec]; exact ite_eq_left_iff.mpr fun h => absurd (of_decide_eq_true b1) h,
       by dsimp only [t1, tourVec]; exact ite_eq_left_iff.mpr fun h => absurd (of_decide_eq_true b2) h,
       by dsimp only [t2, tourVec]; exact ite_eq_right_iff.mpr fun h => absurd h (of_decide_eq_false b3)⟩⟩
  rcases hdiff with ⟨e1, e2, ⟨ht01, ht11, ht21⟩, ⟨ht02, ht12, ht22⟩⟩
  let f : (Fin (completeEdges 4).length → ℚ) →ᵃ[ℚ] BVec B := {
    toFun := fun x c =>
      let lam1 := 1 - x e1; let lam2 := 1 - x e2
      if c.2.1 = v0 then 1 - lam1 - lam2 else if c.2.1 = v1 then lam1 else lam2
    linear := {
      toFun := fun x c =>
        let lam1 := -x e1; let lam2 := -x e2
        if c.2.1 = v0 then -lam1 - lam2 else if c.2.1 = v1 then lam1 else lam2
      map_add' := fun x y => by ext c; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r x => by ext c; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
    map_vadd' := fun v x => by
      ext c; simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> ring }
  have h0m : v0 ∈ B.blocks 0 := by simp [B]
  have h1m : v1 ∈ B.blocks 0 := by simp [B]
  have h2m : v2 ∈ B.blocks 0 := by simp [B]
  let gLin : BVec B →ₗ[ℚ] (Fin (completeEdges 4).length → ℚ) := {
    toFun := fun y => y ⟨0, ⟨v0, h0m⟩⟩ • t0 + y ⟨0, ⟨v1, h1m⟩⟩ • t1 + y ⟨0, ⟨v2, h2m⟩⟩ • t2
    map_add' := fun x y => by ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    map_smul' := fun r x => by ext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let xi0 : Fin 2 → F2Vec 2 := fun _ => v0
  let xi1 : Fin 2 → F2Vec 2 := fun _ => v1
  let xi2 : Fin 2 → F2Vec 2 := fun _ => v2
  have hxi0 : xi0 ∈ CT B := ⟨fun _ => by simp only [B, Finset.mem_insert]; exact Or.inl rfl, by
    ext k; fin_cases k <;> simp only [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two, xi0, v0] <;> decide⟩
  have hxi1 : xi1 ∈ CT B := ⟨fun _ => by simp only [B, Finset.mem_insert]; exact Or.inr (Or.inl rfl), by
    ext k; fin_cases k <;> simp only [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two, xi1, v1] <;> decide⟩
  have hxi2 : xi2 ∈ CT B := ⟨fun _ => by
    simp only [B, Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl), by
    ext k; fin_cases k <;> simp only [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two, xi2, v2] <;> decide⟩
  have hft0 : f t0 = incidenceVec B xi0 := by
    ext ⟨i, ⟨ω, hω⟩⟩; simp only [f, AffineMap.coe_mk, incidenceVec, xi0, ht01, ht02]
    rcases (by simpa [B] using hω : ω = v0 ∨ ω = v1 ∨ ω = v2) with rfl | rfl | rfl <;> split_ifs <;>
      first | (norm_num; done) | exact absurd rfl (by assumption) |
        exact absurd (by assumption) h01 | exact absurd (by assumption) h01.symm |
        exact absurd (by assumption) h02 | exact absurd (by assumption) h02.symm
  have hft1 : f t1 = incidenceVec B xi1 := by
    ext ⟨i, ⟨ω, hω⟩⟩; simp only [f, AffineMap.coe_mk, incidenceVec, xi1, ht11, ht12]
    rcases (by simpa [B] using hω : ω = v0 ∨ ω = v1 ∨ ω = v2) with rfl | rfl | rfl <;> split_ifs <;>
      first | (norm_num; done) | exact absurd rfl (by assumption) |
        exact absurd (by assumption) h01 | exact absurd (by assumption) h01.symm |
        exact absurd (by assumption) h02 | exact absurd (by assumption) h02.symm |
        exact absurd (by assumption) h12 | exact absurd (by assumption) h12.symm
  have hft2 : f t2 = incidenceVec B xi2 := by
    ext ⟨i, ⟨ω, hω⟩⟩; simp only [f, AffineMap.coe_mk, incidenceVec, xi2, ht21, ht22]
    rcases (by simpa [B] using hω : ω = v0 ∨ ω = v1 ∨ ω = v2) with rfl | rfl | rfl <;> split_ifs <;>
      first | (norm_num; done) | exact absurd rfl (by assumption) |
        exact absurd (by assumption) h01 | exact absurd (by assumption) h01.symm |
        exact absurd (by assumption) h02 | exact absurd (by assumption) h02.symm |
        exact absurd (by assumption) h12 | exact absurd (by assumption) h12.symm
  have hgt0 : gLin (incidenceVec B xi0) = t0 := by
    ext e; simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, xi0, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h => absurd h h01), ite_eq_right_iff.mpr (fun h => absurd h h02)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]
  have hgt1 : gLin (incidenceVec B xi1) = t1 := by
    ext e; simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, xi1]
    split_ifs <;> first | (simp only [one_smul, zero_smul, add_zero, zero_add]; done) |
      exact absurd (by assumption) h01 | exact absurd (by assumption) h01.symm
  have hgt2 : gLin (incidenceVec B xi2) = t2 := by
    ext e; simp only [gLin, LinearMap.coe_mk, AddHom.coe_mk, incidenceVec, xi2]
    split_ifs <;> first | (simp only [one_smul, zero_smul, add_zero, zero_add]; done) |
      exact absurd (by assumption) h02 | exact absurd (by assumption) h02.symm |
      exact absurd (by assumption) h12 | exact absurd (by assumption) h12.symm
  have hIso : AffIso (tspPolytope 4) (CTP B) := by
    refine affIso_convexHull_of_gens f gLin.toAffineMap ?_ ?_
    · intro x hx; rcases (by simpa [tspTours, t0, t1, t2] using hx : x = t0 ∨ x = t1 ∨ x = t2) with
        rfl | rfl | rfl
      · exact ⟨⟨xi0, hxi0, hft0.symm⟩, by simpa [hft0] using hgt0⟩
      · exact ⟨⟨xi1, hxi1, hft1.symm⟩, by simpa [hft1] using hgt1⟩
      · exact ⟨⟨xi2, hxi2, hft2.symm⟩, by simpa [hft2] using hgt2⟩
    · rintro _ ⟨ξ, ⟨hξT, hξC⟩, rfl⟩
      have hξ_eq : ξ 0 = ξ 1 := by
        ext k; have hc := congrFun hξC k; simp only [Finset.sum_apply, Pi.zero_apply, Fin.sum_univ_two] at hc
        have := congrArg (· + ξ 1 k) hc
        rw [add_assoc, (by decide : ∀ x : ZMod 2, x + x = 0), add_zero, zero_add] at this; exact this
      have hmem4 : ∀ t, (t = t0 ∨ t = t1 ∨ t = t2) →
          t ∈ ((((tspTours 4).map tourVec).toFinset : Set _)) := fun t ht => by simpa [tspTours, t0, t1, t2] using ht
      rcases (by simpa [B] using hξT 0 : ξ 0 = v0 ∨ ξ 0 = v1 ∨ ξ 0 = v2) with h0 | h1 | h2
      · rw [show ξ = xi0 from funext fun i => by fin_cases i; exact h0; exact hξ_eq.symm.trans h0]
        exact ⟨by rw [LinearMap.coe_toAffineMap, hgt0]; exact hmem4 t0 (Or.inl rfl),
          by change f (gLin (incidenceVec B xi0)) = incidenceVec B xi0; rw [hgt0, hft0]⟩
      · rw [show ξ = xi1 from funext fun i => by fin_cases i; exact h1; exact hξ_eq.symm.trans h1]
        exact ⟨by rw [LinearMap.coe_toAffineMap, hgt1]; exact hmem4 t1 (Or.inr (Or.inl rfl)),
          by change f (gLin (incidenceVec B xi1)) = incidenceVec B xi1; rw [hgt1, hft1]⟩
      · rw [show ξ = xi2 from funext fun i => by fin_cases i; exact h2; exact hξ_eq.symm.trans h2]
        exact ⟨by rw [LinearMap.coe_toAffineMap, hgt2]; exact hmem4 t2 (Or.inr (Or.inr rfl)),
          by change f (gLin (incidenceVec B xi2)) = incidenceVec B xi2; rw [hgt2, hft2]⟩
  exact ⟨hIso.trans (ctp_affIso_ctpFin B)⟩

private theorem half_xor_bits (b1 b2 : Bool)
    (h : (b1 && !b2) || (!b1 && b2) = true) :
    (1 / 2 : ℚ) * ((if b1 = true then 1 else 0) + (if b2 = true then 1 else 0)) = 1 / 2 := by
  cases b1 <;> cases b2 <;> simp at h ⊢

private theorem sum_cast_ite_bool {α : Type*} (l : List α) (p : α → Bool) :
    (l.map fun x => if p x then (1 : ℚ) else 0).sum =
      ((l.map fun x => if p x then (1 : ℕ) else 0).sum : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      cases p a <;> simp

private theorem tsp5_tourVec_sum (e : Fin (completeEdges 5).length) :
    ((tspTours 5).map fun cs => tourVec cs e).sum = 6 := by
  have hcongr : ((tspTours 5).map fun cs => tourVec cs e).sum =
      ((tspTours 5).map fun cs => if tourBit5 cs e then (1 : ℚ) else 0).sum := by
    congr 1; exact List.map_congr_left fun cs _ => tourVec5_eq_bit cs e
  rw [hcongr, sum_cast_ite_bool (tspTours 5) (fun cs => tourBit5 cs e),
    tsp5_combinatorial_facts.2.2.1 e]
  norm_num

private theorem tsp5_verts_sum (hn : ((tspTours 5).map tourVec).Nodup) :
    (∑ w ∈ ((tspTours 5).map tourVec).toFinset, w) = fun _ => 6 := by
  ext e
  rw [Finset.sum_apply, List.sum_toFinset _ hn, List.map_map]
  exact tsp5_tourVec_sum e

/-- **Example 3.15 (`TSP(5)` non-`CTP` theorem, `0-BB`):**
`tspPolytope 5` has `12` extreme-point tours whose average equals `(1 / 2) • (v_C₁ + v_C₂)` for the
two disjoint cycles `C₁ = (0,1,2,3,4)` and `C₂ = (0,2,4,1,3)`. Since `12` is not a power of `2`,
`tspPolytope 5` is NOT affinely isomorphic to `CTP B` (nor `ctpFin B`) for any block
configuration `B`. -/
theorem ex_3_15_tsp5_not_affIso_ctp {d n : ℕ} (B : BlockConfig d n) :
    ¬ Nonempty (AffIso (tspPolytope 5) (CTP B)) := by
  rintro ⟨hIso⟩
  let V := ((tspTours 5).map tourVec).toFinset
  have hfacts := tsp5_combinatorial_facts
  have hmap_nodup : ((tspTours 5).map tourVec).Nodup := by
    refine List.Nodup.of_map (fun v => List.ofFn fun e => decide (v e = 1)) ?_
    convert hfacts.2.1 using 1
    rw [List.map_map]
    refine List.map_congr_left fun cs _ => ?_
    ext i
    simp [tourVec, tourBit5]
  have hV_card : V.card = 12 := by
    rw [List.toFinset_card_of_nodup hmap_nodup, List.length_map, hfacts.1]
  have hExt : ∀ w ∈ V, IsExtremePoint (convexHull ℚ (V : Set _)) w := fun w hw => by
    refine zero_one_mem_isExtremePoint (I := Fin (completeEdges 5).length)
      (V : Set _) ?_ (Finset.mem_coe.mpr hw) ?_
    · intro u hu e
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map, V] at hu
      rcases hu with ⟨cs, _, rfl⟩
      unfold tourVec; split_ifs <;> norm_num
    · intro e
      simp only [List.mem_toFinset, List.mem_map, V] at hw
      rcases hw with ⟨cs, _, rfl⟩
      unfold tourVec; split_ifs <;> simp
  let C1 : List (Fin 5) := [0, 1, 2, 3, 4]
  let C2 : List (Fin 5) := [0, 2, 4, 1, 3]
  have hu : tourVec C1 ∈ V := List.mem_toFinset.mpr (List.mem_map.mpr ⟨C1, by simp [tspTours, C1], rfl⟩)
  have hv : tourVec C2 ∈ V := List.mem_toFinset.mpr (List.mem_map.mpr ⟨C2, by simp [tspTours, C2], rfl⟩)
  let m := (1 / 2 : ℚ) • (tourVec C1 + tourVec C2)
  have hm_half : m = fun _ => 1 / 2 := by
    ext e
    simp only [m, Pi.smul_apply, Pi.add_apply, smul_eq_mul, tourVec5_eq_bit]
    exact half_xor_bits (tourBit5 C1 e) (tourBit5 C2 e) (hfacts.2.2.2 e)
  have hsum_V : (∑ w ∈ V, w) = fun _ => 6 := tsp5_verts_sum hmap_nodup
  have hall_carrier : ∀ w : V, w.1 ∈ carrierFinset V m := fun ⟨w, hw⟩ => by
    let V' := V.erase w
    have hV'_card : V'.card = 11 := by rw [Finset.card_erase_of_mem hw, hV_card]
    let z : Fin (completeEdges 5).length → ℚ :=
      (1 / 11 : ℚ) • ∑ u ∈ V', u
    have hz_mem : z ∈ convexHull ℚ (V : Set _) := by
      have hw11 : V'.sum (fun _ => (1 / 11 : ℚ)) = 1 := by
        simp [hV'_card]
      have hcm : V'.centerMass (fun _ => (1 / 11 : ℚ)) id = z := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw11, ← Finset.smul_sum]
        rfl
      rw [← hcm]
      exact Finset.centerMass_mem_convexHull _ (fun _ _ => by norm_num) (by rw [hw11]; norm_num)
        fun u hu => Finset.mem_coe.mpr (Finset.mem_of_mem_erase hu)
    refine ⟨hw, 1 / 12, z, hz_mem, by norm_num, by norm_num, ?_⟩
    ext e
    have hsplit : w e + ∑ u ∈ V', u e = 6 := by
      have hs := congrFun hsum_V e
      rw [Finset.sum_apply] at hs
      rw [Finset.add_sum_erase V (fun u => u e) hw]
      exact hs
    have hcomb := congrFun hm_half e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z, Finset.sum_apply] at hcomb ⊢
    linarith
  obtain ⟨k, hk⟩ := thm_3_11_affIso_ctp_midpoint_pow_two V hExt B hIso hu hv
  classical
  have hfilter : (Finset.univ.filter fun w : V => w.1 ∈ carrierFinset V m) = Finset.univ :=
    Finset.filter_eq_self.mpr fun w _ => hall_carrier w
  rw [hfilter, Finset.card_univ, Fintype.card_coe, hV_card] at hk
  have hnot : ¬ (2 ^ k = 12) := by
    match k with
    | 0 | 1 | 2 | 3 => decide
    | k + 4 =>
        have h16 : 16 ≤ 2 ^ (k + 4) := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
  exact hnot hk.symm

/-- **`ctpFin` version of `Example 3.15`:** `tspPolytope 5` is not `AffIso` to `ctpFin B` for any
block configuration `B`. -/
theorem ex_3_15_tsp5_not_affIso_ctpFin {d n : ℕ} (B : BlockConfig d n) :
    ¬ Nonempty (AffIso (tspPolytope 5) (ctpFin B)) := by
  rintro ⟨h⟩
  exact ex_3_15_tsp5_not_affIso_ctp B ⟨h.trans (ctp_affIso_ctpFin B).symm⟩

end PNP.FredeKM24CGRankAndKummerCore
