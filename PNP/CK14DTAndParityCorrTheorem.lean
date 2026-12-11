/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CK14SharpSATCountTheorem
import PNP.Zwick91FourNCircuitLowerBoundTheorem
import PNP.XORCommFourierSparsityCore

/-!
# Chen–Kabanets (2014) `U_2` Decision-Tree Conversion, Parity Correlation, & Fourier Concentration

Formalizes the `U_2` decision-tree, parity-correlation, DNF-compression, and Fourier degree-tail
results from Sections 3.3–3.4 of Ruiwen Chen and Valentine Kabanets, *Correlation Bounds and `#SAT`
Algorithms for Small Linear-Size Circuits* (ECCC Report No. 184, 2014,
`https://eccc.weizmann.ac.il/report/2014/184/`; COCOON 2015, LNCS pp. 211–222,
`https://doi.org/10.1007/978-3-319-21398-9_17`; *Theoretical Computer Science* 654, pp. 2–10,
2016, `https://doi.org/10.1016/j.tcs.2016.05.005`):

1. **Twig Expansion & Chernoff-Free `27 < 32` Potential (`Lemma 3.6`, `Section 1`):**
   - Compiles parity-free `GenPDT Bool` trees into standard Boolean query trees `QueryDT n Bool`
     (`genPDTToQueryDT`), expanding each `AND`-type twig into two variable queries while
     duplicating only the `good` subtree (`2` copies of `good` and `1` of `bad`).
   - Proves the reusable `27 < 32` potential theorem (`buildGenPDT_expandedLeaves_le_prob`) via
     `3 ≤ 2 ^ (5 / 3)` (`two_rpow_five_thirds_ge_three`), establishing **`Lemma 3.6`**
     (`ck14_lemma3_6_u2_to_dt`): every well-formed `U_2` circuit `C` of size `s < 3n` is
     computed by a non-redundant `QueryDT n Bool` with at most `3 * 2 ^ (n - (3n - s)^2 / (135n))`
     leaves.
2. **Decision-Tree Parity Correlation (`Lemma 3.7`), `Theorem 3.8`, & Near-Tightness (`Section 2`):**
   - Proves **`Lemma 3.7`** (`ck14_lemma3_7_dt_parity_corr`): every `QueryDT n Bool` has
     correlation at most `dtLeaves t / 2^n` with `PARITY_n`, with no redundancy restrictions.
   - Combines `Lemmas 3.6` and `3.7` to prove **`Theorem 3.8`** (`ck14_thm3_8_u2_parity_corr`):
     every `U_2` circuit of size `s < 3n` has correlation at most `3 * 2 ^ (-(3n - s)^2 / (135n))`
     with `PARITY_n`, together with linear (`3n - ε n`) and sublinear (`3n - d`) regimes.
   - Constructs the explicit `U_2` family `approxParityU2Circuit n l` (`size = 3n - 2l - 1 < 3n - 2l`)
     achieving exact correlation `2 ^ (-(l - 1)) ≥ 2 ^ (-l)` with `PARITY_n`
     (`ck14_u2_parity_near_tightness`).
3. **DNF Compression (`Corollary 3.10`) & Parseval Fourier Degree Tail (`Corollary 3.11`, `Section 3`):**
   - Converts `QueryDT` paths into syntactic DNF (`queryDTToDNF`), proving **`Corollary 3.10`**
     (`ck14_cor3_10_u2_to_dnf`: width `≤ n`, term count `≤ 3 * 2 ^ (n - (3n - s)^2 / (135n))`).
   - Proves Fourier degree cutoff for bounded-depth `QueryDT` and derives **`Corollary 3.11`**
     (`ck14_cor3_11_u2_fourier_tail`, with the missing `U_2` hypothesis explicitly restored):
     the Fourier mass above degree `n - (3n - s)^2 / (270n)` is at most
     `24 * 2 ^ (-(3n - s)^2 / (270n))`.
   - Witnesses that dropping the `U_2` restriction makes `Corollary 3.11` false over `B_2`:
     `parityB2Circuit` has size `n - 1 < 3n` yet places 100% of its Fourier mass (`= 1`) on the
     top degree `n` (`ck14_parityB2_fourier_counterexample`).
-/

namespace PNP.CK14DTAndParityCorrTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore
  (QueryDT dtDepth dtLeaves dtLeaves_pos dtLeaves_le_two_pow_dtDepth dtComputeFn HasDTDepth)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod f2Dot f2Dot_comm f2Dot_zero_left f2Dot_xor_right
    f2Dot_unit_left f2Dot_unit_right walshSignF walshSignF_xor walshCharF walshCharF_mul_left
    fourierCoeff fourierCoeff_add fourierCoeff_sub fourierCoeff_smul fourierCoeff_const
    fourierCoeff_walshChar parseval_identity boolSign parseval_boolSign)
open PNP.NearMaxCircuitAndLinearBounds
  (B2Op B2Gate B2Out B2Circuit Word evalB2Gates evalB2Gates_length evalB2Gates_append
    evalB2Gates_prefix padInput padInput_eq_self padInput_length lookup_append_left_lt
    lookup_append_singleton_eq setBit parity)
open PNP.Zwick91
  (parityU2GatesAux parityU2GatesAux_length parityU2GatesAux_isU2 parityU2GatesAux_wf
    parityU2GatesAux_eval U2Circuit parityB2Circuit parityB2Circuit_spec
    evalB2Gates_append_singleton orOp_isU2 eval_orOp parity_take_succ)
open PNP.CK14GateElimSubstCore
  (opBadVal opGoodVal activeVars activeVarCount activeVarCount_le_varCount
    activeVarCount_drop_one activeVarCount_drop_two mem_activeVars_iff mu mu_literal
    simplifyCK14 simplifyCK14_spec)
open PNP.CK14GateElimShrinkCore
  (B2StepLabel applyStep u2ShrinkLabel? ck14_lemma3_1_u2_shrink)
open PNP.CK14SharpSATCountTheorem
  (U2ShrinkInv u2TraceStep runCircuitTrace
    ck14_lemma3_3_u2_concentration GenPDT GenPDT.eval GenPDT.leaves
    assignToWord assignToWord_length getD_assignToWord lookup_assignToWord
    Subcube FreshTree freshTree_eval_congr subcube_univ subcube_card_eq subcube_var_split
    b2op_and_eval_iff exhaustActiveVars exhaustActiveVars_leaves buildGenPDT
    u2SharpSATTree u2Tree_fresh_and_eval probEvent_cons_unif real_exp_neg_le_two_rpow_neg)
open PNP.IK10MomentMethodChernoffCore
  (ProbDist unifProbDist probEvent expect probEvent_nonneg)

/-! ## Section 1: Twig Expansion, `27 < 32` Potential, & `U_2`-to-`QueryDT` (`Lemma 3.6`) -/

section U2ToQueryDT

/-- Predicate asserting that no internal node of `T : GenPDT α` carries a `.parity` label. -/
def genPDTNoParity {α : Type} : GenPDT α → Prop
  | .leaf _ => True
  | .branch (.parity _ _) _ => False
  | .branch _ k => ∀ b : Bool, genPDTNoParity (k b)

private theorem exhaustActiveVars_noParity (D : B2Circuit) (assign : Word) (vs : List Nat) :
    genPDTNoParity (exhaustActiveVars D assign vs) := by
  induction vs generalizing assign with
  | nil => trivial
  | cons v vs ih =>
      intro b
      exact ih (setBit assign v b)

/-- `buildGenPDT` produces a parity-free `GenPDT` whenever `stepLbl` never emits `.parity`. -/
theorem buildGenPDT_noParity (stepLbl : B2Circuit → Option B2StepLabel)
    (hnopar : ∀ D f p, stepLbl D ≠ some (.parity f p)) :
    ∀ (d : Nat) (D : B2Circuit), genPDTNoParity (buildGenPDT stepLbl d D)
  | 0, D => exhaustActiveVars_noParity D _ _
  | d + 1, D => by
      dsimp only [buildGenPDT]
      cases hsl : stepLbl D with
      | none => cases D.out <;> trivial
      | some lbl =>
          cases lbl with
          | var i => intro b; exact buildGenPDT_noParity stepLbl hnopar d (applyStep D (.var i) b)
          | twig op i j =>
              intro b; exact buildGenPDT_noParity stepLbl hnopar d (applyStep D (.twig op i j) b)
          | parity f p => exact absurd hsl (hnopar D f p)

/-- `u2ShrinkLabel?` never returns a `.parity` label. -/
theorem u2ShrinkLabel_ne_parity (C : B2Circuit) (f : PNP.CK14GateElimSubstCore.XorForm)
    (p : Nat) :
    u2ShrinkLabel? C ≠ some (.parity f p) := by
  dsimp only [u2ShrinkLabel?]
  split_ifs
  · cases C.out <;> simp
  · cases (List.range C.varCount).find? _ with
    | some _ => simp
    | none => cases C.gates[0]? <;> simp

/-- Every `u2SharpSATTree k C` is parity-free. -/
theorem u2SharpSATTree_noParity (k : Nat) (C : B2Circuit) :
    genPDTNoParity (u2SharpSATTree k C) :=
  buildGenPDT_noParity u2ShrinkLabel? (fun D _ _ => u2ShrinkLabel_ne_parity D _ _) _ _

/-- Expand a `GenPDT Bool` into a Boolean query decision tree `QueryDT n Bool`, replacing each
`.twig op i j` with a depth-2 variable tree (`2` copies of `good`, `1` of `bad`). -/
def genPDTToQueryDT (n : Nat) : GenPDT Bool → QueryDT n Bool
  | .leaf v => .leaf v
  | .branch (.var i) k =>
      if hi : i < n then
        .branch ⟨i, hi⟩ (fun b => genPDTToQueryDT n (k b))
      else
        .leaf false
  | .branch (.twig op i j) k =>
      if hij : i < n ∧ j < n then
        let fixL := op.andFixLeftVal
        let fixR := op.andFixRightVal
        let good := opGoodVal op
        let bad := opBadVal op
        .branch ⟨i, hij.1⟩ (fun bi =>
          if bi == fixL then genPDTToQueryDT n (k good)
          else .branch ⟨j, hij.2⟩ (fun bj =>
            if bj == fixR then genPDTToQueryDT n (k good)
            else genPDTToQueryDT n (k bad)))
      else
        .leaf false
  | .branch (.parity _ _) _ => .leaf false

/-- Non-redundancy invariant on `QueryDT n α`: every queried variable along a path lies in `S`
and is erased from `S` in both children. -/
def FreshQueryDT {n : Nat} {α : Type} : Finset (Fin n) → QueryDT n α → Prop
  | _, .leaf _ => True
  | S, .branch q ch => q ∈ S ∧ ∀ b : Bool, FreshQueryDT (S.erase q) (ch b)

/-- Monotonicity of `FreshQueryDT` under enlarging the allowed coordinate set `S`. -/
theorem freshQueryDT_mono {n : Nat} {α : Type} {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    ∀ {t : QueryDT n α}, FreshQueryDT S₁ t → FreshQueryDT S₂ t
  | .leaf _, _ => trivial
  | .branch q _, ⟨hq, hch⟩ =>
      ⟨hsub hq, fun b => freshQueryDT_mono (Finset.erase_subset_erase q hsub) (hch b)⟩

/-- Two inputs agreeing on `S` evaluate identically on any `FreshQueryDT S t`. -/
theorem freshQueryDT_eval_congr {n : Nat} {α : Type} :
    ∀ {S : Finset (Fin n)} {t : QueryDT n α}, FreshQueryDT S t →
      ∀ {x₁ x₂ : Assignment n}, (∀ j ∈ S, x₁ j = x₂ j) → t.eval x₁ = t.eval x₂
  | _, .leaf _, _, _, _, _ => rfl
  | S, .branch q ch, ⟨hq, hch⟩, x₁, x₂, heq => by
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      rw [heq q hq]
      exact freshQueryDT_eval_congr (hch (x₂ q)) fun j hj => heq j (Finset.erase_subset _ _ hj)

/-- Any `FreshQueryDT S t` has query depth at most `S.card`. -/
theorem dtDepth_le_card_of_fresh {n : Nat} {α : Type} :
    ∀ {S : Finset (Fin n)} {t : QueryDT n α}, FreshQueryDT S t → dtDepth t ≤ S.card
  | _, .leaf _, _ => Nat.zero_le _
  | S, .branch q ch, ⟨hq, hch⟩ => by
      have ihf := dtDepth_le_card_of_fresh (hch false)
      have iht := dtDepth_le_card_of_fresh (hch true)
      have hcard : (S.erase q).card + 1 = S.card := Finset.card_erase_add_one hq
      dsimp only [dtDepth]
      omega

private theorem bool_eq_not_of_ne_dt {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem b2op_and_twig_eval {op : B2Op} (hand : op.isAndType = true) (bi bj : Bool) :
    op.eval bi bj =
      if bi == op.andFixLeftVal then opGoodVal op
      else if bj == op.andFixRightVal then opGoodVal op
      else opBadVal op := by
  rcases op with ⟨a, b, c, d⟩
  revert hand
  cases a <;> cases b <;> cases c <;> cases d <;> cases bi <;> cases bj <;> decide

/-- Correctness and non-redundancy of `genPDTToQueryDT` on any parity-free `FreshTree`. -/
theorem genPDTToQueryDT_spec {n : Nat} :
    ∀ {S : Finset (Fin n)} {T : GenPDT Bool}, FreshTree n S T → genPDTNoParity T →
      FreshQueryDT S (genPDTToQueryDT n T) ∧
      ∀ x : Assignment n, (genPDTToQueryDT n T).eval x = T.eval (assignToWord x)
  | _, .leaf v, _, _ => ⟨trivial, fun _ => rfl⟩
  | S, .branch (.var i) k, ⟨hwf, helim, _, hch⟩, hnp => by
      obtain ⟨hi, hiS⟩ := helim i List.mem_cons_self
      let fi : Fin n := ⟨i, hi⟩
      let E : Finset (Fin n) := S.filter fun j => j.val ∈ [i]
      have hsub : S \ E ⊆ S.erase fi := by
        intro j hj
        obtain ⟨hjS, hne⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_erase.mpr ⟨fun heq => hne ?_, hjS⟩
        simp only [E, Finset.mem_filter, List.mem_singleton]
        exact ⟨hjS, congrArg Fin.val heq⟩
      have hF := genPDTToQueryDT_spec (hch false) (hnp false)
      have hT := genPDTToQueryDT_spec (hch true) (hnp true)
      have hfr : FreshQueryDT S (genPDTToQueryDT n (.branch (.var i) k)) := by
        dsimp only [genPDTToQueryDT]
        split_ifs
        refine ⟨hiS, fun b => ?_⟩
        cases b
        · exact freshQueryDT_mono hsub hF.1
        · exact freshQueryDT_mono hsub hT.1
      refine ⟨hfr, fun x => ?_⟩
      dsimp only [genPDTToQueryDT]
      split_ifs
      dsimp only [PNP.QueryTFNP.QueryDT.eval, GenPDT.eval, B2StepLabel.eval]
      rw [getD_assignToWord x ⟨i, hi⟩]
      cases x ⟨i, hi⟩
      · exact hF.2 x
      · exact hT.2 x
  | S, .branch (.twig op i j) k, ⟨hwf, helim, _, hch⟩, hnp => by
      obtain ⟨hand, hi, hj, hij⟩ := hwf
      obtain ⟨_, hiS⟩ := helim i List.mem_cons_self
      obtain ⟨_, hjS⟩ := helim j (List.mem_cons_of_mem _ List.mem_cons_self)
      let fi : Fin n := ⟨i, hi⟩
      let fj : Fin n := ⟨j, hj⟩
      have hfij : fi ≠ fj := fun h => hij (congrArg Fin.val h)
      let E : Finset (Fin n) := S.filter fun q => q.val ∈ [i, j]
      have hsub_both : S \ E ⊆ (S.erase fi).erase fj := by
        intro q hq
        obtain ⟨hqS, hne⟩ := Finset.mem_sdiff.mp hq
        refine Finset.mem_erase.mpr ⟨fun hqj => hne ?_,
          Finset.mem_erase.mpr ⟨fun hqi => hne ?_, hqS⟩⟩
        · simp only [E, Finset.mem_filter, List.mem_cons]
          exact ⟨hqS, Or.inr (Or.inl (congrArg Fin.val hqj))⟩
        · simp only [E, Finset.mem_filter, List.mem_cons]
          exact ⟨hqS, Or.inl (congrArg Fin.val hqi)⟩
      have hsub_one : S \ E ⊆ S.erase fi :=
        hsub_both.trans (Finset.erase_subset _ _)
      have hgood := genPDTToQueryDT_spec (hch (opGoodVal op)) (hnp (opGoodVal op))
      have hbad := genPDTToQueryDT_spec (hch (opBadVal op)) (hnp (opBadVal op))
      have hfr : FreshQueryDT S (genPDTToQueryDT n (.branch (.twig op i j) k)) := by
        dsimp only [genPDTToQueryDT]
        split_ifs with hij'
        · refine ⟨hiS, fun bi => ?_⟩
          dsimp only
          by_cases hbi : bi = op.andFixLeftVal
          · simp only [hbi, beq_self_eq_true, ite_true]
            exact freshQueryDT_mono hsub_one hgood.1
          · have hbn : (bi == op.andFixLeftVal) = false := beq_false_of_ne hbi
            simp only [hbn, Bool.false_eq_true, ite_false]
            refine ⟨Finset.mem_erase.mpr ⟨Ne.symm hfij, hjS⟩, fun bj => ?_⟩
            dsimp only
            by_cases hbj : bj = op.andFixRightVal
            · simp only [hbj, beq_self_eq_true, ite_true]
              exact freshQueryDT_mono hsub_both hgood.1
            · have hbjn : (bj == op.andFixRightVal) = false := beq_false_of_ne hbj
              simp only [hbjn, Bool.false_eq_true, ite_false]
              exact freshQueryDT_mono hsub_both hbad.1
        · exact absurd ⟨hi, hj⟩ hij'
      refine ⟨hfr, fun x => ?_⟩
      dsimp only [genPDTToQueryDT]
      split_ifs with hij'
      · dsimp only [PNP.QueryTFNP.QueryDT.eval, GenPDT.eval, B2StepLabel.eval]
        rw [getD_assignToWord x ⟨i, hi⟩, getD_assignToWord x ⟨j, hj⟩,
          b2op_and_twig_eval hand (x ⟨i, hi⟩) (x ⟨j, hj⟩)]
        by_cases hbi : x ⟨i, hi⟩ = op.andFixLeftVal
        · simp only [hbi, beq_self_eq_true, ite_true]
          exact hgood.2 x
        · have hbn : (x ⟨i, hi⟩ == op.andFixLeftVal) = false := beq_false_of_ne hbi
          simp only [hbn, Bool.false_eq_true, ite_false, PNP.QueryTFNP.QueryDT.eval]
          by_cases hbj : x ⟨j, hj⟩ = op.andFixRightVal
          · simp only [hbj, beq_self_eq_true, ite_true]
            exact hgood.2 x
          · have hbjn : (x ⟨j, hj⟩ == op.andFixRightVal) = false := beq_false_of_ne hbj
            simp only [hbjn, Bool.false_eq_true, ite_false]
            exact hbad.2 x
      · exact absurd ⟨hi, hj⟩ hij'
  | _, .branch (.parity _ _) _, _, hnp => False.elim hnp

/-- Worst-case expanded decision-tree leaf count after replacing every `.twig` node with
`2 * good + bad` children while keeping `.var` and `.parity` unary-split (`1` per branch). -/
def genPDTExpandedLeaves : GenPDT Bool → Nat
  | .leaf _ => 1
  | .branch (.var _) k =>
      genPDTExpandedLeaves (k false) + genPDTExpandedLeaves (k true)
  | .branch (.parity _ _) k =>
      genPDTExpandedLeaves (k false) + genPDTExpandedLeaves (k true)
  | .branch (.twig op _ _) k =>
      2 * genPDTExpandedLeaves (k (opGoodVal op)) + genPDTExpandedLeaves (k (opBadVal op))

/-- Every `GenPDT Bool` has `1 ≤ genPDTExpandedLeaves T`. -/
theorem genPDTExpandedLeaves_pos (T : GenPDT Bool) : 1 ≤ genPDTExpandedLeaves T := by
  induction T with
  | leaf _ => exact le_rfl
  | branch lbl k ih =>
      cases lbl with
      | var i => have h0 := ih false; dsimp only [genPDTExpandedLeaves]; omega
      | twig op i j =>
          have h0 := ih (opBadVal op)
          dsimp only [genPDTExpandedLeaves]; omega
      | parity f p => have h0 := ih false; dsimp only [genPDTExpandedLeaves]; omega

private theorem dtLeaves_twigBranch {n : Nat} (q1 q2 : Fin n) (fixL fixR : Bool)
    (tG tB : QueryDT n Bool) :
    dtLeaves (PNP.QueryTFNP.QueryDT.branch q1 fun bi =>
      if bi == fixL then tG
      else PNP.QueryTFNP.QueryDT.branch q2 fun bj => if bj == fixR then tG else tB) =
      2 * dtLeaves tG + dtLeaves tB := by
  cases fixL <;> cases fixR <;> simp [dtLeaves] <;> ring

/-- Expanded `QueryDT` leaf count never exceeds `genPDTExpandedLeaves T`. -/
theorem dtLeaves_genPDTToQueryDT_le (n : Nat) (T : GenPDT Bool) :
    dtLeaves (genPDTToQueryDT n T) ≤ genPDTExpandedLeaves T := by
  induction T with
  | leaf v => exact le_rfl
  | branch lbl k ih =>
      cases lbl with
      | var i =>
          dsimp only [genPDTToQueryDT, genPDTExpandedLeaves]
          split_ifs
          · dsimp only [dtLeaves]; exact Nat.add_le_add (ih false) (ih true)
          · have h0 := genPDTExpandedLeaves_pos (k false)
            dsimp only [dtLeaves]; omega
      | twig op i j =>
          dsimp only [genPDTToQueryDT, genPDTExpandedLeaves]
          split_ifs
          · rw [dtLeaves_twigBranch]
            have hg := ih (opGoodVal op)
            have hb := ih (opBadVal op)
            omega
          · have hb := genPDTExpandedLeaves_pos (k (opBadVal op))
            dsimp only [dtLeaves]; omega
      | parity f p =>
          dsimp only [genPDTToQueryDT, genPDTExpandedLeaves, dtLeaves]
          have h0 := genPDTExpandedLeaves_pos (k false)
          omega

private theorem genPDTExpandedLeaves_exhaust (D : B2Circuit) (assign : Word) (vs : List Nat) :
    genPDTExpandedLeaves (exhaustActiveVars D assign vs) = 2 ^ vs.length := by
  induction vs generalizing assign with
  | nil => rfl
  | cons v vs ih =>
      dsimp only [exhaustActiveVars, genPDTExpandedLeaves, List.length_cons]
      rw [ih (setBit assign v false), ih (setBit assign v true), pow_succ']
      ring

/-- Core cube-potential inequality `3 ≤ 2 ^ (5 / 3)` (equivalent to `27 ≤ 32`), driving
the twig expansion potential `Φ(m, r)^3 = 2 ^ (m + 2r)` without Chernoff bounds. -/
theorem two_rpow_five_thirds_ge_three : (3 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 3) := by
  have hpow3 : ((2 : ℝ) ^ ((5 : ℝ) / 3)) ^ (3 : Nat) = 32 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 3) := by positivity
  by_contra hlt
  push Not at hlt
  have hcub : ((2 : ℝ) ^ ((5 : ℝ) / 3)) ^ (3 : Nat) < (3 : ℝ) ^ (3 : Nat) := by
    nlinarith [sq_nonneg ((2 : ℝ) ^ ((5 : ℝ) / 3))]
  norm_num [hpow3] at hcub

/-- Unified Chernoff-free `27 < 32` potential bound: for any shrinkage heuristic `stepLbl`,
the expanded decision-tree leaf count of `buildGenPDT stepLbl d D` starting from `activeVarCount D ≤ r`
is bounded by `2 ^ ((d + 2r) / 3) + 2 ^ r * Pr[0 < μ(C_d)]`. -/
theorem buildGenPDT_expandedLeaves_le_prob {Inv : B2Circuit → Prop}
    (stepLbl : B2Circuit → Option B2StepLabel)
    (step : B2Circuit → Bool → B2Circuit)
    (hstep_def : ∀ D b, step D b = match stepLbl D with | none => D | some lbl => applyStep D lbl b)
    (hnone_of_zero : ∀ D, Inv D → mu D = 0 → stepLbl D = none)
    (hstep_pos : ∀ D, Inv D → 0 < mu D → ∃ lbl, stepLbl D = some lbl ∧
      (∀ op i j, lbl = .twig op i j → 2 ≤ activeVarCount D) ∧
      (1 ≤ activeVarCount D) ∧
      (∀ b : Bool, Inv (applyStep D lbl b) ∧
        (match lbl with
         | .twig _ _ _ => activeVarCount (applyStep D lbl b) + 2 ≤ activeVarCount D
         | _ => activeVarCount (applyStep D lbl b) + 1 ≤ activeVarCount D))) :
    ∀ (d r : Nat) (D : B2Circuit), Inv D → activeVarCount D ≤ r →
      (genPDTExpandedLeaves (buildGenPDT stepLbl d D) : ℝ) ≤
        (2 : ℝ) ^ (((d : ℝ) + 2 * (r : ℝ)) / 3) +
          (2 ^ r : ℝ) *
            probEvent (unifProbDist (Fin d → Bool))
              (fun rvec => 0 < mu (runCircuitTrace step D (List.ofFn rvec))) := by
  intro d
  induction d with
  | zero =>
      intro r D _ hact
      dsimp only [buildGenPDT]
      rw [genPDTExpandedLeaves_exhaust]
      by_cases hpos : 0 < mu D
      · have hp : probEvent (unifProbDist (Fin 0 → Bool))
            (fun rvec => 0 < mu (runCircuitTrace step D (List.ofFn rvec))) = 1 := by
          dsimp only [probEvent, expect, unifProbDist]
          simp only [List.ofFn_zero, PNP.CK14SharpSATCountTheorem.runCircuitTrace_nil, hpos,
            ↓reduceIte, Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool]
          norm_num
        rw [hp, mul_one]
        have hpow : ((2 ^ (activeVars D).length : Nat) : ℝ) ≤ (2 ^ r : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hact
        have hpot_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (((0 : ℝ) + 2 * (r : ℝ)) / 3) := by positivity
        linarith
      · have hmu0 : mu D = 0 := by omega
        have hav0 : activeVarCount D = 0 := by dsimp only [mu] at hmu0; omega
        dsimp only [activeVarCount] at hav0
        rw [hav0, pow_zero, Nat.cast_one]
        have hpot1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((0 : ℝ) + 2 * (r : ℝ)) / 3) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hm_nn : (0 : ℝ) ≤ (2 ^ r : ℝ) *
            probEvent (unifProbDist (Fin 0 → Bool))
              (fun rvec => 0 < mu (runCircuitTrace step D (List.ofFn rvec))) :=
          mul_nonneg (by positivity) (probEvent_nonneg _ _)
        linarith
  | succ d ih =>
      intro r D hinv hact
      by_cases h0 : mu D = 0
      · have hsn := hnone_of_zero D hinv h0
        have hl : genPDTExpandedLeaves (buildGenPDT stepLbl (d + 1) D) = 1 := by
          dsimp only [buildGenPDT]; rw [hsn]
          cases D.out <;> rfl
        rw [hl, Nat.cast_one]
        have hpot1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hm_nn : (0 : ℝ) ≤ (2 ^ r : ℝ) *
            probEvent (unifProbDist (Fin (d + 1) → Bool))
              (fun rvec => 0 < mu (runCircuitTrace step D (List.ofFn rvec))) :=
          mul_nonneg (by positivity) (probEvent_nonneg _ _)
        linarith
      · obtain ⟨lbl, hsl, htw_r, h1_r, hbr⟩ := hstep_pos D hinv (Nat.pos_of_ne_zero h0)
        dsimp only [buildGenPDT]; rw [hsl]
        have hcons_trace : ∀ (b : Bool) (r' : Fin d → Bool),
            runCircuitTrace step D (List.ofFn (Fin.cons b r')) =
              runCircuitTrace step (applyStep D lbl b) (List.ofFn r') := fun b r' => by
          rw [List.ofFn_succ]
          dsimp only [runCircuitTrace]
          rw [List.foldl_cons, Fin.cons_zero]
          have hs_eq : step D b = applyStep D lbl b := by rw [hstep_def, hsl]
          rw [hs_eq]
          rfl
        have hprob := probEvent_cons_unif
          (fun r' => 0 < mu (runCircuitTrace step (applyStep D lbl false) (List.ofFn r')))
          (fun r' => 0 < mu (runCircuitTrace step (applyStep D lbl true) (List.ofFn r')))
          (fun rvec => 0 < mu (runCircuitTrace step D (List.ofFn rvec)))
          (fun r' => by rw [hcons_trace false r'])
          (fun r' => by rw [hcons_trace true r'])
        let pf : ℝ := probEvent (unifProbDist (Fin d → Bool))
          (fun r' => 0 < mu (runCircuitTrace step (applyStep D lbl false) (List.ofFn r')))
        let pt : ℝ := probEvent (unifProbDist (Fin d → Bool))
          (fun r' => 0 < mu (runCircuitTrace step (applyStep D lbl true) (List.ofFn r')))
        have hprob_r : probEvent (unifProbDist (Fin (d + 1) → Bool))
            (fun rvec => 0 < mu (runCircuitTrace step D (List.ofFn rvec))) = (pf + pt) / 2 := hprob
        have hstep_unary : ∀ (_hl : lbl.isU2Label = true ∨ True),
            (∀ b : Bool, activeVarCount (applyStep D lbl b) + 1 ≤ activeVarCount D) →
            (genPDTExpandedLeaves (buildGenPDT stepLbl d (applyStep D lbl false)) +
              genPDTExpandedLeaves (buildGenPDT stepLbl d (applyStep D lbl true)) : ℝ) ≤
              (2 : ℝ) ^ ((((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3) +
                (2 ^ r : ℝ) * ((pf + pt) / 2) := by
          intro _ hdrop1
          have hr1 : 1 ≤ r := le_trans h1_r hact
          have ihf := ih (r - 1) (applyStep D lbl false) (hbr false).1 (by have := hdrop1 false; omega)
          have iht := ih (r - 1) (applyStep D lbl true) (hbr true).1 (by have := hdrop1 true; omega)
          have hpot : 2 * (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 1 : Nat) : ℝ)) / 3) =
              (2 : ℝ) ^ ((((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3) := by
            have hr_sub : ((r - 1 : Nat) : ℝ) = (r : ℝ) - 1 := by
              rw [Nat.cast_sub hr1, Nat.cast_one]
            have hexp : 1 + ((d : ℝ) + 2 * ((r - 1 : Nat) : ℝ)) / 3 =
                (((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3 := by
              rw [hr_sub]; push_cast; ring
            calc 2 * (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 1 : Nat) : ℝ)) / 3)
                = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 1 : Nat) : ℝ)) / 3) := by
                    rw [Real.rpow_one]
              _ = (2 : ℝ) ^ (1 + ((d : ℝ) + 2 * ((r - 1 : Nat) : ℝ)) / 3) :=
                    (Real.rpow_add (by norm_num) _ _).symm
              _ = (2 : ℝ) ^ ((((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3) := by rw [hexp]
          have hpow_r : (2 ^ (r - 1) : ℝ) * (pf + pt) = (2 ^ r : ℝ) * ((pf + pt) / 2) := by
            have hr_eq : r = (r - 1) + 1 := by omega
            conv_rhs => rw [hr_eq, pow_succ']
            ring
          linarith
        cases lbl with
        | var i =>
            dsimp only [genPDTExpandedLeaves]
            rw [Nat.cast_add, hprob_r]
            exact hstep_unary (Or.inl rfl) fun b => (hbr b).2
        | parity f p =>
            dsimp only [genPDTExpandedLeaves]
            rw [Nat.cast_add, hprob_r]
            exact hstep_unary (Or.inr trivial) fun b => (hbr b).2
        | twig op i j =>
            dsimp only [genPDTExpandedLeaves]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hprob_r]
            have hr2 : 2 ≤ r := le_trans (htw_r op i j rfl) hact
            let good := opGoodVal op
            let bad := opBadVal op
            have ihg := ih (r - 2) (applyStep D (.twig op i j) good) (hbr good).1
              (by have := (hbr good).2; omega)
            have ihb := ih (r - 2) (applyStep D (.twig op i j) bad) (hbr bad).1
              (by have := (hbr bad).2; omega)
            have hpot : 3 * (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3) ≤
                (2 : ℝ) ^ ((((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3) := by
              have hr_sub : ((r - 2 : Nat) : ℝ) = (r : ℝ) - 2 := by
                rw [Nat.cast_sub hr2]; norm_num
              have hexp : (5 : ℝ) / 3 + ((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3 =
                  (((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3 := by
                rw [hr_sub]; push_cast; ring
              calc 3 * (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3)
                  ≤ (2 : ℝ) ^ ((5 : ℝ) / 3) *
                      (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3) :=
                    mul_le_mul_of_nonneg_right two_rpow_five_thirds_ge_three (by positivity)
                _ = (2 : ℝ) ^ ((5 : ℝ) / 3 + ((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3) :=
                    (Real.rpow_add (by norm_num) _ _).symm
                _ = (2 : ℝ) ^ ((((d + 1 : Nat) : ℝ) + 2 * (r : ℝ)) / 3) := by rw [hexp]
            let pgood : ℝ := probEvent (unifProbDist (Fin d → Bool))
              (fun r' => 0 < mu (runCircuitTrace step (applyStep D (.twig op i j) good)
                (List.ofFn r')))
            let pbad : ℝ := probEvent (unifProbDist (Fin d → Bool))
              (fun r' => 0 < mu (runCircuitTrace step (applyStep D (.twig op i j) bad)
                (List.ofFn r')))
            have hswap : ∀ x : Bool,
                probEvent (unifProbDist (Fin d → Bool))
                    (fun r' => 0 < mu (runCircuitTrace step (applyStep D (.twig op i j) (!x))
                      (List.ofFn r'))) +
                  probEvent (unifProbDist (Fin d → Bool))
                    (fun r' => 0 < mu (runCircuitTrace step (applyStep D (.twig op i j) x)
                      (List.ofFn r'))) = pf + pt := by
              intro x; cases x <;> simp [pf, pt, add_comm]
            have hpg_add : pgood + pbad = pf + pt := hswap (opBadVal op)
            have hpbad_nn : 0 ≤ pbad := probEvent_nonneg _ _
            have hp_bound : 2 * pgood + pbad ≤ 2 * (pf + pt) := by linarith
            have hpow_r : (2 ^ (r - 2) : ℝ) * (2 * pgood + pbad) ≤
                (2 ^ r : ℝ) * ((pf + pt) / 2) := by
              have hr_eq : r = (r - 2) + 2 := by omega
              have hle1 : (2 ^ (r - 2) : ℝ) * (2 * pgood + pbad) ≤
                  (2 ^ (r - 2) : ℝ) * (2 * (pf + pt)) :=
                mul_le_mul_of_nonneg_left hp_bound (by positivity)
              have heq2 : (2 ^ (r - 2) : ℝ) * (2 * (pf + pt)) =
                  (2 ^ r : ℝ) * ((pf + pt) / 2) := by
                conv_rhs => rw [hr_eq, pow_add]
                ring
              exact hle1.trans_eq heq2
            have ihg' : (genPDTExpandedLeaves
                  (buildGenPDT stepLbl d (applyStep D (.twig op i j) good)) : ℝ) ≤
                (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3) + (2 ^ (r - 2) : ℝ) * pgood :=
              ihg
            have ihb' : (genPDTExpandedLeaves
                  (buildGenPDT stepLbl d (applyStep D (.twig op i j) bad)) : ℝ) ≤
                (2 : ℝ) ^ (((d : ℝ) + 2 * ((r - 2 : Nat) : ℝ)) / 3) + (2 ^ (r - 2) : ℝ) * pbad :=
              ihb
            linarith

private theorem u2ShrinkLabel_none_of_zero {D : B2Circuit} (hwf : D.WellFormed) (hmu : mu D = 0) :
    u2ShrinkLabel? D = none := by
  have hnil : D.gates = [] := List.length_eq_zero_iff.mp (by dsimp only [mu, B2Circuit.size] at hmu; omega)
  dsimp only [u2ShrinkLabel?]
  have hne : D.gates.isEmpty = true := by rw [hnil]; rfl
  simp only [hne, ite_true]
  cases ho : D.out with
  | const _ => rfl
  | wire i neg =>
      exfalso
      have hi : i < D.varCount := by
        have hco := hwf.1; rw [ho] at hco; simpa [B2Out.valid, hnil] using hco
      have := mu_literal hnil ho hi
      omega

private theorem label_elim_nonempty_dt {lbl : B2StepLabel} : ∃ v, v ∈ lbl.eliminatedVars := by
  cases lbl with
  | var i => exact ⟨i, List.mem_cons_self⟩
  | twig _ i _ => exact ⟨i, List.mem_cons_self⟩
  | parity _ p => exact ⟨p, List.mem_cons_self⟩

private theorem u2_dt_exponent_bound {n s : Nat} (hsize : s < 3 * n) :
    let k := (3 * n - s) / 8
    ((2 : ℝ) ^ ((((n - k : Nat) : ℝ) + 2 * (n : ℝ)) / 3) +
      (2 ^ n : ℝ) * Real.exp (-(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ))))) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
  intro k
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by dsimp only [k]; omega
  let d : Nat := 3 * n - s
  have hd_le : d ≤ 3 * n := by dsimp only [d]; omega
  have hd_r : (d : ℝ) = 3 * (n : ℝ) - (s : ℝ) := by
    dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hterm2 :
      (2 ^ n : ℝ) * Real.exp (-((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)))) ≤
      (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
    have hnn : 0 ≤ (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) := by positivity
    have he2 := real_exp_neg_le_two_rpow_neg hnn
    have hexp_le : -((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ))) ≤
        -((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
      have hpos : 0 ≤ (3 * (n : ℝ) - (s : ℝ)) ^ 2 := sq_nonneg _
      have hdiv : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)) ≤
          (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hpos (by positivity) (by nlinarith)
      linarith
    have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hmul := mul_le_mul_of_nonneg_left (he2.trans h2r) (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))
    have hpow_n : (2 ^ n : ℝ) = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [hpow_n, ← Real.rpow_add (by norm_num)] at hmul
    simpa [sub_eq_add_neg] using hmul
  have hterm1 : (2 : ℝ) ^ ((((n - k : Nat) : ℝ) + 2 * (n : ℝ)) / 3) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
    have hexp_simpl : (((n - k : Nat) : ℝ) + 2 * (n : ℝ)) / 3 = (n : ℝ) - (k : ℝ) / 3 := by
      rw [Nat.cast_sub hk_le_n]; ring
    rw [hexp_simpl]
    by_cases hd8 : 8 ≤ d
    · have hk15 : d ≤ 15 * k := by dsimp only [k, d]; omega
      have hsq : d * d ≤ 45 * n * k := calc
        d * d ≤ d * (3 * n) := Nat.mul_le_mul_left d hd_le
        _ ≤ (15 * k) * (3 * n) := Nat.mul_le_mul_right (3 * n) hk15
        _ = 45 * n * k := by ring
      have hle_k : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)) ≤ (k : ℝ) / 3 := by
        rw [← hd_r, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq_r : (d : ℝ) * (d : ℝ) ≤ 45 * (n : ℝ) * (k : ℝ) := by exact_mod_cast hsq
        nlinarith
      have hexp : (n : ℝ) - (k : ℝ) / 3 ≤ (n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)) := by
        linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)))]
    · have hk0 : k = 0 := by dsimp only [k, d]; omega
      rw [hk0, Nat.cast_zero, zero_div, sub_zero]
      have hdd : d * d ≤ 135 * n := by
        by_cases hn1_eq : n = 1
        · subst hn1_eq
          have hd3 : d ≤ 3 := by dsimp only [d]; omega
          calc d * d ≤ 3 * 3 := Nat.mul_le_mul hd3 hd3
            _ ≤ 135 * 1 := by decide
        · have hn2 : 2 ≤ n := by omega
          have hd7 : d ≤ 7 := by omega
          calc d * d ≤ 7 * 7 := Nat.mul_le_mul hd7 hd7
            _ ≤ 135 * 2 := by decide
            _ ≤ 135 * n := Nat.mul_le_mul_left 135 hn2
      have hle1 : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)) ≤ 1 := by
        rw [← hd_r, div_le_one (by positivity)]
        have : (d : ℝ) * (d : ℝ) ≤ 135 * (n : ℝ) := by exact_mod_cast hdd
        nlinarith
      have hexp : (n : ℝ) ≤ 1 + ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
        linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [Real.rpow_add (by norm_num), Real.rpow_one] at h2r
      exact h2r
  linarith

/-- **Lemma 3.6 (`ck14_lemma3_6_u2_to_dt`, `[CK14]`):**
Every well-formed `U_2` circuit `C` on `n = C.varCount` variables of size `s = C.size < 3n`
is computed on `Fin n → Bool` by an explicit non-redundant decision tree `t : QueryDT n Bool`
of depth at most `n` and leaf count `dtLeaves t ≤ 3 * 2 ^ (n - (3n - s)² / (135n))`. -/
theorem ck14_lemma3_6_u2_to_dt {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) :
    let n := C.varCount
    let s := C.size
    ∃ t : QueryDT n Bool,
      FreshQueryDT Finset.univ t ∧
      dtDepth t ≤ n ∧
      dtComputeFn t (fun x => C.eval (assignToWord x)) ∧
      (dtLeaves t : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
  intro n s
  let k := (3 * n - s) / 8
  let t : QueryDT n Bool := genPDTToQueryDT n (u2SharpSATTree k C)
  have hfe := u2Tree_fresh_and_eval hwf hu k
  have hnp := u2SharpSATTree_noParity k C
  have hqt := genPDTToQueryDT_spec hfe.1 hnp
  have hdep : dtDepth t ≤ n := by
    calc dtDepth t ≤ (Finset.univ : Finset (Fin n)).card := dtDepth_le_card_of_fresh hqt.1
      _ = n := Finset.card_fin n
  have hcomp : dtComputeFn t (fun x => C.eval (assignToWord x)) := fun x =>
    (hqt.2 x).trans (hfe.2 x)
  have hsp := simplifyCK14_spec C hwf
  have hinv0 : U2ShrinkInv (simplifyCK14 C) :=
    ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
      hsp.2.2.2.2.2.2.2.2.1 hu⟩
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by dsimp only [k, n]; omega
  have hact0 : activeVarCount (simplifyCK14 C) ≤ n :=
    hsp.2.2.1.trans (activeVarCount_le_varCount C)
  have hexp_prob := buildGenPDT_expandedLeaves_le_prob u2ShrinkLabel? u2TraceStep
    (fun _ _ => rfl) (fun D h h0 => u2ShrinkLabel_none_of_zero h.1 h0)
    (fun D h hpos => by
      obtain ⟨lbl, hl, _, hwl, helim, hbr, _⟩ :=
        ck14_lemma3_1_u2_shrink h.1 h.2.1 h.2.2.1 h.2.2.2.2 hpos
      obtain ⟨v0, hv0⟩ := label_elim_nonempty_dt (lbl := lbl)
      have h1act : 1 ≤ activeVarCount D := by
        have hm := helim v0 hv0
        have hpos_l : 0 < (activeVars D).length := List.length_pos_of_mem hm
        exact hpos_l
      have htw_act : ∀ op i j, lbl = .twig op i j → 2 ≤ activeVarCount D := by
        intro op i j hlbl
        subst hlbl
        obtain ⟨_, _, _, hij⟩ := hwl
        have hi_m := helim i List.mem_cons_self
        have hj_m := helim j (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnd : (activeVars D).Nodup := List.Nodup.filter _ List.nodup_range
        have hsub : [i, j] ⊆ activeVars D := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> assumption
        have hnd2 : ([i, j] : List Nat).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hij], List.nodup_singleton j⟩
        exact hnd2.length_le_of_subset hsub
      refine ⟨lbl, hl, htw_act, h1act, fun b => ?_⟩
      obtain ⟨_, hw, hr, hnr, hxn, hu', hact', _⟩ := hbr b
      refine ⟨⟨hw, hr, hnr, hxn, hu'⟩, ?_⟩
      cases lbl with
      | var i =>
          exact activeVarCount_drop_one (fun q hq => (hact' q hq).1)
            (helim i List.mem_cons_self) (fun hm => (hact' i hm).2 List.mem_cons_self)
      | parity f p =>
          exact activeVarCount_drop_one (fun q hq => (hact' q hq).1)
            (helim p List.mem_cons_self) (fun hm => (hact' p hm).2 List.mem_cons_self)
      | twig op i j =>
          obtain ⟨_, _, _, hij⟩ := hwl
          exact activeVarCount_drop_two hij (fun q hq => (hact' q hq).1)
            (helim i List.mem_cons_self) (helim j (List.mem_cons_of_mem _ List.mem_cons_self))
            (fun hm => (hact' i hm).2 List.mem_cons_self)
            (fun hm => (hact' j hm).2 (List.mem_cons_of_mem _ List.mem_cons_self)))
    (n - k) n (simplifyCK14 C) hinv0 hact0
  have hconc := ck14_lemma3_3_u2_concentration hwf hu hsize
  have hleaves_le : (dtLeaves t : ℝ) ≤ (genPDTExpandedLeaves (u2SharpSATTree k C) : ℝ) := by
    exact_mod_cast dtLeaves_genPDTToQueryDT_le n (u2SharpSATTree k C)
  have hmul : (2 ^ n : ℝ) *
      probEvent (unifProbDist (Fin (n - k) → Bool))
        (fun rvec => 0 < mu (runCircuitTrace u2TraceStep (simplifyCK14 C) (List.ofFn rvec))) ≤
      (2 ^ n : ℝ) * Real.exp (-(((3 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) :=
    mul_le_mul_of_nonneg_left hconc (by positivity)
  have hbd : (dtLeaves t : ℝ) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) :=
    hleaves_le.trans (hexp_prob.trans ((add_le_add (le_refl _) hmul).trans (u2_dt_exponent_bound hsize)))
  exact ⟨t, hqt.1, hdep, hcomp, hbd⟩

end U2ToQueryDT

/-! ## Section 2: `QueryDT`-vs-Parity Correlation (`Lem 3.7`, `Thm 3.8`) & Near-Tightness -/

section ParityCorrelation

/-- All-ones vector `(1, …, 1) : Assignment n`. -/
def allOnes (n : Nat) : Assignment n := fun _ => true

/-- Parity function `⊕_{i < n} x_i` on `Assignment n = Fin n → Bool`. -/
def parityFin {n : Nat} (x : Assignment n) : Bool :=
  parity (assignToWord x)

/-- `parityFin` coincides with the `𝔽₂` inner product against `allOnes n`. -/
theorem parityFin_eq_f2Dot_allOnes {n : Nat} (x : Assignment n) :
    parityFin x = f2Dot (allOnes n) x := by
  induction n with
  | zero => rfl
  | succ m ih =>
      have hpar : parityFin x = xor (x 0) (parityFin (Fin.tail x)) := by
        dsimp only [parityFin, assignToWord]
        rw [List.ofFn_succ]
        rfl
      have hdot : dotProduct (vecZMod (allOnes (m + 1))) (vecZMod x) =
          vecZMod x 0 + dotProduct (vecZMod (allOnes m)) (vecZMod (Fin.tail x)) := by
        dsimp only [dotProduct]
        rw [Fin.sum_univ_succ]
        congr 1
        simp [allOnes, vecZMod]
      have hdec : ∀ a b : ZMod 2,
          decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
        intro a b; fin_cases a <;> fin_cases b <;> decide
      have hf0 : decide (vecZMod x 0 = 1) = x 0 := by
        cases hx : x 0 <;> simp [vecZMod, hx]
      rw [hpar, ih (Fin.tail x)]
      dsimp only [f2Dot]
      rw [hdot, hdec, hf0]

/-- Flipping any single bit `j` complements `parityFin x`. -/
theorem parityFin_flip {n : Nat} (x : Assignment n) (j : Fin n) :
    parityFin (vecXor x (vecUnit n j)) = !(parityFin x) := by
  rw [parityFin_eq_f2Dot_allOnes, parityFin_eq_f2Dot_allOnes, f2Dot_xor_right, f2Dot_unit_right]
  simp [allOnes]

/-- Boolean correlation `|Pr_x[f x = g x] - Pr_x[f x ≠ g x]| = 2^{-n} |∑_x (-1)^{f x ⊕ g x}|`. -/
noncomputable def boolCorr {n : Nat} (f g : Assignment n → Bool) : ℝ :=
  |(2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, walshSignF ℝ (xor (f x) (g x))|

/-- `boolCorr` is always non-negative. -/
theorem boolCorr_nonneg {n : Nat} (f g : Assignment n → Bool) : 0 ≤ boolCorr f g :=
  abs_nonneg _

/-- `boolCorr` is symmetric in `f` and `g`. -/
theorem boolCorr_symm {n : Nat} (f g : Assignment n → Bool) : boolCorr f g = boolCorr g f := by
  dsimp only [boolCorr]
  congr 2
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Bool.xor_comm]

/-- `boolCorr` is invariant under replacing `f` with a pointwise equal function `f'`. -/
theorem boolCorr_congr_left {n : Nat} {f f' g : Assignment n → Bool} (h : ∀ x, f x = f' x) :
    boolCorr f g = boolCorr f' g := by
  dsimp only [boolCorr]
  congr 2
  refine Finset.sum_congr rfl fun x _ => by rw [h x]

/-- `boolCorr f g` equals `|2 * Pr[f x = g x] - 1|`, relating correlation to agreement fraction. -/
theorem boolCorr_eq_agreement_gap {n : Nat} (f g : Assignment n → Bool) :
    boolCorr f g =
      |2 * ((2 ^ n : ℝ)⁻¹ *
        ((Finset.univ.filter fun x : Assignment n => decide (f x = g x)).card : ℝ)) - 1| := by
  dsimp only [boolCorr]
  have hterm : ∀ x : Assignment n,
      walshSignF ℝ (xor (f x) (g x)) =
        (if decide (f x = g x) = true then (1 : ℝ) else 0) * 2 - 1 := fun x => by
    dsimp only [walshSignF]
    cases f x <;> cases g x <;> norm_num
  have hsum : ∑ x : Assignment n, walshSignF ℝ (xor (f x) (g x)) =
      2 * ((Finset.univ.filter fun x : Assignment n => decide (f x = g x) = true).card : ℝ) -
        (2 ^ n : ℝ) := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      PNP.XORCommFourierSparsityCore.card_assignment, nsmul_eq_mul, mul_one,
      Finset.sum_boole]
    push_cast; ring
  have h2ne : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [hsum]
  congr 1
  field_simp [h2ne]

/-- Every `boolCorr f g` lies in `[0, 1]`. -/
theorem boolCorr_le_one {n : Nat} (f g : Assignment n → Bool) : boolCorr f g ≤ 1 := by
  dsimp only [boolCorr]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ)⁻¹)]
  have hsum : |∑ x : Assignment n, walshSignF ℝ (xor (f x) (g x))| ≤ (2 ^ n : ℝ) := by
    calc |∑ x : Assignment n, walshSignF ℝ (xor (f x) (g x))|
        ≤ ∑ x : Assignment n, |walshSignF ℝ (xor (f x) (g x))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x : Assignment n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          cases xor (f x) (g x) <;> simp [walshSignF]
      _ = (2 ^ n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
            nsmul_eq_mul, mul_one]
          push_cast; rfl
  calc (2 ^ n : ℝ)⁻¹ * |∑ x : Assignment n, walshSignF ℝ (xor (f x) (g x))|
      ≤ (2 ^ n : ℝ)⁻¹ * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private def Fits {n : Nat} (fixed : Fin n → Option Bool) (x : Assignment n) : Prop :=
  ∀ j b, fixed j = some b → x j = b

private instance instDecidableFits {n : Nat} (fixed : Fin n → Option Bool) :
    DecidablePred (Fits fixed) := fun x =>
  inferInstanceAs (Decidable (∀ j : Fin n, ∀ b : Bool, fixed j = some b → x j = b))

private theorem fits_update_split {n : Nat} (fixed : Fin n → Option Bool) (q : Fin n)
    (hq : fixed q = none) (b : Bool) (x : Assignment n) :
    Fits (Function.update fixed q (some b)) x ↔ Fits fixed x ∧ x q = b := by
  constructor
  · intro h
    refine ⟨fun j c hj => h j c ?_, h q b (by simp)⟩
    by_cases hjq : j = q
    · subst hjq; rw [hq] at hj; cases hj
    · simp [Function.update, hjq, hj]
  · rintro ⟨hx, hxq⟩ j c hj
    by_cases hjq : j = q
    · subst hjq; simp only [Function.update_self, Option.some.injEq] at hj; rw [← hj, hxq]
    · simp only [Function.update_of_ne hjq] at hj; exact hx j c hj

private theorem dt_parity_sum_le {n : Nat} (t : QueryDT n Bool) :
    ∀ (fixed : Fin n → Option Bool),
      |∑ x ∈ Finset.univ.filter (Fits fixed), walshSignF ℝ (xor (t.eval x) (parityFin x))| ≤
        (dtLeaves t : ℝ) := by
  classical
  induction t with
  | leaf out =>
      intro fixed
      by_cases hex : ∃ j : Fin n, fixed j = none
      · obtain ⟨j, hj⟩ := hex
        let S : Finset (Assignment n) := Finset.univ.filter (Fits fixed)
        let flip : Assignment n → Assignment n := fun x => vecXor x (vecUnit n j)
        have hflip_mem : ∀ x ∈ S, flip x ∈ S := by
          intro x hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i c hi => ?_⟩
          have hne : i ≠ j := fun heq => by rw [heq, hj] at hi; cases hi
          have hbit : flip x i = x i := by
            dsimp only [flip, vecXor, vecUnit]
            simp [hne]
          rw [hbit]
          exact (Finset.mem_filter.mp hx).2 i c hi
        have hflip_inv : ∀ x, flip (flip x) = x := fun x =>
          PNP.XORCommFourierSparsityCore.vecXor_cancel_right x (vecUnit n j)
        have hbij : ∑ x ∈ S, walshSignF ℝ (xor out (parityFin x)) =
            ∑ x ∈ S, walshSignF ℝ (xor out (parityFin (flip x))) := by
          refine (Finset.sum_bij (fun x _ => flip x) hflip_mem ?_ ?_ ?_).symm
          · intro x₁ _ x₂ _ heq
            simpa [hflip_inv] using congrArg flip heq
          · intro y hy
            exact ⟨flip y, hflip_mem y hy, hflip_inv y⟩
          · intro _ _; rfl
        have hsum_neg :
            ∑ x ∈ S, walshSignF ℝ (xor out (parityFin x)) =
              -(∑ x ∈ S, walshSignF ℝ (xor out (parityFin x))) := by
          calc ∑ x ∈ S, walshSignF ℝ (xor out (parityFin x))
              = ∑ x ∈ S, walshSignF ℝ (xor out (parityFin (flip x))) := hbij
            _ = ∑ x ∈ S, -walshSignF ℝ (xor out (parityFin x)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                dsimp only [flip]
                rw [parityFin_flip]
                cases out <;> cases parityFin x <;> simp [walshSignF]
            _ = -(∑ x ∈ S, walshSignF ℝ (xor out (parityFin x))) := by
                rw [Finset.sum_neg_distrib]
        have hzero : ∑ x ∈ S, walshSignF ℝ (xor out (parityFin x)) = 0 := by linarith
        dsimp only [PNP.QueryTFNP.QueryDT.eval, dtLeaves, S] at hzero ⊢
        rw [hzero, abs_zero]
        norm_num
      · push Not at hex
        have hsub : ∀ x₁ ∈ Finset.univ.filter (Fits fixed),
            ∀ x₂ ∈ Finset.univ.filter (Fits fixed), x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂
          funext i
          obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hex i)
          rw [(Finset.mem_filter.mp hx₁).2 i b hb, (Finset.mem_filter.mp hx₂).2 i b hb]
        have hcard : (Finset.univ.filter (Fits fixed)).card ≤ 1 := Finset.card_le_one.mpr hsub
        calc |∑ x ∈ Finset.univ.filter (Fits fixed),
                walshSignF ℝ (xor ((PNP.QueryTFNP.QueryDT.leaf out).eval x) (parityFin x))|
            ≤ ∑ x ∈ Finset.univ.filter (Fits fixed),
                |walshSignF ℝ (xor ((PNP.QueryTFNP.QueryDT.leaf out).eval x) (parityFin x))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ((Finset.univ.filter (Fits fixed)).card : ℝ) := by
              have h1 : ∀ x : Assignment n,
                  |walshSignF ℝ (xor ((PNP.QueryTFNP.QueryDT.leaf out).eval x) (parityFin x))| =
                    (1 : ℝ) := fun x => by
                cases xor ((PNP.QueryTFNP.QueryDT.leaf out).eval x) (parityFin x) <;>
                  simp [walshSignF]
              rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (dtLeaves (PNP.QueryTFNP.QueryDT.leaf out) : ℝ) := by exact_mod_cast hcard
  | branch q ch ih =>
      intro fixed
      by_cases hqn : fixed q = none
      · let S := Finset.univ.filter (Fits fixed)
        let Sf := Finset.univ.filter (Fits (Function.update fixed q (some false)))
        let St := Finset.univ.filter (Fits (Function.update fixed q (some true)))
        have hunion : S = Sf ∪ St := by
          refine Finset.ext fun x => ?_
          simp only [S, Sf, St, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            fits_update_split fixed q hqn]
          cases hxq : x q <;> simp
        have hdisj : Disjoint Sf St := by
          rw [Finset.disjoint_left]
          intro x hxf hxt
          have hf := ((fits_update_split fixed q hqn false x).mp (Finset.mem_filter.mp hxf).2).2
          have ht := ((fits_update_split fixed q hqn true x).mp (Finset.mem_filter.mp hxt).2).2
          rw [hf] at ht; cases ht
        have heval_f : ∀ x ∈ Sf, ((PNP.QueryTFNP.QueryDT.branch q ch).eval x) = (ch false).eval x := by
          intro x hx
          have hxq := ((fits_update_split fixed q hqn false x).mp (Finset.mem_filter.mp hx).2).2
          dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxq]
        have heval_t : ∀ x ∈ St, ((PNP.QueryTFNP.QueryDT.branch q ch).eval x) = (ch true).eval x := by
          intro x hx
          have hxq := ((fits_update_split fixed q hqn true x).mp (Finset.mem_filter.mp hx).2).2
          dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxq]
        change |∑ x ∈ S, walshSignF ℝ (xor ((PNP.QueryTFNP.QueryDT.branch q ch).eval x)
          (parityFin x))| ≤ _
        rw [hunion, Finset.sum_union hdisj]
        have hsf : ∑ x ∈ Sf, walshSignF ℝ (xor ((PNP.QueryTFNP.QueryDT.branch q ch).eval x)
              (parityFin x)) =
            ∑ x ∈ Sf, walshSignF ℝ (xor ((ch false).eval x) (parityFin x)) :=
          Finset.sum_congr rfl fun x hx => by rw [heval_f x hx]
        have hst : ∑ x ∈ St, walshSignF ℝ (xor ((PNP.QueryTFNP.QueryDT.branch q ch).eval x)
              (parityFin x)) =
            ∑ x ∈ St, walshSignF ℝ (xor ((ch true).eval x) (parityFin x)) :=
          Finset.sum_congr rfl fun x hx => by rw [heval_t x hx]
        rw [hsf, hst]
        have ihf := ih false (Function.update fixed q (some false))
        have iht := ih true (Function.update fixed q (some true))
        dsimp only [dtLeaves]; rw [Nat.cast_add]
        exact (abs_add_le _ _).trans (add_le_add ihf iht)
      · obtain ⟨b0, hb0⟩ := Option.ne_none_iff_exists'.mp hqn
        have heval : ∀ x ∈ Finset.univ.filter (Fits fixed),
            ((PNP.QueryTFNP.QueryDT.branch q ch).eval x) = (ch b0).eval x := by
          intro x hx
          have hxq := (Finset.mem_filter.mp hx).2 q b0 hb0
          dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxq]
        rw [Finset.sum_congr rfl fun x hx => by rw [heval x hx]]
        have ih0 := ih b0 fixed
        have hpos_other : (0 : ℝ) ≤ (dtLeaves (ch (!b0)) : ℝ) := Nat.cast_nonneg _
        dsimp only [dtLeaves]; rw [Nat.cast_add]
        cases b0 <;> simp only [Bool.not_false, Bool.not_true] at hpos_other <;> linarith

/-- **Lemma 3.7 (`ck14_lemma3_7_dt_parity_corr`, `[CK14]`):**
Every Boolean query decision tree `t : QueryDT n Bool` satisfies
`boolCorr t.eval parityFin ≤ dtLeaves t / 2 ^ n`, unconditionally without non-redundancy
assumptions. -/
theorem ck14_lemma3_7_dt_parity_corr {n : Nat} (t : QueryDT n Bool) :
    boolCorr t.eval parityFin ≤ (dtLeaves t : ℝ) / (2 ^ n : ℝ) := by
  have hsum := dt_parity_sum_le t (fun _ => none)
  have huniv : Finset.univ.filter (Fits (fun _ : Fin n => (none : Option Bool))) = Finset.univ := by
    refine Finset.ext fun x => ?_
    simp [Fits]
  rw [huniv] at hsum
  dsimp only [boolCorr]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ)⁻¹), inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum (by positivity)

/-- **Theorem 3.8 (`ck14_thm3_8_u2_parity_corr`, `[CK14]`):**
Every well-formed `U_2` circuit `C` on `n = C.varCount` inputs of size `s = C.size < 3n`
has correlation at most `3 * 2 ^ (-(3n - s)² / (135n))` with `PARITY_n`. -/
theorem ck14_thm3_8_u2_parity_corr {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) :
    let n := C.varCount
    let s := C.size
    boolCorr (fun x : Assignment n => C.eval (assignToWord x)) parityFin ≤
      3 * (2 : ℝ) ^ (-((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)))) := by
  intro n s
  obtain ⟨t, _, _, hcomp, hleaves⟩ := ck14_lemma3_6_u2_to_dt hwf hu hsize
  have hcorr := ck14_lemma3_7_dt_parity_corr t
  have hcongr : boolCorr (fun x => C.eval (assignToWord x)) parityFin = boolCorr t.eval parityFin :=
    boolCorr_congr_left (fun x => (hcomp x).symm)
  rw [hcongr]
  have hdiv : (dtLeaves t : ℝ) / (2 ^ n : ℝ) ≤
      (3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)))) / (2 ^ n : ℝ) :=
    div_le_div_of_nonneg_right hleaves (by positivity)
  have heq :
      (3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)))) / (2 ^ n : ℝ) =
      3 * (2 : ℝ) ^ (-((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ)))) := by
    have hpow_n : (2 ^ n : ℝ) = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [hpow_n, mul_div_assoc, ← Real.rpow_sub (by norm_num)]
    congr 2; ring
  exact hcorr.trans (hdiv.trans_eq heq)

/-- **Theorem 3.8 Linear-Size Regime (`s ≤ 3n - ε n`):**
For `s ≤ (3 - ε) n` with `0 < ε` (`s < 3n`, `1 ≤ n`), correlation with `PARITY_n` is at most
`3 * 2 ^ (-(ε² / 135) * n)`. -/
theorem ck14_thm3_8_linear_regime {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) {ε : ℝ} (hε : 0 ≤ ε)
    (hs_lin : (C.size : ℝ) ≤ 3 * (C.varCount : ℝ) - ε * (C.varCount : ℝ)) :
    boolCorr (fun x : Assignment C.varCount => C.eval (assignToWord x)) parityFin ≤
      3 * (2 : ℝ) ^ (-((ε ^ 2 / 135) * (C.varCount : ℝ))) := by
  have hn1 : 1 ≤ C.varCount := by omega
  have hmain := ck14_thm3_8_u2_parity_corr hwf hu hsize
  have hn_pos : (0 : ℝ) < (C.varCount : ℝ) := by exact_mod_cast hn1
  have hgap : ε * (C.varCount : ℝ) ≤ 3 * (C.varCount : ℝ) - (C.size : ℝ) := by linarith
  have hsq : (ε * (C.varCount : ℝ)) ^ 2 ≤ (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hε (le_of_lt hn_pos)) hgap 2
  have hexp : -((3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 / (135 * (C.varCount : ℝ))) ≤
      -((ε ^ 2 / 135) * (C.varCount : ℝ)) := by
    have hdiv : (ε ^ 2 / 135) * (C.varCount : ℝ) =
        (ε * (C.varCount : ℝ)) ^ 2 / (135 * (C.varCount : ℝ)) := by
      field_simp [ne_of_gt hn_pos]
    rw [hdiv]
    linarith [div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 135 * (C.varCount : ℝ))]
  have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  exact hmain.trans (mul_le_mul_of_nonneg_left h2r (by norm_num))

/-- **Theorem 3.8 Sublinear-Slack Regime (`s ≤ 3n - d`):**
For `s ≤ 3n - d` (`0 ≤ d`, `s < 3n`), correlation with `PARITY_n` is at most
`3 * 2 ^ (-(d² / (135n)))` (yielding `2^{-Ω(n^{2ε - 1})}` when `d = n^ε`, `ε > 1/2`). -/
theorem ck14_thm3_8_sublinear_regime {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) {d : ℝ} (hd : 0 ≤ d)
    (hs_sub : (C.size : ℝ) ≤ 3 * (C.varCount : ℝ) - d) :
    boolCorr (fun x : Assignment C.varCount => C.eval (assignToWord x)) parityFin ≤
      3 * (2 : ℝ) ^ (-(d ^ 2 / (135 * (C.varCount : ℝ)))) := by
  have hn1 : 1 ≤ C.varCount := by omega
  have hmain := ck14_thm3_8_u2_parity_corr hwf hu hsize
  have hn_pos : (0 : ℝ) < (C.varCount : ℝ) := by exact_mod_cast hn1
  have hgap : d ≤ 3 * (C.varCount : ℝ) - (C.size : ℝ) := by linarith
  have hsq : d ^ 2 ≤ (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hd hgap 2
  have hexp : -((3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 / (135 * (C.varCount : ℝ))) ≤
      -(d ^ 2 / (135 * (C.varCount : ℝ))) := by
    linarith [div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 135 * (C.varCount : ℝ))]
  have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  exact hmain.trans (mul_le_mul_of_nonneg_left h2r (by norm_num))

/-- Append `m` `B2Op.orOp` gates folding input coordinates `start, …, start + m - 1` onto `acc0`
starting at wire base `base`. -/
def orTailGates (base acc0 start : Nat) : Nat → List B2Gate
  | 0 => []
  | m + 1 =>
      let prev := orTailGates base acc0 start m
      let curAcc := if m = 0 then acc0 else base + m - 1
      prev ++ [⟨B2Op.orOp, curAcc, start + m⟩]

private theorem orTailGates_length (base acc0 start m : Nat) :
    (orTailGates base acc0 start m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [orTailGates]
      rw [List.length_append, ih, List.length_singleton]

private theorem orTailGates_isU2 (base acc0 start m : Nat) :
    ∀ g ∈ orTailGates base acc0 start m, g.op.isU2 = true := by
  induction m with
  | zero => intro g hg; cases hg
  | succ m ih =>
      intro g hg
      dsimp only [orTailGates] at hg
      rcases List.mem_append.mp hg with hp | hs
      · exact ih g hp
      · obtain rfl := List.mem_singleton.mp hs
        exact orOp_isU2

private theorem orTailGates_wf (base acc0 start m n : Nat)
    (hacc : acc0 < base) (hn : n ≤ base) (hsm : start + m ≤ n) :
    let gs := orTailGates base acc0 start m
    ∀ (i : Nat) (hi : i < gs.length),
      (gs[i]'hi).lhs < base + i ∧ (gs[i]'hi).rhs < base + i := by
  induction m with
  | zero => intro gs i hi; simp [gs, orTailGates] at hi
  | succ m ih =>
      intro gs i hi
      dsimp only [gs, orTailGates] at hi ⊢
      have hlen := orTailGates_length base acc0 start m
      by_cases hilt : i < (orTailGates base acc0 start m).length
      · rw [List.getElem_append_left hilt]
        exact ih (by omega) i hilt
      · have hge : (orTailGates base acc0 start m).length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have h0 : i - (orTailGates base acc0 start m).length = 0 := by
          rw [List.length_append, List.length_singleton, hlen] at hi; omega
        simp only [h0, List.getElem_cons_zero]
        split_ifs <;> omega

private def rangeAny (z : Word) (start m : Nat) : Bool :=
  (List.range m).any fun t => z.getD (start + t) false

private theorem rangeAny_succ (z : Word) (start m : Nat) :
    rangeAny z start (m + 1) = (rangeAny z start m || z.getD (start + m) false) := by
  dsimp only [rangeAny]
  rw [List.range_succ, List.any_append]
  simp

private theorem orTailGates_eval (base acc0 start m n : Nat) (init z : Word)
    (hlen : init.length = base) (_hacc : acc0 < base) (hn : n ≤ base) (hsm : start + m ≤ n)
    (hinit : ∀ j < n, OracleCircuit.lookup init j = OracleCircuit.lookup z j)
    (hz : z.length = n) :
    let vals := evalB2Gates (orTailGates base acc0 start m) init
    OracleCircuit.lookup vals (if m = 0 then acc0 else base + m - 1) =
      (OracleCircuit.lookup init acc0 || rangeAny z start m) := by
  induction m with
  | zero =>
      dsimp only [orTailGates, evalB2Gates, rangeAny]
      simp
  | succ m ih =>
      have hih := ih (by omega)
      let p := evalB2Gates (orTailGates base acc0 start m) init
      have hp_len : p.length = base + m := by
        dsimp only [p]; rw [evalB2Gates_length, hlen, orTailGates_length]
      have hsm_lt : start + m < n := by omega
      have hlu_inp : OracleCircuit.lookup p (start + m) = z.getD (start + m) false := by
        dsimp only [p]
        rw [evalB2Gates_prefix _ _ (by rw [hlen]; omega), hinit (start + m) hsm_lt]
        rfl
      dsimp only [orTailGates]
      rw [evalB2Gates_append_singleton]
      have hne0 : ¬ (m + 1 = 0) := by omega
      have hidx : base + (m + 1) - 1 = p.length := by omega
      simp only [hne0, ↓reduceIte]
      change OracleCircuit.lookup (p ++ [_]) (base + (m + 1) - 1) = _
      rw [lookup_append_singleton_eq hidx.symm, eval_orOp, hih, hlu_inp, rangeAny_succ,
        Bool.or_assoc]

/-- Explicit `U_2` circuit of size `3n - 2l - 1` (`1 ≤ l ≤ n`) computing `PARITY` of the first
`n - l + 1` coordinates OR-ed with the remaining `l - 1` coordinates, achieving correlation
`2 ^ (-(l - 1)) ≥ 2 ^ (-l)` with `PARITY_n`. -/
def approxParityU2Circuit (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n) : U2Circuit n where
  circuit :=
    let k := n - l
    let m := l - 1
    let acc0 := if k = 0 then 0 else n + 3 * k - 1
    { varCount := n
      gates := parityU2GatesAux n k ++ orTailGates (n + 3 * k) acc0 (k + 1) m
      out := .wire (if m = 0 then acc0 else (n + 3 * k) + m - 1) false }
  varCount_eq := rfl
  wellFormed := by
    let k := n - l
    let m := l - 1
    let acc0 := if k = 0 then 0 else n + 3 * k - 1
    apply B2Circuit.wellFormed_of_forall
    · dsimp only [B2Out.valid]
      rw [List.length_append, parityU2GatesAux_length, orTailGates_length]
      exact decide_eq_true (by split_ifs <;> omega)
    · intro i hi
      dsimp only at hi ⊢
      have hlen1 := parityU2GatesAux_length n (n - l)
      have hkn : n - l < n := by omega
      by_cases hilt : i < (parityU2GatesAux n (n - l)).length
      · rw [List.getElem_append_left hilt]
        exact parityU2GatesAux_wf n (n - l) hkn i hilt
      · have hge : (parityU2GatesAux n (n - l)).length ≤ i := by omega
        rw [List.getElem_append_right hge]
        have hi_sub : i - (parityU2GatesAux n (n - l)).length <
            (orTailGates (n + 3 * (n - l))
              (if n - l = 0 then 0 else n + 3 * (n - l) - 1) (n - l + 1) (l - 1)).length := by
          rw [List.length_append] at hi; omega
        have hwf2 := orTailGates_wf (n + 3 * (n - l))
          (if n - l = 0 then 0 else n + 3 * (n - l) - 1) (n - l + 1) (l - 1) n
          (by split_ifs <;> omega) (by omega) (by omega) _ hi_sub
        exact ⟨Nat.lt_of_lt_of_le hwf2.1 (by omega), Nat.lt_of_lt_of_le hwf2.2 (by omega)⟩
  isU2 := by
    intro g hg
    rcases List.mem_append.mp hg with hp | ht
    · exact parityU2GatesAux_isU2 n (n - l) g hp
    · exact orTailGates_isU2 _ _ _ _ g ht

/-- Exact gate count `3n - 2l - 1` of `approxParityU2Circuit n l`. -/
theorem approxParityU2Circuit_size (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (approxParityU2Circuit n l hl1 hln).size = 3 * n - 2 * l - 1 := by
  dsimp only [approxParityU2Circuit, U2Circuit.size, B2Circuit.size]
  rw [List.length_append, parityU2GatesAux_length, orTailGates_length]
  omega

/-- Predicate indicating whether any tail coordinate `j ≥ n - l + 1` of `x` is `true`. -/
def tailHasTrue (n l : Nat) (x : Assignment n) : Bool :=
  decide (∃ j : Fin n, n - l + 1 ≤ j.val ∧ x j = true)

/-- Target Boolean function computed by `approxParityU2Circuit n l`. -/
def approxParityFn (n l : Nat) (x : Assignment n) : Bool :=
  parity ((assignToWord x).take (n - l + 1)) || tailHasTrue n l x

private theorem rangeAny_assignToWord (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (x : Assignment n) :
    rangeAny (assignToWord x) (n - l + 1) (l - 1) = tailHasTrue n l x := by
  dsimp only [rangeAny, tailHasTrue]
  by_cases hex : ∃ j : Fin n, n - l + 1 ≤ j.val ∧ x j = true
  · rw [decide_eq_true hex, List.any_eq_true]
    obtain ⟨j, hj1, hj2⟩ := hex
    refine ⟨j.val - (n - l + 1), List.mem_range.mpr (by have := j.isLt; omega), ?_⟩
    have hidx : (n - l + 1) + (j.val - (n - l + 1)) = j.val := by omega
    rw [hidx, getD_assignToWord x j, hj2]
  · rw [decide_eq_false hex]
    by_contra ht
    have ht' : (List.range (l - 1)).any (fun t => (assignToWord x).getD (n - l + 1 + t) false) =
        true := Bool.eq_true_of_not_eq_false ht
    obtain ⟨t, ht_m, ht_b⟩ := List.any_eq_true.mp ht'
    have ht_lt : t < l - 1 := List.mem_range.mp ht_m
    have hjn : n - l + 1 + t < n := by omega
    let j : Fin n := ⟨n - l + 1 + t, hjn⟩
    apply hex
    refine ⟨j, by dsimp only [j]; omega, ?_⟩
    rw [← getD_assignToWord x j]
    exact ht_b

/-- Exact evaluation of `approxParityU2Circuit n l` as `approxParityFn n l`. -/
theorem approxParityU2Circuit_eval (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (x : Assignment n) :
    (approxParityU2Circuit n l hl1 hln).eval (assignToWord x) = approxParityFn n l x := by
  let k := n - l
  let m := l - 1
  let acc0 := if k = 0 then 0 else n + 3 * k - 1
  let init := evalB2Gates (parityU2GatesAux n k) (padInput n (assignToWord x))
  have hlen_init : init.length = n + 3 * k := by
    dsimp only [init]
    rw [evalB2Gates_length, padInput_length, parityU2GatesAux_length]
  have hacc : acc0 < n + 3 * k := by dsimp only [acc0]; split_ifs <;> omega
  have hpar := parityU2GatesAux_eval n k (by dsimp only [k]; omega)
    (assignToWord x) (assignToWord_length x)
  have htail := orTailGates_eval (n + 3 * k) acc0 (k + 1) m n init (assignToWord x)
    hlen_init hacc (by omega) (by dsimp only [k, m]; omega)
    (fun j hj => by
      dsimp only [init]
      rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hj),
        padInput_eq_self (assignToWord_length x)])
    (assignToWord_length x)
  dsimp only [U2Circuit.eval, B2Circuit.eval, approxParityU2Circuit, B2Out.eval]
  rw [Bool.xor_false, evalB2Gates_append]
  change OracleCircuit.lookup (evalB2Gates (orTailGates (n + 3 * k) acc0 (k + 1) m) init)
    (if m = 0 then acc0 else n + 3 * k + m - 1) = _
  rw [htail]
  have hpar' : OracleCircuit.lookup init acc0 = parity ((assignToWord x).take (k + 1)) := hpar
  rw [hpar', rangeAny_assignToWord n l hl1 hln x]
  rfl

private theorem parity_take_eq_of_tail_false (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n)
    (x : Assignment n) (hf : tailHasTrue n l x = false) :
    parity ((assignToWord x).take (n - l + 1)) = parityFin x := by
  have hno : ∀ j : Fin n, n - l + 1 ≤ j.val → x j = false := by
    intro j hj
    cases hxj : x j
    · rfl
    · exfalso
      have hex : ∃ q : Fin n, n - l + 1 ≤ q.val ∧ x q = true := ⟨j, hj, hxj⟩
      have ht : tailHasTrue n l x = true := by dsimp only [tailHasTrue]; exact decide_eq_true hex
      rw [hf] at ht; cases ht
  have haux : ∀ m : Nat, n - l + 1 ≤ m → m ≤ n →
      parity ((assignToWord x).take m) = parity ((assignToWord x).take (n - l + 1)) := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hbase : m + 1 = n - l + 1
        · rw [hbase]
        · have hm_ge : n - l + 1 ≤ m := by omega
          have hmlt : m < (assignToWord x).length := by rw [assignToWord_length]; omega
          rw [parity_take_succ hmlt, ih hm_ge (by omega)]
          have hlu : OracleCircuit.lookup (assignToWord x) m = x ⟨m, by omega⟩ :=
            lookup_assignToWord x (by omega)
          rw [hlu, hno ⟨m, by omega⟩ hm_ge, Bool.xor_false]
  dsimp only [parityFin]
  conv_rhs => rw [← List.take_of_length_le (Nat.le_of_eq (assignToWord_length x))]
  exact (haux n (by omega) (le_refl n)).symm

private theorem tailHasTrue_card (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (Finset.univ.filter fun x : Assignment n => tailHasTrue n l x = false).card =
      2 ^ (n - l + 1) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => j.val < n - l + 1
  have hcardS : S.card = n - l + 1 := by
    have hbij : S.card = Fintype.card (Fin (n - l + 1)) := by
      refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin (n - l + 1) → Nat) heq)
      · intro a _
        refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩
    simpa using hbij
  have heq_sub : Finset.univ.filter (fun x : Assignment n => tailHasTrue n l x = false) =
      Subcube n S := by
    refine Finset.ext fun x => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subcube, S, tailHasTrue,
      decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
    constructor
    · intro h j hj; exact h j (by omega)
    · intro h j hj; exact h j (by omega)
  rw [heq_sub, subcube_card_eq S, hcardS]

/-- **CK14 Near-Tightness Construction (`ck14_u2_parity_near_tightness`):**
For every `1 ≤ l ≤ n`, `approxParityU2Circuit n l` has `size = 3n - 2l - 1 < 3n - 2l` and
correlation `2 ^ (-(l - 1)) ≥ 2 ^ (-l)` with `PARITY_n`. -/
theorem ck14_u2_parity_near_tightness (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (approxParityU2Circuit n l hl1 hln).size = 3 * n - 2 * l - 1 ∧
    (approxParityU2Circuit n l hl1 hln).size < 3 * n - 2 * l ∧
    boolCorr (fun x : Assignment n => (approxParityU2Circuit n l hl1 hln).eval (assignToWord x))
      parityFin = ((2 : ℝ) ^ (l - 1 : Nat))⁻¹ ∧
    (2 : ℝ) ^ (-(l : ℝ)) ≤
      boolCorr (fun x : Assignment n => (approxParityU2Circuit n l hl1 hln).eval (assignToWord x))
        parityFin := by
  have hsz := approxParityU2Circuit_size n l hl1 hln
  have hcongr := boolCorr_congr_left (g := parityFin) (approxParityU2Circuit_eval n l hl1 hln)
  let Sf : Finset (Assignment n) := Finset.univ.filter fun x => tailHasTrue n l x = false
  let St : Finset (Assignment n) := Finset.univ.filter fun x => tailHasTrue n l x = true
  have huniv : Finset.univ = Sf ∪ St := by
    refine Finset.ext fun x => ?_
    dsimp only [Sf, St]
    cases h : tailHasTrue n l x <;> simp [h]
  have hdisj : Disjoint Sf St := by
    rw [Finset.disjoint_left]
    intro x hf ht
    have h1 := (Finset.mem_filter.mp hf).2
    have h2 := (Finset.mem_filter.mp ht).2
    rw [h1] at h2; cases h2
  have hsum_f : ∑ x ∈ Sf, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x)) =
      (2 ^ (n - l + 1) : ℝ) := by
    have hterm : ∀ x ∈ Sf, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x)) = 1 := by
      intro x hx
      have htf := (Finset.mem_filter.mp hx).2
      dsimp only [approxParityFn]
      rw [htf, Bool.or_false, parity_take_eq_of_tail_false n l hl1 hln x htf]
      simp [walshSignF]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      tailHasTrue_card n l hl1 hln]
    norm_cast
  have hsum_t : ∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x)) = 0 := by
    by_cases hlt : l = 1
    · subst hlt
      have hempty : St = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have htr := (Finset.mem_filter.mp hx).2
        dsimp only [tailHasTrue] at htr
        obtain ⟨j, hj, _⟩ := of_decide_eq_true htr
        have := j.isLt; omega
      rw [hempty, Finset.sum_empty]
    · have hl2 : 2 ≤ l := by omega
      have hn0 : 0 < n := by omega
      let j0 : Fin n := ⟨0, hn0⟩
      let flip0 : Assignment n → Assignment n := fun x => vecXor x (vecUnit n j0)
      have htail_flip : ∀ x, tailHasTrue n l (flip0 x) = tailHasTrue n l x := by
        intro x
        dsimp only [tailHasTrue]
        refine decide_eq_decide.mpr ⟨?_, ?_⟩ <;>
        · rintro ⟨j, hj1, hj2⟩
          have hj0 : j ≠ j0 := fun h => by
            have := congrArg Fin.val h; dsimp only [j0] at this; omega
          have hbit : flip0 x j = x j := by
            dsimp only [flip0, vecXor, vecUnit]; simp [hj0]
          exact ⟨j, hj1, by simpa [hbit] using hj2⟩
      have hflip_mem : ∀ x ∈ St, flip0 x ∈ St := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [htail_flip x]; exact (Finset.mem_filter.mp hx).2⟩
      have hflip_inv : ∀ x, flip0 (flip0 x) = x := fun x =>
        PNP.XORCommFourierSparsityCore.vecXor_cancel_right x (vecUnit n j0)
      have hneg : ∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x)) =
          -(∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x))) := by
        have hbij : ∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x)) =
            ∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l (flip0 x)) (parityFin (flip0 x))) := by
          refine (Finset.sum_bij (fun x _ => flip0 x) hflip_mem ?_ ?_ ?_).symm
          · intro x₁ _ x₂ _ heq; simpa [hflip_inv] using congrArg flip0 heq
          · intro y hy; exact ⟨flip0 y, hflip_mem y hy, hflip_inv y⟩
          · intro _ _; rfl
        calc ∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x))
            = ∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l (flip0 x))
                (parityFin (flip0 x))) := hbij
          _ = ∑ x ∈ St, -walshSignF ℝ (xor (approxParityFn n l x) (parityFin x)) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have htx : tailHasTrue n l x = true := (Finset.mem_filter.mp hx).2
              have htxf : tailHasTrue n l (flip0 x) = true := (htail_flip x).trans htx
              have ha1 : approxParityFn n l x = true := by simp [approxParityFn, htx]
              have ha2 : approxParityFn n l (flip0 x) = true := by simp [approxParityFn, htxf]
              dsimp only [flip0]
              rw [ha1, ha2, parityFin_flip]
              cases parityFin x <;> simp [walshSignF]
          _ = -(∑ x ∈ St, walshSignF ℝ (xor (approxParityFn n l x) (parityFin x))) := by
              rw [Finset.sum_neg_distrib]
      linarith
  have hcorr_eq : boolCorr (approxParityFn n l) parityFin = ((2 : ℝ) ^ (l - 1 : Nat))⁻¹ := by
    dsimp only [boolCorr]
    conv_lhs =>
      arg 1; arg 2; arg 1; rw [huniv]
    rw [Finset.sum_union hdisj, hsum_f, hsum_t, add_zero]
    have hsplit : n = (n - l + 1) + (l - 1) := by omega
    have hval : (2 ^ n : ℝ)⁻¹ * (2 ^ (n - l + 1) : ℝ) = ((2 : ℝ) ^ (l - 1 : Nat))⁻¹ := by
      conv_lhs => arg 1; arg 1; rw [hsplit, pow_add]
      have hne1 : (2 ^ (n - l + 1) : ℝ) ≠ 0 := by positivity
      field_simp [hne1]
    rw [hval, abs_of_pos (by positivity)]
  have hcorr_ge : (2 : ℝ) ^ (-(l : ℝ)) ≤ ((2 : ℝ) ^ (l - 1 : Nat))⁻¹ := by
    rw [← Real.rpow_natCast (2 : ℝ) (l - 1), ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((l - 1 : Nat) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
    linarith
  refine ⟨hsz, by omega, hcongr.trans hcorr_eq, hcorr_ge.trans_eq (hcongr.trans hcorr_eq).symm⟩

end ParityCorrelation

/-! ## Section 3: DNF Compression (`Corollary 3.10`) & Fourier Tail (`Corollary 3.11`) -/

section DNFFourierTail

/-- Signed Boolean literal over `Fin n → Bool`: `neg = false` evaluates `x var`, `neg = true`
evaluates `!(x var)`. -/
structure DNFLiteral (n : Nat) where
  -- Coordinate index queried by the literal.
  var : Fin n
  -- Negation polarity (`false` for positive `x_i`, `true` for negated `¬x_i`).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluate a single signed Boolean literal on `x : Assignment n`. -/
def DNFLiteral.eval {n : Nat} (l : DNFLiteral n) (x : Assignment n) : Bool :=
  xor (x l.var) l.neg

/-- Conjunctive DNF clause (list of signed literals) over `Fin n → Bool`. -/
abbrev DNFTerm (n : Nat) := List (DNFLiteral n)

/-- Syntactic Disjunctive Normal Form formula (list of conjunctive terms). -/
abbrev DNF (n : Nat) := List (DNFTerm n)

/-- Evaluate a conjunctive DNF term `t` on `x`. -/
def dnfTermEval {n : Nat} (t : DNFTerm n) (x : Assignment n) : Bool :=
  t.all fun l => l.eval x

/-- Evaluate a syntactic DNF `d` on `x`. -/
def dnfEval {n : Nat} (d : DNF n) (x : Assignment n) : Bool :=
  d.any fun t => dnfTermEval t x

/-- Maximum term length (clause width) of a syntactic DNF formula. -/
def dnfWidth {n : Nat} (d : DNF n) : Nat :=
  d.foldl (fun acc t => max acc t.length) 0

private theorem dnfEval_append {n : Nat} (d₁ d₂ : DNF n) (x : Assignment n) :
    dnfEval (d₁ ++ d₂) x = (dnfEval d₁ x || dnfEval d₂ x) := by
  dsimp only [dnfEval]
  exact List.any_append

private theorem dnfWidth_le_of_forall {n : Nat} (w : Nat) (d : DNF n)
    (h : ∀ t ∈ d, t.length ≤ w) : dnfWidth d ≤ w := by
  dsimp only [dnfWidth]
  have hgen : ∀ (acc : Nat), acc ≤ w →
      d.foldl (fun a t => max a t.length) acc ≤ w := by
    induction d with
    | nil => intro acc ha; exact ha
    | cons t ts ih =>
        intro acc ha
        dsimp only [List.foldl_cons]
        exact ih (fun u hu => h u (List.mem_cons_of_mem t hu)) (max acc t.length)
          (max_le ha (h t List.mem_cons_self))
  exact hgen 0 (Nat.zero_le w)

/-- Compile a `QueryDT n Bool` into an equivalent DNF by collecting all `true`-leaf paths. -/
def queryDTToDNFAux {n : Nat} (pfx : DNFTerm n) : QueryDT n Bool → DNF n
  | .leaf false => []
  | .leaf true => [pfx]
  | .branch q ch =>
      queryDTToDNFAux (⟨q, true⟩ :: pfx) (ch false) ++
      queryDTToDNFAux (⟨q, false⟩ :: pfx) (ch true)

/-- Canonical DNF induced by `QueryDT n Bool`. -/
def queryDTToDNF {n : Nat} (t : QueryDT n Bool) : DNF n :=
  queryDTToDNFAux [] t

private theorem dnfEval_queryDTToDNFAux {n : Nat} (t : QueryDT n Bool) (pfx : DNFTerm n)
    (x : Assignment n) :
    dnfEval (queryDTToDNFAux pfx t) x = (dnfTermEval pfx x && t.eval x) := by
  induction t generalizing pfx with
  | leaf out =>
      cases out
      · simp [queryDTToDNFAux, dnfEval, PNP.QueryTFNP.QueryDT.eval]
      · simp [queryDTToDNFAux, dnfEval, PNP.QueryTFNP.QueryDT.eval]
  | branch q ch ih =>
      dsimp only [queryDTToDNFAux, PNP.QueryTFNP.QueryDT.eval]
      rw [dnfEval_append, ih false _, ih true _]
      dsimp only [dnfTermEval, List.all_cons, DNFLiteral.eval]
      cases x q <;> simp

/-- `queryDTToDNF t` evaluates identically to `t.eval` on every input `x`. -/
theorem dnfEval_queryDTToDNF {n : Nat} (t : QueryDT n Bool) (x : Assignment n) :
    dnfEval (queryDTToDNF t) x = t.eval x := by
  dsimp only [queryDTToDNF]
  rw [dnfEval_queryDTToDNFAux]
  rfl

private theorem queryDTToDNFAux_length_le {n : Nat} (t : QueryDT n Bool) (pfx : DNFTerm n) :
    (queryDTToDNFAux pfx t).length ≤ dtLeaves t := by
  induction t generalizing pfx with
  | leaf out => cases out <;> simp [queryDTToDNFAux, dtLeaves]
  | branch q ch ih =>
      dsimp only [queryDTToDNFAux, dtLeaves]
      rw [List.length_append]
      exact Nat.add_le_add (ih false _) (ih true _)

private theorem queryDTToDNFAux_width_le {n : Nat} (t : QueryDT n Bool) (pfx : DNFTerm n) :
    ∀ c ∈ queryDTToDNFAux pfx t, c.length ≤ pfx.length + dtDepth t := by
  induction t generalizing pfx with
  | leaf out =>
      cases out
      · intro c hc; cases hc
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        simp [dtDepth]
  | branch q ch ih =>
      intro c hc
      dsimp only [queryDTToDNFAux] at hc
      rcases List.mem_append.mp hc with hL | hR
      · have := ih false (⟨q, true⟩ :: pfx) c hL
        dsimp only [List.length_cons, dtDepth] at this ⊢
        omega
      · have := ih true (⟨q, false⟩ :: pfx) c hR
        dsimp only [List.length_cons, dtDepth] at this ⊢
        omega

/-- `queryDTToDNF t` has at most `dtLeaves t` terms and width at most `dtDepth t`. -/
theorem queryDTToDNF_spec {n : Nat} (t : QueryDT n Bool) :
    (∀ x : Assignment n, dnfEval (queryDTToDNF t) x = t.eval x) ∧
    dnfWidth (queryDTToDNF t) ≤ dtDepth t ∧
    (queryDTToDNF t).length ≤ dtLeaves t := by
  refine ⟨dnfEval_queryDTToDNF t, ?_, queryDTToDNFAux_length_le t []⟩
  exact dnfWidth_le_of_forall _ _ fun c hc => by
    simpa using queryDTToDNFAux_width_le t [] c hc

/-- **Corollary 3.10 (`ck14_cor3_10_u2_to_dnf`, `[CK14]`):**
Every well-formed `U_2` circuit `C` on `n = C.varCount` variables of size `s = C.size < 3n`
is computed by an explicit DNF formula `D : DNF n` of width `≤ n` and size (number of terms)
at most `3 * 2 ^ (n - (3n - s)² / (135n))`. -/
theorem ck14_cor3_10_u2_to_dnf {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) :
    let n := C.varCount
    let s := C.size
    ∃ D : DNF n,
      (∀ x : Assignment n, dnfEval D x = C.eval (assignToWord x)) ∧
      dnfWidth D ≤ n ∧
      (D.length : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))) := by
  intro n s
  obtain ⟨t, _, hdep, hcomp, hleaves⟩ := ck14_lemma3_6_u2_to_dt hwf hu hsize
  obtain ⟨hd_ev, hd_w, hd_len⟩ := queryDTToDNF_spec t
  refine ⟨queryDTToDNF t, fun x => (hd_ev x).trans (hcomp x), hd_w.trans hdep, ?_⟩
  have hlen_r : ((queryDTToDNF t).length : ℝ) ≤ (dtLeaves t : ℝ) := by exact_mod_cast hd_len
  exact hlen_r.trans hleaves

/-- Hamming weight `|A|` of a Boolean subset/character `A : Assignment n`. -/
def hammingWeight {n : Nat} (A : Assignment n) : Nat :=
  (Finset.univ.filter fun i : Fin n => A i = true).card

private theorem hammingWeight_vecXor_unit_le {n : Nat} (A : Assignment n) (q : Fin n) :
    hammingWeight A ≤ hammingWeight (vecXor A (vecUnit n q)) + 1 := by
  let S₁ := Finset.univ.filter fun i : Fin n => A i = true
  let S₂ := Finset.univ.filter fun i : Fin n => (vecXor A (vecUnit n q)) i = true
  have hsub : S₁ ⊆ insert q S₂ := by
    intro i hi
    have hiA : A i = true := (Finset.mem_filter.mp hi).2
    by_cases hiq : i = q
    · subst hiq; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      dsimp only [vecXor, vecUnit]
      simp [hiq, hiA]
  calc hammingWeight A = S₁.card := rfl
    _ ≤ (insert q S₂).card := Finset.card_le_card hsub
    _ ≤ S₂.card + 1 := Finset.card_insert_le q S₂

/-- Every `QueryDT` of depth `d` has Fourier degree `≤ d` (`f̂(A) = 0` whenever `d < |A|`). -/
theorem fourierCoeff_queryDT_eq_zero_of_dtDepth_lt {n : Nat} :
    ∀ (t : QueryDT n Bool) (A : Assignment n),
      dtDepth t < hammingWeight A → fourierCoeff ℝ (boolSign ℝ t.eval) A = 0
  | .leaf out, A, hlt => by
      have hne0 : A ≠ vecZero n := by
        intro h0
        rw [h0] at hlt
        have hw0 : hammingWeight (vecZero n) = 0 := by
          dsimp only [hammingWeight, vecZero]
          simp
        omega
      change fourierCoeff ℝ (fun _ : Assignment n => walshSignF ℝ out) A = 0
      rw [fourierCoeff_const (by norm_num) _ A]
      simp [hne0]
  | .branch q ch, A, _ => by
      let fF := boolSign ℝ (ch false).eval
      let fT := boolSign ℝ (ch true).eval
      have hdecomp : boolSign ℝ (PNP.QueryTFNP.QueryDT.branch q ch).eval = fun x : Assignment n =>
          (2 : ℝ)⁻¹ * (fF x + fF x * walshCharF ℝ (vecUnit n q) x +
            fT x - fT x * walshCharF ℝ (vecUnit n q) x) := by
        funext x
        by_cases hxq : x q
        · simp [boolSign, PNP.QueryTFNP.QueryDT.eval, fF, fT, walshCharF, f2Dot_unit_left,
            walshSignF, hxq]
          ring
        · simp [boolSign, PNP.QueryTFNP.QueryDT.eval, fF, fT, walshCharF, f2Dot_unit_left,
            walshSignF, hxq]
          ring
      have hshift : ∀ (g : Assignment n → ℝ),
          fourierCoeff ℝ (fun x => g x * walshCharF ℝ (vecUnit n q) x) A =
            fourierCoeff ℝ g (vecXor A (vecUnit n q)) := by
        intro g
        dsimp only [fourierCoeff]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_assoc, walshCharF_mul_left ℝ (vecUnit n q) A x,
          PNP.XORCommFourierSparsityCore.vecXor_comm]
      have hlin : fourierCoeff ℝ (boolSign ℝ (PNP.QueryTFNP.QueryDT.branch q ch).eval) A =
          (2 : ℝ)⁻¹ * (fourierCoeff ℝ fF A + fourierCoeff ℝ fF (vecXor A (vecUnit n q)) +
            fourierCoeff ℝ fT A - fourierCoeff ℝ fT (vecXor A (vecUnit n q))) := by
        rw [hdecomp, fourierCoeff_smul]
        congr 1
        rw [fourierCoeff_sub, fourierCoeff_add, fourierCoeff_add, hshift fF, hshift fT]
      have hxor_lt : ∀ {d : Nat}, d + 1 ≤ dtDepth (.branch q ch) →
          d < hammingWeight A ∧ d < hammingWeight (vecXor A (vecUnit n q)) := by
        intro d hd
        have hstep := hammingWeight_vecXor_unit_le A q
        omega
      have hF1 : dtDepth (ch false) < hammingWeight A :=
        (hxor_lt (by dsimp only [dtDepth]; exact Nat.succ_le_succ (Nat.le_max_left _ _))).1
      have hF2 : dtDepth (ch false) < hammingWeight (vecXor A (vecUnit n q)) :=
        (hxor_lt (by dsimp only [dtDepth]; exact Nat.succ_le_succ (Nat.le_max_left _ _))).2
      have hT1 : dtDepth (ch true) < hammingWeight A :=
        (hxor_lt (by dsimp only [dtDepth]; exact Nat.succ_le_succ (Nat.le_max_right _ _))).1
      have hT2 : dtDepth (ch true) < hammingWeight (vecXor A (vecUnit n q)) :=
        (hxor_lt (by dsimp only [dtDepth]; exact Nat.succ_le_succ (Nat.le_max_right _ _))).2
      have ihF1 := fourierCoeff_queryDT_eq_zero_of_dtDepth_lt (ch false) A hF1
      have ihF2 := fourierCoeff_queryDT_eq_zero_of_dtDepth_lt (ch false) (vecXor A (vecUnit n q)) hF2
      have ihT1 := fourierCoeff_queryDT_eq_zero_of_dtDepth_lt (ch true) A hT1
      have ihT2 := fourierCoeff_queryDT_eq_zero_of_dtDepth_lt (ch true) (vecXor A (vecUnit n q)) hT2
      rw [hlin, ihF1, ihF2, ihT1, ihT2]
      ring

/-- Depth-`k` truncation of a `QueryDT n Bool`, clamping paths longer than `k` to `false`. -/
def dtTrunc {n : Nat} : Nat → QueryDT n Bool → QueryDT n Bool
  | 0, .branch _ _ => .leaf false
  | _, .leaf v => .leaf v
  | k + 1, .branch q ch => .branch q (fun b => dtTrunc k (ch b))

/-- `dtTrunc k t` always has depth at most `k`. -/
theorem dtDepth_dtTrunc_le {n : Nat} : ∀ (k : Nat) (t : QueryDT n Bool), dtDepth (dtTrunc k t) ≤ k
  | 0, .leaf _ => Nat.zero_le 0
  | 0, .branch _ _ => Nat.zero_le 0
  | _ + 1, .leaf _ => Nat.zero_le _
  | k + 1, .branch q ch => by
      dsimp only [dtTrunc, dtDepth]
      exact Nat.succ_le_succ (max_le (dtDepth_dtTrunc_le k (ch false)) (dtDepth_dtTrunc_le k (ch true)))

private theorem freshQueryDT_dtTrunc {n : Nat} (k : Nat) {S : Finset (Fin n)} {t : QueryDT n Bool}
    (hfr : FreshQueryDT S t) : FreshQueryDT S (dtTrunc k t) := by
  induction k generalizing S t with
  | zero => cases t <;> trivial
  | succ k ih =>
      cases t with
      | leaf _ => trivial
      | branch q ch =>
          exact ⟨hfr.1, fun b => ih (hfr.2 b)⟩

private theorem freshQueryDT_trunc_disagree_card {n : Nat} :
    ∀ (k : Nat) {S : Finset (Fin n)} {t : QueryDT n Bool}, FreshQueryDT S t →
      ((Subcube n S).filter fun x => decide (t.eval x ≠ (dtTrunc k t).eval x)).card ≤
        dtLeaves t * 2 ^ (S.card - k)
  | _, S, .leaf _, _ => by
      simp [dtTrunc]
  | 0, S, .branch q ch, _ => by
      calc ((Subcube n S).filter fun x =>
              decide ((PNP.QueryTFNP.QueryDT.branch q ch).eval x ≠
                (dtTrunc 0 (.branch q ch)).eval x)).card
          ≤ (Subcube n S).card := Finset.card_filter_le _ _
        _ = 2 ^ S.card := subcube_card_eq S
        _ = 1 * 2 ^ (S.card - 0) := by simp
        _ ≤ dtLeaves (.branch q ch) * 2 ^ (S.card - 0) :=
            Nat.mul_le_mul_right _ (dtLeaves_pos _)
  | k + 1, S, .branch q ch, ⟨hq, hch⟩ => by
      let P_b (b : Bool) (x : Assignment n) : Bool :=
        decide ((ch b).eval x ≠ (dtTrunc k (ch b)).eval x)
      have hP_congr : ∀ b : Bool, ∀ x y : Assignment n,
          (∀ j ∈ S.erase q, x j = y j) → P_b b x = P_b b y := by
        intro b x y heq
        dsimp only [P_b]
        rw [freshQueryDT_eval_congr (hch b) heq,
          freshQueryDT_eval_congr (freshQueryDT_dtTrunc k (hch b)) heq]
      let Af := (Subcube n S).filter fun x => (x q == false && P_b false x) = true
      let At := (Subcube n S).filter fun x => (x q == true && P_b true x) = true
      have hunion :
          ((Subcube n S).filter fun x =>
            decide ((PNP.QueryTFNP.QueryDT.branch q ch).eval x ≠
              (dtTrunc (k + 1) (.branch q ch)).eval x)) = Af ∪ At := by
        refine Finset.ext fun x => ?_
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
        dsimp only [dtTrunc, PNP.QueryTFNP.QueryDT.eval, P_b]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨hxS, hne⟩
          cases hxq : x q <;> simp [hxq] at hne ⊢
          · exact ⟨hxS, hne⟩
          · exact ⟨hxS, hne⟩
        · rintro (⟨hxS, hxq, hne⟩ | ⟨hxS, hxq, hne⟩) <;>
          · refine ⟨hxS, ?_⟩; simp [hxq, hne]
      have hdisj : Disjoint Af At := by
        rw [Finset.disjoint_left]
        intro x hxf hxt
        have hf := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hxf).2).1
        have ht := ((Bool.and_eq_true _ _).mp (Finset.mem_filter.mp hxt).2).1
        simp only [beq_iff_eq] at hf ht
        rw [hf] at ht; cases ht
      have hcard_f : Af.card = ((Subcube n (S.erase q)).filter fun x => P_b false x = true).card :=
        subcube_var_split S hq false (P_b false) (hP_congr false)
      have hcard_t : At.card = ((Subcube n (S.erase q)).filter fun x => P_b true x = true).card :=
        subcube_var_split S hq true (P_b true) (hP_congr true)
      have ihf := freshQueryDT_trunc_disagree_card k (hch false)
      have iht := freshQueryDT_trunc_disagree_card k (hch true)
      have hsub_card : (S.erase q).card - k = S.card - (k + 1) := by
        have h1 := Finset.card_erase_add_one hq
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_f, hcard_t]
      dsimp only [P_b] at ihf iht ⊢
      rw [hsub_card] at ihf iht
      dsimp only [dtLeaves]
      have hsum :
          ((Subcube n (S.erase q)).filter fun x =>
              decide ((ch false).eval x ≠ (dtTrunc k (ch false)).eval x)).card +
            ((Subcube n (S.erase q)).filter fun x =>
              decide ((ch true).eval x ≠ (dtTrunc k (ch true)).eval x)).card ≤
            (dtLeaves (ch false) + dtLeaves (ch true)) * 2 ^ (S.card - (k + 1)) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add ihf iht
      simpa using hsum

/-- Parseval Fourier tail bound for any non-redundant `QueryDT n Bool`:
`∑_{A : k < |A|} f̂(A)² ≤ 4 * dtLeaves t / 2 ^ k`. -/
theorem queryDT_fourier_tail_le {n : Nat} (t : QueryDT n Bool) (hfr : FreshQueryDT Finset.univ t)
    (k : Nat) :
    ∑ A ∈ Finset.univ.filter (fun A : Assignment n => k < hammingWeight A),
        (fourierCoeff ℝ (boolSign ℝ t.eval) A) ^ 2 ≤
      4 * (dtLeaves t : ℝ) / (2 ^ k : ℝ) := by
  by_cases hkn : n < k
  · have hempty : Finset.univ.filter (fun A : Assignment n => k < hammingWeight A) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
      have hlt : k < hammingWeight A := (Finset.mem_filter.mp hA).2
      have hle : hammingWeight A ≤ n :=
        (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
      omega
    rw [hempty, Finset.sum_empty]
    positivity
  · have hk_le_n : k ≤ n := Nat.le_of_not_lt hkn
    let f := boolSign ℝ t.eval
    let g := boolSign ℝ (dtTrunc k t).eval
    let S := Finset.univ.filter (fun A : Assignment n => k < hammingWeight A)
    have hzero : ∀ A ∈ S, fourierCoeff ℝ g A = 0 := by
      intro A hA
      have hlt : dtDepth (dtTrunc k t) < hammingWeight A :=
        lt_of_le_of_lt (dtDepth_dtTrunc_le k t) (Finset.mem_filter.mp hA).2
      exact fourierCoeff_queryDT_eq_zero_of_dtDepth_lt (dtTrunc k t) A hlt
    have hsub_sum : ∑ A ∈ S, (fourierCoeff ℝ f A) ^ 2 ≤
        ∑ A : Assignment n, (fourierCoeff ℝ (fun x => f x - g x) A) ^ 2 := by
      have hcongr : ∑ A ∈ S, (fourierCoeff ℝ f A) ^ 2 =
          ∑ A ∈ S, (fourierCoeff ℝ (fun x => f x - g x) A) ^ 2 := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [fourierCoeff_sub, hzero A hA, sub_zero]
      rw [hcongr]
      exact Finset.sum_le_univ_sum_of_nonneg fun A => sq_nonneg _
    have hpars := parseval_identity (F := ℝ) (by norm_num) (fun x => f x - g x)
    let Dis : Finset (Assignment n) :=
      Finset.univ.filter fun x => decide (t.eval x ≠ (dtTrunc k t).eval x)
    have hdis_sum : ∑ x : Assignment n, (f x - g x) ^ 2 = 4 * (Dis.card : ℝ) := by
      have hpt : ∀ x : Assignment n,
          (f x - g x) ^ 2 = if t.eval x ≠ (dtTrunc k t).eval x then (4 : ℝ) else 0 := by
        intro x
        dsimp only [f, g, boolSign, walshSignF]
        cases t.eval x <;> cases (dtTrunc k t).eval x <;> norm_num
      rw [Finset.sum_congr rfl fun x _ => hpt x]
      have hfilter : ∑ x : Assignment n, (if t.eval x ≠ (dtTrunc k t).eval x then (4 : ℝ) else 0) =
          ∑ _x ∈ Dis, (4 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by simp
      rw [hfilter, Finset.sum_const, nsmul_eq_mul]
      ring
    have hdis_card : (Dis.card : ℝ) ≤ (dtLeaves t : ℝ) * (2 ^ (n - k) : ℝ) := by
      have hraw := freshQueryDT_trunc_disagree_card k hfr
      rw [subcube_univ, Finset.card_univ, Fintype.card_fin] at hraw
      exact_mod_cast hraw
    have hpow_le : (2 ^ (n - k) : ℝ) / (2 ^ n : ℝ) ≤ (2 ^ k : ℝ)⁻¹ := by
      have h1 : (2 ^ (n - k) : ℝ) * (2 ^ k : ℝ) = (2 ^ n : ℝ) := by
        rw [← pow_add]
        exact_mod_cast congrArg (2 ^ ·) (Nat.sub_add_cancel hk_le_n)
      rw [div_le_iff₀ (by positivity)]
      calc (2 ^ (n - k) : ℝ) ≤ (2 ^ n : ℝ) / (2 ^ k : ℝ) :=
            (le_div_iff₀ (by positivity)).mpr (le_of_eq h1)
        _ = (2 ^ k : ℝ)⁻¹ * (2 ^ n : ℝ) := by ring
    calc ∑ A ∈ S, (fourierCoeff ℝ f A) ^ 2
        ≤ ∑ A : Assignment n, (fourierCoeff ℝ (fun x => f x - g x) A) ^ 2 := hsub_sum
      _ = (2 ^ n : ℝ)⁻¹ * (4 * (Dis.card : ℝ)) := by rw [hpars, hdis_sum]
      _ ≤ (2 ^ n : ℝ)⁻¹ * (4 * ((dtLeaves t : ℝ) * (2 ^ (n - k) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdis_card (by norm_num))
            (by positivity)
      _ = 4 * (dtLeaves t : ℝ) * ((2 ^ (n - k) : ℝ) / (2 ^ n : ℝ)) := by ring
      _ ≤ 4 * (dtLeaves t : ℝ) * (2 ^ k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = 4 * (dtLeaves t : ℝ) / (2 ^ k : ℝ) := by rw [div_eq_mul_inv]

/-- **Corollary 3.11 (`ck14_cor3_11_u2_fourier_tail`, `[CK14]` with `C.IsU2` Restored):**
Every well-formed `U_2` circuit `C` on `n = C.varCount` inputs of size `s = C.size < 3n`
concentrates nearly all Fourier mass below degree `n - (3n - s)² / (270n)`:
`∑_{|A| > n - (3n - s)² / (270n)} f̂(A)² ≤ 24 * 2 ^ (-(3n - s)² / (270n))`. -/
theorem ck14_cor3_11_u2_fourier_tail {C : B2Circuit} (hwf : C.WellFormed) (hu : C.IsU2)
    (hsize : C.size < 3 * C.varCount) :
    let n := C.varCount
    let s := C.size
    ∑ A ∈ Finset.univ.filter (fun A : Assignment n =>
        (n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (270 * (n : ℝ)) < (hammingWeight A : ℝ)),
      (fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) A) ^ 2 ≤
        24 * (2 : ℝ) ^ (-((3 * (n : ℝ) - (s : ℝ)) ^ 2 / (270 * (n : ℝ)))) := by
  intro n s
  obtain ⟨t, hfr, _, hcomp, hleaves⟩ := ck14_lemma3_6_u2_to_dt hwf hu hsize
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let delta : ℝ := (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (135 * (n : ℝ))
  have hdelta_nn : 0 ≤ delta := by positivity
  have hhalf_eq : delta / 2 = (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (270 * (n : ℝ)) := by
    dsimp only [delta]; ring
  have hhalf_lt_n : delta / 2 < (n : ℝ) := by
    rw [hhalf_eq]
    have hgap_nn : 0 ≤ 3 * (n : ℝ) - (s : ℝ) := by
      have : (s : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast le_of_lt hsize
      linarith
    have hgap_le : 3 * (n : ℝ) - (s : ℝ) ≤ 3 * (n : ℝ) := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
    have hsq : (3 * (n : ℝ) - (s : ℝ)) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by nlinarith
    have hdiv : (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (270 * (n : ℝ)) ≤ (n : ℝ) / 30 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hm_lt_n : Nat.floor (delta / 2) < n := by
    rw [Nat.floor_lt (by positivity)]
    exact hhalf_lt_n
  let mStep : Nat := Nat.floor (delta / 2) + 1
  have hmStep_le : mStep ≤ n := hm_lt_n
  let k : Nat := n - mStep
  have hmStep_gt : delta / 2 < (mStep : ℝ) := by
    dsimp only [mStep]
    push_cast
    exact Nat.lt_floor_add_one (delta / 2)
  have hmStep_le_r : (mStep : ℝ) ≤ delta / 2 + 1 := by
    dsimp only [mStep]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ delta / 2)]
  have hk_r : (k : ℝ) = (n : ℝ) - (mStep : ℝ) := Nat.cast_sub hmStep_le
  have hk_lt_thresh : (k : ℝ) < (n : ℝ) - delta / 2 := by linarith
  have hk_ge_thresh : (n : ℝ) - delta / 2 - 1 ≤ (k : ℝ) := by linarith
  let S_hi : Finset (Assignment n) := Finset.univ.filter fun A : Assignment n =>
    (n : ℝ) - (3 * (n : ℝ) - (s : ℝ)) ^ 2 / (270 * (n : ℝ)) < (hammingWeight A : ℝ)
  let S_k : Finset (Assignment n) := Finset.univ.filter fun A : Assignment n => k < hammingWeight A
  have hsub : S_hi ⊆ S_k := by
    intro A hA
    have hlt_r := (Finset.mem_filter.mp hA).2
    rw [← hhalf_eq] at hlt_r
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.cast_lt.mp (lt_trans hk_lt_thresh hlt_r)⟩
  have hsum_congr : ∑ A ∈ S_hi,
        (fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) A) ^ 2 =
      ∑ A ∈ S_hi, (fourierCoeff ℝ (boolSign ℝ t.eval) A) ^ 2 := by
    refine Finset.sum_congr rfl fun A _ => ?_
    have hfn : (fun x => C.eval (assignToWord x)) = t.eval := funext fun x => (hcomp x).symm
    rw [hfn]
  have hsum_le : ∑ A ∈ S_hi, (fourierCoeff ℝ (boolSign ℝ t.eval) A) ^ 2 ≤
      ∑ A ∈ S_k, (fourierCoeff ℝ (boolSign ℝ t.eval) A) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have htail := queryDT_fourier_tail_le t hfr k
  have hbd : 4 * (dtLeaves t : ℝ) / (2 ^ k : ℝ) ≤ 24 * (2 : ℝ) ^ (-(delta / 2)) := by
    have h4l : 4 * (dtLeaves t : ℝ) / (2 ^ k : ℝ) ≤
        4 * (3 * (2 : ℝ) ^ ((n : ℝ) - delta)) / (2 ^ k : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hleaves (by norm_num)) (by positivity)
    have h2k : (2 ^ k : ℝ) = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    have hexp : (n : ℝ) - delta - (k : ℝ) ≤ 1 - delta / 2 := by linarith
    have hpow : (2 : ℝ) ^ ((n : ℝ) - delta) / (2 ^ k : ℝ) = (2 : ℝ) ^ ((n : ℝ) - delta - (k : ℝ)) := by
      rw [h2k, ← Real.rpow_sub (by norm_num)]
    have hrpow_le : (2 : ℝ) ^ ((n : ℝ) - delta - (k : ℝ)) ≤ (2 : ℝ) ^ (1 - delta / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h1 : (2 : ℝ) ^ (1 - delta / 2) = 2 * (2 : ℝ) ^ (-(delta / 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
    calc 4 * (dtLeaves t : ℝ) / (2 ^ k : ℝ)
        ≤ 4 * (3 * (2 : ℝ) ^ ((n : ℝ) - delta)) / (2 ^ k : ℝ) := h4l
      _ = 12 * ((2 : ℝ) ^ ((n : ℝ) - delta) / (2 ^ k : ℝ)) := by ring
      _ = 12 * (2 : ℝ) ^ ((n : ℝ) - delta - (k : ℝ)) := by rw [hpow]
      _ ≤ 12 * (2 : ℝ) ^ (1 - delta / 2) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
      _ = 24 * (2 : ℝ) ^ (-(delta / 2)) := by rw [h1]; ring
  rw [hhalf_eq] at hbd
  exact (hsum_congr.trans_le (hsum_le.trans (htail.trans hbd)))

private theorem boolSign_parityFin_eq_walshChar (n : Nat) :
    boolSign ℝ (parityFin (n := n)) = walshCharF ℝ (allOnes n) := by
  funext x
  dsimp only [boolSign, walshCharF]
  rw [parityFin_eq_f2Dot_allOnes]

/-- Exact top-degree Fourier spectrum of `parityB2Circuit n`: for any `n ≥ 1`, `parityB2Circuit n`
is a well-formed `B_2` circuit of size `n - 1 < 3n` whose Fourier mass above ANY degree
threshold `< n` (including CK14's `n - (3n - s)² / (270n)`) equals `1`, directly falsifying
`Corollary 3.11` when `C.IsU2` is omitted (e.g. `24 * 2 ^ (-(3n - (n - 1))² / (270n)) < 1` for
all `n ≥ 350`). -/
theorem ck14_parityB2_fourier_counterexample (n : Nat) (hn : 1 ≤ n) :
    let C := parityB2Circuit n
    C.WellFormed ∧ C.varCount = n ∧ C.size = n - 1 ∧ C.size < 3 * C.varCount ∧
    fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) (allOnes n) = 1 ∧
    ∑ A ∈ Finset.univ.filter (fun A : Assignment n =>
        (n : ℝ) - (3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)) < (hammingWeight A : ℝ)),
      (fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) A) ^ 2 = 1 ∧
    (350 ≤ n →
      24 * (2 : ℝ) ^ (-((3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)))) < 1) := by
  intro C
  obtain ⟨hwf, hvc, hsz, hev⟩ := parityB2Circuit_spec n
  have hfn : (fun x : Assignment n => C.eval (assignToWord x)) = parityFin := by
    funext x
    have hlen : (assignToWord x).length = n := assignToWord_length x
    dsimp only [C]
    rw [hev (assignToWord x) hlen]
    rfl
  have hcoeff : ∀ A : Assignment n,
      fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) A =
        if A = allOnes n then 1 else 0 := fun A => by
    rw [hfn, boolSign_parityFin_eq_walshChar n, fourierCoeff_walshChar (by norm_num)]
  have hw_ones : hammingWeight (allOnes n) = n := by
    dsimp only [hammingWeight, allOnes]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hgap_pos : (0 : ℝ) < (3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)) := by
    have hs_lt : (C.size : ℝ) < 3 * (n : ℝ) := by rw [hsz]; exact_mod_cast (by omega : n - 1 < 3 * n)
    have : 0 < 3 * (n : ℝ) - (C.size : ℝ) := by linarith
    positivity
  have hmem : allOnes n ∈ Finset.univ.filter (fun A : Assignment n =>
      (n : ℝ) - (3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)) < (hammingWeight A : ℝ)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hw_ones]
    linarith
  have hsum : ∑ A ∈ Finset.univ.filter (fun A : Assignment n =>
        (n : ℝ) - (3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)) < (hammingWeight A : ℝ)),
      (fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) A) ^ 2 = 1 := by
    have hpt : ∀ A : Assignment n,
        (fourierCoeff ℝ (boolSign ℝ (fun x => C.eval (assignToWord x))) A) ^ 2 =
          if A = allOnes n then (1 : ℝ) else 0 := fun A => by
      rw [hcoeff A]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun A _ => hpt A, Finset.sum_ite_eq']
    simp [hmem]
  refine ⟨hwf, hvc, hsz, by rw [hvc, hsz]; omega, ?_, hsum, fun hn350 => ?_⟩
  · simp [hcoeff (allOnes n)]
  · have hs_eq : (C.size : ℝ) = (n : ℝ) - 1 := by
      rw [hsz, Nat.cast_sub hn, Nat.cast_one]
    have h5 : (5 : ℝ) < (3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)) := by
      rw [hs_eq, lt_div_iff₀ (by positivity)]
      have hn350_r : (350 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn350
      nlinarith
    have hpow5 : (2 : ℝ) ^ (-((3 * (n : ℝ) - (C.size : ℝ)) ^ 2 / (270 * (n : ℝ)))) <
        (2 : ℝ) ^ (-(5 : ℝ)) := by
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      linarith
    have h24 : 24 * (2 : ℝ) ^ (-(5 : ℝ)) = 3 / 4 := by norm_num
    linarith

/-- Concrete finite `n = 8` witness for `ck14_parityB2_fourier_counterexample`: `parityB2Circuit 8`
has size `7 < 24` over `B_2` and 100% Fourier mass at degree `8`. -/
theorem ck14_e2_parityB2_8_witness :
    (parityB2Circuit 8).WellFormed ∧
    (parityB2Circuit 8).size = 7 ∧
    (parityB2Circuit 8).size < 3 * (parityB2Circuit 8).varCount ∧
    fourierCoeff ℝ (boolSign ℝ (fun x => (parityB2Circuit 8).eval (assignToWord x))) (allOnes 8) = 1 := by
  have h := ck14_parityB2_fourier_counterexample 8 (by decide)
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end DNFFourierTail

end PNP.CK14DTAndParityCorrTheorem
