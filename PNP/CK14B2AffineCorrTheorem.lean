/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CK14DTAndParityCorrTheorem
import PNP.GPT22DirectionalAffineExtractorCore
import PNP.GrandBarrierSynthesis

/-!
# Chen–Kabanets (2014) `B_2` Parity-Tree Conversion, Affine-Extractor Correlation, & Atlas

Formalizes the `B_2` parity-decision-tree conversion, affine-extractor correlation bounds, explicit
quadratic-trace instantiation, and full Chen–Kabanets synthesis from Section 4 of Ruiwen Chen and
Valentine Kabanets, *Correlation Bounds and `#SAT` Algorithms for Small Linear-Size Circuits*
(ECCC Report No. 184, 2014, `https://eccc.weizmann.ac.il/report/2014/184/`; COCOON 2015, LNCS
pp. 211–222, `https://doi.org/10.1007/978-3-319-21398-9_17`; *Theoretical Computer Science* 654,
pp. 2–10, 2016, `https://doi.org/10.1016/j.tcs.2016.05.005`), with zero direct `Mathlib` imports:

1. **`B_2` Twig Expansion, Triangular Pivot Independence, & `Lemma 4.6` (`Section 1`):**
   - Compiles general `GenPDT Bool` trees (supporting `.var`, `.twig`, and `.parity`) into
     `ParityDT n Bool` (`genPDTToParityDT`), proving exact evaluation equivalence on `FreshTree`
     inputs while handling affine constant offsets `f.const`.
   - Proves the upper-triangular pivot invariant (`PivotedEqs`) along every root-to-leaf cell
     (`freshParityDT_cells_pivoted`), deriving both explicit cell feasibility
     (`exists_satisfying_of_pivoted`) and full `𝔽₂`-linear independence of every leaf's parity
     queries (`eqs_linearIndependent_of_pivoted`, matching Chen–Kabanets Section 4).
   - Instantiates the shared `27 < 32` potential theorem (`buildGenPDT_expandedLeaves_le_prob`) and
     `Lemma 4.2` to establish **`Lemma 4.6`** (`ck14_lemma4_6_b2_to_pdt`): every well-formed `B_2`
     circuit of size `s < 2.5n` is computed by a non-redundant `ParityDT n Bool` of depth `≤ n` and
     at most `3 * 2 ^ (n - (2.5n - s)^2 / (120n))` leaves.
2. **Affine-Subspace Cell Partition, `Lemma 4.7`, `Theorem 4.8`, & `quadTraceFn` (`Section 2`):**
   - Bridges leaf cells `AffineCell n Bool` to `HHLAffineSubspaceFourierCore.LinearSubspace n`
     (`eqsSubspace`), proving exact dimension `dim(V_c) + c.eqs.length = n` via Rank–Nullity and
     surjectivity from `exists_satisfying_of_pivoted`.
   - Proves **`Lemma 4.7`** (`ck14_lemma4_7_pdt_affine_extractor_corr`): every `FreshParityDT` tree
     has correlation at most `ε + T.leaves / 2 ^ (n - r)` with any `(d, ε)`-affine extractor
     (`d ≤ r ≤ n`).
   - Derives **`Theorem 4.8`** (`ck14_thm4_8_b2_affine_extractor_corr`) parameterized over
     `GPT22DirectionalAffineExtractorCore.IsAffineExtractor`, plus an explicit unconditional
     instantiation on `quadTraceFn` (`ck14_quad_trace_pdt_corr`) in its valid `(n / 2 + c, 2^{-c})`
     bent-extractor regime.
3. **Full Chen–Kabanets Atlas & Barrier Synthesis (`Section 3`):**
   - Assembles `ck14_peano_free_atlas` (unconditional in `[propext, Classical.choice, Quot.sound]`)
     and `ck14_grand_capstone` (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`).
-/

namespace PNP.CK14B2AffineCorrTheorem

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod vecZMod_zero vecZMod_xor vecZMod_injective
    vecXor_comm vecXor_cancel_right f2Dot f2Dot_comm f2Dot_zero_left f2Dot_xor_left
    f2Dot_xor_right f2Dot_unit_left f2Dot_unit_right walshSignF walshSignF_xor
    ParityDT ParityDT.eval ParityDT.depth ParityDT.leaves ParityDT.leaves_pos
    ParityDT.ComputesFn AffineCell AffineCell.mem boolSign)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceEmbed vecZMod_subspaceEmbed_mem
    mem_subspace_iff_exists_subspaceEmbed)
open PNP.GPT22DirectionalAffineExtractorCore
  (GF2 affBias affBias_eq_avg IsAffineExtractor quadTraceFn gpt22_lemma14_quad_trace_extractor)
open PNP.NearMaxCircuitAndLinearBounds (B2Op B2Circuit B2Out Word)
open PNP.CK14GateElimSubstCore
  (XorForm evalXorForm evalXorList evalXorList_cons opBadVal opGoodVal
    activeVars activeVarCount activeVarCount_le_varCount activeVarCount_drop_one
    activeVarCount_drop_two mu mu_literal simplifyCK14 simplifyCK14_spec)
open PNP.CK14GateElimShrinkCore
  (B2StepLabel applyStep b2ShrinkLabel? ck14_lemma4_1_b2_shrink)
open PNP.CK14SharpSATCountTheorem
  (B2ShrinkInv b2TraceStep runCircuitTrace ck14_lemma4_2_b2_concentration
    GenPDT GenPDT.eval GenPDT.leaves assignToWord assignToWord_length getD_assignToWord
    b2SharpSATTree b2Tree_fresh_and_eval b2ShrinkLabel_parity_supp_active FreshTree
    real_exp_neg_le_two_rpow_neg ck14_thm3_4_u2_sharpSAT ck14_cor3_5_u2_sharpSAT
    ck14_thm4_3_b2_sharpSAT)
open PNP.CK14DTAndParityCorrTheorem
  (buildGenPDT_expandedLeaves_le_prob genPDTExpandedLeaves genPDTExpandedLeaves_pos
    boolCorr boolCorr_congr_left parityFin ck14_lemma3_6_u2_to_dt
    ck14_lemma3_7_dt_parity_corr ck14_thm3_8_u2_parity_corr ck14_u2_parity_near_tightness
    ck14_cor3_10_u2_to_dnf ck14_cor3_11_u2_fourier_tail ck14_parityB2_fourier_counterexample)
open PNP.IK10MomentMethodChernoffCore (ProbDist unifProbDist probEvent)

/-! ## Section 1: `B_2` Twig Expansion, Pivot Linear Independence, & `Lemma 4.6` -/

section B2ToParityDT

/-- Encode a list of coordinate indices `supp` into its `𝔽₂` characteristic vector in
`Assignment n`. -/
def xorListToVec (n : Nat) (supp : List Nat) : Assignment n :=
  fun i => decide (i.val ∈ supp)

private theorem f2Dot_xorListToVec {n : Nat} (x : Assignment n) :
    ∀ {xs : List Nat}, xs.Nodup → (∀ q ∈ xs, q < n) →
      f2Dot (xorListToVec n xs) x = evalXorList xs (assignToWord x)
  | [], _, _ => by
      have h0 : xorListToVec n [] = vecZero n := by
        funext i; simp [xorListToVec, vecZero]
      rw [h0, f2Dot_zero_left]
      rfl
  | a :: as, hnd, hlt => by
      have ha : a < n := hlt a List.mem_cons_self
      have hnd_c := List.nodup_cons.mp hnd
      let fa : Fin n := ⟨a, ha⟩
      have heq_vec : xorListToVec n (a :: as) = vecXor (vecUnit n fa) (xorListToVec n as) := by
        funext i
        dsimp only [xorListToVec, vecXor, vecUnit]
        by_cases hia : i.val = a
        · have hifa : i = fa := Fin.ext hia
          subst hifa
          have hfa : fa.val = a := rfl
          simp [hfa, hnd_c.1]
        · have hne : i ≠ fa := fun h => hia (congrArg Fin.val h)
          simp [hia, hne]
      rw [heq_vec, f2Dot_xor_left, f2Dot_unit_left, evalXorList_cons,
        f2Dot_xorListToVec x hnd_c.2 fun q hq => hlt q (List.mem_cons_of_mem a hq),
        getD_assignToWord x fa]

/-- Compile any `GenPDT Bool` tree (`.var`, `.twig`, and `.parity`) into a standard
`ParityDT n Bool`, expanding twigs (`2 * good + bad`) and translating `.parity f _` into a
linear query `xorListToVec n f.supp` with constant-offset adjustment `xor f.const b`. -/
def genPDTToParityDT (n : Nat) : GenPDT Bool → ParityDT n Bool
  | .leaf v => .leaf v
  | .branch (.var i) k =>
      if hi : i < n then
        .branch (vecUnit n ⟨i, hi⟩) (fun b => genPDTToParityDT n (k b))
      else
        .leaf false
  | .branch (.twig op i j) k =>
      if hij : i < n ∧ j < n then
        let fixL := op.andFixLeftVal
        let fixR := op.andFixRightVal
        let good := opGoodVal op
        let bad := opBadVal op
        .branch (vecUnit n ⟨i, hij.1⟩) (fun bi =>
          if bi == fixL then genPDTToParityDT n (k good)
          else .branch (vecUnit n ⟨j, hij.2⟩) (fun bj =>
            if bj == fixR then genPDTToParityDT n (k good)
            else genPDTToParityDT n (k bad)))
      else
        .leaf false
  | .branch (.parity f _) k =>
      .branch (xorListToVec n f.supp) (fun b => genPDTToParityDT n (k (xor f.const b)))

/-- Non-redundant fresh-pivot invariant on `ParityDT n α`: each queried vector `a` is supported
inside `S` and has a pivot `p ∈ S` (`a p = true`) eliminated from `S` in both subtrees. -/
def FreshParityDT {n : Nat} {α : Type} : Finset (Fin n) → ParityDT n α → Prop
  | _, .leaf _ => True
  | S, .branch a ch =>
      ∃ p ∈ S, a p = true ∧ (∀ j : Fin n, a j = true → j ∈ S) ∧
        ∀ b : Bool, FreshParityDT (S.erase p) (ch b)

/-- Monotonicity of `FreshParityDT` under enlarging the active coordinate set `S`. -/
theorem freshParityDT_mono {n : Nat} {α : Type} {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    ∀ {T : ParityDT n α}, FreshParityDT S₁ T → FreshParityDT S₂ T
  | .leaf _, _ => trivial
  | .branch _ _, ⟨p, hp, hap, hsupp, hch⟩ =>
      ⟨p, hsub hp, hap, fun j hj => hsub (hsupp j hj),
        fun b => freshParityDT_mono (Finset.erase_subset_erase p hsub) (hch b)⟩

/-- Any `FreshParityDT S T` has query depth at most `S.card`. -/
theorem parityDT_depth_le_card_of_fresh {n : Nat} {α : Type} :
    ∀ {S : Finset (Fin n)} {T : ParityDT n α}, FreshParityDT S T → T.depth ≤ S.card
  | _, .leaf _, _ => Nat.zero_le _
  | S, .branch _ _, ⟨p, hp, _, _, hch⟩ => by
      have ihf := parityDT_depth_le_card_of_fresh (hch false)
      have iht := parityDT_depth_le_card_of_fresh (hch true)
      have hcard : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hp
      dsimp only [ParityDT.depth]
      omega

private theorem bool_eq_not_of_ne_pdt {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem b2op_twig_dispatch {op : B2Op} (hand : op.isAndType = true) (bi bj : Bool) :
    op.eval bi bj =
      if bi == op.andFixLeftVal then opGoodVal op
      else if bj == op.andFixRightVal then opGoodVal op
      else opBadVal op := by
  rcases op with ⟨a, b, c, d⟩
  revert hand
  cases a <;> cases b <;> cases c <;> cases d <;> cases bi <;> cases bj <;> decide

/-- Soundness and fresh-pivot preservation of `genPDTToParityDT` on any `FreshTree`. -/
theorem genPDTToParityDT_spec {n : Nat} :
    ∀ {S : Finset (Fin n)} {T : GenPDT Bool}, FreshTree n S T →
      FreshParityDT S (genPDTToParityDT n T) ∧
      ∀ x : Assignment n, (genPDTToParityDT n T).eval x = T.eval (assignToWord x)
  | _, .leaf _, _ => ⟨trivial, fun _ => rfl⟩
  | S, .branch (.var i) k, ⟨_, helim, _, hch⟩ => by
      obtain ⟨hi, hiS⟩ := helim i List.mem_cons_self
      let fi : Fin n := ⟨i, hi⟩
      let E : Finset (Fin n) := S.filter fun j => j.val ∈ [i]
      have hsub : S \ E ⊆ S.erase fi := by
        intro j hj
        obtain ⟨hjS, hne⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_erase.mpr ⟨fun heq => hne ?_, hjS⟩
        simp only [E, Finset.mem_filter, List.mem_singleton]
        exact ⟨hjS, congrArg Fin.val heq⟩
      have hF := genPDTToParityDT_spec (hch false)
      have hT := genPDTToParityDT_spec (hch true)
      have hfr : FreshParityDT S (genPDTToParityDT n (.branch (.var i) k)) := by
        dsimp only [genPDTToParityDT]
        split_ifs
        refine ⟨fi, hiS, (by dsimp only [vecUnit, fi]; exact decide_eq_true rfl),
          fun j hj => ?_, fun b => ?_⟩
        · have hjf : j = fi := by
            dsimp only [vecUnit] at hj
            exact of_decide_eq_true hj
          rw [hjf]; exact hiS
        · cases b
          · exact freshParityDT_mono hsub hF.1
          · exact freshParityDT_mono hsub hT.1
      refine ⟨hfr, fun x => ?_⟩
      dsimp only [genPDTToParityDT]
      split_ifs
      dsimp only [ParityDT.eval, GenPDT.eval, B2StepLabel.eval]
      rw [f2Dot_unit_left, getD_assignToWord x fi]
      cases x fi
      · exact hF.2 x
      · exact hT.2 x
  | S, .branch (.twig op i j) k, ⟨hwf, helim, _, hch⟩ => by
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
      have hsub_one : S \ E ⊆ S.erase fi := hsub_both.trans (Finset.erase_subset _ _)
      have hgood := genPDTToParityDT_spec (hch (opGoodVal op))
      have hbad := genPDTToParityDT_spec (hch (opBadVal op))
      have hfr : FreshParityDT S (genPDTToParityDT n (.branch (.twig op i j) k)) := by
        dsimp only [genPDTToParityDT]
        split_ifs with hij'
        · refine ⟨fi, hiS, (by dsimp only [vecUnit, fi]; exact decide_eq_true rfl),
            fun q hq => ?_, fun bi => ?_⟩
          · have hqf : q = fi := of_decide_eq_true (by simpa [vecUnit] using hq)
            rw [hqf]; exact hiS
          · dsimp only
            by_cases hbi : bi = op.andFixLeftVal
            · simp only [hbi, beq_self_eq_true, ite_true]
              exact freshParityDT_mono hsub_one hgood.1
            · have hbn : (bi == op.andFixLeftVal) = false := beq_false_of_ne hbi
              simp only [hbn, Bool.false_eq_true, ite_false]
              refine ⟨fj, Finset.mem_erase.mpr ⟨Ne.symm hfij, hjS⟩,
                (by dsimp only [vecUnit, fj]; exact decide_eq_true rfl),
                fun q hq => ?_, fun bj => ?_⟩
              · have hqf : q = fj := of_decide_eq_true (by simpa [vecUnit] using hq)
                rw [hqf]; exact Finset.mem_erase.mpr ⟨Ne.symm hfij, hjS⟩
              · dsimp only
                by_cases hbj : bj = op.andFixRightVal
                · simp only [hbj, beq_self_eq_true, ite_true]
                  exact freshParityDT_mono hsub_both hgood.1
                · have hbjn : (bj == op.andFixRightVal) = false := beq_false_of_ne hbj
                  simp only [hbjn, Bool.false_eq_true, ite_false]
                  exact freshParityDT_mono hsub_both hbad.1
        · exact absurd ⟨hi, hj⟩ hij'
      refine ⟨hfr, fun x => ?_⟩
      dsimp only [genPDTToParityDT]
      split_ifs with hij'
      · dsimp only [ParityDT.eval, GenPDT.eval, B2StepLabel.eval]
        rw [f2Dot_unit_left, show (⟨i, hij'.1⟩ : Fin n) = fi from rfl,
          getD_assignToWord x fi, getD_assignToWord x fj, b2op_twig_dispatch hand (x fi) (x fj)]
        by_cases hbi : x fi = op.andFixLeftVal
        · simp only [hbi, beq_self_eq_true, ite_true]
          exact hgood.2 x
        · have hbn : (x fi == op.andFixLeftVal) = false := beq_false_of_ne hbi
          simp only [hbn, Bool.false_eq_true, ite_false]
          dsimp only [ParityDT.eval]
          rw [f2Dot_unit_left, show (⟨j, hij'.2⟩ : Fin n) = fj from rfl]
          by_cases hbj : x fj = op.andFixRightVal
          · simp only [hbj, beq_self_eq_true, ite_true]
            exact hgood.2 x
          · have hbjn : (x fj == op.andFixRightVal) = false := beq_false_of_ne hbj
            simp only [hbjn, Bool.false_eq_true, ite_false]
            exact hbad.2 x
      · exact absurd ⟨hi, hj⟩ hij'
  | S, .branch (.parity f p) k, ⟨hwf, helim, hpar, hch⟩ => by
      obtain ⟨hpw, _, hp_supp, hlt⟩ := hwf
      obtain ⟨hp, hpS⟩ := helim p List.mem_cons_self
      let fp : Fin n := ⟨p, hp⟩
      let E : Finset (Fin n) := S.filter fun j => j.val ∈ [p]
      have hsub : S \ E ⊆ S.erase fp := by
        intro j hj
        obtain ⟨hjS, hne⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_erase.mpr ⟨fun heq => hne ?_, hjS⟩
        simp only [E, Finset.mem_filter, List.mem_singleton]
        exact ⟨hjS, congrArg Fin.val heq⟩
      have hnd : f.supp.Nodup := List.Pairwise.imp (fun {a b} (h : a < b) => Nat.ne_of_lt h) hpw
      have hF := genPDTToParityDT_spec (hch (xor f.const false))
      have hT := genPDTToParityDT_spec (hch (xor f.const true))
      have hfr : FreshParityDT S (genPDTToParityDT n (.branch (.parity f p) k)) := by
        dsimp only [genPDTToParityDT]
        refine ⟨fp, hpS, decide_eq_true hp_supp, fun j hj => ?_, fun b => ?_⟩
        · have hj_supp : j.val ∈ f.supp := of_decide_eq_true hj
          obtain ⟨hq, hqS⟩ := hpar f p rfl j.val hj_supp
          exact (Fin.ext rfl : (⟨j.val, hq⟩ : Fin n) = j) ▸ hqS
        · cases b
          · exact freshParityDT_mono hsub hF.1
          · exact freshParityDT_mono hsub hT.1
      refine ⟨hfr, fun x => ?_⟩
      dsimp only [genPDTToParityDT, ParityDT.eval, GenPDT.eval, B2StepLabel.eval, evalXorForm]
      rw [f2Dot_xorListToVec x hnd hlt]
      cases hdot : evalXorList f.supp (assignToWord x)
      · exact hF.2 x
      · exact hT.2 x

private theorem parityDT_leaves_twigBranch {n : Nat} (a1 a2 : Assignment n) (fixL fixR : Bool)
    (tG tB : ParityDT n Bool) :
    (ParityDT.branch a1 fun bi =>
      if bi == fixL then tG
      else ParityDT.branch a2 fun bj => if bj == fixR then tG else tB).leaves =
      2 * tG.leaves + tB.leaves := by
  cases fixL <;> cases fixR <;> simp [ParityDT.leaves] <;> ring

/-- Leaf count of `genPDTToParityDT n T` never exceeds `genPDTExpandedLeaves T`. -/
theorem parityDT_leaves_genPDTToParityDT_le (n : Nat) (T : GenPDT Bool) :
    (genPDTToParityDT n T).leaves ≤ genPDTExpandedLeaves T := by
  induction T with
  | leaf _ => exact le_rfl
  | branch lbl k ih =>
      cases lbl with
      | var i =>
          dsimp only [genPDTToParityDT, genPDTExpandedLeaves]
          split_ifs
          · dsimp only [ParityDT.leaves]; exact Nat.add_le_add (ih false) (ih true)
          · have h0 := genPDTExpandedLeaves_pos (k false)
            dsimp only [ParityDT.leaves]; omega
      | twig op i j =>
          dsimp only [genPDTToParityDT, genPDTExpandedLeaves]
          split_ifs
          · rw [parityDT_leaves_twigBranch]
            have hg := ih (opGoodVal op)
            have hb := ih (opBadVal op)
            omega
          · have hb := genPDTExpandedLeaves_pos (k (opBadVal op))
            dsimp only [ParityDT.leaves]; omega
      | parity f _ =>
          dsimp only [genPDTToParityDT, genPDTExpandedLeaves, ParityDT.leaves]
          cases hfc : f.const with
          | false =>
              have h0 := ih false
              have h1 := ih true
              simp only [hfc, Bool.false_xor] at *
              omega
          | true =>
              have h0 := ih true
              have h1 := ih false
              simp only [hfc, Bool.true_xor, Bool.not_false, Bool.not_true] at *
              omega

private def prependEqCell {n : Nat} {α : Type} (a : Assignment n) (b : Bool)
    (c : AffineCell n α) : AffineCell n α :=
  ⟨(a, b) :: c.eqs, c.val⟩

/-- Leaf affine cells induced by a `ParityDT n α`. -/
def parityLeafCells {n : Nat} {α : Type} : ParityDT n α → List (AffineCell n α)
  | .leaf out => [⟨[], out⟩]
  | .branch a ch =>
      (parityLeafCells (ch false)).map (prependEqCell a false) ++
      (parityLeafCells (ch true)).map (prependEqCell a true)

/-- Exact leaf count equality `(parityLeafCells T).length = T.leaves`. -/
theorem parityLeafCells_length {n : Nat} {α : Type} :
    ∀ T : ParityDT n α, (parityLeafCells T).length = T.leaves
  | .leaf _ => rfl
  | .branch _ ch => by
      dsimp only [parityLeafCells, ParityDT.leaves]
      rw [List.length_append, List.length_map, List.length_map,
        parityLeafCells_length (ch false), parityLeafCells_length (ch true)]

/-- Every leaf cell's constraint count is at most `T.depth`. -/
theorem parityLeafCells_eqs_length_le {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (c : AffineCell n α), c ∈ parityLeafCells T → c.eqs.length ≤ T.depth
  | .leaf _, c, hc => by
      simp only [parityLeafCells, List.mem_singleton] at hc
      subst hc; exact Nat.le_refl 0
  | .branch _ ch, c, hc => by
      dsimp only [parityLeafCells] at hc
      rcases List.mem_append.mp hc with hL | hR
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
        have ih := parityLeafCells_eqs_length_le (ch false) c₀ hc₀
        dsimp only [prependEqCell, ParityDT.depth, List.length_cons]
        omega
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hR
        have ih := parityLeafCells_eqs_length_le (ch true) c₀ hc₀
        dsimp only [prependEqCell, ParityDT.depth, List.length_cons]
        omega

/-- Every point `x` inside leaf cell `c ∈ parityLeafCells T` evaluates `T.eval x = c.val`. -/
theorem parityLeafCells_sound {n : Nat} {α : Type} :
    ∀ (T : ParityDT n α) (c : AffineCell n α),
      c ∈ parityLeafCells T → ∀ x : Assignment n, c.mem x = true → T.eval x = c.val
  | .leaf _, c, hc, _, _ => by
      simp only [parityLeafCells, List.mem_singleton] at hc
      subst hc; rfl
  | .branch a ch, c, hc, x, hx => by
      dsimp only [parityLeafCells] at hc
      rcases List.mem_append.mp hc with hL | hR
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
        simp only [prependEqCell, AffineCell.mem, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hx
        dsimp only [ParityDT.eval]
        rw [hx.1]
        exact parityLeafCells_sound (ch false) c₀ hc₀ x (by simpa [AffineCell.mem] using hx.2)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hR
        simp only [prependEqCell, AffineCell.mem, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hx
        dsimp only [ParityDT.eval]
        rw [hx.1]
        exact parityLeafCells_sound (ch true) c₀ hc₀ x (by simpa [AffineCell.mem] using hx.2)

/-- Upper-triangular pivot invariant on linear parity constraint lists `eqs`: each leading
equation `(a, b)` owns a pivot coordinate `p ∈ S` (`a p = true`) unused in all trailing
equations (`∀ pr ∈ rest, pr.1 p = false`). -/
def PivotedEqs (n : Nat) : Finset (Fin n) → List (Assignment n × Bool) → Prop
  | _, [] => True
  | S, (a, _) :: rest =>
      ∃ p ∈ S, a p = true ∧ (∀ pr ∈ rest, pr.1 p = false) ∧ PivotedEqs n (S.erase p) rest

/-- Every leaf cell of a `FreshParityDT S T` satisfies `PivotedEqs n S`. -/
theorem freshParityDT_cells_pivoted {n : Nat} {α : Type} :
    ∀ {S : Finset (Fin n)} {T : ParityDT n α}, FreshParityDT S T →
      ∀ c ∈ parityLeafCells T,
        PivotedEqs n S c.eqs ∧ ∀ pr ∈ c.eqs, ∀ j : Fin n, pr.1 j = true → j ∈ S
  | _, .leaf _, _, c, hc => by
      simp only [parityLeafCells, List.mem_singleton] at hc
      subst hc
      exact ⟨trivial, fun _ h => by cases h⟩
  | S, .branch a ch, ⟨p, hp, hap, hsupp, hch⟩, c, hc => by
      dsimp only [parityLeafCells] at hc
      have hbranch : ∀ (b : Bool) (c₀ : AffineCell n α), c₀ ∈ parityLeafCells (ch b) →
          PivotedEqs n S ((a, b) :: c₀.eqs) ∧
          ∀ pr ∈ (a, b) :: c₀.eqs, ∀ j : Fin n, pr.1 j = true → j ∈ S := by
        intro b c₀ hc₀
        obtain ⟨hpiv, hsub⟩ := freshParityDT_cells_pivoted (hch b) c₀ hc₀
        refine ⟨⟨p, hp, hap, fun pr hpr => ?_, hpiv⟩, fun pr hpr j hj => ?_⟩
        · cases hprp : pr.1 p
          · rfl
          · exfalso
            exact (Finset.notMem_erase p S) (hsub pr hpr p hprp)
        · rcases List.mem_cons.mp hpr with rfl | hpr'
          · exact hsupp j hj
          · exact Finset.erase_subset p S (hsub pr hpr' j hj)
      rcases List.mem_append.mp hc with hL | hR
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hL
        exact hbranch false c₀ hc₀
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hR
        exact hbranch true c₀ hc₀

/-- Every pivoted linear system `PivotedEqs n S eqs` is consistent (nonempty), via bottom-up
single-pivot bit adjustment. -/
theorem exists_satisfying_of_pivoted {n : Nat} :
    ∀ {S : Finset (Fin n)} {eqs : List (Assignment n × Bool)},
      PivotedEqs n S eqs → ∃ x : Assignment n, ∀ pr ∈ eqs, f2Dot pr.1 x = pr.2
  | _, [], _ => ⟨vecZero n, fun _ h => by cases h⟩
  | S, (a, b) :: rest, ⟨p, _, hap, hzero, hrest⟩ => by
      obtain ⟨x₀, hx₀⟩ := exists_satisfying_of_pivoted hrest
      by_cases hfit : f2Dot a x₀ = b
      · refine ⟨x₀, fun pr hpr => ?_⟩
        rcases List.mem_cons.mp hpr with rfl | hpr'
        · exact hfit
        · exact hx₀ pr hpr'
      · refine ⟨vecXor x₀ (vecUnit n p), fun pr hpr => ?_⟩
        rcases List.mem_cons.mp hpr with rfl | hpr'
        · dsimp only
          rw [f2Dot_xor_right, f2Dot_unit_right, hap]
          cases b <;> cases h0 : f2Dot a x₀ <;> simp_all
        · rw [f2Dot_xor_right, f2Dot_unit_right, hzero pr hpr', Bool.xor_false]
          exact hx₀ pr hpr'

/-- **CK14 Linear-Independence of Path Parity Queries (`eqs_linearIndependent_of_pivoted`):**
Every pivoted list of parity constraints `(a_k, b_k)` has `𝔽₂`-linearly independent coefficient
vectors `vecZMod a_k`. -/
theorem eqs_linearIndependent_of_pivoted {n : Nat} :
    ∀ {S : Finset (Fin n)} {eqs : List (Assignment n × Bool)},
      PivotedEqs n S eqs →
      LinearIndependent (ZMod 2) (fun k : Fin eqs.length => vecZMod (eqs[k].1)) := by
  intro S eqs hpiv
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  induction eqs generalizing S with
  | nil => intro k; exact k.elim0
  | cons hd rest ih =>
      rcases hd with ⟨a, b⟩
      obtain ⟨p, _, hap, hzero, hrest⟩ := hpiv
      have hp0 := congrArg (fun f : Fin n → ZMod 2 => f p) hsum
      rw [Finset.sum_apply] at hp0
      dsimp only [List.length_cons, Pi.zero_apply] at hp0
      rw [Fin.sum_univ_succ] at hp0
      change (c 0 • vecZMod a) p +
          ∑ k : Fin rest.length, (c k.succ • vecZMod (rest[k].1)) p = 0 at hp0
      have hhead : (c 0 • vecZMod a) p = c 0 := by
        dsimp only [Pi.smul_apply, smul_eq_mul, vecZMod]
        rw [hap]; simp
      have htail : ∑ k : Fin rest.length, (c k.succ • vecZMod (rest[k].1)) p = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hp_f : (rest[k]).1 p = false := hzero rest[k] (List.getElem_mem k.isLt)
        dsimp only [Pi.smul_apply, smul_eq_mul, vecZMod]
        change c k.succ * (if (rest[k]).1 p = true then 1 else 0) = 0
        rw [hp_f]; simp
      have hc0 : c 0 = 0 := by
        rw [hhead, htail, add_zero] at hp0
        exact hp0
      have hrest_sum : ∑ k : Fin rest.length, c k.succ • vecZMod (rest[k].1) = 0 := by
        have hsum' := hsum
        dsimp only [List.length_cons] at hsum'
        rw [Fin.sum_univ_succ] at hsum'
        change c 0 • vecZMod a + ∑ k : Fin rest.length, c k.succ • vecZMod (rest[k].1) = 0 at hsum'
        rw [hc0, zero_smul, zero_add] at hsum'
        exact hsum'
      have htail0 := ih hrest (fun k => c k.succ) hrest_sum
      intro k
      refine Fin.cases hc0 (fun k' => htail0 k') k

private theorem b2ShrinkLabel_none_of_zero {D : B2Circuit} (hwf : D.WellFormed) (hmu : mu D = 0) :
    b2ShrinkLabel? D = none := by
  have hnil : D.gates = [] :=
    List.length_eq_zero_iff.mp (by dsimp only [mu, B2Circuit.size] at hmu; omega)
  dsimp only [b2ShrinkLabel?]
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

private theorem label_elim_nonempty_b2 {lbl : B2StepLabel} : ∃ v, v ∈ lbl.eliminatedVars := by
  cases lbl with
  | var i => exact ⟨i, List.mem_cons_self⟩
  | twig _ i _ => exact ⟨i, List.mem_cons_self⟩
  | parity _ p => exact ⟨p, List.mem_cons_self⟩

private theorem b2_pdt_exponent_bound {n s : Nat} (hsize : 2 * s < 5 * n) :
    let k := (5 * n - 2 * s) / 16
    ((2 : ℝ) ^ ((((n - k : Nat) : ℝ) + 2 * (n : ℝ)) / 3) +
      (2 ^ n : ℝ) *
        Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ))))) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) := by
  intro k
  have hn1 : 1 ≤ n := by omega
  have hk_le_n : k ≤ n := by dsimp only [k]; omega
  let d : Nat := 5 * n - 2 * s
  have hd_le : d ≤ 5 * n := by dsimp only [d]; omega
  have hd_r : (d : ℝ) / 2 = (5 : ℝ) / 2 * (n : ℝ) - (s : ℝ) := by
    dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hterm2 :
      (2 ^ n : ℝ) * Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) ≤
      (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) := by
    have hnn : 0 ≤ ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) := by positivity
    have he2 := real_exp_neg_le_two_rpow_neg hnn
    have hexp_le : -(((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ))) ≤
        -(((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) := by
      have hpos : 0 ≤ ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 := sq_nonneg _
      have hdiv : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ)) ≤
          ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (8 * (n : ℝ)) :=
        div_le_div_of_nonneg_left hpos (by positivity) (by nlinarith)
      linarith
    have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hmul := mul_le_mul_of_nonneg_left (he2.trans h2r) (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ))
    have hpow_n : (2 ^ n : ℝ) = (2 : ℝ) ^ (n : ℝ) := by rw [Real.rpow_natCast]
    rw [hpow_n, ← Real.rpow_add (by norm_num)] at hmul
    simpa [sub_eq_add_neg] using hmul
  have hterm1 : (2 : ℝ) ^ ((((n - k : Nat) : ℝ) + 2 * (n : ℝ)) / 3) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) := by
    have hexp_simpl : (((n - k : Nat) : ℝ) + 2 * (n : ℝ)) / 3 = (n : ℝ) - (k : ℝ) / 3 := by
      rw [Nat.cast_sub hk_le_n]; ring
    rw [hexp_simpl]
    by_cases hd16 : 16 ≤ d
    · have hk31 : d ≤ 31 * k := by dsimp only [k, d]; omega
      have hsq : d * d ≤ 155 * n * k := calc
        d * d ≤ d * (5 * n) := Nat.mul_le_mul_left d hd_le
        _ ≤ (31 * k) * (5 * n) := Nat.mul_le_mul_right (5 * n) hk31
        _ = 155 * n * k := by ring
      have hle_k : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ)) ≤ (k : ℝ) / 3 := by
        rw [← hd_r]
        have h4 : ((d : ℝ) / 2) ^ 2 / (120 * (n : ℝ)) = (d : ℝ) ^ 2 / (480 * (n : ℝ)) := by ring
        rw [h4, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hsq_r : (d : ℝ) * (d : ℝ) ≤ 155 * (n : ℝ) * (k : ℝ) := by exact_mod_cast hsq
        nlinarith
      have hexp : (n : ℝ) - (k : ℝ) / 3 ≤
          (n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ)) := by linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ)))]
    · have hk0 : k = 0 := by dsimp only [k, d]; omega
      rw [hk0, Nat.cast_zero, zero_div, sub_zero]
      have hdd : d * d ≤ 480 * n := by
        by_cases hn1_eq : n = 1
        · subst hn1_eq
          have hd5 : d ≤ 5 := by dsimp only [d]; omega
          calc d * d ≤ 5 * 5 := Nat.mul_le_mul hd5 hd5
            _ ≤ 480 * 1 := by decide
        · have hn2 : 2 ≤ n := by omega
          have hd15 : d ≤ 15 := by omega
          calc d * d ≤ 15 * 15 := Nat.mul_le_mul hd15 hd15
            _ ≤ 480 * 2 := by decide
            _ ≤ 480 * n := Nat.mul_le_mul_left 480 hn2
      have hle1 : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ)) ≤ 1 := by
        rw [← hd_r]
        have h4 : ((d : ℝ) / 2) ^ 2 / (120 * (n : ℝ)) = (d : ℝ) ^ 2 / (480 * (n : ℝ)) := by ring
        rw [h4, div_le_one (by positivity)]
        have : (d : ℝ) * (d : ℝ) ≤ 480 * (n : ℝ) := by exact_mod_cast hdd
        nlinarith
      have hexp : (n : ℝ) ≤
          1 + ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) := by linarith
      have h2r := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [Real.rpow_add (by norm_num), Real.rpow_one] at h2r
      exact h2r
  linarith

/-- **Lemma 4.6 (`ck14_lemma4_6_b2_to_pdt`, `[CK14]`):**
Every well-formed `B_2` circuit `C` on `n = C.varCount` inputs of size `s = C.size < 2.5n`
(`2 * s < 5 * n`) is computed by an explicit non-redundant parity decision tree
`T : ParityDT n Bool` (`FreshParityDT Finset.univ T`) of depth `≤ n`, with linearly independent
pivoted parity equations on every leaf cell, and leaf count
`T.leaves ≤ 3 * 2 ^ (n - (2.5n - s)² / (120n))`. -/
theorem ck14_lemma4_6_b2_to_pdt {C : B2Circuit} (hwf : C.WellFormed)
    (hsize : 2 * C.size < 5 * C.varCount) :
    let n := C.varCount
    let s := C.size
    ∃ T : ParityDT n Bool,
      FreshParityDT Finset.univ T ∧
      T.depth ≤ n ∧
      T.ComputesFn (fun x : Assignment n => C.eval (assignToWord x)) ∧
      (∀ c ∈ parityLeafCells T, PivotedEqs n Finset.univ c.eqs ∧
        LinearIndependent (ZMod 2) (fun k : Fin c.eqs.length => vecZMod (c.eqs[k].1))) ∧
      (T.leaves : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) := by
  intro n s
  let k := (5 * n - 2 * s) / 16
  let T : ParityDT n Bool := genPDTToParityDT n (b2SharpSATTree k C)
  have hfe := b2Tree_fresh_and_eval hwf k
  have hpt := genPDTToParityDT_spec hfe.1
  have hdep : T.depth ≤ n := by
    calc T.depth ≤ (Finset.univ : Finset (Fin n)).card := parityDT_depth_le_card_of_fresh hpt.1
      _ = n := Finset.card_fin n
  have hcomp : T.ComputesFn (fun x : Assignment n => C.eval (assignToWord x)) := fun x =>
    (hpt.2 x).trans (hfe.2 x)
  have hcells : ∀ c ∈ parityLeafCells T, PivotedEqs n Finset.univ c.eqs ∧
      LinearIndependent (ZMod 2) (fun idx : Fin c.eqs.length => vecZMod (c.eqs[idx].1)) := by
    intro c hc
    have hpiv := (freshParityDT_cells_pivoted hpt.1 c hc).1
    exact ⟨hpiv, eqs_linearIndependent_of_pivoted hpiv⟩
  have hsp := simplifyCK14_spec C hwf
  have hinv0 : B2ShrinkInv (simplifyCK14 C) :=
    ⟨hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩
  have hact0 : activeVarCount (simplifyCK14 C) ≤ n :=
    hsp.2.2.1.trans (activeVarCount_le_varCount C)
  have hexp_prob := buildGenPDT_expandedLeaves_le_prob b2ShrinkLabel? b2TraceStep
    (fun _ _ => rfl) (fun D h h0 => b2ShrinkLabel_none_of_zero h.1 h0)
    (fun D h hpos => by
      obtain ⟨lbl, hl, hwl, helim, hbr, _⟩ :=
        ck14_lemma4_1_b2_shrink h.1 h.2.1 h.2.2.1 h.2.2.2 hpos
      obtain ⟨v0, hv0⟩ := label_elim_nonempty_b2 (lbl := lbl)
      have h1act : 1 ≤ activeVarCount D := List.length_pos_of_mem (helim v0 hv0)
      have htw_act : ∀ op i j, lbl = .twig op i j → 2 ≤ activeVarCount D := by
        intro op i j hlbl
        subst hlbl
        obtain ⟨_, _, _, hij⟩ := hwl
        have hi_m := helim i List.mem_cons_self
        have hj_m := helim j (List.mem_cons_of_mem _ List.mem_cons_self)
        have hsub : [i, j] ⊆ activeVars D := by
          intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> assumption
        have hnd2 : ([i, j] : List Nat).Nodup :=
          List.nodup_cons.mpr ⟨by simp [hij], List.nodup_singleton j⟩
        exact hnd2.length_le_of_subset hsub
      refine ⟨lbl, hl, htw_act, h1act, fun b => ?_⟩
      obtain ⟨_, hw, hr, hnr, hxn, hact', _⟩ := hbr b
      refine ⟨⟨hw, hr, hnr, hxn⟩, ?_⟩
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
  have hconc := ck14_lemma4_2_b2_concentration hwf hsize
  have hleaves_le : (T.leaves : ℝ) ≤ (genPDTExpandedLeaves (b2SharpSATTree k C) : ℝ) := by
    exact_mod_cast parityDT_leaves_genPDTToParityDT_le n (b2SharpSATTree k C)
  have hmul : (2 ^ n : ℝ) *
      probEvent (unifProbDist (Fin (n - k) → Bool))
        (fun rvec => 0 < mu (runCircuitTrace b2TraceStep (simplifyCK14 C) (List.ofFn rvec))) ≤
      (2 ^ n : ℝ) * Real.exp (-((((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2) / (8 * (n : ℝ)))) :=
    mul_le_mul_of_nonneg_left hconc (by positivity)
  have hbd : (T.leaves : ℝ) ≤
      3 * (2 : ℝ) ^ ((n : ℝ) - ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))) :=
    hleaves_le.trans (hexp_prob.trans ((add_le_add (le_refl _) hmul).trans (b2_pdt_exponent_bound hsize)))
  exact ⟨T, hpt.1, hdep, hcomp, hcells, hbd⟩

end B2ToParityDT

/-! ## Section 2: `ParityDT`-vs-Affine-Extractor Correlation (`Lem 4.7`, `Thm 4.8`) & `quadTraceFn` -/

section AffineExtractorCorr

/-- Homogeneous linear map `v ↦ (⟨a_k, v⟩)_{k < eqs.length}` on `𝔽₂^n` associated with a list of
affine parity constraints `eqs`. -/
def eqsLinearMap {n : Nat} (eqs : List (Assignment n × Bool)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin eqs.length → ZMod 2) where
  toFun v k := dotProduct (vecZMod (eqs[k].1)) v
  map_add' v₁ v₂ := by ext k; exact dotProduct_add (vecZMod (eqs[k].1)) v₁ v₂
  map_smul' c v := by ext k; exact dotProduct_smul c (vecZMod (eqs[k].1)) v

/-- Homogeneous solution subspace `ker(eqsLinearMap eqs) ⊆ 𝔽₂^n` parallel to an `AffineCell`. -/
def eqsSubspace {n : Nat} (eqs : List (Assignment n × Bool)) : LinearSubspace n :=
  LinearMap.ker (eqsLinearMap eqs)

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  match z with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem eqsLinearMap_surjective_of_pivoted {n : Nat} {S : Finset (Fin n)}
    {eqs : List (Assignment n × Bool)} (hpiv : PivotedEqs n S eqs) :
    Function.Surjective (eqsLinearMap eqs) := by
  intro rhs
  let eqsRhs : List (Assignment n × Bool) :=
    List.ofFn fun k : Fin eqs.length => (eqs[k].1, decide (rhs k = 1))
  have hpivRhs : PivotedEqs n S eqsRhs := by
    have haux : ∀ {S₀ : Finset (Fin n)} {l₁ l₂ : List (Assignment n × Bool)},
        l₁.length = l₂.length → (∀ (k : Nat) (hk1 : k < l₁.length) (hk2 : k < l₂.length),
          (l₁[k]'hk1).1 = (l₂[k]'hk2).1) →
        PivotedEqs n S₀ l₁ → PivotedEqs n S₀ l₂ := by
      intro S₀ l₁ l₂ hlen hfst hp1
      induction l₁ generalizing S₀ l₂ with
      | nil =>
          cases l₂ with
          | nil => trivial
          | cons _ _ => simp at hlen
      | cons hd1 tl1 ih =>
          cases l₂ with
          | nil => simp at hlen
          | cons hd2 tl2 =>
              obtain ⟨p, hpS, hap, hz, htl1⟩ := hp1
              have hfst0 : hd1.1 = hd2.1 := hfst 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              refine ⟨p, hpS, hfst0 ▸ hap, fun pr hpr => ?_, ?_⟩
              · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpr
                have hidx1 : idx + 1 < (hd1 :: tl1).length := by simp only [List.length_cons] at hlen ⊢; omega
                have hidx2 : idx + 1 < (hd2 :: tl2).length := by simp only [List.length_cons]; omega
                have hfst_i := hfst (idx + 1) hidx1 hidx2
                simp only [List.getElem_cons_succ] at hfst_i
                rw [← hfst_i]
                exact hz _ (List.getElem_mem _)
              · exact ih (by simp only [List.length_cons] at hlen; omega)
                  (fun k hk1 hk2 => hfst (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)) htl1
    refine haux (by simp [eqsRhs]) (fun k hk1 hk2 => ?_) hpiv
    simp [eqsRhs]
  obtain ⟨x, hx⟩ := exists_satisfying_of_pivoted hpivRhs
  refine ⟨vecZMod x, ?_⟩
  ext k
  have hmem : (eqs[k].1, decide (rhs k = 1)) ∈ eqsRhs := by
    dsimp only [eqsRhs]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have hdot := hx _ hmem
  dsimp only [eqsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, f2Dot] at hdot ⊢
  have hz2 : ∀ z : ZMod 2, (decide (z = 1) = decide (rhs k = 1)) → z = rhs k := fun z hz => by
    rcases zmod2_cases z with rfl | rfl <;> rcases zmod2_cases (rhs k) with hr | hr <;> simp_all
  exact hz2 (vecZMod eqs[k].1 ⬝ᵥ vecZMod x) hdot

/-- Exact dimension formula `dim(eqsSubspace eqs) + eqs.length = n` for every pivoted system. -/
theorem subspaceDim_eqsSubspace_add_length {n : Nat} {S : Finset (Fin n)}
    {eqs : List (Assignment n × Bool)} (hpiv : PivotedEqs n S eqs) :
    subspaceDim (eqsSubspace eqs) + eqs.length = n := by
  have hsurj := eqsLinearMap_surjective_of_pivoted hpiv
  have hrank : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ eqsSubspace eqs) =
      Module.finrank (ZMod 2) (Fin eqs.length → ZMod 2) :=
    (eqsLinearMap eqs).quotKerEquivOfSurjective hsurj |>.finrank_eq
  have hsum := Submodule.finrank_quotient_add_finrank (eqsSubspace eqs)
  rw [hrank, Module.finrank_fin_fun, Module.finrank_fin_fun] at hsum
  dsimp only [subspaceDim]
  omega

private theorem mem_cell_iff_vecXor_mem_subspace {n : Nat} {α : Type} (c : AffineCell n α)
    {a₀ : Assignment n} (ha₀ : c.mem a₀ = true) (x : Assignment n) :
    c.mem x = true ↔ vecZMod (vecXor x a₀) ∈ eqsSubspace c.eqs := by
  have hiff_all : c.mem x = true ↔ ∀ (k : Fin c.eqs.length), f2Dot (c.eqs[k].1) x = c.eqs[k].2 := by
    dsimp only [AffineCell.mem]
    rw [List.all_eq_true]
    constructor
    · intro h k
      exact of_decide_eq_true (by simpa using h (c.eqs[k]) (List.getElem_mem k.isLt))
    · intro h pr hpr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hpr
      exact decide_eq_true (h ⟨k, hk⟩)
  have ha₀_k : ∀ k : Fin c.eqs.length, f2Dot (c.eqs[k].1) a₀ = c.eqs[k].2 := by
    dsimp only [AffineCell.mem] at ha₀
    rw [List.all_eq_true] at ha₀
    intro k
    exact of_decide_eq_true (by simpa using ha₀ (c.eqs[k]) (List.getElem_mem k.isLt))
  rw [hiff_all]
  dsimp only [eqsSubspace]
  rw [LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun k => ?_
  dsimp only [eqsLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  have hzero : vecZMod (c.eqs[k].1) ⬝ᵥ vecZMod (vecXor x a₀) = 0 ↔
      f2Dot (c.eqs[k].1) (vecXor x a₀) = false := by
    dsimp only [f2Dot]
    constructor
    · intro h; rw [h]; decide
    · intro h
      have hne1 : vecZMod (c.eqs[k].1) ⬝ᵥ vecZMod (vecXor x a₀) ≠ 1 := by
        intro h1; rw [h1] at h; cases h
      rcases zmod2_cases (vecZMod (c.eqs[k].1) ⬝ᵥ vecZMod (vecXor x a₀)) with hv | hv
      · exact hv
      · exact absurd hv hne1
  rw [hzero, f2Dot_xor_right, ha₀_k k]
  cases f2Dot (c.eqs[k].1) x <;> cases c.eqs[k].2 <;> decide

private theorem cell_card_and_sum_eq_affBias {n : Nat} (c : AffineCell n Bool)
    (f_ext : Assignment n → Bool) {a₀ : Assignment n} (ha₀ : c.mem a₀ = true) :
    let V := eqsSubspace c.eqs
    (Finset.univ.filter fun x : Assignment n => c.mem x = true).card = 2 ^ subspaceDim V ∧
    ∑ x ∈ Finset.univ.filter (fun x : Assignment n => c.mem x = true),
        walshSignF ℝ (xor c.val (f_ext x)) =
      walshSignF ℝ c.val * (2 ^ subspaceDim V : ℝ) * ((affBias f_ext V a₀ : ℚ) : ℝ) := by
  intro V
  let S : Finset (Assignment n) := Finset.univ.filter fun x => c.mem x = true
  have hin : ∀ u ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
      vecXor a₀ (subspaceEmbed V u) ∈ S := by
    intro u _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [mem_cell_iff_vecXor_mem_subspace c ha₀, vecXor_comm a₀ _, vecXor_cancel_right]
    exact vecZMod_subspaceEmbed_mem V u
  have hinj : ∀ u₁ ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
      ∀ u₂ ∈ (Finset.univ : Finset (Assignment (subspaceDim V))),
      vecXor a₀ (subspaceEmbed V u₁) = vecXor a₀ (subspaceEmbed V u₂) → u₁ = u₂ := by
    intro u₁ _ u₂ _ heq
    have heq' : subspaceEmbed V u₁ = subspaceEmbed V u₂ := by
      have := congrArg (vecXor a₀) heq
      simpa [vecXor_comm, vecXor_cancel_right] using this
    exact PNP.HHLAffineSubspaceFourierCore.subspaceEmbed_injective V heq'
  have hsurj : ∀ y ∈ S,
      ∃ u, ∃ (_ : u ∈ (Finset.univ : Finset (Assignment (subspaceDim V)))),
        vecXor a₀ (subspaceEmbed V u) = y := by
    intro y hy
    have hmem : vecZMod (vecXor y a₀) ∈ V :=
      (mem_cell_iff_vecXor_mem_subspace c ha₀ y).mp (Finset.mem_filter.mp hy).2
    obtain ⟨u, hu⟩ := (mem_subspace_iff_exists_subspaceEmbed V (vecXor y a₀)).mp hmem
    refine ⟨u, Finset.mem_univ _, ?_⟩
    rw [hu, vecXor_comm a₀ _, vecXor_cancel_right]
  have hcard : S.card = 2 ^ subspaceDim V := by
    have hbij := Finset.card_bij (fun u _ => vecXor a₀ (subspaceEmbed V u)) hin hinj hsurj
    simpa [S] using hbij.symm
  have hsum_bij :
      ∑ x ∈ S, walshSignF ℝ (xor c.val (f_ext x)) =
        ∑ u : Assignment (subspaceDim V),
          walshSignF ℝ (xor c.val (f_ext (vecXor a₀ (subspaceEmbed V u)))) :=
    (Finset.sum_bij (fun u _ => vecXor a₀ (subspaceEmbed V u)) hin hinj hsurj
      (fun _ _ => rfl)).symm
  have hfact :
      ∑ u : Assignment (subspaceDim V),
        walshSignF ℝ (xor c.val (f_ext (vecXor a₀ (subspaceEmbed V u)))) =
        walshSignF ℝ c.val * ∑ u : Assignment (subspaceDim V),
          boolSign ℝ f_ext (vecXor a₀ (subspaceEmbed V u)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact walshSignF_xor ℝ c.val (f_ext (vecXor a₀ (subspaceEmbed V u)))
  have hbias_cast :
      ((affBias f_ext V a₀ : ℚ) : ℝ) =
        (2 ^ subspaceDim V : ℝ)⁻¹ *
          ∑ u : Assignment (subspaceDim V), boolSign ℝ f_ext (vecXor a₀ (subspaceEmbed V u)) := by
    rw [affBias_eq_avg]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [boolSign, walshSignF]
    cases f_ext (vecXor a₀ (subspaceEmbed V u)) <;> simp
  have h2ne : (2 ^ subspaceDim V : ℝ) ≠ 0 := by positivity
  refine ⟨hcard, ?_⟩
  rw [hsum_bij, hfact, hbias_cast]
  field_simp [h2ne]

private theorem sum_eq_sum_parityLeafCells_aux {n : Nat} (T : ParityDT n Bool)
    (g : Assignment n → ℝ) :
    ∀ (P : Assignment n → Prop) [DecidablePred P],
      ∑ x ∈ Finset.univ.filter P, g x =
        ((parityLeafCells T).map fun c =>
          ∑ x ∈ Finset.univ.filter (fun x => P x ∧ c.mem x = true), g x).sum := by
  classical
  induction T with
  | leaf out =>
      intro P _
      dsimp only [parityLeafCells]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      refine Finset.ext fun x => ?_
      simp [AffineCell.mem]
  | branch a ch ih =>
      intro P _
      let Sf := Finset.univ.filter fun x => P x ∧ f2Dot a x = false
      let St := Finset.univ.filter fun x => P x ∧ f2Dot a x = true
      have hunion : Finset.univ.filter P = Sf ∪ St := by
        refine Finset.ext fun x => ?_
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Sf, St]
        cases f2Dot a x <;> simp
      have hdisj : Disjoint Sf St := by
        rw [Finset.disjoint_left]
        intro x hxf hxt
        have hf := (Finset.mem_filter.mp hxf).2.2
        have ht := (Finset.mem_filter.mp hxt).2.2
        rw [hf] at ht; cases ht
      rw [hunion, Finset.sum_union hdisj]
      have ihf := ih false (fun x => P x ∧ f2Dot a x = false)
      have iht := ih true (fun x => P x ∧ f2Dot a x = true)
      dsimp only [parityLeafCells]
      rw [List.map_append, List.sum_append, List.map_map, List.map_map, ihf, iht]
      congr 1
      · congr 1
        refine List.map_congr_left fun c _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        refine Finset.ext fun x => ?_
        simp only [prependEqCell, AffineCell.mem, List.all_cons,
          Bool.and_eq_true, beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
      · congr 1
        refine List.map_congr_left fun c _ => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        refine Finset.ext fun x => ?_
        simp only [prependEqCell, AffineCell.mem, List.all_cons,
          Bool.and_eq_true, beq_iff_eq, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

private theorem sum_eq_sum_parityLeafCells {n : Nat} (T : ParityDT n Bool)
    (g : Assignment n → ℝ) :
    ∑ x : Assignment n, g x =
      ((parityLeafCells T).map fun c =>
        ∑ x ∈ Finset.univ.filter (fun x => c.mem x = true), g x).sum := by
  classical
  have h := sum_eq_sum_parityLeafCells_aux T g (fun _ => True)
  have hu : Finset.univ.filter (fun _ : Assignment n => True) = Finset.univ := by
    refine Finset.ext fun _ => by simp
  rw [hu] at h
  rw [h]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  refine Finset.ext fun x => by simp

private theorem list_sum_abs_le {α : Type} (xs : List α) (f : α → ℝ) :
    |(xs.map f).sum| ≤ (xs.map fun a => |f a|).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le_sum {α : Type} (xs : List α) (f g : α → ℝ)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- **Lemma 4.7 (`ck14_lemma4_7_pdt_affine_extractor_corr`, `[CK14]`):**
For any non-redundant `FreshParityDT Finset.univ T` over `n` bits, any `(d, ε)`-affine extractor
`f_ext` (`0 ≤ ε`), and any dimension cutoff `r` with `d ≤ r ≤ n`:
`boolCorr T.eval f_ext ≤ ε + T.leaves / 2 ^ (n - r)`. -/
theorem ck14_lemma4_7_pdt_affine_extractor_corr {n d r : Nat} {ε : ℚ}
    {T : ParityDT n Bool} (hfr : FreshParityDT Finset.univ T)
    (f_ext : Assignment n → Bool) (hε : 0 ≤ ε) (hdr : d ≤ r) (hrn : r ≤ n)
    (hExt : IsAffineExtractor n d ε f_ext) :
    boolCorr T.eval f_ext ≤ (ε : ℝ) + (T.leaves : ℝ) / (2 ^ (n - r) : ℝ) := by
  classical
  have hpart := sum_eq_sum_parityLeafCells T (fun x => walshSignF ℝ (xor (T.eval x) (f_ext x)))
  have hcongr_cells :
      ((parityLeafCells T).map fun c =>
          ∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
            walshSignF ℝ (xor (T.eval x) (f_ext x))).sum =
        ((parityLeafCells T).map fun c =>
          ∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
            walshSignF ℝ (xor c.val (f_ext x))).sum := by
    congr 1
    refine List.map_congr_left fun c hc => ?_
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [parityLeafCells_sound T c hc x (Finset.mem_filter.mp hx).2]
  have hcell_bound : ∀ c ∈ parityLeafCells T,
      |∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
          walshSignF ℝ (xor c.val (f_ext x))| ≤
        (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) +
          (2 ^ r : ℝ) := by
    intro c hc
    have hpiv := (freshParityDT_cells_pivoted hfr c hc).1
    obtain ⟨a₀, ha₀_eq⟩ := exists_satisfying_of_pivoted hpiv
    have ha₀ : c.mem a₀ = true := by
      dsimp only [AffineCell.mem]
      rw [List.all_eq_true]
      intro pr hpr
      exact decide_eq_true (ha₀_eq pr hpr)
    obtain ⟨hcard, hsum⟩ := cell_card_and_sum_eq_affBias c f_ext ha₀
    let V := eqsSubspace c.eqs
    by_cases hbig : r ≤ subspaceDim V
    · have hbias_le : |((affBias f_ext V a₀ : ℚ) : ℝ)| ≤ (ε : ℝ) := by
        exact_mod_cast hExt V a₀ (hdr.trans hbig)
      have hsign_abs : |walshSignF ℝ c.val| = 1 := by
        cases c.val <;> simp [walshSignF]
      have hbound1 :
          |∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
              walshSignF ℝ (xor c.val (f_ext x))| ≤
            (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) := by
        rw [hsum, abs_mul, abs_mul, hsign_abs, one_mul, abs_of_pos (by positivity), hcard,
          Nat.cast_pow, Nat.cast_ofNat]
        calc (2 ^ subspaceDim V : ℝ) * |((affBias f_ext V a₀ : ℚ) : ℝ)|
            ≤ (2 ^ subspaceDim V : ℝ) * (ε : ℝ) :=
              mul_le_mul_of_nonneg_left hbias_le (by positivity)
          _ = (ε : ℝ) * (2 ^ subspaceDim V : ℝ) := by ring
      linarith [show (0 : ℝ) ≤ (2 ^ r : ℝ) by positivity]
    · have hlt : subspaceDim V < r := Nat.lt_of_not_le hbig
      have htri :
          |∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
              walshSignF ℝ (xor c.val (f_ext x))| ≤
            ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) := by
        calc |∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
                walshSignF ℝ (xor c.val (f_ext x))|
            ≤ ∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
                |walshSignF ℝ (xor c.val (f_ext x))| := Finset.abs_sum_le_sum_abs _ _
          _ = ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) := by
              have h1 : ∀ x : Assignment n, |walshSignF ℝ (xor c.val (f_ext x))| = (1 : ℝ) :=
                fun x => by cases xor c.val (f_ext x) <;> simp [walshSignF]
              rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hpow_lt : ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) ≤
          (2 ^ r : ℝ) := by
        rw [hcard]
        exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
      have hε_nn : 0 ≤ (ε : ℝ) *
          ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) :=
        mul_nonneg (by exact_mod_cast hε) (Nat.cast_nonneg _)
      linarith
  have hcards_sum :
      ((parityLeafCells T).map fun c =>
          ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ)).sum =
        (2 ^ n : ℝ) := by
    have h1 := sum_eq_sum_parityLeafCells T (fun _ => (1 : ℝ))
    have huniv_s : ∑ _x : Assignment n, (1 : ℝ) = (2 ^ n : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, PNP.XORCommFourierSparsityCore.card_assignment,
        nsmul_eq_mul, mul_one]
      push_cast; rfl
    have hmap : ((parityLeafCells T).map fun c =>
          ∑ _x ∈ Finset.univ.filter (fun x => c.mem x = true), (1 : ℝ)) =
        ((parityLeafCells T).map fun c =>
          ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ)) := by
      refine List.map_congr_left fun c _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [huniv_s, hmap] at h1
    exact h1.symm
  have hconst_sum :
      ((parityLeafCells T).map fun _c => (2 ^ r : ℝ)).sum = (T.leaves : ℝ) * (2 ^ r : ℝ) := by
    have hconst_eq : ((parityLeafCells T).map fun _c => (2 ^ r : ℝ)) =
        List.replicate (parityLeafCells T).length (2 ^ r : ℝ) := by
      rw [List.map_const']
    rw [hconst_eq, List.sum_replicate, nsmul_eq_mul, parityLeafCells_length T]
  have hmap_add :
      ((parityLeafCells T).map fun c =>
          (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) +
            (2 ^ r : ℝ)).sum =
        (ε : ℝ) * (2 ^ n : ℝ) + (T.leaves : ℝ) * (2 ^ r : ℝ) := by
    have hsplit :
        ((parityLeafCells T).map fun c =>
            (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) +
              (2 ^ r : ℝ)).sum =
          ((parityLeafCells T).map fun c =>
            (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ)).sum +
            ((parityLeafCells T).map fun _c => (2 ^ r : ℝ)).sum := by
      induction (parityLeafCells T) with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    have hfactor :
        ((parityLeafCells T).map fun c =>
            (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ)).sum =
          (ε : ℝ) * ((parityLeafCells T).map fun c =>
            ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ)).sum := by
      induction (parityLeafCells T) with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, ih, mul_add]
    rw [hsplit, hfactor, hcards_sum, hconst_sum]
  have hsum_abs :
      |∑ x : Assignment n, walshSignF ℝ (xor (T.eval x) (f_ext x))| ≤
        (ε : ℝ) * (2 ^ n : ℝ) + (T.leaves : ℝ) * (2 ^ r : ℝ) := by
    rw [hpart, hcongr_cells]
    calc |((parityLeafCells T).map fun c =>
            ∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
              walshSignF ℝ (xor c.val (f_ext x))).sum|
        ≤ ((parityLeafCells T).map fun c =>
            |∑ x ∈ Finset.univ.filter (fun x => c.mem x = true),
              walshSignF ℝ (xor c.val (f_ext x))|).sum := list_sum_abs_le _ _
      _ ≤ ((parityLeafCells T).map fun c =>
            (ε : ℝ) * ((Finset.univ.filter (fun x : Assignment n => c.mem x = true)).card : ℝ) +
              (2 ^ r : ℝ)).sum := list_sum_le_sum _ _ _ hcell_bound
      _ = (ε : ℝ) * (2 ^ n : ℝ) + (T.leaves : ℝ) * (2 ^ r : ℝ) := hmap_add
  dsimp only [boolCorr]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ)⁻¹)]
  have hpow_div : (2 ^ n : ℝ)⁻¹ * ((2 ^ r : ℝ) * (T.leaves : ℝ)) =
      (T.leaves : ℝ) / (2 ^ (n - r) : ℝ) := by
    have hns : (2 ^ (n - r) : ℝ) * (2 ^ r : ℝ) = (2 ^ n : ℝ) := by
      rw [← pow_add]
      exact_mod_cast congrArg (2 ^ ·) (Nat.sub_add_cancel hrn)
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    have h2nr : (2 ^ (n - r) : ℝ) ≠ 0 := by positivity
    field_simp [h2n, h2nr]
    rw [← hns]
    ring
  calc (2 ^ n : ℝ)⁻¹ * |∑ x : Assignment n, walshSignF ℝ (xor (T.eval x) (f_ext x))|
      ≤ (2 ^ n : ℝ)⁻¹ * ((ε : ℝ) * (2 ^ n : ℝ) + (T.leaves : ℝ) * (2 ^ r : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = (ε : ℝ) + (2 ^ n : ℝ)⁻¹ * ((2 ^ r : ℝ) * (T.leaves : ℝ)) := by
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [h2n]
    _ = (ε : ℝ) + (T.leaves : ℝ) / (2 ^ (n - r) : ℝ) := by rw [hpow_div]

/-- **Theorem 4.8 (`ck14_thm4_8_b2_affine_extractor_corr`, `[CK14]`):**
For any well-formed `B_2` circuit `C` on `n = C.varCount` inputs of size `s = C.size < 2.5n` and any
`(d, ε)`-affine extractor `f_ext` (`0 ≤ ε`) whose extraction dimension satisfies
`d ≤ (2.5n - s)² / (240n)`:
`boolCorr C f_ext ≤ ε + 3 * 2 ^ (-(2.5n - s)² / (240n))`. -/
theorem ck14_thm4_8_b2_affine_extractor_corr {C : B2Circuit} (hwf : C.WellFormed)
    (hsize : 2 * C.size < 5 * C.varCount)
    {d : Nat} {ε : ℚ} (f_ext : Assignment C.varCount → Bool) (hε : 0 ≤ ε)
    (hExt : IsAffineExtractor C.varCount d ε f_ext)
    (hd : (d : ℝ) ≤ ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 / (240 * (C.varCount : ℝ))) :
    let n := C.varCount
    let s := C.size
    boolCorr (fun x : Assignment n => C.eval (assignToWord x)) f_ext ≤
      (ε : ℝ) + 3 * (2 : ℝ) ^ (-(((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (240 * (n : ℝ)))) := by
  intro n s
  obtain ⟨T, hfr, _, hcomp, _, hleaves⟩ := ck14_lemma4_6_b2_to_pdt hwf hsize
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let delta : ℝ := ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (120 * (n : ℝ))
  have hdelta_nn : 0 ≤ delta := by positivity
  have hhalf_eq : delta / 2 = ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (240 * (n : ℝ)) := by
    dsimp only [delta]; ring
  have hhalf_le : delta / 2 ≤ (n : ℝ) := by
    rw [hhalf_eq]
    have hgap_nn : 0 ≤ (5 : ℝ) / 2 * (n : ℝ) - (s : ℝ) := by
      have : 2 * (s : ℝ) < 5 * (n : ℝ) := by exact_mod_cast hsize
      linarith
    have hgap_le : (5 : ℝ) / 2 * (n : ℝ) - (s : ℝ) ≤ (5 : ℝ) / 2 * (n : ℝ) := by
      have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
    have hsq : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 ≤ (25 / 4 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
    have hdiv : ((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (240 * (n : ℝ)) ≤ (n : ℝ) / 30 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  let r : Nat := Nat.floor (delta / 2)
  have hr_le_n : r ≤ n := by
    dsimp only [r]
    exact Nat.floor_le_of_le hhalf_le
  have hr_le_half : (r : ℝ) ≤ delta / 2 := Nat.floor_le (by positivity)
  have hdr : d ≤ r := by
    dsimp only [r]
    rw [← hhalf_eq] at hd
    exact Nat.le_floor hd
  have hcorr := ck14_lemma4_7_pdt_affine_extractor_corr hfr f_ext hε hdr hr_le_n hExt
  have hcongr : boolCorr (fun x : Assignment n => C.eval (assignToWord x)) f_ext =
      boolCorr T.eval f_ext :=
    boolCorr_congr_left (fun x => (hcomp x).symm)
  rw [hcongr]
  have hdiv : (T.leaves : ℝ) / (2 ^ (n - r) : ℝ) ≤
      3 * (2 : ℝ) ^ (-(((5 : ℝ) / 2 * (n : ℝ) - (s : ℝ)) ^ 2 / (240 * (n : ℝ)))) := by
    have h2nr : (2 ^ (n - r) : ℝ) = (2 : ℝ) ^ ((n : ℝ) - (r : ℝ)) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hr_le_n]
    have hexp : (n : ℝ) - delta - ((n : ℝ) - (r : ℝ)) ≤ -(delta / 2) := by linarith
    have h3l : (T.leaves : ℝ) / (2 ^ (n - r) : ℝ) ≤
        3 * (2 : ℝ) ^ ((n : ℝ) - delta) / (2 ^ (n - r) : ℝ) :=
      div_le_div_of_nonneg_right hleaves (by positivity)
    have hrpow_le : (2 : ℝ) ^ ((n : ℝ) - delta - ((n : ℝ) - (r : ℝ))) ≤
        (2 : ℝ) ^ (-(delta / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [← hhalf_eq]
    calc (T.leaves : ℝ) / (2 ^ (n - r) : ℝ)
        ≤ 3 * (2 : ℝ) ^ ((n : ℝ) - delta) / (2 ^ (n - r) : ℝ) := h3l
      _ = 3 * ((2 : ℝ) ^ ((n : ℝ) - delta) / (2 : ℝ) ^ ((n : ℝ) - (r : ℝ))) := by
          rw [h2nr]; ring
      _ = 3 * (2 : ℝ) ^ ((n : ℝ) - delta - ((n : ℝ) - (r : ℝ))) := by
          rw [← Real.rpow_sub (by norm_num)]
      _ ≤ 3 * (2 : ℝ) ^ (-(delta / 2)) := mul_le_mul_of_nonneg_left hrpow_le (by norm_num)
  linarith

/-- **Explicit Unconditional `quadTraceFn` PDT Correlation (`ck14_quad_trace_pdt_corr`):**
For every non-redundant `FreshParityDT Finset.univ T` over `n = 2 * k` bits (`1 ≤ k`), `c ≤ k`, and
nonzero quadratic-trace key `a₀ ≠ 0`, `Lemma 4.7` instantiated at cutoff `r = k + c` bounds the
correlation of `T` with the Gryaznov–Pudlák–Talebanfard extractor `quadTraceFn` by
`2 ^ (-c) + T.leaves / 2 ^ (k - c)`. -/
theorem ck14_quad_trace_pdt_corr (k c : Nat) (hk : 1 ≤ k) (hc : c ≤ k)
    {a₀ : GF2 k} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k)
    {T : ParityDT (2 * k) Bool} (hfr : FreshParityDT Finset.univ T) :
    boolCorr T.eval (quadTraceFn k hk a₀ a₁ a₂ a₃) ≤
      (((2 ^ c : ℚ)⁻¹ : ℚ) : ℝ) + (T.leaves : ℝ) / (2 ^ (k - c) : ℝ) := by
  have hExt := gpt22_lemma14_quad_trace_extractor k hk c ha₀ a₁ a₂ a₃
  have hε : (0 : ℚ) ≤ (2 ^ c : ℚ)⁻¹ := by positivity
  have hdr : k + c ≤ k + c := le_rfl
  have hrn : k + c ≤ 2 * k := by omega
  have hcorr := ck14_lemma4_7_pdt_affine_extractor_corr hfr
    (quadTraceFn k hk a₀ a₁ a₂ a₃) hε hdr hrn hExt
  have hsub : 2 * k - (k + c) = k - c := by omega
  simpa [hsub] using hcorr

/-- When `2 * c ≤ k` and `T.leaves ≤ 2 ^ (k - 2 * c)`, `ck14_quad_trace_pdt_corr` strengthens to
total correlation at most `2 * 2 ^ (-c)`. -/
theorem ck14_quad_trace_pdt_slack (k c : Nat) (hk : 1 ≤ k) (hc : 2 * c ≤ k)
    {a₀ : GF2 k} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k)
    {T : ParityDT (2 * k) Bool} (hfr : FreshParityDT Finset.univ T)
    (hleaves : T.leaves ≤ 2 ^ (k - 2 * c)) :
    boolCorr T.eval (quadTraceFn k hk a₀ a₁ a₂ a₃) ≤
      2 * (((2 ^ c : ℚ)⁻¹ : ℚ) : ℝ) := by
  have hbase := ck14_quad_trace_pdt_corr k c hk (by omega) ha₀ a₁ a₂ a₃ hfr
  have hdiv : (T.leaves : ℝ) / (2 ^ (k - c) : ℝ) ≤ (((2 ^ c : ℚ)⁻¹ : ℚ) : ℝ) := by
    have hl : (T.leaves : ℝ) ≤ (2 ^ (k - 2 * c) : ℝ) := by exact_mod_cast hleaves
    have hpow : (2 ^ (k - c) : ℝ) = (2 ^ (k - 2 * c) : ℝ) * (2 ^ c : ℝ) := by
      rw [← pow_add]
      exact_mod_cast congrArg (2 ^ ·) (by omega : k - c = (k - 2 * c) + c)
    have h2pos : (0 : ℝ) < (2 ^ (k - 2 * c) : ℝ) := by positivity
    have h2c : (0 : ℝ) < (2 ^ c : ℝ) := by positivity
    have hsimp : (2 ^ (k - 2 * c) : ℝ) / ((2 ^ (k - 2 * c) : ℝ) * (2 ^ c : ℝ)) =
        (((2 ^ c : ℚ)⁻¹ : ℚ) : ℝ) := by
      push_cast
      field_simp [h2pos.ne', h2c.ne']
    calc (T.leaves : ℝ) / (2 ^ (k - c) : ℝ)
        ≤ (2 ^ (k - 2 * c) : ℝ) / (2 ^ (k - c) : ℝ) :=
          div_le_div_of_nonneg_right hl (by positivity)
      _ = (2 ^ (k - 2 * c) : ℝ) / ((2 ^ (k - 2 * c) : ℝ) * (2 ^ c : ℝ)) := by rw [hpow]
      _ = (((2 ^ c : ℚ)⁻¹ : ℚ) : ℝ) := hsimp
  linarith

/-- Negative dimension check showing why `quadTraceFn` (`d = k + c ≥ n / 2`) lies strictly above the
`Thm 4.8` threshold `((5/2)n - s)² / (240n) ≤ n / 30` for every well-formed `B_2` circuit on
`n = 2 * k` inputs of size `s < 2.5n`, motivating the direct `Lemma 4.7` instantiation above. -/
theorem ck14_quad_trace_dim_exceeds_b2_cutoff (k c s : Nat) (hk : 1 ≤ k) (hsize : 2 * s < 5 * (2 * k)) :
    ((5 : ℝ) / 2 * ((2 * k : Nat) : ℝ) - (s : ℝ)) ^ 2 / (240 * ((2 * k : Nat) : ℝ)) <
      ((k + c : Nat) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hgap_nn : 0 ≤ (5 : ℝ) / 2 * ((2 * k : Nat) : ℝ) - (s : ℝ) := by
    have : 2 * (s : ℝ) < 5 * ((2 * k : Nat) : ℝ) := by exact_mod_cast hsize
    linarith
  have hgap_le : (5 : ℝ) / 2 * ((2 * k : Nat) : ℝ) - (s : ℝ) ≤ 5 * (k : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    push_cast; linarith
  have hsq : ((5 : ℝ) / 2 * ((2 * k : Nat) : ℝ) - (s : ℝ)) ^ 2 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith
  have hdiv : ((5 : ℝ) / 2 * ((2 * k : Nat) : ℝ) - (s : ℝ)) ^ 2 /
      (240 * ((2 * k : Nat) : ℝ)) ≤ (k : ℝ) / 16 := by
    have h240 : (240 * ((2 * k : Nat) : ℝ)) = 480 * (k : ℝ) := by push_cast; ring
    rw [h240, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2k : ((2 * k : Nat) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  rw [h2k] at hdiv ⊢
  push_cast
  linarith

end AffineExtractorCorr

/-! ## Section 3: Full Chen–Kabanets Atlas & Barrier Synthesis -/

section Atlas

/-- **Unconditional Peano-Free Chen–Kabanets Atlas (`ck14_peano_free_atlas`):**
Unites every main `U_2` and `B_2` `#SAT`, decision-tree, parity/affine correlation, DNF-compression,
Fourier-concentration, near-tightness, and counterexample theorem in `[propext, Classical.choice,
Quot.sound]` without any Peano consistency hypothesis. -/
theorem ck14_peano_free_atlas :
    -- (1) Deterministic `U_2` `#SAT` (`Thm 3.4`):
    (∀ {C : B2Circuit}, C.WellFormed → C.IsU2 → C.size < 3 * C.varCount →
      PNP.CK14SharpSATCountTheorem.u2SharpSAT C = PNP.CK14SharpSATCountTheorem.exactB2SatCard C ∧
      (PNP.CK14SharpSATCountTheorem.u2SharpSATOps C : ℝ) ≤
        4524 * ((C.varCount + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((C.varCount : ℝ) -
            (3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 / (45 * (C.varCount : ℝ)))) ∧
    -- (2) Deterministic `B_2` `#SAT` (`Thm 4.3`):
    (∀ {C : B2Circuit}, C.WellFormed → 2 * C.size < 5 * C.varCount →
      PNP.CK14SharpSATCountTheorem.b2SharpSAT C = PNP.CK14SharpSATCountTheorem.exactB2SatCard C ∧
      (PNP.CK14SharpSATCountTheorem.b2SharpSATOps C : ℝ) ≤
        4524 * ((C.varCount + 1 : Nat) : ℝ) ^ 4 *
          (2 : ℝ) ^ ((C.varCount : ℝ) -
            ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 / (64 * (C.varCount : ℝ)))) ∧
    -- (3) `U_2`-to-`QueryDT` (`Lem 3.6`), `QueryDT`-to-Parity (`Lem 3.7`), & `Thm 3.8`:
    (∀ {C : B2Circuit}, C.WellFormed → C.IsU2 → C.size < 3 * C.varCount →
      boolCorr (fun x : Assignment C.varCount => C.eval (assignToWord x)) parityFin ≤
        3 * (2 : ℝ) ^ (-((3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
          (135 * (C.varCount : ℝ))))) ∧
    -- (4) `U_2` Parity Near-Tightness (`3n - 2l - 1 < 3n - 2l`, `corr ≥ 2 ^ (-l)`):
    (∀ (n l : Nat) (hl1 : 1 ≤ l) (hln : l ≤ n),
      let C := PNP.CK14DTAndParityCorrTheorem.approxParityU2Circuit n l hl1 hln
      C.size = 3 * n - 2 * l - 1 ∧
      (2 : ℝ) ^ (-(l : ℝ)) ≤
        boolCorr (fun x : Assignment n => C.eval (assignToWord x)) parityFin) ∧
    -- (5) DNF Compression (`Cor 3.10`), `U_2` Fourier Tail (`Cor 3.11`), & `B_2` Counterexample:
    (∀ (n : Nat), 1 ≤ n →
      (PNP.Zwick91.parityB2Circuit n).WellFormed ∧
      (PNP.Zwick91.parityB2Circuit n).size < 3 * (PNP.Zwick91.parityB2Circuit n).varCount) ∧
    -- (6) `B_2`-to-`ParityDT` (`Lem 4.6`), `ParityDT` Affine Correlation (`Lem 4.7`), `Thm 4.8`,
    --     & Unconditional `quadTraceFn` PDT Correlation:
    ((∀ {C : B2Circuit}, C.WellFormed → 2 * C.size < 5 * C.varCount →
        ∀ {d : Nat} {ε : ℚ} (f_ext : Assignment C.varCount → Bool), 0 ≤ ε →
          IsAffineExtractor C.varCount d ε f_ext →
          (d : ℝ) ≤ ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
            (240 * (C.varCount : ℝ)) →
          boolCorr (fun x : Assignment C.varCount => C.eval (assignToWord x)) f_ext ≤
            (ε : ℝ) + 3 * (2 : ℝ) ^ (-(((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
              (240 * (C.varCount : ℝ))))) ∧
      (∀ (k c : Nat) (hk : 1 ≤ k) (_hc : c ≤ k)
        {a₀ : GF2 k} (_ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : GF2 k)
        {T : ParityDT (2 * k) Bool} (_hfr : FreshParityDT Finset.univ T),
        boolCorr T.eval (quadTraceFn k hk a₀ a₁ a₂ a₃) ≤
          (((2 ^ c : ℚ)⁻¹ : ℚ) : ℝ) + (T.leaves : ℝ) / (2 ^ (k - c) : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hwf hu hsz
    have h := ck14_thm3_4_u2_sharpSAT hwf hu hsz
    exact ⟨h.1, h.2.2⟩
  · intro C hwf hsz
    have h := ck14_thm4_3_b2_sharpSAT hwf hsz
    exact ⟨h.1, h.2.2⟩
  · intro C hwf hu hsz
    exact ck14_thm3_8_u2_parity_corr hwf hu hsz
  · intro n l hl1 hln
    have h := ck14_u2_parity_near_tightness n l hl1 hln
    exact ⟨h.1, h.2.2.2⟩
  · intro n hn
    have h := ck14_parityB2_fourier_counterexample n hn
    exact ⟨h.1, h.2.2.2.1⟩
  · refine ⟨?_, ?_⟩
    · intro C hwf hsz d ε f_ext hε hExt hd
      exact ck14_thm4_8_b2_affine_extractor_corr hwf hsz f_ext hε hExt hd
    · intro k c hk hc a₀ ha₀ a₁ a₂ a₃ T hfr
      exact ck14_quad_trace_pdt_corr k c hk hc ha₀ a₁ a₂ a₃ hfr

/-- **Chen–Kabanets & Grand Barrier Synthesis Capstone (`ck14_grand_capstone`):**
Combines the Peano-free Chen–Kabanets atlas (`ck14_peano_free_atlas`) with the repository's
four-barrier & escape-route synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`),
strictly isolating the Peano consistency assumption `[FFL.Entailment.Consistent Peano]` here. -/
theorem ck14_grand_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {C : B2Circuit}, C.WellFormed → C.IsU2 → C.size < 3 * C.varCount →
      boolCorr (fun x : Assignment C.varCount => C.eval (assignToWord x)) parityFin ≤
        3 * (2 : ℝ) ^ (-((3 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
          (135 * (C.varCount : ℝ))))) ∧
    (∀ {C : B2Circuit}, C.WellFormed → 2 * C.size < 5 * C.varCount →
      ∀ {d : Nat} {ε : ℚ} (f_ext : Assignment C.varCount → Bool), 0 ≤ ε →
        IsAffineExtractor C.varCount d ε f_ext →
        (d : ℝ) ≤ ((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
          (240 * (C.varCount : ℝ)) →
        boolCorr (fun x : Assignment C.varCount => C.eval (assignToWord x)) f_ext ≤
          (ε : ℝ) + 3 * (2 : ℝ) ^ (-(((5 : ℝ) / 2 * (C.varCount : ℝ) - (C.size : ℝ)) ^ 2 /
            (240 * (C.varCount : ℝ))))) ∧
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hatlas := ck14_peano_free_atlas
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨hatlas.2.2.1, fun {C} hwf hsz {d} {ε} f_ext hε hExt hd =>
    hatlas.2.2.2.2.2.1 hwf hsz f_ext hε hExt hd,
    ⟨hbar.2.2.2.1, hbar.2.2.2.2.2.2⟩⟩

end Atlas

end PNP.CK14B2AffineCorrTheorem
