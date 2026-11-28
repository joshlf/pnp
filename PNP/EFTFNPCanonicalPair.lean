import PNP.EFTFNPCanonicalPairSplit

/-!
# Concrete Canonical Disjoint NP-Pairs for TFNP-Augmented Extended Frege & Prover–Adversary Lower Bounds

This module completes the unconditional canonical disjoint NP-pair theorem for TFNP-augmented
Extended Frege (`⟨EF, R⟩`) and instantiates concrete multi-round query-bounded Prover–Adversary
games beyond PHP on connected Tseitin graphs (including the 4D grid `gridTseitinCNF`) together
with rank-bounded local partial inverses for the Weak Rank Principle (`WRP`). All Section 6
query-bounded adversary theorems are verified strictly choice-free (`[propext, Quot.sound]`), and
all canonical-pair theorems use only standard Lean axioms (zero `sorry`, zero custom axioms).

## Main Results

1. **Unconditional Polynomial Split-CNF Reduction (`SplitReduce.concreteEFTFNPCanonPair_poly_split_reduce`)**:
   For every circuit-verified total search problem `R : CircuitTFNP`, every `SplitCNF` `F`, and
   every refutation `π : EFTFNPProof R F.toCNF`, active-subformula DAG compression strips untouched
   formula tails and constructs a zero-gate polynomial-size `MultiCircuit` `enc : MultiCircuit nZ m`
   reducing `(F, π)` to the `m`-bit slice of `concreteEFTFNPCanonPair R`.
2. **Unconditional Canonicality (`concreteEFTFNPCanonPair_isCanonical`, `efConcreteCanonPair_isCanonical`)**:
   Combines `Reflection.concreteEFTFNPCanonPair_poly_reflection` (from
   `PNP.EFTFNPCanonicalPairReflection`) with `SplitReduce.concreteEFTFNPCanonPair_poly_split_reduce`
   to discharge `Nonempty (IsCanonicalPairForEFTFNP R (concreteEFTFNPCanonPair R))` unconditionally
   for every `R : CircuitTFNP`, and constructs a direct `Type`-valued witness
   `concreteEFTFNPCanonPair_isCanonical_of_bounds` (instantiated unconditionally for pure Extended
   Frege as `efConcreteCanonPair_isCanonical`).
3. **Assumption-Free Feasible Interpolation Equivalence & WRP / Pure-EF Instantiations**:
   - `ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable`: `⟨EF, R⟩` admits
     polynomial feasible interpolation if and only if `concreteEFTFNPCanonPair R` is polynomially
     separable (zero uninstantiated canonicality hypothesis).
   - `wrp_ef_tfnp_concrete_canon_pair_theorem`: instantiates canonicality, the feasible-interpolation
     equivalence, and the cryptographic commitment barrier for both `⟨EF, WRP⟩`
     (`R = wrpCircuitTFNP`) and pure Extended Frege (`R = botCircuitTFNP`).
   - `efTFNPCanonPair_isCanonical_of_clocked_bridge`: discharges `IsCanonicalPairForEFTFNP R`
     for clocked `BinaryMachine` verifier pairs `efTFNPCanonPair R satV V` under explicit
     reflection and split-reduction hypotheses.
4. **Concrete Multi-Round Query-Bounded Prover–Adversary Games Beyond PHP**:
   - `queryBoundedAdversary_of_local_sat`: choice-free compiler turning any `cap`-local
     satisfiability property of a CNF into a `QueryBoundedAdversary` for every semantic line
     language `Lines : SemanticLineLanguage n`.
   - `tseitinQueryAdversary` and `gridTseitinQueryAdversary`: concrete multi-round
     `QueryBoundedAdversary` on any connected Tseitin graph (and specifically `gridTseitinCNF m hm`
     with query budget `m ^ 4 - 1`), forcing `m ^ 4 ≤ π.size` on every single-axiom semantic
     refutation in any semantic line language (`gridTseitin_adversary_semantic_size_lower_bound`).
   - `wrp_partial_inverse_on_proper_rows`: concrete rank-`n` partial inverse `(A, B)` matching
     `I_{n+1}` on any proper subset of at most `n` rows (`WRP(n, n + 1)` local consistency).
   - `ef_tfnp_canon_pair_and_adversary_synthesis`: unified synthesis packaging canonicality,
     feasible-interpolation equivalence, commitment barriers, and query-bounded adversary bounds.

## Scope

All theorems in this file are either unconditional equivalences, unconditional lower bounds for
single-axiom semantic refutations, or conditional barrier implications. Open conjectures such as
superpolynomial Extended Frege lower bounds, `NP ≠ coNP`, and `TFNP ≠ FP` are neither assumed
nor claimed.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.EFTFNPCanonicalPair

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 4: Unconditional Polynomial Split-CNF Reduction (`poly_split_reduce`)

Given any `SplitCNF` `F` and any `π : EFTFNPProof R F.toCNF`, we compress the active formulas of
`π` into a bounded-size implication-DAG slice `m = encodeSliceLen π.instSize s0` of
`concreteEFTFNPCanonPair R`, encoded via a zero-gate `MultiCircuit nZ m`. -/

namespace SplitReduce

/-- Phase B2: derive `nodeOf (liftFormula E (liftClause W_R M c))` for any satisfied `B`-clause `c`
(`≤ 56 + 2 * decPrefixLen S c` nodes, `≤ 42 + 2 * decPrefixLen S c` steps). -/
private theorem deriveBClause {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hLit : IsLitClosed S) (hFalsum : .falsum ∈ S)
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (hZLen : activeZ.length ≤ s)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (y : Assignment nB) (z : Assignment nZ)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E) → Nat)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hZCh : ∀ (j : Nat) (hj : j < activeZ.length), pb0.aChild j = (1, if z activeZ[j] then 1 else 0))
    (c : Clause (nA + nB + nZ)) (hcB : isBClause nA nB nZ c = true)
    (hcMem : liftFormula E (liftClause (R.outLen instSize) M c) ∈ S)
    (hSat : c.eval (splitAssign (fun _ => false) y z) = true)
    (hN : pb0.pfNodes.length + (56 + 2 * decPrefixLen S c) ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + (42 + 2 * decPrefixLen S c) ≤ dagBudgetConst * (s * s)) :
    PBStep pb0 (56 + 2 * decPrefixLen S c) (42 + 2 * decPrefixLen S c)
      (nodeOf (liftFormula E (liftClause (R.outLen instSize) M c))) := by
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  have hIB1 : ∀ p : DagPB R instSize s, p.InBounds 1 := fun p => by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
  induction c with
  | nil => simp [Clause.eval] at hSat
  | cons l rest ih =>
      dsimp only [decPrefixLen] at hN hS ⊢
      by_cases hd : isClauseDecomposed S l rest = true
      · simp only [hd, ↓reduceIte] at hN hS ⊢
        have hDec := of_decide_eq_true hd
        have hRestMem := hDec.2.2
        have hLNegMem := hDec.2.1
        have hBCons : isVarX nA nB nZ l.var = false ∧ isBClause nA nB nZ rest = true := by
          simpa [isBClause, Bool.and_eq_true] using hcB
        have hNotX : ¬ (l.var.val < nA) := fun h => by
          have : isVarX nA nB nZ l.var = true := decide_eq_true h
          rw [hBCons.1] at this; cases this
        have hImpCl : pb0.HasImp (nodeOf (liftFormula E (liftClause (R.outLen instSize) M (l :: rest))))
            (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
            (nodeOf (liftFormula E (liftClause (R.outLen instSize) M rest))) := by
          have h := (hG _ hcMem).2
          rw [liftFormula_liftClause_cons] at h ⊢; dsimp only [fregeOr, GoldenNode] at h ⊢
          simp only [hLNegMem, hRestMem, and_self, ↓reduceIte] at h; exact h
        by_cases hRestSat : Clause.eval rest (splitAssign (fun _ => false) y z) = true
        · obtain ⟨p1, iR, e1, v1, n1, sc1, hR⟩ := ih hBCons.2 hRestMem hRestSat (by omega) (by omega)
          obtain ⟨p2, idx, e2, v2, n2, sc2, hd2⟩ := pbWeakenAt p1 v1 (by omega) (by omega)
            (hImpCl.mono e1) ((hG _ hRestMem).1.mono e1) ((hG _ hcMem).1.mono e1) hR
          exact ⟨p2, idx, e1.trans e2, v2, by omega, by omega, hd2⟩
        · have hLitSat : Lit.eval l (splitAssign (fun _ => false) y z) = true := by
            simp only [Clause.eval, List.any_cons, Bool.or_eq_true] at hSat
            exact hSat.resolve_right hRestSat
          have hVarMem : FregeFormula.var ⟨l.var.val, by omega⟩ ∈ S := by
            dsimp only [liftedLitForm, FregeFormula.neg] at hLNegMem
            cases hsg : l.sign <;> (rw [hsg] at hLNegMem; simp only [Bool.false_eq_true, ↓reduceIte] at hLNegMem; exact hLit _ hLNegMem _ (by simp [litCloseOne]))
          have hNodeV : nodeOf (.var ⟨l.var.val, by omega⟩) = varNodeOf s activeX activeZ y l.var := by
            have h := (hG _ hVarMem).2; dsimp only [GoldenNode] at h
            simp only [l.var.isLt, ↓reduceDIte] at h; exact h
          cases hsg : l.sign
          · -- `l.sign = false`: `splitAssign _ y z l.var = false`.
            have hValF : splitAssign (fun _ => false) y z l.var = false := by
              dsimp only [Lit.eval] at hLitSat; rw [hsg] at hLitSat
              cases h : splitAssign (fun _ => false) y z l.var <;> simp [h] at hLitSat ⊢
            have hVNegMem : (FregeFormula.var ⟨l.var.val, by omega⟩ : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)).neg ∈ S := by
              dsimp only [liftedLitForm, FregeFormula.neg] at hLNegMem ⊢
              rw [hsg] at hLNegMem; simp only [Bool.false_eq_true, ↓reduceIte] at hLNegMem
              exact hLit _ hLNegMem _ (by simp [litCloseOne])
            have hVNegMem' : FregeFormula.imp (.var ⟨l.var.val, by omega⟩) .falsum ∈ S := hVNegMem
            have hImpVNeg : pb0.HasImp (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg)
                (nodeOf (.var ⟨l.var.val, by omega⟩)) 0 := by
              have h := (hG _ hVNegMem).2; dsimp only [FregeFormula.neg, GoldenNode] at h
              simp only [hVarMem, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
            have hImpNN : pb0.HasImp (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
                (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) 0 := by
              have h := (hG _ hLNegMem).2; dsimp only [liftedLitForm, FregeFormula.neg, GoldenNode] at h ⊢
              rw [hsg] at h ⊢; simp only [Bool.false_eq_true, ↓reduceIte, hVNegMem', hFalsum, and_self] at h ⊢
              rw [← h0Eq]; exact h
            have hDerVNeg : PBStep pb0 20 15 (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) := by
              by_cases hy : l.var.val < nA + nB
              · have hyf : y ⟨l.var.val - nA, by omega⟩ = false := by
                  dsimp only [splitAssign] at hValF; simp only [hNotX, hy, ↓reduceDIte] at hValF; exact hValF
                have hv0Eq : nodeOf (.var ⟨l.var.val, by omega⟩) = 0 := by
                  rw [hNodeV]; dsimp only [varNodeOf]; simp only [hNotX, hy, ↓reduceDIte, hyf, Bool.false_eq_true, ↓reduceIte]
                have hImp00 : pb0.HasImp (nodeOf (FregeFormula.var ⟨l.var.val, by omega⟩).neg) 0 0 := by
                  rw [hv0Eq] at hImpVNeg; exact hImpVNeg
                have hIB0 : pb0.InBounds 0 := by rw [← hv0Eq]; exact (hG _ hVarMem).1
                obtain ⟨p1, idx, e1, v1, n1, sc1, hd1⟩ := pbIdAt pb0 hv0 (by omega) (by omega)
                  hImp00 hIB0 (hG _ hVNegMem).1
                exact ⟨p1, idx, e1, v1, by omega, by omega, hd1⟩
              · have hzf : z ⟨l.var.val - (nA + nB), by omega⟩ = false := by
                  dsimp only [splitAssign] at hValF; simp only [hNotX, hy, ↓reduceDIte] at hValF; exact hValF
                have hmem := hZMem ⟨l.var.val - (nA + nB), by omega⟩ (by
                  have hEq : (⟨nA + nB + (l.var.val - (nA + nB)), by omega⟩ : Fin (((nA + nB + nZ) + R.outLen instSize + M) + E)) =
                      ⟨l.var.val, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hEq]; exact hVarMem)
                set j := findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ
                have hjLt : j < activeZ.length := findIdxOf_lt hmem
                have hjEq : activeZ[j] = ⟨l.var.val - (nA + nB), by omega⟩ := getElem_findIdxOf hmem
                have hvZ : nodeOf (.var ⟨l.var.val, by omega⟩) = DagLayout.aGateNode s j := by
                  rw [hNodeV]; dsimp only [varNodeOf]; simp only [hNotX, hy, ↓reduceDIte]; rfl
                have hChJ : pb0.aChild j = (1, 0) := by
                  rw [hZCh j hjLt, hjEq, hzf]; rfl
                have hZImp : pb0.HasImp (nodeOf (.var ⟨l.var.val, by omega⟩)) 1 0 := by
                  rw [hvZ]
                  exact pb0.hasImp_aGate j 1 0 (Nat.lt_of_lt_of_le hjLt hZLen) hChJ
                    (by dsimp only [DagLayout.aGateNode]; omega) (by dsimp only [DagLayout.aGateNode]; omega)
                -- From `vN = 1 → 0`, derive `vN → 0` via `pbTop` + `pbId vN` + `pbWeaken (vN → 1)` + `pbImpMPAt` (`17, 15`).
                obtain ⟨p1, iT, e1, v1, n1, sc1, hT⟩ := pbTop pb0 hv0 (by omega) (by omega)
                obtain ⟨p2, iId, vv, e2, v2, n2, sc2, hvv, ivv, hId⟩ := pbId p1 v1 (by omega) (by omega) ((hG _ hVarMem).1.mono e1)
                obtain ⟨p3, iW, v1n, e3, v3, n3, sc3, hv1n, iv1n, hW⟩ := pbWeaken p2 v2 (by omega) (by omega)
                  (hIB1 p2) ((hG _ hVarMem).1.mono (e1.trans e2)) (hT.mono e2)
                obtain ⟨p4, idx, e4, v4, n4, sc4, hd4⟩ := pbImpMPAt p3 v3 (by omega) (by omega)
                  (hZImp.mono (e1.trans (e2.trans e3))) (hvv.mono e3) hv1n (hImpVNeg.mono (e1.trans (e2.trans e3)))
                  (ivv.mono e3) iv1n ((hG _ hVNegMem).1.mono (e1.trans (e2.trans e3))) (hId.mono e3) hW
                exact ⟨p4, idx, e1.trans (e2.trans (e3.trans e4)), v4, by omega, by omega, hd4⟩
            obtain ⟨p1, iVN, e1, v1, n1, sc1, hVN⟩ := hDerVNeg
            obtain ⟨p2, idx, e2, v2, n2, sc2, hd2⟩ := pbDeriveNegImp p1 v1 (by omega) (by omega)
              (hImpNN.mono e1) (hImpCl.mono e1) ((hG _ hVNegMem).1.mono e1) ((hG _ hLNegMem).1.mono e1)
              ((hG _ hRestMem).1.mono e1) ((hG _ hcMem).1.mono e1) hVN
            exact ⟨p2, idx, e1.trans e2, v2, by omega, by omega, hd2⟩
          · -- `l.sign = true`: `splitAssign _ y z l.var = true`.
            have hValT : splitAssign (fun _ => false) y z l.var = true := by
              dsimp only [Lit.eval] at hLitSat; rw [hsg] at hLitSat; simpa using hLitSat
            have hImpVNeg : pb0.HasImp (nodeOf (liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg)
                (nodeOf (.var ⟨l.var.val, by omega⟩)) 0 := by
              have h := (hG _ hLNegMem).2; dsimp only [liftedLitForm, FregeFormula.neg, GoldenNode] at h ⊢
              rw [hsg] at h ⊢; simp only [↓reduceIte, hVarMem, hFalsum, and_self] at h ⊢
              rw [← h0Eq]; exact h
            have hDerV : PBStep pb0 6 5 (nodeOf (.var ⟨l.var.val, by omega⟩)) := by
              by_cases hy : l.var.val < nA + nB
              · have hyt : y ⟨l.var.val - nA, by omega⟩ = true := by
                  dsimp only [splitAssign] at hValT; simp only [hNotX, hy, ↓reduceDIte] at hValT; exact hValT
                have hv1 : nodeOf (.var ⟨l.var.val, by omega⟩) = 1 := by
                  rw [hNodeV]; dsimp only [varNodeOf]; simp only [hNotX, hy, ↓reduceDIte, hyt, ↓reduceIte]
                rw [hv1]; exact pbTop pb0 hv0 (by omega) (by omega)
              · have hzt : z ⟨l.var.val - (nA + nB), by omega⟩ = true := by
                  dsimp only [splitAssign] at hValT; simp only [hNotX, hy, ↓reduceDIte] at hValT; exact hValT
                have hmem := hZMem ⟨l.var.val - (nA + nB), by omega⟩ (by
                  have hEq : (⟨nA + nB + (l.var.val - (nA + nB)), by omega⟩ : Fin (((nA + nB + nZ) + R.outLen instSize + M) + E)) =
                      ⟨l.var.val, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hEq]; exact hVarMem)
                set j := findIdxOf ⟨l.var.val - (nA + nB), by omega⟩ activeZ
                have hjLt : j < activeZ.length := findIdxOf_lt hmem
                have hjEq : activeZ[j] = ⟨l.var.val - (nA + nB), by omega⟩ := getElem_findIdxOf hmem
                have hvZ : nodeOf (.var ⟨l.var.val, by omega⟩) = DagLayout.aGateNode s j := by
                  rw [hNodeV]; dsimp only [varNodeOf]; simp only [hNotX, hy, ↓reduceDIte]; rfl
                have hChJ : pb0.aChild j = (1, 1) := by rw [hZCh j hjLt, hjEq, hzt]; rfl
                have hZImp : pb0.HasImp (nodeOf (.var ⟨l.var.val, by omega⟩)) 1 1 := by
                  rw [hvZ]
                  exact pb0.hasImp_aGate j 1 1 (Nat.lt_of_lt_of_le hjLt hZLen) hChJ
                    (by dsimp only [DagLayout.aGateNode]; omega) (by dsimp only [DagLayout.aGateNode]; omega)
                exact pbIdAt pb0 hv0 (by omega) (by omega) hZImp (hIB1 pb0) (hG _ hVarMem).1
            obtain ⟨p1, iV, e1, v1, n1, sc1, hV⟩ := hDerV
            obtain ⟨p2, idx, e2, v2, n2, sc2, hd2⟩ := pbDeriveNegImp p1 v1 (by omega) (by omega)
              (hImpVNeg.mono e1) (hImpCl.mono e1) ((hG _ hVarMem).1.mono e1) ((hG _ hLNegMem).1.mono e1)
              ((hG _ hRestMem).1.mono e1) ((hG _ hcMem).1.mono e1) hV
            exact ⟨p2, idx, e1.trans e2, v2, by omega, by omega, hd2⟩
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hN hS ⊢
        have hNotBoth : ¬ ((liftedLitForm (W_R := R.outLen instSize) (M := M) (E := E) l).neg ∈ S ∧
            liftFormula E (liftClause (R.outLen instSize) M rest) ∈ S) := fun h =>
          hd (decide_eq_true ⟨hcMem, h.1, h.2⟩)
        have hEq1 : nodeOf (liftFormula E (liftClause (R.outLen instSize) M (l :: rest))) = 1 := by
          have h := (hG _ hcMem).2; rw [liftFormula_liftClause_cons] at h ⊢
          dsimp only [fregeOr, GoldenNode] at h ⊢; simp only [hNotBoth, ↓reduceIte] at h; exact h
        rw [hEq1]
        obtain ⟨p1, idx, e1, v1, n1, sc1, hd1⟩ := pbTop pb0 hv0 (by omega) (by omega)
        exact ⟨p1, idx, e1, v1, by omega, by omega, hd1⟩

/-- Phase B5: simulate `π.soundDeriv.steps` inside `DagPB`, deriving `nodeOf` of every line in
`efRun` (`≤ 6 * steps.length` nodes, `≤ 5 * steps.length` steps). -/
private theorem phaseB5_soundDeriv {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (hyps : List (FregeFormula ((nA + nB + nZ) + R.outLen instSize + cGates.length)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) → Nat)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hHyps : ∀ φ ∈ hyps, ∃ idx, pb0.HasStep idx (nodeOf (liftFormula E φ)))
    (steps : List (EFStep ((nA + nB + nZ) + R.outLen instSize + cGates.length) E))
    (prev : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (hPrev : ∀ j, j < prev.length → ∃ idx, pb0.HasStep idx (nodeOf (prev.getD j .falsum)))
    (hTpl : ∀ φ ∈ collectStepsTemplates extDefs prev steps, φ ∈ S)
    (hVal : efStepsValid hyps extDefs prev steps = true)
    (hN : pb0.pfNodes.length + 6 * steps.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 5 * steps.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 6 * steps.length ∧
      pb.steps.length ≤ pb0.steps.length + 5 * steps.length ∧
      ∀ j, j < (efRun extDefs prev steps).length →
        ∃ idx, pb.HasStep idx (nodeOf ((efRun extDefs prev steps).getD j .falsum)) := by
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  induction steps generalizing prev pb0 with
  | nil =>
      exact ⟨pb0, DagPB.Ext.refl pb0, hv0, by omega, by omega, hPrev⟩
  | cons st rest ih =>
      simp only [efStepsValid, Bool.and_eq_true] at hVal
      have hStTpl : ∀ φ ∈ efStepTemplates extDefs prev st, φ ∈ S := fun φ hφ =>
        hTpl φ (List.mem_append_left _ hφ)
      have hRestTpl : ∀ φ ∈ collectStepsTemplates extDefs (prev ++ [st.formula extDefs prev]) rest, φ ∈ S := fun φ hφ =>
        hTpl φ (List.mem_append_right _ hφ)
      have hOne : PBStep pb0 6 5 (nodeOf (st.formula extDefs prev)) := by
        cases st with
        | hyp φ =>
            have hφM : φ ∈ hyps := of_decide_eq_true hVal.1
            obtain ⟨idx, hidx⟩ := hHyps φ hφM
            exact ⟨pb0, idx, DagPB.Ext.refl pb0, hv0, by omega, by omega, hidx⟩
        | extFwd i =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
            have hi : i < E := hVal.1.1
            dsimp only [EFStep.formula, efStepTemplates] at hStTpl ⊢
            simp only [hi, ↓reduceDIte] at hStTpl ⊢
            set vF : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) :=
              .var ⟨(nA + nB + nZ) + R.outLen instSize + cGates.length + i, by omega⟩
            set dF := extDefs.getD i .falsum
            have hmVD : vF.imp dF ∈ S := hStTpl _ List.mem_cons_self
            have hmV : vF ∈ S := hStTpl _ (by simp)
            have hmD : dF ∈ S := hStTpl _ (by simp)
            have hvEqD : nodeOf vF = nodeOf dF := by
              have h := (hG vF hmV).2; dsimp only [vF, GoldenNode] at h
              simp only [show ¬ ((nA + nB + nZ) + R.outLen instSize + cGates.length + i < nA + nB + nZ) by omega,
                show ¬ ((nA + nB + nZ) + R.outLen instSize + cGates.length + i < nA + nB + nZ + R.outLen instSize) by omega,
                show ¬ ((nA + nB + nZ) + R.outLen instSize + cGates.length + i < nA + nB + nZ + R.outLen instSize + cGates.length) by omega,
                ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at h; exact h
            have hImp : pb0.HasImp (nodeOf (vF.imp dF)) (nodeOf vF) (nodeOf vF) := by
              have h := (hG _ hmVD).2; dsimp only [GoldenNode] at h
              simp only [hmV, hmD, and_self, ↓reduceIte] at h; rw [← hvEqD] at h; exact h
            exact pbIdAt pb0 hv0 (by simp only [List.length_cons] at hN; omega)
              (by simp only [List.length_cons] at hS; omega) hImp (hG _ hmV).1 (hG _ hmVD).1
        | extBwd i =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
            have hi : i < E := hVal.1.1
            dsimp only [EFStep.formula, efStepTemplates] at hStTpl ⊢
            simp only [hi, ↓reduceDIte] at hStTpl ⊢
            set vF : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) :=
              .var ⟨(nA + nB + nZ) + R.outLen instSize + cGates.length + i, by omega⟩
            set dF := extDefs.getD i .falsum
            have hmDV : dF.imp vF ∈ S := hStTpl _ List.mem_cons_self
            have hmV : vF ∈ S := hStTpl _ (by simp)
            have hmD : dF ∈ S := hStTpl _ (by simp)
            have hvEqD : nodeOf vF = nodeOf dF := by
              have h := (hG vF hmV).2; dsimp only [vF, GoldenNode] at h
              simp only [show ¬ ((nA + nB + nZ) + R.outLen instSize + cGates.length + i < nA + nB + nZ) by omega,
                show ¬ ((nA + nB + nZ) + R.outLen instSize + cGates.length + i < nA + nB + nZ + R.outLen instSize) by omega,
                show ¬ ((nA + nB + nZ) + R.outLen instSize + cGates.length + i < nA + nB + nZ + R.outLen instSize + cGates.length) by omega,
                ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at h; exact h
            have hImp : pb0.HasImp (nodeOf (dF.imp vF)) (nodeOf vF) (nodeOf vF) := by
              have h := (hG _ hmDV).2; dsimp only [GoldenNode] at h
              simp only [hmD, hmV, and_self, ↓reduceIte] at h; rw [← hvEqD] at h; exact h
            exact pbIdAt pb0 hv0 (by simp only [List.length_cons] at hN; omega)
              (by simp only [List.length_cons] at hS; omega) hImp (hG _ hmV).1 (hG _ hmDV).1
        | axK φ ψ =>
            have h1 : φ.imp (ψ.imp φ) ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h2 : ψ.imp φ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h3 : φ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h4 : ψ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have hi1 : pb0.HasImp (nodeOf (φ.imp (ψ.imp φ))) (nodeOf φ) (nodeOf (ψ.imp φ)) := by
              have h := (hG _ h1).2; dsimp only [GoldenNode] at h; simp only [h3, h2, and_self, ↓reduceIte] at h; exact h
            have hi2 : pb0.HasImp (nodeOf (ψ.imp φ)) (nodeOf ψ) (nodeOf φ) := by
              have h := (hG _ h2).2; dsimp only [GoldenNode] at h; simp only [h4, h3, and_self, ↓reduceIte] at h; exact h
            obtain ⟨p1, idx, e1, v1, n1, sc1, hd1⟩ := pbEmit pb0 hv0
              (by simp only [List.length_cons] at hS; omega)
              (.axK (nodeOf (φ.imp (ψ.imp φ))) (nodeOf φ) (nodeOf ψ) (nodeOf (ψ.imp φ))) ⟨hi1, hi2⟩
            exact ⟨p1, idx, e1, v1, by omega, by omega, hd1⟩
        | axS φ ψ χ =>
            have hL : (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)) ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h5 : φ.imp (ψ.imp χ) ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h4 : ψ.imp χ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h8 : (φ.imp ψ).imp (φ.imp χ) ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h6 : φ.imp ψ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h7 : φ.imp χ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h1 : φ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h2 : ψ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have h3 : χ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have mkI : ∀ {a b}, a.imp b ∈ S → a ∈ S → b ∈ S → pb0.HasImp (nodeOf (a.imp b)) (nodeOf a) (nodeOf b) :=
              fun hab ha hb => by have h := (hG _ hab).2; dsimp only [GoldenNode] at h; simp only [ha, hb, and_self, ↓reduceIte] at h; exact h
            obtain ⟨p1, idx, e1, v1, n1, sc1, hd1⟩ := pbEmit pb0 hv0
              (by simp only [List.length_cons] at hS; omega)
              (.axS (nodeOf ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))))
                (nodeOf φ) (nodeOf ψ) (nodeOf χ) (nodeOf (ψ.imp χ)) (nodeOf (φ.imp (ψ.imp χ)))
                (nodeOf (φ.imp ψ)) (nodeOf (φ.imp χ)) (nodeOf ((φ.imp ψ).imp (φ.imp χ))))
              ⟨mkI hL h5 h8, mkI h5 h1 h4, mkI h4 h2 h3, mkI h8 h6 h7, mkI h6 h1 h2, mkI h7 h1 h3⟩
            exact ⟨p1, idx, e1, v1, by omega, by omega, hd1⟩
        | axDN φ =>
            have hL : φ.neg.neg.imp φ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have hNN : φ.neg.neg ∈ S := hStTpl _ (by simp [efStepTemplates])
            have hN' : φ.neg ∈ S := hStTpl _ (by simp [efStepTemplates])
            have hP : φ ∈ S := hStTpl _ (by simp [efStepTemplates])
            have hi1 : pb0.HasImp (nodeOf (φ.neg.neg.imp φ)) (nodeOf φ.neg.neg) (nodeOf φ) := by
              have h := (hG _ hL).2; dsimp only [GoldenNode] at h; simp only [hNN, hP, and_self, ↓reduceIte] at h; exact h
            have hi2 : pb0.HasImp (nodeOf φ.neg.neg) (nodeOf φ.neg) 0 := by
              have h := (hG _ hNN).2; dsimp only [FregeFormula.neg, GoldenNode] at h
              have hN'' : φ.imp .falsum ∈ S := hN'
              simp only [hN'', hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
            have hi3 : pb0.HasImp (nodeOf φ.neg) (nodeOf φ) 0 := by
              have h := (hG _ hN').2; dsimp only [FregeFormula.neg, GoldenNode] at h
              simp only [hP, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
            obtain ⟨p1, idx, e1, v1, n1, sc1, hd1⟩ := pbEmit pb0 hv0
              (by simp only [List.length_cons] at hS; omega)
              (.axDN (nodeOf (φ.neg.neg.imp φ)) (nodeOf φ) (nodeOf φ.neg) (nodeOf φ.neg.neg)) ⟨hi1, hi2, hi3⟩
            exact ⟨p1, idx, e1, v1, by omega, by omega, hd1⟩
        | mp i j =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
            obtain ⟨⟨hiLt, hjLt⟩, hMatch⟩ := hVal.1
            obtain ⟨idxI, hStepI⟩ := hPrev i hiLt
            obtain ⟨idxJ, hStepJ⟩ := hPrev j hjLt
            cases hlj : prev.getD j .falsum with
            | falsum => rw [hlj] at hMatch; cases hMatch
            | var _ => rw [hlj] at hMatch; cases hMatch
            | imp a b =>
                rw [hlj] at hMatch
                have haEq : a = prev.getD i .falsum := (of_decide_eq_true hMatch).symm
                dsimp only [EFStep.formula, efStepTemplates] at hStTpl ⊢
                rw [hlj] at hStTpl ⊢
                have hmAB : a.imp b ∈ S := hStTpl _ (by simp)
                have hmA : a ∈ S := haEq ▸ hStTpl _ (by simp)
                have hmB : b ∈ S := hStTpl _ (by simp)
                have hImp : pb0.HasImp (nodeOf (a.imp b)) (nodeOf a) (nodeOf b) := by
                  have h := (hG _ hmAB).2; dsimp only [GoldenNode] at h
                  simp only [hmA, hmB, and_self, ↓reduceIte] at h; exact h
                rw [hlj] at hStepJ; rw [← haEq] at hStepI
                obtain ⟨p1, idx, e1, v1, n1, sc1, hd1⟩ := pbMP pb0 hv0
                  (by simp only [List.length_cons] at hS; omega) hImp hStepI hStepJ
                exact ⟨p1, idx, e1, v1, by omega, by omega, hd1⟩
      obtain ⟨p1, iNew, e1, v1, n1, sc1, hNew⟩ := hOne
      have hG1 : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y p1 nodeOf φ := fun φ hφ => by
        have h := hG φ hφ
        refine ⟨h.1.mono e1, ?_⟩
        cases φ with
        | falsum => exact h.2
        | var _ => exact h.2
        | imp a b =>
            dsimp only [GoldenNode] at h ⊢
            by_cases hab : a ∈ S ∧ b ∈ S
            · simp only [hab, and_self, ↓reduceIte] at h ⊢; exact h.2.mono e1
            · simp only [hab, ↓reduceIte] at h ⊢; exact h.2
      have hPrev1 : ∀ j, j < (prev ++ [st.formula extDefs prev]).length →
          ∃ idx, p1.HasStep idx (nodeOf ((prev ++ [st.formula extDefs prev]).getD j .falsum)) := fun j hj => by
        by_cases hlt : j < prev.length
        · obtain ⟨idx, hidx⟩ := hPrev j hlt
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          exact ⟨idx, hidx.mono e1⟩
        · have heq : j = prev.length := by simp at hj; omega
          subst heq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact ⟨iNew, hNew⟩
      obtain ⟨p2, e2, v2, n2, sc2, hAll⟩ := ih p1 v1 hG1
        (fun φ hφ => let ⟨idx, hidx⟩ := hHyps φ hφ; ⟨idx, hidx.mono e1⟩) (prev ++ [st.formula extDefs prev]) hPrev1 hRestTpl hVal.2
        (by simp only [List.length_cons] at hN; omega) (by simp only [List.length_cons] at hS; omega)
      exact ⟨p2, e1.trans e2, v2, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, hAll⟩

/-- Phase B6: peel `fregeDisj` of `goalDisjuncts` down to `0` (`botNode`) using derived clause nodes
(`≤ 35 * ps.length` nodes, `≤ 25 * ps.length` steps). -/
private theorem phaseB6_peelGoal {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) → Nat)
    (ps : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) ×
                FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (hSpine : ∀ φ ∈ disjSpine (ps.map fun p => fregeAnd p.1 p.2.neg), φ ∈ S)
    (hDisj : ∀ p ∈ ps, ∀ φ ∈ goalDisjunctNodes p.1 p.2, φ ∈ S)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hClauses : ∀ p ∈ ps, ∃ idx, pb0.HasStep idx (nodeOf p.2))
    {iGoal : Nat} (hGoal : pb0.HasStep iGoal (nodeOf (fregeDisj (ps.map fun p => fregeAnd p.1 p.2.neg))))
    (hN : pb0.pfNodes.length + 35 * ps.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 25 * ps.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb idx, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 35 * ps.length ∧
      pb.steps.length ≤ pb0.steps.length + 25 * ps.length ∧
      pb.HasStep idx 0 := by
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  induction ps generalizing pb0 iGoal with
  | nil =>
      simp only [List.map_nil, fregeDisj] at hGoal
      rw [h0Eq] at hGoal
      exact ⟨pb0, iGoal, DagPB.Ext.refl pb0, hv0, by omega, by omega, hGoal⟩
  | cons p rest ih =>
      let d := fregeAnd p.1 p.2.neg
      have hSpCur : fregeDisj (d :: rest.map fun q => fregeAnd q.1 q.2.neg) ∈ S :=
        hSpine _ List.mem_cons_self
      have hSpDNeg : d.neg ∈ S := hSpine _ (by simp [disjSpine, d])
      have hSpRest : fregeDisj (rest.map fun q => fregeAnd q.1 q.2.neg) ∈ S := by
        cases rest with
        | nil => exact hFalsum
        | cons q qs => exact hSpine _ (by simp [disjSpine, d])
      have hPIn := hDisj p List.mem_cons_self
      have hmAnd : d ∈ S := hPIn _ (by simp [goalDisjunctNodes, d])
      have hmImp : p.1.imp p.2.neg.neg ∈ S := hPIn _ (by simp [goalDisjunctNodes])
      have hmNN : p.2.neg.neg ∈ S := hPIn _ (by simp [goalDisjunctNodes])
      have hmNeg : p.2.neg ∈ S := hPIn _ (by simp [goalDisjunctNodes])
      have hmCl : p.2 ∈ S := hPIn _ (by simp [goalDisjunctNodes])
      have hmB : p.1 ∈ S := hPIn _ (by simp [goalDisjunctNodes])
      have hImpNeg : pb0.HasImp (nodeOf p.2.neg) (nodeOf p.2) 0 := by
        have h := (hG _ hmNeg).2; dsimp only [FregeFormula.neg, GoldenNode] at h
        simp only [hmCl, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
      have hImpNN : pb0.HasImp (nodeOf p.2.neg.neg) (nodeOf p.2.neg) 0 := by
        have h := (hG _ hmNN).2; dsimp only [FregeFormula.neg, GoldenNode] at h
        have hmNeg' : p.2.imp .falsum ∈ S := hmNeg
        simp only [hmNeg', hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
      have hImpBNN : pb0.HasImp (nodeOf (p.1.imp p.2.neg.neg)) (nodeOf p.1) (nodeOf p.2.neg.neg) := by
        have h := (hG _ hmImp).2; dsimp only [GoldenNode] at h
        simp only [hmB, hmNN, and_self, ↓reduceIte] at h; exact h
      have hImpAnd : pb0.HasImp (nodeOf d) (nodeOf (p.1.imp p.2.neg.neg)) 0 := by
        have h := (hG _ hmAnd).2; dsimp only [d, fregeAnd, FregeFormula.neg, GoldenNode] at h
        have hmImp' : p.1.imp ((p.2.imp .falsum).imp .falsum) ∈ S := hmImp
        simp only [hmImp', hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
      have hImpDNeg : pb0.HasImp (nodeOf d.neg) (nodeOf d) 0 := by
        have h := (hG _ hSpDNeg).2; dsimp only [FregeFormula.neg, GoldenNode] at h
        simp only [hmAnd, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
      have hImpDisj : pb0.HasImp (nodeOf (fregeDisj (d :: rest.map fun q => fregeAnd q.1 q.2.neg)))
          (nodeOf d.neg) (nodeOf (fregeDisj (rest.map fun q => fregeAnd q.1 q.2.neg))) := by
        have h := (hG _ hSpCur).2; dsimp only [fregeDisj, fregeOr, GoldenNode] at h
        simp only [hSpDNeg, hSpRest, and_self, ↓reduceIte] at h; exact h
      obtain ⟨iCl, hCl⟩ := hClauses p List.mem_cons_self
      obtain ⟨p1, i1, e1, v1, n1, sc1, h1⟩ := pbDNIAt pb0 hv0
        (by simp only [List.length_cons] at hN; omega) (by simp only [List.length_cons] at hS; omega)
        hImpNeg hImpNN (hG _ hmCl).1 (hG _ hmNeg).1 (hG _ hmNN).1 hCl
      obtain ⟨p2, i2, e2, v2, n2, sc2, h2⟩ := pbWeakenAt p1 v1
        (by simp only [List.length_cons] at hN; omega) (by simp only [List.length_cons] at hS; omega)
        (hImpBNN.mono e1) ((hG _ hmNN).1.mono e1) ((hG _ hmImp).1.mono e1) h1
      obtain ⟨p3, i3, e3, v3, n3, sc3, h3⟩ := pbDNIAt p2 v2
        (by simp only [List.length_cons] at hN; omega) (by simp only [List.length_cons] at hS; omega)
        (hImpAnd.mono (e1.trans e2)) (hImpDNeg.mono (e1.trans e2))
        ((hG _ hmImp).1.mono (e1.trans e2)) ((hG _ hmAnd).1.mono (e1.trans e2))
        ((hG _ hSpDNeg).1.mono (e1.trans e2)) h2
      let e03 := e1.trans (e2.trans e3)
      obtain ⟨p4, i4, e4, v4, n4, sc4, h4⟩ := pbMP p3 v3
        (by simp only [List.length_cons] at hS; omega) (hImpDisj.mono e03) h3 (hGoal.mono e03)
      let e04 := e03.trans e4
      have hG4 : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y p4 nodeOf φ := fun φ hφ => by
        have h := hG φ hφ; refine ⟨h.1.mono e04, ?_⟩
        cases φ with
        | falsum => exact h.2
        | var _ => exact h.2
        | imp a b =>
            dsimp only [GoldenNode] at h ⊢
            by_cases hab : a ∈ S ∧ b ∈ S
            · simp only [hab, and_self, ↓reduceIte] at h ⊢; exact h.2.mono e04
            · simp only [hab, ↓reduceIte] at h ⊢; exact h.2
      obtain ⟨p5, idx, e5, v5, n5, sc5, hd5⟩ := ih
        (fun φ hφ => hSpine φ (by simp [disjSpine, d, hφ]))
        (fun q hq => hDisj q (List.mem_cons_of_mem p hq))
        p4 v4 hG4 (fun q hq => let ⟨k, hk⟩ := hClauses q (List.mem_cons_of_mem p hq); ⟨k, hk.mono e04⟩)
        h4 (by simp only [List.length_cons] at hN; omega) (by simp only [List.length_cons] at hS; omega)
      exact ⟨p5, idx, e04.trans e5, v5, by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega, hd5⟩

/-- Helper: `castAddWire W_R w` equals `w` on constants/gates and casts literal variables into `N0 + W_R`. -/
private theorem wireToFrege_castAddWire {N0 W_R M : Nat} (w : InterpWire N0) :
    wireToFrege M (castAddWire W_R w) =
      match w with
      | .const false => .falsum
      | .const true => fregeTop
      | .lit v true => .var ⟨v.val, by omega⟩
      | .lit v false => (FregeFormula.var ⟨v.val, by omega⟩).neg
      | .gate idx => if h : idx < M then .var ⟨N0 + W_R + idx, by omega⟩ else .falsum := by
  rcases w with (_ | _) | ⟨v, (_ | _)⟩ | idx <;> rfl

/-- Phase B4 helper: equivalence between `fwdWireNode` and `nodeOf (liftFormula E (wireToFrege M (castAddWire W_R w)))`
(`≤ 75` nodes, `≤ 55` steps). -/
private theorem pbEquivFwdWire {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E) → Nat)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (k : Nat) (hkM : k ≤ cGates.length) (_hks : 5 * k ≤ 4 * s)
    (hPrev : ∀ j (hj : j < k), pb0.Equiv (fwdGateOut s j) (nodeOf (.var ⟨(nA + nB + nZ) + R.outLen instSize + j, by omega⟩)))
    (negSlot : Nat) (hNegLt : negSlot < 4 * s + instSize)
    (w : InterpWire (nA + nB + nZ)) (hw : w.valid k = true)
    (hSub : ∀ ψ ∈ allSubforms (liftFormula E (wireToFrege cGates.length (castAddWire (R.outLen instSize) w))), ψ ∈ S)
    (hNegCh : ∀ v, w = .lit v false → pb0.fwdChild negSlot = (varNodeOf s activeX activeZ y v, 0))
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hN : pb0.pfNodes.length + 75 ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 55 ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + 75 ∧
      pb.steps.length ≤ pb0.steps.length + 55 ∧
      pb.Equiv (fwdWireNode s activeX activeZ y negSlot w)
        (nodeOf (liftFormula E (wireToFrege cGates.length (castAddWire (R.outLen instSize) w)))) := by
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  have hIBOf : ∀ g, g < DagLayout.yBase instSize s → pb0.InBounds g := fun g hg => by
    dsimp only [DagPB.InBounds, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
      DagLayout.uNegBase] at hg ⊢; omega
  rcases w with b | ⟨v, sg⟩ | idx
  · cases b
    · dsimp only [fwdWireNode, castAddWire, wireToFrege, liftFormula]; rw [h0Eq]
      obtain ⟨p1, e1, v1, n1, sc1, hEq⟩ := pbEquivRefl pb0 hv0 (by omega) (by omega)
        (hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega))
      exact ⟨p1, e1, v1, by omega, by omega, hEq⟩
    · dsimp only [fwdWireNode, castAddWire, wireToFrege, fregeTop, liftFormula]
      have hTopMem : (FregeFormula.falsum.imp .falsum : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)) ∈ S :=
        hSub _ (mem_allSubforms_self _)
      have hTopImp : pb0.HasImp (nodeOf (.imp .falsum .falsum)) 0 0 := by
        have h := (hG _ hTopMem).2; dsimp only [GoldenNode] at h
        simp only [hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h
      obtain ⟨p1, e1, v1, n1, sc1, hEq0⟩ := pbEquivRefl pb0 hv0 (by omega) (by omega)
        (hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega))
      obtain ⟨p2, e2, v2, n2, sc2, hEqT⟩ := pbEquivImp p1 v1 (by omega) (by omega)
        p1.hasImp_top (hTopImp.mono e1) ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono e1)
        ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono e1)
        ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono e1)
        ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono e1)
        ((hIBOf 1 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono e1)
        ((hG _ hTopMem).1.mono e1) hEq0 hEq0
      exact ⟨p2, e1.trans e2, v2, by omega, by omega, hEqT⟩
  · cases sg
    · -- `.lit v false`: `fwdBase s + negSlot` (`varNodeOf v → 0`) vs `nodeOf ((.var v).neg)`.
      dsimp only [fwdWireNode]
      have hNegMem : (FregeFormula.var ⟨v.val, by omega⟩ : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)).neg ∈ S :=
        hSub _ (mem_allSubforms_self _)
      have hVMem : (FregeFormula.var ⟨v.val, by omega⟩ : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)) ∈ S := by
        have h1 := mem_allSubforms_imp (mem_allSubforms_self (liftFormula E (wireToFrege cGates.length (castAddWire (R.outLen instSize) (.lit v false)))))
        exact hSub _ h1.1
      have hvEq : nodeOf (.var ⟨v.val, by omega⟩) = varNodeOf s activeX activeZ y v := by
        have h := (hG _ hVMem).2; dsimp only [GoldenNode] at h
        simp only [v.isLt, ↓reduceDIte] at h; exact h
      have hvLt : varNodeOf s activeX activeZ y v < DagLayout.fwdBase s :=
        varNodeOf_lt_fwdBase s activeX activeZ y v hXLen hZLen
          (fun hx => hXMem ⟨v.val, hx⟩ (by
            have hEq : (⟨v.val, by omega⟩ : Fin (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)) = ⟨v.val, by omega⟩ := rfl
            exact hEq ▸ hVMem))
          (fun hz => hZMem ⟨v.val - (nA + nB), by omega⟩ (by
            have hEq : (⟨nA + nB + (v.val - (nA + nB)), by omega⟩ : Fin (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)) =
                ⟨v.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hEq]; exact hVMem))
      have hImpF : pb0.HasImp (DagLayout.fwdBase s + negSlot) (varNodeOf s activeX activeZ y v) 0 :=
        pb0.hasImp_fwd negSlot (varNodeOf s activeX activeZ y v) 0 (by omega) (hNegCh v rfl) (by omega)
          (by dsimp only [DagLayout.fwdBase]; omega)
      have hImpG : pb0.HasImp (nodeOf (FregeFormula.var ⟨v.val, by omega⟩).neg) (varNodeOf s activeX activeZ y v) 0 := by
        have h := (hG _ hNegMem).2; dsimp only [FregeFormula.neg, GoldenNode] at h
        simp only [hVMem, hFalsum, and_self, ↓reduceIte] at h; rw [← hvEq, ← h0Eq]; exact h
      obtain ⟨p1, e1, v1, n1, sc1, hEqV⟩ := pbEquivRefl pb0 hv0 (by omega) (by omega)
        (hIBOf (varNodeOf s activeX activeZ y v) (by dsimp only [DagLayout.yBase]; omega))
      obtain ⟨p2, e2, v2, n2, sc2, hEq0⟩ := pbEquivRefl p1 v1 (by omega) (by omega)
        ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono e1)
      obtain ⟨p3, e3, v3, n3, sc3, hEqN⟩ := pbEquivImp p2 v2 (by omega) (by omega)
        (hImpF.mono (e1.trans e2)) (hImpG.mono (e1.trans e2))
        ((hIBOf (varNodeOf s activeX activeZ y v) (by dsimp only [DagLayout.yBase]; omega)).mono (e1.trans e2))
        ((hIBOf (varNodeOf s activeX activeZ y v) (by dsimp only [DagLayout.yBase]; omega)).mono (e1.trans e2))
        ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono (e1.trans e2))
        ((hIBOf 0 (by dsimp only [DagLayout.yBase, DagLayout.fwdBase]; omega)).mono (e1.trans e2))
        ((hIBOf (DagLayout.fwdBase s + negSlot) (by dsimp only [DagLayout.yBase]; omega)).mono (e1.trans e2))
        ((hG _ hNegMem).1.mono (e1.trans e2)) (hEqV.mono e2) hEq0
      exact ⟨p3, e1.trans (e2.trans e3), v3, by omega, by omega, hEqN⟩
    · -- `.lit v true`: both are `varNodeOf s activeX activeZ y v`.
      dsimp only [fwdWireNode, castAddWire, wireToFrege, liftFormula, Fin.castAdd, Fin.castLE]
      have hVMem : (FregeFormula.var ⟨v.val, by omega⟩ : FregeFormula (((nA + nB + nZ) + R.outLen instSize + cGates.length) + E)) ∈ S := by
        simpa [castAddWire, wireToFrege, liftFormula, Fin.castAdd, Fin.castLE] using hSub _ (mem_allSubforms_self _)
      have hvEq : nodeOf (.var ⟨v.val, by omega⟩) = varNodeOf s activeX activeZ y v := by
        have h := (hG _ hVMem).2; dsimp only [GoldenNode] at h
        simp only [v.isLt, ↓reduceDIte] at h; exact h
      rw [hvEq]
      obtain ⟨p1, e1, v1, n1, sc1, hEq⟩ := pbEquivRefl pb0 hv0 (by omega) (by omega) (hvEq ▸ (hG _ hVMem).1)
      exact ⟨p1, e1, v1, by omega, by omega, hEq⟩
  · -- `.gate idx`: `idx < k`.
    have hidx : idx < k := of_decide_eq_true hw
    have hidxM : idx < cGates.length := Nat.lt_of_lt_of_le hidx hkM
    dsimp only [fwdWireNode, castAddWire, wireToFrege]
    simp only [hidxM, ↓reduceDIte, liftFormula]
    exact ⟨pb0, DagPB.Ext.refl pb0, hv0, by omega, by omega, hPrev idx hidx⟩

private theorem efTFNPCombined_gates_len_ge {N0 instSize K : Nat} (R : CircuitTFNP)
    (fwd : MultiCircuit N0 instSize) (bwd : MultiCircuit (N0 + R.outLen instSize) K) :
    fwd.gates.length + (instSize + R.outLen instSize) + (R.verifier instSize).gates.length ≤
      (efTFNPCombined R instSize fwd bwd).gates.length := by
  simp only [efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit, substMultiCircuit,
    castAddMulti, List.length_append, List.length_map, List.length_finRange]; omega

/-- Exact gate decomposition of `efTFNPCombined R instSize fwd bwd`. -/
private theorem efTFNPCombined_gates_spec {N0 instSize K : Nat} (R : CircuitTFNP)
    (fwd : MultiCircuit N0 instSize) (bwd : MultiCircuit (N0 + R.outLen instSize) K) :
    let W_R := R.outLen instSize
    let C := efTFNPCombined R instSize fwd bwd
    let inWires : Fin (instSize + W_R) → InterpWire (N0 + W_R) := fun v =>
      if h : v.val < instSize then castAddWire W_R (fwd.outputs[v.val]'(by rw [fwd.outputs_len]; exact h))
      else .lit ⟨N0 + (v.val - instSize), by omega⟩ true
    fwd.gates.length + (instSize + W_R) + (R.verifier instSize).gates.length ≤ C.gates.length ∧
    (∀ k (hk : k < fwd.gates.length), C.gates[k]'(Nat.lt_of_lt_of_le hk (Nat.le_trans (by omega) (efTFNPCombined_gates_len_ge R fwd bwd))) = castAddGate W_R fwd.gates[k]) ∧
    (∀ i (hi : i < instSize + W_R), C.gates[fwd.gates.length + i]'(Nat.lt_of_lt_of_le (by omega) (efTFNPCombined_gates_len_ge R fwd bwd)) = .not (inWires ⟨i, hi⟩)) ∧
    (∀ q (hq : q < (R.verifier instSize).gates.length),
      C.gates[fwd.gates.length + (instSize + W_R) + q]'(Nat.lt_of_lt_of_le (by omega) (efTFNPCombined_gates_len_ge R fwd bwd)) =
        substGate fwd.gates.length inWires (R.verifier instSize).gates[q]) ∧
    C.outputs.getD 0 (.const false) = substWire fwd.gates.length inWires (R.verifier instSize).output := by
  intro W_R C inWires
  have hfLen : (castAddMulti (R.outLen instSize) fwd).gates.length = fwd.gates.length := by simp [castAddMulti]
  have hInAt : ∀ v : Fin (instSize + W_R),
      (if h : v.val < instSize then (castAddMulti (R.outLen instSize) fwd).outputs.get
          ⟨v.val, by rw [(castAddMulti (R.outLen instSize) fwd).outputs_len]; exact h⟩
      else InterpWire.lit ⟨N0 + (v.val - instSize), by omega⟩ true) = inWires v := fun v => by
    dsimp only [inWires, W_R]
    split_ifs with h
    · rw [List.get_eq_getElem]; simp [castAddMulti]
    · rfl
  have hInEq : (fun v : Fin (instSize + W_R) =>
      if h : v.val < instSize then (castAddMulti (R.outLen instSize) fwd).outputs.get
          ⟨v.val, by rw [(castAddMulti (R.outLen instSize) fwd).outputs_len]; exact h⟩
      else InterpWire.lit ⟨N0 + (v.val - instSize), by omega⟩ true) = inWires := funext hInAt
  set fG := (castAddMulti W_R fwd).gates
  set nG := (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i))
  set rG := (R.verifier instSize).gates.map (substGate fG.length inWires)
  set bG := bwd.gates.map (shiftGateGate (fG ++ nG ++ rG).length)
  set allG := fG ++ nG ++ rG ++ bG
  have hCGatesEq : C.gates = allG := by
    dsimp only [C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit, substMultiCircuit,
      allG, fG, nG, rG, bG]
    have hMapN : (List.finRange (instSize + R.outLen instSize)).map (fun i =>
        InterpGate.not (if h : i.val < instSize then (castAddMulti (R.outLen instSize) fwd).outputs.get
            ⟨i.val, by rw [(castAddMulti (R.outLen instSize) fwd).outputs_len]; exact h⟩
          else InterpWire.lit ⟨N0 + (i.val - instSize), by omega⟩ true)) =
        (List.finRange (instSize + W_R)).map (fun i => InterpGate.not (inWires i)) :=
      List.map_congr_left fun i _ => congrArg InterpGate.not (hInAt i)
    rw [hInEq, hMapN]
  have hfLen' : fG.length = fwd.gates.length := hfLen
  have hnLen : nG.length = instSize + W_R := by simp [nG]
  have hrLen : rG.length = (R.verifier instSize).gates.length := by simp [rG]
  have hGetEq : ∀ (idx : Nat) (h1 : idx < C.gates.length) (h2 : idx < allG.length), C.gates[idx]'h1 = allG[idx]'h2 := by
    intro idx
    have haux : ∀ (l1 l2 : List (InterpGate (N0 + W_R))) (_ : l1 = l2) (h1 : idx < l1.length) (h2 : idx < l2.length),
        l1[idx]'h1 = l2[idx]'h2 := by rintro _ _ rfl _ _; rfl
    exact haux C.gates allG hCGatesEq
  refine ⟨efTFNPCombined_gates_len_ge R fwd bwd, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hlt : k < allG.length := by rw [← hCGatesEq]; exact Nat.lt_of_lt_of_le hk (Nat.le_trans (by omega) (efTFNPCombined_gates_len_ge R fwd bwd))
    rw [hGetEq k _ hlt]
    dsimp only [allG]
    rw [List.getElem_append_left (by simp only [List.length_append, hfLen', hnLen, hrLen]; omega),
      List.getElem_append_left (by simp only [List.length_append, hfLen', hnLen]; omega),
      List.getElem_append_left (by rw [hfLen']; exact hk)]
    simp [fG, castAddMulti]
  · intro i hi
    have hlt : fwd.gates.length + i < allG.length := by rw [← hCGatesEq]; exact Nat.lt_of_lt_of_le (by omega) (efTFNPCombined_gates_len_ge R fwd bwd)
    rw [hGetEq (fwd.gates.length + i) _ hlt]
    dsimp only [allG]
    rw [List.getElem_append_left (by simp only [List.length_append, hfLen', hnLen, hrLen]; omega),
      List.getElem_append_left (by simp only [List.length_append, hfLen', hnLen]; omega),
      List.getElem_append_right (by rw [hfLen']; omega)]
    simp only [nG, List.getElem_map, List.getElem_finRange, hfLen', Nat.add_sub_cancel_left]
    rfl
  · intro q hq
    have hlt : fwd.gates.length + (instSize + W_R) + q < allG.length := by rw [← hCGatesEq]; exact Nat.lt_of_lt_of_le (by omega) (efTFNPCombined_gates_len_ge R fwd bwd)
    rw [hGetEq (fwd.gates.length + (instSize + W_R) + q) _ hlt]
    dsimp only [allG]
    rw [List.getElem_append_left (by simp only [List.length_append, hfLen', hnLen, hrLen]; omega),
      List.getElem_append_right (by simp only [List.length_append, hfLen', hnLen]; omega)]
    simp only [rG, List.length_append, hfLen', hnLen,
      show fwd.gates.length + (instSize + W_R) + q - (fwd.gates.length + (instSize + W_R)) = q by omega,
      List.getElem_map]
  · dsimp only [C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp), List.getElem?_cons_zero,
      Option.getD_some, List.get_eq_getElem]
    change substWire (castAddMulti (R.outLen instSize) fwd).gates.length
      (fun v : Fin (instSize + R.outLen instSize) =>
        if h : v.val < instSize then (castAddMulti (R.outLen instSize) fwd).outputs.get
            ⟨v.val, by rw [(castAddMulti (R.outLen instSize) fwd).outputs_len]; exact h⟩
        else InterpWire.lit ⟨N0 + (v.val - instSize), by omega⟩ true)
      (R.verifier instSize).output = _
    rw [hfLen, hInEq]

/-- Transitivity of `allSubforms` membership. -/
private theorem allSubforms_trans {N : Nat} {χ₁ χ₂ χ₃ : FregeFormula N}
    (h1 : χ₂ ∈ allSubforms χ₁) (h2 : χ₃ ∈ allSubforms χ₂) : χ₃ ∈ allSubforms χ₁ := by
  induction χ₁ with
  | var _ => simp [allSubforms] at h1; subst h1; exact h2
  | falsum => simp [allSubforms] at h1; subst h1; exact h2
  | imp a b iha ihb =>
      simp only [allSubforms, List.mem_cons] at h1
      rcases h1 with rfl | hmem
      · exact h2
      · simp only [allSubforms, List.mem_cons]
        rcases List.mem_append.mp hmem with ha | hb
        · exact Or.inr (List.mem_append_left _ (iha ha))
        · exact Or.inr (List.mem_append_right _ (ihb hb))

/-- `GoldenNode` is monotone under `DagPB.Ext`. -/
private theorem goldenNode_mono {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    {gates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize))}
    {S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E))}
    {extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E))}
    {activeX : List (Fin nA)} {activeZ : List (Fin nZ)} {y : Assignment nB}
    {pb0 pb1 : DagPB R instSize s}
    {nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E) → Nat}
    (he : pb0.Ext pb1)
    (hG : ∀ φ ∈ S, GoldenNode S gates extDefs activeX activeZ y pb0 nodeOf φ) :
    ∀ φ ∈ S, GoldenNode S gates extDefs activeX activeZ y pb1 nodeOf φ := fun φ hφ => by
  have h := hG φ hφ; refine ⟨h.1.mono he, ?_⟩
  cases φ with
  | falsum => exact h.2
  | var _ => exact h.2
  | imp a b =>
      dsimp only [GoldenNode] at h ⊢
      by_cases hab : a ∈ S ∧ b ∈ S
      · simp only [hab, and_self, ↓reduceIte] at h ⊢; exact h.2.mono he
      · simp only [hab, ↓reduceIte] at h ⊢; exact h.2

/-- Every subformula of `liftFormula E (gateToFrege gates.length gates[idx])` lies in `S`. -/
private theorem phaseB4_gateInS {N E : Nat} (gates : List (InterpGate N))
    (S : List (FregeFormula ((N + gates.length) + E)))
    (hGateSub : ∀ φ ∈ gateEquivHyps gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S) :
    ∀ (idx : Nat) (hidx : idx < gates.length),
      ∀ ψ ∈ allSubforms (liftFormula E (gateToFrege gates.length gates[idx])), ψ ∈ S := fun idx hidx ψ hψ => by
  have hMem : fregeIff (.var ⟨N + idx, by omega⟩) (gateToFrege gates.length gates[idx]) ∈ gateEquivHyps gates :=
    List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
  have hIn := hGateSub _ hMem
  have hS1 := mem_allSubforms_imp (mem_allSubforms_self
    (liftFormula E (fregeIff (.var ⟨N + idx, by omega⟩) (gateToFrege gates.length gates[idx]))))
  have hS2 := mem_allSubforms_imp hS1.1
  have hS4 := mem_allSubforms_imp hS2.1
  exact hIn ψ (allSubforms_trans hS4.2 hψ)

/-- Under `GoldenNode`, each gate variable `N0 + W_R + idx` has the same `nodeOf` as its gate RHS. -/
private theorem phaseB4_varEqGate {nA nB nZ instSize E : Nat} {R : CircuitTFNP} {s : Nat}
    (gates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (pb : DagPB R instSize s)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E) → Nat)
    (hGateSub : ∀ φ ∈ gateEquivHyps gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (hG : ∀ φ ∈ S, GoldenNode S gates extDefs activeX activeZ y pb nodeOf φ) :
    ∀ (idx : Nat) (hidx : idx < gates.length),
      nodeOf (.var ⟨(nA + nB + nZ) + R.outLen instSize + idx, by omega⟩) =
        nodeOf (liftFormula E (gateToFrege gates.length gates[idx])) := fun idx hidx => by
  have hMem : fregeIff (.var ⟨(nA + nB + nZ) + R.outLen instSize + idx, by omega⟩)
      (gateToFrege gates.length gates[idx]) ∈ gateEquivHyps gates :=
    List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
  have hIn := hGateSub _ hMem
  have hS1 := mem_allSubforms_imp (mem_allSubforms_self
    (liftFormula E (fregeIff (.var ⟨(nA + nB + nZ) + R.outLen instSize + idx, by omega⟩)
      (gateToFrege gates.length gates[idx]))))
  have hS2 := mem_allSubforms_imp hS1.1
  have hS4 := mem_allSubforms_imp hS2.1
  have hVMem : (FregeFormula.var ⟨(nA + nB + nZ) + R.outLen instSize + idx, by omega⟩ :
      FregeFormula (((nA + nB + nZ) + R.outLen instSize + gates.length) + E)) ∈ S := hIn _ hS4.1
  have h := (hG _ hVMem).2; dsimp only [GoldenNode] at h
  have h1 : ¬ ((nA + nB + nZ) + R.outLen instSize + idx < nA + nB + nZ) := by omega
  have h2 : ¬ ((nA + nB + nZ) + R.outLen instSize + idx < (nA + nB + nZ) + R.outLen instSize) := by omega
  have h3 : (nA + nB + nZ) + R.outLen instSize + idx <
      (nA + nB + nZ) + R.outLen instSize + gates.length := by omega
  simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at h
  rw [h]; congr 2; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]

/-- Phase B4 Step 1: prove `fwdGateOut s k` equivalences for all `k < fwd.gates.length`. -/
private theorem phaseB4_step1_fwd {nA nB nZ instSize K E : Nat} {R : CircuitTFNP} {s : Nat}
    (fwd : MultiCircuit (nA + nB + nZ) instSize) (hfwd : fwd.WellFormed)
    (bwd : MultiCircuit ((nA + nB + nZ) + R.outLen instSize) K)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (h5Fwd : 5 * fwd.gates.length ≤ 4 * s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hGateSub : ∀ φ ∈ gateEquivHyps (efTFNPCombined R instSize fwd bwd).gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E) → Nat)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hFwdCh : pb0.fwdChild = fwdChildAt fwd s activeX activeZ y)
    (hG : ∀ φ ∈ S, GoldenNode S (efTFNPCombined R instSize fwd bwd).gates extDefs activeX activeZ y pb0 nodeOf φ)
    (hN : pb0.pfNodes.length + 380 * fwd.gates.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + 280 * fwd.gates.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb1, pb0.Ext pb1 ∧ pb1.Valid ∧
      pb1.pfNodes.length ≤ pb0.pfNodes.length + 380 * fwd.gates.length ∧
      pb1.steps.length ≤ pb0.steps.length + 280 * fwd.gates.length ∧
      ∀ k (hk : k < fwd.gates.length), pb1.Equiv (fwdGateOut s k)
        (nodeOf (.var ⟨(nA + nB + nZ) + R.outLen instSize + k,
          Nat.lt_of_lt_of_le (by have := efTFNPCombined_gates_len_ge R fwd bwd; omega) (Nat.le_add_right _ _)⟩)) := by
  let N0 := nA + nB + nZ
  let W_R := R.outLen instSize
  let C := efTFNPCombined R instSize fwd bwd
  let M := C.gates.length
  let V_R := (R.verifier instSize).gates.length
  obtain ⟨hCLenGe, hCGFwd, _, _, _⟩ := efTFNPCombined_gates_spec R fwd bwd
  have hCLenGe' : fwd.gates.length + (instSize + W_R) + V_R ≤ M := hCLenGe
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  have hIBBase : ∀ (p : DagPB R instSize s) (g : Nat), g < DagLayout.pfBase R instSize s → p.InBounds g := fun p g hg => by
    dsimp only [DagPB.InBounds]; omega
  have hSubTrans := @allSubforms_trans ((N0 + W_R + M) + E)
  have hGateInS := phaseB4_gateInS C.gates S hGateSub
  have hVarEqGate := phaseB4_varEqGate C.gates S extDefs activeX activeZ y pb0 nodeOf hGateSub hG
  have hGExt : ∀ {p : DagPB R instSize s}, pb0.Ext p → ∀ φ ∈ S,
      GoldenNode S C.gates extDefs activeX activeZ y p nodeOf φ := fun he => goldenNode_mono he hG
  have hFWLtGen : ∀ (lim negSlot : Nat) (w : InterpWire N0), w.valid fwd.gates.length = true →
      (∀ idx, w = .gate idx → 5 * idx + 4 < lim) → negSlot < lim →
      (∀ ψ ∈ allSubforms (liftFormula E (wireToFrege M (castAddWire W_R w))), ψ ∈ S) →
      fwdWireNode s activeX activeZ y negSlot w < DagLayout.fwdBase s + lim := fun lim negSlot w _ hgi hns hWSub => by
    rcases w with (_ | _) | ⟨v, (_ | _)⟩ | idx
    · dsimp only [fwdWireNode, DagLayout.fwdBase]; omega
    · dsimp only [fwdWireNode, DagLayout.fwdBase]; omega
    · dsimp only [fwdWireNode]; omega
    · dsimp only [fwdWireNode]
      have hVMem : (FregeFormula.var ⟨v.val, by omega⟩ : FregeFormula ((N0 + W_R + M) + E)) ∈ S := by
        simpa [castAddWire, wireToFrege, liftFormula, Fin.castAdd, Fin.castLE] using hWSub _ (mem_allSubforms_self _)
      have hlt := varNodeOf_lt_fwdBase s activeX activeZ y v hXLen hZLen
        (fun hx => hXMem ⟨v.val, hx⟩ hVMem)
        (fun hz => hZMem ⟨v.val - (nA + nB), by omega⟩ (by
          have hEq : (⟨nA + nB + (v.val - (nA + nB)), by omega⟩ : Fin ((N0 + W_R + M) + E)) = ⟨v.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hEq]; exact hVMem))
      omega
    · have := hgi idx rfl; dsimp only [fwdWireNode, fwdGateOut]; omega
  -- Step 1: Forward circuit gates `k < fwd.gates.length`.
  have hFwdPhase : ∀ (bound : Nat) (hb : bound ≤ fwd.gates.length),
      ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
        pb.pfNodes.length ≤ pb0.pfNodes.length + 380 * bound ∧
        pb.steps.length ≤ pb0.steps.length + 280 * bound ∧
        ∀ k (hk : k < bound), pb.Equiv (fwdGateOut s k) (nodeOf (.var ⟨N0 + W_R + k, by omega⟩)) := by
    intro bound; induction bound with
    | zero => intro _; exact ⟨pb0, DagPB.Ext.refl pb0, hv0, by omega, by omega, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk
        obtain ⟨p0, e0, v0, n0, sc0, hPrev⟩ := ih (Nat.le_of_lt hk)
        have hG0 := hGExt e0
        have hkM : k < M := by omega
        have hCGk := hCGFwd k hk
        have hSubK := hGateInS k hkM
        rw [hCGk] at hSubK
        have hVeq := hVarEqGate k hkM
        rw [hCGk] at hVeq
        have hgkVal := hfwd.2 k hk
        have hFCh : ∀ wIdx, p0.fwdChild wIdx = fwdChildAt fwd s activeX activeZ y wIdx := fun wIdx => by
          rw [e0.2.1, hFwdCh]
        have hDiv5 : ∀ sub, sub < 5 → (5 * k + sub) / 5 = k ∧ (5 * k + sub) % 5 = sub := fun sub hsub => by
          constructor
          · rw [Nat.mul_add_div (by decide : 0 < 5), Nat.div_eq_of_lt hsub, Nat.add_zero]
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
        have hFwdAt : ∀ sub (hsub : sub < 5),
            fwdChildAt fwd s activeX activeZ y (5 * k + sub) =
              match fwd.gates[k] with
              | .not u =>
                  if sub = 0 then match u with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
                  else if sub = 4 then (fwdWireNode s activeX activeZ y (5 * k) u, 0)
                  else (0, 0)
              | .and l r =>
                  if sub = 0 then match l with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
                  else if sub = 1 then match r with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
                  else if sub = 2 then (fwdWireNode s activeX activeZ y (5 * k + 1) r, 0)
                  else if sub = 3 then (fwdWireNode s activeX activeZ y (5 * k) l, DagLayout.fwdBase s + (5 * k + 2))
                  else (DagLayout.fwdBase s + (5 * k + 3), 0)
              | .or l r =>
                  if sub = 0 then match l with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
                  else if sub = 1 then match r with | .lit v false => (varNodeOf s activeX activeZ y v, 0) | _ => (0, 0)
                  else if sub = 2 then (fwdWireNode s activeX activeZ y (5 * k) l, 0)
                  else if sub = 4 then (DagLayout.fwdBase s + (5 * k + 2), fwdWireNode s activeX activeZ y (5 * k + 1) r)
                  else (0, 0) := fun sub hsub => by
          dsimp only [fwdChildAt]
          have hlt4s : 5 * k + sub < 4 * s := by omega
          simp only [hlt4s, ↓reduceIte]
          have hd : (5 * k + sub) / 5 = k := (hDiv5 sub hsub).1
          have hm : (5 * k + sub) % 5 = sub := (hDiv5 sub hsub).2
          revert hd hm
          generalize (5 * k + sub) / 5 = k'
          generalize (5 * k + sub) % 5 = sub'
          rintro rfl rfl
          have hkLt : k' < fwd.gates.length := hk
          simp only [hkLt, ↓reduceDIte]; rfl
        have hStepEq : ∃ p1, p0.Ext p1 ∧ p1.Valid ∧
            p1.pfNodes.length ≤ p0.pfNodes.length + 380 ∧ p1.steps.length ≤ p0.steps.length + 280 ∧
            p1.Equiv (fwdGateOut s k) (nodeOf (.var ⟨N0 + W_R + k, by omega⟩)) := by
          have hkMulN : 380 * k + 380 ≤ 380 * fwd.gates.length := by
            have := Nat.mul_le_mul_left 380 hk; rw [Nat.mul_succ] at this; exact this
          have hkMulS : 280 * k + 280 ≤ 280 * fwd.gates.length := by
            have := Nat.mul_le_mul_left 280 hk; rw [Nat.mul_succ] at this; exact this
          rw [hVeq]
          cases hg : fwd.gates[k] with
          | not u =>
              rw [hg] at hgkVal hSubK
              dsimp only [castAddGate, gateToFrege, FregeFormula.neg, liftFormula] at hSubK ⊢
              set uF := liftFormula E (wireToFrege M (castAddWire W_R u))
              have hS1 := mem_allSubforms_imp (mem_allSubforms_self (uF.imp .falsum))
              have hUSub : ∀ ψ ∈ allSubforms uF, ψ ∈ S := fun ψ hψ => hSubK ψ (hSubTrans hS1.1 hψ)
              have huMem : uF ∈ S := hSubK _ hS1.1
              have hAllMem : uF.imp .falsum ∈ S := hSubK _ (mem_allSubforms_self _)
              have hNegCh : ∀ v, u = .lit v false → p0.fwdChild (5 * k) = (varNodeOf s activeX activeZ y v, 0) := fun v hv => by
                rw [hFCh, ← Nat.add_zero (5 * k), hFwdAt 0 (by decide), hg, hv]; rfl
              obtain ⟨p1, e1, v1, n1, sc1, hEqU⟩ := pbEquivFwdWire C.gates extDefs S hFalsum activeX activeZ y hXLen hZLen
                nodeOf p0 v0 hG0 k (by omega) (by omega) hPrev (5 * k) (by omega) u hgkVal hUSub hNegCh hXMem hZMem
                (by omega) (by omega)
              obtain ⟨p2, e2, v2, n2, sc2, hEq0⟩ := pbEquivRefl p1 v1 (by omega) (by omega)
                (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
              have hCh4 : p2.fwdChild (5 * k + 4) = (fwdWireNode s activeX activeZ y (5 * k) u, 0) := by
                rw [e2.2.1, e1.2.1, hFCh, hFwdAt 4 (by decide), hg]; rfl
              have huLt : fwdWireNode s activeX activeZ y (5 * k) u < DagLayout.fwdBase s + (5 * k + 4) :=
                hFWLtGen (5 * k + 4) (5 * k) u (InterpWire.valid_mono (by omega) hgkVal)
                  (fun idx hidx => by rw [hidx] at hgkVal; have := of_decide_eq_true hgkVal; omega) (by omega) hUSub
              have hImpF : p2.HasImp (fwdGateOut s k) (fwdWireNode s activeX activeZ y (5 * k) u) 0 :=
                p2.hasImp_fwd (5 * k + 4) _ 0 (by omega) hCh4 huLt (by dsimp only [DagLayout.fwdBase]; omega)
              have hImpG : p2.HasImp (nodeOf (uF.imp .falsum)) (nodeOf uF) 0 := by
                have h := (hG0 _ hAllMem).2; dsimp only [GoldenNode] at h
                simp only [huMem, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact (h.mono e1).mono e2
              obtain ⟨p3, e3, v3, n3, sc3, hEqOut⟩ := pbEquivImp p2 v2 (by omega) (by omega) hImpF hImpG
                (hIBBase p2 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ huMem).1.mono (e1.trans e2))
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p2 _ (by dsimp only [fwdGateOut, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hAllMem).1.mono (e1.trans e2)) (hEqU.mono e2) hEq0
              exact ⟨p3, e1.trans (e2.trans e3), v3, by omega, by omega, hEqOut⟩
          | and lw rw_ =>
              rw [hg] at hgkVal hSubK
              simp only [InterpGate.valid, Bool.and_eq_true] at hgkVal
              dsimp only [castAddGate, gateToFrege, fregeAnd, FregeFormula.neg, liftFormula] at hSubK ⊢
              set lF := liftFormula E (wireToFrege M (castAddWire W_R lw))
              set rF := liftFormula E (wireToFrege M (castAddWire W_R rw_))
              have hS1 := mem_allSubforms_imp (mem_allSubforms_self ((lF.imp (rF.imp .falsum)).imp .falsum))
              have hS2 := mem_allSubforms_imp hS1.1
              have hS3 := mem_allSubforms_imp hS2.2
              have hLSub : ∀ ψ ∈ allSubforms lF, ψ ∈ S := fun ψ hψ => hSubK ψ (hSubTrans hS2.1 hψ)
              have hRSub : ∀ ψ ∈ allSubforms rF, ψ ∈ S := fun ψ hψ => hSubK ψ (hSubTrans hS3.1 hψ)
              have hmL : lF ∈ S := hSubK _ hS2.1
              have hmR : rF ∈ S := hSubK _ hS3.1
              have hmNR : rF.imp .falsum ∈ S := hSubK _ hS2.2
              have hmLR : lF.imp (rF.imp .falsum) ∈ S := hSubK _ hS1.1
              have hmAll : (lF.imp (rF.imp .falsum)).imp .falsum ∈ S := hSubK _ (mem_allSubforms_self _)
              have hNegL : ∀ v, lw = .lit v false → p0.fwdChild (5 * k) = (varNodeOf s activeX activeZ y v, 0) := fun v hv => by
                rw [hFCh, ← Nat.add_zero (5 * k), hFwdAt 0 (by decide), hg, hv]; rfl
              obtain ⟨p1, e1, v1, n1, sc1, hEqL⟩ := pbEquivFwdWire C.gates extDefs S hFalsum activeX activeZ y hXLen hZLen
                nodeOf p0 v0 hG0 k (by omega) (by omega) hPrev (5 * k) (by omega) lw hgkVal.1 hLSub hNegL hXMem hZMem
                (by omega) (by omega)
              have hNegR : ∀ v, rw_ = .lit v false → p1.fwdChild (5 * k + 1) = (varNodeOf s activeX activeZ y v, 0) := fun v hv => by
                rw [e1.2.1, hFCh, hFwdAt 1 (by decide), hg, hv]; rfl
              obtain ⟨p2, e2, v2, n2, sc2, hEqR⟩ := pbEquivFwdWire C.gates extDefs S hFalsum activeX activeZ y hXLen hZLen
                nodeOf p1 v1 (hGExt (e0.trans e1)) k (by omega) (by omega) (fun j hj => (hPrev j hj).mono e1)
                (5 * k + 1) (by omega) rw_ hgkVal.2 hRSub hNegR hXMem hZMem (by omega) (by omega)
              obtain ⟨p3, e3, v3, n3, sc3, hEq0⟩ := pbEquivRefl p2 v2 (by omega) (by omega)
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
              let e03 := e1.trans (e2.trans e3)
              have hCh2 : p3.fwdChild (5 * k + 2) = (fwdWireNode s activeX activeZ y (5 * k + 1) rw_, 0) := by
                rw [e03.2.1, hFCh, hFwdAt 2 (by decide), hg]; rfl
              have hCh3 : p3.fwdChild (5 * k + 3) = (fwdWireNode s activeX activeZ y (5 * k) lw, DagLayout.fwdBase s + (5 * k + 2)) := by
                rw [e03.2.1, hFCh, hFwdAt 3 (by decide), hg]; rfl
              have hCh4 : p3.fwdChild (5 * k + 4) = (DagLayout.fwdBase s + (5 * k + 3), 0) := by
                rw [e03.2.1, hFCh, hFwdAt 4 (by decide), hg]; rfl
              have hrLt : fwdWireNode s activeX activeZ y (5 * k + 1) rw_ < DagLayout.fwdBase s + (5 * k + 2) :=
                hFWLtGen (5 * k + 2) (5 * k + 1) rw_ (InterpWire.valid_mono (by omega) hgkVal.2)
                  (fun idx hidx => by rw [hidx] at hgkVal; have := of_decide_eq_true hgkVal.2; omega) (by omega) hRSub
              have hlLt : fwdWireNode s activeX activeZ y (5 * k) lw < DagLayout.fwdBase s + (5 * k + 3) :=
                hFWLtGen (5 * k + 3) (5 * k) lw (InterpWire.valid_mono (by omega) hgkVal.1)
                  (fun idx hidx => by rw [hidx] at hgkVal; have := of_decide_eq_true hgkVal.1; omega) (by omega) hLSub
              have hF2 : p3.HasImp (DagLayout.fwdBase s + (5 * k + 2)) (fwdWireNode s activeX activeZ y (5 * k + 1) rw_) 0 :=
                p3.hasImp_fwd (5 * k + 2) _ 0 (by omega) hCh2 hrLt (by dsimp only [DagLayout.fwdBase]; omega)
              have hF3 : p3.HasImp (DagLayout.fwdBase s + (5 * k + 3)) (fwdWireNode s activeX activeZ y (5 * k) lw) (DagLayout.fwdBase s + (5 * k + 2)) :=
                p3.hasImp_fwd (5 * k + 3) _ _ (by omega) hCh3 hlLt (by omega)
              have hF4 : p3.HasImp (fwdGateOut s k) (DagLayout.fwdBase s + (5 * k + 3)) 0 :=
                p3.hasImp_fwd (5 * k + 4) _ 0 (by omega) hCh4 (by omega) (by dsimp only [DagLayout.fwdBase]; omega)
              have hGNR : p3.HasImp (nodeOf (rF.imp .falsum)) (nodeOf rF) 0 := by
                have h := (hG0 _ hmNR).2; dsimp only [GoldenNode] at h
                simp only [hmR, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h.mono e03
              have hGLR : p3.HasImp (nodeOf (lF.imp (rF.imp .falsum))) (nodeOf lF) (nodeOf (rF.imp .falsum)) := by
                have h := (hG0 _ hmLR).2; dsimp only [GoldenNode] at h
                simp only [hmL, hmNR, and_self, ↓reduceIte] at h; exact h.mono e03
              have hGAll : p3.HasImp (nodeOf ((lF.imp (rF.imp .falsum)).imp .falsum)) (nodeOf (lF.imp (rF.imp .falsum))) 0 := by
                have h := (hG0 _ hmAll).2; dsimp only [GoldenNode] at h
                simp only [hmLR, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h.mono e03
              obtain ⟨p4, e4, v4, n4, sc4, hEqNR⟩ := pbEquivImp p3 v3 (by omega) (by omega) hF2 hGNR
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmR).1.mono e03)
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmNR).1.mono e03) (hEqR.mono e3) hEq0
              obtain ⟨p5, e5, v5, n5, sc5, hEqLR⟩ := pbEquivImp p4 v4 (by omega) (by omega) (hF3.mono e4) (hGLR.mono e4)
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmL).1.mono (e03.trans e4))
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmNR).1.mono (e03.trans e4))
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmLR).1.mono (e03.trans e4)) (hEqL.mono (e2.trans (e3.trans e4))) hEqNR
              obtain ⟨p6, e6, v6, n6, sc6, hEqOut⟩ := pbEquivImp p5 v5 (by omega) (by omega)
                ((hF4.mono e4).mono e5) ((hGAll.mono e4).mono e5)
                (hIBBase p5 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmLR).1.mono (e03.trans (e4.trans e5)))
                (hIBBase p5 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p5 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p5 _ (by dsimp only [fwdGateOut, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmAll).1.mono (e03.trans (e4.trans e5))) hEqLR ((hEq0.mono e4).mono e5)
              exact ⟨p6, e03.trans (e4.trans (e5.trans e6)), v6, by omega, by omega, hEqOut⟩
          | or lw rw_ =>
              rw [hg] at hgkVal hSubK
              simp only [InterpGate.valid, Bool.and_eq_true] at hgkVal
              dsimp only [castAddGate, gateToFrege, fregeOr, FregeFormula.neg, liftFormula] at hSubK ⊢
              set lF := liftFormula E (wireToFrege M (castAddWire W_R lw))
              set rF := liftFormula E (wireToFrege M (castAddWire W_R rw_))
              have hS1 := mem_allSubforms_imp (mem_allSubforms_self ((lF.imp .falsum).imp rF))
              have hS2 := mem_allSubforms_imp hS1.1
              have hLSub : ∀ ψ ∈ allSubforms lF, ψ ∈ S := fun ψ hψ => hSubK ψ (hSubTrans hS2.1 hψ)
              have hRSub : ∀ ψ ∈ allSubforms rF, ψ ∈ S := fun ψ hψ => hSubK ψ (hSubTrans hS1.2 hψ)
              have hmL : lF ∈ S := hSubK _ hS2.1
              have hmR : rF ∈ S := hSubK _ hS1.2
              have hmNL : lF.imp .falsum ∈ S := hSubK _ hS1.1
              have hmAll : (lF.imp .falsum).imp rF ∈ S := hSubK _ (mem_allSubforms_self _)
              have hNegL : ∀ v, lw = .lit v false → p0.fwdChild (5 * k) = (varNodeOf s activeX activeZ y v, 0) := fun v hv => by
                rw [hFCh, ← Nat.add_zero (5 * k), hFwdAt 0 (by decide), hg, hv]; rfl
              obtain ⟨p1, e1, v1, n1, sc1, hEqL⟩ := pbEquivFwdWire C.gates extDefs S hFalsum activeX activeZ y hXLen hZLen
                nodeOf p0 v0 hG0 k (by omega) (by omega) hPrev (5 * k) (by omega) lw hgkVal.1 hLSub hNegL hXMem hZMem
                (by omega) (by omega)
              have hNegR : ∀ v, rw_ = .lit v false → p1.fwdChild (5 * k + 1) = (varNodeOf s activeX activeZ y v, 0) := fun v hv => by
                rw [e1.2.1, hFCh, hFwdAt 1 (by decide), hg, hv]; rfl
              obtain ⟨p2, e2, v2, n2, sc2, hEqR⟩ := pbEquivFwdWire C.gates extDefs S hFalsum activeX activeZ y hXLen hZLen
                nodeOf p1 v1 (hGExt (e0.trans e1)) k (by omega) (by omega) (fun j hj => (hPrev j hj).mono e1)
                (5 * k + 1) (by omega) rw_ hgkVal.2 hRSub hNegR hXMem hZMem (by omega) (by omega)
              obtain ⟨p3, e3, v3, n3, sc3, hEq0⟩ := pbEquivRefl p2 v2 (by omega) (by omega)
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
              let e03 := e1.trans (e2.trans e3)
              have hCh2 : p3.fwdChild (5 * k + 2) = (fwdWireNode s activeX activeZ y (5 * k) lw, 0) := by
                rw [e03.2.1, hFCh, hFwdAt 2 (by decide), hg]; rfl
              have hCh4 : p3.fwdChild (5 * k + 4) = (DagLayout.fwdBase s + (5 * k + 2), fwdWireNode s activeX activeZ y (5 * k + 1) rw_) := by
                rw [e03.2.1, hFCh, hFwdAt 4 (by decide), hg]; rfl
              have hlLt : fwdWireNode s activeX activeZ y (5 * k) lw < DagLayout.fwdBase s + (5 * k + 2) :=
                hFWLtGen (5 * k + 2) (5 * k) lw (InterpWire.valid_mono (by omega) hgkVal.1)
                  (fun idx hidx => by rw [hidx] at hgkVal; have := of_decide_eq_true hgkVal.1; omega) (by omega) hLSub
              have hrLt : fwdWireNode s activeX activeZ y (5 * k + 1) rw_ < DagLayout.fwdBase s + (5 * k + 4) :=
                hFWLtGen (5 * k + 4) (5 * k + 1) rw_ (InterpWire.valid_mono (by omega) hgkVal.2)
                  (fun idx hidx => by rw [hidx] at hgkVal; have := of_decide_eq_true hgkVal.2; omega) (by omega) hRSub
              have hF2 : p3.HasImp (DagLayout.fwdBase s + (5 * k + 2)) (fwdWireNode s activeX activeZ y (5 * k) lw) 0 :=
                p3.hasImp_fwd (5 * k + 2) _ 0 (by omega) hCh2 hlLt (by dsimp only [DagLayout.fwdBase]; omega)
              have hF4 : p3.HasImp (fwdGateOut s k) (DagLayout.fwdBase s + (5 * k + 2)) (fwdWireNode s activeX activeZ y (5 * k + 1) rw_) :=
                p3.hasImp_fwd (5 * k + 4) _ _ (by omega) hCh4 (by omega) hrLt
              have hGNL : p3.HasImp (nodeOf (lF.imp .falsum)) (nodeOf lF) 0 := by
                have h := (hG0 _ hmNL).2; dsimp only [GoldenNode] at h
                simp only [hmL, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h.mono e03
              have hGAll : p3.HasImp (nodeOf ((lF.imp .falsum).imp rF)) (nodeOf (lF.imp .falsum)) (nodeOf rF) := by
                have h := (hG0 _ hmAll).2; dsimp only [GoldenNode] at h
                simp only [hmNL, hmR, and_self, ↓reduceIte] at h; exact h.mono e03
              obtain ⟨p4, e4, v4, n4, sc4, hEqNL⟩ := pbEquivImp p3 v3 (by omega) (by omega) hF2 hGNL
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmL).1.mono e03)
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmNL).1.mono e03) (hEqL.mono (e2.trans e3)) hEq0
              obtain ⟨p5, e5, v5, n5, sc5, hEqOut⟩ := pbEquivImp p4 v4 (by omega) (by omega) (hF4.mono e4) (hGAll.mono e4)
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmNL).1.mono (e03.trans e4))
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmR).1.mono (e03.trans e4))
                (hIBBase p4 _ (by dsimp only [fwdGateOut, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
                ((hG0 _ hmAll).1.mono (e03.trans e4)) hEqNL (hEqR.mono (e3.trans e4))
              exact ⟨p5, e03.trans (e4.trans e5), v5, by omega, by omega, hEqOut⟩
        obtain ⟨p1, e1, v1, n1, sc1, hEqK⟩ := hStepEq
        refine ⟨p1, e0.trans e1, v1,
          Nat.le_trans n1 (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right n0 380),
          Nat.le_trans sc1 (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right sc0 280), fun j hj => ?_⟩
        by_cases hlt : j < k
        · exact (hPrev j hlt).mono e1
        · have heq : j = k := by omega
          subst heq; exact hEqK
  exact hFwdPhase fwd.gates.length (Nat.le_refl _)

/-- Phase B4 Steps 2–3: prove `uNode`/`uNegNode` (`k < instSize`) and `yNegNode` (`j < W_R`) equivalences. -/
private theorem phaseB4_step23_uy {nA nB nZ instSize K E : Nat} {R : CircuitTFNP} {s : Nat}
    (fwd : MultiCircuit (nA + nB + nZ) instSize) (hfwd : fwd.WellFormed)
    (bwd : MultiCircuit ((nA + nB + nZ) + R.outLen instSize) K)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (h5Fwd : 5 * fwd.gates.length ≤ 4 * s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hGateSub : ∀ φ ∈ gateEquivHyps (efTFNPCombined R instSize fwd bwd).gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E) → Nat)
    (pb1 : DagPB R instSize s) (v1 : pb1.Valid)
    (hFwdCh : pb1.fwdChild = fwdChildAt fwd s activeX activeZ y)
    (hG : ∀ φ ∈ S, GoldenNode S (efTFNPCombined R instSize fwd bwd).gates extDefs activeX activeZ y pb1 nodeOf φ)
    (hFwdEq : ∀ k (hk : k < fwd.gates.length), pb1.Equiv (fwdGateOut s k)
      (nodeOf (.var ⟨(nA + nB + nZ) + R.outLen instSize + k,
        Nat.lt_of_lt_of_le (by have := efTFNPCombined_gates_len_ge R fwd bwd; omega) (Nat.le_add_right _ _)⟩)))
    (hN : pb1.pfNodes.length + (185 * instSize + 80 * R.outLen instSize) ≤ dagBudgetConst * (s * s))
    (hS : pb1.steps.length + (140 * instSize + 60 * R.outLen instSize) ≤ dagBudgetConst * (s * s)) :
    let N0 := nA + nB + nZ
    let W_R := R.outLen instSize
    let M := (efTFNPCombined R instSize fwd bwd).gates.length
    let inWires : Fin (instSize + W_R) → InterpWire (N0 + W_R) := fun v =>
      if h : v.val < instSize then castAddWire W_R (fwd.outputs[v.val]'(by rw [fwd.outputs_len]; exact h))
      else .lit ⟨N0 + (v.val - instSize), by omega⟩ true
    ∃ pb3, pb1.Ext pb3 ∧ pb3.Valid ∧
      pb3.pfNodes.length ≤ pb1.pfNodes.length + (185 * instSize + 80 * W_R) ∧
      pb3.steps.length ≤ pb1.steps.length + (140 * instSize + 60 * W_R) ∧
      (∀ k : Fin instSize,
        pb3.Equiv (DagLayout.uNode instSize s k.val)
          (nodeOf (liftFormula E (wireToFrege M (inWires ⟨k.val, by omega⟩)))) ∧
        pb3.Equiv (DagLayout.uNegNode R instSize s k.val)
          (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + k.val),
            by have := efTFNPCombined_gates_len_ge R fwd bwd; dsimp only [N0, W_R, M]; omega⟩))) ∧
      (∀ j : Fin W_R,
        pb3.Equiv (DagLayout.yNegNode R instSize s j.val)
          (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + j.val)),
            by have := efTFNPCombined_gates_len_ge R fwd bwd; dsimp only [N0, W_R, M]; omega⟩))) := by
  intro N0 W_R M inWires
  let C := efTFNPCombined R instSize fwd bwd
  let V_R := (R.verifier instSize).gates.length
  obtain ⟨hCLenGe, _, hCGNeg, _, _⟩ := efTFNPCombined_gates_spec R fwd bwd
  have hCLenGe' : fwd.gates.length + (instSize + W_R) + V_R ≤ C.gates.length := hCLenGe
  have hCLenGeM : fwd.gates.length + (instSize + W_R) + V_R ≤ M := hCLenGe
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  have hIBBase : ∀ (p : DagPB R instSize s) (g : Nat), g < DagLayout.pfBase R instSize s → p.InBounds g := fun p g hg => by
    dsimp only [DagPB.InBounds]; omega
  have hSubTrans := @allSubforms_trans ((N0 + W_R + M) + E)
  have hGateInS := phaseB4_gateInS C.gates S hGateSub
  have hVarEqGate := phaseB4_varEqGate C.gates S extDefs activeX activeZ y pb1 nodeOf hGateSub hG
  have e1 : pb1.Ext pb1 := DagPB.Ext.refl pb1
  have hGExt : ∀ {p : DagPB R instSize s}, pb1.Ext p → ∀ φ ∈ S,
      GoldenNode S C.gates extDefs activeX activeZ y p nodeOf φ := fun he => goldenNode_mono he hG
  have hFWLtGen : ∀ (lim negSlot : Nat) (w : InterpWire N0), w.valid fwd.gates.length = true →
      (∀ idx, w = .gate idx → 5 * idx + 4 < lim) → negSlot < lim →
      (∀ ψ ∈ allSubforms (liftFormula E (wireToFrege M (castAddWire W_R w))), ψ ∈ S) →
      fwdWireNode s activeX activeZ y negSlot w < DagLayout.fwdBase s + lim := fun lim negSlot w _ hgi hns hWSub => by
    rcases w with (_ | _) | ⟨v, (_ | _)⟩ | idx
    · dsimp only [fwdWireNode, DagLayout.fwdBase]; omega
    · dsimp only [fwdWireNode, DagLayout.fwdBase]; omega
    · dsimp only [fwdWireNode]; omega
    · dsimp only [fwdWireNode]
      have hVMem : (FregeFormula.var ⟨v.val, by omega⟩ : FregeFormula ((N0 + W_R + M) + E)) ∈ S := by
        simpa [castAddWire, wireToFrege, liftFormula, Fin.castAdd, Fin.castLE] using hWSub _ (mem_allSubforms_self _)
      have hlt := varNodeOf_lt_fwdBase s activeX activeZ y v hXLen hZLen
        (fun hx => hXMem ⟨v.val, hx⟩ hVMem)
        (fun hz => hZMem ⟨v.val - (nA + nB), by omega⟩ (by
          have hEq : (⟨nA + nB + (v.val - (nA + nB)), by omega⟩ : Fin ((N0 + W_R + M) + E)) = ⟨v.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hEq]; exact hVMem))
      omega
    · have := hgi idx rfl; dsimp only [fwdWireNode, fwdGateOut]; omega
  -- Step 2: `uNode` and `uNegNode` equivalences for `k < instSize`.
  have hUPhase : ∀ (ks : List (Fin instSize)) (p : DagPB R instSize s),
      pb1.Ext p → p.Valid →
      p.pfNodes.length + 185 * ks.length ≤ dagBudgetConst * (s * s) →
      p.steps.length + 140 * ks.length ≤ dagBudgetConst * (s * s) →
      ∃ pb, p.Ext pb ∧ pb.Valid ∧
        pb.pfNodes.length ≤ p.pfNodes.length + 185 * ks.length ∧
        pb.steps.length ≤ p.steps.length + 140 * ks.length ∧
        ∀ k ∈ ks,
          pb.Equiv (DagLayout.uNode instSize s k.val)
            (nodeOf (liftFormula E (wireToFrege M (inWires ⟨k.val, by omega⟩)))) ∧
          pb.Equiv (DagLayout.uNegNode R instSize s k.val)
            (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + k.val), by omega⟩)) := by
    intro ks; induction ks with
    | nil => intro p _ hv _ _; exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, fun _ h => by cases h⟩
    | cons k rest ih =>
        intro p he hv hNp hSp
        have hSubNeg := hGateInS (fwd.gates.length + k.val) (by omega)
        rw [hCGNeg k.val (by omega)] at hSubNeg
        have hVeqNeg := hVarEqGate (fwd.gates.length + k.val) (by omega)
        rw [hCGNeg k.val (by omega)] at hVeqNeg
        set wOut := fwd.outputs[k.val]'(by rw [fwd.outputs_len]; exact k.isLt)
        have hInK : inWires ⟨k.val, by omega⟩ = castAddWire W_R wOut := by
          dsimp only [inWires, wOut]; simp only [k.isLt, ↓reduceDIte]
        have hGetD : fwd.outputs.getD k.val (.const false) = wOut := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [fwd.outputs_len]; exact k.isLt), Option.getD_some]
        dsimp only [gateToFrege, FregeFormula.neg, liftFormula] at hSubNeg hVeqNeg
        set uF := liftFormula E (wireToFrege M (inWires ⟨k.val, by omega⟩))
        have hS1 := mem_allSubforms_imp (mem_allSubforms_self (uF.imp .falsum))
        have hUSub : ∀ ψ ∈ allSubforms uF, ψ ∈ S := fun ψ hψ => hSubNeg ψ (hSubTrans hS1.1 hψ)
        have hmU : uF ∈ S := hSubNeg _ hS1.1
        have hmUN : uF.imp .falsum ∈ S := hSubNeg _ (mem_allSubforms_self _)
        have hOutVal : wOut.valid fwd.gates.length = true := hfwd.1 _ (List.getElem_mem _)
        have hNegCh : ∀ v, wOut = .lit v false → p.fwdChild (4 * s + k.val) = (varNodeOf s activeX activeZ y v, 0) := fun v hv => by
          rw [he.2.1, e1.2.1, hFwdCh]; dsimp only [fwdChildAt]
          simp only [show ¬ (4 * s + k.val < 4 * s) by omega, show 4 * s + k.val < 4 * s + instSize by omega,
            Nat.add_sub_cancel_left, hGetD, hv, ↓reduceIte]
        have hNp1 : p.pfNodes.length + 185 * rest.length + 185 ≤ dagBudgetConst * (s * s) := by
          simp only [List.length_cons, Nat.mul_succ] at hNp; omega
        have hSp1 : p.steps.length + 140 * rest.length + 140 ≤ dagBudgetConst * (s * s) := by
          simp only [List.length_cons, Nat.mul_succ] at hSp; omega
        obtain ⟨p1, eU1, vU1, nU1, scU1, hEqW⟩ := pbEquivFwdWire C.gates extDefs S hFalsum activeX activeZ y hXLen hZLen
          nodeOf p hv (hGExt (e1.trans he)) fwd.gates.length (by omega) h5Fwd (fun j hj => (hFwdEq j hj).mono he)
          (4 * s + k.val) (by omega) wOut hOutVal (hInK ▸ hUSub) hNegCh hXMem hZMem
          (by omega) (by omega)
        have hChU : p1.fwdChild (4 * s + instSize + k.val) = (1, fwdWireNode s activeX activeZ y (4 * s + k.val) wOut) := by
          rw [eU1.2.1, he.2.1, e1.2.1, hFwdCh]; dsimp only [fwdChildAt]
          simp only [show ¬ (4 * s + instSize + k.val < 4 * s) by omega,
            show ¬ (4 * s + instSize + k.val < 4 * s + instSize) by omega,
            Nat.add_sub_cancel_left, hGetD, ↓reduceIte]
        have hwLt : fwdWireNode s activeX activeZ y (4 * s + k.val) wOut < DagLayout.fwdBase s + (4 * s + instSize + k.val) :=
          hFWLtGen (4 * s + instSize + k.val) (4 * s + k.val) wOut hOutVal
            (fun idx hidx => by rw [hidx] at hOutVal; have := of_decide_eq_true hOutVal; omega) (by omega) (hInK ▸ hUSub)
        have hImpU : p1.HasImp (DagLayout.uNode instSize s k.val) 1 (fwdWireNode s activeX activeZ y (4 * s + k.val) wOut) := by
          have hEqIdx : DagLayout.uNode instSize s k.val = DagLayout.fwdBase s + (4 * s + instSize + k.val) := by
            dsimp only [DagLayout.uNode]; omega
          rw [hEqIdx]
          exact p1.hasImp_fwd (4 * s + instSize + k.val) 1 _ (by omega) hChU (by dsimp only [DagLayout.fwdBase]; omega) hwLt
        obtain ⟨p2, eU2, vU2, nU2, scU2, hTopEq⟩ := pbTopImpEquiv p1 vU1
          (by omega) (by omega)
          hImpU (hIBBase p1 _ (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
          (hIBBase p1 _ (by dsimp only [DagLayout.uNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
        have hEqW' : p2.Equiv (fwdWireNode s activeX activeZ y (4 * s + k.val) wOut) (nodeOf uF) := by
          dsimp only [uF]; rw [hInK]; exact hEqW.mono eU2
        obtain ⟨p3, eU3, vU3, nU3, scU3, hEqU⟩ := pbEquivTrans p2 vU2
          (by omega) (by omega)
          (hIBBase p2 _ (by dsimp only [DagLayout.uNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
          ((hG _ hmU).1.mono (e1.trans (he.trans (eU1.trans eU2))))
          hTopEq hEqW'
        obtain ⟨p4, eU4, vU4, nU4, scU4, hEq0⟩ := pbEquivRefl p3 vU3
          (by omega) (by omega)
          (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
        have hNKUN : DagLayout.nodeKind R instSize s (DagLayout.uNegNode R instSize s k.val) =
            .fixed (DagLayout.uNode instSize s k.val) 0 := by
          dsimp only [DagLayout.nodeKind, DagLayout.uNegNode]
          simp only [show DagLayout.uNegBase R instSize s + k.val ≠ 0 by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
            show DagLayout.uNegBase R instSize s + k.val ≠ 1 by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
            show ¬ (DagLayout.uNegBase R instSize s + k.val < DagLayout.aGateBase s) by dsimp only [DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega,
            show ¬ (DagLayout.uNegBase R instSize s + k.val < DagLayout.fwdBase s) by dsimp only [DagLayout.uNegBase, DagLayout.yBase]; omega,
            show ¬ (DagLayout.uNegBase R instSize s + k.val < DagLayout.yBase instSize s) by dsimp only [DagLayout.uNegBase]; omega,
            show ¬ (DagLayout.uNegBase R instSize s + k.val < DagLayout.uNegBase R instSize s) by omega,
            show DagLayout.uNegBase R instSize s + k.val < DagLayout.yNegBase R instSize s by dsimp only [DagLayout.yNegBase]; omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have hImpUN : p4.HasImp (DagLayout.uNegNode R instSize s k.val) (DagLayout.uNode instSize s k.val) 0 :=
          p4.hasImp_fixed _ _ _ (by dsimp only [DagLayout.uNegNode, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase]; omega) hNKUN
        have hImpGN : p4.HasImp (nodeOf (uF.imp .falsum)) (nodeOf uF) 0 := by
          have h := (hG _ hmUN).2; dsimp only [GoldenNode] at h
          simp only [hmU, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]
          exact h.mono (e1.trans (he.trans (eU1.trans (eU2.trans (eU3.trans eU4)))))
        obtain ⟨p5, eU5, vU5, nU5, scU5, hEqUN⟩ := pbEquivImp p4 vU4
          (by omega) (by omega)
          hImpUN hImpGN
          (hIBBase p4 _ (by dsimp only [DagLayout.uNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega))
          ((hG _ hmU).1.mono (e1.trans (he.trans (eU1.trans (eU2.trans (eU3.trans eU4))))))
          (hIBBase p4 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p4 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p4 _ (by dsimp only [DagLayout.uNegNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase]; omega))
          ((hG _ hmUN).1.mono (e1.trans (he.trans (eU1.trans (eU2.trans (eU3.trans eU4)))))) (hEqU.mono eU4) hEq0
        let eAll := eU1.trans (eU2.trans (eU3.trans (eU4.trans eU5)))
        obtain ⟨p6, eRest, vRest, nRest, scRest, hRest⟩ := ih p5 (he.trans eAll) vU5 (by omega) (by omega)
        refine ⟨p6, eAll.trans eRest, vRest, by simp only [List.length_cons, Nat.mul_succ]; omega,
          by simp only [List.length_cons, Nat.mul_succ]; omega, fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact ⟨((hEqU.mono eU4).mono eU5).mono eRest, by rw [hVeqNeg]; exact hEqUN.mono eRest⟩
        · exact hRest j hj'
  obtain ⟨pb2, e2, v2, n2, sc2, hUEqAll⟩ := hUPhase (List.finRange instSize) pb1 (DagPB.Ext.refl pb1) v1
    (by rw [List.length_finRange]; omega) (by rw [List.length_finRange]; omega)
  rw [List.length_finRange] at n2 sc2
  -- Step 3: `yNegNode` equivalences for `j < W_R`.
  have hYNegPhase : ∀ (js : List (Fin W_R)) (p : DagPB R instSize s),
      pb2.Ext p → p.Valid →
      p.pfNodes.length + 80 * js.length ≤ dagBudgetConst * (s * s) →
      p.steps.length + 60 * js.length ≤ dagBudgetConst * (s * s) →
      ∃ pb, p.Ext pb ∧ pb.Valid ∧
        pb.pfNodes.length ≤ p.pfNodes.length + 80 * js.length ∧
        pb.steps.length ≤ p.steps.length + 60 * js.length ∧
        ∀ j ∈ js, pb.Equiv (DagLayout.yNegNode R instSize s j.val)
          (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + j.val)), by omega⟩)) := by
    intro js; induction js with
    | nil => intro p _ hv _ _; exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, fun _ h => by cases h⟩
    | cons j rest ih =>
        intro p he hv hNp hSp
        have hNp1 : p.pfNodes.length + 80 * rest.length + 80 ≤ dagBudgetConst * (s * s) := by
          simp only [List.length_cons, Nat.mul_succ] at hNp; omega
        have hSp1 : p.steps.length + 60 * rest.length + 60 ≤ dagBudgetConst * (s * s) := by
          simp only [List.length_cons, Nat.mul_succ] at hSp; omega
        have hSubNeg := hGateInS (fwd.gates.length + (instSize + j.val)) (by omega)
        rw [hCGNeg (instSize + j.val) (by omega)] at hSubNeg
        have hVeqNeg := hVarEqGate (fwd.gates.length + (instSize + j.val)) (by omega)
        rw [hCGNeg (instSize + j.val) (by omega)] at hVeqNeg
        have hInJ : inWires ⟨instSize + j.val, by omega⟩ = .lit ⟨N0 + j.val, by omega⟩ true := by
          dsimp only [inWires]; simp only [show ¬ (instSize + j.val < instSize) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
        change ∀ ψ ∈ allSubforms (liftFormula E (gateToFrege M (.not (inWires ⟨instSize + j.val, by omega⟩)))), ψ ∈ S at hSubNeg
        change nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + j.val)), by omega⟩) =
          nodeOf (liftFormula E (gateToFrege M (.not (inWires ⟨instSize + j.val, by omega⟩)))) at hVeqNeg
        rw [hInJ] at hSubNeg hVeqNeg
        dsimp only [gateToFrege, wireToFrege, FregeFormula.neg, liftFormula, Fin.castAdd, Fin.castLE] at hSubNeg hVeqNeg
        set yV : FregeFormula ((N0 + W_R + M) + E) := .var ⟨N0 + j.val, by omega⟩
        have hS1 := mem_allSubforms_imp (mem_allSubforms_self (yV.imp .falsum))
        have hmY : yV ∈ S := hSubNeg _ hS1.1
        have hmYN : yV.imp .falsum ∈ S := hSubNeg _ (mem_allSubforms_self _)
        have hyEq : nodeOf yV = DagLayout.yNode instSize s j.val := by
          have h := (hG _ hmY).2; dsimp only [yV, GoldenNode, N0, W_R] at h
          have hjLt : j.val < R.outLen instSize := j.isLt
          simp only [show ¬ (nA + nB + nZ + j.val < nA + nB + nZ) by omega,
            show nA + nB + nZ + j.val < nA + nB + nZ + R.outLen instSize by omega,
            ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at h; exact h
        have hNKYN : DagLayout.nodeKind R instSize s (DagLayout.yNegNode R instSize s j.val) =
            .fixed (DagLayout.yNode instSize s j.val) 0 := by
          dsimp only [DagLayout.nodeKind, DagLayout.yNegNode]
          simp only [show DagLayout.yNegBase R instSize s + j.val ≠ 0 by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
            show DagLayout.yNegBase R instSize s + j.val ≠ 1 by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
            show ¬ (DagLayout.yNegBase R instSize s + j.val < DagLayout.aGateBase s) by
              dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega,
            show ¬ (DagLayout.yNegBase R instSize s + j.val < DagLayout.fwdBase s) by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega,
            show ¬ (DagLayout.yNegBase R instSize s + j.val < DagLayout.yBase instSize s) by dsimp only [DagLayout.yNegBase, DagLayout.uNegBase]; omega,
            show ¬ (DagLayout.yNegBase R instSize s + j.val < DagLayout.uNegBase R instSize s) by dsimp only [DagLayout.yNegBase]; omega,
            show ¬ (DagLayout.yNegBase R instSize s + j.val < DagLayout.yNegBase R instSize s) by omega,
            show DagLayout.yNegBase R instSize s + j.val < DagLayout.rBase R instSize s by dsimp only [DagLayout.rBase]; omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have hImpYN : p.HasImp (DagLayout.yNegNode R instSize s j.val) (DagLayout.yNode instSize s j.val) 0 :=
          p.hasImp_fixed _ _ _ (by dsimp only [DagLayout.yNegNode, DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase]; omega) hNKYN
        have hImpGN : p.HasImp (nodeOf (yV.imp .falsum)) (DagLayout.yNode instSize s j.val) 0 := by
          have h := (hG _ hmYN).2; dsimp only [GoldenNode] at h
          simp only [hmY, hFalsum, and_self, ↓reduceIte] at h; rw [← hyEq, ← h0Eq]; exact h.mono (e1.trans (e2.trans he))
        obtain ⟨p1, eY1, vY1, nY1, scY1, hEqY⟩ := pbEquivRefl p hv (by omega) (by omega)
          (hIBBase p (DagLayout.yNode instSize s j.val) (by have := j.isLt; dsimp only [DagLayout.yNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega))
        obtain ⟨p2, eY2, vY2, nY2, scY2, hEq0⟩ := pbEquivRefl p1 vY1 (by omega) (by omega)
          (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
        obtain ⟨p3, eY3, vY3, nY3, scY3, hEqYN⟩ := pbEquivImp p2 vY2 (by omega) (by omega)
          (hImpYN.mono (eY1.trans eY2)) (hImpGN.mono (eY1.trans eY2))
          (hIBBase p2 _ (by have := j.isLt; dsimp only [DagLayout.yNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega))
          (hIBBase p2 _ (by dsimp only [DagLayout.yNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega))
          (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p2 _ (by dsimp only [DagLayout.yNegNode, DagLayout.pfBase, DagLayout.rBase]; omega))
          ((hG _ hmYN).1.mono (e1.trans (e2.trans (he.trans (eY1.trans eY2))))) (hEqY.mono eY2) hEq0
        let eAll := eY1.trans (eY2.trans eY3)
        obtain ⟨p4, eRest, vRest, nRest, scRest, hRest⟩ := ih p3 (he.trans eAll) vY3 (by omega) (by omega)
        refine ⟨p4, eAll.trans eRest, vRest, by simp only [List.length_cons, Nat.mul_succ]; omega,
          by simp only [List.length_cons, Nat.mul_succ]; omega, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · rw [hVeqNeg]; exact hEqYN.mono eRest
        · exact hRest t ht'
  obtain ⟨pb3, e3, v3, n3, sc3, hYNegAll⟩ := hYNegPhase (List.finRange W_R) pb2 (DagPB.Ext.refl pb2) v2
    (by rw [List.length_finRange]; omega) (by rw [List.length_finRange]; omega)
  rw [List.length_finRange] at n3 sc3
  exact ⟨pb3, e2.trans e3, v3, by omega, by omega,
    fun k => ⟨(hUEqAll k (List.mem_finRange k)).1.mono e3, (hUEqAll k (List.mem_finRange k)).2.mono e3⟩,
    fun j => hYNegAll j (List.mem_finRange j)⟩

/-- Phase B4 Steps 4–5: replay `R.verifier` gates `q < V_R` and emit `.fR (rNodeIdx R instSize s)`
to prove `nodeOf (liftFormula E (wireToFrege M (C.outputs.getD 0 (.const false))))`. -/
private theorem phaseB4_step45_rOut {nA nB nZ instSize K E : Nat} {R : CircuitTFNP} {s : Nat}
    (fwd : MultiCircuit (nA + nB + nZ) instSize)
    (bwd : MultiCircuit ((nA + nB + nZ) + R.outLen instSize) K)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hGateSub : ∀ φ ∈ gateEquivHyps (efTFNPCombined R instSize fwd bwd).gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (hVerSub : ∀ ψ ∈ allSubforms (liftFormula E (wireToFrege (efTFNPCombined R instSize fwd bwd).gates.length
      ((efTFNPCombined R instSize fwd bwd).outputs.getD 0 (.const false)))), ψ ∈ S)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E) → Nat)
    (pb3 : DagPB R instSize s) (v3 : pb3.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S (efTFNPCombined R instSize fwd bwd).gates extDefs activeX activeZ y pb3 nodeOf φ)
    (hUEq3 : ∀ k : Fin instSize,
      pb3.Equiv (DagLayout.uNode instSize s k.val)
        (nodeOf (liftFormula E (wireToFrege (efTFNPCombined R instSize fwd bwd).gates.length
          (if h : k.val < instSize then castAddWire (R.outLen instSize) (fwd.outputs[k.val]'(by rw [fwd.outputs_len]; exact h))
           else .lit ⟨(nA + nB + nZ) + (k.val - instSize), by omega⟩ true)))) ∧
      pb3.Equiv (DagLayout.uNegNode R instSize s k.val)
        (nodeOf (.var ⟨(nA + nB + nZ) + R.outLen instSize + (fwd.gates.length + k.val),
          by have := efTFNPCombined_gates_len_ge R fwd bwd; omega⟩)))
    (hYNeg3 : ∀ j : Fin (R.outLen instSize),
      pb3.Equiv (DagLayout.yNegNode R instSize s j.val)
        (nodeOf (.var ⟨(nA + nB + nZ) + R.outLen instSize + (fwd.gates.length + (instSize + j.val)),
          by have := efTFNPCombined_gates_len_ge R fwd bwd; omega⟩)))
    (hN : pb3.pfNodes.length + (360 * (R.verifier instSize).gates.length + 80) ≤ dagBudgetConst * (s * s))
    (hS : pb3.steps.length + (270 * (R.verifier instSize).gates.length + 60) ≤ dagBudgetConst * (s * s)) :
    PBStep pb3 (360 * (R.verifier instSize).gates.length + 80) (270 * (R.verifier instSize).gates.length + 60)
      (nodeOf (liftFormula E (wireToFrege (efTFNPCombined R instSize fwd bwd).gates.length
        ((efTFNPCombined R instSize fwd bwd).outputs.getD 0 (.const false))))) := by
  let N0 := nA + nB + nZ
  let W_R := R.outLen instSize
  let C := efTFNPCombined R instSize fwd bwd
  let M := C.gates.length
  let V_R := (R.verifier instSize).gates.length
  let inWires : Fin (instSize + W_R) → InterpWire (N0 + W_R) := fun v =>
    if h : v.val < instSize then castAddWire W_R (fwd.outputs[v.val]'(by rw [fwd.outputs_len]; exact h))
    else .lit ⟨N0 + (v.val - instSize), by omega⟩ true
  obtain ⟨hCLenGe, _, _, hCGR, hCOut0⟩ := efTFNPCombined_gates_spec R fwd bwd
  have hCLenGe' : fwd.gates.length + (instSize + W_R) + V_R ≤ M := hCLenGe
  have h0Eq : nodeOf .falsum = 0 := (hG .falsum hFalsum).2
  have hIBBase : ∀ (p : DagPB R instSize s) (g : Nat), g < DagLayout.pfBase R instSize s → p.InBounds g := fun p g hg => by
    dsimp only [DagPB.InBounds]; omega
  have hSubTrans := @allSubforms_trans ((N0 + W_R + M) + E)
  have hGateInS := phaseB4_gateInS C.gates S hGateSub
  have hVarEqGate := phaseB4_varEqGate C.gates S extDefs activeX activeZ y pb3 nodeOf hGateSub hG
  have e1 : pb3.Ext pb3 := DagPB.Ext.refl pb3
  have e2 : pb3.Ext pb3 := DagPB.Ext.refl pb3
  have e3 : pb3.Ext pb3 := DagPB.Ext.refl pb3
  have hUEqAll : ∀ k ∈ List.finRange instSize,
      pb3.Equiv (DagLayout.uNode instSize s k.val)
        (nodeOf (liftFormula E (wireToFrege M (inWires ⟨k.val, by omega⟩)))) ∧
      pb3.Equiv (DagLayout.uNegNode R instSize s k.val)
        (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + k.val), by omega⟩)) := fun k _ => hUEq3 k
  have hYNegAll : ∀ j ∈ List.finRange W_R,
      pb3.Equiv (DagLayout.yNegNode R instSize s j.val)
        (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + j.val)), by omega⟩)) := fun j _ => hYNeg3 j
  -- Helper: `rWireNode R instSize s w` is `Equiv` to `nodeOf (liftFormula E (wireToFrege M (substWire fwd.gates.length inWires w)))`.
  have hRWireEq : ∀ (bound : Nat) (hb : bound ≤ V_R) (p : DagPB R instSize s),
      pb3.Ext p → p.Valid →
      (∀ q (hq : q < bound), p.Equiv (DagLayout.rGateOut R instSize s q)
        (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + W_R) + q), by omega⟩))) →
      ∀ (w : InterpWire (instSize + W_R)), w.valid bound = true →
      (∀ ψ ∈ allSubforms (liftFormula E (wireToFrege M (substWire fwd.gates.length inWires w))), ψ ∈ S) →
      p.pfNodes.length + 75 ≤ dagBudgetConst * (s * s) →
      p.steps.length + 55 ≤ dagBudgetConst * (s * s) →
      ∃ p', p.Ext p' ∧ p'.Valid ∧ p'.pfNodes.length ≤ p.pfNodes.length + 75 ∧ p'.steps.length ≤ p.steps.length + 55 ∧
        p'.Equiv (DagLayout.rWireNode R instSize s w)
          (nodeOf (liftFormula E (wireToFrege M (substWire fwd.gates.length inWires w)))) := by
    intro bound hb p he hv hRPrev w hw hWSub hNp hSp
    rcases w with b | ⟨v, sg⟩ | gi
    · cases b
      · dsimp only [DagLayout.rWireNode, DagLayout.botNode, substWire, wireToFrege, liftFormula]; rw [h0Eq]
        obtain ⟨p', e', v', n', sc', hEq⟩ := pbEquivRefl p hv (by omega) (by omega)
          (hIBBase p 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
        exact ⟨p', e', v', by omega, by omega, hEq⟩
      · dsimp only [DagLayout.rWireNode, DagLayout.topNode, substWire, wireToFrege, fregeTop, liftFormula]
        have hTopMem : (FregeFormula.falsum.imp .falsum : FregeFormula ((N0 + W_R + M) + E)) ∈ S :=
          hWSub _ (mem_allSubforms_self _)
        have hTopImp : p.HasImp (nodeOf (.imp .falsum .falsum)) 0 0 := by
          have h := (hG _ hTopMem).2; dsimp only [GoldenNode] at h
          simp only [hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]; exact h.mono (e1.trans (e2.trans (e3.trans he)))
        obtain ⟨p1, eT1, vT1, nT1, scT1, hEq0⟩ := pbEquivRefl p hv (by omega) (by omega)
          (hIBBase p 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
        obtain ⟨p2, eT2, vT2, nT2, scT2, hEqT⟩ := pbEquivImp p1 vT1 (by omega) (by omega) p1.hasImp_top (hTopImp.mono eT1)
          (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          (hIBBase p1 1 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
          ((hG _ hTopMem).1.mono (e1.trans (e2.trans (e3.trans (he.trans eT1))))) hEq0 hEq0
        exact ⟨p2, eT1.trans eT2, vT2, by omega, by omega, hEqT⟩
    · by_cases hvI : v.val < instSize
      · cases sg
        · dsimp only [DagLayout.rWireNode, substWire, wireToFrege]
          have hLtM : fwd.gates.length + v.val < M := by omega
          simp only [hvI, Bool.false_eq_true, ↓reduceIte, hLtM, ↓reduceDIte, liftFormula]
          exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, ((hUEqAll ⟨v.val, hvI⟩ (List.mem_finRange _)).2.mono e3).mono he⟩
        · dsimp only [DagLayout.rWireNode, substWire]
          simp only [hvI, ↓reduceIte]
          have hFin : (⟨v.val, by omega⟩ : Fin (instSize + W_R)) = v := Fin.ext rfl
          exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, by rw [← hFin]; exact ((hUEqAll ⟨v.val, hvI⟩ (List.mem_finRange _)).1.mono e3).mono he⟩
      · cases sg
        · dsimp only [DagLayout.rWireNode, substWire, wireToFrege]
          have hLtM : fwd.gates.length + v.val < M := by omega
          simp only [hvI, Bool.false_eq_true, ↓reduceIte, hLtM, ↓reduceDIte, liftFormula]
          have hEq := (hYNegAll ⟨v.val - instSize, by omega⟩ (List.mem_finRange _)).mono he
          exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, by
            dsimp only [Fin.castAdd, Fin.castLE]
            have hFin : (⟨N0 + W_R + (fwd.gates.length + v.val), by omega⟩ : Fin ((N0 + W_R + M) + E)) =
                ⟨N0 + W_R + (fwd.gates.length + (instSize + (v.val - instSize))), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hFin]; exact hEq⟩
        · dsimp only [DagLayout.rWireNode, substWire]
          simp only [hvI, ↓reduceIte]
          have hInV : inWires v = .lit ⟨N0 + (v.val - instSize), by omega⟩ true := by
            dsimp only [inWires]; simp only [hvI, ↓reduceDIte]
          change ∀ ψ ∈ allSubforms (liftFormula E (wireToFrege M (inWires v))), ψ ∈ S at hWSub
          rw [hInV] at hWSub ⊢
          dsimp only [wireToFrege, liftFormula, Fin.castAdd, Fin.castLE] at hWSub ⊢
          have hmY : (FregeFormula.var ⟨N0 + (v.val - instSize), by omega⟩ : FregeFormula ((N0 + W_R + M) + E)) ∈ S :=
            hWSub _ (mem_allSubforms_self _)
          have hyEq : nodeOf (.var ⟨N0 + (v.val - instSize), by omega⟩) = DagLayout.yNode instSize s (v.val - instSize) := by
            have h := (hG _ hmY).2; dsimp only [GoldenNode, N0, W_R] at h
            have hvLt : v.val < instSize + R.outLen instSize := v.isLt
            simp only [show ¬ (nA + nB + nZ + (v.val - instSize) < nA + nB + nZ) by omega,
              show nA + nB + nZ + (v.val - instSize) < nA + nB + nZ + R.outLen instSize by omega,
              ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel_left] at h; exact h
          rw [hyEq]
          obtain ⟨p', e', v', n', sc', hEq⟩ := pbEquivRefl p hv (by omega) (by omega)
            (hIBBase p (DagLayout.yNode instSize s (v.val - instSize))
              (by have hvLt := v.isLt; dsimp only [W_R] at hvLt
                  dsimp only [DagLayout.yNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega))
          exact ⟨p', e', v', by omega, by omega, hEq⟩
    · have hgi : gi < bound := of_decide_eq_true hw
      dsimp only [DagLayout.rWireNode, substWire, wireToFrege]
      have hLtM : fwd.gates.length + (instSize + W_R) + gi < M := by omega
      simp only [hLtM, ↓reduceDIte, liftFormula]
      exact ⟨p, DagPB.Ext.refl p, hv, by omega, by omega, hRPrev gi hgi⟩
  -- Step 4: `R.verifier` gates `q < V_R`.
  have hRPhase : ∀ (bound : Nat) (hb : bound ≤ V_R),
      ∃ pb, pb3.Ext pb ∧ pb.Valid ∧
        pb.pfNodes.length ≤ pb3.pfNodes.length + 360 * bound ∧
        pb.steps.length ≤ pb3.steps.length + 270 * bound ∧
        ∀ q (hq : q < bound), pb.Equiv (DagLayout.rGateOut R instSize s q)
          (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + W_R) + q), by omega⟩)) := by
    intro bound; induction bound with
    | zero => intro _; exact ⟨pb3, DagPB.Ext.refl pb3, v3, by omega, by omega, fun _ h => by cases h⟩
    | succ q ih =>
        intro hq
        obtain ⟨p0, eR0, vR0, nR0, scR0, hRPrev⟩ := ih (Nat.le_of_lt hq)
        have hSubQ := hGateInS (fwd.gates.length + (instSize + W_R) + q) (by omega)
        rw [hCGR q hq] at hSubQ
        have hVeqQ := hVarEqGate (fwd.gates.length + (instSize + W_R) + q) (by omega)
        rw [hCGR q hq] at hVeqQ
        have hqVal := (R.verifier_wf instSize).2 q hq
        have hNodeR : ∀ sub, sub < 3 → DagLayout.nodeKind R instSize s (DagLayout.rBase R instSize s + 3 * q + sub) =
            match (R.verifier instSize).gates.getD q (.not (.const false)) with
            | .not w => if sub = 0 then .fixed (DagLayout.rWireNode R instSize s w) 0
                else if sub = 1 then .fixed 1 (DagLayout.rBase R instSize s + 3 * q)
                else .fixed 1 (DagLayout.rBase R instSize s + 3 * q + 1)
            | .and lw rw_ => if sub = 0 then .fixed (DagLayout.rWireNode R instSize s rw_) 0
                else if sub = 1 then .fixed (DagLayout.rWireNode R instSize s lw) (DagLayout.rBase R instSize s + 3 * q)
                else .fixed (DagLayout.rBase R instSize s + 3 * q + 1) 0
            | .or lw rw_ => if sub = 0 then .fixed (DagLayout.rWireNode R instSize s lw) 0
                else if sub = 1 then .fixed (DagLayout.rBase R instSize s + 3 * q) (DagLayout.rWireNode R instSize s rw_)
                else .fixed 1 (DagLayout.rBase R instSize s + 3 * q + 1) := fun sub hsub => by
          dsimp only [DagLayout.nodeKind]
          have hdiv : (3 * q + sub) / 3 = q := by rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hsub, Nat.add_zero]
          have hmod : (3 * q + sub) % 3 = sub := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
          simp only [show DagLayout.rBase R instSize s + 3 * q + sub ≠ 0 by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
            show DagLayout.rBase R instSize s + 3 * q + sub ≠ 1 by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega,
            show ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.aGateBase s) by
              dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, DagLayout.aGateBase]; omega,
            show ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.fwdBase s) by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase]; omega,
            show ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.yBase instSize s) by dsimp only [DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase]; omega,
            show ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.uNegBase R instSize s) by dsimp only [DagLayout.rBase, DagLayout.yNegBase]; omega,
            show ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.yNegBase R instSize s) by dsimp only [DagLayout.rBase]; omega,
            show ¬ (DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.rBase R instSize s) by omega,
            show DagLayout.rBase R instSize s + 3 * q + sub < DagLayout.pfBase R instSize s by dsimp only [DagLayout.pfBase]; omega,
            ↓reduceIte, show DagLayout.rBase R instSize s + 3 * q + sub - DagLayout.rBase R instSize s = 3 * q + sub by omega,
            hdiv, hmod]
          cases (R.verifier instSize).gates.getD q (.not (.const false)) <;> rfl
        have hGetQ : (R.verifier instSize).gates.getD q (.not (.const false)) = (R.verifier instSize).gates[q] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        have hStepQ : ∃ p1, p0.Ext p1 ∧ p1.Valid ∧ p1.pfNodes.length ≤ p0.pfNodes.length + 360 ∧
            p1.steps.length ≤ p0.steps.length + 270 ∧
            p1.Equiv (DagLayout.rGateOut R instSize s q)
              (nodeOf (.var ⟨N0 + W_R + (fwd.gates.length + (instSize + W_R) + q), by omega⟩)) := by
          have hqMulN : 360 * q + 360 ≤ 360 * V_R := by
            have := Nat.mul_le_mul_left 360 hq; rw [Nat.mul_succ] at this; exact this
          have hqMulS : 270 * q + 270 ≤ 270 * V_R := by
            have := Nat.mul_le_mul_left 270 hq; rw [Nat.mul_succ] at this; exact this
          rw [hVeqQ]
          have hlt0 : DagLayout.rBase R instSize s + 3 * q < DagLayout.totalNodes R instSize s := by
            dsimp only [DagLayout.totalNodes, DagLayout.pfBase]; omega
          have hlt1 : DagLayout.rBase R instSize s + 3 * q + 1 < DagLayout.totalNodes R instSize s := by
            dsimp only [DagLayout.totalNodes, DagLayout.pfBase]; omega
          have hlt2 : DagLayout.rBase R instSize s + 3 * q + 2 < DagLayout.totalNodes R instSize s := by
            dsimp only [DagLayout.totalNodes, DagLayout.pfBase]; omega
          have hRWLt : ∀ w : InterpWire (instSize + W_R), w.valid q = true →
              DagLayout.rWireNode R instSize s w < DagLayout.pfBase R instSize s := fun w hw => by
            rcases w with (_ | _) | ⟨v, (_ | _)⟩ | idx
            · dsimp only [DagLayout.rWireNode, DagLayout.botNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
            · dsimp only [DagLayout.rWireNode, DagLayout.topNode, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega
            · have hvLt := v.isLt; dsimp only [W_R] at hvLt
              dsimp only [DagLayout.rWireNode]; split_ifs <;>
                (dsimp only [DagLayout.uNode, DagLayout.yNode, DagLayout.uNegNode, DagLayout.yNegNode,
                  DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega)
            · have hvLt := v.isLt; dsimp only [W_R] at hvLt
              dsimp only [DagLayout.rWireNode]; split_ifs <;>
                (dsimp only [DagLayout.uNode, DagLayout.yNode, DagLayout.uNegNode, DagLayout.yNegNode,
                  DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega)
            · have := of_decide_eq_true hw; dsimp only [DagLayout.rWireNode, DagLayout.rGateOut, DagLayout.pfBase]; omega
          cases hg : (R.verifier instSize).gates[q] with
          | not w =>
              rw [hg] at hqVal hSubQ
              dsimp only [substGate, gateToFrege, FregeFormula.neg, liftFormula] at hSubQ ⊢
              set wF := liftFormula E (wireToFrege M (substWire fwd.gates.length inWires w))
              have hS1 := mem_allSubforms_imp (mem_allSubforms_self (wF.imp .falsum))
              have hWSub : ∀ ψ ∈ allSubforms wF, ψ ∈ S := fun ψ hψ => hSubQ ψ (hSubTrans hS1.1 hψ)
              have hmW : wF ∈ S := hSubQ _ hS1.1
              have hmAll : wF.imp .falsum ∈ S := hSubQ _ (mem_allSubforms_self _)
              obtain ⟨p1, eQ1, vQ1, nQ1, scQ1, hEqW⟩ := hRWireEq q (Nat.le_of_lt hq) p0 eR0 vR0 hRPrev w hqVal hWSub (by omega) (by omega)
              obtain ⟨p2, eQ2, vQ2, nQ2, scQ2, hEq0⟩ := pbEquivRefl p1 vQ1 (by omega) (by omega)
                (hIBBase p1 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
              have hn0 := hNodeR 0 (by decide); rw [hGetQ, hg] at hn0; simp only [Nat.add_zero, ↓reduceIte] at hn0
              have hn1 := hNodeR 1 (by decide); rw [hGetQ, hg] at hn1; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hn1
              have hn2 := hNodeR 2 (by decide); rw [hGetQ, hg] at hn2; simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hn2
              have hF0 := p2.hasImp_fixed _ _ _ hlt0 hn0
              have hF1 := p2.hasImp_fixed _ _ _ hlt1 hn1
              have hF2 := p2.hasImp_fixed _ _ _ hlt2 hn2
              have hGAll : p2.HasImp (nodeOf (wF.imp .falsum)) (nodeOf wF) 0 := by
                have h := (hG _ hmAll).2; dsimp only [GoldenNode] at h
                simp only [hmW, hFalsum, and_self, ↓reduceIte] at h; rw [← h0Eq]
                exact h.mono (e1.trans (e2.trans (e3.trans (eR0.trans (eQ1.trans eQ2)))))
              obtain ⟨p3, eQ3, vQ3, nQ3, scQ3, hEqN⟩ := pbEquivImp p2 vQ2 (by omega) (by omega) hF0 hGAll
                (hIBBase p2 _ (hRWLt w hqVal)) ((hG _ hmW).1.mono (e1.trans (e2.trans (e3.trans (eR0.trans (eQ1.trans eQ2))))))
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p2 _ (by dsimp only [DagLayout.pfBase]; omega))
                ((hG _ hmAll).1.mono (e1.trans (e2.trans (e3.trans (eR0.trans (eQ1.trans eQ2)))))) (hEqW.mono eQ2) hEq0
              obtain ⟨p4, eQ4, vQ4, nQ4, scQ4, hT1⟩ := pbTopImpEquiv p3 vQ3 (by omega) (by omega) (hF1.mono eQ3)
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase]; omega)) (hIBBase p3 _ (by dsimp only [DagLayout.pfBase]; omega))
              obtain ⟨p5, eQ5, vQ5, nQ5, scQ5, hT2⟩ := pbTopImpEquiv p4 vQ4 (by omega) (by omega) ((hF2.mono eQ3).mono eQ4)
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase]; omega)) (hIBBase p4 _ (by dsimp only [DagLayout.pfBase]; omega))
              obtain ⟨p6, eQ6, vQ6, nQ6, scQ6, hTr1⟩ := pbEquivTrans p5 vQ5 (by omega) (by omega)
                (hIBBase p5 _ (by dsimp only [DagLayout.pfBase]; omega)) (hIBBase p5 _ (by dsimp only [DagLayout.pfBase]; omega))
                hT2 (hT1.mono eQ5)
              obtain ⟨p7, eQ7, vQ7, nQ7, scQ7, hEqOut⟩ := pbEquivTrans p6 vQ6 (by omega) (by omega)
                (hIBBase p6 _ (by dsimp only [DagLayout.pfBase]; omega))
                ((hG _ hmAll).1.mono (e1.trans (e2.trans (e3.trans (eR0.trans (eQ1.trans (eQ2.trans (eQ3.trans (eQ4.trans (eQ5.trans eQ6))))))))))
                hTr1 (((hEqN.mono eQ4).mono eQ5).mono eQ6)
              exact ⟨p7, eQ1.trans (eQ2.trans (eQ3.trans (eQ4.trans (eQ5.trans (eQ6.trans eQ7))))), vQ7, by omega, by omega, hEqOut⟩
          | and lw rw_ =>
              rw [hg] at hqVal hSubQ
              simp only [InterpGate.valid, Bool.and_eq_true] at hqVal
              dsimp only [substGate, gateToFrege, fregeAnd, FregeFormula.neg, liftFormula] at hSubQ ⊢
              set lF := liftFormula E (wireToFrege M (substWire fwd.gates.length inWires lw))
              set rF := liftFormula E (wireToFrege M (substWire fwd.gates.length inWires rw_))
              have hS1 := mem_allSubforms_imp (mem_allSubforms_self ((lF.imp (rF.imp .falsum)).imp .falsum))
              have hS2 := mem_allSubforms_imp hS1.1
              have hS3 := mem_allSubforms_imp hS2.2
              have hLSub : ∀ ψ ∈ allSubforms lF, ψ ∈ S := fun ψ hψ => hSubQ ψ (hSubTrans hS2.1 hψ)
              have hRSub : ∀ ψ ∈ allSubforms rF, ψ ∈ S := fun ψ hψ => hSubQ ψ (hSubTrans hS3.1 hψ)
              have hmL : lF ∈ S := hSubQ _ hS2.1
              have hmR : rF ∈ S := hSubQ _ hS3.1
              have hmNR : rF.imp .falsum ∈ S := hSubQ _ hS2.2
              have hmLR : lF.imp (rF.imp .falsum) ∈ S := hSubQ _ hS1.1
              have hmAll : (lF.imp (rF.imp .falsum)).imp .falsum ∈ S := hSubQ _ (mem_allSubforms_self _)
              obtain ⟨p1, eQ1, vQ1, nQ1, scQ1, hEqL⟩ := hRWireEq q (Nat.le_of_lt hq) p0 eR0 vR0 hRPrev lw hqVal.1 hLSub (by omega) (by omega)
              obtain ⟨p2, eQ2, vQ2, nQ2, scQ2, hEqR⟩ := hRWireEq q (Nat.le_of_lt hq) p1 (eR0.trans eQ1) vQ1
                (fun j hj => (hRPrev j hj).mono eQ1) rw_ hqVal.2 hRSub (by omega) (by omega)
              obtain ⟨p3, eQ3, vQ3, nQ3, scQ3, hEq0⟩ := pbEquivRefl p2 vQ2 (by omega) (by omega)
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
              let e03 := eQ1.trans (eQ2.trans eQ3)
              have hn0 := hNodeR 0 (by decide); rw [hGetQ, hg] at hn0; simp only [Nat.add_zero, ↓reduceIte] at hn0
              have hn1 := hNodeR 1 (by decide); rw [hGetQ, hg] at hn1; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hn1
              have hn2 := hNodeR 2 (by decide); rw [hGetQ, hg] at hn2; simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hn2
              have hF0 := p3.hasImp_fixed _ _ _ hlt0 hn0
              have hF1 := p3.hasImp_fixed _ _ _ hlt1 hn1
              have hF2 := p3.hasImp_fixed _ _ _ hlt2 hn2
              let eFull := e1.trans (e2.trans (e3.trans (eR0.trans e03)))
              have hGNR : p3.HasImp (nodeOf (rF.imp .falsum)) (nodeOf rF) 0 := by
                have h := (hG _ hmNR).2; dsimp only [GoldenNode] at h; simp only [hmR, hFalsum, and_self, ↓reduceIte] at h
                rw [← h0Eq]; exact h.mono eFull
              have hGLR : p3.HasImp (nodeOf (lF.imp (rF.imp .falsum))) (nodeOf lF) (nodeOf (rF.imp .falsum)) := by
                have h := (hG _ hmLR).2; dsimp only [GoldenNode] at h; simp only [hmL, hmNR, and_self, ↓reduceIte] at h
                exact h.mono eFull
              have hGAll : p3.HasImp (nodeOf ((lF.imp (rF.imp .falsum)).imp .falsum)) (nodeOf (lF.imp (rF.imp .falsum))) 0 := by
                have h := (hG _ hmAll).2; dsimp only [GoldenNode] at h; simp only [hmLR, hFalsum, and_self, ↓reduceIte] at h
                rw [← h0Eq]; exact h.mono eFull
              obtain ⟨p4, eQ4, vQ4, nQ4, scQ4, hEqNR⟩ := pbEquivImp p3 vQ3 (by omega) (by omega) hF0 hGNR
                (hIBBase p3 _ (hRWLt rw_ hqVal.2)) ((hG _ hmR).1.mono eFull)
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmNR).1.mono eFull) (hEqR.mono eQ3) hEq0
              obtain ⟨p5, eQ5, vQ5, nQ5, scQ5, hEqLR⟩ := pbEquivImp p4 vQ4 (by omega) (by omega) (hF1.mono eQ4) (hGLR.mono eQ4)
                (hIBBase p4 _ (hRWLt lw hqVal.1)) ((hG _ hmL).1.mono (eFull.trans eQ4))
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmNR).1.mono (eFull.trans eQ4))
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmLR).1.mono (eFull.trans eQ4))
                (hEqL.mono (eQ2.trans (eQ3.trans eQ4))) hEqNR
              obtain ⟨p6, eQ6, vQ6, nQ6, scQ6, hEqOut⟩ := pbEquivImp p5 vQ5 (by omega) (by omega)
                ((hF2.mono eQ4).mono eQ5) ((hGAll.mono eQ4).mono eQ5)
                (hIBBase p5 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmLR).1.mono (eFull.trans (eQ4.trans eQ5)))
                (hIBBase p5 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p5 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p5 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmAll).1.mono (eFull.trans (eQ4.trans eQ5)))
                hEqLR ((hEq0.mono eQ4).mono eQ5)
              exact ⟨p6, e03.trans (eQ4.trans (eQ5.trans eQ6)), vQ6, by omega, by omega, hEqOut⟩
          | or lw rw_ =>
              rw [hg] at hqVal hSubQ
              simp only [InterpGate.valid, Bool.and_eq_true] at hqVal
              dsimp only [substGate, gateToFrege, fregeOr, FregeFormula.neg, liftFormula] at hSubQ ⊢
              set lF := liftFormula E (wireToFrege M (substWire fwd.gates.length inWires lw))
              set rF := liftFormula E (wireToFrege M (substWire fwd.gates.length inWires rw_))
              have hS1 := mem_allSubforms_imp (mem_allSubforms_self ((lF.imp .falsum).imp rF))
              have hS2 := mem_allSubforms_imp hS1.1
              have hLSub : ∀ ψ ∈ allSubforms lF, ψ ∈ S := fun ψ hψ => hSubQ ψ (hSubTrans hS2.1 hψ)
              have hRSub : ∀ ψ ∈ allSubforms rF, ψ ∈ S := fun ψ hψ => hSubQ ψ (hSubTrans hS1.2 hψ)
              have hmL : lF ∈ S := hSubQ _ hS2.1
              have hmR : rF ∈ S := hSubQ _ hS1.2
              have hmNL : lF.imp .falsum ∈ S := hSubQ _ hS1.1
              have hmAll : (lF.imp .falsum).imp rF ∈ S := hSubQ _ (mem_allSubforms_self _)
              obtain ⟨p1, eQ1, vQ1, nQ1, scQ1, hEqL⟩ := hRWireEq q (Nat.le_of_lt hq) p0 eR0 vR0 hRPrev lw hqVal.1 hLSub (by omega) (by omega)
              obtain ⟨p2, eQ2, vQ2, nQ2, scQ2, hEqR⟩ := hRWireEq q (Nat.le_of_lt hq) p1 (eR0.trans eQ1) vQ1
                (fun j hj => (hRPrev j hj).mono eQ1) rw_ hqVal.2 hRSub (by omega) (by omega)
              obtain ⟨p3, eQ3, vQ3, nQ3, scQ3, hEq0⟩ := pbEquivRefl p2 vQ2 (by omega) (by omega)
                (hIBBase p2 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
              let e03 := eQ1.trans (eQ2.trans eQ3)
              have hn0 := hNodeR 0 (by decide); rw [hGetQ, hg] at hn0; simp only [Nat.add_zero, ↓reduceIte] at hn0
              have hn1 := hNodeR 1 (by decide); rw [hGetQ, hg] at hn1; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hn1
              have hn2 := hNodeR 2 (by decide); rw [hGetQ, hg] at hn2; simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hn2
              have hF0 := p3.hasImp_fixed _ _ _ hlt0 hn0
              have hF1 := p3.hasImp_fixed _ _ _ hlt1 hn1
              have hF2 := p3.hasImp_fixed _ _ _ hlt2 hn2
              let eFull := e1.trans (e2.trans (e3.trans (eR0.trans e03)))
              have hGNL : p3.HasImp (nodeOf (lF.imp .falsum)) (nodeOf lF) 0 := by
                have h := (hG _ hmNL).2; dsimp only [GoldenNode] at h; simp only [hmL, hFalsum, and_self, ↓reduceIte] at h
                rw [← h0Eq]; exact h.mono eFull
              have hGAll : p3.HasImp (nodeOf ((lF.imp .falsum).imp rF)) (nodeOf (lF.imp .falsum)) (nodeOf rF) := by
                have h := (hG _ hmAll).2; dsimp only [GoldenNode] at h; simp only [hmNL, hmR, and_self, ↓reduceIte] at h
                exact h.mono eFull
              obtain ⟨p4, eQ4, vQ4, nQ4, scQ4, hEqNL⟩ := pbEquivImp p3 vQ3 (by omega) (by omega) hF0 hGNL
                (hIBBase p3 _ (hRWLt lw hqVal.1)) ((hG _ hmL).1.mono eFull)
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 0 (by dsimp only [DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase]; omega))
                (hIBBase p3 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmNL).1.mono eFull) (hEqL.mono (eQ2.trans eQ3)) hEq0
              obtain ⟨p5, eQ5, vQ5, nQ5, scQ5, hEqOr⟩ := pbEquivImp p4 vQ4 (by omega) (by omega) (hF1.mono eQ4) (hGAll.mono eQ4)
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmNL).1.mono (eFull.trans eQ4))
                (hIBBase p4 _ (hRWLt rw_ hqVal.2)) ((hG _ hmR).1.mono (eFull.trans eQ4))
                (hIBBase p4 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmAll).1.mono (eFull.trans eQ4))
                hEqNL (hEqR.mono (eQ3.trans eQ4))
              obtain ⟨p6, eQ6, vQ6, nQ6, scQ6, hT2⟩ := pbTopImpEquiv p5 vQ5 (by omega) (by omega) ((hF2.mono eQ4).mono eQ5)
                (hIBBase p5 _ (by dsimp only [DagLayout.pfBase]; omega)) (hIBBase p5 _ (by dsimp only [DagLayout.pfBase]; omega))
              obtain ⟨p7, eQ7, vQ7, nQ7, scQ7, hEqOut⟩ := pbEquivTrans p6 vQ6 (by omega) (by omega)
                (hIBBase p6 _ (by dsimp only [DagLayout.pfBase]; omega)) ((hG _ hmAll).1.mono (eFull.trans (eQ4.trans (eQ5.trans eQ6))))
                hT2 (hEqOr.mono eQ6)
              exact ⟨p7, e03.trans (eQ4.trans (eQ5.trans (eQ6.trans eQ7))), vQ7, by omega, by omega, hEqOut⟩
        obtain ⟨p1, eQ, vQ, nQ, scQ, hEqQ⟩ := hStepQ
        refine ⟨p1, eR0.trans eQ, vQ,
          Nat.le_trans nQ (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right nR0 360),
          Nat.le_trans scQ (by rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_right scR0 270), fun j hj => ?_⟩
        by_cases hlt : j < q
        · exact (hRPrev j hlt).mono eQ
        · have heq : j = q := by omega
          subst heq; exact hEqQ
  obtain ⟨pb4, e4, v4, n4, sc4, hREqAll⟩ := hRPhase V_R (Nat.le_refl _)
  -- Step 5: emit `.fR (rNodeIdx R instSize s)` and transport via `hRWireEq` to `verOut`!
  obtain ⟨pb5, e5, v5, n5, sc5, hEqOut⟩ := hRWireEq V_R (Nat.le_refl _) pb4 e4 v4 hREqAll
    (R.verifier instSize).output (R.verifier_wf instSize).1 (hCOut0 ▸ hVerSub) (by omega) (by omega)
  obtain ⟨pb6, iFR, e6, v6, n6, sc6, hFR⟩ := pbEmit pb5 v5 (by omega) (.fR (DagLayout.rNodeIdx R instSize s)) rfl
  obtain ⟨ab, _, iAB, _, hImpAB, _, _, _, hStepAB, _⟩ := hEqOut
  obtain ⟨pb7, idx, e7, v7, n7, sc7, hVer⟩ := pbMP pb6 v6 (by omega) (hImpAB.mono e6) hFR (hStepAB.mono e6)
  rw [← hCOut0] at hVer
  exact ⟨pb7, idx, e4.trans (e5.trans (e6.trans e7)), v7, by omega, by omega, hVer⟩

/-- Phase B4: prove `nodeOf (liftFormula E (wireToFrege C.gates.length (C.outputs.getD 0 (.const false))))`
from `.fR (rNodeIdx R instSize s)` by composing Steps 1, 2–3, and 4–5. -/
private theorem phaseB4_verOut {nA nB nZ instSize K E : Nat} {R : CircuitTFNP} {s : Nat}
    (fwd : MultiCircuit (nA + nB + nZ) instSize) (hfwd : fwd.WellFormed)
    (bwd : MultiCircuit ((nA + nB + nZ) + R.outLen instSize) K)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (hFalsum : .falsum ∈ S)
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (y : Assignment nB)
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (h5Fwd : 5 * fwd.gates.length ≤ 4 * s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hGateSub : ∀ φ ∈ gateEquivHyps (efTFNPCombined R instSize fwd bwd).gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ S)
    (hVerSub : ∀ ψ ∈ allSubforms (liftFormula E (wireToFrege (efTFNPCombined R instSize fwd bwd).gates.length
      ((efTFNPCombined R instSize fwd bwd).outputs.getD 0 (.const false)))), ψ ∈ S)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + (efTFNPCombined R instSize fwd bwd).gates.length) + E) → Nat)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hFwdCh : pb0.fwdChild = fwdChildAt fwd s activeX activeZ y)
    (hG : ∀ φ ∈ S, GoldenNode S (efTFNPCombined R instSize fwd bwd).gates extDefs activeX activeZ y pb0 nodeOf φ)
    (hN : pb0.pfNodes.length + (380 * fwd.gates.length + 185 * instSize + 80 * R.outLen instSize +
      360 * (R.verifier instSize).gates.length + 80) ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + (280 * fwd.gates.length + 140 * instSize + 60 * R.outLen instSize +
      270 * (R.verifier instSize).gates.length + 60) ≤ dagBudgetConst * (s * s)) :
    PBStep pb0
      (380 * fwd.gates.length + 185 * instSize + 80 * R.outLen instSize + 360 * (R.verifier instSize).gates.length + 80)
      (280 * fwd.gates.length + 140 * instSize + 60 * R.outLen instSize + 270 * (R.verifier instSize).gates.length + 60)
      (nodeOf (liftFormula E (wireToFrege (efTFNPCombined R instSize fwd bwd).gates.length
        ((efTFNPCombined R instSize fwd bwd).outputs.getD 0 (.const false))))) := by
  obtain ⟨pb1, e1, v1, n1, sc1, hFwdEq⟩ := phaseB4_step1_fwd fwd hfwd bwd S hFalsum extDefs
    activeX activeZ y hXLen hZLen h5Fwd hXMem hZMem hGateSub nodeOf pb0 hv0 hFwdCh hG
    (by omega) (by omega)
  obtain ⟨pb3, e23, v3, n23, sc23, hUEq3, hYNeg3⟩ := phaseB4_step23_uy fwd hfwd bwd S hFalsum extDefs
    activeX activeZ y hXLen hZLen h5Fwd hXMem hZMem hGateSub nodeOf pb1 v1 (by rw [e1.2.1, hFwdCh])
    (goldenNode_mono e1 hG) hFwdEq (by omega) (by omega)
  obtain ⟨pb7, idx, e45, v7, n45, sc45, hVer⟩ := phaseB4_step45_rOut fwd bwd S hFalsum extDefs
    activeX activeZ y hGateSub hVerSub nodeOf pb3 v3 (goldenNode_mono (e1.trans e23) hG)
    hUEq3 hYNeg3 (by omega) (by omega)
  exact ⟨pb7, idx, e1.trans (e23.trans e45), v7, by omega, by omega, hVer⟩

/-- `flatMap litCloseOne` is closed under `litCloseOne` (`IsLitClosed`). -/
private theorem isLitClosed_flatMap_litCloseOne {N : Nat} (xs : List (FregeFormula N)) :
    IsLitClosed (xs.flatMap litCloseOne) := by
  intro φ hφ
  obtain ⟨ψ, hψ, hφψ⟩ := List.mem_flatMap.mp hφ
  have hsub : ∀ χ ∈ litCloseOne φ, χ ∈ litCloseOne ψ := by
    rcases ψ with v | _ | ⟨a, b⟩
    · simp only [litCloseOne, List.mem_singleton] at hφψ; subst hφψ; exact fun _ h => h
    · simp only [litCloseOne, List.mem_singleton] at hφψ; subst hφψ; exact fun _ h => h
    · rcases a with v | _ | ⟨a1, a2⟩ <;> rcases b with _ | _ | ⟨_, _⟩ <;>
        try (simp only [litCloseOne, List.mem_singleton] at hφψ; subst hφψ; exact fun _ h => h)
      · simp only [litCloseOne, List.mem_cons, List.not_mem_nil, or_false] at hφψ
        rcases hφψ with rfl | rfl | rfl <;> intro χ hχ <;>
          simp only [litCloseOne, List.mem_cons, List.not_mem_nil, or_false] at hχ ⊢ <;> tauto
      · rcases a1 with v | _ | ⟨_, _⟩ <;> rcases a2 with _ | _ | ⟨_, _⟩ <;>
          try (simp only [litCloseOne, List.mem_singleton] at hφψ; subst hφψ; exact fun _ h => h)
        simp only [litCloseOne, List.mem_cons, List.not_mem_nil, or_false] at hφψ
        rcases hφψ with rfl | rfl | rfl | rfl <;> intro χ hχ <;>
          simp only [litCloseOne, List.mem_cons, List.not_mem_nil, or_false] at hχ ⊢ <;> tauto
  intro χ hχ
  exact List.mem_flatMap.mpr ⟨ψ, hψ, hsub χ hχ⟩

/-- Uniform length bound for `List.flatMap`. -/
private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ B) : (xs.flatMap f).length ≤ B * xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := h a List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      rw [Nat.mul_succ]; omega

/-- Opaque-list wrapper bundling `IsLitClosed`, `IsKeySorted`, membership, and the `≤ 4 * xs.length`
size bound for `topoSort base (xs.flatMap litCloseOne)` without a `let`-redex in the conclusion. -/
private theorem topoSort_litClose_spec {N : Nat} (base : Nat) (xs : List (FregeFormula N)) :
    IsLitClosed (topoSort base (xs.flatMap litCloseOne)) ∧
    IsKeySorted base (topoSort base (xs.flatMap litCloseOne)) ∧
    (∀ φ ∈ xs, φ ∈ topoSort base (xs.flatMap litCloseOne)) ∧
    (topoSort base (xs.flatMap litCloseOne)).length ≤ 4 * xs.length :=
  ⟨fun φ hφ ψ hψ => (mem_topoSort_iff base ψ _).mpr
      (isLitClosed_flatMap_litCloseOne xs φ ((mem_topoSort_iff base φ _).mp hφ) ψ hψ),
    topoSort_sorted base _,
    fun φ hφ => (mem_topoSort_iff base φ _).mpr (List.mem_flatMap.mpr ⟨φ, hφ, mem_litCloseOne_self φ⟩),
    Nat.le_trans (topoSort_len_le base _) (flatMap_length_le xs litCloseOne 4 fun φ _ => litCloseOne_len_le φ)⟩

/-- `wireToFrege` has `formSize ≤ 3`. -/
private theorem formSize_wireToFrege {N : Nat} (M : Nat) (w : InterpWire N) :
    formSize (wireToFrege M w) ≤ 3 := by
  rcases w with (_ | _) | ⟨_, (_ | _)⟩ | idx
  · dsimp only [wireToFrege, formSize]; omega
  · dsimp only [wireToFrege, fregeTop, formSize]; omega
  · dsimp only [wireToFrege, FregeFormula.neg, formSize]; omega
  · dsimp only [wireToFrege, formSize]; omega
  · dsimp only [wireToFrege]; split_ifs <;> (dsimp only [formSize]; omega)

/-- `gateToFrege` has `formSize ≤ 14`. -/
private theorem formSize_gateToFrege {N : Nat} (M : Nat) (g : InterpGate N) :
    formSize (gateToFrege M g) ≤ 14 := by
  cases g with
  | not u =>
      have h1 := formSize_wireToFrege M u
      dsimp only [gateToFrege, FregeFormula.neg, formSize]; omega
  | and l r =>
      have h1 := formSize_wireToFrege M l; have h2 := formSize_wireToFrege M r
      dsimp only [gateToFrege, fregeAnd, FregeFormula.neg, formSize]; omega
  | or l r =>
      have h1 := formSize_wireToFrege M l; have h2 := formSize_wireToFrege M r
      dsimp only [gateToFrege, fregeOr, FregeFormula.neg, formSize]; omega

/-- Every gate-equivalence hypothesis in `gateEquivHyps cGates` has `formSize ≤ 40`. -/
private theorem formSize_gateEquivHyp {N : Nat} (cGates : List (InterpGate N))
    (φ : FregeFormula (N + cGates.length)) (hφ : φ ∈ gateEquivHyps cGates) :
    formSize φ ≤ 40 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ
  have hg := formSize_gateToFrege cGates.length cGates[k.val]
  dsimp only [fregeIff, fregeAnd, FregeFormula.neg, formSize]; omega

/-- Phase B1b loop: convert proven compiled `A`-clause nodes into `HasStep` proofs of the
corresponding lifted `A`-clause formulas in `S`. -/
private theorem deriveAClausesLoop {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hLit : IsLitClosed S) (hFalsum : .falsum ∈ S)
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXLen : activeX.length ≤ s) (hZLen : activeZ.length ≤ s)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (y : Assignment nB) (z : Assignment nZ)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E) → Nat)
    (gs : List (AGateDesc nZ)) (hZGs : activeZ.length ≤ gs.length)
    (cs : CNF (nA + nB + nZ))
    (hcsA : ∀ c ∈ cs, isAClause nA nB nZ c = true)
    (hcsMem : ∀ c ∈ cs, liftFormula E (liftClause (R.outLen instSize) M c) ∈ S)
    (hLenS : (compileClausesAList S s activeX activeZ gs cs).1.length ≤ s)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hACh : ∀ i, i < (compileClausesAList S s activeX activeZ gs cs).1.length →
      pb0.aChild i = ((compileClausesAList S s activeX activeZ gs cs).1.getD i (.fixed 1 1)).evalChildren z)
    (hNodes : ∀ u ∈ (compileClausesAList S s activeX activeZ gs cs).2, ∃ idx, pb0.HasStep idx u)
    (hN : pb0.pfNodes.length + (210 * S.length + 12) * cs.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + (155 * S.length + 12) * cs.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + (210 * S.length + 12) * cs.length ∧
      pb.steps.length ≤ pb0.steps.length + (155 * S.length + 12) * cs.length ∧
      ∀ c ∈ cs, ∃ idx, pb.HasStep idx (nodeOf (liftFormula E (liftClause (R.outLen instSize) M c))) := by
  induction cs generalizing gs pb0 with
  | nil => exact ⟨pb0, DagPB.Ext.refl pb0, hv0, by simp, by simp, fun _ h => by cases h⟩
  | cons c rest ih =>
      dsimp only [compileClausesAList] at hLenS hACh hNodes ⊢
      set r1 := compileClauseA S s activeX activeZ gs c
      set r2 := compileClausesAList S s activeX activeZ r1.1 rest
      have hP1 := compileClauseA_prefix S s activeX activeZ gs c
      have hP2 := compileClausesAList_prefix S s activeX activeZ r1.1 rest
      have hDecLe : decPrefixLen S c ≤ S.length := decPrefixLen_le_card S c
      have hMulN : (210 * S.length + 12) * (rest.length + 1) =
          (210 * S.length + 12) * rest.length + (210 * S.length + 12) := Nat.mul_succ _ _
      have hMulS : (155 * S.length + 12) * (rest.length + 1) =
          (155 * S.length + 12) * rest.length + (155 * S.length + 12) := Nat.mul_succ _ _
      simp only [List.length_cons] at hN hS
      rw [hMulN] at hN; rw [hMulS] at hS
      have hACh1 : ∀ i, i < r1.1.length → pb0.aChild i = (r1.1.getD i (.fixed 1 1)).evalChildren z := fun i hi => by
        rw [hACh i (Nat.lt_of_lt_of_le hi hP2.1), hP2.2.1 i hi]
      obtain ⟨p1, e1, v1, n1, sc1, hEq1⟩ := equivCompileClauseA S hLit hFalsum cGates extDefs
        activeX activeZ hXLen hZLen hXMem hZMem y z nodeOf gs hZGs c
        (hcsA c List.mem_cons_self) (hcsMem c List.mem_cons_self)
        (Nat.le_trans hP2.1 hLenS) pb0 hv0 hG hACh1 (by omega) (by omega)
      obtain ⟨iU, hU⟩ := hNodes r1.2 List.mem_cons_self
      obtain ⟨ab, _, iAB, _, hImpAB, _, _, _, hStepAB, _⟩ := hEq1
      obtain ⟨p2, iC, e2, v2, n2, sc2, hC⟩ := pbMP p1 v1 (by omega) hImpAB (hU.mono e1) hStepAB
      have e02 : pb0.Ext p2 := e1.trans e2
      have hG2 : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y p2 nodeOf φ := fun φ hφ => by
        have h := hG φ hφ; refine ⟨h.1.mono e02, ?_⟩
        cases φ with
        | falsum => exact h.2
        | var _ => exact h.2
        | imp a b =>
            dsimp only [GoldenNode] at h ⊢
            by_cases hab : a ∈ S ∧ b ∈ S
            · simp only [hab, and_self, ↓reduceIte] at h ⊢; exact h.2.mono e02
            · simp only [hab, ↓reduceIte] at h ⊢; exact h.2
      obtain ⟨p3, e3, v3, n3, sc3, hRest⟩ := ih r1.1 (Nat.le_trans hZGs hP1.1)
        (fun d hd => hcsA d (List.mem_cons_of_mem c hd))
        (fun d hd => hcsMem d (List.mem_cons_of_mem c hd))
        hLenS p2 v2 hG2
        (fun i hi => by rw [e02.1]; exact hACh i hi)
        (fun u hu => let ⟨idx, hIdx⟩ := hNodes u (List.mem_cons_of_mem r1.2 hu); ⟨idx, hIdx.mono e02⟩)
        (by omega) (by omega)
      refine ⟨p3, e02.trans e3, v3, ?_, ?_, fun d hd => ?_⟩
      · simp only [List.length_cons, hMulN]; omega
      · simp only [List.length_cons, hMulS]; omega
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨iC, hC.mono e3⟩
        · exact hRest d hd'

/-- Phase B2 loop: derive `HasStep` proofs for every satisfied `B`-clause in `cs`. -/
private theorem deriveBClausesLoop {nA nB nZ instSize M E : Nat} {R : CircuitTFNP} {s : Nat}
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hLit : IsLitClosed S) (hFalsum : .falsum ∈ S)
    (cGates : List (InterpGate ((nA + nB + nZ) + R.outLen instSize)))
    (extDefs : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ)) (hZLen : activeZ.length ≤ s)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (y : Assignment nB) (z : Assignment nZ)
    (nodeOf : FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E) → Nat)
    (pb0 : DagPB R instSize s) (hv0 : pb0.Valid)
    (hG : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y pb0 nodeOf φ)
    (hZCh : ∀ (j : Nat) (hj : j < activeZ.length), pb0.aChild j = (1, if z activeZ[j] then 1 else 0))
    (cs : CNF (nA + nB + nZ))
    (hcsB : ∀ c ∈ cs, isBClause nA nB nZ c = true)
    (hcsMem : ∀ c ∈ cs, liftFormula E (liftClause (R.outLen instSize) M c) ∈ S)
    (hSat : ∀ c ∈ cs, c.eval (splitAssign (fun _ => false) y z) = true)
    (hN : pb0.pfNodes.length + (56 + 2 * S.length) * cs.length ≤ dagBudgetConst * (s * s))
    (hS : pb0.steps.length + (42 + 2 * S.length) * cs.length ≤ dagBudgetConst * (s * s)) :
    ∃ pb, pb0.Ext pb ∧ pb.Valid ∧
      pb.pfNodes.length ≤ pb0.pfNodes.length + (56 + 2 * S.length) * cs.length ∧
      pb.steps.length ≤ pb0.steps.length + (42 + 2 * S.length) * cs.length ∧
      ∀ c ∈ cs, ∃ idx, pb.HasStep idx (nodeOf (liftFormula E (liftClause (R.outLen instSize) M c))) := by
  induction cs generalizing pb0 with
  | nil => exact ⟨pb0, DagPB.Ext.refl pb0, hv0, by simp, by simp, fun _ h => by cases h⟩
  | cons c rest ih =>
      have hDecLe : decPrefixLen S c ≤ S.length := decPrefixLen_le_card S c
      have hMulN : (56 + 2 * S.length) * (rest.length + 1) =
          (56 + 2 * S.length) * rest.length + (56 + 2 * S.length) := Nat.mul_succ _ _
      have hMulS : (42 + 2 * S.length) * (rest.length + 1) =
          (42 + 2 * S.length) * rest.length + (42 + 2 * S.length) := Nat.mul_succ _ _
      simp only [List.length_cons] at hN hS
      rw [hMulN] at hN; rw [hMulS] at hS
      obtain ⟨p1, iC, e1, v1, n1, sc1, hC⟩ := deriveBClause S hLit hFalsum cGates extDefs
        activeX activeZ hZLen hZMem y z nodeOf pb0 hv0 hG hZCh c
        (hcsB c List.mem_cons_self) (hcsMem c List.mem_cons_self) (hSat c List.mem_cons_self)
        (by omega) (by omega)
      have hG1 : ∀ φ ∈ S, GoldenNode S cGates extDefs activeX activeZ y p1 nodeOf φ := fun φ hφ => by
        have h := hG φ hφ; refine ⟨h.1.mono e1, ?_⟩
        cases φ with
        | falsum => exact h.2
        | var _ => exact h.2
        | imp a b =>
            dsimp only [GoldenNode] at h ⊢
            by_cases hab : a ∈ S ∧ b ∈ S
            · simp only [hab, and_self, ↓reduceIte] at h ⊢; exact h.2.mono e1
            · simp only [hab, ↓reduceIte] at h ⊢; exact h.2
      obtain ⟨p2, e2, v2, n2, sc2, hRest⟩ := ih p1 v1 hG1
        (fun j hj => by rw [e1.1]; exact hZCh j hj)
        (fun d hd => hcsB d (List.mem_cons_of_mem c hd))
        (fun d hd => hcsMem d (List.mem_cons_of_mem c hd))
        (fun d hd => hSat d (List.mem_cons_of_mem c hd))
        (by omega) (by omega)
      refine ⟨p2, e1.trans e2, v2, ?_, ?_, fun d hd => ?_⟩
      · simp only [List.length_cons, hMulN]; omega
      · simp only [List.length_cons, hMulS]; omega
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨iC, hC.mono e2⟩
        · exact hRest d hd'

/-- B-side reduction helper with abstract `S`, `activeX`, `activeZ`, `aGates`, and `s0`:
executes Phases B0–B6 and emits a valid witness for `(concreteEFTFNPCanonPair R).verifierB m`. -/
private theorem splitReduce_B_side {nA nB nZ : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (π : EFTFNPProof R F.toCNF)
    (s0 : Nat)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen π.instSize +
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length) + π.soundDeriv.extCount)))
    (hSortedS : IsKeySorted ((nA + nB + nZ) + R.outLen π.instSize) S)
    (hLitS : IsLitClosed S) (hFalsumS : .falsum ∈ S)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (aGates : List (AGateDesc nZ))
    (hZPrefA : activeZ.length ≤ aGates.length ∧
      ∀ (j : Nat) (hj : j < activeZ.length), aGates.getD j (.fixed 1 1) = .zBit activeZ[j])
    (haGatesPref : ∀ i, i < (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).1.length →
      aGates.getD i (.fixed 1 1) = (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).1.getD i (.fixed 1 1))
    (haGatesLast : aGates.getD s0 (.fixed 1 1) = .fixed 1 (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).2)
    (hgs2LtS : (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).1.length ≤ s0)
    (hGateSub : ∀ φ ∈ gateEquivHyps (efTFNPCombined R π.instSize π.fwd π.bwd).gates,
      ∀ ψ ∈ allSubforms (liftFormula π.soundDeriv.extCount φ), ψ ∈ S)
    (hVerSub : ∀ ψ ∈ allSubforms (liftFormula π.soundDeriv.extCount
      (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
        ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD 0 (.const false)))), ψ ∈ S)
    (hExtCl : ∀ i (hi : i < π.soundDeriv.extCount),
      FregeFormula.var ⟨(nA + nB + nZ) + R.outLen π.instSize +
        (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length + i, by omega⟩ ∈ S →
      π.soundDeriv.extDefs.getD i .falsum ∈ S)
    (hClMemS : ∀ c ∈ F.toCNF,
      liftFormula π.soundDeriv.extCount
        (liftClause (R.outLen π.instSize) (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length c) ∈ S)
    (hTplS : ∀ φ ∈ collectStepsTemplates π.soundDeriv.extDefs [] π.soundDeriv.steps, φ ∈ S)
    (hSpineS : ∀ φ ∈ disjSpine (((List.finRange F.toCNF.length).map fun i =>
      (liftFormula π.soundDeriv.extCount
        (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD (1 + i.val) (.const false))),
       liftFormula π.soundDeriv.extCount
        (liftClause (R.outLen π.instSize) (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          F.toCNF[i.val]))).map fun p => fregeAnd p.1 p.2.neg), φ ∈ S)
    (hDisjS : ∀ p ∈ ((List.finRange F.toCNF.length).map fun i =>
      (liftFormula π.soundDeriv.extCount
        (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD (1 + i.val) (.const false))),
       liftFormula π.soundDeriv.extCount
        (liftClause (R.outLen π.instSize) (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          F.toCNF[i.val]))), ∀ φ ∈ goalDisjunctNodes p.1 p.2, φ ∈ S)
    (hSBounds : activeX.length ≤ S.length ∧ activeZ.length ≤ S.length ∧
      S.length ≤ s0 ∧ 40 ≤ s0 ∧
      F.clausesA.length * S.length ≤ s0 ∧ F.clausesA.length ≤ s0 ∧ F.clausesB.length ≤ s0 ∧
      F.toCNF.length ≤ s0 ∧ 2 * π.fwd.gates.length ≤ s0 ∧ π.instSize ≤ s0 ∧
      R.outLen π.instSize ≤ s0 ∧ (R.verifier π.instSize).gates.length ≤ s0 ∧
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length ≤ s0 ∧
      π.soundDeriv.steps.length ≤ s0)
    (z : Assignment nZ) (y : Assignment nB) (hy : F.evalB y z = true) :
    ∃ wB : Assignment ((concreteEFTFNPCanonPair R).witnessLenB (encodeSliceLen π.instSize s0)),
      ((concreteEFTFNPCanonPair R).verifierB (encodeSliceLen π.instSize s0)).eval
        (concatAssign wB ((mkEncCircuit (s0 + 1) (encodeSliceLen π.instSize s0) aGates).evalAssign z)) = true := by
  let N0 := nA + nB + nZ
  let instSize := π.instSize
  let W_R := R.outLen instSize
  let K := F.toCNF.length
  let C := efTFNPCombined R instSize π.fwd π.bwd
  let M := C.gates.length
  let E := π.soundDeriv.extCount
  let L := π.soundDeriv.steps.length
  let V_R := (R.verifier instSize).gates.length
  let s := s0 + 1
  let m := encodeSliceLen instSize s0
  let gs0 := activeZ.map AGateDesc.zBit
  let resA := compileClausesAList S s activeX activeZ gs0 F.clausesA
  let resConj := conjNodesA s resA.1 resA.2
  let finalOut := resConj.2
  let verOut := wireToFrege M (C.outputs.getD 0 (.const false))
  let goalPairs := (List.finRange K).map fun i =>
    (liftFormula E (wireToFrege M (C.outputs.getD (1 + i.val) (.const false))),
     liftFormula E (liftClause W_R M F.toCNF[i.val]))
  obtain ⟨hXL, hZL, hSL, h40, hFAS, hFAL, hFBL, hKL, hFwdL, hInstL, hWRL, hVRL, hML, hLL⟩ := hSBounds
  have hsPos : 0 < s := Nat.succ_pos s0
  have h8s : 8 * (s * s) ≤ m := eight_sq_le_encodeSliceLen instSize s0
  have hgs0Len : gs0.length = activeZ.length := by simp [gs0]
  have hP1 := compileClausesAList_prefix S s activeX activeZ gs0 F.clausesA
  have hP2 := conjNodesA_prefix s resA.1 resA.2 hP1.2.2.2
  have hgs2LtS' : resConj.1.length ≤ s0 := hgs2LtS
  have hML' : C.gates.length ≤ s0 := hML
  let pbInit : DagPB R instSize s :=
    { aChild := fun i => (aGates.getD i (.fixed 1 1)).evalChildren z
      fwdChild := fwdChildAt π.fwd s activeX activeZ y
      pfNodes := []
      steps := [] }
  have hGateCl : ∀ k (hk : k < M),
      FregeFormula.var ⟨N0 + W_R + k, by dsimp only [M, C, N0, W_R, instSize] at hk ⊢; omega⟩ ∈ S →
      liftFormula E (gateToFrege M (C.gates.getD k (.not (.const false)))) ∈ S := fun k hk _ => by
    have hk' : k < C.gates.length := hk
    have hMem : fregeIff (.var ⟨N0 + W_R + k, by dsimp only [M, C, N0, W_R, instSize] at hk ⊢; omega⟩) (gateToFrege M C.gates[k]) ∈ gateEquivHyps C.gates :=
      List.mem_map.mpr ⟨⟨k, hk'⟩, List.mem_finRange _, rfl⟩
    have hS1 := mem_allSubforms_imp (mem_allSubforms_self
      (liftFormula E (fregeIff (.var ⟨N0 + W_R + k, by dsimp only [M, C, N0, W_R, instSize] at hk ⊢; omega⟩) (gateToFrege M C.gates[k]))))
    have hS2 := mem_allSubforms_imp hS1.1
    have hS4 := mem_allSubforms_imp hS2.1
    have hIn := hGateSub _ hMem _ hS4.2
    have hget : C.gates.getD k (.not (.const false)) = C.gates[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    rw [hget]; exact hIn
  let resAlloc := allocActiveNodes S C.gates π.soundDeriv.extDefs activeX activeZ y pbInit
  have hAlloc := allocActiveNodes_spec S hSortedS (by omega) (by omega) C.gates rfl
    (efTFNPCombined_wf π.fwd_wf π.bwd_wf).2 π.soundDeriv.extDefs π.soundDeriv.extLen
    π.soundDeriv.extValid activeX activeZ y (by omega) (by omega) hXMem hZMem hGateCl hExtCl pbInit rfl rfl
  set pb0 := resAlloc.1
  set nodeOf := getMemo resAlloc.2
  have hv0 : pb0.Valid := hAlloc.1
  have haCh0 : pb0.aChild = pbInit.aChild := hAlloc.2.1
  have hfCh0 : pb0.fwdChild = fwdChildAt π.fwd s activeX activeZ y := hAlloc.2.2.1
  have hN0 : pb0.pfNodes.length ≤ S.length := hAlloc.2.2.2.1
  have hS0 : pb0.steps.length = 0 := hAlloc.2.2.2.2.1
  have hG0 : ∀ φ ∈ S, GoldenNode S C.gates π.soundDeriv.extDefs activeX activeZ y pb0 nodeOf φ :=
    hAlloc.2.2.2.2.2
  have hGExt : ∀ {p : DagPB R instSize s}, pb0.Ext p → ∀ φ ∈ S,
      GoldenNode S C.gates π.soundDeriv.extDefs activeX activeZ y p nodeOf φ := fun he φ hφ => by
    have h := hG0 φ hφ; refine ⟨h.1.mono he, ?_⟩
    cases φ with
    | falsum => exact h.2
    | var _ => exact h.2
    | imp a b =>
        dsimp only [GoldenNode] at h ⊢
        by_cases hab : a ∈ S ∧ b ∈ S
        · simp only [hab, and_self, ↓reduceIte] at h ⊢; exact h.2.mono he
        · simp only [hab, ↓reduceIte] at h ⊢; exact h.2
  -- Budget arithmetic (`s ≥ 41 → 40 * s ≤ s * s`).
  have hss : 40 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
  have hFBS : F.clausesB.length * S.length ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
  have hBud : 2 * (s * s) + 1600 * s + 200 < dagBudgetConst * (s * s) := by
    dsimp only [dagBudgetConst]; omega
  -- Phase B1: emit `.fA`, unwrap `finalOut`, peel `conjNodesA`, and bridge every `A`-clause.
  obtain ⟨pb1a, iFA, e1a, v1a, n1a, sc1a, hFA⟩ := pbEmit pb0 hv0 (by omega) (.fA (DagLayout.aOutNode s)) rfl
  obtain ⟨pb1b, iTop, e1b, v1b, n1b, sc1b, hTop⟩ := pbTop pb1a v1a (by omega) (by omega)
  have hImpLast : pb1b.HasImp (DagLayout.aOutNode s) 1 finalOut := by
    have hCh : pb1b.aChild (s - 1) = (1, finalOut) := by
      rw [(e1a.trans e1b).1, haCh0]; dsimp only [pbInit, s]; rw [Nat.add_sub_cancel, haGatesLast]; rfl
    have hOutEq : DagLayout.aGateNode s (s - 1) = DagLayout.aOutNode s := by
      dsimp only [DagLayout.aGateNode, DagLayout.aOutNode, s]; omega
    rw [← hOutEq]
    exact pb1b.hasImp_aGate (s - 1) 1 finalOut (by omega) hCh
      (by dsimp only [DagLayout.aGateNode]; omega)
      (by
        have h1 := hP2.2.2
        have h2 : (conjNodesA s resA.1 resA.2).1.length ≤ s0 := hgs2LtS
        dsimp only [DagLayout.aGateNode, s, finalOut, resConj] at h1 h2 ⊢; omega)
  obtain ⟨pb1c, iFin, e1c, v1c, n1c, sc1c, hFin⟩ :=
    pbMP pb1b v1b (by omega) hImpLast hTop (hFA.mono e1b)
  have e01c : pb0.Ext pb1c := e1a.trans (e1b.trans e1c)
  have hResA2Len : resA.2.length = F.clausesA.length := hP1.2.2.1
  obtain ⟨pb1d, e1d, v1d, n1d, sc1d, hPeeled⟩ := peelConjNodesA z resA.1 resA.2 hP1.2.2.2
    (by exact Nat.le_trans hgs2LtS' (Nat.le_succ s0)) pb1c v1c
    (fun i hi => by rw [e01c.1, haCh0]; dsimp only [pbInit]; rw [haGatesPref i hi])
    hFin (by rw [hResA2Len]; omega) (by rw [hResA2Len]; omega)
  have e01d : pb0.Ext pb1d := e01c.trans e1d
  have hMulA1 : (210 * S.length + 12) * F.clausesA.length ≤ 210 * s + 12 * s := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S.length F.clausesA.length]
    have h1 : 210 * (F.clausesA.length * S.length) ≤ 210 * s := Nat.mul_le_mul_left 210 (by omega)
    have h2 : 12 * F.clausesA.length ≤ 12 * s := Nat.mul_le_mul_left 12 (by omega)
    omega
  have hMulA2 : (155 * S.length + 12) * F.clausesA.length ≤ 155 * s + 12 * s := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S.length F.clausesA.length]
    have h1 : 155 * (F.clausesA.length * S.length) ≤ 155 * s := Nat.mul_le_mul_left 155 (by omega)
    have h2 : 12 * F.clausesA.length ≤ 12 * s := Nat.mul_le_mul_left 12 (by omega)
    omega
  obtain ⟨pb1, e1e, v1, n1, sc1, hAClauses⟩ := deriveAClausesLoop S hLitS hFalsumS C.gates
    π.soundDeriv.extDefs activeX activeZ (by omega) (by omega) hXMem hZMem y z nodeOf gs0
    (by rw [hgs0Len]) F.clausesA F.onlyXZ
    (fun c hc => hClMemS c (List.mem_append_left _ hc)) (Nat.le_trans hP2.1 (Nat.le_trans hgs2LtS' (Nat.le_succ s0)))
    pb1d v1d (hGExt e01d)
    (fun i hi => by
      rw [e01d.1, haCh0]; dsimp only [pbInit]
      rw [haGatesPref i (Nat.lt_of_lt_of_le hi hP2.1), hP2.2.1 i hi])
    hPeeled (by omega) (by omega)
  have e01 : pb0.Ext pb1 := e01d.trans e1e
  -- Phase B2: derive every satisfied `B`-clause in `F.clausesB`.
  have hMulB1 : (56 + 2 * S.length) * F.clausesB.length ≤ 56 * s + 2 * (s * s) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S.length F.clausesB.length]
    have h1 : 56 * F.clausesB.length ≤ 56 * s := Nat.mul_le_mul_left 56 (by omega)
    have h2 : 2 * (F.clausesB.length * S.length) ≤ 2 * (s * s) := Nat.mul_le_mul_left 2 hFBS
    omega
  have hMulB2 : (42 + 2 * S.length) * F.clausesB.length ≤ 42 * s + 2 * (s * s) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm S.length F.clausesB.length]
    have h1 : 42 * F.clausesB.length ≤ 42 * s := Nat.mul_le_mul_left 42 (by omega)
    have h2 : 2 * (F.clausesB.length * S.length) ≤ 2 * (s * s) := Nat.mul_le_mul_left 2 hFBS
    omega
  obtain ⟨pb2, e2, v2, n2, sc2, hBClauses⟩ := deriveBClausesLoop S hLitS hFalsumS C.gates
    π.soundDeriv.extDefs activeX activeZ (by omega) hZMem y z nodeOf pb1 v1 (hGExt e01)
    (fun j hj => by rw [e01.1, haCh0]; dsimp only [pbInit]; rw [hZPrefA.2 j hj]; rfl)
    F.clausesB F.onlyYZ (fun c hc => hClMemS c (List.mem_append_right _ hc))
    (fun c hc => List.all_eq_true.mp hy c hc) (by omega) (by omega)
  have e02 : pb0.Ext pb2 := e01.trans e2
  -- Phase B3: derive all gate-equivalence hypotheses of `C`.
  obtain ⟨pb3, e3, v3, n3, sc3, hGateHyps⟩ := phaseB3_gateEquivHyps C.gates S hFalsumS
    π.soundDeriv.extDefs activeX activeZ y nodeOf hGateSub pb2 v2 (hGExt e02)
    (by omega) (by omega)
  have e03 : pb0.Ext pb3 := e02.trans e3
  -- Phase B4: derive `verOut` from `.fR (rNodeIdx R instSize s)`.
  obtain ⟨pb4, iVer, e4, v4, n4, sc4, hVerStep⟩ := phaseB4_verOut π.fwd π.fwd_wf π.bwd S hFalsumS
    π.soundDeriv.extDefs activeX activeZ y (by omega) (by omega) (by omega)
    hXMem hZMem hGateSub hVerSub nodeOf pb3 v3 (by rw [e03.2.1, hfCh0]) (hGExt e03)
    (by omega) (by omega)
  have e04 : pb0.Ext pb4 := e03.trans e4
  -- Phase B5: replay `π.soundDeriv` to prove the goal disjunction.
  have hHyps4 : ∀ φ ∈ gateEquivHyps C.gates ++ [verOut],
      ∃ idx, pb4.HasStep idx (nodeOf (liftFormula E φ)) := fun φ hφ => by
    rcases List.mem_append.mp hφ with hG' | hV'
    · obtain ⟨idx, hIdx⟩ := hGateHyps φ hG'
      exact ⟨idx, hIdx.mono e4⟩
    · obtain rfl := List.mem_singleton.mp hV'
      exact ⟨iVer, hVerStep⟩
  obtain ⟨pb5, e5, v5, n5, sc5, hRun5⟩ := phaseB5_soundDeriv C.gates (gateEquivHyps C.gates ++ [verOut])
    π.soundDeriv.extDefs S hFalsumS activeX activeZ y nodeOf pb4 v4 (hGExt e04) hHyps4
    π.soundDeriv.steps [] (fun _ h => by cases h) hTplS π.soundDeriv.valid
    (by omega) (by omega)
  have e05 : pb0.Ext pb5 := e04.trans e5
  have hLPos : 0 < L := by
    cases hs : π.soundDeriv.steps with
    | nil => exact False.elim (π.soundDeriv.nonempty hs)
    | cons _ _ => simp [L, hs]
  obtain ⟨iGoal, hGoal5⟩ := hRun5 (L - 1) (by rw [efRun_length]; dsimp only [L]; simp; omega)
  rw [π.soundDeriv.last_eq] at hGoal5
  have hGoalEq : liftFormula E (efTFNPGoalDisj F.toCNF π.fwd π.bwd) =
      fregeDisj (goalPairs.map fun p => fregeAnd p.1 p.2.neg) := by
    dsimp only [efTFNPGoalDisj, goalPairs]
    rw [liftFormula_fregeDisj, List.map_map, List.map_map]
    apply congrArg fregeDisj
    apply List.map_congr_left
    intro i _
    rfl
  rw [hGoalEq] at hGoal5
  -- Phase B6: peel the goal disjunction using the proven `A`-clauses and `B`-clauses to reach node `0`.
  have hClauses5 : ∀ p ∈ goalPairs, ∃ idx, pb5.HasStep idx (nodeOf p.2) := fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have hcMem : F.toCNF[i.val] ∈ F.clausesA ++ F.clausesB := List.getElem_mem i.isLt
    rcases List.mem_append.mp hcMem with hA' | hB'
    · obtain ⟨idx, hIdx⟩ := hAClauses _ hA'
      exact ⟨idx, hIdx.mono (e2.trans (e3.trans (e4.trans e5)))⟩
    · obtain ⟨idx, hIdx⟩ := hBClauses _ hB'
      exact ⟨idx, hIdx.mono (e3.trans (e4.trans e5))⟩
  have hGL : goalPairs.length = K := by simp [goalPairs]
  obtain ⟨pb6, iBot, e6, v6, n6, sc6, hBot⟩ := phaseB6_peelGoal C.gates π.soundDeriv.extDefs S hFalsumS
    activeX activeZ y nodeOf goalPairs hSpineS hDisjS pb5 v5 (hGExt e05) hClauses5 hGoal5
    (by rw [hGL]; omega) (by rw [hGL]; omega)
  have e06 : pb0.Ext pb6 := e05.trans e6
  have hStepsLt : pb6.steps.length < dagBudgetConst * (s * s) := by rw [hGL] at sc6; omega
  obtain ⟨wB, hwB⟩ := DagPB.toWitB_valid hsPos h8s pb6
    ((mkEncCircuit s m aGates).evalAssign z) v6
    (fun i hi k hk isR => by
      rw [mkEncCircuit_eval_zChildBit s m hsPos h8s aGates z i hi k hk isR, e06.1, haCh0])
    hStepsLt ⟨iBot, hBot⟩
  exact verifierB_at_encodeSliceLen R instSize s0 wB ((mkEncCircuit s m aGates).evalAssign z) h8s hwB

/-- Pure arithmetic polynomial upper bound on `encodeSliceLen instSize s0` for `poly_split_reduce`. -/
private theorem poly_split_reduce_m_bound
    (cW kW cV kV piSize fwdG bwdG instSize W_R V_R K M E L sLen faLen zLen : Nat)
    (hPi : fwdG + instSize + bwdG + K + E + L + 1 ≤ piSize)
    (hW : W_R ≤ cW * (instSize + 1) ^ kW)
    (hV : V_R ≤ cV * (instSize + 1) ^ kV)
    (hM : M = fwdG + (instSize + W_R) + V_R + bwdG)
    (hS : sLen ≤ 4 * (40 * M + 9 * K + 2 * E + 9 * L + W_R + 6))
    (hFA : faLen ≤ K) (hZ : zLen ≤ sLen) :
    let k0 := max kW kV + 1
    let D := cW + cV + 2
    let B0 := 2000 * D + 4000
    let cEnc := 64 * (B0 * B0) + 64
    let kEnc := 2 * (k0 + 1)
    let s0 := zLen + 3 * faLen * sLen + 3 * faLen + 2 * fwdG + sLen + V_R + W_R +
      instSize + K + M + L + E + 40
    encodeSliceLen instSize s0 ≤ cEnc * (piSize + 1) ^ kEnc := by
  intro k0 D B0 cEnc kEnc s0
  have hPowPos : 1 ≤ (piSize + 1) ^ k0 := Nat.pow_pos (Nat.succ_pos _)
  have hPiLePow : piSize + 1 ≤ (piSize + 1) ^ k0 := by
    calc piSize + 1 = (piSize + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (piSize + 1) ^ k0 := Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [k0]; omega)
  have hWRLe : W_R ≤ D * (piSize + 1) ^ k0 := by
    have h2 : (instSize + 1) ^ kW ≤ (piSize + 1) ^ k0 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) kW)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [k0]; omega))
    exact Nat.le_trans hW (Nat.le_trans (Nat.mul_le_mul_left cW h2)
      (Nat.mul_le_mul_right _ (by dsimp only [D]; omega)))
  have hVRLe : V_R ≤ D * (piSize + 1) ^ k0 := by
    have h2 : (instSize + 1) ^ kV ≤ (piSize + 1) ^ k0 :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) kV)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [k0]; omega))
    exact Nat.le_trans hV (Nat.le_trans (Nat.mul_le_mul_left cV h2)
      (Nat.mul_le_mul_right _ (by dsimp only [D]; omega)))
  have hMLe : M ≤ (2 * D + 2) * (piSize + 1) ^ k0 := by
    have hEq : 2 * (piSize + 1) ^ k0 + D * (piSize + 1) ^ k0 + D * (piSize + 1) ^ k0 =
        (2 * D + 2) * (piSize + 1) ^ k0 := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact congrArg (· * (piSize + 1) ^ k0) (by omega)
    omega
  have hSLePow : sLen ≤ (330 * D + 500) * (piSize + 1) ^ k0 := by
    have hMul1 : 160 * ((2 * D + 2) * (piSize + 1) ^ k0) = (320 * D + 320) * (piSize + 1) ^ k0 := by
      rw [← Nat.mul_assoc]; exact congrArg (· * (piSize + 1) ^ k0) (by omega)
    have hMul2 : 4 * (D * (piSize + 1) ^ k0) = (4 * D) * (piSize + 1) ^ k0 := by rw [← Nat.mul_assoc]
    have hEq : (320 * D + 320) * (piSize + 1) ^ k0 + (4 * D) * (piSize + 1) ^ k0 +
        104 * (piSize + 1) ^ k0 ≤ (330 * D + 500) * (piSize + 1) ^ k0 := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hFAsLe : faLen * sLen ≤ (330 * D + 500) * (piSize + 1) ^ (k0 + 1) := by
    calc faLen * sLen
        ≤ (piSize + 1) * ((330 * D + 500) * (piSize + 1) ^ k0) := Nat.mul_le_mul (by omega) hSLePow
      _ = (330 * D + 500) * ((piSize + 1) ^ k0 * (piSize + 1)) := by
          rw [Nat.mul_comm (piSize + 1), Nat.mul_assoc]
      _ = (330 * D + 500) * (piSize + 1) ^ (k0 + 1) := by rw [← Nat.pow_succ]
  have hPowK0Le : (piSize + 1) ^ k0 ≤ (piSize + 1) ^ (k0 + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ k0)
  have hSumLe : instSize + s0 + 1 ≤ B0 * (piSize + 1) ^ (k0 + 1) := by
    have hP1' : 1 ≤ (piSize + 1) ^ (k0 + 1) := Nat.pow_pos (Nat.succ_pos _)
    have hS' : sLen ≤ (330 * D + 500) * (piSize + 1) ^ (k0 + 1) :=
      Nat.le_trans hSLePow (Nat.mul_le_mul_left _ hPowK0Le)
    have hM' : M ≤ (2 * D + 2) * (piSize + 1) ^ (k0 + 1) :=
      Nat.le_trans hMLe (Nat.mul_le_mul_left _ hPowK0Le)
    have hW' : W_R ≤ D * (piSize + 1) ^ (k0 + 1) :=
      Nat.le_trans hWRLe (Nat.mul_le_mul_left _ hPowK0Le)
    have hV' : V_R ≤ D * (piSize + 1) ^ (k0 + 1) :=
      Nat.le_trans hVRLe (Nat.mul_le_mul_left _ hPowK0Le)
    have hPi' : piSize + 1 ≤ (piSize + 1) ^ (k0 + 1) := Nat.le_trans hPiLePow hPowK0Le
    have hA : 3 * ((330 * D + 500) * (piSize + 1) ^ (k0 + 1)) =
        (990 * D + 1500) * (piSize + 1) ^ (k0 + 1) := by
      rw [← Nat.mul_assoc]; exact congrArg (· * (piSize + 1) ^ (k0 + 1)) (by omega)
    have hB : 2 * ((330 * D + 500) * (piSize + 1) ^ (k0 + 1)) =
        (660 * D + 1000) * (piSize + 1) ^ (k0 + 1) := by
      rw [← Nat.mul_assoc]; exact congrArg (· * (piSize + 1) ^ (k0 + 1)) (by omega)
    have hComb : (990 * D + 1500) * (piSize + 1) ^ (k0 + 1) +
        (660 * D + 1000) * (piSize + 1) ^ (k0 + 1) +
        (2 * D + 2) * (piSize + 1) ^ (k0 + 1) +
        D * (piSize + 1) ^ (k0 + 1) + D * (piSize + 1) ^ (k0 + 1) +
        50 * (piSize + 1) ^ (k0 + 1) ≤ B0 * (piSize + 1) ^ (k0 + 1) := by
      simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by dsimp only [B0]; omega)
    have h3FA : 3 * faLen * sLen = 3 * (faLen * sLen) := Nat.mul_assoc _ _ _
    dsimp only [s0]; omega
  have hcp := cantorPair_le_sq instSize s0
  have hsq : (instSize + s0 + 1) ^ 2 ≤ (B0 * (piSize + 1) ^ (k0 + 1)) ^ 2 :=
    Nat.pow_le_pow_left hSumLe 2
  have hpow : (B0 * (piSize + 1) ^ (k0 + 1)) ^ 2 = (B0 * B0) * (piSize + 1) ^ kEnc := by
    rw [Nat.mul_pow, Nat.pow_two B0, ← Nat.pow_mul, Nat.mul_comm (k0 + 1) 2]
  have hpos : 1 ≤ (piSize + 1) ^ kEnc := Nat.pow_pos (Nat.succ_pos _)
  dsimp only [encodeSliceLen, cEnc]
  rw [hpow] at hsq
  have h1 : 32 * ((B0 * B0) * (piSize + 1) ^ kEnc) ≤ 64 * (B0 * B0) * (piSize + 1) ^ kEnc := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul]; omega

/-- A-side reduction helper with abstract `S`, `activeX`, `activeZ`, `aGates`, and `s0`. -/
private theorem splitReduce_A_side {nA nB nZ instSize M E : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (s0 : Nat)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen instSize + M) + E)))
    (hLitS : IsLitClosed S)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXLen : activeX.length ≤ s0 + 1)
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (aGates : List (AGateDesc nZ))
    (hZPrefA : activeZ.length ≤ aGates.length ∧
      ∀ (j : Nat) (hj : j < activeZ.length), aGates.getD j (.fixed 1 1) = .zBit activeZ[j])
    (haGatesPref : ∀ i, i < (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).1.length →
      aGates.getD i (.fixed 1 1) = (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).1.getD i (.fixed 1 1))
    (haGatesLast : aGates.getD s0 (.fixed 1 1) = .fixed 1 (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).2)
    (hgs2LtS : (conjNodesA (s0 + 1)
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).1
        (compileClausesAList S (s0 + 1) activeX activeZ (activeZ.map AGateDesc.zBit) F.clausesA).2).1.length ≤ s0)
    (z : Assignment nZ) (x : Assignment nA) (hx : F.evalA x z = true) :
    ∃ wA : Assignment ((concreteEFTFNPCanonPair R).witnessLenA (encodeSliceLen instSize s0)),
      ((concreteEFTFNPCanonPair R).verifierA (encodeSliceLen instSize s0)).eval
        (concatAssign wA ((mkEncCircuit (s0 + 1) (encodeSliceLen instSize s0) aGates).evalAssign z)) = true := by
  let s := s0 + 1
  let m := encodeSliceLen instSize s0
  let gs0 := activeZ.map AGateDesc.zBit
  let resA := compileClausesAList S s activeX activeZ gs0 F.clausesA
  let resConj := conjNodesA s resA.1 resA.2
  let finalOut := resConj.2
  have hsPos : 0 < s := Nat.succ_pos s0
  have h8s : 8 * (s * s) ≤ m := eight_sq_le_encodeSliceLen instSize s0
  have hgs0Len : gs0.length = activeZ.length := by simp [gs0]
  have hP1 := compileClausesAList_prefix S s activeX activeZ gs0 F.clausesA
  have hP2 := conjNodesA_prefix s resA.1 resA.2 hP1.2.2.2
  have hgs2LtS' : resConj.1.length ≤ s0 := hgs2LtS
  let wA : Assignment s := fun i =>
    if hi : i.val < activeX.length then x activeX[i.val] else false
  have hwA : ∀ (i : Nat) (hi : i < activeX.length),
      wA ⟨i, Nat.lt_of_lt_of_le hi hXLen⟩ = x activeX[i] := fun i hi => by
    dsimp only [wA]; simp only [hi, ↓reduceDIte]
  have hAllA : ∀ u ∈ resA.2,
      (DagLayout.evalImpCircA hsPos h8s wA ((mkEncCircuit s m aGates).evalAssign z) (2 + 2 * s)).getD u false = true :=
    compileClausesAList_sound S hLitS s m hsPos h8s activeX activeZ
      hXLen hXMem hZMem x z wA hwA aGates hZPrefA gs0
      (by rw [hgs0Len]) F.clausesA F.onlyXZ
      ⟨Nat.le_trans hP2.1 (Nat.le_trans hgs2LtS' (Nat.le_succ s0)), fun i hi => by
        rw [haGatesPref i (Nat.lt_of_lt_of_le hi hP2.1), hP2.2.1 i hi]⟩
      hx
  have hFinalTrue :
      (DagLayout.evalImpCircA hsPos h8s wA ((mkEncCircuit s m aGates).evalAssign z) (2 + 2 * s)).getD finalOut false = true :=
    conjNodesA_sound s m hsPos h8s wA z aGates resA.1 resA.2 hP1.2.2.2
      ⟨Nat.le_trans hgs2LtS' (Nat.le_succ s0), haGatesPref⟩ hAllA
  have hStepA := evalImpCircA_mkEnc_step s m hsPos h8s aGates wA z
  have hOutTrue : DagLayout.evalImpCircAOut hsPos h8s wA ((mkEncCircuit s m aGates).evalAssign z) = true := by
    dsimp only [DagLayout.evalImpCircAOut, DagLayout.aOutNode]
    have hGateLast := hStepA.2.2.2 s0 (Nat.lt_succ_self s0)
    rw [haGatesLast] at hGateLast
    dsimp only [AGateDesc.evalChildren] at hGateLast
    have hFinLt : finalOut < DagLayout.aGateNode s s0 := by
      have h1 := hP2.2.2
      have h2 : (conjNodesA s resA.1 resA.2).1.length ≤ s0 := hgs2LtS
      dsimp only [DagLayout.aGateNode, s, finalOut, resConj] at h1 h2 ⊢; omega
    have h1Lt : 1 < DagLayout.aGateNode s s0 := by dsimp only [DagLayout.aGateNode]; omega
    have hEq := hGateLast h1Lt hFinLt
    rw [hStepA.2.1, hFinalTrue] at hEq
    have hNodeEq : DagLayout.aGateNode s s0 = 2 + 2 * s - 1 := by dsimp only [DagLayout.aGateNode, s]; omega
    rw [← hNodeEq]; exact hEq
  exact verifierA_at_encodeSliceLen R instSize s0 wA ((mkEncCircuit s m aGates).evalAssign z) h8s
    (by rw [DagLayout.mkVerifierA_eval]; exact hOutTrue)

/-- Core reduction from an opaque active formula set `S`, variable lists `(activeX, activeZ)`, and
size parameter `s0`: builds `aGates` and `enc`, and proves both `A`-side and `B`-side soundness
without unfolding `S` or `s0`. -/
private theorem splitReduce_from_active {nA nB nZ : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (π : EFTFNPProof R F.toCNF)
    (s0 : Nat)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen π.instSize +
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length) + π.soundDeriv.extCount)))
    (hSortedS : IsKeySorted ((nA + nB + nZ) + R.outLen π.instSize) S)
    (hLitS : IsLitClosed S) (hFalsumS : .falsum ∈ S)
    (activeX : List (Fin nA)) (activeZ : List (Fin nZ))
    (hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX)
    (hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ)
    (hGateSub : ∀ φ ∈ gateEquivHyps (efTFNPCombined R π.instSize π.fwd π.bwd).gates,
      ∀ ψ ∈ allSubforms (liftFormula π.soundDeriv.extCount φ), ψ ∈ S)
    (hVerSub : ∀ ψ ∈ allSubforms (liftFormula π.soundDeriv.extCount
      (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
        ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD 0 (.const false)))), ψ ∈ S)
    (hExtCl : ∀ i (hi : i < π.soundDeriv.extCount),
      FregeFormula.var ⟨(nA + nB + nZ) + R.outLen π.instSize +
        (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length + i, by omega⟩ ∈ S →
      π.soundDeriv.extDefs.getD i .falsum ∈ S)
    (hClMemS : ∀ c ∈ F.toCNF,
      liftFormula π.soundDeriv.extCount
        (liftClause (R.outLen π.instSize) (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length c) ∈ S)
    (hTplS : ∀ φ ∈ collectStepsTemplates π.soundDeriv.extDefs [] π.soundDeriv.steps, φ ∈ S)
    (hSpineS : ∀ φ ∈ disjSpine (((List.finRange F.toCNF.length).map fun i =>
      (liftFormula π.soundDeriv.extCount
        (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD (1 + i.val) (.const false))),
       liftFormula π.soundDeriv.extCount
        (liftClause (R.outLen π.instSize) (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          F.toCNF[i.val]))).map fun p => fregeAnd p.1 p.2.neg), φ ∈ S)
    (hDisjS : ∀ p ∈ ((List.finRange F.toCNF.length).map fun i =>
      (liftFormula π.soundDeriv.extCount
        (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD (1 + i.val) (.const false))),
       liftFormula π.soundDeriv.extCount
        (liftClause (R.outLen π.instSize) (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
          F.toCNF[i.val]))), ∀ φ ∈ goalDisjunctNodes p.1 p.2, φ ∈ S)
    (hSBounds : activeX.length ≤ S.length ∧ activeZ.length ≤ S.length ∧
      S.length ≤ s0 ∧ 40 ≤ s0 ∧
      F.clausesA.length * S.length ≤ s0 ∧ F.clausesA.length ≤ s0 ∧ F.clausesB.length ≤ s0 ∧
      F.toCNF.length ≤ s0 ∧ 2 * π.fwd.gates.length ≤ s0 ∧ π.instSize ≤ s0 ∧
      R.outLen π.instSize ≤ s0 ∧ (R.verifier π.instSize).gates.length ≤ s0 ∧
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length ≤ s0 ∧
      π.soundDeriv.steps.length ≤ s0)
    (hCapA : activeZ.length + 3 * F.clausesA.length * S.length + 3 * F.clausesA.length ≤ s0) :
    let m := encodeSliceLen π.instSize s0
    ∃ enc : MultiCircuit nZ m,
      enc.WellFormed ∧ enc.size = m ∧
      (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) →
        ∃ wA : Assignment ((concreteEFTFNPCanonPair R).witnessLenA m),
          ((concreteEFTFNPCanonPair R).verifierA m).eval (concatAssign wA (enc.evalAssign z)) = true) ∧
      (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
        ∃ wB : Assignment ((concreteEFTFNPCanonPair R).witnessLenB m),
          ((concreteEFTFNPCanonPair R).verifierB m).eval (concatAssign wB (enc.evalAssign z)) = true) := by
  intro m
  let s := s0 + 1
  let gs0 : List (AGateDesc nZ) := activeZ.map AGateDesc.zBit
  let resA := compileClausesAList S s activeX activeZ gs0 F.clausesA
  let resConj := conjNodesA s resA.1 resA.2
  let gs2 := resConj.1
  let finalOut := resConj.2
  let aGates : List (AGateDesc nZ) :=
    gs2 ++ List.replicate (s0 - gs2.length) (.fixed 1 1) ++ [.fixed 1 finalOut]
  have hgs0Len : gs0.length = activeZ.length := by simp [gs0]
  have hP1 := compileClausesAList_prefix S s activeX activeZ gs0 F.clausesA
  have hP2 := conjNodesA_prefix s resA.1 resA.2 hP1.2.2.2
  have hgs2LtS : gs2.length ≤ s0 := by
    have h1 := compileClausesAList_len_le S s activeX activeZ gs0 F.clausesA
    have h2 := conjNodesA_len_le s resA.1 resA.2
    have hmul : F.clausesA.length * (3 * S.length + 1) =
        3 * F.clausesA.length * S.length + F.clausesA.length := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm F.clausesA.length 3]
    have hlen2 : resA.2.length = F.clausesA.length := hP1.2.2.1
    dsimp only [gs2, resConj] at h2 ⊢
    dsimp only [resA] at h1 h2 hlen2 ⊢
    omega
  have haGatesLen : aGates.length = s := by
    dsimp only [aGates, s]; simp only [List.length_append, List.length_replicate, List.length_cons,
      List.length_nil]; omega
  have haGatesPref : ∀ i, i < gs2.length → aGates.getD i (.fixed 1 1) = gs2.getD i (.fixed 1 1) := fun i hi => by
    dsimp only [aGates]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
  have haGatesLast : aGates.getD s0 (.fixed 1 1) = .fixed 1 finalOut := by
    have hL : (gs2 ++ List.replicate (s0 - gs2.length) (AGateDesc.fixed 1 1)).length = s0 := by
      simp only [List.length_append, List.length_replicate]; omega
    dsimp only [aGates]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
  have hZPrefA : activeZ.length ≤ aGates.length ∧
      ∀ (j : Nat) (hj : j < activeZ.length), aGates.getD j (.fixed 1 1) = .zBit activeZ[j] := by
    refine ⟨by rw [haGatesLen]; have := hSBounds.2.1; have := hSBounds.2.2.1; dsimp only [s]; omega, fun j hj => ?_⟩
    have hj0 : j < gs0.length := by rw [hgs0Len]; exact hj
    have hj1 : j < resA.1.length := Nat.lt_of_lt_of_le hj0 hP1.1
    have hj2 : j < gs2.length := Nat.lt_of_lt_of_le hj1 hP2.1
    rw [haGatesPref j hj2, hP2.2.1 j hj1, hP1.2.1 j hj0]
    dsimp only [gs0]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hj), Option.getD_some,
      List.getElem_map]
  refine ⟨mkEncCircuit s m aGates, mkEncCircuit_wf s m aGates, mkEncCircuit_size s m aGates, ?_, ?_⟩
  · rintro z ⟨x, hx⟩
    exact splitReduce_A_side R F s0 S hLitS activeX activeZ
      (Nat.le_trans hSBounds.1 (Nat.le_trans hSBounds.2.2.1 (Nat.le_succ s0))) hXMem hZMem
      aGates hZPrefA haGatesPref haGatesLast hgs2LtS z x hx
  · rintro z ⟨y, hy⟩
    exact splitReduce_B_side R F π s0 S hSortedS hLitS hFalsumS activeX activeZ hXMem hZMem
      aGates hZPrefA haGatesPref haGatesLast hgs2LtS hGateSub hVerSub hExtCl hClMemS hTplS
      hSpineS hDisjS hSBounds z y hy

/-- Assemble the raw active formula list for `(F, π)` as an irreducible top-level definition so
downstream `topoSort` / `splitReduce_of_S` calls never unfold it during `whnf`. -/
@[irreducible] private def buildRawActive {nA nB nZ : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (π : EFTFNPProof R F.toCNF) :
    List (FregeFormula (((nA + nB + nZ) + R.outLen π.instSize +
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length) + π.soundDeriv.extCount)) :=
  let N0 := nA + nB + nZ
  let W_R := R.outLen π.instSize
  let K := F.toCNF.length
  let C := efTFNPCombined R π.instSize π.fwd π.bwd
  let M := C.gates.length
  let E := π.soundDeriv.extCount
  let verOut := wireToFrege M (C.outputs.getD 0 (.const false))
  let goalPairs : List (FregeFormula ((N0 + W_R + M) + E) × FregeFormula ((N0 + W_R + M) + E)) :=
    (List.finRange K).map fun i =>
      (liftFormula E (wireToFrege M (C.outputs.getD (1 + i.val) (.const false))),
       liftFormula E (liftClause W_R M F.toCNF[i.val]))
  ((gateEquivHyps C.gates).flatMap (fun φ => allSubforms (liftFormula E φ))) ++
  allSubforms (liftFormula E verOut) ++
  disjSpine (goalPairs.map fun p => fregeAnd p.1 p.2.neg) ++
  goalPairs.flatMap (fun p => goalDisjunctNodes p.1 p.2) ++
  ((List.finRange E).map (fun i => FregeFormula.var ⟨N0 + W_R + M + i.val, by dsimp only [N0, W_R, M, C, E]; omega⟩)) ++
  π.soundDeriv.extDefs ++
  collectStepsTemplates π.soundDeriv.extDefs [] π.soundDeriv.steps ++
  ((List.finRange W_R).map (fun j => FregeFormula.var ⟨N0 + j.val, by dsimp only [N0, W_R, M, C, E]; omega⟩)) ++
  [.falsum, fregeTop]

/-- Length upper bound on `buildRawActive R F π`. -/
private theorem buildRawActive_length_le {nA nB nZ : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (π : EFTFNPProof R F.toCNF) :
    (buildRawActive R F π).length ≤
      40 * (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length +
      9 * F.toCNF.length + 2 * π.soundDeriv.extCount +
      9 * π.soundDeriv.steps.length + R.outLen π.instSize + 6 := by
  unfold buildRawActive
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange]
  let N0 := nA + nB + nZ
  let W_R := R.outLen π.instSize
  let K := F.toCNF.length
  let C := efTFNPCombined R π.instSize π.fwd π.bwd
  let M := C.gates.length
  let E := π.soundDeriv.extCount
  let goalPairs : List (FregeFormula ((N0 + W_R + M) + E) × FregeFormula ((N0 + W_R + M) + E)) :=
    (List.finRange K).map fun i =>
      (liftFormula E (wireToFrege M (C.outputs.getD (1 + i.val) (.const false))),
       liftFormula E (liftClause W_R M F.toCNF[i.val]))
  have h1 : ((gateEquivHyps (efTFNPCombined R π.instSize π.fwd π.bwd).gates).flatMap
      fun φ => allSubforms (liftFormula π.soundDeriv.extCount φ)).length ≤
      40 * (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length := by
    have ha := flatMap_length_le (gateEquivHyps (efTFNPCombined R π.instSize π.fwd π.bwd).gates)
      (fun φ => allSubforms (liftFormula π.soundDeriv.extCount φ)) 40
      (fun φ hφ => by rw [allSubforms_len_eq, formSize_liftFormula]; exact formSize_gateEquivHyp _ φ hφ)
    have hb : (gateEquivHyps (efTFNPCombined R π.instSize π.fwd π.bwd).gates).length =
        (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length := by simp [gateEquivHyps]
    rw [hb] at ha; exact ha
  have h2 : (allSubforms (liftFormula π.soundDeriv.extCount
      (wireToFrege (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length
        ((efTFNPCombined R π.instSize π.fwd π.bwd).outputs.getD 0 (.const false))))).length ≤ 3 := by
    rw [allSubforms_len_eq, formSize_liftFormula]; exact formSize_wireToFrege _ _
  have h3 : (disjSpine (goalPairs.map fun p => fregeAnd p.1 p.2.neg)).length = 3 * F.toCNF.length + 1 := by
    rw [disjSpine_len, List.length_map]; simp [goalPairs, K]
  have h4 : (goalPairs.flatMap fun p => goalDisjunctNodes p.1 p.2).length ≤ 6 * F.toCNF.length := by
    have ha := flatMap_length_le goalPairs (fun p => goalDisjunctNodes p.1 p.2) 6
      (fun _ _ => by dsimp only [goalDisjunctNodes]; simp)
    have hb : goalPairs.length = F.toCNF.length := by simp [goalPairs, K]
    rw [hb] at ha; exact ha
  have h6 : π.soundDeriv.extDefs.length = π.soundDeriv.extCount := π.soundDeriv.extLen
  have h7 : (collectStepsTemplates π.soundDeriv.extDefs [] π.soundDeriv.steps).length ≤
      9 * π.soundDeriv.steps.length :=
    collectStepsTemplates_len_le π.soundDeriv.extDefs [] π.soundDeriv.steps
  dsimp only [goalPairs, N0, W_R, K, C, M, E] at h3 h4
  omega

/-- Membership projections out of `buildRawActive R F π`. -/
private theorem buildRawActive_mems {nA nB nZ : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (π : EFTFNPProof R F.toCNF) :
    let raw := buildRawActive R F π
    let N0 := nA + nB + nZ
    let W_R := R.outLen π.instSize
    let K := F.toCNF.length
    let C := efTFNPCombined R π.instSize π.fwd π.bwd
    let M := C.gates.length
    let E := π.soundDeriv.extCount
    let goalPairs : List (FregeFormula ((N0 + W_R + M) + E) × FregeFormula ((N0 + W_R + M) + E)) :=
      (List.finRange K).map fun i =>
        (liftFormula E (wireToFrege M (C.outputs.getD (1 + i.val) (.const false))),
         liftFormula E (liftClause W_R M F.toCNF[i.val]))
    (.falsum ∈ raw) ∧
    (∀ φ ∈ gateEquivHyps C.gates, ∀ ψ ∈ allSubforms (liftFormula E φ), ψ ∈ raw) ∧
    (∀ ψ ∈ allSubforms (liftFormula E (wireToFrege M (C.outputs.getD 0 (.const false)))), ψ ∈ raw) ∧
    (∀ φ ∈ disjSpine (goalPairs.map fun p => fregeAnd p.1 p.2.neg), φ ∈ raw) ∧
    (∀ p ∈ goalPairs, ∀ φ ∈ goalDisjunctNodes p.1 p.2, φ ∈ raw) ∧
    (∀ c ∈ F.toCNF, liftFormula E (liftClause W_R M c) ∈ raw) ∧
    (∀ i, i < E → π.soundDeriv.extDefs.getD i .falsum ∈ raw) ∧
    (∀ φ ∈ collectStepsTemplates π.soundDeriv.extDefs [] π.soundDeriv.steps, φ ∈ raw) := by
  intro raw N0 W_R K C M E goalPairs
  have hL : ∀ {α : Type} {a b : List α} {x : α}, x ∈ a → x ∈ a ++ b := fun h => List.mem_append_left _ h
  have hR : ∀ {α : Type} {a b : List α} {x : α}, x ∈ b → x ∈ a ++ b := fun h => List.mem_append_right _ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold raw buildRawActive; exact hR List.mem_cons_self
  · intro φ hφ ψ hψ
    unfold raw buildRawActive
    exact hL (hL (hL (hL (hL (hL (hL (hL (List.mem_flatMap.mpr ⟨φ, hφ, hψ⟩))))))))
  · intro ψ hψ
    unfold raw buildRawActive
    exact hL (hL (hL (hL (hL (hL (hL (hR hψ)))))))
  · intro φ hφ
    unfold raw buildRawActive
    exact hL (hL (hL (hL (hL (hL (hR hφ))))))
  · intro p hp φ hφ
    unfold raw buildRawActive
    exact hL (hL (hL (hL (hL (hR (List.mem_flatMap.mpr ⟨p, hp, hφ⟩))))))
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    unfold raw buildRawActive
    exact hL (hL (hL (hL (hL (hR (List.mem_flatMap.mpr ⟨_,
      List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩,
      by dsimp only [goalDisjunctNodes, E, M, W_R, C]; simp⟩))))))
  · intro i hi
    have hi' : i < π.soundDeriv.extDefs.length := by rw [π.soundDeriv.extLen]; exact hi
    have hget : ∀ (xs : List (FregeFormula ((N0 + W_R + M) + E))) (j : Nat) (hj : j < xs.length),
        xs.getD j .falsum = xs[j] := fun xs j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hget π.soundDeriv.extDefs i hi']
    unfold raw buildRawActive
    exact hL (hL (hL (hR (List.getElem_mem hi'))))
  · intro φ hφ
    unfold raw buildRawActive
    exact hL (hL (hR hφ))

/-- Driver bridging `buildRawActive` into `splitReduce_from_active` with opaque `S`, `activeX`, `activeZ`. -/
private theorem splitReduce_of_S {nA nB nZ : Nat} (R : CircuitTFNP)
    (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
    (π : EFTFNPProof R F.toCNF)
    (cW kW cV kV : Nat)
    (hWPoly : ∀ m, R.outLen m ≤ cW * (m + 1) ^ kW)
    (hVPoly : ∀ m, (R.verifier m).size ≤ cV * (m + 1) ^ kV)
    (S : List (FregeFormula (((nA + nB + nZ) + R.outLen π.instSize +
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length) + π.soundDeriv.extCount)))
    (hLitS : IsLitClosed S)
    (hSortedS : IsKeySorted ((nA + nB + nZ) + R.outLen π.instSize) S)
    (hMemS : ∀ φ ∈ buildRawActive R F π, φ ∈ S)
    (hSLenRaw : S.length ≤ 4 * (buildRawActive R F π).length) :
    let k0 := max kW kV + 1
    let D := cW + cV + 2
    let B0 := 2000 * D + 4000
    let cEnc := 64 * (B0 * B0) + 64
    let kEnc := 2 * (k0 + 1)
    ∃ (m : Nat) (enc : MultiCircuit nZ m),
      enc.WellFormed ∧ m ≤ cEnc * (π.size + 1) ^ kEnc ∧ enc.size ≤ cEnc * (π.size + 1) ^ kEnc ∧
      (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) →
        ∃ wA : Assignment ((concreteEFTFNPCanonPair R).witnessLenA m),
          ((concreteEFTFNPCanonPair R).verifierA m).eval (concatAssign wA (enc.evalAssign z)) = true) ∧
      (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
        ∃ wB : Assignment ((concreteEFTFNPCanonPair R).witnessLenB m),
          ((concreteEFTFNPCanonPair R).verifierB m).eval (concatAssign wB (enc.evalAssign z)) = true) := by
  intro k0 D B0 cEnc kEnc
  let N0 := nA + nB + nZ
  let instSize := π.instSize
  let W_R := R.outLen instSize
  let K := F.toCNF.length
  let C := efTFNPCombined R instSize π.fwd π.bwd
  let M := C.gates.length
  let E := π.soundDeriv.extCount
  let L := π.soundDeriv.steps.length
  let V_R := (R.verifier instSize).gates.length
  let activeX : List (Fin nA) := dedupList ((formListVars S).filterMap fun v =>
    if h : v.val < nA then some ⟨v.val, h⟩ else none)
  let activeZ : List (Fin nZ) := dedupList ((formListVars S).filterMap fun v =>
    if h : nA + nB ≤ v.val ∧ v.val < N0 then some ⟨v.val - (nA + nB), by omega⟩ else none)
  let s0 := activeZ.length + 3 * F.clausesA.length * S.length + 3 * F.clausesA.length +
    2 * π.fwd.gates.length + S.length + V_R + W_R + instSize + K + M + L + E + 40
  let m := encodeSliceLen instSize s0
  have hMems := buildRawActive_mems R F π
  have hXLen : activeX.length ≤ S.length := Nat.le_trans (dedupList_len_le _)
    (Nat.le_trans (filterMap_length_le _ _) (filterMap_length_le _ _))
  have hZLen : activeZ.length ≤ S.length := Nat.le_trans (dedupList_len_le _)
    (Nat.le_trans (filterMap_length_le _ _) (filterMap_length_le _ _))
  have hXMem : ∀ v : Fin nA, FregeFormula.var ⟨v.val, by omega⟩ ∈ S → v ∈ activeX := fun v hv => by
    apply mem_dedupList_iff.mpr
    refine List.mem_filterMap.mpr ⟨⟨v.val, by omega⟩, List.mem_filterMap.mpr ⟨_, hv, rfl⟩, ?_⟩
    simp only [v.isLt, ↓reduceDIte]
  have hZMem : ∀ v : Fin nZ, FregeFormula.var ⟨nA + nB + v.val, by omega⟩ ∈ S → v ∈ activeZ := fun v hv => by
    apply mem_dedupList_iff.mpr
    refine List.mem_filterMap.mpr ⟨⟨nA + nB + v.val, by omega⟩, List.mem_filterMap.mpr ⟨_, hv, rfl⟩, ?_⟩
    have hcond : nA + nB ≤ nA + nB + v.val ∧ nA + nB + v.val < N0 := by
      dsimp only [N0]; have := v.isLt; omega
    simp only [hcond, and_self, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  have hRawLen : (buildRawActive R F π).length ≤ 40 * M + 9 * K + 2 * E + 9 * L + W_R + 6 :=
    buildRawActive_length_le R F π
  have hSLen : S.length ≤ 4 * (40 * M + 9 * K + 2 * E + 9 * L + W_R + 6) := by
    have h1 : S.length ≤ 4 * (buildRawActive R F π).length := hSLenRaw
    clear * - h1 hRawLen; omega
  have hMLen : M = π.fwd.gates.length + (instSize + W_R) + V_R + π.bwd.gates.length := by
    dsimp only [M, C, efTFNPCombined, pairMultiCircuit, interpToMulti, composeSplitCircuit,
      substMultiCircuit, castAddMulti, W_R, V_R]
    simp only [List.length_append, List.length_map, List.length_finRange]
  have hFAlen : F.clausesA.length ≤ K := by dsimp only [K, SplitCNF.toCNF]; simp
  have hFBlen : F.clausesB.length ≤ K := by dsimp only [K, SplitCNF.toCNF]; simp
  have hPiSize : π.fwd.gates.length + instSize + π.bwd.gates.length + K + E + L + 1 ≤ π.size := by
    dsimp only [EFTFNPProof.size, MultiCircuit.size, EFDeriv.size, instSize, K, E, L]; omega
  have hs0Eq : s0 = activeZ.length + 3 * (F.clausesA.length * S.length) + 3 * F.clausesA.length +
      2 * π.fwd.gates.length + S.length + V_R + W_R + instSize + K + M + L + E + 40 := by
    dsimp only [s0]; rw [Nat.mul_assoc]
  have hSBounds : activeX.length ≤ S.length ∧ activeZ.length ≤ S.length ∧
      S.length ≤ s0 ∧ 40 ≤ s0 ∧
      F.clausesA.length * S.length ≤ s0 ∧ F.clausesA.length ≤ s0 ∧ F.clausesB.length ≤ s0 ∧
      F.toCNF.length ≤ s0 ∧ 2 * π.fwd.gates.length ≤ s0 ∧ π.instSize ≤ s0 ∧
      R.outLen π.instSize ≤ s0 ∧ (R.verifier π.instSize).gates.length ≤ s0 ∧
      (efTFNPCombined R π.instSize π.fwd π.bwd).gates.length ≤ s0 ∧
      π.soundDeriv.steps.length ≤ s0 :=
    ⟨hXLen, hZLen,
      by clear * - hs0Eq; omega, by clear * - hs0Eq; omega, by clear * - hs0Eq; omega,
      by clear * - hs0Eq; omega, Nat.le_trans hFBlen (by clear * - hs0Eq; omega),
      by change K ≤ s0; clear * - hs0Eq; omega, by clear * - hs0Eq; omega,
      by change instSize ≤ s0; clear * - hs0Eq; omega,
      by change W_R ≤ s0; clear * - hs0Eq; omega,
      by change V_R ≤ s0; clear * - hs0Eq; omega,
      by change M ≤ s0; clear * - hs0Eq; omega,
      by change L ≤ s0; clear * - hs0Eq; omega⟩
  have hCapA : activeZ.length + 3 * F.clausesA.length * S.length + 3 * F.clausesA.length ≤ s0 := by
    rw [Nat.mul_assoc]; clear * - hs0Eq; omega
  have hmLe : m ≤ cEnc * (π.size + 1) ^ kEnc :=
    poly_split_reduce_m_bound cW kW cV kV π.size π.fwd.gates.length π.bwd.gates.length
      instSize W_R V_R K M E L S.length F.clausesA.length activeZ.length
      hPiSize (hWPoly instSize) (Nat.le_trans (by dsimp only [V_R, InterpCircuit.size]; omega) (hVPoly instSize))
      hMLen hSLen hFAlen hZLen
  obtain ⟨enc, hWF, hSz, hA, hB⟩ := splitReduce_from_active R F π s0 S hSortedS hLitS
    (hMemS _ hMems.1) activeX activeZ hXMem hZMem
    (fun φ hφ ψ hψ => hMemS _ (hMems.2.1 φ hφ ψ hψ))
    (fun ψ hψ => hMemS _ (hMems.2.2.1 ψ hψ))
    (fun i hi _ => hMemS _ (hMems.2.2.2.2.2.2.1 i hi))
    (fun c hc => hMemS _ (hMems.2.2.2.2.2.1 c hc))
    (fun φ hφ => hMemS _ (hMems.2.2.2.2.2.2.2 φ hφ))
    (fun φ hφ => hMemS _ (hMems.2.2.2.1 φ hφ))
    (fun p hp φ hφ => hMemS _ (hMems.2.2.2.2.1 p hp φ hφ))
    hSBounds hCapA
  exact ⟨m, enc, hWF, hmLe, hSz ▸ hmLe, hA, hB⟩

/-- Explicit polynomial split-reduction leading constant derived from `R`'s output-length and
verifier size constants `(cW, cV)`. -/
def cEncOf (cW cV : Nat) : Nat :=
  let D := cW + cV + 2
  let B0 := 2000 * D + 4000
  64 * (B0 * B0) + 64

/-- Explicit polynomial split-reduction degree derived from `R`'s output-length and verifier size
exponents `(kW, kV)`. -/
def kEncOf (kW kV : Nat) : Nat :=
  2 * (max kW kV + 2)

/-- Explicit-bounds polynomial split-CNF reduction (`concreteEFTFNPCanonPair_poly_split_reduce_of_bounds`):
given explicit polynomial bounds `(cW, kW)` for `R.outLen` and `(cV, kV)`
for `R.verifier`, reduces every refuted `SplitCNF` `(F, π)` to an `m`-bit slice of
`concreteEFTFNPCanonPair R` with `m, enc.size ≤ cEncOf cW cV * (π.size + 1) ^ kEncOf kW kV`. -/
theorem concreteEFTFNPCanonPair_poly_split_reduce_of_bounds (R : CircuitTFNP)
    (cW kW cV kV : Nat)
    (hWPoly : ∀ m : Nat, R.outLen m ≤ cW * (m + 1) ^ kW)
    (hVPoly : ∀ m : Nat, (R.verifier m).size ≤ cV * (m + 1) ^ kV) :
    ∀ {nA nB nZ : Nat} (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
      (π : EFTFNPProof R F.toCNF),
      ∃ (m : Nat) (enc : MultiCircuit nZ m),
        enc.WellFormed ∧
        m ≤ cEncOf cW cV * (π.size + 1) ^ kEncOf kW kV ∧
        enc.size ≤ cEncOf cW cV * (π.size + 1) ^ kEncOf kW kV ∧
        (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) →
          ∃ wA : Assignment ((concreteEFTFNPCanonPair R).witnessLenA m),
            ((concreteEFTFNPCanonPair R).verifierA m).eval (concatAssign wA (enc.evalAssign z)) = true) ∧
        (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
          ∃ wB : Assignment ((concreteEFTFNPCanonPair R).witnessLenB m),
            ((concreteEFTFNPCanonPair R).verifierB m).eval (concatAssign wB (enc.evalAssign z)) = true) := by
  intro nA nB nZ F π
  have hTS := topoSort_litClose_spec ((nA + nB + nZ) + R.outLen π.instSize) (buildRawActive R F π)
  exact splitReduce_of_S R F π cW kW cV kV hWPoly hVPoly
    (topoSort ((nA + nB + nZ) + R.outLen π.instSize) ((buildRawActive R F π).flatMap litCloseOne))
    hTS.1 hTS.2.1 hTS.2.2.1 hTS.2.2.2

/-- Unconditional polynomial split-CNF reduction (`concreteEFTFNPCanonPair_poly_split_reduce`):
for every `CircuitTFNP` problem `R`, every `SplitCNF` `F`, and every
`⟨EF, R⟩`-refutation `π : EFTFNPProof R F.toCNF`, active-subformula implication-DAG compression
produces a zero-gate polynomial-size `MultiCircuit` `enc : MultiCircuit nZ m` reducing `(F, π)` to
the `m`-bit slice of `concreteEFTFNPCanonPair R`. -/
theorem concreteEFTFNPCanonPair_poly_split_reduce (R : CircuitTFNP) :
    ∃ cEnc kEnc : Nat,
      ∀ {nA nB nZ : Nat} (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
        (π : EFTFNPProof R F.toCNF),
      ∃ (m : Nat) (enc : MultiCircuit nZ m),
        enc.WellFormed ∧ m ≤ cEnc * (π.size + 1) ^ kEnc ∧ enc.size ≤ cEnc * (π.size + 1) ^ kEnc ∧
        (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) →
          ∃ wA : Assignment ((concreteEFTFNPCanonPair R).witnessLenA m),
            ((concreteEFTFNPCanonPair R).verifierA m).eval (concatAssign wA (enc.evalAssign z)) = true) ∧
        (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
          ∃ wB : Assignment ((concreteEFTFNPCanonPair R).witnessLenB m),
            ((concreteEFTFNPCanonPair R).verifierB m).eval (concatAssign wB (enc.evalAssign z)) = true) := by
  obtain ⟨cW, kW, hWPoly⟩ := R.outLen_poly
  obtain ⟨cV, kV, hVPoly⟩ := R.verifier_poly
  exact ⟨cEncOf cW cV, kEncOf kW kV,
    concreteEFTFNPCanonPair_poly_split_reduce_of_bounds R cW kW cV kV hWPoly hVPoly⟩

end SplitReduce

/-! ## Section 5: Unconditional Canonical Pair Theorems, `WRP` / Pure-`EF` Instantiations, & Clocked Bridge

Combining `Reflection.concreteEFTFNPCanonPair_poly_reflection` and
`SplitReduce.concreteEFTFNPCanonPair_poly_split_reduce`, we discharge `IsCanonicalPairForEFTFNP`
unconditionally on `concreteEFTFNPCanonPair R`, derive the assumption-free feasible-interpolation
equivalence for every `CircuitTFNP` problem `R` (including `R = wrpCircuitTFNP` and pure Extended
Frege `R = botCircuitTFNP`), and provide the clocked-verifier bridge discharging
`IsCanonicalPairForEFTFNP R (efTFNPCanonPair R satV V)`. -/

/-- Direct `Type`-valued canonical-pair witness (`concreteEFTFNPCanonPair_isCanonical_of_bounds`):
given explicit polynomial bounds `(cW, kW)` for `R.outLen` and `(cV, kV)` for `R.verifier`,
constructs an explicit `IsCanonicalPairForEFTFNP R (concreteEFTFNPCanonPair R)` structure. -/
def concreteEFTFNPCanonPair_isCanonical_of_bounds (R : CircuitTFNP)
    (cW kW cV kV : Nat)
    (hWPoly : ∀ m : Nat, R.outLen m ≤ cW * (m + 1) ^ kW)
    (hVPoly : ∀ m : Nat, (R.verifier m).size ≤ cV * (m + 1) ^ kV) :
    IsCanonicalPairForEFTFNP R (concreteEFTFNPCanonPair R) where
  cRef := Reflection.cRefOf cW cV
  kRef := Reflection.kRefOf kW kV
  poly_reflection := Reflection.concreteEFTFNPCanonPair_poly_reflection_of_bounds R cW kW cV kV hWPoly hVPoly
  cEnc := SplitReduce.cEncOf cW cV
  kEnc := SplitReduce.kEncOf kW kV
  poly_split_reduce := SplitReduce.concreteEFTFNPCanonPair_poly_split_reduce_of_bounds R cW kW cV kV hWPoly hVPoly

/-- Unconditional canonicality of `concreteEFTFNPCanonPair R` for every `CircuitTFNP` problem `R`
(`concreteEFTFNPCanonPair_isCanonical`): discharges
`Nonempty (IsCanonicalPairForEFTFNP R (concreteEFTFNPCanonPair R))` with zero extra hypotheses. -/
theorem concreteEFTFNPCanonPair_isCanonical (R : CircuitTFNP) :
    Nonempty (IsCanonicalPairForEFTFNP R (concreteEFTFNPCanonPair R)) := by
  obtain ⟨cW, kW, hWPoly⟩ := R.outLen_poly
  obtain ⟨cV, kV, hVPoly⟩ := R.verifier_poly
  exact ⟨concreteEFTFNPCanonPair_isCanonical_of_bounds R cW kW cV kV hWPoly hVPoly⟩

/-- Direct `Type`-valued canonical-pair witness for pure Extended Frege (`R = botCircuitTFNP`)
with zero extra hypotheses. -/
def efConcreteCanonPair_isCanonical :
    IsCanonicalPairForEFTFNP botCircuitTFNP (concreteEFTFNPCanonPair botCircuitTFNP) :=
  concreteEFTFNPCanonPair_isCanonical_of_bounds botCircuitTFNP 1 0 1 0
    (fun _ => by simp [botCircuitTFNP])
    (fun _ => by simp [botCircuitTFNP, InterpCircuit.size])

/-- Assumption-free feasible-interpolation equivalence
(`ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable`):
for every `CircuitTFNP` problem `R`, `⟨EF, R⟩` admits polynomial feasible interpolation if and
only if its concrete implication-DAG canonical pair `concreteEFTFNPCanonPair R` is separable by
polynomial-size `InterpCircuit`s — with zero uninstantiated canonicality hypothesis. -/
theorem ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable (R : CircuitTFNP) :
    BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation (efTFNPSystem R) ↔
      PolySeparableDisjointPair (concreteEFTFNPCanonPair R) := by
  obtain ⟨hCan⟩ := concreteEFTFNPCanonPair_isCanonical R
  exact ef_tfnp_interpolation_iff_canon_pair_separable R (concreteEFTFNPCanonPair R) hCan

/-- Assumption-free cryptographic commitment barrier on `concreteEFTFNPCanonPair R`
(`crypto_commitment_blocks_concrete_canon_pair`): if `⟨EF, R⟩` refutes
the disjointness tautologies of any `CryptoCommitmentPair` `C` in polynomial size, then `⟨EF, R⟩`
cannot admit polynomial feasible interpolation and `concreteEFTFNPCanonPair R` is not polynomially
separable. -/
theorem crypto_commitment_blocks_concrete_canon_pair (R : CircuitTFNP)
    (C : BoundedDepthFregeAndInterpolation.CryptoCommitmentPair) {cRef kRef : Nat}
    (hPolyRef : ∀ n : Nat,
      ∃ π : EFTFNPProof R (C.toDisjointPair.splitCNF n).toCNF, π.size ≤ cRef * (n + 1) ^ kRef) :
    ¬ BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation (efTFNPSystem R) ∧
    ¬ PolySeparableDisjointPair (concreteEFTFNPCanonPair R) := by
  obtain ⟨hCan⟩ := concreteEFTFNPCanonPair_isCanonical R
  have h := crypto_commitment_blocks_ef_tfnp_interpolation R C hPolyRef
  exact ⟨h.1, h.2 (concreteEFTFNPCanonPair R) hCan⟩

/-- Concrete canonical-pair theorem for `⟨EF, WRP⟩` and pure Extended Frege
(`wrp_ef_tfnp_concrete_canon_pair_theorem`):
unconditionally establishes canonicality, the feasible-interpolation equivalence, and the
cryptographic commitment barrier for both `R = wrpCircuitTFNP` (`⟨EF, WRP⟩`) and
`R = botCircuitTFNP` (pure `EF`). -/
theorem wrp_ef_tfnp_concrete_canon_pair_theorem :
    Nonempty (IsCanonicalPairForEFTFNP wrpCircuitTFNP (concreteEFTFNPCanonPair wrpCircuitTFNP)) ∧
    (BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation (efTFNPSystem wrpCircuitTFNP) ↔
      PolySeparableDisjointPair (concreteEFTFNPCanonPair wrpCircuitTFNP)) ∧
    Nonempty (IsCanonicalPairForEFTFNP botCircuitTFNP (concreteEFTFNPCanonPair botCircuitTFNP)) ∧
    (BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation (efTFNPSystem botCircuitTFNP) ↔
      PolySeparableDisjointPair (concreteEFTFNPCanonPair botCircuitTFNP)) ∧
    (∀ (C : BoundedDepthFregeAndInterpolation.CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat,
        ∃ π : EFTFNPProof wrpCircuitTFNP (C.toDisjointPair.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
      ¬ PolySeparableDisjointPair (concreteEFTFNPCanonPair wrpCircuitTFNP)) ∧
    (∀ (C : BoundedDepthFregeAndInterpolation.CryptoCommitmentPair) (cRef kRef : Nat),
      (∀ n : Nat,
        ∃ π : EFTFNPProof botCircuitTFNP (C.toDisjointPair.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
      ¬ PolySeparableDisjointPair (concreteEFTFNPCanonPair botCircuitTFNP)) :=
  ⟨concreteEFTFNPCanonPair_isCanonical wrpCircuitTFNP,
   ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable wrpCircuitTFNP,
   ⟨efConcreteCanonPair_isCanonical⟩,
   ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable botCircuitTFNP,
   fun C _ _ hPoly => (crypto_commitment_blocks_concrete_canon_pair wrpCircuitTFNP C hPoly).2,
   fun C _ _ hPoly => (crypto_commitment_blocks_concrete_canon_pair botCircuitTFNP C hPoly).2⟩

/-- Clocked-verifier canonicality bridge (`efTFNPCanonPair_isCanonical_of_clocked_bridge`):
discharges `IsCanonicalPairForEFTFNP R (efTFNPCanonPair R satV V)` for
any clocked `BinaryMachine` SAT/refutation verifier pair `(satV, V)` equipped with polynomial
reflection and split-reduction witnesses, and equates polynomial separability of
`efTFNPCanonPair R satV V` with that of `concreteEFTFNPCanonPair R`. -/
theorem efTFNPCanonPair_isCanonical_of_clocked_bridge (R : CircuitTFNP)
    (satV : ClockedSATVerifier) (V : ClockedEFTFNPVerifier R)
    (cRef kRef cEnc kEnc : Nat)
    (hRef : ∀ n : Nat,
      ∃ π : EFTFNPProof R ((efTFNPCanonPair R satV V).splitCNF n).toCNF,
        π.size ≤ cRef * (n + 1) ^ kRef)
    (hSplit : ∀ {nA nB nZ : Nat} (F : BoundedDepthFregeAndInterpolation.SplitCNF nA nB nZ)
      (π : EFTFNPProof R F.toCNF),
      ∃ (m : Nat) (enc : MultiCircuit nZ m),
        enc.WellFormed ∧ m ≤ cEnc * (π.size + 1) ^ kEnc ∧ enc.size ≤ cEnc * (π.size + 1) ^ kEnc ∧
        (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) →
          ∃ wA : Assignment ((efTFNPCanonPair R satV V).witnessLenA m),
            ((efTFNPCanonPair R satV V).verifierA m).eval (concatAssign wA (enc.evalAssign z)) = true) ∧
        (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
          ∃ wB : Assignment ((efTFNPCanonPair R satV V).witnessLenB m),
            ((efTFNPCanonPair R satV V).verifierB m).eval (concatAssign wB (enc.evalAssign z)) = true)) :
    Nonempty (IsCanonicalPairForEFTFNP R (efTFNPCanonPair R satV V)) ∧
    (PolySeparableDisjointPair (efTFNPCanonPair R satV V) ↔
      PolySeparableDisjointPair (concreteEFTFNPCanonPair R)) := by
  let hCan : IsCanonicalPairForEFTFNP R (efTFNPCanonPair R satV V) :=
    ⟨cRef, kRef, hRef, cEnc, kEnc, hSplit⟩
  refine ⟨⟨hCan⟩, ?_⟩
  exact (ef_tfnp_interpolation_iff_canon_pair_separable R (efTFNPCanonPair R satV V) hCan).symm.trans
    (ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable R)

/-! ## Section 6: Concrete Multi-Round Query-Bounded Prover–Adversary Games Beyond `PHP`

We construct a choice-free generic compiler `queryBoundedAdversary_of_local_sat` turning any
`cap`-local satisfiability guarantee into a `QueryBoundedAdversary` against every semantic line
language `Lines : SemanticLineLanguage n`. Instantiating this on connected Tseitin graphs via
`connected_subcharge_sat` yields `gridTseitinQueryAdversary` on the 4D grid `gridTseitinCNF m hm`,
forcing unconditional `m ^ 4 ≤ π.size` lower bounds on every single-axiom semantic refutation
(`gridTseitin_adversary_semantic_size_lower_bound`). We also prove a concrete rank-`n` partial-inverse
local-consistency lemma for `WRP(n, n + 1)` over `𝔽₂` (`wrp_partial_inverse_on_proper_rows`). -/

/-- Choice-free multi-round query-bounded adversary compiler (`queryBoundedAdversary_of_local_sat`,
`[propext, Quot.sound]`): if every subset `S` of at most `cap` clauses from `cnf` is simultaneously
satisfiable, then the Adversary maintains the queried clause set `S` and answers semantic queries
over `ConstructiveKarpLipton.wordsOfLen n` monotonically up to budget `cap` without ever accepting
`Lines.bot`. -/
def queryBoundedAdversary_of_local_sat {n : Nat} (cnf : CNF n)
    (Lines : ParallelKtAndWeakProofBarrier.SemanticLineLanguage n) (cap : Nat)
    (hLoc : ∀ S : List (Clause n), S.length ≤ cap → (∀ c ∈ S, c ∈ cnf) →
      ∃ a : Assignment n, ∀ c ∈ S, Clause.eval c a = true) :
    QueryBoundedAdversary cnf Lines cap where
  State := { S : List (Clause n) // ∀ c ∈ S, c ∈ cnf }
  queriesUsed s := s.val.length
  consistent s line :=
    (ConstructiveKarpLipton.wordsOfLen n).all fun w =>
      !(s.val.all fun c => Clause.eval c (wordToAssign n w)) || Lines.eval line (wordToAssign n w)
  init := ⟨[], fun _ h => by cases h⟩
  init_zero := rfl
  refutes_bot s hs := by
    obtain ⟨a, ha⟩ := hLoc s.val hs s.property
    let w := ExtendedFregeTFNPWitnessing.assignToWord n a
    have hwMem : w ∈ ConstructiveKarpLipton.wordsOfLen n :=
      (ConstructiveKarpLipton.mem_wordsOfLen_iff n w).mpr (by simp [w, ExtendedFregeTFNPWitnessing.assignToWord])
    have hwAssign : wordToAssign n w = a := ExtendedFregeTFNPWitnessing.wordToAssign_assignToWord n a
    have hAll : (s.val.all fun c => Clause.eval c a) = true := List.all_eq_true.mpr ha
    cases hC : ((ConstructiveKarpLipton.wordsOfLen n).all fun w' =>
        !(s.val.all fun c => Clause.eval c (wordToAssign n w')) ||
          Lines.eval Lines.bot (wordToAssign n w')) with
    | false => rfl
    | true =>
        have hAt := List.all_eq_true.mp hC w hwMem
        rw [hwAssign, hAll, Lines.bot_eval a] at hAt
        cases hAt
  answer_axiom s _ cs hlen hcs line hsound := by
    refine ⟨⟨cs ++ s.val, fun c hc => (List.mem_append.mp hc).elim (hcs c) (s.property c)⟩,
      by simp only [List.length_append]; omega, ?_, ?_⟩
    · intro prev hprev
      rw [List.all_eq_true] at hprev ⊢
      intro w hw
      have hpw := hprev w hw
      dsimp only at hpw ⊢
      cases hsAll : (s.val.all fun c => Clause.eval c (wordToAssign n w)) with
      | false =>
          have hApp : ((cs ++ s.val).all fun c => Clause.eval c (wordToAssign n w)) = false := by
            rw [List.all_append, hsAll, Bool.and_false]
          rw [hApp]; rfl
      | true =>
          rw [hsAll] at hpw
          simp only [Bool.not_true, Bool.false_or] at hpw
          rw [hpw, Bool.or_true]
    · rw [List.all_eq_true]
      intro w _
      dsimp only
      cases hApp : ((cs ++ s.val).all fun c => Clause.eval c (wordToAssign n w)) with
      | false => rfl
      | true =>
          rw [List.all_append, Bool.and_eq_true] at hApp
          have hcsSat : ∀ c ∈ cs, Clause.eval c (wordToAssign n w) = true :=
            List.all_eq_true.mp hApp.1
          rw [hsound (wordToAssign n w) hcsSat, Bool.or_true]
  answer_infer s _ deps line hdeps hsound := by
    refine ⟨s, Nat.le_succ _, fun _ h => h, ?_⟩
    rw [List.all_eq_true]
    intro w hw
    cases hsAll : (s.val.all fun c => Clause.eval c (wordToAssign n w)) with
    | false => rfl
    | true =>
        have hdSat : ∀ d ∈ deps, Lines.eval d (wordToAssign n w) = true := fun d hd => by
          have hdw := List.all_eq_true.mp (hdeps d hd) w hw
          rw [hsAll] at hdw
          simpa using hdw
        rw [hsound (wordToAssign n w) hdSat, Bool.or_true]

/-- Constructive finite pigeonhole (`fin_pigeonhole_missing`, `[propext, Quot.sound]`):
any list `xs : List (Fin N)` of length strictly less than `N` omits some element `v₀ : Fin N`. -/
private theorem fin_pigeonhole_missing (N : Nat) (xs : List (Fin N)) (h : xs.length < N) :
    ∃ v₀ : Fin N, v₀ ∉ xs := by
  have hFiltLen : ∀ (a : Fin N) (ys : List (Fin N)), a ∈ ys →
      (ys.filter (fun u => decide (u.val ≠ a.val))).length + 1 ≤ ys.length := by
    intro a ys
    induction ys with
    | nil => intro hm; cases hm
    | cons y rest ih =>
        intro hm
        simp only [List.filter_cons, List.length_cons]
        rcases List.mem_cons.mp hm with rfl | hrest
        · have hSelf : decide (a.val ≠ a.val) = false := decide_eq_false (fun h => h rfl)
          rw [hSelf]
          have hle := List.length_filter_le (fun u : Fin N => decide (u.val ≠ a.val)) rest
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · have hrec := ih hrest
          cases hDec : decide (y.val ≠ a.val) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
          | true => simp only [↓reduceIte, List.length_cons]; omega
  have hSubLen : ∀ (l ys : List (Fin N)), l.Nodup → (∀ x ∈ l, x ∈ ys) → l.length ≤ ys.length := by
    intro l
    induction l with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
        intro ys hnd hsub
        obtain ⟨hNotIn, hndRest⟩ := List.nodup_cons.mp hnd
        have haMem : a ∈ ys := hsub a List.mem_cons_self
        let ys' := ys.filter (fun u => decide (u.val ≠ a.val))
        have hSubE : ∀ x ∈ rest, x ∈ ys' := fun x hx =>
          List.mem_filter.mpr ⟨hsub x (List.mem_cons_of_mem a hx),
            decide_eq_true fun hxa => hNotIn (by have : x = a := Fin.ext hxa; subst this; exact hx)⟩
        have hLenE : ys'.length + 1 ≤ ys.length := hFiltLen a ys haMem
        have hRec := ih ys' hndRest hSubE
        simp only [List.length_cons]; omega
  cases hFilt : (List.finRange N).filter (fun v => !xs.any (fun u => decide (u.val = v.val))) with
  | nil =>
      exfalso
      have hAll : ∀ v ∈ List.finRange N, v ∈ xs := fun v hv => by
        cases hAny : xs.any (fun u => decide (u.val = v.val)) with
        | true =>
            obtain ⟨u, huMem, huEq⟩ := List.any_eq_true.mp hAny
            exact (Fin.ext (of_decide_eq_true huEq)) ▸ huMem
        | false =>
            have hIn : v ∈ (List.finRange N).filter
                (fun w => !xs.any (fun u => decide (u.val = w.val))) :=
              List.mem_filter.mpr ⟨hv, by rw [hAny]; rfl⟩
            rw [hFilt] at hIn; cases hIn
      have hLe := hSubLen (List.finRange N) xs (List.nodup_finRange N) hAll
      rw [List.length_finRange] at hLe
      omega
  | cons v₀ _ =>
      have hMem : v₀ ∈ (List.finRange N).filter
          (fun w => !xs.any (fun u => decide (u.val = w.val))) := by
        rw [hFilt]; exact List.mem_cons_self
      have hNotAny : xs.any (fun u => decide (u.val = v₀.val)) = false := by
        have h2 := (List.mem_filter.mp hMem).2
        cases hA : xs.any (fun u => decide (u.val = v₀.val)) with
        | false => rfl
        | true => rw [hA] at h2; cases h2
      refine ⟨v₀, fun hIn => ?_⟩
      have hTrue : xs.any (fun u => decide (u.val = v₀.val)) = true :=
        List.any_eq_true.mpr ⟨v₀, hIn, decide_eq_true rfl⟩
      rw [hTrue] at hNotAny; cases hNotAny

/-- Deterministic owner-vertex finder for clauses in `tseitinCNF G charge`. -/
private def tseitinClauseOwner (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hpos : 0 < G.numV) (c : Clause G.numE) : Fin G.numV :=
  match (List.finRange G.numV).find? (fun v => decide (c ∈ parityClausesAux (incEdges G v) (charge v))) with
  | some v => v
  | none => ⟨0, hpos⟩

private theorem tseitinClauseOwner_spec (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hpos : 0 < G.numV) {c : Clause G.numE} (hc : c ∈ tseitinCNF G charge) :
    c ∈ parityClausesAux (incEdges G (tseitinClauseOwner G charge hpos c))
      (charge (tseitinClauseOwner G charge hpos c)) := by
  dsimp only [tseitinClauseOwner]
  cases hf : (List.finRange G.numV).find?
      (fun v => decide (c ∈ parityClausesAux (incEdges G v) (charge v))) with
  | some v =>
      have hDec := List.find?_some hf
      exact of_decide_eq_true hDec
  | none =>
      exfalso
      obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
      have hF := List.find?_eq_none.mp hf v hv
      exact hF (decide_eq_true hcv)

/-- Concrete multi-round `QueryBoundedAdversary` on any connected Tseitin graph `G`
(`tseitinQueryAdversary`, `[propext, Quot.sound]`): maintains consistency for up to `G.numV - 1`
clause queries by exploiting `connected_subcharge_sat` on an unqueried vertex. -/
def tseitinQueryAdversary (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hconn : IsConnected G) (hpos : 0 < G.numV)
    (Lines : ParallelKtAndWeakProofBarrier.SemanticLineLanguage G.numE) :
    QueryBoundedAdversary (tseitinCNF G charge) Lines (G.numV - 1) :=
  queryBoundedAdversary_of_local_sat (tseitinCNF G charge) Lines (G.numV - 1) fun S hSLen hSCnf => by
    let verts : List (Fin G.numV) := S.map (tseitinClauseOwner G charge hpos)
    have hVLen : verts.length < G.numV := by
      dsimp only [verts]; rw [List.length_map]; omega
    obtain ⟨v₀, hv₀⟩ := fin_pigeonhole_missing G.numV verts hVLen
    obtain ⟨a, ha⟩ := connected_subcharge_sat G charge hconn verts ⟨v₀, hv₀⟩
    refine ⟨a, fun c hcS => ?_⟩
    let v := tseitinClauseOwner G charge hpos c
    have hvMem : v ∈ verts := List.mem_map.mpr ⟨c, hcS, rfl⟩
    have hPar : parityAt G v a = charge v :=
      of_decide_eq_true (List.all_eq_true.mp ha v hvMem)
    have hClMem : c ∈ parityClausesAux (incEdges G v) (charge v) :=
      tseitinClauseOwner_spec G charge hpos (hSCnf c hcS)
    have hAllSat : (parityClausesAux (incEdges G v) (charge v)).eval a = true := by
      rw [parityClausesAux_eval]
      exact beq_iff_eq.mpr hPar
    exact List.all_eq_true.mp hAllSat c hClMem

/-- Concrete multi-round `QueryBoundedAdversary` on the 4D grid Tseitin formula `gridTseitinCNF m hm`
(`gridTseitinQueryAdversary`, `[propext, Quot.sound]`), answering up to `m ^ 4 - 1` single-clause
queries in any semantic line language `Lines`. -/
def gridTseitinQueryAdversary (m : Nat) (hm : 2 ≤ m)
    (Lines : ParallelKtAndWeakProofBarrier.SemanticLineLanguage (grid4Graph m hm).numE) :
    QueryBoundedAdversary (gridTseitinCNF m hm) Lines (m ^ 4 - 1) :=
  tseitinQueryAdversary (grid4Graph m hm) (grid4OddCharge m hm) (grid4Graph_connected m hm)
    (by dsimp only [grid4Graph]; exact Nat.pow_pos (by omega)) Lines

/-- Unconditional multi-round Prover–Adversary lower bound on `gridTseitinCNF m hm`
(`gridTseitin_adversary_semantic_size_lower_bound`, `[propext, Quot.sound]`):
every single-axiom semantic refutation `π` of `gridTseitinCNF m hm` in ANY semantic line language
`Lines` (Resolution, Cutting Planes, Polynomial Calculus, Frege, or arbitrary Boolean circuits)
has size at least `m ^ 4`. -/
theorem gridTseitin_adversary_semantic_size_lower_bound (m : Nat) (hm : 2 ≤ m)
    (Lines : ParallelKtAndWeakProofBarrier.SemanticLineLanguage (grid4Graph m hm).numE)
    (π : ParallelKtAndWeakProofBarrier.SemanticRefutation Lines (gridTseitinCNF m hm))
    (hfan : π.maxAxiomFanIn ≤ 1) :
    m ^ 4 ≤ π.size := by
  have hlt := (adversary_strategy_forces_proof_size_lower_bound (gridTseitinCNF m hm)).2
    Lines (m ^ 4 - 1) (gridTseitinQueryAdversary m hm Lines) π hfan
  have hpos : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
  omega

/-- Concrete rank-`n` partial inverse for `WRP(n, n + 1)` over `𝔽₂`
(`wrp_partial_inverse_on_proper_rows`, `[propext, Quot.sound]`): for any list `rows` of at most
`n` row indices of `I_{n+1}`, there exist explicit binary matrices `A : F2Matrix (n + 1) n` and
`B : F2Matrix n (n + 1)` whose `𝔽₂`-product `A · B` agrees identically with `I_{n+1}` on every
queried row `i ∈ rows` and every column `j : Fin (n + 1)`. -/
theorem wrp_partial_inverse_on_proper_rows (n : Nat) (rows : List (Fin (n + 1)))
    (hlen : rows.length ≤ n) :
    ∃ (A : F2Matrix (n + 1) n) (B : F2Matrix n (n + 1)),
      ∀ i ∈ rows, ∀ j : Fin (n + 1), f2MatMul A B i j = f2Id (n + 1) i j := by
  obtain ⟨r₀, hr₀⟩ := fin_pigeonhole_missing (n + 1) rows (by omega)
  let colOf : Fin (n + 1) → Nat := fun i => if i.val < r₀.val then i.val else i.val - 1
  let A : F2Matrix (n + 1) n := fun i k => decide (i ≠ r₀ ∧ colOf i = k.val)
  let B : F2Matrix n (n + 1) := fun k j => A j k
  refine ⟨A, B, fun i hi j => ?_⟩
  have hiNe : i ≠ r₀ := fun h => hr₀ (h ▸ hi)
  have hcolLt : colOf i < n := by
    dsimp only [colOf]
    split_ifs with hlt
    · omega
    · have : i.val ≠ r₀.val := fun h => hiNe (Fin.ext h)
      omega
  let k0 : Fin n := ⟨colOf i, hcolLt⟩
  have hTerm : ∀ k : Fin n, (A i k && B k j) = (if k = k0 then decide (i = j) else false) := by
    intro k
    by_cases hk : k = k0
    · subst hk
      have hAik : A i k0 = true := decide_eq_true ⟨hiNe, rfl⟩
      have hBkj : B k0 j = decide (i = j) := by
        dsimp only [B, A, k0]
        by_cases hij : i = j
        · subst hij
          rw [decide_eq_true rfl]
          exact decide_eq_true ⟨hiNe, rfl⟩
        · simp only [hij, decide_false]
          refine decide_eq_false fun ⟨hjNe, hcolEq⟩ => hij (Fin.ext ?_)
          dsimp only [colOf] at hcolEq
          have hiV : i.val ≠ r₀.val := fun h => hiNe (Fin.ext h)
          have hjV : j.val ≠ r₀.val := fun h => hjNe (Fin.ext h)
          split_ifs at hcolEq <;> omega
      rw [hAik, Bool.true_and, hBkj]; simp only [↓reduceIte]
    · have hAik : A i k = false :=
        decide_eq_false fun ⟨_, hEq⟩ => hk (Fin.ext hEq.symm)
      rw [hAik, Bool.false_and]; simp only [hk, ↓reduceIte]
  have hFoldSingle : ∀ (l : List (Fin n)) (init : Bool), l.Nodup →
      l.foldl (fun acc k => xor acc (if k = k0 then decide (i = j) else false)) init =
        if l.any (fun u => decide (u.val = k0.val)) then xor init (decide (i = j)) else init := by
    intro l
    induction l with
    | nil => intro init _; rfl
    | cons a rest ih =>
        intro init hnd
        obtain ⟨hNotIn, hndRest⟩ := List.nodup_cons.mp hnd
        simp only [List.foldl_cons, List.any_cons]
        rw [ih _ hndRest]
        by_cases ha : a = k0
        · subst ha
          have hRestFalse : rest.any (fun u => decide (u.val = k0.val)) = false := by
            cases hAny : rest.any (fun u => decide (u.val = k0.val)) with
            | false => rfl
            | true =>
                obtain ⟨u, huMem, huEq⟩ := List.any_eq_true.mp hAny
                exact False.elim (hNotIn (Fin.ext (of_decide_eq_true huEq) ▸ huMem))
          simp only [↓reduceIte, hRestFalse, Bool.false_eq_true, decide_true, Bool.true_or]
        · have haVal : decide (a.val = k0.val) = false :=
            decide_eq_false fun h => ha (Fin.ext h)
          simp only [ha, ↓reduceIte, Bool.xor_false, haVal, Bool.false_or]
  dsimp only [f2MatMul, f2Dot, f2Id]
  have hFunEq : (fun acc (k : Fin n) => xor acc (A i k && B k j)) =
      (fun acc (k : Fin n) => xor acc (if k = k0 then decide (i = j) else false)) := by
    funext acc k; rw [hTerm k]
  rw [hFunEq, hFoldSingle (List.finRange n) false (List.nodup_finRange n)]
  have hInFR : (List.finRange n).any (fun u => decide (u.val = k0.val)) = true :=
    List.any_eq_true.mpr ⟨k0, List.mem_finRange k0, decide_eq_true rfl⟩
  simp only [hInFR, ↓reduceIte, Bool.false_xor]

/-- Unified synthesis (`ef_tfnp_canon_pair_and_adversary_synthesis`): packages:
1. unconditional canonicality of `concreteEFTFNPCanonPair R` for every `R : CircuitTFNP` (plus the
   direct `Type`-valued witness `efConcreteCanonPair_isCanonical` for pure `EF`);
2. the assumption-free feasible-interpolation equivalence
   `AdmitsPolyFeasibleInterpolation (efTFNPSystem R) ↔ PolySeparableDisjointPair (concreteEFTFNPCanonPair R)`;
3. concrete instantiations and cryptographic commitment barriers for `⟨EF, WRP⟩` and pure `EF`;
4. the concrete multi-round query-bounded Prover–Adversary lower bound `m ^ 4 ≤ π.size` on
   `gridTseitinCNF m hm` for every single-axiom semantic refutation in any semantic line language; and
5. concrete rank-`n` partial inverses matching `I_{n+1}` on any `≤ n` rows of `WRP(n, n + 1)`. -/
theorem ef_tfnp_canon_pair_and_adversary_synthesis :
    (∀ R : CircuitTFNP, Nonempty (IsCanonicalPairForEFTFNP R (concreteEFTFNPCanonPair R))) ∧
    (∀ R : CircuitTFNP,
      BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation (efTFNPSystem R) ↔
        PolySeparableDisjointPair (concreteEFTFNPCanonPair R)) ∧
    (∀ (R : CircuitTFNP) (C : BoundedDepthFregeAndInterpolation.CryptoCommitmentPair)
      (cRef kRef : Nat),
      (∀ n : Nat,
        ∃ π : EFTFNPProof R (C.toDisjointPair.splitCNF n).toCNF,
          π.size ≤ cRef * (n + 1) ^ kRef) →
      ¬ BoundedDepthFregeAndInterpolation.AdmitsPolyFeasibleInterpolation (efTFNPSystem R) ∧
      ¬ PolySeparableDisjointPair (concreteEFTFNPCanonPair R)) ∧
    (∀ (m : Nat) (hm : 2 ≤ m)
      (Lines : ParallelKtAndWeakProofBarrier.SemanticLineLanguage (grid4Graph m hm).numE)
      (π : ParallelKtAndWeakProofBarrier.SemanticRefutation Lines (gridTseitinCNF m hm)),
      π.maxAxiomFanIn ≤ 1 → m ^ 4 ≤ π.size) ∧
    (∀ (n : Nat) (rows : List (Fin (n + 1))), rows.length ≤ n →
      ∃ (A : F2Matrix (n + 1) n) (B : F2Matrix n (n + 1)),
        ∀ i ∈ rows, ∀ j : Fin (n + 1), f2MatMul A B i j = f2Id (n + 1) i j) :=
  ⟨concreteEFTFNPCanonPair_isCanonical,
   ef_tfnp_feasible_interpolation_iff_concrete_canon_pair_separable,
   fun R C _ _ hPoly => crypto_commitment_blocks_concrete_canon_pair R C hPoly,
   gridTseitin_adversary_semantic_size_lower_bound,
   wrp_partial_inverse_on_proper_rows⟩

end PNP.EFTFNPCanonicalPair
