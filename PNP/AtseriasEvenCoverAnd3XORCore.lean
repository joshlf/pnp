/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.HrubesPudlakRandomCNFCPLB
import PNP.AlgebraicProofCore
import PNP.AC02FregeResXorSim
import PNP.TC0FregeParitySim
import PNP.BKPSSuperlinearResolutionLB

/-!
# Even-Cover, Mismatch, `2`-Projection, & Spectral Unsatisfiability Certificates

Formalizes the algebraic, combinatorial, and spectral sufficient conditions for unsatisfiability of
`k`-CNFs and `3`-CNFs central to Atserias (*J. ACM* 51(2):281–311, 2004), Feige (2002),
Friedman–Goerdt (2001), Goerdt–Krivelevich (2001), and Feige–Kim–Ofek (2006), together with their
exact compilation into `PC_{𝔽₂}`, `Res(⊕)`, `AC⁰[2]`-Frege, `TC⁰`-Frege (`PKT`), and `DAGRes`:

1. **`𝔽₂` & `k`-CNF Even-Cover Witnesses (`Section 1`):**
   - `F2EvenCover` and `EvenCoverWitness`: subsets of parity constraints (`parityClausesAux`) inside a
     `CNF n` (and `KCNF3XORBlockCover` inside a `KCNF n 3 m`) in which every variable occurs an even
     number of times while the right-hand-side parity sums to `1`, certifying unconditional
     unsatisfiability (`f2EvenCover_unsat`, `evenCoverWitness_unsat`, `kcnf3XORBlockCover_unsat`).

2. **`2`-SAT Projection & Mismatch-Cover Certificates (`Section 2`):**
   - `TwoClauseProjWitness`: `2`-clause projections derived directly or by single-pivot resolution from
     `cnf` together with an implication contradiction cycle (`TwoReach`), certifying unsatisfiability
     (`twoClauseProjWitness_unsat`) and compiling to linear-size `DAGRes` refutations
     (`twoClauseProjWitness_to_dagRes`).
   - `MismatchCover` & `SignedPairSpectralCert`: exact cubic polynomial identity over `{±1}^n` for
     `3`-CNFs (`kcnf3_sat_polynomial_identity`), isolating linear imbalance, the symmetric signed
     pair-adjacency matrix `pairAdjMatrix F α`, and cubic-cancelled mismatch terms
     (`signedPairSpectralCert_unsat`, `mismatchCover_unsat`).

3. **Friedman–Goerdt Pair-Graph Spectral Refutation Certificates (`Section 3`):**
   - `RayleighBound`, `ZeroSumRayleighBound`, mean-shift invariance (`zeroSumRayleighBound_sub_const`),
     Gershgorin row-sum (`rayleighBound_of_rowSum_le`), Frobenius norm (`rayleighBound_of_frobenius_sq`),
     and Gram/spectral-sum (`rayleighBound_of_gram`) bounds.
   - `PairGraphSpectralCert`: non-negative symmetric matrix `M` over `Lit n × Lit n` supported on
     direct or single-pivot resolved `4`-clauses of `F.toCNF`, certifying `F.toCNF.Unsatisfiable`
     unconditionally whenever the total edge weight dominates the `1^⊥`-spectral bound and degree
     deviation (`pairGraphSpectralCert_unsat`).

4. **Exact Proof-System Compilations (`Section 4`):**
   - `evenCover_to_pcF2`: every width-`≤ w`, `t`-block `EvenCoverWitness cnf` compiles to an explicit
     `PCProof (ZMod 2)` refutation of degree `≤ W.width` (and hence `≤ max W.width 1`) and size
     polynomial in `t` and `2 ^ W.width` via telescoping summation of `clausePoly (ZMod 2)` over
     `parityClausesAux`.
   - `evenCover_to_resXor`, `evenCover_to_ac02_frege`, and `evenCover_to_tc0_frege`: exact
     compilations into `ParityExtendedResProof` (`≤ 2 * t + 3` steps), depth-`6` `AC⁰[2]`-Frege, and
     depth-`26` `TC⁰`-Frege (`PKT`) with bounds independent of unrelated long clauses in `cnf`.

## References

- Albert Atserias (2004), *"On sufficient conditions for unsatisfiability of random formulas"*,
  *J. ACM* 51(2):281–311 (`doi:10.1145/972639.972645`; preliminary *LICS 2002*).
- Joel Friedman and Andreas Goerdt (2001/2005), *"Recognizing more unsatisfiable random 3-SAT
  instances efficiently"*, *ICALP 2001* / *Random Struct. Algorithms* 26(1–2).
- Uriel Feige, Jeong Han Kim, and Eran Ofek (2006), *"Witnesses for non-satisfiability of dense
  random 3CNF formulas"*, *Random Struct. Algorithms* 28(3).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AtseriasEvenCoverAnd3XORCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot)
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.AlgebraicProofCore
open PNP.BKPSSuperlinearResolutionLB
open PNP.TC0Frege

/-! ## Section 1: `𝔽₂` & `k`-CNF Even-Cover Unsatisfiability Witnesses -/

/-- An `𝔽₂` even-cover certificate for linear system `M · x = b`: active rows selected by
`u : Fin m → Bool` cover every variable an even number of times while summing to odd RHS parity. -/
def F2EvenCover {m n : Nat} (M : F2Matrix m n) (b u : Fin m → Bool) : Prop :=
  (∀ j : Fin n, f2Dot u (fun i => M i j) = false) ∧ f2Dot u b = true

/-- Every `F2EvenCover` unconditionally certifies unsatisfiability of `f2LinearSystemCNF M b`. -/
theorem f2EvenCover_unsat {m n : Nat} {M : F2Matrix m n} {b u : Fin m → Bool}
    (h : F2EvenCover M b u) : (f2LinearSystemCNF M b).Unsatisfiable :=
  f2LinearSystem_unsat_of_dual_cert M b u h.1 h.2

/-- A single parity constraint `⊕_{v ∈ vars} x_v = rhs` over `Fin n`. -/
structure EvenCoverBlock (n : Nat) where
  vars : List (Fin n)
  rhs : Bool
  deriving DecidableEq, Repr

/-- Every clause of `parityClausesAux blk.vars blk.rhs` belongs to `cnf` for every block in `blocks`. -/
def ParityCNFContained {n : Nat} (cnf : CNF n) (blocks : List (EvenCoverBlock n)) : Prop :=
  ∀ blk ∈ blocks, ∀ c ∈ parityClausesAux blk.vars blk.rhs, c ∈ cnf

/-- Sub-CNF spanned by a list of `EvenCoverBlock`s via `parityClausesAux`. -/
def blocksToCNF {n : Nat} (blocks : List (EvenCoverBlock n)) : CNF n :=
  blocks.flatMap fun blk => parityClausesAux blk.vars blk.rhs

/-- Every clause of `blocksToCNF blocks` belongs to `cnf` when `ParityCNFContained cnf blocks` holds. -/
theorem blocksToCNF_subset {n : Nat} {cnf : CNF n} {blocks : List (EvenCoverBlock n)}
    (h : ParityCNFContained cnf blocks) : ∀ c ∈ blocksToCNF blocks, c ∈ cnf := by
  intro c hc
  rw [blocksToCNF, List.mem_flatMap] at hc
  rcases hc with ⟨blk, hblk, hmem⟩
  exact h blk hblk c hmem

/-- An even-cover contradiction witness embedded inside an arbitrary `cnf : CNF n`: a list of parity
blocks whose `parityClausesAux` expansions are contained in `cnf`, such that every variable appears an
even number of times in the active blocks while their `rhs` parities sum to `true`. -/
structure EvenCoverWitness {n : Nat} (cnf : CNF n) where
  blocks : List (EvenCoverBlock n)
  contained : ParityCNFContained cnf blocks
  evenVars : ∀ v : Fin n, countEq (blocks.flatMap EvenCoverBlock.vars) v % 2 = 0
  oddRhs : xorList EvenCoverBlock.rhs blocks = true

/-- Number of parity blocks in an `EvenCoverWitness`. -/
def EvenCoverWitness.blockCount {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) : Nat :=
  W.blocks.length

/-- Maximum variable-list length across all blocks in an `EvenCoverWitness`. -/
def EvenCoverWitness.width {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) : Nat :=
  W.blocks.foldl (fun acc blk => max acc blk.vars.length) 0

private theorem ec_list_foldl_max_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat),
      init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init
  | [], init => ⟨le_rfl, fun _ h => nomatch h⟩
  | a :: as, init => by
      have ih := ec_list_foldl_max_le f as (max init (f a))
      refine ⟨le_trans (le_max_left _ _) ih.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right _ _) ih.1
      · exact ih.2 x hmem

/-- Every block in `W.blocks` has variable count at most `W.width`. -/
theorem EvenCoverWitness.vars_length_le_width {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf)
    {blk : EvenCoverBlock n} (hblk : blk ∈ W.blocks) : blk.vars.length ≤ W.width :=
  (ec_list_foldl_max_le (fun b : EvenCoverBlock n => b.vars.length) W.blocks 0).2 blk hblk

private theorem ec_xorList_append {α : Type} (f : α → Bool) :
    ∀ l₁ l₂ : List α, xorList f (l₁ ++ l₂) = xor (xorList f l₁) (xorList f l₂)
  | [], l₂ => by simp [xorList]
  | x :: xs, l₂ => by
      rw [List.cons_append, xorList, xorList, ec_xorList_append f xs l₂, Bool.xor_assoc]

private theorem xorList_map_blocks_eq {n : Nat} (a : Assignment n) :
    ∀ bs : List (EvenCoverBlock n),
      (∀ blk ∈ bs, xorList a blk.vars = blk.rhs) →
      xorList a (bs.flatMap EvenCoverBlock.vars) = xorList EvenCoverBlock.rhs bs
  | [], _ => rfl
  | blk :: rest, h => by
      have h1 := h blk List.mem_cons_self
      have h2 := xorList_map_blocks_eq a rest fun b hb => h b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons, ec_xorList_append, h1, h2]
      rfl

private theorem xorList_eq_false_of_even {n : Nat} (a : Assignment n) (xs : List (Fin n))
    (heven : ∀ v : Fin n, countEq xs v % 2 = 0) : xorList a xs = false := by
  rw [← xorList_parityCancel]
  have hnil : parityCancel n xs = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    dsimp only [parityCancel] at hv
    have hf := (List.mem_filter.mp hv).2
    have h0 := heven v
    rw [h0] at hf
    cases hf
  rw [hnil]
  rfl

/-- Unconditional soundness of `EvenCoverWitness`: any `EvenCoverWitness cnf` forces
`cnf.Unsatisfiable`. -/
theorem evenCoverWitness_unsat {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hblocks : ∀ blk ∈ W.blocks, xorList a blk.vars = blk.rhs := by
        intro blk hblk
        have hc : (parityClausesAux blk.vars blk.rhs).eval a = true :=
          (CNF.eval_eq_true_iff _ a).mpr fun c hc =>
            (CNF.eval_eq_true_iff cnf a).mp ha c (W.contained blk hblk c hc)
        rw [parityClausesAux_eval] at hc
        exact beq_iff_eq.mp hc
      have hsum1 := xorList_map_blocks_eq a W.blocks hblocks
      have hsum0 := xorList_eq_false_of_even a (W.blocks.flatMap EvenCoverBlock.vars) W.evenVars
      rw [hsum0, W.oddRhs] at hsum1
      cases hsum1

/-- Specialization of `EvenCoverWitness` to `3`-CNFs (`KCNF n 3 m`) where every block has
width at most `3` (`3`-XOR block cover). -/
structure KCNF3XORBlockCover {n m : Nat} (F : KCNF n 3 m) where
  witness : EvenCoverWitness F.toCNF
  width_le : witness.width ≤ 3

/-- Every `KCNF3XORBlockCover F` unconditionally certifies `F.toCNF.Unsatisfiable`. -/
theorem kcnf3XORBlockCover_unsat {n m : Nat} {F : KCNF n 3 m} (C : KCNF3XORBlockCover F) :
    F.toCNF.Unsatisfiable :=
  evenCoverWitness_unsat C.witness

/-! ## Section 2: `2`-SAT Projection & Feige–Kim–Ofek Mismatch-Cover Certificates -/

/-- Derivation justification for a single `2`-clause `(l₁, l₂)` inside `cnf : CNF n`:
either `[l₁, l₂] ∈ cnf` directly, or two clauses in `cnf` resolve on pivot `v` to `[l₁, l₂]`. -/
inductive TwoClauseSource {n : Nat} (cnf : CNF n) (p : TwoClause n) : Type where
  | direct (h : twoClauseToClause p ∈ cnf)
  | resolved (v : Fin n) (cL cR : Clause n) (hcL : cL ∈ cnf) (hcR : cR ∈ cnf)
      (hL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ twoClauseToClause p)
      (hR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ twoClauseToClause p)

/-- Witness extracting an unsatisfiable `2`-CNF `G` from `cnf : CNF n` via direct or single-pivot
clauses together with a Krom implication contradiction cycle on variable `v`. -/
structure TwoClauseProjWitness {n : Nat} (cnf : CNF n) where
  clauses : List (TwoClause n)
  sources : ∀ p ∈ clauses, TwoClauseSource cnf p
  contraVar : Fin n
  reachTF : TwoReach clauses ⟨contraVar, true⟩ ⟨contraVar, false⟩
  reachFT : TwoReach clauses ⟨contraVar, false⟩ ⟨contraVar, true⟩

private theorem twoClauseSource_sound {n : Nat} {cnf : CNF n} {p : TwoClause n}
    (src : TwoClauseSource cnf p) {a : Assignment n} (ha : cnf.eval a = true) :
    (twoClauseToClause p).eval a = true := by
  cases src with
  | direct h => exact (CNF.eval_eq_true_iff cnf a).mp ha _ h
  | resolved v cL cR hcL hcR hL hR =>
      have haL := (Clause.eval_eq_true_iff cL a).mp ((CNF.eval_eq_true_iff cnf a).mp ha cL hcL)
      have haR := (Clause.eval_eq_true_iff cR a).mp ((CNF.eval_eq_true_iff cnf a).mp ha cR hcR)
      rcases haL with ⟨lL, hlL, evL⟩
      rcases haR with ⟨lR, hlR, evR⟩
      rw [Clause.eval_eq_true_iff]
      rcases hL lL hlL with rfl | hpL
      · rcases hR lR hlR with rfl | hpR
        · dsimp only [Lit.eval] at evL evR
          cases hv : a v <;> simp [hv] at evL evR
        · exact ⟨lR, hpR, evR⟩
      · exact ⟨lL, hpL, evL⟩

private theorem twoReach_eval_imp {n : Nat} (G : List (TwoClause n)) (a : Assignment n)
    (hG : (twoCNFToCNF G).eval a = true) :
    ∀ ⦃x y : Lit n⦄, TwoReach G x y → x.eval a = true → y.eval a = true := by
  intro x y hxy
  induction hxy with
  | refl => exact id
  | @tail b c _ hbc ih =>
      intro hx
      have hb := ih hx
      have hclause : ∀ p ∈ G, (twoClauseToClause p).eval a = true := fun p hp =>
        (CNF.eval_eq_true_iff _ a).mp hG _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
      dsimp only [TwoEdge] at hbc
      rcases hbc with hm | hm
      · have hev := hclause _ hm
        simp only [twoClauseToClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hev
        dsimp only [litNeg, Lit.eval] at hev hb ⊢
        cases hs : b.sign <;> cases ha : a b.var <;> simp [hs, ha] at hb hev ⊢ <;> exact hev
      · have hev := hclause _ hm
        simp only [twoClauseToClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hev
        dsimp only [litNeg, Lit.eval] at hev hb ⊢
        cases hs : b.sign <;> cases ha : a b.var <;> simp [hs, ha] at hb hev ⊢ <;> exact hev

/-- Unconditional soundness of `TwoClauseProjWitness`: any extracted `2`-CNF contradiction cycle
forces `cnf.Unsatisfiable`. -/
theorem twoClauseProjWitness_unsat {n : Nat} {cnf : CNF n} (W : TwoClauseProjWitness cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hG : (twoCNFToCNF W.clauses).eval a = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
        exact twoClauseSource_sound (W.sources p hp) ha
      cases hv : a W.contraVar
      · have hft : (⟨W.contraVar, false⟩ : Lit n).eval a = true := by simp [Lit.eval, hv]
        have ht := twoReach_eval_imp W.clauses a hG W.reachFT hft
        simp [Lit.eval, hv] at ht
      · have htf : (⟨W.contraVar, true⟩ : Lit n).eval a = true := by simp [Lit.eval, hv]
        have hf := twoReach_eval_imp W.clauses a hG W.reachTF htf
        simp [Lit.eval, hv] at hf

private theorem ec_dagStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (s1 s2 : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid cnf prev (s1 ++ s2) =
        (dagStepsValid cnf prev s1 &&
          dagStepsValid cnf (prev ++ s1.map DAGResStep.clause) s2)
  | [], s2, prev => by simp [dagStepsValid]
  | x :: xs, s2, prev => by
      simp only [List.cons_append, dagStepsValid, List.map_cons]
      have happ : prev ++ x.clause :: xs.map DAGResStep.clause =
          (prev ++ [x.clause]) ++ xs.map DAGResStep.clause := by simp
      rw [ec_dagStepsValid_append cnf xs s2 (prev ++ [x.clause]), happ, Bool.and_assoc]

private def dagOneTwoClauseSteps {n : Nat} (cnf : CNF n) (baseIdx : Nat) (p : TwoClause n) :
    TwoClauseSource cnf p → List (DAGResStep n)
  | .direct _ => [.axiomClause (twoClauseToClause p)]
  | .resolved v cL cR _ _ _ _ =>
      if ⟨v, true⟩ ∈ cL then
        if ⟨v, false⟩ ∈ cR then
          [.axiomClause cL, .axiomClause cR, .resolve v baseIdx (baseIdx + 1) (twoClauseToClause p)]
        else [.axiomClause cR, .weaken baseIdx (twoClauseToClause p)]
      else [.axiomClause cL, .weaken baseIdx (twoClauseToClause p)]

private theorem dagOneTwoClauseSteps_weaken_spec {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (p : TwoClause n) (c : Clause n) (hc : c ∈ cnf) (hsub : ∀ l ∈ c, l ∈ twoClauseToClause p) :
    let steps : List (DAGResStep n) := [.axiomClause c, .weaken prev.length (twoClauseToClause p)]
    let out := prev ++ steps.map DAGResStep.clause
    dagStepsValid cnf prev steps = true ∧
    1 ≤ steps.length ∧ steps.length ≤ 3 ∧
    out[prev.length + steps.length - 1]? = some (twoClauseToClause p) := by
  have hsubB : c.all (fun l => decide (l ∈ twoClauseToClause p)) = true := by
    rw [List.all_eq_true]
    exact fun l hl => decide_eq_true (hsub l hl)
  have hval : dagStepsValid cnf prev [.axiomClause c, .weaken prev.length (twoClauseToClause p)] = true := by
    dsimp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause]
    let out1 := prev ++ [c]
    have hg : out1[prev.length]? = some c := by
      dsimp only [out1]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    dsimp only [out1] at hg
    rw [hg]
    simp [hc, hsubB]
  refine ⟨hval, by simp, by simp, ?_⟩
  rw [List.map_cons, List.map_singleton]
  dsimp only [DAGResStep.clause]
  rw [List.length_cons, List.length_singleton, List.getElem?_append_right (by omega),
    show prev.length + (0 + 1 + 1) - 1 - prev.length = 1 by omega]
  rfl

private theorem dagOneTwoClauseSteps_spec {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (p : TwoClause n) (src : TwoClauseSource cnf p) :
    let steps := dagOneTwoClauseSteps cnf prev.length p src
    let out := prev ++ steps.map DAGResStep.clause
    dagStepsValid cnf prev steps = true ∧
    1 ≤ steps.length ∧ steps.length ≤ 3 ∧
    out[prev.length + steps.length - 1]? = some (twoClauseToClause p) := by
  cases src with
  | direct hmem =>
      dsimp only [dagOneTwoClauseSteps]
      refine ⟨by simp [dagStepsValid, DAGResStep.isValid, hmem], by simp, by simp, ?_⟩
      rw [List.map_singleton, List.length_singleton, Nat.add_sub_cancel,
        List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
  | resolved v cL cR hcL hcR hL hR =>
      dsimp only [dagOneTwoClauseSteps]
      by_cases hvL : (⟨v, true⟩ : Lit n) ∈ cL
      · by_cases hvR : (⟨v, false⟩ : Lit n) ∈ cR
        · simp only [hvL, hvR, ↓reduceIte]
          have hval : dagStepsValid cnf prev
              [.axiomClause cL, .axiomClause cR,
                .resolve v prev.length (prev.length + 1) (twoClauseToClause p)] = true := by
            dsimp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause]
            have h0 : decide (cL ∈ cnf) = true := decide_eq_true hcL
            have h1 : decide (cR ∈ cnf) = true := decide_eq_true hcR
            let out12 := prev ++ [cL, cR]
            have hg0 : out12[prev.length]? = some cL := by
              dsimp only [out12]; rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
            have hg1 : out12[prev.length + 1]? = some cR := by
              dsimp only [out12]
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl
            have hcL' : cL.all (fun l => decide (l = ⟨v, true⟩) || decide (l ∈ twoClauseToClause p)) = true := by
              rw [List.all_eq_true]
              intro l hl
              rcases hL l hl with rfl | hp
              · simp
              · simp [hp]
            have hcR' : cR.all (fun l => decide (l = ⟨v, false⟩) || decide (l ∈ twoClauseToClause p)) = true := by
              rw [List.all_eq_true]
              intro l hl
              rcases hR l hl with rfl | hp
              · simp
              · simp [hp]
            have hp0 : prev ++ [cL] ++ [cR] = out12 := by simp [out12]
            have hp0' : prev ++ [cL, cR] = out12 := rfl
            simp [h0, h1, hp0, hp0', hg0, hg1, hvL, hvR, hcL', hcR']
          refine ⟨hval, by simp, by simp, ?_⟩
          rw [List.map_cons, List.map_cons, List.map_singleton]
          dsimp only [DAGResStep.clause]
          rw [List.length_cons, List.length_cons, List.length_singleton,
            List.getElem?_append_right (by omega),
            show prev.length + (0 + 1 + 1 + 1) - 1 - prev.length = 2 by omega]
          rfl
        · simp only [hvL, hvR, ↓reduceIte]
          exact dagOneTwoClauseSteps_weaken_spec cnf prev p cR hcR fun l hl =>
            (hR l hl).elim (fun he => False.elim (hvR (he ▸ hl))) id
      · simp only [hvL, ↓reduceIte]
        exact dagOneTwoClauseSteps_weaken_spec cnf prev p cL hcL fun l hl =>
          (hL l hl).elim (fun he => False.elim (hvL (he ▸ hl))) id

private def dagLiftStepsForTwoClause {n : Nat} (cnf : CNF n) (baseIdx : Nat) :
    (ps : List (TwoClause n)) → (∀ p ∈ ps, TwoClauseSource cnf p) →
    List (DAGResStep n) × (∀ p ∈ ps, Nat)
  | [], _ => ([], fun _ h => nomatch h)
  | p :: rest, hsrc =>
      let stepPair := dagOneTwoClauseSteps cnf baseIdx p (hsrc p List.mem_cons_self)
      let newBase := baseIdx + stepPair.length
      let recRes := dagLiftStepsForTwoClause cnf newBase rest
        (fun q hq => hsrc q (List.mem_cons_of_mem _ hq))
      (stepPair ++ recRes.1, fun q hq =>
        if heq : q = p then baseIdx + stepPair.length - 1
        else recRes.2 q (by
          rcases List.mem_cons.mp hq with rfl | hm
          · exact False.elim (heq rfl)
          · exact hm))

private theorem dagLiftStepsForTwoClause_spec {n : Nat} (cnf : CNF n) (baseIdx : Nat)
    (prev : List (Clause n)) (hprev_len : prev.length = baseIdx) :
    ∀ (ps : List (TwoClause n)) (hsrc : ∀ p ∈ ps, TwoClauseSource cnf p),
      let res := dagLiftStepsForTwoClause cnf baseIdx ps hsrc
      let out := prev ++ res.1.map DAGResStep.clause
      dagStepsValid cnf prev res.1 = true ∧
      res.1.length ≤ 3 * ps.length ∧
      ∀ p (hp : p ∈ ps), out[res.2 p hp]? = some (twoClauseToClause p) := by
  intro ps
  induction ps generalizing baseIdx prev with
  | nil =>
      intro hsrc
      refine ⟨rfl, Nat.zero_le 0, fun _ h => nomatch h⟩
  | cons p rest ih =>
      intro hsrc
      dsimp only [dagLiftStepsForTwoClause]
      let stepPair := dagOneTwoClauseSteps cnf baseIdx p (hsrc p List.mem_cons_self)
      have hspec := dagOneTwoClauseSteps_spec cnf prev p (hsrc p List.mem_cons_self)
      rw [hprev_len] at hspec
      rcases hspec with ⟨hs_val, _, hs_le3, hs_get⟩
      let prev1 := prev ++ stepPair.map DAGResStep.clause
      have hprev1_len : prev1.length = baseIdx + stepPair.length := by
        simp [prev1, hprev_len]
      let hsrc_rest : ∀ q ∈ rest, TwoClauseSource cnf q := fun q hq =>
        hsrc q (List.mem_cons_of_mem _ hq)
      have hrec := ih (baseIdx + stepPair.length) prev1 hprev1_len hsrc_rest
      dsimp only at hrec
      have hval : dagStepsValid cnf prev (stepPair ++
          (dagLiftStepsForTwoClause cnf (baseIdx + stepPair.length) rest hsrc_rest).1) = true := by
        rw [ec_dagStepsValid_append, Bool.and_eq_true]
        exact ⟨hs_val, hrec.1⟩
      have hlen : (stepPair ++ (dagLiftStepsForTwoClause cnf (baseIdx + stepPair.length)
          rest hsrc_rest).1).length ≤ 3 * (p :: rest).length := by
        rw [List.length_append, List.length_cons]
        have hs_le3' : stepPair.length ≤ 3 := hs_le3
        have := hrec.2.1
        omega
      refine ⟨hval, hlen, fun q hq => ?_⟩
      by_cases heq : q = p
      · subst heq
        simp only [↓reduceDIte]
        rw [List.map_append, ← List.append_assoc, List.getElem?_append_left]
        · exact hs_get
        · simp only [List.length_append, List.length_map, hprev_len]
          omega
      · simp only [heq, ↓reduceDIte]
        have hqm : q ∈ rest := (List.mem_cons.mp hq).resolve_left heq
        have hrec_q := hrec.2.2 q hqm
        simpa [prev1, List.map_append, List.append_assoc] using hrec_q

private noncomputable def translateTwoCNFStep {n : Nat} (G : List (TwoClause n))
    (preIdx : TwoClause n → Nat) (preLen : Nat) : DAGResStep n → DAGResStep n
  | .axiomClause c =>
      haveI := Classical.dec (∃ p ∈ G, twoClauseToClause p = c)
      if h : ∃ p ∈ G, twoClauseToClause p = c then
        .weaken (preIdx (Classical.choose h)) c
      else .axiomClause c
  | .weaken i c => .weaken (preLen + i) c
  | .resolve v iL iR c => .resolve v (preLen + iL) (preLen + iR) c

private theorem translateTwoCNFStep_clause {n : Nat} (G : List (TwoClause n))
    (preIdx : TwoClause n → Nat) (preLen : Nat) (s : DAGResStep n) :
    (translateTwoCNFStep G preIdx preLen s).clause = s.clause := by
  cases s with
  | axiomClause c =>
      dsimp only [translateTwoCNFStep]
      split_ifs <;> rfl
  | weaken i c => rfl
  | resolve v iL iR c => rfl

private theorem translateTwoCNFSteps_valid {n : Nat} (cnf : CNF n) (G : List (TwoClause n))
    (preClauses : List (Clause n)) (preIdx : TwoClause n → Nat)
    (hpre_mem : ∀ p ∈ G, preClauses[preIdx p]? = some (twoClauseToClause p)) :
    ∀ (steps : List (DAGResStep n)) (accG : List (Clause n)),
      dagStepsValid (twoCNFToCNF G) accG steps = true →
      dagStepsValid cnf (preClauses ++ accG) (steps.map (translateTwoCNFStep G preIdx preClauses.length)) = true := by
  intro steps
  induction steps with
  | nil => intro accG _; rfl
  | cons s ss ih =>
      intro accG hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hs, hss⟩ := hval
      let joined := preClauses ++ accG
      have hs' : (translateTwoCNFStep G preIdx preClauses.length s).isValid cnf joined = true := by
        cases s with
        | axiomClause c =>
            simp only [DAGResStep.isValid, decide_eq_true_eq, twoCNFToCNF, List.mem_map] at hs
            obtain ⟨p, hp, hpc⟩ := hs
            dsimp only [translateTwoCNFStep]
            split_ifs with hex
            · have hp' := Classical.choose_spec hex
              have hget : joined[preIdx (Classical.choose hex)]? = some c := by
                have hg := hpre_mem _ hp'.1
                have hlt : preIdx (Classical.choose hex) < preClauses.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg
                  cases hg
                dsimp only [joined]
                rw [List.getElem?_append_left hlt, hg, hp'.2]
              dsimp only [DAGResStep.isValid]
              rw [hget]
              simp
            · exact False.elim (hex ⟨p, hp, hpc⟩)
        | weaken i c =>
            dsimp only [DAGResStep.isValid, translateTwoCNFStep, joined] at hs ⊢
            cases hgi : accG[i]? with
            | none => rw [hgi] at hs; cases hs
            | some c₀ =>
                rw [hgi] at hs
                rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hgi]
                exact hs
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid, translateTwoCNFStep, joined] at hs ⊢
            cases hgL : accG[iL]? with
            | none => rw [hgL] at hs; cases hs
            | some cL =>
                cases hgR : accG[iR]? with
                | none => rw [hgL, hgR] at hs; cases hs
                | some cR =>
                    rw [hgL, hgR] at hs
                    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hgL,
                      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hgR]
                    exact hs
      rw [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨hs', ?_⟩
      have heq_app : joined ++ [(translateTwoCNFStep G preIdx preClauses.length s).clause] =
          preClauses ++ (accG ++ [s.clause]) := by
        dsimp only [joined]
        rw [translateTwoCNFStep_clause, List.append_assoc]
      rw [heq_app]
      exact ih (accG ++ [s.clause]) hss

/-- **Linear `DAGRes` Compilation of `TwoClauseProjWitness` (`twoClauseProjWitness_to_dagRes`):**
every `2`-SAT projection witness `W` inside `cnf` compiles explicitly into a `DAGResProof cnf`
of size at most `3 * W.clauses.length + 16 * n + 6`. -/
theorem twoClauseProjWitness_to_dagRes {n : Nat} {cnf : CNF n} (W : TwoClauseProjWitness cnf) :
    ∃ π : DAGResProof cnf, π.size ≤ 3 * W.clauses.length + 16 * n + 6 := by
  classical
  have hG_unsat : (twoCNFToCNF W.clauses).Unsatisfiable := by
    intro a
    cases ha : (twoCNFToCNF W.clauses).eval a with
    | false => rfl
    | true =>
        exfalso
        cases hv : a W.contraVar
        · have hft : (⟨W.contraVar, false⟩ : Lit n).eval a = true := by simp [Lit.eval, hv]
          have ht := twoReach_eval_imp W.clauses a ha W.reachFT hft
          simp [Lit.eval, hv] at ht
        · have htf : (⟨W.contraVar, true⟩ : Lit n).eval a = true := by simp [Lit.eval, hv]
          have hf := twoReach_eval_imp W.clauses a ha W.reachTF htf
          simp [Lit.eval, hv] at hf
  obtain ⟨d2, hd2_sz, hd2_lv⟩ := twoCNF_unsat_dpll_linear_ub W.clauses hG_unsat
  let t2 : TreeResProof (twoCNFToCNF W.clauses) := d2.toTreeRes
  obtain ⟨π2, hπ2_sz, _⟩ := treeRes_embeds_in_dagRes t2
  have ht2_sz : t2.tree.size ≤ 8 * n + 4 := by
    have hlv : t2.tree.leaves ≤ 4 * n + 2 :=
      le_trans (dpllToTreeRes_leaves_le d2.tree (emptyAssign n)) hd2_lv
    have htr : ∀ tr : TreeResTree n, tr.size + 1 ≤ 2 * tr.leaves := by
      intro tr
      induction tr with
      | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
      | resolve _ _ l r ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves]; omega
    have := htr t2.tree
    omega
  have hπ2_bound : π2.size ≤ 8 * n + 4 := le_trans hπ2_sz ht2_sz
  let pre := dagLiftStepsForTwoClause cnf 0 W.clauses W.sources
  have hpre := dagLiftStepsForTwoClause_spec cnf 0 [] rfl W.clauses W.sources
  dsimp only at hpre
  let preClauses := pre.1.map DAGResStep.clause
  let preIdx : TwoClause n → Nat := fun p =>
    if h : p ∈ W.clauses then pre.2 p h else 0
  have hpre_mem : ∀ p ∈ W.clauses, preClauses[preIdx p]? = some (twoClauseToClause p) := by
    intro p hp
    simp only [preIdx, hp, ↓reduceDIte]
    simpa [preClauses] using hpre.2.2 p hp
  let tailSteps := π2.steps.map (translateTwoCNFStep W.clauses preIdx preClauses.length)
  have htail_val : dagStepsValid cnf preClauses tailSteps = true := by
    have h := translateTwoCNFSteps_valid cnf W.clauses preClauses preIdx hpre_mem π2.steps [] π2.valid
    simpa [tailSteps] using h
  have hfull_val : dagStepsValid cnf [] (pre.1 ++ tailSteps) = true := by
    rw [ec_dagStepsValid_append, Bool.and_eq_true]
    exact ⟨hpre.1, by simpa [preClauses] using htail_val⟩
  have htail_ne : tailSteps ≠ [] := by
    simp only [tailSteps, ne_eq, List.map_eq_nil_iff]
    exact π2.nonempty
  have hfull_ne : pre.1 ++ tailSteps ≠ [] := List.append_ne_nil_of_right_ne_nil pre.1 htail_ne
  have hlast_eq : ((pre.1 ++ tailSteps).getLast hfull_ne).clause = [] := by
    rw [List.getLast_append_right htail_ne]
    dsimp only [tailSteps]
    rw [List.getLast_map]
    rw [translateTwoCNFStep_clause, π2.last_nil]
  refine ⟨⟨pre.1 ++ tailSteps, hfull_val, hfull_ne, hlast_eq⟩, ?_⟩
  change (pre.1 ++ tailSteps).length ≤ 3 * W.clauses.length + 16 * n + 6
  rw [List.length_append, show tailSteps.length = π2.steps.length by simp [tailSteps]]
  have h1 : pre.1.length ≤ 3 * W.clauses.length := hpre.2.1
  change π2.steps.length ≤ 8 * n + 4 at hπ2_bound
  omega

/-- Spin encoding `{false ↦ -1, true ↦ +1}` in `ℝ`. -/
def spinOfBool (b : Bool) : ℝ := if b then 1 else -1

/-- Literal polarity sign `{⟨v, false⟩ ↦ -1, ⟨v, true⟩ ↦ +1}` in `ℝ`. -/
def litSpin {n : Nat} (l : Lit n) : ℝ := spinOfBool l.sign

/-- Signed `{±1}` evaluation of literal `l` under assignment `a`: `+1` when `l.eval a = true`,
`-1` when `l.eval a = false`. -/
def litEvalSpin {n : Nat} (l : Lit n) (a : Assignment n) : ℝ :=
  litSpin l * spinOfBool (a l.var)

private theorem spinOfBool_sq (b : Bool) : spinOfBool b ^ 2 = 1 := by
  cases b <;> simp [spinOfBool]

private theorem abs_spinOfBool (b : Bool) : |spinOfBool b| = 1 := by
  cases b <;> simp [spinOfBool]

private theorem litEvalSpin_eq {n : Nat} (l : Lit n) (a : Assignment n) :
    litEvalSpin l a = if l.eval a then 1 else -1 := by
  dsimp only [litEvalSpin, litSpin, spinOfBool, Lit.eval]
  by_cases ha : a l.var = true <;> by_cases hs : l.sign = true <;>
    simp [ha, hs]

private theorem kclause3_spin_prod_eq_zero {n : Nat} (c : KClause n 3) (a : Assignment n)
    (hc : c.toClause.eval a = true) :
    (1 - litEvalSpin (c 0) a) * (1 - litEvalSpin (c 1) a) * (1 - litEvalSpin (c 2) a) = 0 := by
  have hmem : ∃ r : Fin 3, (c r).eval a = true := by
    rw [Clause.eval_eq_true_iff] at hc
    rcases hc with ⟨l, hl, hla⟩
    dsimp only [KClause.toClause] at hl
    rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
    exact ⟨r, hla⟩
  rcases hmem with ⟨r, hr⟩
  fin_cases r
  · have hr0 : (c 0).eval a = true := hr
    have h0 : litEvalSpin (c 0) a = 1 := by rw [litEvalSpin_eq, hr0]; simp
    rw [h0]; norm_num
  · have hr1 : (c 1).eval a = true := hr
    have h1 : litEvalSpin (c 1) a = 1 := by rw [litEvalSpin_eq, hr1]; simp
    rw [h1]; norm_num
  · have hr2 : (c 2).eval a = true := hr
    have h2 : litEvalSpin (c 2) a = 1 := by rw [litEvalSpin_eq, hr2]; simp
    rw [h2]; norm_num

/-- Total signed weight `∑_i α_i` of a weighted `3`-CNF discrepancy certificate. -/
def tripleConst {m : Nat} (α : Fin m → ℤ) : ℝ :=
  ∑ i : Fin m, (α i : ℝ)

/-- Net linear imbalance at variable `v` induced by clause weights `α : Fin m → ℤ`. -/
noncomputable def linearImbalance {n m : Nat} (F : KCNF n 3 m) (α : Fin m → ℤ) (v : Fin n) : ℝ :=
  ∑ i : Fin m, (α i : ℝ) * ∑ r : Fin 3, if (F i r).var = v then litSpin (F i r) else 0

/-- Total `ℓ₁` linear imbalance `∑_v |linearImbalance F α v|` across all variables. -/
noncomputable def linearImbalanceL1 {n m : Nat} (F : KCNF n 3 m) (α : Fin m → ℤ) : ℝ :=
  ∑ v : Fin n, |linearImbalance F α v|

/-- Symmetric signed `n × n` pair-adjacency matrix `M_F(α)` of literal pairs co-occurring in
clauses of `F` with weights `α : Fin m → ℤ`. -/
noncomputable def pairAdjMatrix {n m : Nat} (F : KCNF n 3 m) (α : Fin m → ℤ) (u v : Fin n) : ℝ :=
  ∑ i : Fin m, (α i : ℝ) *
    ∑ p : Fin 3, ∑ q : Fin 3,
      if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
        (1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)
      else 0

/-- Symmetry of the signed pair-adjacency matrix `pairAdjMatrix F α`. -/
theorem pairAdjMatrix_symm {n m : Nat} (F : KCNF n 3 m) (α : Fin m → ℤ) (u v : Fin n) :
    pairAdjMatrix F α u v = pairAdjMatrix F α v u := by
  dsimp only [pairAdjMatrix]
  refine Finset.sum_congr rfl fun i _ => congrArg ((α i : ℝ) * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v <;>
    by_cases h2 : q ≠ p ∧ (F i q).var = v ∧ (F i p).var = u <;>
    simp [h1, h2]
  · ring
  · exact False.elim (h2 ⟨h1.1.symm, h1.2.2, h1.2.1⟩)
  · exact False.elim (h1 ⟨h2.1.symm, h2.2.2, h2.2.1⟩)

/-- Canonical sorted `3`-variable key of a `3`-clause `c : KClause n 3`. -/
def cubicMonomialKey {n : Nat} (c : KClause n 3) : Fin n × Fin n × Fin n :=
  let a := (c 0).var
  let b := (c 1).var
  let d := (c 2).var
  let x1 := min a b
  let y1 := max a b
  let m1 := min x1 d
  let y2 := max x1 d
  (m1, min y1 y2, max y1 y2)

private theorem spin_cubic_monomial_eq {n : Nat} (c : KClause n 3) (y : Fin n → ℝ) :
    y (c 0).var * y (c 1).var * y (c 2).var =
      y (cubicMonomialKey c).1 * y (cubicMonomialKey c).2.1 * y (cubicMonomialKey c).2.2 := by
  dsimp only [cubicMonomialKey]
  rcases le_total (c 0).var (c 1).var with h01 | h10
  · rw [min_eq_left h01, max_eq_right h01]
    rcases le_total (c 0).var (c 2).var with h02 | h20
    · rw [min_eq_left h02, max_eq_right h02]
      rcases le_total (c 1).var (c 2).var with h12 | h21
      · rw [min_eq_left h12, max_eq_right h12]
      · rw [min_eq_right h21, max_eq_left h21]; ring
    · rw [min_eq_right h20, max_eq_left h20, min_comm (c 1).var (c 0).var,
        max_comm (c 1).var (c 0).var, min_eq_left h01, max_eq_right h01]
      ring
  · rw [min_eq_right h10, max_eq_left h10]
    rcases le_total (c 1).var (c 2).var with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12]
      rcases le_total (c 0).var (c 2).var with h02 | h20
      · rw [min_eq_left h02, max_eq_right h02]; ring
      · rw [min_eq_right h20, max_eq_left h20]; ring
    · rw [min_eq_right h21, max_eq_left h21, min_comm (c 0).var (c 1).var,
        max_comm (c 0).var (c 1).var, min_eq_left h10, max_eq_right h10]
      ring

/-- Total cubic-cancelled mismatch discrepancy across all sorted variable triples `(u, v, w)`:
pairs of clauses on the same `3` variables with opposite parity signs cancel to `0`. -/
noncomputable def cubicMismatch {n m : Nat} (F : KCNF n 3 m) (α : Fin m → ℤ) : ℝ :=
  ∑ t : Fin n × Fin n × Fin n,
    |∑ i : Fin m,
      if cubicMonomialKey (F i) = t then
        (α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2)
      else 0|

/-- Rayleigh quotient operator-norm bound `|wᵀ M w| ≤ Λ · ‖w‖₂²` on `α → ℝ`. -/
def RayleighBound {α : Type*} [Fintype α] (M : α → α → ℝ) (Λ : ℝ) : Prop :=
  ∀ w : α → ℝ, |∑ p : α, ∑ q : α, w p * M p q * w q| ≤ Λ * ∑ p : α, w p ^ 2

/-- Zero-sum (`1^⊥`) Rayleigh quotient bound `|wᵀ M w| ≤ Λ · ‖w‖₂²` for all `w` with `∑ w = 0`. -/
def ZeroSumRayleighBound {α : Type*} [Fintype α] (M : α → α → ℝ) (Λ : ℝ) : Prop :=
  ∀ w : α → ℝ, ∑ p : α, w p = 0 → |∑ p : α, ∑ q : α, w p * M p q * w q| ≤ Λ * ∑ p : α, w p ^ 2

/-- Every global `RayleighBound M Λ` implies `ZeroSumRayleighBound M Λ`. -/
theorem RayleighBound.toZeroSum {α : Type*} [Fintype α] {M : α → α → ℝ} {Λ : ℝ}
    (h : RayleighBound M Λ) : ZeroSumRayleighBound M Λ :=
  fun w _ => h w

/-- **Exact `3`-CNF Satisfiability Polynomial Identity (`kcnf3_sat_polynomial_identity`):**
for any assignment `a` satisfying `F.toCNF` with `y v := spinOfBool (a v)` and any clause weights
`α : Fin m → ℤ`, the linear imbalance, signed pair-adjacency quadratic form `yᵀ M_F(α) y`, and
cubic discrepancy satisfy `tripleConst α - linear + quadratic - cubic = 0`. -/
theorem kcnf3_sat_polynomial_identity {n m : Nat} (F : KCNF n 3 m) (α : Fin m → ℤ)
    (a : Assignment n) (ha : F.toCNF.eval a = true) :
    let y : Fin n → ℝ := fun v => spinOfBool (a v)
    tripleConst α - ∑ v : Fin n, linearImbalance F α v * y v +
      ∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F α u v * y v -
      ∑ i : Fin m, (α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
        litEvalSpin (F i 2) a) = 0 := by
  intro y
  have hprod0 : ∀ i : Fin m, (α i : ℝ) *
      ((1 - litEvalSpin (F i 0) a) * (1 - litEvalSpin (F i 1) a) *
        (1 - litEvalSpin (F i 2) a)) = 0 := fun i => by
    have hc : (F i).toClause ∈ F.toCNF := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have hev := (CNF.eval_eq_true_iff F.toCNF a).mp ha _ hc
    rw [kclause3_spin_prod_eq_zero (F i) a hev, mul_zero]
  have hlin : ∑ v : Fin n, linearImbalance F α v * y v =
      ∑ i : Fin m, (α i : ℝ) * (litEvalSpin (F i 0) a + litEvalSpin (F i 1) a +
        litEvalSpin (F i 2) a) := by
    calc ∑ v : Fin n, linearImbalance F α v * y v
        = ∑ v : Fin n, ∑ i : Fin m, (α i : ℝ) *
            ∑ r : Fin 3, (if (F i r).var = v then litSpin (F i r) * y v else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp only [linearImbalance]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg ((α i : ℝ) * ·) (Finset.sum_congr rfl fun r _ => ?_)
          split_ifs <;> simp
      _ = ∑ i : Fin m, (α i : ℝ) * ∑ r : Fin 3, ∑ v : Fin n,
            (if (F i r).var = v then litSpin (F i r) * y v else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          exact Finset.sum_comm
      _ = ∑ i : Fin m, (α i : ℝ) * (litEvalSpin (F i 0) a + litEvalSpin (F i 1) a +
            litEvalSpin (F i 2) a) := by
          refine Finset.sum_congr rfl fun i _ => congrArg ((α i : ℝ) * ·) ?_
          have hcollapse : ∀ r : Fin 3,
              (∑ v : Fin n, if (F i r).var = v then litSpin (F i r) * y v else 0) =
                litEvalSpin (F i r) a := fun r => by
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rfl
          rw [Fin.sum_univ_three, hcollapse 0, hcollapse 1, hcollapse 2, add_assoc]
  have hquad : ∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F α u v * y v =
      ∑ i : Fin m, (α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a +
        litEvalSpin (F i 0) a * litEvalSpin (F i 2) a +
        litEvalSpin (F i 1) a * litEvalSpin (F i 2) a) := by
    have hinner : ∀ i : Fin m,
        (∑ u : Fin n, ∑ v : Fin n, ∑ p : Fin 3, ∑ q : Fin 3,
          if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
            y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
          else 0) =
        litEvalSpin (F i 0) a * litEvalSpin (F i 1) a +
        litEvalSpin (F i 0) a * litEvalSpin (F i 2) a +
        litEvalSpin (F i 1) a * litEvalSpin (F i 2) a := by
      intro i
      rw [Finset.sum_comm]
      have hswap1 : ∀ v : Fin n,
          (∑ u : Fin n, ∑ p : Fin 3, ∑ q : Fin 3,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0) =
          (∑ p : Fin 3, ∑ q : Fin 3, ∑ u : Fin n,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0) := fun v => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      have hswap2 : ∀ p : Fin 3,
          (∑ v : Fin n, ∑ q : Fin 3, ∑ u : Fin n,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0) =
          (∑ q : Fin 3, ∑ v : Fin n, ∑ u : Fin n,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0) := fun p => Finset.sum_comm
      simp_rw [hswap2]
      have hterm : ∀ p q : Fin 3,
          (∑ v : Fin n, ∑ u : Fin n,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0) =
          if p ≠ q then (1 / 2 : ℝ) * litEvalSpin (F i p) a * litEvalSpin (F i q) a else 0 := by
        intro p q
        by_cases hpq : p = q
        · simp [hpq]
        · simp only [hpq, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          have h1 : ∀ v : Fin n,
              (∑ u : Fin n, if (F i p).var = u ∧ (F i q).var = v then
                y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v else 0) =
              if (F i q).var = v then
                y (F i p).var * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v else 0 := by
            intro v
            by_cases hv : (F i q).var = v <;> simp [hv]
          simp_rw [h1]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          dsimp only [litEvalSpin]
          ring
      simp_rw [hterm, Fin.sum_univ_three]
      norm_num
      ring
    have hvi : ∀ u : Fin n,
        (∑ v : Fin n, ∑ i : Fin m, (α i : ℝ) *
          ∑ p : Fin 3, ∑ q : Fin 3,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0) =
        ∑ i : Fin m, ∑ v : Fin n, (α i : ℝ) *
          ∑ p : Fin 3, ∑ q : Fin 3,
            if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
              y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
            else 0 := fun u => Finset.sum_comm
    calc ∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F α u v * y v
        = ∑ u : Fin n, ∑ v : Fin n, ∑ i : Fin m, (α i : ℝ) *
            ∑ p : Fin 3, ∑ q : Fin 3,
              if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
                y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
              else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          dsimp only [pairAdjMatrix]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc (y u), mul_comm (y u) (α i : ℝ), mul_assoc (α i : ℝ), mul_assoc (α i : ℝ)]
          refine congrArg ((α i : ℝ) * ·) ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
      _ = ∑ i : Fin m, (α i : ℝ) *
            (∑ u : Fin n, ∑ v : Fin n, ∑ p : Fin 3, ∑ q : Fin 3,
              if p ≠ q ∧ (F i p).var = u ∧ (F i q).var = v then
                y u * ((1 / 2 : ℝ) * litSpin (F i p) * litSpin (F i q)) * y v
              else 0) := by
          simp_rw [hvi]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [← Finset.mul_sum]
      _ = ∑ i : Fin m, (α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a +
            litEvalSpin (F i 0) a * litEvalSpin (F i 2) a +
            litEvalSpin (F i 1) a * litEvalSpin (F i 2) a) := by
          refine Finset.sum_congr rfl fun i _ => congrArg ((α i : ℝ) * ·) (hinner i)
  rw [hlin, hquad]
  dsimp only [tripleConst]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc (α i : ℝ) - (α i : ℝ) * (litEvalSpin (F i 0) a + litEvalSpin (F i 1) a + litEvalSpin (F i 2) a) +
        (α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a +
          litEvalSpin (F i 0) a * litEvalSpin (F i 2) a +
          litEvalSpin (F i 1) a * litEvalSpin (F i 2) a) -
        (α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a * litEvalSpin (F i 2) a)
      = (α i : ℝ) * ((1 - litEvalSpin (F i 0) a) * (1 - litEvalSpin (F i 1) a) *
          (1 - litEvalSpin (F i 2) a)) := by ring
    _ = 0 := hprod0 i

/-- General signed pair-adjacency spectral discrepancy certificate for a `3`-CNF `F`: weights `α`
and a Rayleigh bound `Λ` on `pairAdjMatrix F α` such that total weight `tripleConst α` strictly
exceeds the linear imbalance, spectral norm bound `Λ * n`, and cubic mismatch remainder. -/
structure SignedPairSpectralCert {n m : Nat} (F : KCNF n 3 m) where
  α : Fin m → ℤ
  Λ : ℝ
  rayleigh : RayleighBound (pairAdjMatrix F α) Λ
  gap_lt : linearImbalanceL1 F α + Λ * (n : ℝ) + cubicMismatch F α < tripleConst α

/-- Every `SignedPairSpectralCert F` unconditionally certifies `F.toCNF.Unsatisfiable`. -/
theorem signedPairSpectralCert_unsat {n m : Nat} {F : KCNF n 3 m}
    (C : SignedPairSpectralCert F) : F.toCNF.Unsatisfiable := by
  intro a
  cases ha : F.toCNF.eval a with
  | false => rfl
  | true =>
      exfalso
      let y : Fin n → ℝ := fun v => spinOfBool (a v)
      have hid := kcnf3_sat_polynomial_identity F C.α a ha
      change tripleConst C.α - ∑ v : Fin n, linearImbalance F C.α v * y v +
        ∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F C.α u v * y v -
        ∑ i : Fin m, (C.α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
          litEvalSpin (F i 2) a) = 0 at hid
      have hlin_bd : |∑ v : Fin n, linearImbalance F C.α v * y v| ≤ linearImbalanceL1 F C.α := by
        calc |∑ v : Fin n, linearImbalance F C.α v * y v|
            ≤ ∑ v : Fin n, |linearImbalance F C.α v * y v| := Finset.abs_sum_le_sum_abs _ _
          _ = linearImbalanceL1 F C.α := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [abs_mul, abs_spinOfBool, mul_one]
      have hy_sq : ∑ v : Fin n, y v ^ 2 = (n : ℝ) := by
        calc ∑ v : Fin n, y v ^ 2 = ∑ _v : Fin n, (1 : ℝ) :=
              Finset.sum_congr rfl fun v _ => spinOfBool_sq (a v)
          _ = (n : ℝ) := by simp
      have hquad_bd : |∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F C.α u v * y v| ≤
          C.Λ * (n : ℝ) := by
        simpa [hy_sq] using C.rayleigh y
      have hcub_eq :
          (∑ i : Fin m, (C.α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
            litEvalSpin (F i 2) a)) =
          ∑ t : Fin n × Fin n × Fin n,
            (y t.1 * y t.2.1 * y t.2.2) *
              ∑ i : Fin m, if cubicMonomialKey (F i) = t then
                (C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2)
              else 0 := by
        have hpart : ∀ i : Fin m,
            (C.α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
              litEvalSpin (F i 2) a) =
            ∑ t : Fin n × Fin n × Fin n,
              if cubicMonomialKey (F i) = t then
                (y t.1 * y t.2.1 * y t.2.2) *
                  ((C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2))
              else 0 := fun i => by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          dsimp only [litEvalSpin]
          rw [show (C.α i : ℝ) * ((litSpin (F i 0) * y (F i 0).var) *
                (litSpin (F i 1) * y (F i 1).var) * (litSpin (F i 2) * y (F i 2).var)) =
              (y (F i 0).var * y (F i 1).var * y (F i 2).var) *
                ((C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2)) by ring]
          rw [spin_cubic_monomial_eq (F i) y]
        calc (∑ i : Fin m, (C.α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
                litEvalSpin (F i 2) a))
            = ∑ i : Fin m, ∑ t : Fin n × Fin n × Fin n,
                if cubicMonomialKey (F i) = t then
                  (y t.1 * y t.2.1 * y t.2.2) *
                    ((C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2))
                else 0 := Finset.sum_congr rfl fun i _ => hpart i
          _ = ∑ t : Fin n × Fin n × Fin n, ∑ i : Fin m,
                if cubicMonomialKey (F i) = t then
                  (y t.1 * y t.2.1 * y t.2.2) *
                    ((C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2))
                else 0 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
      have hcub_bd :
          |∑ i : Fin m, (C.α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
            litEvalSpin (F i 2) a)| ≤ cubicMismatch F C.α := by
        rw [hcub_eq]
        calc |∑ t : Fin n × Fin n × Fin n, (y t.1 * y t.2.1 * y t.2.2) *
                ∑ i : Fin m, if cubicMonomialKey (F i) = t then
                  (C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2)
                else 0|
            ≤ ∑ t : Fin n × Fin n × Fin n, |(y t.1 * y t.2.1 * y t.2.2) *
                ∑ i : Fin m, if cubicMonomialKey (F i) = t then
                  (C.α i : ℝ) * litSpin (F i 0) * litSpin (F i 1) * litSpin (F i 2)
                else 0| := Finset.abs_sum_le_sum_abs _ _
          _ = cubicMismatch F C.α := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [abs_mul, abs_mul, abs_mul, abs_spinOfBool, abs_spinOfBool, abs_spinOfBool]
              norm_num
      have hlin_le : ∑ v : Fin n, linearImbalance F C.α v * y v ≤ linearImbalanceL1 F C.α :=
        le_trans (le_abs_self _) hlin_bd
      have hquad_ge : -(C.Λ * (n : ℝ)) ≤
          ∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F C.α u v * y v := by
        have := neg_abs_le (∑ u : Fin n, ∑ v : Fin n, y u * pairAdjMatrix F C.α u v * y v)
        linarith
      have hcub_le :
          ∑ i : Fin m, (C.α i : ℝ) * (litEvalSpin (F i 0) a * litEvalSpin (F i 1) a *
            litEvalSpin (F i 2) a) ≤ cubicMismatch F C.α :=
        le_trans (le_abs_self _) hcub_bd
      linarith [C.gap_lt, hid, hlin_le, hquad_ge, hcub_le]

/-- Balanced Feige–Kim–Ofek / Atserias mismatch-cover certificate for a `3`-CNF `F`: weights `α`
such that linear imbalances vanish identically, all cubic triples cancel (`cubicMismatch F α = 0`),
and the pair-adjacency Rayleigh bound `Λ * n` is strictly below `tripleConst α`. -/
structure MismatchCover {n m : Nat} (F : KCNF n 3 m) where
  α : Fin m → ℤ
  Λ : ℝ
  evenLinear : ∀ v : Fin n, linearImbalance F α v = 0
  cubicZero : cubicMismatch F α = 0
  rayleigh : RayleighBound (pairAdjMatrix F α) Λ
  spectralGap : Λ * (n : ℝ) < tripleConst α

/-- Canonical conversion of a balanced `MismatchCover` to `SignedPairSpectralCert`. -/
def MismatchCover.toSignedPairSpectralCert {n m : Nat} {F : KCNF n 3 m}
    (M : MismatchCover F) : SignedPairSpectralCert F where
  α := M.α
  Λ := M.Λ
  rayleigh := M.rayleigh
  gap_lt := by
    have hlin0 : linearImbalanceL1 F M.α = 0 := by
      dsimp only [linearImbalanceL1]
      exact Finset.sum_eq_zero fun v _ => by rw [M.evenLinear v, abs_zero]
    rw [hlin0, M.cubicZero, zero_add, add_zero]
    exact M.spectralGap

/-- Unconditional soundness of `MismatchCover`: every `MismatchCover F` certifies
`F.toCNF.Unsatisfiable`. -/
theorem mismatchCover_unsat {n m : Nat} {F : KCNF n 3 m} (M : MismatchCover F) :
    F.toCNF.Unsatisfiable :=
  signedPairSpectralCert_unsat M.toSignedPairSpectralCert

/-! ## Section 3: Deterministic Rayleigh Bounds & Pair-Graph Spectral Certificates -/

/-- Mean-shift invariance on `1^⊥`: subtracting any constant rank-`1` shift `c` from `M` leaves
`ZeroSumRayleighBound` unchanged. -/
theorem zeroSumRayleighBound_sub_const {α : Type*} [Fintype α] {M : α → α → ℝ} {Λ : ℝ} (c : ℝ)
    (h : ZeroSumRayleighBound (fun p q => M p q - c) Λ) : ZeroSumRayleighBound M Λ := by
  intro w hw0
  have heq : (∑ p : α, ∑ q : α, w p * M p q * w q) =
      ∑ p : α, ∑ q : α, w p * (M p q - c) * w q := by
    have hc0 : (∑ p : α, ∑ q : α, w p * c * w q) = 0 := by
      have h1 : ∀ p : α, (∑ q : α, w p * c * w q) = (w p * c) * ∑ q : α, w q := fun p => by
        rw [← Finset.mul_sum]
      simp_rw [h1, hw0, mul_zero, Finset.sum_const_zero]
    have hsub : (∑ p : α, ∑ q : α, w p * (M p q - c) * w q) =
        (∑ p : α, ∑ q : α, w p * M p q * w q) - ∑ p : α, ∑ q : α, w p * c * w q := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    linarith [hc0, hsub]
  rw [heq]
  exact h w hw0

/-- **Gershgorin / Row-Sum Rayleigh Bound (`rayleighBound_of_rowSum_le`):** if `M` is symmetric and
every row `ℓ₁` sum satisfies `∑ q, |M p q| ≤ Λ`, then `RayleighBound M Λ`. -/
theorem rayleighBound_of_rowSum_le {α : Type*} [Fintype α] {M : α → α → ℝ} {Λ : ℝ}
    (hsymm : ∀ p q : α, M p q = M q p)
    (hrow : ∀ p : α, ∑ q : α, |M p q| ≤ Λ) : RayleighBound M Λ := by
  intro w
  have h1 : |∑ p : α, ∑ q : α, w p * M p q * w q| ≤
      ∑ p : α, ∑ q : α, |M p q| * ((w p ^ 2 + w q ^ 2) / 2) := by
    calc |∑ p : α, ∑ q : α, w p * M p q * w q|
        ≤ ∑ p : α, |∑ q : α, w p * M p q * w q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : α, ∑ q : α, |w p * M p q * w q| :=
          Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : α, ∑ q : α, |M p q| * ((w p ^ 2 + w q ^ 2) / 2) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
          rw [abs_mul, abs_mul]
          have hsq : |w p| * |w q| ≤ (w p ^ 2 + w q ^ 2) / 2 := by
            have hnn : 0 ≤ (|w p| - |w q|) ^ 2 := sq_nonneg _
            have hp : |w p| ^ 2 = w p ^ 2 := sq_abs _
            have hq : |w q| ^ 2 = w q ^ 2 := sq_abs _
            linarith
          calc |w p| * |M p q| * |w q| = |M p q| * (|w p| * |w q|) := by ring
            _ ≤ |M p q| * ((w p ^ 2 + w q ^ 2) / 2) :=
                mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
  have hsplit : (∑ p : α, ∑ q : α, |M p q| * ((w p ^ 2 + w q ^ 2) / 2)) =
      ∑ p : α, (∑ q : α, |M p q|) * w p ^ 2 := by
    have ha : ∀ p q : α, |M p q| * ((w p ^ 2 + w q ^ 2) / 2) =
        (1 / 2 : ℝ) * (|M p q| * w p ^ 2) + (1 / 2 : ℝ) * (|M p q| * w q ^ 2) := fun p q => by ring
    simp_rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : (∑ p : α, ∑ q : α, |M p q| * w q ^ 2) =
        ∑ p : α, ∑ q : α, |M p q| * w p ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
      rw [hsymm p q]
    have hmul : (∑ p : α, ∑ q : α, |M p q| * w p ^ 2) =
        ∑ p : α, (∑ q : α, |M p q|) * w p ^ 2 :=
      Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
    linarith [hswap, hmul]
  have hle : (∑ p : α, (∑ q : α, |M p q|) * w p ^ 2) ≤ Λ * ∑ p : α, w p ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hrow p) (sq_nonneg _)
  exact le_trans h1 (by linarith [hsplit, hle])

/-- **Frobenius-Norm Rayleigh Bound (`rayleighBound_of_frobenius_sq`):** if `0 ≤ Λ` and
`‖M‖_F² = ∑ p q, (M p q)² ≤ Λ²`, then `RayleighBound M Λ`. -/
theorem rayleighBound_of_frobenius_sq {α : Type*} [Fintype α] {M : α → α → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hfrob : ∑ p : α, ∑ q : α, (M p q) ^ 2 ≤ Λ ^ 2) : RayleighBound M Λ := by
  intro w
  let S : ℝ := ∑ p : α, ∑ q : α, w p * M p q * w q
  have hcs : S ^ 2 ≤ (∑ p : α, ∑ q : α, (w p * w q) ^ 2) * (∑ p : α, ∑ q : α, (M p q) ^ 2) := by
    have hrew : S = ∑ x : α × α, (w x.1 * w x.2) * M x.1 x.2 := by
      dsimp only [S]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × α))
      (fun x => w x.1 * w x.2) (fun x => M x.1 x.2)
    rw [← hrew, Fintype.sum_prod_type, Fintype.sum_prod_type] at hsq
    exact hsq
  have hnorm : (∑ p : α, ∑ q : α, (w p * w q) ^ 2) = (∑ p : α, w p ^ 2) ^ 2 := by
    calc (∑ p : α, ∑ q : α, (w p * w q) ^ 2)
        = ∑ p : α, w p ^ 2 * ∑ q : α, w q ^ 2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = (∑ p : α, w p ^ 2) * (∑ q : α, w q ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = (∑ p : α, w p ^ 2) ^ 2 := by ring
  have hnn : 0 ≤ ∑ p : α, w p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hsq_le : S ^ 2 ≤ (Λ * ∑ p : α, w p ^ 2) ^ 2 := by
    rw [hnorm] at hcs
    calc S ^ 2 ≤ (∑ p : α, w p ^ 2) ^ 2 * ∑ p : α, ∑ q : α, M p q ^ 2 := hcs
      _ ≤ (∑ p : α, w p ^ 2) ^ 2 * Λ ^ 2 :=
          mul_le_mul_of_nonneg_left hfrob (sq_nonneg _)
      _ = (Λ * ∑ p : α, w p ^ 2) ^ 2 := by ring
  have hnonneg : 0 ≤ Λ * ∑ p : α, w p ^ 2 := mul_nonneg hΛ hnn
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hnonneg)

/-- **Gram / Spectral-Sum Rayleigh Bound (`rayleighBound_of_gram`):** if `M p q = ∑ k, σ k * U k p * U k q`
with `∀ k, |σ k| ≤ Λ` and Parseval/Bessel bound `∑ k, (∑ p, U k p * w p)^2 ≤ C * ‖w‖₂²`, then
`RayleighBound M (Λ * C)`. -/
theorem rayleighBound_of_gram {α β : Type*} [Fintype α] [Fintype β]
    {M : α → α → ℝ} {U : β → α → ℝ} {σ : β → ℝ} {Λ C : ℝ}
    (hΛ : 0 ≤ Λ) (hM : ∀ p q : α, M p q = ∑ k : β, σ k * U k p * U k q)
    (hσ : ∀ k : β, |σ k| ≤ Λ)
    (hU : ∀ w : α → ℝ, ∑ k : β, (∑ p : α, U k p * w p) ^ 2 ≤ C * ∑ p : α, w p ^ 2) :
    RayleighBound M (Λ * C) := by
  intro w
  have heq : (∑ p : α, ∑ q : α, w p * M p q * w q) =
      ∑ k : β, σ k * (∑ p : α, U k p * w p) ^ 2 := by
    calc (∑ p : α, ∑ q : α, w p * M p q * w q)
        = ∑ p : α, ∑ q : α, ∑ k : β, σ k * (U k p * w p) * (U k q * w q) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [hM p q, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : β, ∑ p : α, ∑ q : α, σ k * (U k p * w p) * (U k q * w q) := by
          have hqi : ∀ p : α,
              (∑ q : α, ∑ k : β, σ k * (U k p * w p) * (U k q * w q)) =
              ∑ k : β, ∑ q : α, σ k * (U k p * w p) * (U k q * w q) := fun p => Finset.sum_comm
          simp_rw [hqi]
          exact Finset.sum_comm
      _ = ∑ k : β, σ k * (∑ p : α, U k p * w p) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          calc (∑ p : α, ∑ q : α, σ k * (U k p * w p) * (U k q * w q))
              = ∑ p : α, σ k * (U k p * w p) * ∑ q : α, (U k q * w q) :=
                Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
            _ = σ k * (∑ p : α, U k p * w p) ^ 2 := by
                rw [← Finset.sum_mul, sq]
                have hfac : (∑ p : α, σ k * (U k p * w p)) = σ k * ∑ p : α, U k p * w p :=
                  (Finset.mul_sum _ _ _).symm
                rw [hfac, mul_assoc]
  rw [heq]
  calc |∑ k : β, σ k * (∑ p : α, U k p * w p) ^ 2|
      ≤ ∑ k : β, |σ k * (∑ p : α, U k p * w p) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : β, Λ * (∑ p : α, U k p * w p) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg (∑ p : α, U k p * w p))]
        exact mul_le_mul_of_nonneg_right (hσ k) (sq_nonneg _)
    _ = Λ * ∑ k : β, (∑ p : α, U k p * w p) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ Λ * (C * ∑ p : α, w p ^ 2) := mul_le_mul_of_nonneg_left (hU w) hΛ
    _ = Λ * C * ∑ p : α, w p ^ 2 := by ring

/-- Support predicate for a Friedman–Goerdt pair-graph edge `(p, q) : (Lit n × Lit n)²` inside
`cnf : CNF n`: either a direct `4`-clause covered by `{p.1, p.2, q.1, q.2}` exists in `cnf`, or two
clauses `cL, cR ∈ cnf` resolve on a pivot literal `l0` to yield a clause covered by
`{p.1, p.2, q.1, q.2}`. -/
def PairGraphEdgeValid {n : Nat} (cnf : CNF n) (p q : Lit n × Lit n) : Prop :=
  (∃ c ∈ cnf, ∀ l ∈ c, l = p.1 ∨ l = p.2 ∨ l = q.1 ∨ l = q.2) ∨
  (∃ (l0 : Lit n) (cL cR : Clause n), cL ∈ cnf ∧ cR ∈ cnf ∧
    (∀ l ∈ cL, l = l0 ∨ l = p.1 ∨ l = p.2) ∧
    (∀ l ∈ cR, l = litNeg l0 ∨ l = q.1 ∨ l = q.2))

private theorem pairGraphEdgeValid_forbids_all_false {n : Nat} {cnf : CNF n} {p q : Lit n × Lit n}
    (h : PairGraphEdgeValid cnf p q) {a : Assignment n} (ha : cnf.eval a = true)
    (hp1 : p.1.eval a = false) (hp2 : p.2.eval a = false)
    (hq1 : q.1.eval a = false) (hq2 : q.2.eval a = false) : False := by
  rcases h with ⟨c, hc, hcov⟩ | ⟨l0, cL, cR, hcL, hcR, hL, hR⟩
  · have hev := (Clause.eval_eq_true_iff c a).mp ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
    rcases hev with ⟨l, hl, hla⟩
    rcases hcov l hl with rfl | rfl | rfl | rfl
    · rw [hp1] at hla; cases hla
    · rw [hp2] at hla; cases hla
    · rw [hq1] at hla; cases hla
    · rw [hq2] at hla; cases hla
  · have hevL := (Clause.eval_eq_true_iff cL a).mp ((CNF.eval_eq_true_iff cnf a).mp ha cL hcL)
    have hevR := (Clause.eval_eq_true_iff cR a).mp ((CNF.eval_eq_true_iff cnf a).mp ha cR hcR)
    rcases hevL with ⟨lL, hlL, hlaL⟩
    rcases hevR with ⟨lR, hlR, hlaR⟩
    have hlitL : l0.eval a = true := by
      rcases hL lL hlL with rfl | rfl | rfl
      · exact hlaL
      · rw [hp1] at hlaL; cases hlaL
      · rw [hp2] at hlaL; cases hlaL
    have hlitR : (litNeg l0).eval a = true := by
      rcases hR lR hlR with rfl | rfl | rfl
      · exact hlaR
      · rw [hq1] at hlaR; cases hlaR
      · rw [hq2] at hlaR; cases hlaR
    dsimp only [litNeg, Lit.eval] at hlitL hlitR
    cases hs : l0.sign <;> cases hv : a l0.var <;> simp [hs, hv] at hlitL hlitR

/-- Indicator `f_a(p)` equal to `1` iff both literals in `p = (l₁, l₂)` evaluate to `false`
under assignment `a`, and `0` otherwise. -/
def pairFalseInd {n : Nat} (a : Assignment n) (p : Lit n × Lit n) : ℝ :=
  if (!p.1.eval a && !p.2.eval a) then 1 else 0

private theorem sum_lit_false_eq {n : Nat} (a : Assignment n) :
    (∑ l : Lit n, if !l.eval a then (1 : ℝ) else 0) = (n : ℝ) := by
  let e : Lit n ≃ Fin n × Bool :=
    { toFun := fun l => (l.var, l.sign)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hpair : (∑ l : Lit n, if !l.eval a then (1 : ℝ) else 0) =
      ∑ v : Fin n, ∑ s : Bool, if !({ var := v, sign := s } : Lit n).eval a then (1 : ℝ) else 0 := by
    rw [Fintype.sum_equiv e
      (fun l : Lit n => if !l.eval a then (1 : ℝ) else 0)
      (fun p : Fin n × Bool => if !({ var := p.1, sign := p.2 } : Lit n).eval a then (1 : ℝ) else 0)
      (fun l => by rcases l with ⟨_, _⟩; rfl)]
    exact Fintype.sum_prod_type _
  rw [hpair]
  have hv1 : ∀ v : Fin n,
      (∑ s : Bool, if !({ var := v, sign := s } : Lit n).eval a then (1 : ℝ) else 0) = (1 : ℝ) :=
    fun v => by
      rw [Fintype.sum_bool]
      cases ha : a v <;> simp [Lit.eval, ha]
  simp_rw [hv1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem card_pair_univ {n : Nat} :
    (∑ _p : Lit n × Lit n, (1 : ℝ)) = 4 * (n : ℝ) ^ 2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, HrubesPudlakRandomCNFCPLB.card_lit,
    nsmul_eq_mul, mul_one]
  push_cast
  ring

private theorem sum_pairFalseInd {n : Nat} (a : Assignment n) :
    (∑ p : Lit n × Lit n, pairFalseInd a p) = (n : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  have hfact :
      (∑ l₁ : Lit n, ∑ l₂ : Lit n, pairFalseInd a (l₁, l₂)) =
      (∑ l₁ : Lit n, if !l₁.eval a then (1 : ℝ) else 0) *
        (∑ l₂ : Lit n, if !l₂.eval a then (1 : ℝ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    dsimp only [pairFalseInd]
    cases l₁.eval a <;> cases l₂.eval a <;> simp
  rw [hfact, sum_lit_false_eq a, sq]

private theorem sum_pairFalseInd_sub_sq {n : Nat} (a : Assignment n) :
    ∑ p : Lit n × Lit n, (pairFalseInd a p - 1 / 4) ^ 2 = (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by
  have hexp : ∀ p : Lit n × Lit n,
      (pairFalseInd a p - 1 / 4) ^ 2 =
        (1 / 2 : ℝ) * pairFalseInd a p + (1 / 16 : ℝ) := fun p => by
    dsimp only [pairFalseInd]
    cases (!p.1.eval a && !p.2.eval a) <;> norm_num
  have hc : (∑ _p : Lit n × Lit n, (1 / 16 : ℝ)) = (1 / 16 : ℝ) * (4 * (n : ℝ) ^ 2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, HrubesPudlakRandomCNFCPLB.card_lit,
      nsmul_eq_mul]
    push_cast
    ring
  calc (∑ p : Lit n × Lit n, (pairFalseInd a p - 1 / 4) ^ 2)
      = ∑ p : Lit n × Lit n, ((1 / 2 : ℝ) * pairFalseInd a p + (1 / 16 : ℝ)) :=
          Finset.sum_congr rfl fun p _ => hexp p
    _ = (1 / 2 : ℝ) * (∑ p : Lit n × Lit n, pairFalseInd a p) +
          ∑ _p : Lit n × Lit n, (1 / 16 : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 + (1 / 16 : ℝ) * (4 * (n : ℝ) ^ 2) := by
          rw [sum_pairFalseInd, hc]
    _ = (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by ring

/-- **Friedman–Goerdt Pair-Graph Spectral Unsatisfiability Certificate (`PairGraphSpectralCert`):**
a non-negative symmetric matrix `M` over `Lit n × Lit n` supported on valid `4`-clause pairs of
`F.toCNF`, together with a zero-sum (`1^⊥`) Rayleigh bound `Λ` and centered degree deviation
`degDevSq := ∑ p, (d(p) - dbar)^2` such that `(1/16) W > (3/4) Λ n²` and
`((1/16) W - (3/4) Λ n²)² > (3/16) n² · degDevSq`. -/
structure PairGraphSpectralCert {n : Nat} (cnf : CNF n) where
  M : (Lit n × Lit n) → (Lit n × Lit n) → ℝ
  nonneg : ∀ p q : Lit n × Lit n, 0 ≤ M p q
  symm : ∀ p q : Lit n × Lit n, M p q = M q p
  validSupport : ∀ p q : Lit n × Lit n, M p q ≠ 0 → PairGraphEdgeValid cnf p q
  Λ : ℝ
  zeroSumRayleigh : ZeroSumRayleighBound M Λ
  dbar : ℝ
  degDevSq : ℝ
  totalWeight_gt :
    (3 / 4 : ℝ) * Λ * (n : ℝ) ^ 2 < (1 / 16 : ℝ) * ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, M p q
  degDev_bound :
    degDevSq = ∑ p : Lit n × Lit n, ((∑ q : Lit n × Lit n, M p q) - dbar) ^ 2
  spectral_gap :
    (3 / 16 : ℝ) * (n : ℝ) ^ 2 * degDevSq <
      ((1 / 16 : ℝ) * (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, M p q) -
        (3 / 4 : ℝ) * Λ * (n : ℝ) ^ 2) ^ 2

/-- Unconditional soundness of `PairGraphSpectralCert`: any `PairGraphSpectralCert cnf` certifies
`cnf.Unsatisfiable`. -/
theorem pairGraphSpectralCert_unsat {n : Nat} {cnf : CNF n} (C : PairGraphSpectralCert cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      let f : Lit n × Lit n → ℝ := pairFalseInd a
      let g : Lit n × Lit n → ℝ := fun p => f p - 1 / 4
      let d : Lit n × Lit n → ℝ := fun p => ∑ q : Lit n × Lit n, C.M p q
      let W : ℝ := ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, C.M p q
      have hf_zero : ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, f p * C.M p q * f q = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
        by_cases hM : C.M p q = 0
        · rw [hM, mul_zero, zero_mul]
        · have hv := C.validSupport p q hM
          by_cases hfp : (!p.1.eval a && !p.2.eval a) = true
          · by_cases hfq : (!q.1.eval a && !q.2.eval a) = true
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfp hfq
              exact False.elim
                (pairGraphEdgeValid_forbids_all_false hv ha hfp.1 hfp.2 hfq.1 hfq.2)
            · have hfq0 : f q = 0 := by
                dsimp only [f, pairFalseInd]
                simp [hfq]
              rw [hfq0, mul_zero]
          · have hfp0 : f p = 0 := by
              dsimp only [f, pairFalseInd]
              simp [hfp]
            rw [hfp0, zero_mul, zero_mul]
      have hg_sum0 : ∑ p : Lit n × Lit n, g p = 0 := by
        dsimp only [g, f]
        rw [Finset.sum_sub_distrib, sum_pairFalseInd, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, HrubesPudlakRandomCNFCPLB.card_lit, nsmul_eq_mul]
        push_cast
        ring
      have hg_norm : ∑ p : Lit n × Lit n, g p ^ 2 = (3 / 4 : ℝ) * (n : ℝ) ^ 2 :=
        sum_pairFalseInd_sub_sq a
      have hquad_id :
          (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, f p * C.M p q * f q) =
          (1 / 16 : ℝ) * W + (1 / 2 : ℝ) * (∑ p : Lit n × Lit n, g p * (d p - C.dbar)) +
            ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, g p * C.M p q * g q := by
        have hfg : ∀ p : Lit n × Lit n, f p = g p + 1 / 4 := fun p => by dsimp only [g]; ring
        have hexp : ∀ p q : Lit n × Lit n,
            f p * C.M p q * f q =
              (1 / 16 : ℝ) * C.M p q + (1 / 4 : ℝ) * (g p * C.M p q) +
              (1 / 4 : ℝ) * (C.M p q * g q) + g p * C.M p q * g q := fun p q => by
          rw [hfg p, hfg q]
          ring
        have hW : (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, (1 / 16 : ℝ) * C.M p q) =
            (1 / 16 : ℝ) * W := by
          simp_rw [← Finset.mul_sum]
          dsimp only [W]
        have h1 : (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, (1 / 4 : ℝ) * (C.M p q * g q)) =
            (1 / 4 : ℝ) * ∑ p : Lit n × Lit n, g p * d p := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [d]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [C.symm q p, mul_comm]
        have h2 : (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, (1 / 4 : ℝ) * (g p * C.M p q)) =
            (1 / 4 : ℝ) * ∑ p : Lit n × Lit n, g p * d p := by
          simp_rw [← Finset.mul_sum]
          dsimp only [d]
        have hc0 : ∑ p : Lit n × Lit n, g p * C.dbar = 0 := by
          rw [← Finset.sum_mul, hg_sum0, zero_mul]
        have hdiff : ∑ p : Lit n × Lit n, g p * (d p - C.dbar) =
            ∑ p : Lit n × Lit n, g p * d p := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hc0, sub_zero]
        have hsum4 : ∀ (A B Cc D : (Lit n × Lit n) → (Lit n × Lit n) → ℝ),
            (∑ p, ∑ q, (A p q + B p q + Cc p q + D p q)) =
              (∑ p, ∑ q, A p q) + (∑ p, ∑ q, B p q) +
              (∑ p, ∑ q, Cc p q) + (∑ p, ∑ q, D p q) := fun A B Cc D => by
          simp only [Finset.sum_add_distrib]
        calc (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, f p * C.M p q * f q)
            = ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n,
                ((1 / 16 : ℝ) * C.M p q + (1 / 4 : ℝ) * (g p * C.M p q) +
                  (1 / 4 : ℝ) * (C.M p q * g q) + g p * C.M p q * g q) :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hexp p q
          _ = (1 / 16 : ℝ) * W + (1 / 4 : ℝ) * (∑ p : Lit n × Lit n, g p * d p) +
                (1 / 4 : ℝ) * (∑ p : Lit n × Lit n, g p * d p) +
                ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, g p * C.M p q * g q := by
              rw [hsum4, hW, h2, h1]
          _ = (1 / 16 : ℝ) * W + (1 / 2 : ℝ) * (∑ p : Lit n × Lit n, g p * (d p - C.dbar)) +
                ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, g p * C.M p q * g q := by
              rw [hdiff]
              ring
      have hray := C.zeroSumRayleigh g hg_sum0
      rw [hg_norm] at hray
      have hray_ge : -(C.Λ * ((3 / 4 : ℝ) * (n : ℝ) ^ 2)) ≤
          ∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, g p * C.M p q * g q := by
        have := neg_abs_le (∑ p : Lit n × Lit n, ∑ q : Lit n × Lit n, g p * C.M p q * g q)
        linarith
      have hlin_bd :
          (1 / 16 : ℝ) * W - (3 / 4 : ℝ) * C.Λ * (n : ℝ) ^ 2 ≤
            -(1 / 2 : ℝ) * ∑ p : Lit n × Lit n, g p * (d p - C.dbar) := by
        linarith [hf_zero, hquad_id, hray_ge]
      have hpos : 0 < (1 / 16 : ℝ) * W - (3 / 4 : ℝ) * C.Λ * (n : ℝ) ^ 2 := by
        linarith [C.totalWeight_gt]
      have hsq_lhs :
          ((1 / 16 : ℝ) * W - (3 / 4 : ℝ) * C.Λ * (n : ℝ) ^ 2) ^ 2 ≤
            (-(1 / 2 : ℝ) * ∑ p : Lit n × Lit n, g p * (d p - C.dbar)) ^ 2 := by
        nlinarith [hlin_bd, hpos]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Lit n × Lit n))
        g (fun p => d p - C.dbar)
      rw [hg_norm, ← C.degDev_bound] at hcs
      have hsq_rhs :
          (-(1 / 2 : ℝ) * ∑ p : Lit n × Lit n, g p * (d p - C.dbar)) ^ 2 =
            (1 / 4 : ℝ) * (∑ p : Lit n × Lit n, g p * (d p - C.dbar)) ^ 2 := by ring
      rw [hsq_rhs] at hsq_lhs
      have hfin : ((1 / 16 : ℝ) * W - (3 / 4 : ℝ) * C.Λ * (n : ℝ) ^ 2) ^ 2 ≤
          (3 / 16 : ℝ) * (n : ℝ) ^ 2 * C.degDevSq := by
        linarith [hsq_lhs, hcs]
      linarith [C.spectral_gap, hfin]

/-! ## Section 4: Exact Proof-System Compilations (`PC_{𝔽₂}`, `Res(⊕)`, `AC⁰[2]`, `TC⁰`) -/

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private theorem poly_zmod2_one_add_one {n : Nat} :
    (1 : MvPolynomial (Fin n) (ZMod 2)) + 1 = 0 := by
  rw [← map_one (MvPolynomial.C : ZMod 2 →+* MvPolynomial (Fin n) (ZMod 2)),
    ← map_add, zmod2_one_add_one, map_zero]

private theorem sum_parityClausesAux_zmod2 {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool),
      ((parityClausesAux vs rhs).map (clausePoly (ZMod 2))).sum =
        (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
          if rhs then 1 else 0
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux, clausePoly]
  | v :: vs, rhs => by
      have ih1 := sum_parityClausesAux_zmod2 vs (!rhs)
      have ih2 := sum_parityClausesAux_zmod2 vs rhs
      let P : MvPolynomial (Fin n) (ZMod 2) :=
        (vs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
          if rhs then 1 else 0
      have hflip : (if !rhs then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) =
          (if rhs then 1 else 0) + 1 := by
        cases rhs <;> simp [poly_zmod2_one_add_one]
      have hih1' : ((parityClausesAux vs (!rhs)).map (clausePoly (ZMod 2))).sum = P + 1 := by
        rw [ih1, hflip]
        dsimp only [P]
        ring
      have hmap1 : ∀ c : Clause n,
          clausePoly (ZMod 2) (⟨v, false⟩ :: c) =
            (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2)) * clausePoly (ZMod 2) c := by
        intro c
        simp [clausePoly, litPoly]
      have hmap2 : ∀ c : Clause n,
          clausePoly (ZMod 2) (⟨v, true⟩ :: c) =
            (1 - (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2))) * clausePoly (ZMod 2) c := by
        intro c
        simp [clausePoly, litPoly]
      have hmul1 : (((parityClausesAux vs (!rhs)).map (fun c => ⟨v, false⟩ :: c)).map
          (clausePoly (ZMod 2))).sum =
          (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2)) * (P + 1) := by
        rw [List.map_map]
        simp only [Function.comp_def, hmap1]
        have hdist : ∀ (l : List (Clause n)) (a : MvPolynomial (Fin n) (ZMod 2)),
            (l.map fun c => a * clausePoly (ZMod 2) c).sum =
              a * (l.map (clausePoly (ZMod 2))).sum := by
          intro l a
          induction l with
          | nil => simp
          | cons hd tl ih => simp [ih, mul_add]
        rw [hdist, hih1']
      have hmul2 : (((parityClausesAux vs rhs).map (fun c => ⟨v, true⟩ :: c)).map
          (clausePoly (ZMod 2))).sum =
          (1 - (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2))) * P := by
        rw [List.map_map]
        simp only [Function.comp_def, hmap2]
        have hdist : ∀ (l : List (Clause n)) (a : MvPolynomial (Fin n) (ZMod 2)),
            (l.map fun c => a * clausePoly (ZMod 2) c).sum =
              a * (l.map (clausePoly (ZMod 2))).sum := by
          intro l a
          induction l with
          | nil => simp
          | cons hd tl ih => simp [ih, mul_add]
        rw [hdist, ih2]
      dsimp only [parityClausesAux]
      rw [List.map_append, List.sum_append, hmul1, hmul2, List.map_cons, List.sum_cons]
      dsimp only [P]
      ring

private theorem sum_map_X_eq_sum_countEq_zmod2 {n : Nat} (xs : List (Fin n)) :
    (xs.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
      ∑ v : Fin n, (countEq xs v : ZMod 2) • MvPolynomial.X v := by
  induction xs with
  | nil => simp [countEq]
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, ih, countEq, Nat.cast_add, add_smul,
        Finset.sum_add_distrib]
      congr 1
      have hsing : (∑ x : Fin n, ((if y = x then (1 : Nat) else 0 : Nat) : ZMod 2) •
            (MvPolynomial.X x : MvPolynomial (Fin n) (ZMod 2))) = MvPolynomial.X y := by
        have hite : ∀ x : Fin n,
            ((if y = x then (1 : Nat) else 0 : Nat) : ZMod 2) •
              (MvPolynomial.X x : MvPolynomial (Fin n) (ZMod 2)) =
              if x = y then MvPolynomial.X y else (0 : MvPolynomial (Fin n) (ZMod 2)) := fun x => by
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            simp [hyx, hxy]
        simp_rw [hite]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hsing.symm

private theorem zmod2_cast_eq_zero_of_mod2 {k : Nat} (hk : k % 2 = 0) : (k : ZMod 2) = 0 := by
  have hk2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk
  rcases hk2 with ⟨q, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul]

private theorem blocksToCNF_poly_sum_eq_one {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    ((blocksToCNF W.blocks).map (clausePoly (ZMod 2))).sum = 1 := by
  have hblk : ∀ bs : List (EvenCoverBlock n),
      ((blocksToCNF bs).map (clausePoly (ZMod 2))).sum =
        ((bs.flatMap EvenCoverBlock.vars).map
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
          if xorList EvenCoverBlock.rhs bs then 1 else 0 := by
    intro bs
    induction bs with
    | nil => simp [blocksToCNF, xorList]
    | cons b rest ih =>
        dsimp only [blocksToCNF]
        rw [List.flatMap_cons, List.map_append, List.sum_append]
        change ((parityClausesAux b.vars b.rhs).map (clausePoly (ZMod 2))).sum +
            ((blocksToCNF rest).map (clausePoly (ZMod 2))).sum = _
        rw [sum_parityClausesAux_zmod2, ih]
        rw [List.flatMap_cons, List.map_append, List.sum_append, xorList]
        let Pb : MvPolynomial (Fin n) (ZMod 2) :=
          (b.vars.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum
        let Pr : MvPolynomial (Fin n) (ZMod 2) :=
          ((rest.flatMap EvenCoverBlock.vars).map
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum
        change (Pb + if b.rhs then 1 else 0) + (Pr + if xorList EvenCoverBlock.rhs rest then 1 else 0) =
          (Pb + Pr) + if xor b.rhs (xorList EvenCoverBlock.rhs rest) then 1 else 0
        cases b.rhs <;> cases xorList EvenCoverBlock.rhs rest <;> simp [Bool.xor]
        · rw [← add_assoc]
        · rw [add_assoc Pb 1 Pr, add_comm (1 : MvPolynomial (Fin n) (ZMod 2)) Pr, ← add_assoc Pb Pr 1]
        · rw [← add_assoc (Pb + 1) Pr 1, add_assoc Pb 1 Pr,
            add_comm (1 : MvPolynomial (Fin n) (ZMod 2)) Pr, ← add_assoc Pb Pr 1,
            add_assoc (Pb + Pr) 1 1, poly_zmod2_one_add_one, add_zero]
  rw [hblk W.blocks, sum_map_X_eq_sum_countEq_zmod2, W.oddRhs]
  have hzero : (∑ v : Fin n,
      ((countEq (W.blocks.flatMap EvenCoverBlock.vars) v : ZMod 2) •
        (MvPolynomial.X v : MvPolynomial (Fin n) (ZMod 2)))) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [zmod2_cast_eq_zero_of_mod2 (W.evenVars v), zero_smul]
  rw [hzero, zero_add]
  simp

private theorem blocksToCNF_length_le {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    (blocksToCNF W.blocks).length ≤ W.blockCount * 2 ^ W.width := by
  have hlen_pa : ∀ (vs : List (Fin n)) (target : Bool),
      (parityClausesAux vs target).length ≤ 2 ^ vs.length := by
    intro vs
    induction vs with
    | nil => intro target; cases target <;> simp [parityClausesAux]
    | cons v vs ih =>
        intro target
        simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
          Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add (ih (!target)) (ih target)
  have hgen : ∀ bs : List (EvenCoverBlock n),
      (∀ b ∈ bs, b.vars.length ≤ W.width) →
      (blocksToCNF bs).length ≤ bs.length * 2 ^ W.width := by
    intro bs hbs
    induction bs with
    | nil => simp [blocksToCNF]
    | cons b rest ih =>
        dsimp only [blocksToCNF]
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hb : (parityClausesAux b.vars b.rhs).length ≤ 2 ^ W.width :=
          le_trans (hlen_pa b.vars b.rhs)
            (Nat.pow_le_pow_right Nat.two_pos (hbs b List.mem_cons_self))
        have hr := ih fun x hx => hbs x (List.mem_cons_of_mem _ hx)
        dsimp only [blocksToCNF] at hr
        omega
  exact hgen W.blocks fun b hb => W.vars_length_le_width hb

private theorem blocksToCNF_clause_len_le {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    ∀ c ∈ blocksToCNF W.blocks, c.length ≤ W.width := by
  intro c hc
  rw [blocksToCNF, List.mem_flatMap] at hc
  rcases hc with ⟨blk, hblk, hmem⟩
  exact le_trans (AC02FregeWRPBarrier.parityClausesAux_len_le blk.vars blk.rhs c hmem)
    (W.vars_length_le_width hblk)

private theorem polyDeg_add_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    polyDeg (p + q) ≤ max (polyDeg p) (polyDeg q) :=
  MvPolynomial.totalDegree_add p q

private noncomputable def pcSumClausesLoop {n : Nat} (cnf : CNF n) (sumIdx baseLen : Nat) :
    List (Clause n) → List (PCStep (ZMod 2) n)
  | [] => []
  | c :: cs =>
      let j := cnf.idxOf c
      [.axiomStep j, .lincomb (1 : ZMod 2) sumIdx 1 baseLen] ++
        pcSumClausesLoop cnf (baseLen + 1) (baseLen + 2) cs

private theorem pcSumClausesLoop_spec {n : Nat} (cnf : CNF n) (w : Nat) :
    ∀ (cs : List (Clause n)), (∀ c ∈ cs, c ∈ cnf) → (∀ c ∈ cs, c.length ≤ w) →
      ∀ (acc : List (MvPolynomial (Fin n) (ZMod 2))) (sumIdx : Nat) (curSum : MvPolynomial (Fin n) (ZMod 2)),
      sumIdx < acc.length →
      acc.getD sumIdx 0 = curSum →
      polyDeg curSum ≤ w →
      (∀ q ∈ acc, polyDeg q ≤ w) →
      ∃ kAcc : Nat,
        let axioms := cnf.map (clausePoly (ZMod 2))
        let out := pcLinesAux axioms acc (pcSumClausesLoop cnf sumIdx acc.length cs)
        out.length = acc.length + 2 * cs.length ∧
        (∀ q ∈ out, polyDeg q ≤ w) ∧
        (∀ q ∈ out, q ∈ acc ∨ polySize q ≤ polySize curSum + cs.length * 2 ^ w) ∧
        out.getLast? = (if cs = [] then acc.getLast? else
          some (curSum + (cs.map (clausePoly (ZMod 2))).sum)) ∧
        kAcc = out.length := by
  intro cs
  induction cs with
  | nil =>
      intro _ _ acc sumIdx curSum hidx hget hdeg hacc
      refine ⟨acc.length, ?_, ?_, ?_, ?_, rfl⟩
      · simp [pcSumClausesLoop, pcLinesAux]
      · simpa [pcSumClausesLoop, pcLinesAux] using hacc
      · intro q hq; simp [pcSumClausesLoop, pcLinesAux] at hq; exact Or.inl hq
      · simp [pcSumClausesLoop, pcLinesAux]
  | cons c rest ih =>
      intro hcs_sub hcs_len acc sumIdx curSum hidx hget hdeg hacc
      let axioms := cnf.map (clausePoly (ZMod 2))
      let j := cnf.idxOf c
      have hc_mem : c ∈ cnf := hcs_sub c List.mem_cons_self
      have hj_lt : j < cnf.length := List.idxOf_lt_length_iff.mpr hc_mem
      have hj_get : axioms.getD j 0 = clausePoly (ZMod 2) c := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_lt]
        simp [j, List.getElem_idxOf hj_lt]
      have hax_deg : polyDeg (clausePoly (ZMod 2) c) ≤ w :=
        le_trans (polyDeg_clausePoly_le (ZMod 2) c) (hcs_len c List.mem_cons_self)
      have hax_sz : polySize (clausePoly (ZMod 2) c) ≤ 2 ^ w :=
        le_trans (polySize_clausePoly_le (ZMod 2) c)
          (Nat.pow_le_pow_right Nat.two_pos (hcs_len c List.mem_cons_self))
      let acc1 := acc ++ [clausePoly (ZMod 2) c]
      let nextSum := curSum + clausePoly (ZMod 2) c
      let acc2 := acc1 ++ [nextSum]
      have hstep12 : pcLinesAux axioms acc [.axiomStep j, .lincomb (1 : ZMod 2) sumIdx 1 acc.length] = acc2 := by
        dsimp only [pcLinesAux, pcEvalStep]
        rw [hj_get]
        have hget1 : acc1.getD sumIdx 0 = curSum := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx]
          rw [List.getD_eq_getElem?_getD] at hget
          exact hget
        have hget2 : acc1.getD acc.length 0 = clausePoly (ZMod 2) c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self]
          simp [acc1]
        rw [hget1, hget2, one_smul, one_smul]
      have hacc2_len : acc2.length = acc.length + 2 := by simp [acc2, acc1]
      have hdeg_next : polyDeg nextSum ≤ w :=
        le_trans (polyDeg_add_le curSum (clausePoly (ZMod 2) c)) (max_le hdeg hax_deg)
      have hsz_next : polySize nextSum ≤ polySize curSum + 2 ^ w :=
        le_trans (polySize_add_le curSum (clausePoly (ZMod 2) c)) (Nat.add_le_add_left hax_sz _)
      have hacc2_deg : ∀ q ∈ acc2, polyDeg q ≤ w := by
        intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · rcases List.mem_append.mp hq1 with hqa | hqc
          · exact hacc q hqa
          · rw [List.mem_singleton] at hqc; rw [hqc]; exact hax_deg
        · rw [List.mem_singleton] at hq2; rw [hq2]; exact hdeg_next
      have hacc2_get : acc2.getD (acc.length + 1) 0 = nextSum := by
        dsimp only [acc2, acc1]
        rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        rfl
      have ih_rec := ih
        (fun x hx => hcs_sub x (List.mem_cons_of_mem _ hx))
        (fun x hx => hcs_len x (List.mem_cons_of_mem _ hx))
        acc2 (acc.length + 1) nextSum
        (by rw [hacc2_len]; omega)
        hacc2_get hdeg_next hacc2_deg
      rcases ih_rec with ⟨kAcc, hlen_rec, hdeg_rec, hsz_rec, hlast_rec, rfl⟩
      refine ⟨(pcLinesAux axioms acc (pcSumClausesLoop cnf sumIdx acc.length (c :: rest))).length,
        ?_, ?_, ?_, ?_, rfl⟩
      · change (pcLinesAux axioms acc ([.axiomStep j, .lincomb (1 : ZMod 2) sumIdx 1 acc.length] ++
            pcSumClausesLoop cnf (acc.length + 1) (acc.length + 2) rest)).length = _
        rw [pcLinesAux_append, hstep12, ← hacc2_len]
        rw [hlen_rec, hacc2_len, List.length_cons]
        omega
      · change ∀ q ∈ pcLinesAux axioms acc ([.axiomStep j, .lincomb (1 : ZMod 2) sumIdx 1 acc.length] ++
            pcSumClausesLoop cnf (acc.length + 1) (acc.length + 2) rest), polyDeg q ≤ w
        rw [pcLinesAux_append, hstep12, ← hacc2_len]
        exact hdeg_rec
      · intro q hq
        change q ∈ pcLinesAux axioms acc ([.axiomStep j, .lincomb (1 : ZMod 2) sumIdx 1 acc.length] ++
            pcSumClausesLoop cnf (acc.length + 1) (acc.length + 2) rest) at hq
        rw [pcLinesAux_append, hstep12, ← hacc2_len] at hq
        rcases hsz_rec q hq with hq_acc2 | hq_big
        · rcases List.mem_append.mp hq_acc2 with hq_acc1 | hq_next
          · rcases List.mem_append.mp hq_acc1 with hq_acc | hq_ax
            · exact Or.inl hq_acc
            · rw [List.mem_singleton] at hq_ax; rw [hq_ax]
              refine Or.inr ?_
              have hlen1 : 1 ≤ (c :: rest).length := by simp
              have h2le : 2 ^ w ≤ (c :: rest).length * 2 ^ w :=
                Nat.le_mul_of_pos_left _ hlen1
              omega
          · rw [List.mem_singleton] at hq_next; rw [hq_next]
            refine Or.inr ?_
            rw [List.length_cons, Nat.succ_mul]
            omega
        · refine Or.inr ?_
          rw [List.length_cons, Nat.succ_mul]
          omega
      · change (pcLinesAux axioms acc ([.axiomStep j, .lincomb (1 : ZMod 2) sumIdx 1 acc.length] ++
            pcSumClausesLoop cnf (acc.length + 1) (acc.length + 2) rest)).getLast? = _
        rw [pcLinesAux_append, hstep12, ← hacc2_len]
        rw [hlast_rec]
        have hne : c :: rest ≠ [] := List.cons_ne_nil c rest
        simp only [hne, ↓reduceIte, List.map_cons, List.sum_cons]
        by_cases hrest : rest = []
        · subst hrest
          simp [acc2, nextSum]
        · simp only [hrest, ↓reduceIte, nextSum, add_assoc]

/-- **Polynomial `PC_{𝔽₂}` Compilation of `EvenCoverWitness` (`evenCover_to_pcF2`):**
every width-`≤ w`, `t`-block `EvenCoverWitness cnf` compiles to an explicit `PCProof (ZMod 2)`
refutation of `cnf.map (clausePoly (ZMod 2))` of degree at most `W.width` (hence `≤ max W.width 1`)
and monomial size polynomial in `t := W.blockCount` and `2 ^ W.width`. -/
theorem evenCover_to_pcF2 {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    ∃ π : PCProof (ZMod 2) (cnf.map (clausePoly (ZMod 2))),
      π.deg ≤ W.width ∧
      π.deg ≤ max W.width 1 ∧
      π.steps.length ≤ 2 * (W.blockCount * 2 ^ W.width) + 1 ∧
      π.size ≤ (2 * (W.blockCount * 2 ^ W.width) + 1) * (W.blockCount * 4 ^ W.width) + 1 := by
  let axioms := cnf.map (clausePoly (ZMod 2))
  let cs := blocksToCNF W.blocks
  have hcs_sub : ∀ c ∈ cs, c ∈ cnf := blocksToCNF_subset W.contained
  have hcs_len : ∀ c ∈ cs, c.length ≤ W.width := blocksToCNF_clause_len_le W
  have hcs_card : cs.length ≤ W.blockCount * 2 ^ W.width := blocksToCNF_length_le W
  have hsum1 : (cs.map (clausePoly (ZMod 2))).sum = 1 := blocksToCNF_poly_sum_eq_one W
  have hcs_ne : cs ≠ [] := by
    intro hnil
    rw [hnil] at hsum1
    simp at hsum1
  let step0 : PCStep (ZMod 2) n := .lincomb (0 : ZMod 2) 0 0 0
  let steps := step0 :: pcSumClausesLoop cnf 0 1 cs
  have hacc0 : pcLinesAux axioms [] [step0] = [0] := by simp [pcLinesAux, pcEvalStep, step0]
  have hloop := pcSumClausesLoop_spec cnf W.width cs hcs_sub hcs_len [0] 0 0
    (by simp) (by simp) (by simp [polyDeg])
    (fun q hq => by rw [List.mem_singleton] at hq; rw [hq]; simp [polyDeg])
  rcases hloop with ⟨_, hlen, hdeg_all, hsz_all, hlast, _⟩
  have hlines_eq : pcLines axioms steps =
      pcLinesAux axioms [0] (pcSumClausesLoop cnf 0 1 cs) := by
    dsimp only [pcLines, steps]
    change pcLinesAux axioms [] ([step0] ++ pcSumClausesLoop cnf 0 1 cs) = _
    rw [pcLinesAux_append, hacc0]
  change (pcLinesAux axioms [0] (pcSumClausesLoop cnf 0 1 cs)).length = 1 + 2 * cs.length at hlen
  change ∀ q ∈ pcLinesAux axioms [0] (pcSumClausesLoop cnf 0 1 cs), polyDeg q ≤ W.width at hdeg_all
  change ∀ q ∈ pcLinesAux axioms [0] (pcSumClausesLoop cnf 0 1 cs),
    q ∈ [0] ∨ polySize q ≤ polySize 0 + cs.length * 2 ^ W.width at hsz_all
  change (pcLinesAux axioms [0] (pcSumClausesLoop cnf 0 1 cs)).getLast? =
    (if cs = [] then ([0] : List (MvPolynomial (Fin n) (ZMod 2))).getLast? else
      some (0 + (cs.map (clausePoly (ZMod 2))).sum)) at hlast
  have hlast_one : (pcLines axioms steps).getLast? = some 1 := by
    rw [hlines_eq, hlast]
    simp only [hcs_ne, ↓reduceIte, zero_add, hsum1]
  let π : PCProof (ZMod 2) axioms := ⟨steps, hlast_one⟩
  have hdeg_le : π.deg ≤ W.width := by
    dsimp only [PCProof.deg, π]
    have hfold : ∀ (l : List Nat), (∀ d ∈ l, d ≤ W.width) → l.foldl max 0 ≤ W.width := by
      intro l hl
      suffices hgen : ∀ (m : Nat) (xs : List Nat), m ≤ W.width → (∀ d ∈ xs, d ≤ W.width) →
          xs.foldl max m ≤ W.width from hgen 0 l (Nat.zero_le _) hl
      intro m xs
      induction xs generalizing m with
      | nil => intro hm _; exact hm
      | cons x xs ih =>
          intro hm hxs
          exact ih (max m x) (max_le hm (hxs x List.mem_cons_self))
            fun d hd => hxs d (List.mem_cons_of_mem _ hd)
    apply hfold
    intro d hd
    rw [List.mem_map] at hd
    rcases hd with ⟨q, hq, rfl⟩
    rw [hlines_eq] at hq
    exact hdeg_all q hq
  refine ⟨π, hdeg_le, le_trans hdeg_le (le_max_left _ _), ?_, ?_⟩
  · dsimp only [π]
    have hlen_lines : steps.length = (pcLines axioms steps).length := by
      have hl := pcLinesAux_length_eq axioms [0] (pcSumClausesLoop cnf 0 1 cs)
      rw [hlines_eq, hl, List.length_singleton]
      simp [steps, Nat.add_comm]
    have hlines_len : (pcLines axioms steps).length = 1 + 2 * cs.length := by
      rw [hlines_eq, hlen]
    omega
  · dsimp only [PCProof.size, π]
    have h4 : (W.blockCount * 2 ^ W.width) * 2 ^ W.width = W.blockCount * 4 ^ W.width := by
      rw [Nat.mul_assoc, ← Nat.mul_pow]
    have hline_sz : ∀ q ∈ pcLines axioms steps, polySize q ≤ W.blockCount * 4 ^ W.width := by
      intro q hq
      rw [hlines_eq] at hq
      rcases hsz_all q hq with hq0 | hq_le
      · rw [List.mem_singleton] at hq0; rw [hq0]; simp [polySize]
      · have hzero : polySize (0 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by simp [polySize]
        rw [hzero, zero_add] at hq_le
        calc polySize q ≤ cs.length * 2 ^ W.width := hq_le
          _ ≤ (W.blockCount * 2 ^ W.width) * 2 ^ W.width := Nat.mul_le_mul_right _ hcs_card
          _ = W.blockCount * 4 ^ W.width := h4
    have hsum_le : ∀ (ls : List (MvPolynomial (Fin n) (ZMod 2))),
        (∀ q ∈ ls, polySize q ≤ W.blockCount * 4 ^ W.width) →
        (ls.map polySize).sum ≤ ls.length * (W.blockCount * 4 ^ W.width) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons q qs ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hls q List.mem_cons_self
          have h2 := ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
          omega
    have hlen_bd : (pcLines axioms steps).length ≤ 2 * (W.blockCount * 2 ^ W.width) + 1 := by
      rw [hlines_eq, hlen]
      omega
    have hs1 := hsum_le (pcLines axioms steps) hline_sz
    have hs2 := Nat.mul_le_mul_right (W.blockCount * 4 ^ W.width) hlen_bd
    exact Nat.succ_le_succ (le_trans hs1 hs2)

private theorem countEq_append_ec {α : Type} [DecidableEq α] (xs ys : List α) (x : α) :
    countEq (xs ++ ys) x = countEq xs x + countEq ys x := by
  induction xs with
  | nil => simp [countEq]
  | cons y ys' ih => simp [countEq, ih, Nat.add_assoc]

private theorem countEq_eq_zero_of_forall_ne {α : Type} [DecidableEq α] (x : α) :
    ∀ l : List α, (∀ z ∈ l, z ≠ x) → countEq l x = 0
  | [], _ => rfl
  | z :: zs, h => by
      dsimp only [countEq]
      have hne : z ≠ x := h z List.mem_cons_self
      simp only [hne, ↓reduceIte, Nat.zero_add]
      exact countEq_eq_zero_of_forall_ne x zs fun w hw => h w (List.mem_cons_of_mem _ hw)

private theorem countEq_parityCancel_mod2 {n : Nat} (xs : List (Fin n)) (v : Fin n) :
    countEq (parityCancel n xs) v % 2 = countEq xs v % 2 := by
  have hmem : v ∈ List.finRange n := List.mem_finRange v
  have hfilter : ∀ (l : List (Fin n)), l.Nodup → (v ∈ l) →
      ∀ (p : Fin n → Bool), countEq (l.filter p) v = if p v then 1 else 0 := by
    intro l hnd hvl p
    induction l with
    | nil => cases hvl
    | cons y ys ih =>
        obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
        by_cases hvy : y = v
        · subst hvy
          have hnin : ∀ z ∈ ys.filter p, z ≠ y := fun z hz => by
            intro hzy; subst hzy; exact hy_nin (List.mem_filter.mp hz).1
          have hcnt0 : countEq (ys.filter p) y = 0 := countEq_eq_zero_of_forall_ne y _ hnin
          cases hp : p y <;> simp [List.filter_cons, hp, countEq, hcnt0]
        · have hv_ys : v ∈ ys := (List.mem_cons.mp hvl).resolve_left (Ne.symm hvy)
          cases hp : p y <;> simp [List.filter_cons, hp, countEq, hvy, ih hys_nd hv_ys]
  have hcf := hfilter (List.finRange n) (List.nodup_finRange n) hmem
    (fun u => countEq xs u % 2 == 1)
  change countEq ((List.finRange n).filter (fun u => countEq xs u % 2 == 1)) v % 2 = _
  rw [hcf]
  rcases Nat.mod_two_eq_zero_or_one (countEq xs v) with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem parityCancel_nil_of_even_ec {n : Nat} (xs : List (Fin n))
    (heven : ∀ v : Fin n, countEq xs v % 2 = 0) : parityCancel n xs = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro v hv
  dsimp only [parityCancel] at hv
  have hf := (List.mem_filter.mp hv).2
  rw [heven v] at hf
  cases hf

private def resXorAccumSteps {n : Nat} (accIdx : Nat) (accVars : List (Fin n)) (accRhs : Bool)
    (nextLen : Nat) : List (EvenCoverBlock n) → List (ParityExtendedStep n) × Nat × List (Fin n) × Bool
  | [] => ([], accIdx, accVars, accRhs)
  | blk :: rest =>
      let s1 : ParityExtendedStep n := .parityFromCNF blk.vars blk.rhs
      let newVars := parityCancel n (accVars ++ blk.vars)
      let newRhs := xor accRhs blk.rhs
      let s2 : ParityExtendedStep n := .parityAdd accIdx nextLen newVars newRhs
      let recRes := resXorAccumSteps (nextLen + 1) newVars newRhs (nextLen + 2) rest
      ([s1, s2] ++ recRes.1, recRes.2)

private theorem parityExtStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (s1 s2 : List (ParityExtendedStep n)) (prev : List (ProofLine n)),
      parityExtStepsValid cnf prev (s1 ++ s2) =
        (parityExtStepsValid cnf prev s1 &&
          parityExtStepsValid cnf (prev ++ s1.map ParityExtendedStep.line) s2)
  | [], s2, prev => by simp [parityExtStepsValid]
  | x :: xs, s2, prev => by
      simp only [List.cons_append, parityExtStepsValid, List.map_cons]
      have happ : prev ++ x.line :: xs.map ParityExtendedStep.line =
          (prev ++ [x.line]) ++ xs.map ParityExtendedStep.line := by simp
      rw [parityExtStepsValid_append cnf xs s2 (prev ++ [x.line]), happ, Bool.and_assoc]

private theorem resXorAccumSteps_spec {n : Nat} (cnf : CNF n) :
    ∀ (bs : List (EvenCoverBlock n)), ParityCNFContained cnf bs →
      ∀ (prev : List (ProofLine n)) (accIdx : Nat) (accVars : List (Fin n)) (accRhs : Bool),
      prev[accIdx]? = some (.inr ⟨accVars, accRhs⟩) →
      let res := resXorAccumSteps accIdx accVars accRhs prev.length bs
      let out := prev ++ res.1.map ParityExtendedStep.line
      parityExtStepsValid cnf prev res.1 = true ∧
      res.1.length = 2 * bs.length ∧
      out[res.2.1]? = some (.inr ⟨res.2.2.1, res.2.2.2⟩) ∧
      (∀ v : Fin n, countEq res.2.2.1 v % 2 =
        (countEq accVars v + countEq (bs.flatMap EvenCoverBlock.vars) v) % 2) ∧
      res.2.2.2 = xor accRhs (xorList EvenCoverBlock.rhs bs) ∧
      (bs ≠ [] → ∃ raw : List (Fin n), res.2.2.1 = parityCancel n raw) := by
  intro bs
  induction bs with
  | nil =>
      intro _ prev accIdx accVars accRhs hacc
      dsimp only [resXorAccumSteps]
      refine ⟨rfl, rfl, ?_, fun v => by simp [countEq], by simp [xorList], fun h => absurd rfl h⟩
      simpa using hacc
  | cons blk rest ih =>
      intro hbs prev accIdx accVars accRhs hacc
      let s1 : ParityExtendedStep n := .parityFromCNF blk.vars blk.rhs
      let newVars := parityCancel n (accVars ++ blk.vars)
      let newRhs := xor accRhs blk.rhs
      let s2 : ParityExtendedStep n := .parityAdd accIdx prev.length newVars newRhs
      let prev1 := prev ++ [s1.line]
      let prev2 := prev1 ++ [s2.line]
      have hs1_val : s1.isValid cnf prev = true := by
        dsimp only [ParityExtendedStep.isValid, s1]
        rw [List.all_eq_true]
        intro c hc
        exact decide_eq_true (hbs blk List.mem_cons_self c hc)
      have hs2_val : s2.isValid cnf prev1 = true := by
        dsimp only [ParityExtendedStep.isValid, s2]
        have hi : prev1[accIdx]? = some (.inr ⟨accVars, accRhs⟩) := by
          have hlt : accIdx < prev.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hacc
            cases hacc
          dsimp only [prev1]
          rw [List.getElem?_append_left hlt, hacc]
        have hj : prev1[prev.length]? = some (.inr ⟨blk.vars, blk.rhs⟩) := by
          dsimp only [prev1]
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        rw [hi, hj]
        simp [newVars, newRhs]
      have hpre_val : parityExtStepsValid cnf prev [s1, s2] = true := by
        simp [parityExtStepsValid, hs1_val, hs2_val, prev1]
      have hprev2_len : prev2.length = prev.length + 2 := by simp [prev2, prev1]
      have hacc2 : prev2[prev.length + 1]? = some (.inr ⟨newVars, newRhs⟩) := by
        dsimp only [prev2, prev1]
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        rfl
      have hrec := ih (fun b hb => hbs b (List.mem_cons_of_mem _ hb)) prev2
        (prev.length + 1) newVars newRhs hacc2
      rw [hprev2_len] at hrec
      dsimp only [resXorAccumSteps]
      change parityExtStepsValid cnf prev ([s1, s2] ++ _) = true ∧ _
      rw [parityExtStepsValid_append, hpre_val, Bool.true_and]
      have hmap2 : [s1, s2].map ParityExtendedStep.line = [s1.line, s2.line] := rfl
      have hprev2_eq : prev ++ [s1, s2].map ParityExtendedStep.line = prev2 := by
        simp [prev2, prev1, hmap2]
      rw [hprev2_eq]
      rcases hrec with ⟨hv_rec, hlen_rec, hget_rec, hcnt_rec, hrhs_rec, hraw_rec⟩
      refine ⟨hv_rec, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, List.length_singleton, List.length_cons, hlen_rec]
        omega
      · simpa [prev2, prev1, s1, s2, newVars, newRhs, List.append_assoc] using hget_rec
      · intro v
        rw [hcnt_rec v]
        dsimp only [newVars]
        rw [Nat.add_mod, countEq_parityCancel_mod2, countEq_append_ec, List.flatMap_cons,
          countEq_append_ec, ← Nat.add_mod]
        omega
      · rw [hrhs_rec, xorList]
        dsimp only [newRhs]
        cases accRhs <;> cases blk.rhs <;> cases xorList EvenCoverBlock.rhs rest <;> rfl
      · intro _
        by_cases hnil : rest = []
        · subst hnil
          exact ⟨accVars ++ blk.vars, rfl⟩
        · exact hraw_rec hnil

private theorem countEq_nil {α : Type} [DecidableEq α] (x : α) : countEq [] x = 0 := rfl

/-- **Linear-Step `Res(⊕)` Compilation of `EvenCoverWitness` (`evenCover_to_resXor`):**
every `EvenCoverWitness cnf` with `t := W.blockCount` blocks compiles explicitly into a
`ParityExtendedResProof cnf` of size at most `2 * t + 3`. -/
theorem evenCover_to_resXor {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    ∃ π : ParityExtendedResProof cnf, π.size ≤ 2 * W.blockCount + 3 := by
  have hblocks_ne : W.blocks ≠ [] := by
    intro hnil
    have hr := W.oddRhs
    rw [hnil] at hr
    simp [xorList] at hr
  rcases List.exists_cons_of_ne_nil hblocks_ne with ⟨b0, rest, hbeq⟩
  let s0 : ParityExtendedStep n := .parityFromCNF b0.vars b0.rhs
  let s1 : ParityExtendedStep n := .parityAdd 0 0 [] false
  let prev0 : List (ProofLine n) := [s0.line, s1.line]
  have hs0_val : s0.isValid cnf [] = true := by
    dsimp only [ParityExtendedStep.isValid, s0]
    rw [List.all_eq_true]
    intro c hc
    exact decide_eq_true (W.contained b0 (by rw [hbeq]; exact List.mem_cons_self) c hc)
  have hs1_val : s1.isValid cnf [s0.line] = true := by
    dsimp only [ParityExtendedStep.isValid, s1, s0, ParityExtendedStep.line]
    have hnil0 : parityCancel n (b0.vars ++ b0.vars) = [] := by
      apply parityCancel_nil_of_even_ec
      intro v
      rw [countEq_append_ec, ← Nat.two_mul]
      omega
    have hxor0 : xor b0.rhs b0.rhs = false := by cases b0.rhs <;> rfl
    simp [hnil0, hxor0]
  have hpre_val : parityExtStepsValid cnf [] [s0, s1] = true := by
    simp [parityExtStepsValid, hs0_val, hs1_val]
  have hacc0 : prev0[1]? = some (.inr ⟨[], false⟩) := rfl
  have hrec := resXorAccumSteps_spec cnf W.blocks W.contained prev0 1 [] false hacc0
  let accum := resXorAccumSteps 1 [] false prev0.length W.blocks
  rcases hrec with ⟨hv_rec, hlen_rec, hget_rec, hcnt_rec, hrhs_rec, hraw_rec⟩
  have hv_rec' : parityExtStepsValid cnf prev0 accum.1 = true := hv_rec
  rcases hraw_rec hblocks_ne with ⟨raw, hraw⟩
  have heven_raw : ∀ v : Fin n, countEq raw v % 2 = 0 := by
    intro v
    have h1 := countEq_parityCancel_mod2 raw v
    rw [← hraw, hcnt_rec v, countEq_nil, Nat.zero_add, W.evenVars v] at h1
    exact h1.symm
  have hvars_nil : accum.2.2.1 = [] := by
    rw [hraw]
    exact parityCancel_nil_of_even_ec raw heven_raw
  have hrhs_true : accum.2.2.2 = true := by
    rw [hrhs_rec, W.oddRhs]
    rfl
  let sLast : ParityExtendedStep n := .contraFromXor accum.2.1
  let mid : List (ParityExtendedStep n) := [s0, s1] ++ accum.1
  let allSteps : List (ParityExtendedStep n) := mid ++ [sLast]
  have hmid_val : parityExtStepsValid cnf [] mid = true := by
    dsimp only [mid]
    rw [parityExtStepsValid_append, hpre_val, Bool.true_and]
    simpa [prev0] using hv_rec'
  have hsLast_val : sLast.isValid cnf (mid.map ParityExtendedStep.line) = true := by
    dsimp only [ParityExtendedStep.isValid, sLast, mid]
    have hprev_eq : [s0, s1].map ParityExtendedStep.line ++ accum.1.map ParityExtendedStep.line =
        prev0 ++ accum.1.map ParityExtendedStep.line := rfl
    rw [List.map_append, hprev_eq, hget_rec, hvars_nil, hrhs_true]
    simp
  have hall_val : parityExtStepsValid cnf [] allSteps = true := by
    dsimp only [allSteps]
    rw [parityExtStepsValid_append, hmid_val, Bool.true_and]
    simp [parityExtStepsValid, hsLast_val]
  have hall_ne : allSteps ≠ [] := by
    dsimp only [allSteps]
    exact List.append_ne_nil_of_right_ne_nil mid (List.cons_ne_nil sLast [])
  have hlast_eq : (allSteps.getLast hall_ne).line = Sum.inl [] := by
    dsimp only [allSteps]
    rw [List.getLast_append_right (List.cons_ne_nil sLast [])]
    rfl
  refine ⟨⟨allSteps, hall_val, hall_ne, hlast_eq⟩, ?_⟩
  change allSteps.length ≤ 2 * W.blockCount + 3
  dsimp only [allSteps, mid, EvenCoverWitness.blockCount]
  rw [List.length_append, List.length_append, List.length_singleton, hlen_rec]
  simp [List.length_cons]
  omega

/-- Monotonic lifting of `AC02BoundedProof subCnf d` along `subCnf ⊆ cnf`. -/
private theorem ac02_lift_subset {n d : Nat} {subCnf cnf : CNF n}
    (hsub : ∀ c ∈ subCnf, c ∈ cnf) (π : AC02BoundedProof subCnf d) :
    ∃ π' : AC02BoundedProof cnf d,
      π'.proof.stepCount = π.proof.stepCount ∧ π'.proof.symbolSize = π.proof.symbolSize := by
  have hval : ∀ (ss : List (AC02Step n)) (prev : List (AC02Formula n)),
      ac02StepsValid subCnf prev ss = true → ac02StepsValid cnf prev ss = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro prev h
        simp only [ac02StepsValid, Bool.and_eq_true] at h ⊢
        refine ⟨?_, ih _ h.2⟩
        cases s with
        | hyp c =>
            dsimp only [AC02Step.isValid] at h ⊢
            exact decide_eq_true (hsub c (of_decide_eq_true h.1))
        | _ => exact h.1
  refine ⟨⟨⟨π.proof.steps, hval π.proof.steps [] π.proof.valid, π.proof.nonempty,
    π.proof.last_bot⟩, π.depth_le⟩, rfl, rfl⟩

/-- Monotonic lifting of `PKTRefutation subCnf d` along `subCnf ⊆ cnf`. -/
private theorem pkt_lift_subset {n d : Nat} {subCnf cnf : CNF n}
    (hsub : ∀ c ∈ subCnf, c ∈ cnf) (π : PKTRefutation subCnf d) :
    ∃ π' : PKTRefutation cnf d,
      π'.stepCount = π.stepCount ∧ π'.symbolSize = π.symbolSize := by
  have hval : ∀ (ss : List (PKTStep n)) (prev : List (PKTSequent n)),
      pktStepsValid subCnf prev ss = true → pktStepsValid cnf prev ss = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro prev h
        simp only [pktStepsValid, Bool.and_eq_true] at h ⊢
        refine ⟨?_, ih _ h.2⟩
        cases s with
        | hyp c =>
            dsimp only [PKTStep.isValid] at h ⊢
            exact decide_eq_true (hsub c (of_decide_eq_true h.1))
        | _ => exact h.1
  exact ⟨⟨π.steps, hval π.steps [] π.valid, π.nonempty, π.last_eq, π.depth_le⟩, rfl, rfl⟩

private def evenCover_subWitness {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    EvenCoverWitness (blocksToCNF W.blocks) where
  blocks := W.blocks
  contained := fun blk hblk _ hc => List.mem_flatMap.mpr ⟨blk, hblk, hc⟩
  evenVars := W.evenVars
  oddRhs := W.oddRhs

private theorem evenCover_blocks_maxLen {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    maxCNFClauseLen (blocksToCNF W.blocks) ≤ W.width := by
  dsimp only [maxCNFClauseLen]
  suffices hgen : ∀ (cs : List (Clause n)) (init : Nat),
      init ≤ W.width → (∀ c ∈ cs, c.length ≤ W.width) →
      cs.foldl (fun m d => max m d.length) init ≤ W.width from
    hgen (blocksToCNF W.blocks) 0 (Nat.zero_le _) (blocksToCNF_clause_len_le W)
  intro cs
  induction cs with
  | nil => intro init hinit _; exact hinit
  | cons d ds ih =>
      intro init hinit hds
      exact ih (max init d.length) (max_le hinit (hds d List.mem_cons_self))
        fun c hc => hds c (List.mem_cons_of_mem _ hc)

/-- **Depth-`6` `AC⁰[2]`-Frege Compilation of `EvenCoverWitness` (`evenCover_to_ac02_frege`):**
every width-`≤ w`, `t`-block `EvenCoverWitness cnf` compiles via `blocksToCNF` lifting into a
depth-`6` `AC02BoundedProof cnf 6` whose step count and symbol size depend polynomially on
`t := W.blockCount`, `n`, and `2 ^ W.width`, independent of unrelated long clauses in `cnf`. -/
theorem evenCover_to_ac02_frege {n : Nat} {cnf : CNF n} (W : EvenCoverWitness cnf) :
    ∃ π : AC02BoundedProof cnf 6,
      let w := W.width
      let Wbig := max w (2 * n)
      let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
      π.proof.stepCount ≤ (2 * W.blockCount + 3) * perStep + 6 ∧
      π.proof.symbolSize ≤ ((2 * W.blockCount + 3) * perStep + 6) * (32 * Wbig + 280) + 1 := by
  obtain ⟨π0, hπ0⟩ := evenCover_to_resXor (evenCover_subWitness W)
  have hbl := evenCover_blocks_maxLen W
  obtain ⟨πSub, hst, hsym⟩ := ac02_p_simulates_resXor π0
  have hpi0_sz : π0.size ≤ 2 * W.blockCount + 3 := by
    simpa [evenCover_subWitness, EvenCoverWitness.blockCount] using hπ0
  have hw2 : maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 ≤ W.width ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hbl hbl
  have hpow2 : 2 ^ maxCNFClauseLen (blocksToCNF W.blocks) ≤ 2 ^ W.width :=
    Nat.pow_le_pow_right Nat.two_pos hbl
  have hpoly : 8 * maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 +
      46 * maxCNFClauseLen (blocksToCNF W.blocks) + 20 ≤ 8 * W.width ^ 2 + 46 * W.width + 20 := by
    omega
  have hper : 2 ^ maxCNFClauseLen (blocksToCNF W.blocks) *
        (8 * maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 +
          46 * maxCNFClauseLen (blocksToCNF W.blocks) + 20) +
        20 * n + maxCNFClauseLen (blocksToCNF W.blocks) + 8 ≤
      2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8 := by
    have hmul := Nat.mul_le_mul hpow2 hpoly
    omega
  have hmul_steps :
      π0.size *
        (2 ^ maxCNFClauseLen (blocksToCNF W.blocks) *
          (8 * maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 +
            46 * maxCNFClauseLen (blocksToCNF W.blocks) + 20) +
          20 * n + maxCNFClauseLen (blocksToCNF W.blocks) + 8) + 6 ≤
      (2 * W.blockCount + 3) *
        (2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8) + 6 :=
    Nat.add_le_add_right (Nat.mul_le_mul hpi0_sz hper) 6
  have hsteps_bd :
      πSub.proof.stepCount ≤
        (2 * W.blockCount + 3) *
          (2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8) + 6 :=
    le_trans hst hmul_steps
  have hW_le : 32 * max (maxCNFClauseLen (blocksToCNF W.blocks)) (2 * n) + 280 ≤
      32 * max W.width (2 * n) + 280 := by
    have hm : max (maxCNFClauseLen (blocksToCNF W.blocks)) (2 * n) ≤ max W.width (2 * n) :=
      Nat.max_le.mpr ⟨le_trans hbl (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    omega
  have hsym_bd :
      πSub.proof.symbolSize ≤
        ((2 * W.blockCount + 3) *
          (2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8) + 6) *
          (32 * max W.width (2 * n) + 280) + 1 :=
    le_trans hsym (Nat.succ_le_succ (Nat.mul_le_mul hmul_steps hW_le))
  obtain ⟨π, hpeq, hseq⟩ := ac02_lift_subset (blocksToCNF_subset W.contained) πSub
  exact ⟨π, hpeq ▸ hsteps_bd, hseq ▸ hsym_bd⟩

/-- **Depth-`26` `TC⁰`-Frege (`PKT`) Compilation of `EvenCoverWitness` (`evenCover_to_tc0_frege`):**
every width-`≤ w`, `t`-block `EvenCoverWitness cnf` compiles via `blocksToCNF` lifting into a
`PKTRefutation cnf d` (`26 ≤ d`) of symbol size polynomial in `t := W.blockCount`, `n`, and
`2 ^ W.width`. -/
theorem evenCover_to_tc0_frege {n d : Nat} (hd : 26 ≤ d) {cnf : CNF n} (W : EvenCoverWitness cnf) :
    ∃ π : PKTRefutation cnf d,
      let w := W.width
      let Wbig := max w (2 * n)
      let perStep := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8
      π.symbolSize ≤
        2 ^ 38 * 6 ^ 7 * (((2 * W.blockCount + 3) * perStep + 6) * (32 * Wbig + 280) + 3) ^ 15 := by
  obtain ⟨π0, hπ0⟩ := evenCover_to_resXor (evenCover_subWitness W)
  have hbl := evenCover_blocks_maxLen W
  obtain ⟨πTSub, hsym⟩ := tc0_frege_p_simulates_resXor hd π0
  have hpi0_sz : π0.size ≤ 2 * W.blockCount + 3 := by
    simpa [evenCover_subWitness, EvenCoverWitness.blockCount] using hπ0
  have hw2 : maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 ≤ W.width ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hbl hbl
  have hpow2 : 2 ^ maxCNFClauseLen (blocksToCNF W.blocks) ≤ 2 ^ W.width :=
    Nat.pow_le_pow_right Nat.two_pos hbl
  have hpoly : 8 * maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 +
      46 * maxCNFClauseLen (blocksToCNF W.blocks) + 20 ≤ 8 * W.width ^ 2 + 46 * W.width + 20 := by
    omega
  have hper : 2 ^ maxCNFClauseLen (blocksToCNF W.blocks) *
        (8 * maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 +
          46 * maxCNFClauseLen (blocksToCNF W.blocks) + 20) +
        20 * n + maxCNFClauseLen (blocksToCNF W.blocks) + 8 ≤
      2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8 := by
    have hmul := Nat.mul_le_mul hpow2 hpoly
    omega
  have hW_le : 32 * max (maxCNFClauseLen (blocksToCNF W.blocks)) (2 * n) + 280 ≤
      32 * max W.width (2 * n) + 280 := by
    have hm : max (maxCNFClauseLen (blocksToCNF W.blocks)) (2 * n) ≤ max W.width (2 * n) :=
      Nat.max_le.mpr ⟨le_trans hbl (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
    omega
  have hinner :
      (π0.size *
          (2 ^ maxCNFClauseLen (blocksToCNF W.blocks) *
            (8 * maxCNFClauseLen (blocksToCNF W.blocks) ^ 2 +
              46 * maxCNFClauseLen (blocksToCNF W.blocks) + 20) +
            20 * n + maxCNFClauseLen (blocksToCNF W.blocks) + 8) + 6) *
          (32 * max (maxCNFClauseLen (blocksToCNF W.blocks)) (2 * n) + 280) + 3 ≤
        ((2 * W.blockCount + 3) *
          (2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8) + 6) *
          (32 * max W.width (2 * n) + 280) + 3 :=
    Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul hpi0_sz hper) 6) hW_le) 3
  have hsym_bd :
      πTSub.symbolSize ≤
        2 ^ 38 * 6 ^ 7 *
          (((2 * W.blockCount + 3) *
            (2 ^ W.width * (8 * W.width ^ 2 + 46 * W.width + 20) + 20 * n + W.width + 8) + 6) *
            (32 * max W.width (2 * n) + 280) + 3) ^ 15 :=
    le_trans hsym (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner 15))
  obtain ⟨π, _, hseq⟩ := pkt_lift_subset (blocksToCNF_subset W.contained) πTSub
  exact ⟨π, hseq ▸ hsym_bd⟩

end PNP.AtseriasEvenCoverAnd3XORCore
