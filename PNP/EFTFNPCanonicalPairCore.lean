import PNP.ExtendedFregeTFNPWitnessing

/-!
# Concrete Canonical Disjoint NP-Pair Core for TFNP-Augmented Extended Frege

This support module constructs the explicit implication-DAG canonical disjoint NP-pair
`concreteEFTFNPCanonPair R` for any circuit-verified total search problem `R : CircuitTFNP`
and establishes its unconditional disjointness (`mkVerifierAB_disjoint`) together with the
linear-cost Hilbert combinator layer (`BRes`) and circuit-builder primitives (`CB`) used by
`PNP.EFTFNPCanonicalPair`.

## Contents

1. **Linear-Cost `EFBuilder` Combinators (`BRes`)**: constant-step Hilbert derivations over
   `axK`, `axS`, `axDN`, `mp`, `hyp`, `extFwd`, and `extBwd`, plus clause extraction and
   `efTFNPProofOfGoalNegDeriv`.
2. **Circuit Builder (`CB`) & Cantor Slice Codec**: prefix-preserving `InterpCircuit` builder
   with exact gate-count bounds and bijection `sliceParams` / `encodeSliceLen`.
3. **Implication-DAG Canonical Pair (`DagLayout`, `concreteEFTFNPCanonPair`)**:
   - `verifierA n`: evaluates the `z`-encoded `s`-gate implication circuit `C_A(x)` on `wA`.
   - `verifierB n`: checks an acyclic implication-DAG Hilbert `⟨EF, R⟩`-refutation wired directly
     to `R.verifier instSize` whose final step derives `⊥`.
   - `mkVerifierAB_disjoint`: unconditional disjointness of `verifierA` and `verifierB`.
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

/-! ## Section 1: Linear-Cost `EFBuilder` Combinators & Clause Extraction

We provide a flat, direct Hilbert-calculus layer (`BRes`) on top of `EFBuilder` using only
`axK`, `axS`, `axDN`, `mp`, `hyp`, `extFwd`, and `extBwd`. Every derived propositional rule adds
a small fixed constant number of steps (zero nested deduction-theorem blowup), enabling
polynomial-size formalization of implication-DAG reflection inside `EFDeriv`. -/

/-- Result bundle returned by every `EFBuilder` combinator: produces a derived line `idx` proving
`φ`, preserves all prior lines (`mono`), and adds at most `cost` steps (`len_le`). -/
structure BRes {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    (φ : FregeFormula (n + m)) (cost : Nat) where
  b : EFBuilder hyps extDefs
  idx : Nat
  has : b.HasLine idx φ
  len_le : b.lines.length ≤ b0.lines.length + cost
  mono : ∀ k χ, b0.HasLine k χ → b.HasLine k χ

/-- Transitivity helper: lifts a `BRes` built on `r1.b` back to `b0`. -/
def BRes.chain {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ ψ : FregeFormula (n + m)} {c1 c2 : Nat}
    (r1 : BRes b0 φ c1) (r2 : BRes r1.b ψ c2) : BRes b0 ψ (c1 + c2) where
  b := r2.b
  idx := r2.idx
  has := r2.has
  len_le := by have := r1.len_le; have := r2.len_le; omega
  mono := fun k χ hk => r2.mono k χ (r1.mono k χ hk)

/-- Widens the step-cost bound of a `BRes`. -/
def BRes.widen {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} {c1 c2 : Nat} (r : BRes b0 φ c1) (h : c1 ≤ c2) :
    BRes b0 φ c2 where
  b := r.b
  idx := r.idx
  has := r.has
  len_le := by have := r.len_le; omega
  mono := r.mono

/-- Pushes `axK φ ψ : φ → ψ → φ` (`1` step). -/
def bAxK {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ ψ : FregeFormula (n + m)) :
    BRes b (.imp φ (.imp ψ φ)) 1 where
  b := b.push (.axK φ ψ) rfl
  idx := b.lines.length
  has := b.hasLine_push_self (.axK φ ψ) rfl
  len_le := Nat.le_of_eq (b.push_lines_length (.axK φ ψ) rfl)
  mono := fun _ _ h => b.hasLine_push_old _ rfl h

/-- Pushes `axS φ ψ χ : (φ → ψ → χ) → (φ → ψ) → (φ → χ)` (`1` step). -/
def bAxS {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ ψ χ : FregeFormula (n + m)) :
    BRes b (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) 1 where
  b := b.push (.axS φ ψ χ) rfl
  idx := b.lines.length
  has := b.hasLine_push_self (.axS φ ψ χ) rfl
  len_le := Nat.le_of_eq (b.push_lines_length (.axS φ ψ χ) rfl)
  mono := fun _ _ h => b.hasLine_push_old _ rfl h

/-- Pushes `axDN φ : ¬¬φ → φ` (`1` step). -/
def bAxDN {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) :
    BRes b (.imp φ.neg.neg φ) 1 where
  b := b.push (.axDN φ) rfl
  idx := b.lines.length
  has := b.hasLine_push_self (.axDN φ) rfl
  len_le := Nat.le_of_eq (b.push_lines_length (.axDN φ) rfl)
  mono := fun _ _ h => b.hasLine_push_old _ rfl h

/-- Pushes a modus ponens step `φ, φ → ψ ⊢ ψ` (`1` step). -/
def bMP {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i j : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i φ) (hj : b.HasLine j (.imp φ ψ)) : BRes b ψ 1 :=
  have hval : (EFStep.mp i j).isValid hyps extDefs b.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hi.1, hj.1⟩, ?_⟩
    rw [hj.2, hi.2]; exact decide_eq_true rfl
  have hform : (EFStep.mp i j).formula extDefs b.lines = ψ := by
    simp only [EFStep.formula, hj.2]
  { b := b.push (.mp i j) hval
    idx := b.lines.length
    has := hform ▸ b.hasLine_push_self (.mp i j) hval
    len_le := by rw [b.push_lines_length]
    mono := fun _ _ h => b.hasLine_push_old _ hval h }

/-- Pushes a hypothesis `φ ∈ hyps` (`1` step). -/
def bHyp {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula n) (hmem : φ ∈ hyps) :
    BRes b (liftFormula m φ) 1 :=
  have hval : (EFStep.hyp φ).isValid hyps extDefs b.lines = true := decide_eq_true hmem
  { b := b.push (.hyp φ) hval
    idx := b.lines.length
    has := b.hasLine_push_self (.hyp φ) hval
    len_le := by rw [b.push_lines_length]
    mono := fun _ _ h => b.hasLine_push_old _ hval h }

/-- Pushes `extFwd i : var (n + i) → extDefs[i]` (`1` step). -/
def bExtFwd {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (i : Nat) (hi : i < m) (hilen : i < extDefs.length) :
    BRes b ((FregeFormula.var ⟨n + i, by omega⟩).imp (extDefs.getD i .falsum)) 1 :=
  have hval : (EFStep.extFwd i).isValid hyps extDefs b.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hilen⟩
  have hform : (EFStep.extFwd i).formula extDefs b.lines =
      (FregeFormula.var ⟨n + i, by omega⟩).imp (extDefs.getD i .falsum) := by
    simp only [EFStep.formula, hi, ↓reduceDIte]
  { b := b.push (.extFwd i) hval
    idx := b.lines.length
    has := hform ▸ b.hasLine_push_self (.extFwd i) hval
    len_le := by rw [b.push_lines_length]
    mono := fun _ _ h => b.hasLine_push_old _ hval h }

/-- Pushes `extBwd i : extDefs[i] → var (n + i)` (`1` step). -/
def bExtBwd {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (i : Nat) (hi : i < m) (hilen : i < extDefs.length) :
    BRes b ((extDefs.getD i .falsum).imp (.var ⟨n + i, by omega⟩)) 1 :=
  have hval : (EFStep.extBwd i).isValid hyps extDefs b.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hi, hilen⟩
  have hform : (EFStep.extBwd i).formula extDefs b.lines =
      (extDefs.getD i .falsum).imp (.var ⟨n + i, by omega⟩) := by
    simp only [EFStep.formula, hi, ↓reduceDIte]
  { b := b.push (.extBwd i) hval
    idx := b.lines.length
    has := hform ▸ b.hasLine_push_self (.extBwd i) hval
    len_le := by rw [b.push_lines_length]
    mono := fun _ _ h => b.hasLine_push_old _ hval h }

/-- Derives `φ → φ` (`5` steps). -/
def bId {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : BRes b (.imp φ φ) 5 :=
  let r1 := bAxS b φ (.imp φ φ) φ
  let r2 := bAxK r1.b φ (.imp φ φ)
  let r3 := bMP r2.b r2.has (r2.mono _ _ r1.has)
  let r4 := bAxK r3.b φ φ
  let r5 := bMP r4.b r4.has (r4.mono _ _ r3.has)
  r1.chain (r2.chain (r3.chain (r4.chain r5)))

/-- Derives `fregeTop = ⊥ → ⊥` (`5` steps). -/
def bTop {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) : BRes b fregeTop 5 :=
  bId b .falsum

/-- Derives `ψ → φ` from `φ` (`2` steps). -/
def bWeakenImp {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ : FregeFormula (n + m)}
    (hi : b.HasLine i φ) (ψ : FregeFormula (n + m)) : BRes b (.imp ψ φ) 2 :=
  let r1 := bAxK b φ ψ
  let r2 := bMP r1.b (r1.mono _ _ hi) r1.has
  r1.chain r2

/-- Derives `φ → χ` from `φ → ψ` and `φ → ψ → χ` (`3` steps). -/
def bImpMP {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i j : Nat} {φ ψ χ : FregeFormula (n + m)}
    (hi : b.HasLine i (.imp φ ψ)) (hj : b.HasLine j (.imp φ (.imp ψ χ))) : BRes b (.imp φ χ) 3 :=
  let r1 := bAxS b φ ψ χ
  let r2 := bMP r1.b (r1.mono _ _ hj) r1.has
  let r3 := bMP r2.b (r2.mono _ _ (r1.mono _ _ hi)) r2.has
  r1.chain (r2.chain r3)

/-- Derives `φ → χ` from `φ → ψ` and `ψ → χ` (`5` steps). -/
def bSyll {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i j : Nat} {φ ψ χ : FregeFormula (n + m)}
    (hi : b.HasLine i (.imp φ ψ)) (hj : b.HasLine j (.imp ψ χ)) : BRes b (.imp φ χ) 5 :=
  let r1 := bWeakenImp b hj φ
  let r2 := bImpMP r1.b (r1.mono _ _ hi) r1.has
  r1.chain r2

/-- Derives `⊥ → φ` (`7` steps). -/
def bExFalso {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : BRes b (.imp .falsum φ) 7 :=
  let r1 := bAxK b .falsum φ.neg
  let r2 := bAxDN r1.b φ
  let r3 := bSyll r2.b (r2.mono _ _ r1.has) r2.has
  r1.chain (r2.chain r3)

/-- Derives `φ → ψ` from `¬φ` (`7` steps). -/
def bNotToImp {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ : FregeFormula (n + m)}
    (hi : b.HasLine i φ.neg) (ψ : FregeFormula (n + m)) : BRes b (.imp φ ψ) 12 :=
  let r1 := bExFalso b ψ
  let r2 := bSyll r1.b (r1.mono _ _ hi) r1.has
  r1.chain r2

/-- Derives `φ` from `¬¬φ` (`2` steps). -/
def bDN {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ : FregeFormula (n + m)}
    (hi : b.HasLine i φ.neg.neg) : BRes b φ 2 :=
  let r1 := bAxDN b φ
  let r2 := bMP r1.b (r1.mono _ _ hi) r1.has
  r1.chain r2

/-- Derives `ψ → φ → χ` from `φ → ψ → χ` (`13` steps). -/
def bSwapImp {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ ψ χ : FregeFormula (n + m)}
    (hi : b.HasLine i (.imp φ (.imp ψ χ))) : BRes b (.imp ψ (.imp φ χ)) 13 :=
  -- `axS φ ψ χ` + `hi` gives `(φ → ψ) → (φ → χ)`; compose with `axK ψ φ : ψ → (φ → ψ)`.
  let r1 := bAxS b φ ψ χ
  let r2 := bMP r1.b (r1.mono _ _ hi) r1.has
  let r3 := bAxK r2.b ψ φ
  let r4 := bSyll r3.b r3.has (r3.mono _ _ r2.has)
  (r1.chain (r2.chain (r3.chain r4))).widen (by decide)

/-- Derives `φ → ¬¬φ` (`19` steps). -/
def bDNI {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : BRes b (.imp φ φ.neg.neg) 19 :=
  let r1 := bId b φ.neg
  let r2 := bSwapImp r1.b r1.has
  (r1.chain r2).widen (by decide)

/-- Derives `¬ψ → ¬φ` from `φ → ψ` (`21` steps). -/
def bContrapos {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i (.imp φ ψ)) : BRes b (.imp ψ.neg φ.neg) 21 :=
  let r1 := bAxS b φ ψ .falsum
  let r2 := bSwapImp r1.b r1.has
  let r3 := bMP r2.b (r2.mono _ _ (r1.mono _ _ hi)) r2.has
  let r4 := bAxK r3.b ψ.neg φ
  let r5 := bSyll r4.b r4.has (r4.mono _ _ r3.has)
  (r1.chain (r2.chain (r3.chain (r4.chain r5)))).widen (by decide)

/-- Derives `¬φ` from `¬(φ ∨ ψ)` (`55` steps). -/
def bNotOrL {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i (fregeOr φ ψ).neg) : BRes b φ.neg 60 :=
  let r1 := bDNI b φ
  let rEF := bExFalso r1.b ψ
  let r3 := bWeakenImp rEF.b rEF.has φ.neg
  let r4 := bAxS r3.b φ.neg .falsum ψ
  let r5 := bMP r4.b (r4.mono _ _ r3.has) r4.has
  let r6 := bSyll r5.b (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (rEF.mono _ _ r1.has)))) r5.has
  let r7 := bContrapos r6.b r6.has
  let r8 := bMP r7.b (r7.mono _ _ (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (rEF.mono _ _ (r1.mono _ _ hi))))))) r7.has
  (r1.chain (rEF.chain (r3.chain (r4.chain (r5.chain (r6.chain (r7.chain r8))))))).widen (by decide)

/-- Derives `¬ψ` from `¬(φ ∨ ψ)` (`25` steps). -/
def bNotOrR {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i (fregeOr φ ψ).neg) : BRes b ψ.neg 25 :=
  let r1 := bAxK b ψ φ.neg
  let r2 := bContrapos r1.b r1.has
  let r3 := bMP r2.b (r2.mono _ _ (r1.mono _ _ hi)) r2.has
  (r1.chain (r2.chain r3)).widen (by decide)

/-- Derives `φ` from `¬(⊤ ∧ ¬φ)` (`12` steps). -/
def bNotAndTop {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ : FregeFormula (n + m)}
    (hi : b.HasLine i (fregeAnd fregeTop φ.neg).neg) : BRes b φ 12 :=
  let r1 := bDN b hi
  let r2 := bTop r1.b
  let r3 := bMP r2.b r2.has (r2.mono _ _ r1.has)
  let r4 := bDN r3.b r3.has
  (r1.chain (r2.chain (r3.chain r4))).widen (by decide)

/-- Derives `φ` from `φ ∧ ψ` (`75` steps). -/
def bAndElimL {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i (fregeAnd φ ψ)) : BRes b φ 75 :=
  let r1 := bDNI b φ
  let rEF := bExFalso r1.b ψ.neg
  let r2 := bWeakenImp rEF.b rEF.has φ.neg
  let r3 := bAxS r2.b φ.neg .falsum ψ.neg
  let r4 := bMP r3.b (r3.mono _ _ r2.has) r3.has
  let r5 := bSyll r4.b (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (rEF.mono _ _ r1.has)))) r4.has
  let r6 := bSwapImp r5.b r5.has
  let r7 := bContrapos r6.b r6.has
  let r8 := bMP r7.b (r7.mono _ _ (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (rEF.mono _ _ (r1.mono _ _ hi)))))))) r7.has
  let r9 := bDN r8.b r8.has
  (r1.chain (rEF.chain (r2.chain (r3.chain (r4.chain (r5.chain (r6.chain (r7.chain (r8.chain r9))))))))).widen (by decide)

/-- Derives `ψ` from `φ ∧ ψ` (`26` steps). -/
def bAndElimR {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i (fregeAnd φ ψ)) : BRes b ψ 26 :=
  let r1 := bAxK b ψ.neg φ
  let r2 := bContrapos r1.b r1.has
  let r3 := bMP r2.b (r2.mono _ _ (r1.mono _ _ hi)) r2.has
  let r4 := bDN r3.b r3.has
  (r1.chain (r2.chain (r3.chain r4))).widen (by decide)

/-- Derives `φ ∧ ψ` from `φ` and `ψ` (`46` steps). -/
def bAndIntro {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i j : Nat} {φ ψ : FregeFormula (n + m)}
    (hi : b.HasLine i φ) (hj : b.HasLine j ψ) : BRes b (fregeAnd φ ψ) 46 :=
  let r1 := bId b (.imp φ ψ.neg)
  let r2 := bSwapImp r1.b r1.has
  let r3 := bMP r2.b (r2.mono _ _ (r1.mono _ _ hi)) r2.has
  let r4 := bDNI r3.b ψ
  let r5 := bMP r4.b (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hj)))) r4.has
  let r6 := bSyll r5.b (r5.mono _ _ (r4.mono _ _ r3.has)) r5.has
  (r1.chain (r2.chain (r3.chain (r4.chain (r5.chain r6))))).widen (by decide)

/-- Derives `φ ∨ ψ` from `φ` (`35` steps). -/
def bOrIntroL {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i : Nat} {φ : FregeFormula (n + m)}
    (hi : b.HasLine i φ) (ψ : FregeFormula (n + m)) : BRes b (fregeOr φ ψ) 35 :=
  let r1 := bDNI b φ
  let r2 := bMP r1.b (r1.mono _ _ hi) r1.has
  let r3 := bExFalso r2.b ψ
  let r4 := bSyll r3.b (r3.mono _ _ r2.has) r3.has
  (r1.chain (r2.chain (r3.chain r4))).widen (by decide)

/-- Derives `φ ∨ ψ` from `ψ` (`2` steps). -/
def bOrIntroR {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) {i : Nat} {ψ : FregeFormula (n + m)}
    (hi : b.HasLine i ψ) : BRes b (fregeOr φ ψ) 2 :=
  bWeakenImp b hi φ.neg

/-- Derives `χ` from `φ ∨ ψ`, `φ → χ`, and `ψ → χ` (`42` steps). -/
def bOrElim {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {iOr iA iB : Nat} {φ ψ χ : FregeFormula (n + m)}
    (hOr : b.HasLine iOr (fregeOr φ ψ)) (hA : b.HasLine iA (.imp φ χ)) (hB : b.HasLine iB (.imp ψ χ)) :
    BRes b χ 42 :=
  let r1 := bContrapos b hA
  let r2 := bSyll r1.b r1.has (r1.mono _ _ hOr)
  let r3 := bSyll r2.b r2.has (r2.mono _ _ (r1.mono _ _ hB))
  let r4 := bId r3.b χ.neg
  let r5 := bImpMP r4.b (r4.mono _ _ r3.has) r4.has
  let r6 := bDN r5.b r5.has
  (r1.chain (r2.chain (r3.chain (r4.chain (r5.chain r6))))).widen (by decide)

/-- Derives `ψ` from `φ → ψ` and `¬φ → ψ` (`47` steps). -/
def bCaseSplit {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) {i1 i2 : Nat} {φ ψ : FregeFormula (n + m)}
    (h1 : b.HasLine i1 (.imp φ ψ)) (h2 : b.HasLine i2 (.imp φ.neg ψ)) : BRes b ψ 47 :=
  let r1 := bId b φ.neg
  let r2 := bOrElim r1.b r1.has (r1.mono _ _ h1) (r1.mono _ _ h2)
  (r1.chain r2).widen (by decide)

/-- Zero-gate all-true multi-output circuit (`bwd` selector for `efTFNPProofOfGoalNegDeriv`). -/
def constTrueMultiCircuit (n k : Nat) : MultiCircuit n k where
  gates := []
  outputs := List.replicate k (.const true)
  outputs_len := List.length_replicate

/-- Well-formedness of `constTrueMultiCircuit`. -/
theorem constTrueMultiCircuit_wf (n k : Nat) : (constTrueMultiCircuit n k).WellFormed := by
  refine ⟨fun w hw => ?_, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  obtain rfl := List.eq_of_mem_replicate hw
  rfl

/-- Size of `constTrueMultiCircuit` equals its output arity `k`. -/
theorem constTrueMultiCircuit_size (n k : Nat) : (constTrueMultiCircuit n k).size = k := by
  simp [constTrueMultiCircuit, MultiCircuit.size]

/-- Extracts `liftFormula m (liftClause (R.outLen instSize) M cnf[i])` for every `i < cnf.length`
from the single hypothesis `(efTFNPGoalDisj cnf fwd (constTrueMultiCircuit _ cnf.length)).neg`
in linear `≤ 85 * cnf.length` `EFBuilder` steps. -/
def extractAllClauses {n instSize m : Nat} {R : CircuitTFNP}
    (cnf : CNF n) (fwd : MultiCircuit n instSize)
    {hyps : List (FregeFormula ((n + R.outLen instSize) + (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length))}
    {extDefs : List (FregeFormula (((n + R.outLen instSize) + (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length) + m))}
    (b : EFBuilder hyps extDefs)
    {iGoalNeg : Nat}
    (hGoalNeg : b.HasLine iGoalNeg
      (liftFormula m (efTFNPGoalDisj (R := R) cnf fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).neg)) :
    Σ' (b' : EFBuilder hyps extDefs) (idxs : List Nat),
      idxs.length = cnf.length ∧
      b'.lines.length ≤ b.lines.length + 100 * cnf.length ∧
      (∀ k χ, b.HasLine k χ → b'.HasLine k χ) ∧
      (∀ (i : Fin cnf.length),
        b'.HasLine (idxs.getD i.val 0)
          (liftFormula m (liftClause (R.outLen instSize)
            (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length
            cnf[i.val]))) := by
  let bwd := constTrueMultiCircuit (n + R.outLen instSize) cnf.length
  let C := efTFNPCombined R instSize fwd bwd
  let M := C.gates.length
  let N := (n + R.outLen instSize) + M
  have hOutTrue : ∀ i : Fin cnf.length,
      wireToFrege M (C.outputs.getD (1 + i.val) (.const false)) = fregeTop := by
    intro i
    have hC : C.outputs = (composeSplitCircuit fwd (R.verifier instSize)).output ::
        (List.replicate cnf.length (.const true)).map (shiftGateWire (composeSplitCircuit fwd (R.verifier instSize)).gates.length) := rfl
    rw [hC, List.getD_eq_getElem?_getD, Nat.add_comm 1 i.val, List.getElem?_cons_succ,
      List.getElem?_map, List.getElem?_replicate]
    simp only [i.isLt, ↓reduceIte, Option.map_some, Option.getD_some, shiftGateWire, wireToFrege]
  let disjOf : List (Fin cnf.length) → FregeFormula (N + m) := fun ls =>
    liftFormula m (fregeDisj (ls.map (fun i : Fin cnf.length =>
      fregeAnd (wireToFrege M (C.outputs.getD (1 + i.val) (.const false)))
        (liftClause (R.outLen instSize) M cnf[i.val]).neg)))
  have hLoop : ∀ (ls : List (Fin cnf.length)) (b0 : EFBuilder hyps extDefs) (idxNeg : Nat),
      b0.HasLine idxNeg (disjOf ls).neg →
      Σ' (b1 : EFBuilder hyps extDefs) (idxs : List Nat),
        idxs.length = ls.length ∧
        b1.lines.length ≤ b0.lines.length + 100 * ls.length ∧
        (∀ k χ, b0.HasLine k χ → b1.HasLine k χ) ∧
        (∀ (p : Nat) (hp : p < ls.length),
          b1.HasLine (idxs.getD p 0) (liftFormula m (liftClause (R.outLen instSize) M cnf[ls[p].val]))) := by
    intro ls
    induction ls with
    | nil =>
        intro b0 _ _
        exact ⟨b0, [], rfl, by omega, fun _ _ h => h, fun _ hp => False.elim (Nat.not_lt_zero _ hp)⟩
    | cons i rest ih =>
        intro b0 idxNeg hNeg
        let φHead : FregeFormula (N + m) :=
          liftFormula m (fregeAnd (wireToFrege M (C.outputs.getD (1 + i.val) (.const false)))
            (liftClause (R.outLen instSize) M cnf[i.val]).neg)
        let φTail : FregeFormula (N + m) := disjOf rest
        have hEqNeg : (disjOf (i :: rest)).neg = (fregeOr φHead φTail).neg := rfl
        have hNeg' : b0.HasLine idxNeg (fregeOr φHead φTail).neg := hEqNeg ▸ hNeg
        let r1 := bNotOrL b0 hNeg'
        let φC : FregeFormula (N + m) := liftFormula m (liftClause (R.outLen instSize) M cnf[i.val])
        have hHeadEq : φHead.neg = (fregeAnd fregeTop φC.neg).neg := by
          dsimp only [φHead, φC]; rw [hOutTrue i]; rfl
        have hR1' : r1.b.HasLine r1.idx (fregeAnd fregeTop φC.neg).neg := by
          rw [← hHeadEq]; exact r1.has
        let r2 := bNotAndTop r1.b hR1'
        let r3 := bNotOrR r2.b (r2.mono _ _ (r1.mono _ _ hNeg'))
        let rTail := ih r3.b r3.idx r3.has
        refine ⟨rTail.1, r2.idx :: rTail.2.1, by simp [rTail.2.2.1], ?_, ?_, ?_⟩
        · have h1 := r1.len_le; have h2 := r2.len_le; have h3 := r3.len_le; have hr := rTail.2.2.2.1
          simp only [List.length_cons, Nat.mul_succ]; omega
        · intro k χ hk
          exact rTail.2.2.2.2.1 _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ hk)))
        · intro p hp
          cases p with
          | zero => exact rTail.2.2.2.2.1 _ _ (r3.mono _ _ r2.has)
          | succ p' => exact rTail.2.2.2.2.2 p' (Nat.lt_of_succ_lt_succ hp)
  have hMain := hLoop (List.finRange cnf.length) b iGoalNeg hGoalNeg
  refine ⟨hMain.1, hMain.2.1, ?_, ?_, hMain.2.2.2.2.1, ?_⟩
  · rw [hMain.2.2.1, List.length_finRange]
  · simpa only [List.length_finRange] using hMain.2.2.2.1
  · intro i
    let fr := List.finRange cnf.length
    have hilt : i.val < fr.length := by rw [List.length_finRange]; exact i.isLt
    have h := hMain.2.2.2.2.2 i.val hilt
    have hget : fr[i.val] = i := List.getElem_finRange hilt
    simpa only [fr, hget] using h

/-- Wraps any `EFDeriv (goalDisj.neg :: hypsBase) .falsum` (using `constTrueMultiCircuit` as `bwd`)
into an `EFTFNPProof R cnf` of size `≤ fwd.size + cnf.length + 5 * d.size + 4`. -/
def efTFNPProofOfGoalNegDeriv {n instSize : Nat} {R : CircuitTFNP} {cnf : CNF n}
    (fwd : MultiCircuit n instSize) (hfwd : fwd.WellFormed)
    (d : EFDeriv
      ((efTFNPGoalDisj (R := R) cnf fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).neg ::
        (gateEquivHyps (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates ++
          [wireToFrege (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length
            ((efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).outputs.getD 0 (.const false))]))
      .falsum) :
    EFTFNPProof R cnf where
  instSize := instSize
  fwd := fwd
  fwd_wf := hfwd
  bwd := constTrueMultiCircuit (n + R.outLen instSize) cnf.length
  bwd_wf := constTrueMultiCircuit_wf _ _
  soundDeriv :=
    let bwd := constTrueMultiCircuit (n + R.outLen instSize) cnf.length
    let C := efTFNPCombined R instSize fwd bwd
    let hypsBase := gateEquivHyps C.gates ++ [wireToFrege C.gates.length (C.outputs.getD 0 (.const false))]
    let goal := efTFNPGoalDisj (R := R) cnf fwd bwd
    efDeriv_mp (ef_deduction d) (efDeriv_axDN hypsBase goal)

/-- Upper bound on the proof size produced by `efTFNPProofOfGoalNegDeriv`. -/
theorem efTFNPProofOfGoalNegDeriv_size_le {n instSize : Nat} {R : CircuitTFNP} {cnf : CNF n}
    (fwd : MultiCircuit n instSize) (hfwd : fwd.WellFormed)
    (d : EFDeriv
      ((efTFNPGoalDisj (R := R) cnf fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).neg ::
        (gateEquivHyps (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates ++
          [wireToFrege (efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).gates.length
            ((efTFNPCombined R instSize fwd (constTrueMultiCircuit (n + R.outLen instSize) cnf.length)).outputs.getD 0 (.const false))]))
      .falsum) :
    (efTFNPProofOfGoalNegDeriv fwd hfwd d).size ≤ fwd.size + cnf.length + 5 * d.size + 4 := by
  let bwd := constTrueMultiCircuit (n + R.outLen instSize) cnf.length
  let C := efTFNPCombined R instSize fwd bwd
  let hypsBase := gateEquivHyps C.gates ++ [wireToFrege C.gates.length (C.outputs.getD 0 (.const false))]
  let goal := efTFNPGoalDisj (R := R) cnf fwd bwd
  have hmp := efDeriv_mp_size (ef_deduction d) (efDeriv_axDN hypsBase goal)
  have hd := ef_deduction_size d
  have hbSz : bwd.size = cnf.length := constTrueMultiCircuit_size _ _
  change fwd.size + bwd.size + (efDeriv_mp (ef_deduction d) (efDeriv_axDN hypsBase goal)).size + 1 ≤ _
  rw [hbSz, hmp]
  dsimp only [EFDeriv.size, efDeriv_axDN] at hd ⊢
  simp only [List.length_singleton, Nat.zero_add]
  omega

/-! ## Section 2: Concrete Implication-DAG Canonical Pair `concreteEFTFNPCanonPair R`

We construct a concrete `BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair` directly from
`R : CircuitTFNP` with no uninstantiated oracle or `BinaryMachine` assumption:
- At every active slice `n ≥ 32`, `n` decodes a pair `(instSize, s)` (`s ≥ 1`, `8 * s * s ≤ n`).
- The first `8 * s * s` bits of the shared input `z : Assignment n` encode an `s`-gate acyclic
  implication circuit `C_A(x)` over `s` input variables `x_0, ..., x_{s-1}` via one-hot child masks.
- `verifierA n` checks that `wA : Assignment s` makes the output node of `C_A(x)` evaluate to `true`.
- `verifierB n` checks that `wB` encodes a valid acyclic implication-DAG Hilbert `⟨EF, R⟩`-refutation
  of `C_A(x)`, whose `fwd` block feeds `R.verifier instSize` and whose final line derives `⊥`. -/

/-! ### 2.1 Minimal Circuit-Builder Primitives (`CB`) -/

/-- Well-formed gate list accumulator over `N` input variables. -/
structure CB (N : Nat) where
  gates : List (InterpGate N)
  wf : GateListWF gates

/-- Empty circuit builder on `N` inputs. -/
def CB.empty (N : Nat) : CB N where
  gates := []
  wf := fun _ hi => False.elim (Nat.not_lt_zero _ hi)

/-- Appends a single valid gate to `cb` and returns the new builder and output wire. -/
def CB.push {N : Nat} (cb : CB N) (g : InterpGate N) (hg : g.valid cb.gates.length = true) :
    CB N × InterpWire N :=
  let wf' : GateListWF (cb.gates ++ [g]) := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < cb.gates.length
    · rw [List.getElem_append_left hlt]; exact cb.wf i hlt
    · have heq : i = cb.gates.length := by omega
      subst heq
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact hg
  (⟨cb.gates ++ [g], wf'⟩, .gate cb.gates.length)

/-- The wire returned by `CB.push` is valid for the updated gate list. -/
theorem CB.push_wire_valid {N : Nat} (cb : CB N) (g : InterpGate N)
    (hg : g.valid cb.gates.length = true) :
    (cb.push g hg).2.valid (cb.push g hg).1.gates.length = true := by
  dsimp only [CB.push, InterpWire.valid]
  rw [List.length_append, List.length_singleton]
  exact decide_eq_true (Nat.lt_succ_self _)

/-- `CB.push` appends exactly one gate to the circuit builder. -/
theorem CB.push_len {N : Nat} (cb : CB N) (g : InterpGate N)
    (hg : g.valid cb.gates.length = true) :
    (cb.push g hg).1.gates.length = cb.gates.length + 1 := by
  simp [CB.push]

/-- Appending a gate with `CB.push` preserves evaluation of all earlier wires. -/
theorem CB.eval_push_prefix {N : Nat} (cb : CB N) (g : InterpGate N)
    (hg : g.valid cb.gates.length = true) (a : Assignment N)
    (w : InterpWire N) (hw : w.valid cb.gates.length = true) :
    w.eval a (evalInterpGates a (cb.push g hg).1.gates []) =
      w.eval a (evalInterpGates a cb.gates []) := by
  dsimp only [CB.push]
  rw [evalInterpGates_append]
  have hlen : (evalInterpGates a cb.gates []).length = cb.gates.length := by
    rw [evalInterpGates_length]; simp
  exact interpWire_eval_append_left a _ _ (hlen ▸ hw)

/-- The newly pushed wire evaluates to the appended gate under `evalInterpGates`. -/
theorem CB.eval_push_self {N : Nat} (cb : CB N) (g : InterpGate N)
    (hg : g.valid cb.gates.length = true) (a : Assignment N) :
    (cb.push g hg).2.eval a (evalInterpGates a (cb.push g hg).1.gates []) =
      g.eval a (evalInterpGates a cb.gates []) := by
  dsimp only [CB.push, InterpWire.eval]
  rw [evalInterpGates_append]
  let vals := evalInterpGates a cb.gates []
  have hlen : vals.length = cb.gates.length := by dsimp only [vals]; rw [evalInterpGates_length]; simp
  change (vals ++ [g.eval a vals]).getD cb.gates.length false = g.eval a vals
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Result bundle returned by every `CB` combinator, tracking validity, prefix preservation, and
Boolean evaluation semantics. -/
structure CBRes (N : Nat) (cb0 : CB N) (sem : Assignment N → Bool) where
  cb : CB N
  wire : InterpWire N
  wire_valid : wire.valid cb.gates.length = true
  len_ge : cb0.gates.length ≤ cb.gates.length
  gates_prefix : ∀ (i : Nat) (hi : i < cb0.gates.length),
    cb.gates[i]'(Nat.lt_of_lt_of_le hi len_ge) = cb0.gates[i]
  prefix_eq : ∀ (a : Assignment N) (w : InterpWire N), w.valid cb0.gates.length = true →
    w.eval a (evalInterpGates a cb.gates []) = w.eval a (evalInterpGates a cb0.gates [])
  eval_eq : ∀ a, wire.eval a (evalInterpGates a cb.gates []) = sem a


/-- Base wires (`valid 0 = true`, i.e., constants and input literals) evaluate identically under any
gate valuation list. -/
theorem InterpWire.eval_valid_zero {N : Nat} {w : InterpWire N} (hw : w.valid 0 = true)
    (a : Assignment N) (vals : List Bool) :
    w.eval a vals = w.eval a [] := by
  rcases w with b | ⟨v, s⟩ | g
  · rfl
  · rfl
  · simp [InterpWire.valid] at hw

/-- Monotonicity: lifting a wire validity proof from `cb0` to any `CBRes` extending `cb0`. -/
theorem CBRes.valid_old {N : Nat} {cb0 : CB N} {sem : Assignment N → Bool}
    (r : CBRes N cb0 sem) {w : InterpWire N} (hw : w.valid cb0.gates.length = true) :
    w.valid r.cb.gates.length = true :=
  InterpWire.valid_mono r.len_ge hw

/-- Re-packages a two-step `CBRes` extension (`cb0 → r1.cb → r2.cb`) with semantic proof `heval`. -/
def CBRes.bind2 {N : Nat} {cb0 : CB N} {P Q R : Assignment N → Bool}
    (r1 : CBRes N cb0 P) (r2 : CBRes N r1.cb Q) (heval : ∀ a, Q a = R a) : CBRes N cb0 R where
  cb := r2.cb
  wire := r2.wire
  wire_valid := r2.wire_valid
  len_ge := Nat.le_trans r1.len_ge r2.len_ge
  gates_prefix i hi := (r2.gates_prefix i (Nat.lt_of_lt_of_le hi r1.len_ge)).trans (r1.gates_prefix i hi)
  prefix_eq a w hw := (r2.prefix_eq a w (r1.valid_old hw)).trans (r1.prefix_eq a w hw)
  eval_eq a := (r2.eval_eq a).trans (heval a)

/-- Re-packages a `CBRes` with a pointwisely equal semantic predicate. -/
def CBRes.castSem {N : Nat} {cb0 : CB N} {P Q : Assignment N → Bool}
    (r : CBRes N cb0 P) (heval : ∀ a, P a = Q a) : CBRes N cb0 Q where
  cb := r.cb; wire := r.wire; wire_valid := r.wire_valid; len_ge := r.len_ge
  gates_prefix := r.gates_prefix; prefix_eq := r.prefix_eq; eval_eq a := (r.eval_eq a).trans (heval a)

/-- Zero-gate `CBRes` returning a constant wire. -/
def cbConst {N : Nat} (cb0 : CB N) (b : Bool) : CBRes N cb0 (fun _ => b) where
  cb := cb0; wire := .const b; wire_valid := rfl; len_ge := Nat.le_refl _
  gates_prefix _ _ := rfl; prefix_eq _ _ _ := rfl; eval_eq _ := rfl

/-- `CB` combinator for `¬u`. -/
def cbNot {N : Nat} (cb0 : CB N) (u : InterpWire N) (hu : u.valid cb0.gates.length = true) :
    CBRes N cb0 (fun a => !(u.eval a (evalInterpGates a cb0.gates []))) :=
  let p := cb0.push (.not u) hu
  { cb := p.1, wire := p.2, wire_valid := cb0.push_wire_valid (.not u) hu,
    len_ge := by dsimp only [p]; rw [cb0.push_len (.not u) hu]; exact Nat.le_succ _,
    gates_prefix := fun _ hi => List.getElem_append_left hi,
    prefix_eq := fun a w hw => cb0.eval_push_prefix (.not u) hu a w hw,
    eval_eq := fun a => cb0.eval_push_self (.not u) hu a }

/-- `CB` combinator for `u && v`. -/
def cbAnd {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    CBRes N cb0 (fun a => u.eval a (evalInterpGates a cb0.gates []) &&
      v.eval a (evalInterpGates a cb0.gates [])) :=
  have hgv : (InterpGate.and u v).valid cb0.gates.length = true := by simp only [InterpGate.valid, hu, hv, Bool.and_self]
  let p := cb0.push (.and u v) hgv
  { cb := p.1, wire := p.2, wire_valid := cb0.push_wire_valid (.and u v) hgv,
    len_ge := by dsimp only [p]; rw [cb0.push_len]; exact Nat.le_succ _,
    gates_prefix := fun _ hi => List.getElem_append_left hi,
    prefix_eq := fun a w hw => cb0.eval_push_prefix (.and u v) hgv a w hw,
    eval_eq := fun a => cb0.eval_push_self (.and u v) hgv a }

/-- `CB` combinator for `u || v`. -/
def cbOr {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    CBRes N cb0 (fun a => u.eval a (evalInterpGates a cb0.gates []) ||
      v.eval a (evalInterpGates a cb0.gates [])) :=
  have hgv : (InterpGate.or u v).valid cb0.gates.length = true := by simp only [InterpGate.valid, hu, hv, Bool.and_self]
  let p := cb0.push (.or u v) hgv
  { cb := p.1, wire := p.2, wire_valid := cb0.push_wire_valid (.or u v) hgv,
    len_ge := by dsimp only [p]; rw [cb0.push_len]; exact Nat.le_succ _,
    gates_prefix := fun _ hi => List.getElem_append_left hi,
    prefix_eq := fun a w hw => cb0.eval_push_prefix (.or u v) hgv a w hw,
    eval_eq := fun a => cb0.eval_push_self (.or u v) hgv a }

/-- `CB` combinator for Boolean implication `(!u || v)` (`2` gates). -/
def cbImp {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    CBRes N cb0 (fun a => !(u.eval a (evalInterpGates a cb0.gates [])) ||
      v.eval a (evalInterpGates a cb0.gates [])) :=
  let r1 := cbNot cb0 u hu
  let r2 := cbOr r1.cb r1.wire v r1.wire_valid (r1.valid_old hv)
  r1.bind2 r2 (fun a => by rw [r1.eval_eq a, r1.prefix_eq a v hv])

/-- `CB` combinator for Boolean biconditional `u == v` (`5` gates). -/
def cbIff {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    CBRes N cb0 (fun a => u.eval a (evalInterpGates a cb0.gates []) ==
      v.eval a (evalInterpGates a cb0.gates [])) :=
  let r1 := cbImp cb0 u v hu hv
  let r2 := cbImp r1.cb v u (r1.valid_old hv) (r1.valid_old hu)
  let r3 := cbAnd r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
  r1.bind2 (r2.bind2 r3 (fun a => by
    rw [r2.prefix_eq a r1.wire r1.wire_valid, r1.eval_eq a, r2.eval_eq a, r1.prefix_eq a u hu, r1.prefix_eq a v hv]
    cases u.eval a (evalInterpGates a cb0.gates []) <;> cases v.eval a (evalInterpGates a cb0.gates []) <;> rfl))
    (fun _ => rfl)

/-- `cbNot` adds exactly one gate to the circuit builder. -/
theorem cbNot_len {N : Nat} (cb0 : CB N) (u : InterpWire N) (hu : u.valid cb0.gates.length = true) :
    (cbNot cb0 u hu).cb.gates.length = cb0.gates.length + 1 := cb0.push_len (.not u) hu

/-- `cbAnd` adds exactly one gate to the circuit builder. -/
theorem cbAnd_len {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    (cbAnd cb0 u v hu hv).cb.gates.length = cb0.gates.length + 1 :=
  cb0.push_len (.and u v) (by simp only [InterpGate.valid, hu, hv, Bool.and_self])

/-- `cbOr` adds exactly one gate to the circuit builder. -/
theorem cbOr_len {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    (cbOr cb0 u v hu hv).cb.gates.length = cb0.gates.length + 1 :=
  cb0.push_len (.or u v) (by simp only [InterpGate.valid, hu, hv, Bool.and_self])

/-- `cbImp` adds two gates (a negation and a disjunction) to the circuit builder. -/
theorem cbImp_len {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    (cbImp cb0 u v hu hv).cb.gates.length = cb0.gates.length + 2 := by
  dsimp only [cbImp, CBRes.bind2]; rw [cbOr_len, cbNot_len]

/-- `cbIff` adds five gates (`imp`, `imp`, `and`) to the circuit builder. -/
theorem cbIff_len {N : Nat} (cb0 : CB N) (u v : InterpWire N)
    (hu : u.valid cb0.gates.length = true) (hv : v.valid cb0.gates.length = true) :
    (cbIff cb0 u v hu hv).cb.gates.length = cb0.gates.length + 5 := by
  dsimp only [cbIff, CBRes.bind2]; rw [cbAnd_len, cbImp_len, cbImp_len]

/-- Sequential conjunction combinator composing two `CB` builders (`cbSeqAnd`). -/
def cbSeqAnd {N : Nat} {P Q : Assignment N → Bool}
    (f : (cb : CB N) → CBRes N cb P) (g : (cb : CB N) → CBRes N cb Q) (cb : CB N) :
    CBRes N cb (fun a => P a && Q a) :=
  let r1 := f cb
  let r2 := g r1.cb
  let r3 := cbAnd r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
  r1.bind2 (r2.bind2 r3 (fun a => by rw [r2.prefix_eq a r1.wire r1.wire_valid, r1.eval_eq a, r2.eval_eq a])) (fun _ => rfl)

/-- Gate-count addition law for sequential conjunction `cbSeqAnd`. -/
theorem cbSeqAnd_len {N : Nat} {P Q : Assignment N → Bool}
    (f : (cb : CB N) → CBRes N cb P) (g : (cb : CB N) → CBRes N cb Q) (cb : CB N) :
    (cbSeqAnd f g cb).cb.gates.length = (g (f cb).cb).cb.gates.length + 1 := by
  dsimp only [cbSeqAnd, CBRes.bind2]; rw [cbAnd_len]

/-- Sequential disjunction combinator composing two `CB` builders (`cbSeqOr`). -/
def cbSeqOr {N : Nat} {P Q : Assignment N → Bool}
    (f : (cb : CB N) → CBRes N cb P) (g : (cb : CB N) → CBRes N cb Q) (cb : CB N) :
    CBRes N cb (fun a => P a || Q a) :=
  let r1 := f cb
  let r2 := g r1.cb
  let r3 := cbOr r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
  r1.bind2 (r2.bind2 r3 (fun a => by rw [r2.prefix_eq a r1.wire r1.wire_valid, r1.eval_eq a, r2.eval_eq a])) (fun _ => rfl)

/-- Gate-count addition law for sequential disjunction `cbSeqOr`. -/
theorem cbSeqOr_len {N : Nat} {P Q : Assignment N → Bool}
    (f : (cb : CB N) → CBRes N cb P) (g : (cb : CB N) → CBRes N cb Q) (cb : CB N) :
    (cbSeqOr f g cb).cb.gates.length = (g (f cb).cb).cb.gates.length + 1 := by
  dsimp only [cbSeqOr, CBRes.bind2]; rw [cbOr_len]

/-- Higher-order `CB` conjunction fold over a list of sub-builders (`cbFoldAll`). -/
def cbFoldAll {N : Nat} {α : Type} (P : α → Assignment N → Bool)
    (step : (x : α) → (cb : CB N) → CBRes N cb (P x)) :
    (xs : List α) → (cb : CB N) → CBRes N cb (fun a => xs.all (fun x => P x a))
  | [], cb => cbConst cb true
  | x :: rest, cb => (cbSeqAnd (step x) (cbFoldAll P step rest) cb).castSem (fun _ => (List.all_cons ..).symm)

/-- Linear gate-count bound for `cbFoldAll` over a list with per-step cost `B`. -/
theorem cbFoldAll_len_le {N : Nat} {α : Type} (P : α → Assignment N → Bool)
    (step : (x : α) → (cb : CB N) → CBRes N cb (P x)) (B : Nat)
    (hB : ∀ x cb, (step x cb).cb.gates.length ≤ cb.gates.length + B) :
    ∀ (xs : List α) (cb : CB N), (cbFoldAll P step xs cb).cb.gates.length ≤ cb.gates.length + (B + 1) * xs.length
  | [], cb => by simp [cbFoldAll, cbConst]
  | x :: rest, cb => by
      dsimp only [cbFoldAll, CBRes.castSem]; rw [cbSeqAnd_len]
      have h2 := cbFoldAll_len_le P step B hB rest (step x cb).cb
      have h1 := hB x cb
      simp only [List.length_cons, Nat.mul_succ]; omega

/-- Higher-order `CB` disjunction fold over a list of sub-builders (`cbFoldAny`). -/
def cbFoldAny {N : Nat} {α : Type} (P : α → Assignment N → Bool)
    (step : (x : α) → (cb : CB N) → CBRes N cb (P x)) :
    (xs : List α) → (cb : CB N) → CBRes N cb (fun a => xs.any (fun x => P x a))
  | [], cb => cbConst cb false
  | x :: rest, cb => (cbSeqOr (step x) (cbFoldAny P step rest) cb).castSem (fun _ => (List.any_cons ..).symm)

/-- Linear gate-count bound for `cbFoldAny` over a list with per-step cost `B`. -/
theorem cbFoldAny_len_le {N : Nat} {α : Type} (P : α → Assignment N → Bool)
    (step : (x : α) → (cb : CB N) → CBRes N cb (P x)) (B : Nat)
    (hB : ∀ x cb, (step x cb).cb.gates.length ≤ cb.gates.length + B) :
    ∀ (xs : List α) (cb : CB N), (cbFoldAny P step xs cb).cb.gates.length ≤ cb.gates.length + (B + 1) * xs.length
  | [], cb => by simp [cbFoldAny, cbConst]
  | x :: rest, cb => by
      dsimp only [cbFoldAny, CBRes.castSem]; rw [cbSeqOr_len]
      have h2 := cbFoldAny_len_le P step B hB rest (step x cb).cb
      have h1 := hB x cb
      simp only [List.length_cons, Nat.mul_succ]; omega

/-- Zero-gate `CBRes` for a base wire (`valid 0 = true`). -/
def cbBaseWire {N : Nat} (w : InterpWire N) (hw : w.valid 0 = true) (cb : CB N) :
    CBRes N cb (fun a => w.eval a []) where
  cb := cb; wire := w; wire_valid := InterpWire.valid_mono (Nat.zero_le _) hw
  len_ge := Nat.le_refl _; gates_prefix _ _ := rfl; prefix_eq _ _ _ := rfl
  eval_eq a := InterpWire.eval_valid_zero hw a _

/-- Pointwise mask equality `⋀_{k < G} (p k == q k)` on base-wire arrays (`6 * G` gates). -/
def cbEqMask0 {N G : Nat} (p q : Fin G → InterpWire N)
    (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true) (cb : CB N) :
    CBRes N cb (fun a => (List.finRange G).all (fun k => (p k).eval a [] == (q k).eval a [])) :=
  cbFoldAll _ (fun k cb0 =>
    (cbIff cb0 (p k) (q k) (InterpWire.valid_mono (Nat.zero_le _) (hp k))
      (InterpWire.valid_mono (Nat.zero_le _) (hq k))).castSem (fun a => by
      rw [InterpWire.eval_valid_zero (hp k), InterpWire.eval_valid_zero (hq k)]))
    (List.finRange G) cb

/-- Linear gate-count bound (`6 * G`) for testing equality of two `G`-bit one-hot masks. -/
theorem cbEqMask0_len_le {N G : Nat} (p q : Fin G → InterpWire N)
    (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true) (cb : CB N) :
    (cbEqMask0 p q hp hq cb).cb.gates.length ≤ cb.gates.length + 6 * G := by
  dsimp only [cbEqMask0]
  have hf := cbFoldAll_len_le (fun k a => (p k).eval a [] == (q k).eval a [])
    (fun k cb0 => (cbIff cb0 (p k) (q k) (InterpWire.valid_mono (Nat.zero_le _) (hp k))
      (InterpWire.valid_mono (Nat.zero_le _) (hq k))).castSem (fun a => by
        rw [InterpWire.eval_valid_zero (hp k), InterpWire.eval_valid_zero (hq k)]))
    5 (fun k cb0 => by dsimp only [CBRes.castSem]; rw [cbIff_len]) (List.finRange G) cb
  rw [List.length_finRange] at hf; exact hf

/-- Disjunction `⋁_{k < G} m k` on a base-wire mask (`G` gates). -/
def cbAny0 {N G : Nat} (m : Fin G → InterpWire N) (hm : ∀ k, (m k).valid 0 = true) (cb : CB N) :
    CBRes N cb (fun a => (List.finRange G).any (fun k => (m k).eval a [])) :=
  cbFoldAny _ (fun k => cbBaseWire (m k) (hm k)) (List.finRange G) cb

/-- Linear gate-count bound (`G`) for testing whether a `G`-bit mask has any set bit. -/
theorem cbAny0_len_le {N G : Nat} (m : Fin G → InterpWire N) (hm : ∀ k, (m k).valid 0 = true) (cb : CB N) :
    (cbAny0 m hm cb).cb.gates.length ≤ cb.gates.length + G := by
  dsimp only [cbAny0]
  have hf := cbFoldAny_len_le (fun k a => (m k).eval a []) (fun k => cbBaseWire (m k) (hm k))
    0 (fun _ cb0 => by dsimp only [cbBaseWire]; omega) (List.finRange G) cb
  rw [List.length_finRange, Nat.zero_add, Nat.one_mul] at hf; exact hf

/-! ### 2.2 Slice Parameter Codec (`cantorPair` / `sliceParams`) -/

/-- Cantor pairing function `ℕ × ℕ → ℕ` packing `(instSize, s0)` into a single slice length `n`. -/
def cantorPair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + a

/-- Every triangular numerator `t * (t + 1)` is even. -/
theorem cantorPair_sum_even (t : Nat) : 2 * (t * (t + 1) / 2) = t * (t + 1) := by
  induction t with
  | zero => rfl
  | succ k ih =>
      have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
      rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.mul_add, ih]

/-- Bounded left-inverse search for `cantorPair`. -/
def cantorUnpairGo (p : Nat) : Nat → Nat → Nat × Nat
  | 0, rem => (rem, 0)
  | fuel + 1, rem =>
      let d := p - fuel
      if rem < d + 1 then (rem, d - rem) else cantorUnpairGo p fuel (rem - (d + 1))

/-- Exact left-inverse of `cantorPair`. -/
def cantorUnpair (p : Nat) : Nat × Nat := cantorUnpairGo p (p + 1) p

/-- Specification of the bounded linear-search helper `cantorUnpair.go`. -/
theorem cantorUnpair_go_spec (p : Nat) : ∀ (fuel d rem : Nat),
    d + fuel = p + 1 → rem + d * (d + 1) / 2 = p →
    cantorPair (cantorUnpairGo p fuel rem).1 (cantorUnpairGo p fuel rem).2 = p ∧
    (cantorUnpairGo p fuel rem).1 + (cantorUnpairGo p fuel rem).2 ≤ p := by
  intro fuel
  induction fuel with
  | zero =>
      intro d rem hdp hsum
      have hd : d = p + 1 := by omega
      subst hd; have hev := cantorPair_sum_even (p + 1)
      have hge : 2 * (p + 1) ≤ (p + 1) * (p + 1 + 1) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
      omega
  | succ k ih =>
      intro d rem hdp hsum
      have hd : p - k = d := by omega
      dsimp only [cantorUnpairGo]; rw [hd]; split_ifs with hlt
      · dsimp only [cantorPair]; rw [show rem + (d - rem) = d by omega]; exact ⟨by omega, by omega⟩
      · have hstep : (d + 1) * (d + 1 + 1) / 2 = d * (d + 1) / 2 + (d + 1) := by
          have h1 := cantorPair_sum_even d; have h2 := cantorPair_sum_even (d + 1)
          have h3 : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
          omega
        exact ih (d + 1) (rem - (d + 1)) (by omega) (by omega)

/-- `cantorPair` is injective on `ℕ × ℕ`. -/
theorem cantorPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := cantorPair_sum_even (a₁ + b₁); have h2 := cantorPair_sum_even (a₂ + b₂)
  have htri : ∀ t : Nat, t * (t + 1) + 2 * (t + 1) = (t + 1) * (t + 2) := fun t => by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  have hsumEq : a₁ + b₁ = a₂ + b₂ := by
    rcases Nat.lt_trichotomy (a₁ + b₁) (a₂ + b₂) with hlt | heq | hgt
    · exfalso; have hlt' : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      have hstep : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) := Nat.mul_le_mul hlt' (by omega)
      have ht := htri (a₁ + b₁); dsimp only [cantorPair] at h; omega
    · exact heq
    · exfalso; have hgt' : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      have hstep : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) := Nat.mul_le_mul hgt' (by omega)
      have ht := htri (a₂ + b₂); dsimp only [cantorPair] at h; omega
  dsimp only [cantorPair] at h; rw [hsumEq] at h; omega

/-- Left-inverse identity `cantorUnpair (cantorPair a b) = (a, b)`. -/
theorem cantorUnpair_cantorPair (a b : Nat) : cantorUnpair (cantorPair a b) = (a, b) := by
  have h := (cantorUnpair_go_spec (cantorPair a b) (cantorPair a b + 1) 0 (cantorPair a b) (by omega) (by simp)).1
  exact Prod.ext (cantorPair_inj h).1 (cantorPair_inj h).2

/-- Canonical slice bit-length packing `(instSize, s0)` with room for `8 * (s0 + 1)^2` circuit bits. -/
def encodeSliceLen (instSize s0 : Nat) : Nat := 32 * (cantorPair instSize s0 + 1)

/-- Decodes `(instSize, s)` from slice length `n` (`(0, 0)` on inactive slices `n < 32`). -/
def sliceParams (n : Nat) : Nat × Nat :=
  if n < 32 then (0, 0) else let q := cantorUnpair (n / 32 - 1); (q.1, q.2 + 1)

/-- Decoding `encodeSliceLen instSize s0` recovers `(instSize, s0 + 1)`. -/
theorem sliceParams_encodeSliceLen (instSize s0 : Nat) :
    sliceParams (encodeSliceLen instSize s0) = (instSize, s0 + 1) := by
  dsimp only [sliceParams, encodeSliceLen]
  simp only [show ¬ (32 * (cantorPair instSize s0 + 1) < 32) by omega, ↓reduceIte]
  rw [Nat.mul_div_right _ (by decide : 0 < 32), Nat.add_sub_cancel, cantorUnpair_cantorPair]

/-- Inactive slice lengths `n < 32` decode to `(0, 0)`. -/
theorem sliceParams_lt {n : Nat} (hn : n < 32) : sliceParams n = (0, 0) := by simp [sliceParams, hn]
/-- Active slice lengths `n ≥ 32` decode to a positive circuit-size parameter `s > 0`. -/
theorem sliceParams_pos {n : Nat} (hn : ¬ n < 32) : 0 < (sliceParams n).2 := by
  dsimp only [sliceParams]; simp only [hn, ↓reduceIte]; exact Nat.succ_pos _

/-- Slice parameters `(instSize, s)` satisfy `instSize ≤ n`, `s ≤ n`, and `8 * s^2 ≤ n`. -/
theorem sliceParams_bounds (n : Nat) :
    let (instSize, s) := sliceParams n
    instSize ≤ n ∧ s ≤ n ∧ 8 * (s * s) ≤ n := by
  dsimp only [sliceParams]; split_ifs with hlt
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  · have hspec := cantorUnpair_go_spec (n / 32 - 1) (n / 32 - 1 + 1) 0 (n / 32 - 1) (by omega) (by simp)
    have hab : cantorPair (cantorUnpair (n / 32 - 1)).1 (cantorUnpair (n / 32 - 1)).2 = n / 32 - 1 := hspec.1
    have hsum : (cantorUnpair (n / 32 - 1)).1 + (cantorUnpair (n / 32 - 1)).2 ≤ n / 32 - 1 := hspec.2
    have htri : (cantorUnpair (n / 32 - 1)).2 * ((cantorUnpair (n / 32 - 1)).2 + 1) ≤ 2 * (n / 32 - 1) := by
      have h1 := cantorPair_sum_even ((cantorUnpair (n / 32 - 1)).1 + (cantorUnpair (n / 32 - 1)).2)
      have h2 := Nat.mul_le_mul (by omega : (cantorUnpair (n / 32 - 1)).2 ≤ (cantorUnpair (n / 32 - 1)).1 + (cantorUnpair (n / 32 - 1)).2)
        (by omega : (cantorUnpair (n / 32 - 1)).2 + 1 ≤ (cantorUnpair (n / 32 - 1)).1 + (cantorUnpair (n / 32 - 1)).2 + 1)
      dsimp only [cantorPair] at hab; omega
    have hsq : ∀ b : Nat, 8 * ((b + 1) * (b + 1)) ≤ 16 * (b * (b + 1)) + 32 := fun b => by
      have hL : 8 * ((b + 1) * (b + 1)) = 8 * (b * b) + 16 * b + 8 := by
        rw [Nat.mul_add (b + 1) b 1, Nat.add_mul b 1 b, Nat.one_mul, Nat.mul_one, Nat.mul_add, Nat.mul_add]; omega
      have hR : 16 * (b * (b + 1)) = 16 * (b * b) + 16 * b := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
      omega
    have hsqb := hsq (cantorUnpair (n / 32 - 1)).2; dsimp only; exact ⟨by omega, by omega, by omega⟩

/-! ### 2.3 Compact Implication-Circuit / Implication-DAG Canonical Pair (`concreteEFTFNPCanonPair R`) -/

/-- Uniform step/node budget multiplier (`256`) for the implication-DAG proof block. -/
def dagBudgetConst : Nat := 256

/-- Structural classification of every node `g < totalNodes R instSize s`. -/
inductive NodeKind where
  | leaf | fixed (l r : Nat) | aGate (i : Nat) | wit (wIdx : Nat)
  deriving DecidableEq, Repr

/-- Whether a `NodeKind` denotes an implication node (every node except leaves `⊥`, `x_i`, `y_j`). -/
def NodeKind.isImp : NodeKind → Bool | .leaf => false | _ => true

namespace DagLayout

/-- DAG index `0`: the canonical constant-false node `⊥`. -/
def botNode : Nat := 0
/-- DAG index `1`: the canonical constant-true node `⊤`. -/
def topNode : Nat := 1
/-- DAG index `2 + i`: the `i`-th private `A`-witness input node (`i < s`). -/
def xNode (i : Nat) : Nat := 2 + i
/-- First DAG index (`2 + s`) of the `s` shared-input-controlled `A`-side implication gates. -/
def aGateBase (s : Nat) : Nat := 2 + s
/-- DAG index `2 + s + i`: the `i`-th `A`-side implication gate (`i < s`). -/
def aGateNode (s i : Nat) : Nat := 2 + s + i
/-- DAG index `1 + 2 * s`: the final output node of the `A`-side implication circuit. -/
def aOutNode (s : Nat) : Nat := 2 + 2 * s - 1
/-- First DAG index (`2 + 2 * s`) of the `B`-witness forward-reduction block. -/
def fwdBase (s : Nat) : Nat := 2 + 2 * s
/-- DAG index of the `k`-th `R`-instance output wire computed by the `fwd` block (`k < instSize`). -/
def uNode (instSize s k : Nat) : Nat := fwdBase s + 4 * s + instSize + k
/-- First DAG index of the `R`-witness input nodes `y_0, …, y_{W_R - 1}`. -/
def yBase (instSize s : Nat) : Nat := fwdBase s + (4 * s + 2 * instSize)
/-- DAG index of the `j`-th `R`-witness input bit (`j < R.outLen instSize`). -/
def yNode (instSize s j : Nat) : Nat := yBase instSize s + j
/-- First DAG index of the fixed negation nodes `u_k → ⊥` feeding `R.verifier`. -/
def uNegBase (R : CircuitTFNP) (instSize s : Nat) : Nat := yBase instSize s + R.outLen instSize
/-- DAG index of the fixed negation node for the `k`-th `R`-instance bit. -/
def uNegNode (R : CircuitTFNP) (instSize s k : Nat) : Nat := uNegBase R instSize s + k
/-- First DAG index of the fixed negation nodes `y_j → ⊥` feeding `R.verifier`. -/
def yNegBase (R : CircuitTFNP) (instSize s : Nat) : Nat := uNegBase R instSize s + instSize
/-- DAG index of the fixed negation node for the `j`-th `R`-witness bit. -/
def yNegNode (R : CircuitTFNP) (instSize s j : Nat) : Nat := yNegBase R instSize s + j
/-- First DAG index of the 3-node-per-gate implication gadgets encoding `R.verifier instSize`. -/
def rBase (R : CircuitTFNP) (instSize s : Nat) : Nat := yNegBase R instSize s + R.outLen instSize
/-- DAG index of the output node (`rBase + 3 * q + 2`) of the `q`-th gate of `R.verifier`. -/
def rGateOut (R : CircuitTFNP) (instSize s g : Nat) : Nat := rBase R instSize s + 3 * g + 2
/-- First DAG index of the `B`-witness proof-formula implication nodes. -/
def pfBase (R : CircuitTFNP) (instSize s : Nat) : Nat :=
  rBase R instSize s + 3 * (R.verifier instSize).gates.length
/-- Total number `G` of implication-DAG nodes in the canonical-pair layout. -/
def totalNodes (R : CircuitTFNP) (instSize s : Nat) : Nat :=
  pfBase R instSize s + dagBudgetConst * (s * s)

/-- Bit offset in `z` for child (`isR = false` left, `true` right) of gate `i < s` of `C_A`. -/
def zChildBit (s i k : Nat) (isR : Bool) : Nat :=
  i * (2 * (2 + 2 * s)) + (if isR then (2 + 2 * s) else 0) + k

/-- Every `A`-side child-mask bit index `zChildBit s i j isR` lies strictly below `n`. -/
theorem zChildBit_lt {s n i k : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (hi : i < s) (hk : k < 2 + 2 * s) (isR : Bool) : zChildBit s i k isR < n := by
  dsimp only [zChildBit]
  have h1 : (i + 1) * (2 * (2 + 2 * s)) ≤ s * (2 * (2 + 2 * s)) := Nat.mul_le_mul_right _ hi
  have h2 : s * (2 * (2 + 2 * s)) = 4 * s + 4 * (s * s) := by
    rw [show 2 * (2 + 2 * s) = 4 + 4 * s by omega, Nat.mul_add, Nat.mul_comm s 4,
      ← Nat.mul_assoc, Nat.mul_comm s 4, Nat.mul_assoc]
  have hle : s ≤ s * s := by cases s with | zero => omega | succ s' => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [Nat.add_mul, Nat.one_mul] at h1
  cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Fixed node index corresponding to a wire of `R.verifier instSize`. -/
def rWireNode (R : CircuitTFNP) (instSize s : Nat) : InterpWire (instSize + R.outLen instSize) → Nat
  | .const false => botNode
  | .const true => topNode
  | .lit v sign =>
      if v.val < instSize then if sign then uNode instSize s v.val else uNegNode R instSize s v.val
      else if sign then yNode instSize s (v.val - instSize) else yNegNode R instSize s (v.val - instSize)
  | .gate idx => rGateOut R instSize s idx

/-- DAG index corresponding to the output wire of `R.verifier instSize`. -/
def rNodeIdx (R : CircuitTFNP) (instSize s : Nat) : Nat := rWireNode R instSize s (R.verifier instSize).output

/-- Witness bit-length for `verifierB` at active slice `(instSize, s)`. -/
def witLenB (R : CircuitTFNP) (instSize s : Nat) : Nat :=
  let G := totalNodes R instSize s
  ((4 * s + 2 * instSize) + dagBudgetConst * (s * s)) * (2 * G) + (dagBudgetConst * (s * s)) * (9 * G)

/-- Bit offset in `wB` selecting child `j` (`isR = false` left, `true` right) of witness node `wIdx`. -/
def witChildBit (G idx k : Nat) (isR : Bool) : Nat := idx * (2 * G) + (if isR then G else 0) + k
/-- Bit offset in `wB` for node `g` in slot `sl < 9` of Hilbert proof step `t`. -/
def stepMaskBit (G gFwd gPf t slot k : Nat) : Nat := (gFwd + gPf) * (2 * G) + (t * 9 + slot) * G + k

/-- Every witness child-mask bit index lies strictly below `witLenB R instSize s`. -/
theorem witChildBit_lt (R : CircuitTFNP) (instSize s idx k : Nat) (isR : Bool)
    (hidx : idx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s)) (hk : k < totalNodes R instSize s) :
    witChildBit (totalNodes R instSize s) idx k isR < witLenB R instSize s := by
  dsimp only [witChildBit, witLenB]
  set G := totalNodes R instSize s; set W0 := (4 * s + 2 * instSize) + dagBudgetConst * (s * s)
  have hmul : (idx + 1) * (2 * G) ≤ W0 * (2 * G) := Nat.mul_le_mul_right (2 * G) hidx
  rw [Nat.add_mul, Nat.one_mul] at hmul
  cases isR <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Every Hilbert proof-step mask bit index lies strictly below `witLenB R instSize s`. -/
theorem stepMaskBit_lt (R : CircuitTFNP) (instSize s t slot k : Nat)
    (ht : t < dagBudgetConst * (s * s)) (hsl : slot < 9) (hk : k < totalNodes R instSize s) :
    stepMaskBit (totalNodes R instSize s) (4 * s + 2 * instSize) (dagBudgetConst * (s * s)) t slot k <
      witLenB R instSize s := by
  dsimp only [stepMaskBit, witLenB]
  set G := totalNodes R instSize s; set T := dagBudgetConst * (s * s)
  have h2 : t * 9 + 9 = (t + 1) * 9 := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (t + 1) * 9 ≤ T * 9 := Nat.mul_le_mul_right 9 ht
  have h4 : (t * 9 + slot + 1) * G ≤ (T * 9) * G := Nat.mul_le_mul_right G (by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h4; omega

/-- Structural classification of every node `g < totalNodes R instSize s`. -/
def nodeKind (R : CircuitTFNP) (instSize s g : Nat) : NodeKind :=
  if g = 0 then .leaf
  else if g = 1 then .fixed 0 0
  else if g < aGateBase s then .leaf
  else if g < fwdBase s then .aGate (g - aGateBase s)
  else if g < yBase instSize s then .wit (g - fwdBase s)
  else if g < uNegBase R instSize s then .leaf
  else if g < yNegBase R instSize s then .fixed (uNode instSize s (g - uNegBase R instSize s)) 0
  else if g < rBase R instSize s then .fixed (yNode instSize s (g - yNegBase R instSize s)) 0
  else if g < pfBase R instSize s then
    let gIdx := (g - rBase R instSize s) / 3; let sub := (g - rBase R instSize s) % 3
    let b := rBase R instSize s + 3 * gIdx
    match (R.verifier instSize).gates.getD gIdx (.not (.const false)) with
    | .not w => if sub = 0 then .fixed (rWireNode R instSize s w) 0 else if sub = 1 then .fixed 1 b else .fixed 1 (b + 1)
    | .and l r => if sub = 0 then .fixed (rWireNode R instSize s r) 0 else if sub = 1 then .fixed (rWireNode R instSize s l) b else .fixed (b + 1) 0
    | .or l r => if sub = 0 then .fixed (rWireNode R instSize s l) 0 else if sub = 1 then .fixed b (rWireNode R instSize s r) else .fixed 1 (b + 1)
  else .wit ((4 * s + 2 * instSize) + (g - pfBase R instSize s))

/-- Unified structural invariant for `nodeKind`: fixed children are `< g`, `aGate` indices `< s`,
and witness indices `< gFwd + gPf`. -/
theorem nodeKind_inv (R : CircuitTFNP) (instSize s g : Nat) (hg : g < totalNodes R instSize s) :
    (∀ l r, nodeKind R instSize s g = .fixed l r → l < g ∧ r < g) ∧
    (∀ i, nodeKind R instSize s g = .aGate i → i < s ∧ g = 2 + s + i) ∧
    (∀ wIdx, nodeKind R instSize s g = .wit wIdx → wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s)) := by
  have hwfR := R.verifier_wf instSize
  have hrWireLt : ∀ (idx : Nat) (w : InterpWire (instSize + R.outLen instSize)),
      w.valid idx = true → rWireNode R instSize s w < rBase R instSize s + 3 * idx := fun idx w hw => by
    rcases w with b | ⟨v, sg⟩ | gi
    · cases b <;> (dsimp only [rWireNode, botNode, topNode, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
    · dsimp only [rWireNode]; by_cases hv : v.val < instSize
      · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, uNode, uNegNode, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
      · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, yNode, yNegNode, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
    · have hgi : gi < idx := of_decide_eq_true hw; dsimp only [rWireNode, rGateOut]; omega
  dsimp only [nodeKind]
  by_cases h0 : g = 0
  · simp only [h0, ↓reduceIte]
    exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [h0, ↓reduceIte]
  by_cases h1 : g = 1
  · simp only [h1, ↓reduceIte]
    exact ⟨(fun l r h => by injection h; omega), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [h1, ↓reduceIte]
  by_cases h2 : g < aGateBase s
  · simp only [h2, ↓reduceIte]
    exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [h2, ↓reduceIte]
  by_cases h3 : g < fwdBase s
  · simp only [h3, ↓reduceIte]
    exact ⟨(fun _ _ h => by cases h), (fun i h => by injection h; dsimp only [aGateBase, fwdBase] at *; omega), (fun _ h => by cases h)⟩
  simp only [h3, ↓reduceIte]
  by_cases h4 : g < yBase instSize s
  · simp only [h4, ↓reduceIte]
    exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun w h => by injection h; dsimp only [yBase] at *; omega)⟩
  simp only [h4, ↓reduceIte]
  by_cases h5 : g < uNegBase R instSize s
  · simp only [h5, ↓reduceIte]
    exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [h5, ↓reduceIte]
  by_cases h6 : g < yNegBase R instSize s
  · simp only [h6, ↓reduceIte]
    exact ⟨(fun l r h => by injection h; dsimp only [uNode, fwdBase, uNegBase, yBase, yNegBase] at *; omega),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [h6, ↓reduceIte]
  by_cases h7 : g < rBase R instSize s
  · simp only [h7, ↓reduceIte]
    exact ⟨(fun l r h => by injection h; dsimp only [yNode, yBase, yNegBase, uNegBase, rBase] at *; omega),
      (fun _ h => by cases h), (fun _ h => by cases h)⟩
  simp only [h7, ↓reduceIte]
  by_cases h8 : g < pfBase R instSize s
  · simp only [h8, ↓reduceIte]
    set gIdx := (g - rBase R instSize s) / 3; set sub := (g - rBase R instSize s) % 3
    have hgIdxLt : gIdx < (R.verifier instSize).gates.length := by dsimp only [gIdx, pfBase] at h8 ⊢; omega
    have hgt : ((R.verifier instSize).gates.getD gIdx (.not (.const false))).valid gIdx = true := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgIdxLt, Option.getD_some]; exact hwfR.2 gIdx hgIdxLt
    have hrelEq : g = rBase R instSize s + 3 * gIdx + sub := by omega
    cases hgate : (R.verifier instSize).gates.getD gIdx (.not (.const false)) with
    | not w =>
        rw [hgate] at hgt; have hwLt := hrWireLt gIdx w hgt
        refine ⟨(fun l r h => ?_), (fun _ h => by split_ifs at h), (fun _ h => by split_ifs at h)⟩
        split_ifs at h <;> (injection h; dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase] at *; omega)
    | and lw rw_ =>
        rw [hgate] at hgt; simp only [InterpGate.valid, Bool.and_eq_true] at hgt
        have hlLt := hrWireLt gIdx lw hgt.1; have hrLt := hrWireLt gIdx rw_ hgt.2
        refine ⟨(fun l r h => ?_), (fun _ h => by split_ifs at h), (fun _ h => by split_ifs at h)⟩
        split_ifs at h <;> (injection h; omega)
    | or lw rw_ =>
        rw [hgate] at hgt; simp only [InterpGate.valid, Bool.and_eq_true] at hgt
        have hlLt := hrWireLt gIdx lw hgt.1; have hrLt := hrWireLt gIdx rw_ hgt.2
        refine ⟨(fun l r h => ?_), (fun _ h => by split_ifs at h), (fun _ h => by split_ifs at h)⟩
        split_ifs at h <;> (injection h; dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase] at *; omega)
  · simp only [h8, ↓reduceIte]
    exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun w h => by injection h; dsimp only [totalNodes] at hg; omega)⟩

/-! #### `A`-Side Implication-Circuit Evaluator (`mkVerifierA`) -/

/-- Evaluates the first `k ≤ 2 + 2 * s` nodes of the `z`-encoded implication circuit `C_A` on `x`. -/
def evalImpCircA {s n : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (z : Assignment n) : Nat → List Bool
  | 0 => []
  | k + 1 =>
      let prev := evalImpCircA hs h8s x z k
      let v : Bool :=
        if k = 0 then false
        else if k = 1 then true
        else if hk : k < 2 + s then x ⟨k - 2, by omega⟩
        else if hk : k < 2 + 2 * s then
          let i := k - (2 + s)
          let evalS (isR : Bool) : Bool := (List.finRange k).any fun j =>
            z ⟨zChildBit s i j.val isR, zChildBit_lt hs h8s (by omega) (Nat.lt_trans j.isLt hk) isR⟩ &&
            prev.getD j.val false
          !(evalS false) || evalS true
        else false
      prev ++ [v]

/-- `evalImpCircA` returns a list of exactly `k` Boolean values. -/
theorem evalImpCircA_length {s n : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (z : Assignment n) (k : Nat) : (evalImpCircA hs h8s x z k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [evalImpCircA, ih]

/-- Output bit of the `z`-encoded implication circuit `C_A` on `x`. -/
def evalImpCircAOut {s n : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (z : Assignment n) : Bool :=
  (evalImpCircA hs h8s x z (2 + 2 * s)).getD (aOutNode s) false

/-- Circuit-builder state paired with the `k` valid wires computed for `A`-side DAG nodes `0..k-1`. -/
structure CBStateA (s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (k : Nat) where
  cb : CB (s + n)
  wires : List (InterpWire (s + n))
  wires_len : wires.length = k
  wires_valid : ∀ w ∈ wires, w.valid cb.gates.length = true
  wires_eval : ∀ (x : Assignment s) (z : Assignment n),
    wires.map (fun w => w.eval (concatAssign x z) (evalInterpGates (concatAssign x z) cb.gates [])) =
      evalImpCircA hs h8s x z k

/-- Computes the disjunction of masked earlier `A`-side wires for one child of `aGate i`. -/
def cbSideA {s n k : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (hk : k < 2 + 2 * s) (i : Nat) (hi : i < s) (isR : Bool)
    (wires : List (InterpWire (s + n))) (hwlen : wires.length = k) :
    (js : List (Fin k)) → (cb : CB (s + n)) → (∀ w ∈ wires, w.valid cb.gates.length = true) →
    CBRes (s + n) cb (fun a => js.any fun j =>
      a ⟨s + zChildBit s i j.val isR, by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ &&
      (wires[j.val]'(by omega)).eval a (evalInterpGates a cb.gates []))
  | [], cb, _ => cbConst cb false
  | j :: rest, cb, hwf =>
      let wZ : InterpWire (s + n) := .lit ⟨s + zChildBit s i j.val isR,
        by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ true
      let wJ := wires[j.val]'(by omega)
      let r1 := cbAnd cb wZ wJ rfl (hwf wJ (List.getElem_mem _))
      let r2 := cbSideA hs h8s hk i hi isR wires hwlen rest r1.cb (fun w hw => r1.valid_old (hwf w hw))
      let r3 := cbOr r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
      r1.bind2 (r2.bind2 r3 (fun a => by
        rw [r2.prefix_eq a r1.wire r1.wire_valid, r1.eval_eq a, r2.eval_eq a, List.any_cons]
        congr 1
        · simp only [wZ, wJ, InterpWire.eval, beq_true]
        · have hR : ∀ ls : List (Fin k),
              ls.any (fun m => a ⟨s + zChildBit s i m.val isR, by have := zChildBit_lt hs h8s hi (Nat.lt_trans m.isLt hk) isR; omega⟩ &&
                (wires[m.val]'(by omega)).eval a (evalInterpGates a r1.cb.gates [])) =
              ls.any (fun m => a ⟨s + zChildBit s i m.val isR, by have := zChildBit_lt hs h8s hi (Nat.lt_trans m.isLt hk) isR; omega⟩ &&
                (wires[m.val]'(by omega)).eval a (evalInterpGates a cb.gates [])) := fun ls => by
            induction ls with
            | nil => rfl
            | cons m ms ihm => simp only [List.any_cons, ihm]; rw [r1.prefix_eq a _ (hwf _ (List.getElem_mem _))]
          exact hR rest)) (fun _ => rfl)

/-- Gate-count bound (`4 * prev.length`) for `cbSideA`. -/
theorem cbSideA_len {s n k : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (hk : k < 2 + 2 * s) (i : Nat) (hi : i < s) (isR : Bool)
    (wires : List (InterpWire (s + n))) (hwlen : wires.length = k)
    (js : List (Fin k)) (cb : CB (s + n)) (hwf : ∀ w ∈ wires, w.valid cb.gates.length = true) :
    (cbSideA hs h8s hk i hi isR wires hwlen js cb hwf).cb.gates.length = cb.gates.length + 2 * js.length := by
  induction js generalizing cb with
  | nil => simp [cbSideA, cbConst]
  | cons j rest ih =>
      dsimp only [cbSideA, CBRes.bind2]
      rw [cbOr_len, ih]
      have h1 := cbAnd_len cb (.lit ⟨s + zChildBit s i j.val isR,
        by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt hk) isR; omega⟩ true)
        (wires[j.val]'(by omega)) rfl (hwf _ (List.getElem_mem _))
      simp only [List.length_cons] at h1 ⊢; omega

/-- Builds the `A`-side implication-circuit evaluator for nodes `0..k-1` inside `CB`. -/
def buildImpCircA {s n : Nat} (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (k : Nat) → CBStateA s n hs h8s k
  | 0 => { cb := CB.empty _, wires := [], wires_len := rfl, wires_valid := (fun _ h => by cases h), wires_eval := fun _ _ => rfl }
  | k + 1 =>
      let st := buildImpCircA hs h8s k
      if h0 : k = 0 then
        { cb := st.cb, wires := st.wires ++ [.const false], wires_len := by simp [st.wires_len],
          wires_valid := fun w hw => (List.mem_append.mp hw).elim (st.wires_valid w) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl),
          wires_eval := fun x z => by rw [List.map_append, st.wires_eval x z]; dsimp only [evalImpCircA]; simp [h0, InterpWire.eval] }
      else if h1 : k = 1 then
        { cb := st.cb, wires := st.wires ++ [.const true], wires_len := by simp [st.wires_len],
          wires_valid := fun w hw => (List.mem_append.mp hw).elim (st.wires_valid w) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl),
          wires_eval := fun x z => by rw [List.map_append, st.wires_eval x z]; dsimp only [evalImpCircA]; simp [h0, h1, InterpWire.eval] }
      else if h2 : k < 2 + s then
        let w : InterpWire (s + n) := .lit ⟨k - 2, by omega⟩ true
        { cb := st.cb, wires := st.wires ++ [w], wires_len := by simp [st.wires_len],
          wires_valid := fun u hu => (List.mem_append.mp hu).elim (st.wires_valid u) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl),
          wires_eval := fun x z => by
            rw [List.map_append, st.wires_eval x z]; dsimp only [evalImpCircA]
            simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte, List.map_singleton, w, InterpWire.eval, beq_true]
            rw [concatAssign_left x z ⟨k - 2, by omega⟩ (by dsimp; omega)] }
      else if h3 : k < 2 + 2 * s then
        let i := k - (2 + s); have hi : i < s := by omega
        let rL := cbSideA hs h8s h3 i hi false st.wires st.wires_len (List.finRange k) st.cb st.wires_valid
        let rR := cbSideA hs h8s h3 i hi true st.wires st.wires_len (List.finRange k) rL.cb (fun w hw => rL.valid_old (st.wires_valid w hw))
        let rImp := cbImp rR.cb rL.wire rR.wire (rR.valid_old rL.wire_valid) rR.wire_valid
        { cb := rImp.cb, wires := st.wires ++ [rImp.wire], wires_len := by simp [st.wires_len],
          wires_valid := fun w hw => (List.mem_append.mp hw).elim
            (fun h => rImp.valid_old (rR.valid_old (rL.valid_old (st.wires_valid w h))))
            (fun h => by obtain rfl := List.mem_singleton.mp h; exact rImp.wire_valid),
          wires_eval := fun x z => by
            let a := concatAssign x z
            have hPre : st.wires.map (fun w => w.eval a (evalInterpGates a rImp.cb.gates [])) = evalImpCircA hs h8s x z k := by
              rw [← st.wires_eval x z]; refine List.map_congr_left fun w hw => ?_
              exact (rImp.prefix_eq a w (rR.valid_old (rL.valid_old (st.wires_valid w hw)))).trans
                ((rR.prefix_eq a w (rL.valid_old (st.wires_valid w hw))).trans (rL.prefix_eq a w (st.wires_valid w hw)))
            have hGetW : ∀ (j : Fin k), (st.wires[j.val]'(by rw [st.wires_len]; exact j.isLt)).eval a (evalInterpGates a st.cb.gates []) =
                (evalImpCircA hs h8s x z k).getD j.val false := fun j => by
              rw [← st.wires_eval x z, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by rw [List.length_map, st.wires_len]; exact j.isLt), Option.getD_some, List.getElem_map]
            have hSideEq : ∀ (isR : Bool) (cbX : CB (s + n)),
                (∀ w ∈ st.wires, w.eval a (evalInterpGates a cbX.gates []) = w.eval a (evalInterpGates a st.cb.gates [])) →
                ((List.finRange k).any fun j =>
                  a ⟨s + zChildBit s i j.val isR, by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR; omega⟩ &&
                    (st.wires[j.val]'(by rw [st.wires_len]; exact j.isLt)).eval a (evalInterpGates a cbX.gates [])) =
                ((List.finRange k).any fun j =>
                  z ⟨zChildBit s i j.val isR, zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR⟩ &&
                    (evalImpCircA hs h8s x z k).getD j.val false) := fun isR cbX hEqW => by
              have hAny : ∀ ls : List (Fin k),
                  ls.any (fun j => a ⟨s + zChildBit s i j.val isR, by have := zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR; omega⟩ &&
                    (st.wires[j.val]'(by rw [st.wires_len]; exact j.isLt)).eval a (evalInterpGates a cbX.gates [])) =
                  ls.any (fun j => z ⟨zChildBit s i j.val isR, zChildBit_lt hs h8s hi (Nat.lt_trans j.isLt h3) isR⟩ &&
                    (evalImpCircA hs h8s x z k).getD j.val false) := fun ls => by
                induction ls with
                | nil => rfl
                | cons j rest ihj =>
                    simp only [List.any_cons, ihj]; congr 1
                    rw [hEqW _ (List.getElem_mem _), hGetW j]; congr 1
                    dsimp only [a]; rw [concatAssign_right x z _ (by dsimp; omega)]; simp only [Nat.add_sub_cancel_left]
              exact hAny (List.finRange k)
            rw [List.map_append, hPre, List.map_singleton]; dsimp only [evalImpCircA]
            simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]; congr 1; congr 1
            rw [rImp.eval_eq a, rR.prefix_eq a rL.wire rL.wire_valid, rL.eval_eq a, rR.eval_eq a,
              hSideEq false st.cb (fun _ _ => rfl), hSideEq true rL.cb (fun w hw => rL.prefix_eq a w (st.wires_valid w hw))] }
      else
        { cb := st.cb, wires := st.wires ++ [.const false], wires_len := by simp [st.wires_len],
          wires_valid := fun w hw => (List.mem_append.mp hw).elim (st.wires_valid w) (fun h => by obtain rfl := List.mem_singleton.mp h; rfl),
          wires_eval := fun x z => by rw [List.map_append, st.wires_eval x z]; dsimp only [evalImpCircA]; simp [h0, h1, h2, h3, InterpWire.eval] }

/-- `A`-side verifier circuit evaluating the `z`-encoded implication circuit `C_A` on `x`. -/
def mkVerifierA (s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) : InterpCircuit (s + n) :=
  let st := buildImpCircA hs h8s (2 + 2 * s)
  { gates := st.cb.gates, output := st.wires.getD (aOutNode s) (.const false) }

/-- `mkVerifierA s n` is a well-formed `InterpCircuit (s + n)`. -/
theorem mkVerifierA_wf (s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) : (mkVerifierA s n hs h8s).WellFormed := by
  let st := buildImpCircA hs h8s (2 + 2 * s)
  have hlt : aOutNode s < st.wires.length := by rw [st.wires_len]; dsimp only [aOutNode]; omega
  refine ⟨?_, st.cb.wf⟩
  dsimp only [mkVerifierA]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact st.wires_valid _ (List.getElem_mem hlt)

/-- `mkVerifierA s n` evaluates identically to `evalImpCircA` at `aOutNode s`. -/
theorem mkVerifierA_eval (s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) (x : Assignment s) (z : Assignment n) :
    (mkVerifierA s n hs h8s).eval (concatAssign x z) = evalImpCircAOut hs h8s x z := by
  let st := buildImpCircA hs h8s (2 + 2 * s)
  have hlt : aOutNode s < st.wires.length := by rw [st.wires_len]; dsimp only [aOutNode]; omega
  dsimp only [mkVerifierA, InterpCircuit.eval, evalImpCircAOut]
  rw [← st.wires_eval x z, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt), Option.getD_some, List.getElem_map]

/-- Quadratic circuit-size bound `(8 * s + 10) * (2 + 2 * s) + 1` for `mkVerifierA`. -/
theorem mkVerifierA_size_le (s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (mkVerifierA s n hs h8s).size ≤ (8 * s + 10) * (2 + 2 * s) + 1 := by
  have hStep : ∀ k : Nat, (buildImpCircA hs h8s k).cb.gates.length ≤ (8 * s + 10) * k := fun k => by
    induction k with
    | zero => simp [buildImpCircA, CB.empty]
    | succ k ih =>
        dsimp only [buildImpCircA]
        by_cases h0 : k = 0; · simp only [h0, ↓reduceDIte]; subst h0; exact Nat.le_trans ih (Nat.mul_le_mul_left (8 * s + 10) (Nat.le_succ 0))
        simp only [h0, ↓reduceDIte]
        by_cases h1 : k = 1; · simp only [h1, ↓reduceDIte]; subst h1; exact Nat.le_trans ih (Nat.mul_le_mul_left (8 * s + 10) (Nat.le_succ 1))
        simp only [h1, ↓reduceDIte]
        by_cases h2 : k < 2 + s; · simp only [h2, ↓reduceDIte]; exact Nat.le_trans ih (Nat.mul_le_mul_left (8 * s + 10) (Nat.le_succ k))
        simp only [h2, ↓reduceDIte]
        by_cases h3 : k < 2 + 2 * s
        · simp only [h3, ↓reduceDIte]; rw [cbImp_len, cbSideA_len, cbSideA_len, List.length_finRange, Nat.mul_succ]; omega
        · simp only [h3, ↓reduceDIte]; exact Nat.le_trans ih (Nat.mul_le_mul_left (8 * s + 10) (Nat.le_succ k))
  dsimp only [mkVerifierA, InterpCircuit.size]; have := hStep (2 + 2 * s); omega

/-! #### `B`-Side Proof Verifier (`mkVerifierB`) & Unconditional Disjointness -/

/-- Constant one-hot wire mask selecting node `idx` inside a `G`-node DAG. -/
def constMaskWire (N G idx : Nat) : Fin G → InterpWire N := fun k => .const (decide (k.val = idx))
/-- Every constant one-hot mask wire is valid at gate count `0`. -/
theorem constMaskWire_valid (N G idx : Nat) (k : Fin G) : (constMaskWire N G idx k).valid 0 = true := rfl

/-- Input wire reading bit `(t, sl, g)` of the `B`-witness proof-step table. -/
def stepMaskWire (R : CircuitTFNP) (instSize s n t slot : Nat)
    (ht : t < dagBudgetConst * (s * s)) (hsl : slot < 9) :
    Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n) :=
  fun k => .lit ⟨stepMaskBit (totalNodes R instSize s) (4 * s + 2 * instSize) (dagBudgetConst * (s * s)) t slot k.val,
    Nat.lt_of_lt_of_le (stepMaskBit_lt R instSize s t slot k.val ht hsl k.isLt) (Nat.le_add_right _ _)⟩ true

/-- Every `stepMaskWire` is a valid input wire at gate count `0`. -/
theorem stepMaskWire_valid (R : CircuitTFNP) (instSize s n t slot : Nat)
    (ht : t < dagBudgetConst * (s * s)) (hsl : slot < 9) (k : Fin (totalNodes R instSize s)) :
    (stepMaskWire R instSize s n t slot ht hsl k).valid 0 = true := rfl

/-- Child-mask wire array (`isR = false` left, `true` right) for node `g < totalNodes`, zeroed for `k ≥ g`. -/
def childMaskWire (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (isR : Bool) (g : Nat) (_hg : g < totalNodes R instSize s) :
    Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n) := fun k =>
  match nodeKind R instSize s g with
  | .leaf => .const false
  | .fixed l r => constMaskWire (witLenB R instSize s + n) (totalNodes R instSize s) (cond isR r l) k
  | .aGate i =>
      if h : i < s ∧ k.val < g ∧ k.val < 2 + 2 * s then
        have hzb := zChildBit_lt hs h8s h.1 h.2.2 isR
        .lit ⟨witLenB R instSize s + zChildBit s i k.val isR, by omega⟩ true
      else .const false
  | .wit wIdx =>
      if h : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ k.val < g then
        have hlt := witChildBit_lt R instSize s wIdx k.val isR h.1 k.isLt
        .lit ⟨witChildBit (totalNodes R instSize s) wIdx k.val isR, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩ true
      else .const false

/-- Every `childMaskWire` is a valid input wire at gate count `0`. -/
theorem childMaskWire_valid (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (isR : Bool) (g : Nat) (hg : g < totalNodes R instSize s) (k : Fin (totalNodes R instSize s)) :
    (childMaskWire R instSize s n hs h8s isR g hg k).valid 0 = true := by
  dsimp only [childMaskWire]
  cases nodeKind R instSize s g with
  | leaf => rfl
  | fixed _ _ => rfl
  | aGate _ => dsimp only; split_ifs <;> rfl
  | wit _ => dsimp only; split_ifs <;> rfl

/-- Boolean specification for exact equality of two `G`-bit masks. -/
def eqMaskSpec {N G : Nat} (p q : Fin G → InterpWire N) (a : Assignment N) : Bool :=
  (List.finRange G).all (fun k => (p k).eval a [] == (q k).eval a [])

/-- Boolean specification asserting that a mask selects a node `g` with implication children `(p, q)`. -/
def isImpSpec (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (m p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n))
    (a : Assignment (witLenB R instSize s + n)) : Bool :=
  (List.finRange (totalNodes R instSize s)).any (fun g => (m g).eval a []) &&
  (List.finRange (totalNodes R instSize s)).all (fun g =>
    if (nodeKind R instSize s g.val).isImp then
      !((m g).eval a []) ||
        (eqMaskSpec (childMaskWire R instSize s n hs h8s false g.val g.isLt) p a &&
         eqMaskSpec (childMaskWire R instSize s n hs h8s true g.val g.isLt) q a)
    else !((m g).eval a []))

/-- Per-node guard circuit checking that if mask `m` selects `g`, then `g` is an implication `(p, q)`. -/
def cbIsImpGuard (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (m p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n))
    (hm : ∀ k, (m k).valid 0 = true) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (g : Fin (totalNodes R instSize s)) (cb0 : CB (witLenB R instSize s + n)) :
    CBRes (witLenB R instSize s + n) cb0 (fun a =>
      if (nodeKind R instSize s g.val).isImp then
        !((m g).eval a []) ||
          (eqMaskSpec (childMaskWire R instSize s n hs h8s false g.val g.isLt) p a &&
           eqMaskSpec (childMaskWire R instSize s n hs h8s true g.val g.isLt) q a)
      else !((m g).eval a [])) :=
  if hImp : (nodeKind R instSize s g.val).isImp then
    let rBoth := cbSeqAnd
      (cbEqMask0 (childMaskWire R instSize s n hs h8s false g.val g.isLt) p
        (childMaskWire_valid R instSize s n hs h8s false g.val g.isLt) hp)
      (cbEqMask0 (childMaskWire R instSize s n hs h8s true g.val g.isLt) q
        (childMaskWire_valid R instSize s n hs h8s true g.val g.isLt) hq) cb0
    let rImp := cbImp rBoth.cb (m g) rBoth.wire (InterpWire.valid_mono (Nat.zero_le _) (hm g)) rBoth.wire_valid
    rBoth.bind2 rImp (fun a => by rw [InterpWire.eval_valid_zero (hm g), rBoth.eval_eq a]; simp [hImp]; rfl)
  else
    (cbNot cb0 (m g) (InterpWire.valid_mono (Nat.zero_le _) (hm g))).castSem
      (fun a => by rw [InterpWire.eval_valid_zero (hm g)]; simp [hImp])

/-- `CB` circuit checking `isImpSpec`. -/
def cbIsImp (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (m p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n))
    (hm : ∀ k, (m k).valid 0 = true) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (cb : CB (witLenB R instSize s + n)) :
    CBRes (witLenB R instSize s + n) cb (isImpSpec R instSize s n hs h8s m p q) :=
  cbSeqAnd (cbAny0 m hm) (cbFoldAll _ (cbIsImpGuard R instSize s n hs h8s m p q hm hp hq)
    (List.finRange (totalNodes R instSize s))) cb

/-- Quadratic gate-count bound for `cbIsImp`. -/
theorem cbIsImp_len_le (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (m p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n))
    (hm : ∀ k, (m k).valid 0 = true) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (cb : CB (witLenB R instSize s + n)) :
    (cbIsImp R instSize s n hs h8s m p q hm hp hq cb).cb.gates.length ≤
      cb.gates.length + 13 * (totalNodes R instSize s + 1) ^ 2 := by
  dsimp only [cbIsImp]; rw [cbSeqAnd_len]
  have hStep : ∀ g cb0, (cbIsImpGuard R instSize s n hs h8s m p q hm hp hq g cb0).cb.gates.length ≤
      cb0.gates.length + (12 * totalNodes R instSize s + 3) := fun g cb0 => by
    dsimp only [cbIsImpGuard]; split_ifs
    · dsimp only [CBRes.bind2]; rw [cbImp_len, cbSeqAnd_len]
      have h1 := cbEqMask0_len_le (childMaskWire R instSize s n hs h8s false g.val g.isLt) p
        (childMaskWire_valid R instSize s n hs h8s false g.val g.isLt) hp cb0
      have h2 := cbEqMask0_len_le (childMaskWire R instSize s n hs h8s true g.val g.isLt) q
        (childMaskWire_valid R instSize s n hs h8s true g.val g.isLt) hq
        (cbEqMask0 (childMaskWire R instSize s n hs h8s false g.val g.isLt) p
          (childMaskWire_valid R instSize s n hs h8s false g.val g.isLt) hp cb0).cb
      omega
    · dsimp only [CBRes.castSem]; rw [cbNot_len]; omega
  have hFold := cbFoldAll_len_le _ (cbIsImpGuard R instSize s n hs h8s m p q hm hp hq) (12 * totalNodes R instSize s + 3) hStep
    (List.finRange (totalNodes R instSize s)) (cbAny0 m hm cb).cb
  have hAny := cbAny0_len_le m hm cb
  rw [List.length_finRange] at hFold
  have hsq : (totalNodes R instSize s + 1) ^ 2 = totalNodes R instSize s * totalNodes R instSize s + 2 * totalNodes R instSize s + 1 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
  have hmul : (12 * totalNodes R instSize s + 3 + 1) * totalNodes R instSize s =
      12 * (totalNodes R instSize s * totalNodes R instSize s) + 4 * totalNodes R instSize s := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
  omega

/-- Boolean specification of a single proof step `t < T` (6 rules: `axK`, `axS`, `axDN`, `MP`, `A`, `R`). -/
def stepOKSpec (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (t : Fin (dagBudgetConst * (s * s))) (a : Assignment (witLenB R instSize s + n)) : Bool :=
  let G := totalNodes R instSize s; let W := witLenB R instSize s
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let line := sm 0 (by decide); let cMask := constMaskWire (W + n) G
  let isI := isImpSpec R instSize s n hs h8s
  let rAxK := isI line (sm 1 (by decide)) (sm 3 (by decide)) a && isI (sm 3 (by decide)) (sm 2 (by decide)) (sm 1 (by decide)) a
  let rAxS := isI line (sm 5 (by decide)) (sm 8 (by decide)) a &&
    (isI (sm 5 (by decide)) (sm 1 (by decide)) (sm 4 (by decide)) a &&
     (isI (sm 4 (by decide)) (sm 2 (by decide)) (sm 3 (by decide)) a &&
      (isI (sm 8 (by decide)) (sm 6 (by decide)) (sm 7 (by decide)) a &&
       (isI (sm 6 (by decide)) (sm 1 (by decide)) (sm 2 (by decide)) a &&
        isI (sm 7 (by decide)) (sm 1 (by decide)) (sm 3 (by decide)) a))))
  let rAxDN := isI line (sm 3 (by decide)) (sm 1 (by decide)) a &&
    (isI (sm 3 (by decide)) (sm 2 (by decide)) (cMask 0) a && isI (sm 2 (by decide)) (sm 1 (by decide)) (cMask 0) a)
  let rMP := isI (sm 2 (by decide)) (sm 1 (by decide)) line a &&
    ((List.finRange t.val).any (fun i =>
      eqMaskSpec (stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (sm 1 (by decide)) a) &&
     (List.finRange t.val).any (fun j =>
      eqMaskSpec (stepMaskWire R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (sm 2 (by decide)) a))
  rAxK || (rAxS || (rAxDN || (rMP || (eqMaskSpec line (cMask (aOutNode s)) a || eqMaskSpec line (cMask (rNodeIdx R instSize s)) a))))

/-- `CB` circuit checking `stepOKSpec`. -/
def cbStepOK (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (t : Fin (dagBudgetConst * (s * s))) (cb : CB (witLenB R instSize s + n)) :
    CBRes (witLenB R instSize s + n) cb (stepOKSpec R instSize s n hs h8s t) :=
  let G := totalNodes R instSize s; let W := witLenB R instSize s
  let sm := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire R instSize s n t.val sl t.isLt hsl
  let smV := fun (sl : Nat) (hsl : sl < 9) => stepMaskWire_valid R instSize s n t.val sl t.isLt hsl
  let line := sm 0 (by decide); let lineV := smV 0 (by decide)
  let cMask := constMaskWire (W + n) G; let cMaskV := fun idx => constMaskWire_valid (W + n) G idx
  let mkI := cbIsImp R instSize s n hs h8s
  let mkAxK := cbSeqAnd (mkI line (sm 1 (by decide)) (sm 3 (by decide)) lineV (smV 1 (by decide)) (smV 3 (by decide)))
    (mkI (sm 3 (by decide)) (sm 2 (by decide)) (sm 1 (by decide)) (smV 3 (by decide)) (smV 2 (by decide)) (smV 1 (by decide)))
  let mkAxS := cbSeqAnd (mkI line (sm 5 (by decide)) (sm 8 (by decide)) lineV (smV 5 (by decide)) (smV 8 (by decide)))
    (cbSeqAnd (mkI (sm 5 (by decide)) (sm 1 (by decide)) (sm 4 (by decide)) (smV 5 (by decide)) (smV 1 (by decide)) (smV 4 (by decide)))
      (cbSeqAnd (mkI (sm 4 (by decide)) (sm 2 (by decide)) (sm 3 (by decide)) (smV 4 (by decide)) (smV 2 (by decide)) (smV 3 (by decide)))
        (cbSeqAnd (mkI (sm 8 (by decide)) (sm 6 (by decide)) (sm 7 (by decide)) (smV 8 (by decide)) (smV 6 (by decide)) (smV 7 (by decide)))
          (cbSeqAnd (mkI (sm 6 (by decide)) (sm 1 (by decide)) (sm 2 (by decide)) (smV 6 (by decide)) (smV 1 (by decide)) (smV 2 (by decide)))
            (mkI (sm 7 (by decide)) (sm 1 (by decide)) (sm 3 (by decide)) (smV 7 (by decide)) (smV 1 (by decide)) (smV 3 (by decide)))))))
  let mkAxDN := cbSeqAnd (mkI line (sm 3 (by decide)) (sm 1 (by decide)) lineV (smV 3 (by decide)) (smV 1 (by decide)))
    (cbSeqAnd (mkI (sm 3 (by decide)) (sm 2 (by decide)) (cMask 0) (smV 3 (by decide)) (smV 2 (by decide)) (cMaskV 0))
      (mkI (sm 2 (by decide)) (sm 1 (by decide)) (cMask 0) (smV 2 (by decide)) (smV 1 (by decide)) (cMaskV 0)))
  let mkMP := cbSeqAnd (mkI (sm 2 (by decide)) (sm 1 (by decide)) line (smV 2 (by decide)) (smV 1 (by decide)) lineV)
    (cbSeqAnd
      (cbFoldAny _ (fun (i : Fin t.val) =>
        cbEqMask0 (stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (sm 1 (by decide))
          (stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide)) (smV 1 (by decide))) (List.finRange t.val))
      (cbFoldAny _ (fun (j : Fin t.val) =>
        cbEqMask0 (stepMaskWire R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (sm 2 (by decide))
          (stepMaskWire_valid R instSize s n j.val 0 (Nat.lt_trans j.isLt t.isLt) (by decide)) (smV 2 (by decide))) (List.finRange t.val)))
  cbSeqOr mkAxK (cbSeqOr mkAxS (cbSeqOr mkAxDN (cbSeqOr mkMP (cbSeqOr
    (cbEqMask0 line (cMask (aOutNode s)) lineV (cMaskV (aOutNode s)))
    (cbEqMask0 line (cMask (rNodeIdx R instSize s)) lineV (cMaskV (rNodeIdx R instSize s))))))) cb

/-- Semantic Boolean specification of `mkVerifierB`: all `T` Hilbert steps valid and final line is `⊥`. -/
def verifierBSpec (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (a : Assignment (witLenB R instSize s + n)) : Bool :=
  have hTpos : 0 < dagBudgetConst * (s * s) := by have := Nat.mul_pos hs hs; dsimp only [dagBudgetConst]; omega
  (List.finRange (dagBudgetConst * (s * s))).all (fun t => stepOKSpec R instSize s n hs h8s t a) &&
  eqMaskSpec (stepMaskWire R instSize s n (dagBudgetConst * (s * s) - 1) 0 (by omega) (by decide))
    (constMaskWire (witLenB R instSize s + n) (totalNodes R instSize s) 0) a

/-- Constructs the `B`-side Hilbert implication-DAG verifier circuit inside `CB`. -/
def cbVerifierB (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (cb : CB (witLenB R instSize s + n)) :
    CBRes (witLenB R instSize s + n) cb (verifierBSpec R instSize s n hs h8s) :=
  have hTpos : 0 < dagBudgetConst * (s * s) := by have := Nat.mul_pos hs hs; dsimp only [dagBudgetConst]; omega
  cbSeqAnd (cbFoldAll _ (cbStepOK R instSize s n hs h8s) (List.finRange (dagBudgetConst * (s * s))))
    (cbEqMask0 (stepMaskWire R instSize s n (dagBudgetConst * (s * s) - 1) 0 (by omega) (by decide))
      (constMaskWire (witLenB R instSize s + n) (totalNodes R instSize s) 0)
      (stepMaskWire_valid R instSize s n (dagBudgetConst * (s * s) - 1) 0 (by omega) (by decide))
      (constMaskWire_valid (witLenB R instSize s + n) (totalNodes R instSize s) 0)) cb

/-- `B`-side verifier circuit checking that `wB` is a valid `⟨EF, R⟩`-implication-DAG refutation of `C_A`. -/
def mkVerifierB (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    InterpCircuit (witLenB R instSize s + n) :=
  let r := cbVerifierB R instSize s n hs h8s (CB.empty _)
  { gates := r.cb.gates, output := r.wire }

/-- `mkVerifierB R instSize s n` is a well-formed `InterpCircuit (witLenB + n)`. -/
theorem mkVerifierB_wf (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (mkVerifierB R instSize s n hs h8s).WellFormed :=
  let r := cbVerifierB R instSize s n hs h8s (CB.empty _); ⟨r.wire_valid, r.cb.wf⟩

/-- `mkVerifierB` evaluates identically to `verifierBSpec`. -/
theorem mkVerifierB_eval (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (wB : Assignment (witLenB R instSize s)) (z : Assignment n) :
    (mkVerifierB R instSize s n hs h8s).eval (concatAssign wB z) = verifierBSpec R instSize s n hs h8s (concatAssign wB z) :=
  (cbVerifierB R instSize s n hs h8s (CB.empty _)).eval_eq (concatAssign wB z)

private theorem cbSeqAnd_len_le {N : Nat} {P Q : Assignment N → Bool}
    {f : (cb : CB N) → CBRes N cb P} {g : (cb : CB N) → CBRes N cb Q} {B1 B2 : Nat}
    (hf : ∀ cb, (f cb).cb.gates.length ≤ cb.gates.length + B1)
    (hg : ∀ cb, (g cb).cb.gates.length ≤ cb.gates.length + B2) (cb : CB N) :
    (cbSeqAnd f g cb).cb.gates.length ≤ cb.gates.length + (B1 + B2 + 1) := by
  rw [cbSeqAnd_len]; have h1 := hf cb; have h2 := hg (f cb).cb; omega

private theorem cbSeqOr_len_le {N : Nat} {P Q : Assignment N → Bool}
    {f : (cb : CB N) → CBRes N cb P} {g : (cb : CB N) → CBRes N cb Q} {B1 B2 : Nat}
    (hf : ∀ cb, (f cb).cb.gates.length ≤ cb.gates.length + B1)
    (hg : ∀ cb, (g cb).cb.gates.length ≤ cb.gates.length + B2) (cb : CB N) :
    (cbSeqOr f g cb).cb.gates.length ≤ cb.gates.length + (B1 + B2 + 1) := by
  rw [cbSeqOr_len]; have h1 := hf cb; have h2 := hg (f cb).cb; omega

/-- Polynomial circuit-size bound for `mkVerifierB` in `G` and `T`. -/
theorem mkVerifierB_size_le (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (mkVerifierB R instSize s n hs h8s).size ≤
      (200 * (totalNodes R instSize s + 1) ^ 2 + 14 * (dagBudgetConst * (s * s) + 1) * (totalNodes R instSize s + 1)) *
      (dagBudgetConst * (s * s)) + 6 * totalNodes R instSize s + 2 := by
  set G := totalNodes R instSize s; set T := dagBudgetConst * (s * s)
  have hStep : ∀ (t : Fin T) (cb : CB (witLenB R instSize s + n)),
      (cbStepOK R instSize s n hs h8s t cb).cb.gates.length ≤ cb.gates.length + (199 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) := fun t cb => by
    have hI := cbIsImp_len_le R instSize s n hs h8s
    have hE : ∀ (p q : Fin G → InterpWire (witLenB R instSize s + n))
        (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true) (cb0 : CB (witLenB R instSize s + n)),
        (cbEqMask0 p q hp hq cb0).cb.gates.length ≤ cb0.gates.length + 6 * G := fun p q hp hq cb0 => cbEqMask0_len_le p q hp hq cb0
    have hMP := fun (sl : Nat) (hsl : sl < 9) (cb0 : CB (witLenB R instSize s + n)) => by
      have hf := cbFoldAny_len_le _ (fun (i : Fin t.val) =>
        cbEqMask0 (stepMaskWire R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide))
          (stepMaskWire R instSize s n t.val sl t.isLt hsl)
          (stepMaskWire_valid R instSize s n i.val 0 (Nat.lt_trans i.isLt t.isLt) (by decide))
          (stepMaskWire_valid R instSize s n t.val sl t.isLt hsl)) (6 * G)
        (fun i cb1 => cbEqMask0_len_le _ _ _ _ cb1) (List.finRange t.val) cb0
      rw [List.length_finRange] at hf; exact hf
    have hTot : (cbStepOK R instSize s n hs h8s t cb).cb.gates.length ≤
        cb.gates.length + (12 * (13 * (G + 1) ^ 2) + 2 * ((6 * G + 1) * t.val) + 2 * (6 * G) + 15) := by
      dsimp only [cbStepOK]
      refine Nat.le_trans
        (cbSeqOr_len_le
          (cbSeqAnd_len_le (hI _ _ _ _ _ _) (hI _ _ _ _ _ _))
          (cbSeqOr_len_le
            (cbSeqAnd_len_le (hI _ _ _ _ _ _) (cbSeqAnd_len_le (hI _ _ _ _ _ _) (cbSeqAnd_len_le (hI _ _ _ _ _ _)
              (cbSeqAnd_len_le (hI _ _ _ _ _ _) (cbSeqAnd_len_le (hI _ _ _ _ _ _) (hI _ _ _ _ _ _))))))
            (cbSeqOr_len_le
              (cbSeqAnd_len_le (hI _ _ _ _ _ _) (cbSeqAnd_len_le (hI _ _ _ _ _ _) (hI _ _ _ _ _ _)))
              (cbSeqOr_len_le
                (cbSeqAnd_len_le (hI _ _ _ _ _ _) (cbSeqAnd_len_le (hMP 1 (by decide)) (hMP 2 (by decide))))
                (cbSeqOr_len_le (hE _ _ _ _) (hE _ _ _ _))))) cb)
        (by
          have hGeq : totalNodes R instSize s = G := rfl
          rw [hGeq]; omega)
    have hG1 : 1 ≤ (G + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos G)
    have hG2 : G ≤ (G + 1) ^ 2 := by rw [Nat.pow_two, Nat.mul_add, Nat.add_mul]; omega
    have hMul : (6 * G + 1) * t.val ≤ 6 * ((T + 1) * (G + 1)) := by
      have hb := Nat.mul_le_mul (by omega : 6 * G + 1 ≤ 6 * (G + 1)) (Nat.le_of_lt (Nat.lt_succ_of_lt t.isLt))
      rw [Nat.mul_assoc, Nat.mul_comm (G + 1) (T + 1)] at hb; exact hb
    have hAssoc : 14 * (T + 1) * (G + 1) = 14 * ((T + 1) * (G + 1)) := Nat.mul_assoc 14 (T + 1) (G + 1)
    omega
  dsimp only [mkVerifierB, InterpCircuit.size, cbVerifierB]; rw [cbSeqAnd_len]
  let fold := cbFoldAll (stepOKSpec R instSize s n hs h8s) (cbStepOK R instSize s n hs h8s)
    (List.finRange T) (CB.empty (witLenB R instSize s + n))
  have he : (cbEqMask0
      (stepMaskWire R instSize s n (T - 1) 0 (by have := Nat.mul_pos hs hs; dsimp only [T, dagBudgetConst]; omega) (by decide))
      (constMaskWire (witLenB R instSize s + n) (totalNodes R instSize s) 0)
      (stepMaskWire_valid R instSize s n (T - 1) 0 (by have := Nat.mul_pos hs hs; dsimp only [T, dagBudgetConst]; omega) (by decide))
      (constMaskWire_valid (witLenB R instSize s + n) (totalNodes R instSize s) 0)
      fold.cb).cb.gates.length ≤ fold.cb.gates.length + 6 * G := cbEqMask0_len_le _ _ _ _ fold.cb
  have hf : fold.cb.gates.length ≤ ((199 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) + 1) * T := by
    have h0 := cbFoldAll_len_le (stepOKSpec R instSize s n hs h8s) (cbStepOK R instSize s n hs h8s)
      (199 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) hStep (List.finRange T) (CB.empty _)
    rw [List.length_finRange] at h0; dsimp only [CB.empty] at h0; simp only [List.length_nil, Nat.zero_add] at h0
    exact h0
  have hG1 : 1 ≤ (G + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos G)
  have hMul := Nat.mul_le_mul_right T (by omega : (199 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) + 1 ≤ 200 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1))
  have hMain : (cbEqMask0
      (stepMaskWire R instSize s n (T - 1) 0 (by have := Nat.mul_pos hs hs; dsimp only [T, dagBudgetConst]; omega) (by decide))
      (constMaskWire (witLenB R instSize s + n) (totalNodes R instSize s) 0)
      (stepMaskWire_valid R instSize s n (T - 1) 0 (by have := Nat.mul_pos hs hs; dsimp only [T, dagBudgetConst]; omega) (by decide))
      (constMaskWire_valid (witLenB R instSize s + n) (totalNodes R instSize s) 0)
      fold.cb).cb.gates.length + 1 ≤
      (200 * (G + 1) ^ 2 + 14 * (T + 1) * (G + 1)) * T + 6 * G + 2 := by omega
  exact hMain

/-! #### Semantic Evaluation of the Implication-DAG & Unconditional Disjointness -/

/-- Evaluates a `G`-bit wire mask against a DAG truth assignment `V` via disjunctive selection. -/
def evalMaskVal {G : Nat} (V : Fin G → Bool) (m : Fin G → Bool) : Bool :=
  (List.finRange G).any (fun k => m k && V k)

/-- Evaluating a constant one-hot mask `constMaskWire idx` recovers `V idx`. -/
theorem evalMaskVal_const {G : Nat} (V : Fin G → Bool) (idx : Nat) (hidx : idx < G) :
    evalMaskVal V (fun k => decide (k.val = idx)) = V ⟨idx, hidx⟩ := by
  dsimp only [evalMaskVal]
  cases hV : V ⟨idx, hidx⟩ with
  | true => rw [List.any_eq_true]; exact ⟨⟨idx, hidx⟩, List.mem_finRange _, by simp [hV]⟩
  | false =>
      rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
      rcases h with ⟨k, _, hk⟩; rw [Bool.and_eq_true, decide_eq_true_eq] at hk
      have : k = ⟨idx, hidx⟩ := Fin.ext hk.1; rw [this, hV] at hk; cases hk.2

/-- Evaluates the first `k ≤ totalNodes R instSize s` nodes of the full DAG on `(x, y, z, wB)`. -/
def evalDagPrefix (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) : Nat → List Bool
  | 0 => []
  | k + 1 =>
      let prev := evalDagPrefix R instSize s n hs h8s x y z wB k
      let G := totalNodes R instSize s
      let v : Bool :=
        match nodeKind R instSize s k with
        | .leaf =>
            if k = 0 then false
            else if hlt : k < aGateBase s then x ⟨k - 2, by dsimp only [aGateBase] at hlt; omega⟩
            else if hlt : k < uNegBase R instSize s then
              if hge : yBase instSize s ≤ k then y ⟨k - yBase instSize s, by dsimp only [uNegBase] at hlt; omega⟩
              else false
            else false
        | .fixed l r => !(prev.getD l false) || prev.getD r false
        | .aGate i =>
            let evalS (isR : Bool) : Bool := (List.finRange k).any fun j =>
              if h : i < s ∧ j.val < 2 + 2 * s then
                z ⟨zChildBit s i j.val isR, zChildBit_lt hs h8s h.1 h.2 isR⟩ && prev.getD j.val false
              else false
            !(evalS false) || evalS true
        | .wit wIdx =>
            let evalM (isR : Bool) : Bool := (List.finRange k).any fun j =>
              if h : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ j.val < G then
                wB ⟨witChildBit G wIdx j.val isR, witChildBit_lt R instSize s wIdx j.val isR h.1 h.2⟩ &&
                  prev.getD j.val false
              else false
            !(evalM false) || evalM true
      prev ++ [v]

/-- `evalDagPrefix` produces a list of length exactly `k`. -/
theorem evalDagPrefix_length (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) (k : Nat) :
    (evalDagPrefix R instSize s n hs h8s x y z wB k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [evalDagPrefix, ih]

/-- Prefix entries of `evalDagPrefix` are stable as `k` grows. -/
theorem evalDagPrefix_getD_lt (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) {i k : Nat} (hi : i < k) :
    (evalDagPrefix R instSize s n hs h8s x y z wB k).getD i false =
      (evalDagPrefix R instSize s n hs h8s x y z wB (i + 1)).getD i false := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hik : i < k
      · dsimp only [evalDagPrefix]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [evalDagPrefix_length]; exact hik),
          ← List.getD_eq_getElem?_getD]; exact ih hik
      · have heq : i = k := by omega
        subst heq; rfl

/-- Nodes strictly before `yBase instSize s` are independent of `y`! -/
theorem evalDagPrefix_y_indep (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y₁ y₂ : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) (k : Nat) (hk : k ≤ yBase instSize s) :
    evalDagPrefix R instSize s n hs h8s x y₁ z wB k = evalDagPrefix R instSize s n hs h8s x y₂ z wB k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [evalDagPrefix]; rw [ih (Nat.le_of_lt hk)]; congr 1; congr 1
      cases nodeKind R instSize s k with
      | leaf =>
          have hlt : ¬ (yBase instSize s ≤ k) := by omega
          by_cases h0 : k = 0; · simp only [h0, ↓reduceIte]
          simp only [h0, ↓reduceIte]
          by_cases h1 : k < aGateBase s; · simp only [h1, ↓reduceDIte]
          simp only [h1, ↓reduceDIte]
          by_cases h2 : k < uNegBase R instSize s; · simp only [h2, hlt, ↓reduceDIte]
          simp only [h2, ↓reduceDIte]
      | fixed _ _ => rfl
      | aGate _ => rfl
      | wit _ => rfl

/-- Nodes strictly before `2 + 2 * s` agree identically with `evalImpCircA`. -/
theorem evalDagPrefix_eq_impCircA (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) (k : Nat) (hk : k ≤ 2 + 2 * s) :
    evalDagPrefix R instSize s n hs h8s x y z wB k = evalImpCircA hs h8s x z k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [evalDagPrefix, evalImpCircA]; rw [ih (Nat.le_of_lt hk)]; congr 1; congr 1
      by_cases h0 : k = 0
      · have hnk : nodeKind R instSize s k = .leaf := by dsimp only [nodeKind]; simp [h0]
        rw [hnk]; dsimp only; simp only [h0, ↓reduceIte]
      by_cases h1 : k = 1
      · have hnk : nodeKind R instSize s k = .fixed 0 0 := by dsimp only [nodeKind]; simp [h0, h1]
        have hv0 : (evalImpCircA hs h8s x z 1).getD 0 false = false := by simp [evalImpCircA]
        rw [hnk]; dsimp only; simp only [h0, h1, ↓reduceIte]; rw [hv0]; rfl
      by_cases h2 : k < 2 + s
      · have hnk : nodeKind R instSize s k = .leaf := by dsimp only [nodeKind, aGateBase]; simp [h0, h1, h2]
        rw [hnk]; dsimp only; simp only [h0, h1, h2, aGateBase, ↓reduceIte, ↓reduceDIte]
      · have h3 : k < 2 + 2 * s := by omega
        have hnk : nodeKind R instSize s k = .aGate (k - (2 + s)) := by
          dsimp only [nodeKind, aGateBase, fwdBase]; simp [h0, h1, h2, h3]
        rw [hnk]; dsimp only; simp only [h0, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
        have hAny : ∀ (isR : Bool) (ls : List (Fin k)),
            ls.any (fun j => if h : k - (2 + s) < s ∧ j.val < 2 + 2 * s then
              z ⟨zChildBit s (k - (2 + s)) j.val isR, zChildBit_lt hs h8s h.1 h.2 isR⟩ && (evalImpCircA hs h8s x z k).getD j.val false
              else false) =
            ls.any (fun j => z ⟨zChildBit s (k - (2 + s)) j.val isR, zChildBit_lt hs h8s (by omega) (Nat.lt_trans j.isLt h3) isR⟩ &&
              (evalImpCircA hs h8s x z k).getD j.val false) := fun isR ls => by
          induction ls with
          | nil => rfl
          | cons j rest ihr =>
              rw [List.any_cons, List.any_cons, ihr,
                dite_eq_left_of_eq_true (eq_true (⟨by omega, Nat.lt_trans j.isLt h3⟩ : k - (2 + s) < s ∧ j.val < 2 + 2 * s))]
        rw [hAny false, hAny true]

/-- Extracts the `R`-instance `u : Assignment instSize` computed by `fwd` (independent of `y`). -/
def evalFwdU (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (z : Assignment n) (wB : Assignment (witLenB R instSize s)) : Assignment instSize :=
  let vals := evalDagPrefix R instSize s n hs h8s x (fun _ => false) z wB (yBase instSize s)
  fun k => vals.getD (uNode instSize s k.val) false

/-- Full node valuation `V : Fin (totalNodes R instSize s) → Bool`. -/
def evalDagVal (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) : Fin (totalNodes R instSize s) → Bool :=
  fun g => (evalDagPrefix R instSize s n hs h8s x y z wB (totalNodes R instSize s)).getD g.val false

/-- One-step unfolding of `evalDagVal` at node `g` in terms of `nodeKind g`. -/
theorem evalDagVal_eq_step (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) (g : Fin (totalNodes R instSize s)) :
    evalDagVal R instSize s n hs h8s x y z wB g =
      (evalDagPrefix R instSize s n hs h8s x y z wB (g.val + 1)).getD g.val false :=
  evalDagPrefix_getD_lt R instSize s n hs h8s x y z wB g.isLt

/-- Direct lookup equivalence between `evalDagVal` and `evalDagPrefix`. -/
theorem evalDagVal_getD_lt (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) {j g : Nat} (hj : j < g) (hg : g ≤ totalNodes R instSize s) :
    (evalDagPrefix R instSize s n hs h8s x y z wB g).getD j false =
      evalDagVal R instSize s n hs h8s x y z wB ⟨j, Nat.lt_of_lt_of_le hj hg⟩ := by
  rw [evalDagPrefix_getD_lt _ _ _ _ _ _ _ _ _ _ hj, evalDagVal_eq_step]

/-- Key implication-node invariant: for every implication node `g`, `V g = !(evalMaskVal V L[g]) || evalMaskVal V R[g]`. -/
theorem evalDagVal_imp_node (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s)) (g : Fin (totalNodes R instSize s))
    (hImp : (nodeKind R instSize s g.val).isImp = true) :
    let V := evalDagVal R instSize s n hs h8s x y z wB; let a := concatAssign wB z
    V g = (!(evalMaskVal V (fun k => (childMaskWire R instSize s n hs h8s false g.val g.isLt k).eval a [])) ||
           evalMaskVal V (fun k => (childMaskWire R instSize s n hs h8s true g.val g.isLt k).eval a [])) := by
  intro V a
  dsimp only [V]
  rw [evalDagVal_eq_step]; dsimp only [evalDagPrefix]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [evalDagPrefix_length]),
    evalDagPrefix_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  cases hk : nodeKind R instSize s g.val with
  | leaf => rw [hk] at hImp; cases hImp
  | fixed l r =>
      dsimp only
      obtain ⟨hl, hr⟩ := (nodeKind_inv R instSize s g.val g.isLt).1 l r hk
      rw [evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ hl (Nat.le_of_lt g.isLt),
        evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ hr (Nat.le_of_lt g.isLt)]
      have hM : ∀ isR, (fun k => (childMaskWire R instSize s n hs h8s isR g.val g.isLt k).eval a []) =
          (fun k : Fin (totalNodes R instSize s) => decide (k.val = if isR then r else l)) := fun isR => by
        funext k; dsimp only [childMaskWire]; rw [hk]; cases isR <;> rfl
      rw [hM false, hM true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalMaskVal_const V l (Nat.lt_trans hl g.isLt), evalMaskVal_const V r (Nat.lt_trans hr g.isLt)]
  | aGate i =>
      dsimp only
      have hinv := (nodeKind_inv R instSize s g.val g.isLt).2.1 i hk
      have hAny : ∀ isR : Bool,
          ((List.finRange g.val).any fun j =>
            if h : i < s ∧ j.val < 2 + 2 * s then
              z ⟨zChildBit s i j.val isR, zChildBit_lt hs h8s h.1 h.2 isR⟩ &&
              (evalDagPrefix R instSize s n hs h8s x y z wB g.val).getD j.val false
            else false) =
          evalMaskVal V (fun k => (childMaskWire R instSize s n hs h8s isR g.val g.isLt k).eval a []) := fun isR => by
        apply Bool.eq_iff_iff.mpr; simp only [evalMaskVal, List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rintro ⟨j, hj⟩
          rw [dite_eq_left_of_eq_true (eq_true (⟨hinv.1, by omega⟩ : i < s ∧ j.val < 2 + 2 * s))] at hj
          rw [Bool.and_eq_true, evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ j.isLt (Nat.le_of_lt g.isLt)] at hj
          refine ⟨⟨j.val, Nat.lt_trans j.isLt g.isLt⟩, Bool.and_eq_true_iff.mpr ⟨?_, hj.2⟩⟩
          dsimp only [childMaskWire]; rw [hk]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true (⟨hinv.1, j.isLt, by omega⟩ : i < s ∧ j.val < g.val ∧ j.val < 2 + 2 * s))]
          simp only [InterpWire.eval, beq_true, a]
          rw [concatAssign_right wB z _ (by dsimp; omega)]; simp only [Nat.add_sub_cancel_left]; exact hj.1
        · rintro ⟨k, hkEv⟩; rw [Bool.and_eq_true] at hkEv
          have hkLt : k.val < g.val := by
            by_contra hge'; dsimp only [childMaskWire] at hkEv; rw [hk] at hkEv; dsimp only at hkEv
            rw [dite_eq_right_of_eq_false (eq_false (fun h => hge' h.2.1))] at hkEv; cases hkEv.1
          refine ⟨⟨k.val, hkLt⟩, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true (⟨hinv.1, by omega⟩ : i < s ∧ k.val < 2 + 2 * s)), Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · dsimp only [childMaskWire] at hkEv; rw [hk] at hkEv; dsimp only at hkEv
            rw [dite_eq_left_of_eq_true (eq_true (⟨hinv.1, hkLt, by omega⟩ : i < s ∧ k.val < g.val ∧ k.val < 2 + 2 * s))] at hkEv
            simp only [InterpWire.eval, beq_true, a] at hkEv
            rw [concatAssign_right wB z _ (by dsimp; omega)] at hkEv; simpa only [Nat.add_sub_cancel_left] using hkEv.1
          · rw [evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ hkLt (Nat.le_of_lt g.isLt)]; exact hkEv.2
      rw [hAny false, hAny true]
  | wit wIdx =>
      dsimp only
      have hw := (nodeKind_inv R instSize s g.val g.isLt).2.2 wIdx hk
      have hAny : ∀ isR : Bool,
          ((List.finRange g.val).any fun j =>
            if h : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ j.val < totalNodes R instSize s then
              wB ⟨witChildBit (totalNodes R instSize s) wIdx j.val isR,
                witChildBit_lt R instSize s wIdx j.val isR h.1 h.2⟩ &&
              (evalDagPrefix R instSize s n hs h8s x y z wB g.val).getD j.val false
            else false) =
          evalMaskVal V (fun k => (childMaskWire R instSize s n hs h8s isR g.val g.isLt k).eval a []) := fun isR => by
        apply Bool.eq_iff_iff.mpr; simp only [evalMaskVal, List.any_eq_true, List.mem_finRange, true_and]
        constructor
        · rintro ⟨j, hj⟩
          rw [dite_eq_left_of_eq_true (eq_true (⟨hw, Nat.lt_trans j.isLt g.isLt⟩ : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ j.val < totalNodes R instSize s))] at hj
          rw [Bool.and_eq_true, evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ j.isLt (Nat.le_of_lt g.isLt)] at hj
          refine ⟨⟨j.val, Nat.lt_trans j.isLt g.isLt⟩, Bool.and_eq_true_iff.mpr ⟨?_, hj.2⟩⟩
          dsimp only [childMaskWire]; rw [hk]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true (⟨hw, j.isLt⟩ : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ j.val < g.val))]
          simp only [InterpWire.eval, beq_true, a]
          rw [concatAssign_left wB z _ (witChildBit_lt R instSize s wIdx j.val isR hw (Nat.lt_trans j.isLt g.isLt))]; exact hj.1
        · rintro ⟨k, hkEv⟩; rw [Bool.and_eq_true] at hkEv
          have hkLt : k.val < g.val := by
            by_contra hge'; dsimp only [childMaskWire] at hkEv; rw [hk] at hkEv; dsimp only at hkEv
            rw [dite_eq_right_of_eq_false (eq_false (fun h => hge' h.2))] at hkEv; cases hkEv.1
          refine ⟨⟨k.val, hkLt⟩, ?_⟩
          rw [dite_eq_left_of_eq_true (eq_true (⟨hw, k.isLt⟩ : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ k.val < totalNodes R instSize s)), Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · dsimp only [childMaskWire] at hkEv; rw [hk] at hkEv; dsimp only at hkEv
            rw [dite_eq_left_of_eq_true (eq_true (⟨hw, hkLt⟩ : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) ∧ k.val < g.val))] at hkEv
            simp only [InterpWire.eval, beq_true, a] at hkEv
            rw [concatAssign_left wB z _ (witChildBit_lt R instSize s wIdx k.val isR hw k.isLt)] at hkEv; exact hkEv.1
          · rw [evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ hkLt (Nat.le_of_lt g.isLt)]; exact hkEv.2
      rw [hAny false, hAny true]

/-- Core `isImpSpec` soundness lemma (zero `noDup` assumption). -/
theorem isImpSpec_sound (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (y : Assignment (R.outLen instSize)) (z : Assignment n)
    (wB : Assignment (witLenB R instSize s))
    (m p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n))
    (hImp : isImpSpec R instSize s n hs h8s m p q (concatAssign wB z) = true) :
    let V := evalDagVal R instSize s n hs h8s x y z wB; let a := concatAssign wB z
    evalMaskVal V (fun k => (m k).eval a []) =
      (!(evalMaskVal V (fun k => (p k).eval a [])) || evalMaskVal V (fun k => (q k).eval a [])) := by
  intro V a; dsimp only [isImpSpec] at hImp
  rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hImp
  obtain ⟨⟨g0, _, hg0⟩, hAll⟩ := hImp
  have hEach : ∀ g : Fin (totalNodes R instSize s), (m g).eval a [] = true →
      V g = (!(evalMaskVal V (fun k => (p k).eval a [])) || evalMaskVal V (fun k => (q k).eval a [])) := fun g hmg => by
    have hgi := hAll g (List.mem_finRange g)
    cases hIs : (nodeKind R instSize s g.val).isImp with
    | false =>
        rw [hIs, hmg] at hgi
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hgi
    | true =>
        rw [hIs, hmg] at hgi
        simp only [↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_eq_true, eqMaskSpec, List.all_eq_true, beq_iff_eq] at hgi
        have hV := evalDagVal_imp_node R instSize s n hs h8s x y z wB g hIs
        dsimp only at hV
        have hEqL : (fun k => (childMaskWire R instSize s n hs h8s false g.val g.isLt k).eval a []) = (fun k => (p k).eval a []) :=
          funext fun k => hgi.1 k (List.mem_finRange k)
        have hEqR : (fun k => (childMaskWire R instSize s n hs h8s true g.val g.isLt k).eval a []) = (fun k => (q k).eval a []) :=
          funext fun k => hgi.2 k (List.mem_finRange k)
        rw [hEqL, hEqR] at hV; exact hV
  cases hRHS : (!(evalMaskVal V (fun k => (p k).eval a [])) || evalMaskVal V (fun k => (q k).eval a [])) with
  | true => dsimp only [evalMaskVal]; rw [List.any_eq_true]; exact ⟨g0, List.mem_finRange g0, by rw [hg0, hEach g0 hg0, hRHS]; rfl⟩
  | false =>
      dsimp only [evalMaskVal]; rw [Bool.eq_false_iff]; intro h; rw [List.any_eq_true] at h
      rcases h with ⟨g, _, hgv⟩; rw [Bool.and_eq_true] at hgv
      have hvg := hEach g hgv.1; rw [hRHS] at hvg; rw [hvg] at hgv; cases hgv.2

/-- The constant-false node index `0` is strictly below `totalNodes`. -/
theorem botNode_lt (R : CircuitTFNP) (instSize s : Nat) : 0 < totalNodes R instSize s := by
  dsimp only [totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega

/-- The `A`-side output node `aOutNode s` is strictly below `totalNodes`. -/
theorem aOutNode_lt (R : CircuitTFNP) (instSize s : Nat) : aOutNode s < totalNodes R instSize s := by
  dsimp only [aOutNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega

/-- The `R`-verifier output node `rNodeIdx` is strictly below `totalNodes`. -/
theorem rNodeIdx_lt (R : CircuitTFNP) (instSize s : Nat) : rNodeIdx R instSize s < totalNodes R instSize s := by
  have hwf := (R.verifier_wf instSize).1
  dsimp only [rNodeIdx]
  rcases hw : (R.verifier instSize).output with b | ⟨v, sg⟩ | gi
  · cases b <;> (dsimp only [rWireNode, botNode, topNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
  · dsimp only [rWireNode]; by_cases hv : v.val < instSize
    · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, uNode, uNegNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
    · cases sg <;> (simp only [hv, ↓reduceIte, Bool.false_eq_true, yNode, yNegNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega)
  · rw [hw] at hwf
    have hgi : gi < (R.verifier instSize).gates.length := of_decide_eq_true hwf
    dsimp only [rWireNode, rGateOut, totalNodes, pfBase]; omega

/-- Exact evaluation of `botNode`, `aOutNode`, and `rNodeIdx` in `evalDagVal`. -/
theorem evalDagVal_anchor_specs (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (wB : Assignment (witLenB R instSize s)) (y : Assignment (R.outLen instSize)) (z : Assignment n) :
    let V := evalDagVal R instSize s n hs h8s x y z wB
    let u := evalFwdU R instSize s n hs h8s x z wB
    V ⟨0, botNode_lt R instSize s⟩ = false ∧
    V ⟨aOutNode s, aOutNode_lt R instSize s⟩ = evalImpCircAOut hs h8s x z ∧
    V ⟨rNodeIdx R instSize s, rNodeIdx_lt R instSize s⟩ = (R.verifier instSize).eval (concatAssign u y) := by
  intro V u
  have hFixed : ∀ (g : Fin (totalNodes R instSize s)) (l r : Nat), nodeKind R instSize s g.val = .fixed l r →
      ∃ (hl : l < totalNodes R instSize s) (hr : r < totalNodes R instSize s), V g = (!(V ⟨l, hl⟩) || V ⟨r, hr⟩) := fun g l r hk => by
    obtain ⟨hl, hr⟩ := (nodeKind_inv R instSize s g.val g.isLt).1 l r hk
    refine ⟨Nat.lt_trans hl g.isLt, Nat.lt_trans hr g.isLt, ?_⟩
    dsimp only [V]; rw [evalDagVal_eq_step]; dsimp only [evalDagPrefix]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [evalDagPrefix_length]),
      evalDagPrefix_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hk]
    dsimp only
    rw [evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ hl (Nat.le_of_lt g.isLt), evalDagVal_getD_lt _ _ _ _ _ _ _ _ _ _ hr (Nat.le_of_lt g.isLt)]
  have hBot : V ⟨0, botNode_lt R instSize s⟩ = false := by
    dsimp only [V]; rw [evalDagVal_eq_step]; simp [evalDagPrefix, nodeKind]
  have hTop : V ⟨1, by dsimp only [totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega⟩ = true := by
    obtain ⟨_, _, e⟩ := hFixed ⟨1, _⟩ 0 0 (by simp [nodeKind]); rw [e, hBot]; rfl
  have hAOut : V ⟨aOutNode s, aOutNode_lt R instSize s⟩ = evalImpCircAOut hs h8s x z := by
    dsimp only [V, evalDagVal, evalImpCircAOut]
    have hlt : aOutNode s < 2 + 2 * s := by dsimp only [aOutNode]; omega
    rw [evalDagPrefix_getD_lt _ _ _ _ _ _ _ _ _ _ (aOutNode_lt R instSize s),
      ← evalDagPrefix_getD_lt R instSize s n hs h8s x y z wB hlt,
      evalDagPrefix_eq_impCircA _ _ _ _ _ _ _ _ _ _ (2 + 2 * s) (Nat.le_refl _)]
  have hU : ∀ k : Fin instSize, V ⟨uNode instSize s k.val, by dsimp only [uNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega⟩ = u k := fun k => by
    dsimp only [V, u, evalDagVal, evalFwdU]
    have huLt : uNode instSize s k.val < yBase instSize s := by dsimp only [uNode, yBase]; omega
    rw [evalDagPrefix_getD_lt _ _ _ _ _ _ _ _ _ _ (Nat.lt_of_lt_of_le huLt (by dsimp only [totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega)),
      ← evalDagPrefix_getD_lt R instSize s n hs h8s x y z wB huLt,
      evalDagPrefix_y_indep R instSize s n hs h8s x y (fun _ => false) z wB (yBase instSize s) (Nat.le_refl _)]
  have hY : ∀ j : Fin (R.outLen instSize), V ⟨yNode instSize s j.val, by dsimp only [yNode, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega⟩ = y j := fun j => by
    dsimp only [V]; rw [evalDagVal_eq_step]; dsimp only [evalDagPrefix]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [evalDagPrefix_length]),
      evalDagPrefix_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hnk : nodeKind R instSize s (yNode instSize s j.val) = .leaf := by
      dsimp only [nodeKind, yNode]
      simp only [show yBase instSize s + j.val ≠ 0 by dsimp only [yBase, fwdBase]; omega,
        show yBase instSize s + j.val ≠ 1 by dsimp only [yBase, fwdBase]; omega,
        show ¬ (yBase instSize s + j.val < aGateBase s) by dsimp only [yBase, fwdBase, aGateBase]; omega,
        show ¬ (yBase instSize s + j.val < fwdBase s) by dsimp only [yBase]; omega,
        show ¬ (yBase instSize s + j.val < yBase instSize s) by omega,
        show yBase instSize s + j.val < uNegBase R instSize s by dsimp only [uNegBase]; omega, ↓reduceIte]
    rw [hnk]
    dsimp only [yNode]
    simp only [show yBase instSize s + j.val ≠ 0 by dsimp only [yBase, fwdBase]; omega,
      show ¬ (yBase instSize s + j.val < aGateBase s) by dsimp only [yBase, fwdBase, aGateBase]; omega,
      show yBase instSize s + j.val < uNegBase R instSize s by dsimp only [uNegBase]; omega,
      show yBase instSize s ≤ yBase instSize s + j.val by omega, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
  have hUNeg : ∀ k : Fin instSize, V ⟨uNegNode R instSize s k.val, by dsimp only [uNegNode, totalNodes, pfBase, rBase, yNegBase]; omega⟩ = !(u k) := fun k => by
    have hnk : nodeKind R instSize s (uNegNode R instSize s k.val) = .fixed (uNode instSize s k.val) 0 := by
      dsimp only [nodeKind, uNegNode]
      simp only [show uNegBase R instSize s + k.val ≠ 0 by dsimp only [uNegBase, yBase, fwdBase]; omega,
        show uNegBase R instSize s + k.val ≠ 1 by dsimp only [uNegBase, yBase, fwdBase]; omega,
        show ¬ (uNegBase R instSize s + k.val < aGateBase s) by dsimp only [uNegBase, yBase, fwdBase, aGateBase]; omega,
        show ¬ (uNegBase R instSize s + k.val < fwdBase s) by dsimp only [uNegBase, yBase]; omega,
        show ¬ (uNegBase R instSize s + k.val < yBase instSize s) by dsimp only [uNegBase]; omega,
        show ¬ (uNegBase R instSize s + k.val < uNegBase R instSize s) by omega,
        show uNegBase R instSize s + k.val < yNegBase R instSize s by dsimp only [yNegBase]; omega, ↓reduceIte, Nat.add_sub_cancel_left]
    obtain ⟨_, _, e⟩ := hFixed ⟨uNegNode R instSize s k.val, by dsimp only [uNegNode, totalNodes, pfBase, rBase, yNegBase]; omega⟩ _ _ hnk
    rw [e, hU k, hBot, Bool.or_false]
  have hYNeg : ∀ j : Fin (R.outLen instSize), V ⟨yNegNode R instSize s j.val, by dsimp only [yNegNode, totalNodes, pfBase, rBase]; omega⟩ = !(y j) := fun j => by
    have hnk : nodeKind R instSize s (yNegNode R instSize s j.val) = .fixed (yNode instSize s j.val) 0 := by
      dsimp only [nodeKind, yNegNode]
      simp only [show yNegBase R instSize s + j.val ≠ 0 by dsimp only [yNegBase, uNegBase, yBase, fwdBase]; omega,
        show yNegBase R instSize s + j.val ≠ 1 by dsimp only [yNegBase, uNegBase, yBase, fwdBase]; omega,
        show ¬ (yNegBase R instSize s + j.val < aGateBase s) by dsimp only [yNegBase, uNegBase, yBase, fwdBase, aGateBase]; omega,
        show ¬ (yNegBase R instSize s + j.val < fwdBase s) by dsimp only [yNegBase, uNegBase, yBase]; omega,
        show ¬ (yNegBase R instSize s + j.val < yBase instSize s) by dsimp only [yNegBase, uNegBase]; omega,
        show ¬ (yNegBase R instSize s + j.val < uNegBase R instSize s) by dsimp only [yNegBase]; omega,
        show ¬ (yNegBase R instSize s + j.val < yNegBase R instSize s) by omega,
        show yNegBase R instSize s + j.val < rBase R instSize s by dsimp only [rBase]; omega, ↓reduceIte, Nat.add_sub_cancel_left]
    obtain ⟨_, _, e⟩ := hFixed ⟨yNegNode R instSize s j.val, by dsimp only [yNegNode, totalNodes, pfBase, rBase]; omega⟩ _ _ hnk
    rw [e, hY j, hBot, Bool.or_false]
  let rVals := evalInterpGates (concatAssign u y) (R.verifier instSize).gates []
  have hwfR := R.verifier_wf instSize
  have hWireR : ∀ (bound : Nat) (hble : bound ≤ (R.verifier instSize).gates.length)
      (w : InterpWire (instSize + R.outLen instSize)), w.valid bound = true →
      (∀ gi (hgi : gi < bound), V ⟨rGateOut R instSize s gi, by dsimp only [rGateOut, totalNodes, pfBase]; omega⟩ = rVals.getD gi false) →
      ∃ hlt : rWireNode R instSize s w < totalNodes R instSize s, V ⟨rWireNode R instSize s w, hlt⟩ = w.eval (concatAssign u y) rVals := fun bound hble w hw hPrev => by
    rcases w with b | ⟨v, sg⟩ | gi
    · cases b <;> [exact ⟨_, hBot⟩; exact ⟨_, hTop⟩]
    · by_cases hv : v.val < instSize
      · cases sg
        · refine ⟨by dsimp only [rWireNode]; simp only [hv, ↓reduceIte, Bool.false_eq_true, uNegNode, totalNodes, pfBase, rBase, yNegBase]; omega, ?_⟩
          dsimp only [rWireNode]; simp only [hv, ↓reduceIte, Bool.false_eq_true, InterpWire.eval, beq_false]; rw [hUNeg ⟨v.val, hv⟩, concatAssign_left u y v hv]
        · refine ⟨by dsimp only [rWireNode]; simp only [hv, ↓reduceIte, uNode, totalNodes, pfBase, rBase, yNegBase, uNegBase, yBase, fwdBase]; omega, ?_⟩
          dsimp only [rWireNode]; simp only [hv, ↓reduceIte, InterpWire.eval, beq_true]; rw [hU ⟨v.val, hv⟩, concatAssign_left u y v hv]
      · cases sg
        · refine ⟨by dsimp only [rWireNode]; simp only [hv, ↓reduceIte, Bool.false_eq_true, yNegNode, totalNodes, pfBase, rBase]; omega, ?_⟩
          dsimp only [rWireNode]; simp only [hv, ↓reduceIte, Bool.false_eq_true, InterpWire.eval, beq_false]; rw [hYNeg ⟨v.val - instSize, by omega⟩, concatAssign_right u y v (by omega)]
        · refine ⟨by dsimp only [rWireNode]; simp only [hv, ↓reduceIte, yNode, totalNodes, pfBase, rBase, yNegBase, uNegBase]; omega, ?_⟩
          dsimp only [rWireNode]; simp only [hv, ↓reduceIte, InterpWire.eval, beq_true]; rw [hY ⟨v.val - instSize, by omega⟩, concatAssign_right u y v (by omega)]
    · have hgi : gi < bound := of_decide_eq_true hw
      exact ⟨by dsimp only [rWireNode, rGateOut, totalNodes, pfBase]; omega, hPrev gi hgi⟩
  have hRGate : ∀ (bound : Nat) (hble : bound ≤ (R.verifier instSize).gates.length),
      ∀ gi (hgi : gi < bound), V ⟨rGateOut R instSize s gi, by dsimp only [rGateOut, totalNodes, pfBase]; omega⟩ = rVals.getD gi false := by
    intro bound; induction bound with
    | zero => intro _ _ h; omega
    | succ k ih =>
        intro hk gi hgi
        by_cases hlt : gi < k; · exact ih (Nat.le_of_lt hk) gi hlt
        have heq : gi = k := by omega
        subst heq
        have hPrev := ih (Nat.le_of_lt hk)
        have hgt : ((R.verifier instSize).gates.getD gi (.not (.const false))).valid gi = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hwfR.2 gi hk
        have hValsAt : rVals.getD gi false = ((R.verifier instSize).gates.getD gi (.not (.const false))).eval (concatAssign u y) rVals := by
          dsimp only [rVals]
          have hPref : ∀ (gs : List (InterpGate (instSize + R.outLen instSize))) (acc : List Bool)
              (w : InterpWire (instSize + R.outLen instSize)), w.valid acc.length = true →
              w.eval (concatAssign u y) (evalInterpGates (concatAssign u y) gs acc) = w.eval (concatAssign u y) acc := by
            intro gs
            induction gs with
            | nil => intro acc w _; rfl
            | cons g' rest ihg =>
                intro acc w hw
                change w.eval (concatAssign u y) (evalInterpGates (concatAssign u y) rest (acc ++ [g'.eval (concatAssign u y) acc])) = _
                rw [ihg _ w (InterpWire.valid_mono (by simp) hw)]
                rcases w with b | ⟨v, sg⟩ | idx
                · rfl
                · rfl
                · have hidx : idx < acc.length := of_decide_eq_true hw
                  dsimp only [InterpWire.eval]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx, ← List.getD_eq_getElem?_getD]
          have hSplit : (R.verifier instSize).gates =
              (R.verifier instSize).gates.take gi ++ [(R.verifier instSize).gates[gi]'hk] ++ (R.verifier instSize).gates.drop (gi + 1) := by
            conv_lhs => rw [← List.take_append_drop gi (R.verifier instSize).gates]
            rw [List.drop_eq_getElem_cons hk, List.append_assoc, List.singleton_append]
          have hlenT : (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) []).length = gi := by
            rw [evalInterpGates_length, List.length_nil, Nat.zero_add, List.length_take]; omega
          have hEvalAt : (evalInterpGates (concatAssign u y) (R.verifier instSize).gates []).getD gi false =
              ((R.verifier instSize).gates[gi]'hk).eval (concatAssign u y)
                (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) []) := by
            conv_lhs => rw [hSplit, evalInterpGates_append, evalInterpGates_append]
            have h1 : evalInterpGates (concatAssign u y) [(R.verifier instSize).gates[gi]'hk]
                (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) []) =
                evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) [] ++
                  [((R.verifier instSize).gates[gi]'hk).eval (concatAssign u y)
                    (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) [])] := rfl
            rw [h1]
            have hpre := hPref ((R.verifier instSize).gates.drop (gi + 1))
              (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) [] ++
                [((R.verifier instSize).gates[gi]'hk).eval (concatAssign u y)
                  (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) [])])
              (.gate gi) (by simp only [InterpWire.valid, List.length_append, List.length_singleton, hlenT]; exact decide_eq_true (Nat.lt_succ_self gi))
            dsimp only [InterpWire.eval] at hpre
            rw [hpre, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlenT),
              hlenT, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hEvalAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          have hVT : ∀ w : InterpWire (instSize + R.outLen instSize), w.valid gi = true →
              w.eval (concatAssign u y) (evalInterpGates (concatAssign u y) ((R.verifier instSize).gates.take gi) []) =
                w.eval (concatAssign u y) (evalInterpGates (concatAssign u y) (R.verifier instSize).gates []) := fun w hw => by
            conv_rhs => rw [(List.take_append_drop gi (R.verifier instSize).gates).symm, evalInterpGates_append]
            exact (hPref _ _ w (by rw [hlenT]; exact hw)).symm
          have hgiV := hwfR.2 gi hk
          cases hG : (R.verifier instSize).gates[gi]'hk with
          | not w => rw [hG] at hgiV; simp only [InterpGate.eval]; rw [hVT w hgiV]
          | and lw rw_ => rw [hG] at hgiV; have hw := Bool.and_eq_true_iff.mp hgiV; simp only [InterpGate.eval]; rw [hVT lw hw.1, hVT rw_ hw.2]
          | or lw rw_ => rw [hG] at hgiV; have hw := Bool.and_eq_true_iff.mp hgiV; simp only [InterpGate.eval]; rw [hVT lw hw.1, hVT rw_ hw.2]
        rw [hValsAt]
        have hNodeR : ∀ sub : Nat, sub < 3 → nodeKind R instSize s (rBase R instSize s + 3 * gi + sub) =
            match (R.verifier instSize).gates.getD gi (.not (.const false)) with
            | .not w => if sub = 0 then .fixed (rWireNode R instSize s w) 0 else if sub = 1 then .fixed 1 (rBase R instSize s + 3 * gi) else .fixed 1 (rBase R instSize s + 3 * gi + 1)
            | .and l r =>
                if sub = 0 then .fixed (rWireNode R instSize s r) 0
                else if sub = 1 then .fixed (rWireNode R instSize s l) (rBase R instSize s + 3 * gi)
                else .fixed (rBase R instSize s + 3 * gi + 1) 0
            | .or l r =>
                if sub = 0 then .fixed (rWireNode R instSize s l) 0
                else if sub = 1 then .fixed (rBase R instSize s + 3 * gi) (rWireNode R instSize s r)
                else .fixed 1 (rBase R instSize s + 3 * gi + 1) := fun sub hsub => by
          dsimp only [nodeKind]
          have hdiv : (rBase R instSize s + 3 * gi + sub - rBase R instSize s) / 3 = gi := by omega
          have hmod : (rBase R instSize s + 3 * gi + sub - rBase R instSize s) % 3 = sub := by omega
          simp only [show rBase R instSize s + 3 * gi + sub ≠ 0 by dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase]; omega,
            show rBase R instSize s + 3 * gi + sub ≠ 1 by dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase]; omega,
            show ¬ (rBase R instSize s + 3 * gi + sub < aGateBase s) by dsimp only [rBase, yNegBase, uNegBase, yBase, fwdBase, aGateBase]; omega,
            show ¬ (rBase R instSize s + 3 * gi + sub < fwdBase s) by dsimp only [rBase, yNegBase, uNegBase, yBase]; omega,
            show ¬ (rBase R instSize s + 3 * gi + sub < yBase instSize s) by dsimp only [rBase, yNegBase, uNegBase]; omega,
            show ¬ (rBase R instSize s + 3 * gi + sub < uNegBase R instSize s) by dsimp only [rBase, yNegBase]; omega,
            show ¬ (rBase R instSize s + 3 * gi + sub < yNegBase R instSize s) by dsimp only [rBase]; omega,
            show ¬ (rBase R instSize s + 3 * gi + sub < rBase R instSize s) by omega,
            show rBase R instSize s + 3 * gi + sub < pfBase R instSize s by dsimp only [pfBase]; omega,
            ↓reduceIte, hdiv, hmod]
        cases hgDef : (R.verifier instSize).gates.getD gi (.not (.const false)) with
        | not w =>
            rw [hgDef] at hgt; obtain ⟨_, hwEv⟩ := hWireR gi (Nat.le_of_lt hk) w hgt hPrev
            have hn0 := hNodeR 0 (by decide); rw [hgDef] at hn0; simp only [↓reduceIte] at hn0
            have hn1 := hNodeR 1 (by decide); rw [hgDef] at hn1; simp only [show ¬(1=0) by decide, ↓reduceIte] at hn1
            have hn2 := hNodeR 2 (by decide); rw [hgDef] at hn2; simp only [show ¬(2=0) by decide, show ¬(2=1) by decide, ↓reduceIte] at hn2
            obtain ⟨_, _, e0⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 0, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn0
            obtain ⟨_, _, e1⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 1, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn1
            obtain ⟨_, _, e2⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 2, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn2
            dsimp only [rGateOut, InterpGate.eval]
            rw [e2, hTop, e1, hTop, show (⟨rBase R instSize s + 3 * gi, _⟩ : Fin _) = ⟨rBase R instSize s + 3 * gi + 0, _⟩ from rfl, e0, hwEv, hBot]
            cases w.eval (concatAssign u y) rVals <;> rfl
        | and lw rw_ =>
            rw [hgDef] at hgt; simp only [InterpGate.valid, Bool.and_eq_true] at hgt
            obtain ⟨_, hlEv⟩ := hWireR gi (Nat.le_of_lt hk) lw hgt.1 hPrev
            obtain ⟨_, hrEv⟩ := hWireR gi (Nat.le_of_lt hk) rw_ hgt.2 hPrev
            have hn0 := hNodeR 0 (by decide); rw [hgDef] at hn0; simp only [↓reduceIte] at hn0
            have hn1 := hNodeR 1 (by decide); rw [hgDef] at hn1; simp only [show ¬(1=0) by decide, ↓reduceIte] at hn1
            have hn2 := hNodeR 2 (by decide); rw [hgDef] at hn2; simp only [show ¬(2=0) by decide, show ¬(2=1) by decide, ↓reduceIte] at hn2
            obtain ⟨_, _, e0⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 0, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn0
            obtain ⟨_, _, e1⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 1, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn1
            obtain ⟨_, _, e2⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 2, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn2
            dsimp only [rGateOut, InterpGate.eval]
            rw [e2, e1, hlEv, show (⟨rBase R instSize s + 3 * gi, _⟩ : Fin _) = ⟨rBase R instSize s + 3 * gi + 0, _⟩ from rfl, e0, hrEv, hBot]
            cases lw.eval (concatAssign u y) rVals <;> cases rw_.eval (concatAssign u y) rVals <;> rfl
        | or lw rw_ =>
            rw [hgDef] at hgt; simp only [InterpGate.valid, Bool.and_eq_true] at hgt
            obtain ⟨_, hlEv⟩ := hWireR gi (Nat.le_of_lt hk) lw hgt.1 hPrev
            obtain ⟨_, hrEv⟩ := hWireR gi (Nat.le_of_lt hk) rw_ hgt.2 hPrev
            have hn0 := hNodeR 0 (by decide); rw [hgDef] at hn0; simp only [↓reduceIte] at hn0
            have hn1 := hNodeR 1 (by decide); rw [hgDef] at hn1; simp only [show ¬(1=0) by decide, ↓reduceIte] at hn1
            have hn2 := hNodeR 2 (by decide); rw [hgDef] at hn2; simp only [show ¬(2=0) by decide, show ¬(2=1) by decide, ↓reduceIte] at hn2
            obtain ⟨_, _, e0⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 0, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn0
            obtain ⟨_, _, e1⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 1, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn1
            obtain ⟨_, _, e2⟩ := hFixed ⟨rBase R instSize s + 3 * gi + 2, by dsimp only [totalNodes, pfBase]; omega⟩ _ _ hn2
            dsimp only [rGateOut, InterpGate.eval]
            rw [e2, hTop, e1, show (⟨rBase R instSize s + 3 * gi, _⟩ : Fin _) = ⟨rBase R instSize s + 3 * gi + 0, _⟩ from rfl, e0, hlEv, hrEv, hBot]
            cases lw.eval (concatAssign u y) rVals <;> cases rw_.eval (concatAssign u y) rVals <;> rfl
  obtain ⟨_, hROut⟩ := hWireR (R.verifier instSize).gates.length (Nat.le_refl _) (R.verifier instSize).output hwfR.1 (hRGate _ (Nat.le_refl _))
  exact ⟨hBot, hAOut, hROut⟩

/-- Unconditional disjointness of `mkVerifierA` and `mkVerifierB`. -/
theorem mkVerifierAB_disjoint (R : CircuitTFNP) (instSize s n : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n)
    (x : Assignment s) (wB : Assignment (witLenB R instSize s)) (z : Assignment n)
    (hA : (mkVerifierA s n hs h8s).eval (concatAssign x z) = true)
    (hB : (mkVerifierB R instSize s n hs h8s).eval (concatAssign wB z) = true) : False := by
  rw [mkVerifierA_eval] at hA; rw [mkVerifierB_eval] at hB
  let u := evalFwdU R instSize s n hs h8s x z wB
  obtain ⟨y, hy⟩ := R.total_fixed_len u
  have hVerR : (R.verifier instSize).eval (concatAssign u y) = true := (R.verifier_spec u y).mpr hy
  let V := evalDagVal R instSize s n hs h8s x y z wB; let a := concatAssign wB z
  obtain ⟨hBot, hAOut, hROut⟩ := evalDagVal_anchor_specs R instSize s n hs h8s x wB y z
  dsimp only [verifierBSpec] at hB; rw [Bool.and_eq_true, List.all_eq_true] at hB
  obtain ⟨hSteps, hFinal⟩ := hB
  have hTpos : 0 < dagBudgetConst * (s * s) := by have := Nat.mul_pos hs hs; dsimp only [dagBudgetConst]; omega
  have hLineTrue : ∀ (t : Nat) (ht : t < dagBudgetConst * (s * s)),
      evalMaskVal V (fun k => (stepMaskWire R instSize s n t 0 ht (by decide) k).eval a []) = true := by
    intro t; induction t using Nat.strong_induction_on with
    | h t ih =>
        intro ht; have hst := hSteps ⟨t, ht⟩ (List.mem_finRange _); dsimp only [stepOKSpec] at hst
        have hEqMV : ∀ (p q : Fin (totalNodes R instSize s) → InterpWire (witLenB R instSize s + n)),
            eqMaskSpec p q a = true → evalMaskVal V (fun k => (p k).eval a []) = evalMaskVal V (fun k => (q k).eval a []) := fun p q heq => by
          dsimp only [eqMaskSpec] at heq; rw [List.all_eq_true] at heq
          have : (fun k => (p k).eval a []) = (fun k => (q k).eval a []) := funext fun k => beq_iff_eq.mp (heq k (List.mem_finRange k))
          rw [this]
        simp only [Bool.or_eq_true] at hst
        rcases hst with hAxK | hAxS | hAxDN | hMP | hARule | hRRule
        · rw [Bool.and_eq_true] at hAxK
          rw [isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxK.1, isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxK.2]
          cases evalMaskVal V (fun k => (stepMaskWire R instSize s n t 1 ht (by decide) k).eval a []) <;>
            cases evalMaskVal V (fun k => (stepMaskWire R instSize s n t 2 ht (by decide) k).eval a []) <;> rfl
        · simp only [Bool.and_eq_true] at hAxS
          rw [isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxS.1, isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxS.2.1,
            isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxS.2.2.1, isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxS.2.2.2.1,
            isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxS.2.2.2.2.1, isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxS.2.2.2.2.2]
          cases evalMaskVal V (fun k => (stepMaskWire R instSize s n t 1 ht (by decide) k).eval a []) <;>
            cases evalMaskVal V (fun k => (stepMaskWire R instSize s n t 2 ht (by decide) k).eval a []) <;>
            cases evalMaskVal V (fun k => (stepMaskWire R instSize s n t 3 ht (by decide) k).eval a []) <;> rfl
        · simp only [Bool.and_eq_true] at hAxDN
          have e0 : evalMaskVal V (fun k => (constMaskWire (witLenB R instSize s + n) (totalNodes R instSize s) 0 k).eval a []) = false := by
            change evalMaskVal V (fun k => decide (k.val = 0)) = false
            rw [evalMaskVal_const V 0 (botNode_lt R instSize s)]; exact hBot
          rw [isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxDN.1,
            isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxDN.2.1,
            isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hAxDN.2.2, e0]
          cases evalMaskVal V (fun k => (stepMaskWire R instSize s n t 1 ht (by decide) k).eval a []) <;> rfl
        · simp only [Bool.and_eq_true, List.any_eq_true] at hMP
          have eImp := isImpSpec_sound R instSize s n hs h8s x y z wB _ _ _ hMP.1
          obtain ⟨i, _, hiEq⟩ := hMP.2.1; obtain ⟨j, _, hjEq⟩ := hMP.2.2
          have hAnt := (hEqMV _ _ hiEq).symm.trans (ih i.val i.isLt (Nat.lt_trans i.isLt ht))
          have hImpT := (hEqMV _ _ hjEq).symm.trans (ih j.val j.isLt (Nat.lt_trans j.isLt ht))
          rw [eImp, hAnt] at hImpT; simpa using hImpT
        · rw [hEqMV _ _ hARule]
          change evalMaskVal V (fun k => decide (k.val = aOutNode s)) = true
          rw [evalMaskVal_const V (aOutNode s) (aOutNode_lt R instSize s)]; exact hAOut.trans hA
        · rw [hEqMV _ _ hRRule]
          change evalMaskVal V (fun k => decide (k.val = rNodeIdx R instSize s)) = true
          rw [evalMaskVal_const V (rNodeIdx R instSize s) (rNodeIdx_lt R instSize s)]; exact hROut.trans hVerR
  have hLast := hLineTrue (dagBudgetConst * (s * s) - 1) (by omega)
  dsimp only [eqMaskSpec] at hFinal; rw [List.all_eq_true] at hFinal
  have hMaskEq : (fun k => (stepMaskWire R instSize s n (dagBudgetConst * (s * s) - 1) 0 (by omega) (by decide) k).eval a []) =
      (fun k : Fin (totalNodes R instSize s) => decide (k.val = 0)) :=
    funext fun k => beq_iff_eq.mp (hFinal k (List.mem_finRange k))
  rw [hMaskEq, evalMaskVal_const V 0 (botNode_lt R instSize s)] at hLast
  have hBot' : V ⟨0, botNode_lt R instSize s⟩ = false := hBot
  rw [hBot'] at hLast; cases hLast

end DagLayout

/-- Constant-false `InterpCircuit n` used on inactive slice lengths `n < 32`. -/
def constFalseCircuit (n : Nat) : InterpCircuit n := { gates := [], output := .const false }
/-- `constFalseCircuit n` is well-formed. -/
theorem constFalseCircuit_wf (n : Nat) : (constFalseCircuit n).WellFormed := ⟨rfl, fun _ hi => by cases hi⟩

/-- Witness length for `verifierB` at slice `n` (`0` when `n < 32`). -/
def concreteWitLenB (R : CircuitTFNP) (n : Nat) : Nat :=
  if n < 32 then 0 else DagLayout.witLenB R (sliceParams n).1 (sliceParams n).2

/-- Casts an `InterpCircuit` along an input-length equality. -/
def castInterpCircuit {m n : Nat} (h : m = n) (C : InterpCircuit m) : InterpCircuit n := h ▸ C

/-- Casting an `InterpCircuit` along an input-length equality preserves well-formedness. -/
theorem castInterpCircuit_wf {m n : Nat} (h : m = n) {C : InterpCircuit m} (hwf : C.WellFormed) :
    (castInterpCircuit h C).WellFormed := by subst h; exact hwf

/-- Evaluating a cast circuit equals evaluating the original circuit on the cast assignment. -/
theorem castInterpCircuit_eval {m n : Nat} (h : m = n) (C : InterpCircuit m) (a : Assignment n) :
    (castInterpCircuit h C).eval a = C.eval (fun i => a ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- **Concrete Canonical Disjoint `NP`-Pair for `⟨EF, R⟩` (`concreteEFTFNPCanonPair R`):**
- On inactive lengths `n < 32`, both verifiers reject identically.
- On active lengths `n ≥ 32`, `(instSize, s) := sliceParams n` (`s ≥ 1`, `8 * s^2 ≤ n`):
  - `verifierA n` evaluates the `z`-encoded `s`-gate implication circuit `C_A(x)`;
  - `verifierB n` checks a Hilbert-style implication-DAG `⟨EF, R⟩`-refutation deriving `⊥` from
    `C_A(x)` and `R.verifier instSize (u, y)`. -/
def concreteEFTFNPCanonPair (R : CircuitTFNP) :
    BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair where
  witnessLenA n := (sliceParams n).2
  witnessLenB n := concreteWitLenB R n
  verifierA n :=
    if h : n < 32 then castInterpCircuit (by rw [sliceParams_lt h]) (constFalseCircuit (0 + n))
    else DagLayout.mkVerifierA (sliceParams n).2 n (sliceParams_pos h) (sliceParams_bounds n).2.2
  verifierB n :=
    if h : n < 32 then castInterpCircuit (by simp [concreteWitLenB, h]) (constFalseCircuit (0 + n))
    else castInterpCircuit (by simp [concreteWitLenB, h])
      (DagLayout.mkVerifierB R (sliceParams n).1 (sliceParams n).2 n (sliceParams_pos h) (sliceParams_bounds n).2.2)
  wfA n := by
    by_cases h : n < 32
    · simp only [h, ↓reduceDIte]; exact castInterpCircuit_wf _ (constFalseCircuit_wf _)
    · simp only [h, ↓reduceDIte]; exact DagLayout.mkVerifierA_wf _ _ _ _
  wfB n := by
    by_cases h : n < 32
    · simp only [h, ↓reduceDIte]; exact castInterpCircuit_wf _ (constFalseCircuit_wf _)
    · simp only [h, ↓reduceDIte]; exact castInterpCircuit_wf _ (DagLayout.mkVerifierB_wf R _ _ _ _ _)
  disjoint n x y z h := by
    obtain ⟨hA, hB⟩ := h
    by_cases hn : n < 32
    · simp only [hn, ↓reduceDIte] at hA
      rw [castInterpCircuit_eval] at hA
      simp [constFalseCircuit, InterpCircuit.eval, InterpWire.eval] at hA
    · simp only [hn, ↓reduceDIte] at hA hB
      rw [castInterpCircuit_eval] at hB
      have hwb : concreteWitLenB R n = DagLayout.witLenB R (sliceParams n).1 (sliceParams n).2 := by simp [concreteWitLenB, hn]
      let y' : Assignment (DagLayout.witLenB R (sliceParams n).1 (sliceParams n).2) := fun i => y ⟨i.val, by omega⟩
      have hEqAssign : (fun i : Fin (DagLayout.witLenB R (sliceParams n).1 (sliceParams n).2 + n) =>
          concatAssign y z ⟨i.val, (by simp [concreteWitLenB, hn] : DagLayout.witLenB R (sliceParams n).1 (sliceParams n).2 + n = concreteWitLenB R n + n) ▸ i.isLt⟩) =
          concatAssign y' z := by
        funext i; by_cases hi : i.val < DagLayout.witLenB R (sliceParams n).1 (sliceParams n).2
        · rw [concatAssign_left y' z i hi, concatAssign_left y z _ (by dsimp; omega)]
        · rw [concatAssign_right y' z i (by omega), concatAssign_right y z _ (by dsimp; omega)]
          congr 1; apply Fin.ext; dsimp; omega
      rw [hEqAssign] at hB
      exact DagLayout.mkVerifierAB_disjoint R (sliceParams n).1 (sliceParams n).2 n (sliceParams_pos hn) (sliceParams_bounds n).2.2 x y' z hA hB



/-! ## Section 3: Unconditional Polynomial Reflection (`poly_reflection`)

We construct polynomial-size `⟨EF, R⟩`-refutations of `((concreteEFTFNPCanonPair R).splitCNF n).toCNF`
for every slice length `n` with zero uninstantiated hypotheses. -/

namespace Reflection

/-- Monotonicity relation between `EFBuilder` states: `b2` preserves all derived lines of `b1`. -/
def Extends {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b1 b2 : EFBuilder hyps extDefs) : Prop :=
  ∀ k χ, b1.HasLine k χ → b2.HasLine k χ

/-- Reflexivity of `EFBuilder` extension `Extends`. -/
theorem Extends.refl {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) : Extends b b := fun _ _ h => h

/-- Transitivity of `EFBuilder` extension `Extends`. -/
theorem Extends.trans {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    {b1 b2 b3 : EFBuilder hyps extDefs} (h1 : Extends b1 b2) (h2 : Extends b2 b3) : Extends b1 b3 :=
  fun k χ h => h2 k χ (h1 k χ h)

/-- `b` contains a derived line proving `φ`. -/
def Derives {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : Prop :=
  ∃ i, b.HasLine i φ

/-- Derived lines are preserved under `EFBuilder` extension. -/
theorem Derives.mono {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    {b1 b2 : EFBuilder hyps extDefs} {φ : FregeFormula (n + m)}
    (he : Extends b1 b2) (h : Derives b1 φ) : Derives b2 φ :=
  let ⟨i, hi⟩ := h; ⟨i, he i φ hi⟩

/-- Existential flat-cost derivation step extending `b0` by at most `cost` steps to derive `φ`. -/
abbrev Step {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    (b0 : EFBuilder hyps extDefs) (cost : Nat) (φ : FregeFormula (n + m)) : Prop :=
  ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + cost ∧ Derives b φ

private theorem ofBRes {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}
    {b0 : EFBuilder hyps extDefs} {φ : FregeFormula (n + m)} {c : Nat}
    (r : BRes b0 φ c) : Step b0 c φ :=
  ⟨r.b, r.mono, r.len_le, ⟨r.idx, r.has⟩⟩

/-! ### 3.0 Flat `Prop`-Level Hilbert Combinators -/

section FlatRules
variable {n m : Nat} {hyps : List (FregeFormula n)} {extDefs : List (FregeFormula (n + m))}

/-- `Prop`-level Hilbert `K` axiom step (`φ → ψ → φ`, cost `1`). -/
theorem dAxK (b : EFBuilder hyps extDefs) (φ ψ : FregeFormula (n + m)) : Step b 1 (.imp φ (.imp ψ φ)) := ofBRes (bAxK b φ ψ)
/-- `Prop`-level Hilbert `S` axiom step (`(φ → ψ → χ) → (φ → ψ) → (φ → χ)`, cost `1`). -/
theorem dAxS (b : EFBuilder hyps extDefs) (φ ψ χ : FregeFormula (n + m)) : Step b 1 (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ))) := ofBRes (bAxS b φ ψ χ)
/-- `Prop`-level double-negation elimination axiom step (`¬¬φ → φ`, cost `1`). -/
theorem dAxDN (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : Step b 1 (.imp φ.neg.neg φ) := ofBRes (bAxDN b φ)
/-- `Prop`-level modus ponens step (cost `1`). -/
theorem dMP (b : EFBuilder hyps extDefs) {φ ψ : FregeFormula (n + m)} (h1 : Derives b φ) (h2 : Derives b (.imp φ ψ)) : Step b 1 ψ := by
  obtain ⟨_, hi⟩ := h1; obtain ⟨_, hj⟩ := h2; exact ofBRes (bMP b hi hj)
/-- `Prop`-level identity tautology `φ → φ` (cost `5`). -/
theorem dId (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : Step b 5 (.imp φ φ) := ofBRes (bId b φ)
/-- `Prop`-level derivation of `fregeTop` (`⊥ → ⊥`, cost `5`). -/
theorem dTop (b : EFBuilder hyps extDefs) : Step b 5 fregeTop := ofBRes (bTop b)
/-- `Prop`-level weakening: derives `ψ → φ` from `φ` (cost `2`). -/
theorem dWeaken (b : EFBuilder hyps extDefs) {φ : FregeFormula (n + m)} (h : Derives b φ) (ψ : FregeFormula (n + m)) : Step b 2 (.imp ψ φ) := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bWeakenImp b hi ψ)
/-- `Prop`-level guarded modus ponens under hypothesis `φ` (cost `3`). -/
theorem dImpMP (b : EFBuilder hyps extDefs) {φ ψ χ : FregeFormula (n + m)} (h1 : Derives b (.imp φ (.imp ψ χ))) (h2 : Derives b (.imp φ ψ)) : Step b 3 (.imp φ χ) := by
  obtain ⟨_, hi⟩ := h1; obtain ⟨_, hj⟩ := h2; exact ofBRes (bImpMP b hj hi)
/-- `Prop`-level implication syllogism (cost `5`). -/
theorem dSyll (b : EFBuilder hyps extDefs) {φ ψ χ : FregeFormula (n + m)} (h1 : Derives b (.imp φ ψ)) (h2 : Derives b (.imp ψ χ)) : Step b 5 (.imp φ χ) := by
  obtain ⟨_, hi⟩ := h1; obtain ⟨_, hj⟩ := h2; exact ofBRes (bSyll b hi hj)
/-- `Prop`-level ex falso quodlibet `⊥ → φ` (cost `5`). -/
theorem dExFalso (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : Step b 7 (.imp .falsum φ) := ofBRes (bExFalso b φ)
private theorem dNotToImp (b : EFBuilder hyps extDefs) {φ : FregeFormula (n + m)} (h : Derives b φ.neg) (ψ : FregeFormula (n + m)) : Step b 12 (.imp φ ψ) := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bNotToImp b hi ψ)
private theorem dDN (b : EFBuilder hyps extDefs) {φ : FregeFormula (n + m)} (h : Derives b φ.neg.neg) : Step b 2 φ := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bDN b hi)
/-- `Prop`-level argument swap deriving `ψ → φ → χ` from `φ → ψ → χ` (cost `11`). -/
theorem dSwap (b : EFBuilder hyps extDefs) {φ ψ χ : FregeFormula (n + m)} (h : Derives b (.imp φ (.imp ψ χ))) : Step b 13 (.imp ψ (.imp φ χ)) := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bSwapImp b hi)
/-- `Prop`-level double-negation introduction `φ → ¬¬φ` (cost `17`). -/
theorem dDNI (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) : Step b 19 (.imp φ φ.neg.neg) := ofBRes (bDNI b φ)
private theorem dContrapos (b : EFBuilder hyps extDefs) {φ ψ : FregeFormula (n + m)} (h : Derives b (.imp φ ψ)) : Step b 21 (.imp ψ.neg φ.neg) := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bContrapos b hi)
/-- `Prop`-level left conjunction elimination from `fregeAnd φ ψ` (cost `50`). -/
theorem dAndElimL (b : EFBuilder hyps extDefs) {φ ψ : FregeFormula (n + m)} (h : Derives b (fregeAnd φ ψ)) : Step b 75 φ := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bAndElimL b hi)
/-- `Prop`-level right conjunction elimination from `fregeAnd φ ψ` (cost `50`). -/
theorem dAndElimR (b : EFBuilder hyps extDefs) {φ ψ : FregeFormula (n + m)} (h : Derives b (fregeAnd φ ψ)) : Step b 26 ψ := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bAndElimR b hi)
private theorem dAndIntro (b : EFBuilder hyps extDefs) {φ ψ : FregeFormula (n + m)} (h1 : Derives b φ) (h2 : Derives b ψ) : Step b 46 (fregeAnd φ ψ) := by
  obtain ⟨_, hi⟩ := h1; obtain ⟨_, hj⟩ := h2; exact ofBRes (bAndIntro b hi hj)
private theorem dOrIntroL (b : EFBuilder hyps extDefs) {φ : FregeFormula (n + m)} (h : Derives b φ) (ψ : FregeFormula (n + m)) : Step b 35 (fregeOr φ ψ) := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bOrIntroL b hi ψ)
private theorem dOrIntroR (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + m)) {ψ : FregeFormula (n + m)} (h : Derives b ψ) : Step b 2 (fregeOr φ ψ) := by
  obtain ⟨_, hi⟩ := h; exact ofBRes (bOrIntroR b φ hi)
private theorem dOrElim (b : EFBuilder hyps extDefs) {φ ψ χ : FregeFormula (n + m)}
    (hOr : Derives b (fregeOr φ ψ)) (hA : Derives b (.imp φ χ)) (hB : Derives b (.imp ψ χ)) : Step b 42 χ := by
  obtain ⟨_, h1⟩ := hOr; obtain ⟨_, h2⟩ := hA; obtain ⟨_, h3⟩ := hB; exact ofBRes (bOrElim b h1 h2 h3)

/-- `Prop`-level implication composition axiom `(B → C) → (A → B) → (A → C)` (cost `25`). -/
theorem dComp3 (b0 : EFBuilder hyps extDefs) (A B C : FregeFormula (n + m)) :
    Step b0 7 (.imp (.imp B C) (.imp (.imp A B) (.imp A C))) := by
  obtain ⟨b1, e1, l1, h1⟩ := dAxK b0 (.imp B C) A
  obtain ⟨b2, e2, l2, h2⟩ := dAxS b1 A B C
  obtain ⟨b3, e3, l3, h3⟩ := dSyll b2 (h1.mono e2) h2
  exact ⟨b3, e1.trans (e2.trans e3), by omega, h3⟩

/-- `Prop`-level guarded syllogism under hypothesis `H` (cost `40`). -/
theorem dImpSyll (b0 : EFBuilder hyps extDefs) {H A B C : FregeFormula (n + m)}
    (h1 : Derives b0 (.imp H (.imp A B))) (h2 : Derives b0 (.imp H (.imp B C))) :
    Step b0 15 (.imp H (.imp A C)) := by
  obtain ⟨b1, e1, l1, hc⟩ := dComp3 b0 A B C
  obtain ⟨b2, e2, l2, h2c⟩ := dSyll b1 (h2.mono e1) hc
  obtain ⟨b3, e3, l3, hd⟩ := dImpMP b2 h2c ((h1.mono e1).mono e2)
  exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩

/-- `Prop`-level implicational left conjunction elimination `(A ∧ B) → A` (cost `100`). -/
theorem dAndElimLImp (b0 : EFBuilder hyps extDefs) (A B : FregeFormula (n + m)) :
    Step b0 45 (.imp (fregeAnd A B) A) := by
  obtain ⟨b1, e1, l1, hex⟩ := dExFalso b0 B.neg
  obtain ⟨b2, e2, l2, hc⟩ := dComp3 b1 A .falsum B.neg
  obtain ⟨b3, e3, l3, hna⟩ := dMP b2 (hex.mono e2) hc
  obtain ⟨b4, e4, l4, hcp⟩ := dContrapos b3 hna
  obtain ⟨b5, e5, l5, hdn⟩ := dAxDN b4 A
  obtain ⟨b6, e6, l6, hd⟩ := dSyll b5 (hcp.mono e5) hdn
  exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), by omega, hd⟩

/-- `Prop`-level implicational right conjunction elimination `(A ∧ B) → B` (cost `100`). -/
theorem dAndElimRImp (b0 : EFBuilder hyps extDefs) (A B : FregeFormula (n + m)) :
    Step b0 30 (.imp (fregeAnd A B) B) := by
  obtain ⟨b1, e1, l1, hk⟩ := dAxK b0 B.neg A
  obtain ⟨b2, e2, l2, hcp⟩ := dContrapos b1 hk
  obtain ⟨b3, e3, l3, hdn⟩ := dAxDN b2 B
  obtain ⟨b4, e4, l4, hd⟩ := dSyll b3 (hcp.mono e3) hdn
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)), by omega, hd⟩

/-- `Prop`-level implicational conjunction introduction `A → B → (A ∧ B)` (cost `150`). -/
theorem dAndIntroImp (b0 : EFBuilder hyps extDefs) (A B : FregeFormula (n + m)) :
    Step b0 95 (.imp A (.imp B (fregeAnd A B))) := by
  obtain ⟨b1, e1, l1, hi⟩ := dId b0 (.imp A B.neg)
  obtain ⟨b2, e2, l2, hsw⟩ := dSwap b1 hi
  obtain ⟨b3, e3, l3, hdn⟩ := dDNI b2 B
  obtain ⟨b4, e4, l4, hcp⟩ := dComp3 b3 (.imp A B.neg) B.neg .falsum
  obtain ⟨b5, e5, l5, hsw2⟩ := dSwap b4 hcp
  obtain ⟨b6, e6, l6, hs1⟩ := dSyll b5 (((hsw.mono e3).mono e4).mono e5) hsw2
  obtain ⟨b7, e7, l7, hc2⟩ := dComp3 b6 B B.neg.neg (fregeAnd A B)
  obtain ⟨b8, e8, l8, hsw3⟩ := dSwap b7 hc2
  obtain ⟨b9, e9, l9, hdb⟩ := dMP b8 (((((hdn.mono e4).mono e5).mono e6).mono e7).mono e8) hsw3
  obtain ⟨b10, e10, l10, hd⟩ := dSyll b9 (((hs1.mono e7).mono e8).mono e9) hdb
  exact ⟨b10, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10)))))))), by omega, hd⟩

/-- `Prop`-level guarded conjunction introduction under `H` (cost `160`). -/
theorem dImpAndIntro (b0 : EFBuilder hyps extDefs) {H A B : FregeFormula (n + m)}
    (hA : Derives b0 (.imp H A)) (hB : Derives b0 (.imp H B)) : Step b0 105 (.imp H (fregeAnd A B)) := by
  obtain ⟨b1, e1, l1, hi⟩ := dAndIntroImp b0 A B
  obtain ⟨b2, e2, l2, hs⟩ := dSyll b1 (hA.mono e1) hi
  obtain ⟨b3, e3, l3, hd⟩ := dImpMP b2 hs ((hB.mono e1).mono e2)
  exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩

/-- `Prop`-level guarded left conjunction elimination under `H` (cost `120`). -/
theorem dImpAndElimL (b0 : EFBuilder hyps extDefs) {H A B : FregeFormula (n + m)}
    (h : Derives b0 (.imp H (fregeAnd A B))) : Step b0 50 (.imp H A) := by
  obtain ⟨b1, e1, l1, hel⟩ := dAndElimLImp b0 A B
  obtain ⟨b2, e2, l2, hd⟩ := dSyll b1 (h.mono e1) hel
  exact ⟨b2, e1.trans e2, by omega, hd⟩

/-- `Prop`-level guarded right conjunction elimination under `H` (cost `120`). -/
theorem dImpAndElimR (b0 : EFBuilder hyps extDefs) {H A B : FregeFormula (n + m)}
    (h : Derives b0 (.imp H (fregeAnd A B))) : Step b0 35 (.imp H B) := by
  obtain ⟨b1, e1, l1, her⟩ := dAndElimRImp b0 A B
  obtain ⟨b2, e2, l2, hd⟩ := dSyll b1 (h.mono e1) her
  exact ⟨b2, e1.trans e2, by omega, hd⟩

/-- `Prop`-level reflexivity `fregeIff A A` (cost `40`). -/
theorem dIffRefl (b0 : EFBuilder hyps extDefs) (A : FregeFormula (n + m)) : Step b0 55 (fregeIff A A) := by
  obtain ⟨b1, e1, l1, hi⟩ := dId b0 A
  obtain ⟨b2, e2, l2, hd⟩ := dAndIntro b1 hi hi
  exact ⟨b2, e1.trans e2, by omega, hd⟩

/-- `Prop`-level biconditional introduction from both directions (cost `40`). -/
theorem dIffIntro (b0 : EFBuilder hyps extDefs) {A B : FregeFormula (n + m)}
    (h1 : Derives b0 (.imp A B)) (h2 : Derives b0 (.imp B A)) : Step b0 46 (fregeIff A B) := dAndIntro b0 h1 h2

/-- `Prop`-level forward direction `(A ↔ B) → (A → B)` (cost `75`). -/
theorem dIffMP (b0 : EFBuilder hyps extDefs) {A B : FregeFormula (n + m)}
    (h : Derives b0 (fregeIff A B)) : Step b0 75 (.imp A B) := dAndElimL b0 h

private theorem dIffMPR (b0 : EFBuilder hyps extDefs) {A B : FregeFormula (n + m)}
    (h : Derives b0 (fregeIff A B)) : Step b0 26 (.imp B A) := dAndElimR b0 h

/-- `Prop`-level symmetry of `fregeIff` (cost `150`). -/
theorem dIffSymm (b0 : EFBuilder hyps extDefs) {A B : FregeFormula (n + m)}
    (h : Derives b0 (fregeIff A B)) : Step b0 150 (fregeIff B A) := by
  obtain ⟨b1, e1, l1, h1⟩ := dIffMP b0 h
  obtain ⟨b2, e2, l2, h2⟩ := dIffMPR b1 (h.mono e1)
  obtain ⟨b3, e3, l3, hd⟩ := dIffIntro b2 h2 (h1.mono e2)
  exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩

/-- `Prop`-level transitivity of `fregeIff` (cost `260`). -/
theorem dIffTrans (b0 : EFBuilder hyps extDefs) {A B C : FregeFormula (n + m)}
    (h1 : Derives b0 (fregeIff A B)) (h2 : Derives b0 (fregeIff B C)) : Step b0 260 (fregeIff A C) := by
  obtain ⟨b1, e1, l1, ha1⟩ := dIffMP b0 h1
  obtain ⟨b2, e2, l2, ha2⟩ := dIffMP b1 (h2.mono e1)
  obtain ⟨b3, e3, l3, hab⟩ := dSyll b2 (ha1.mono e2) ha2
  obtain ⟨b4, e4, l4, hb2⟩ := dIffMPR b3 (((h2.mono e1).mono e2).mono e3)
  obtain ⟨b5, e5, l5, hb1⟩ := dIffMPR b4 ((((h1.mono e1).mono e2).mono e3).mono e4)
  obtain ⟨b6, e6, l6, hba⟩ := dSyll b5 (hb2.mono e5) hb1
  obtain ⟨b7, e7, l7, hd⟩ := dIffIntro b6 (((hab.mono e4).mono e5).mono e6) hba
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), by omega, hd⟩

private theorem dImpCongrDir (b0 : EFBuilder hyps extDefs) {H A A' B B' : FregeFormula (n + m)}
    (hA : Derives b0 (.imp H (.imp A' A))) (hB : Derives b0 (.imp H (.imp B B'))) :
    Step b0 60 (.imp H (.imp (.imp A B) (.imp A' B'))) := by
  obtain ⟨b1, e1, l1, hc1⟩ := dComp3 b0 A' A B
  obtain ⟨b2, e2, l2, hsw⟩ := dSwap b1 hc1
  obtain ⟨b3, e3, l3, h1⟩ := dSyll b2 ((hA.mono e1).mono e2) hsw
  obtain ⟨b4, e4, l4, hc2⟩ := dComp3 b3 A' B B'
  obtain ⟨b5, e5, l5, h2⟩ := dSyll b4 ((((hB.mono e1).mono e2).mono e3).mono e4) hc2
  obtain ⟨b6, e6, l6, hd⟩ := dImpSyll b5 ((h1.mono e4).mono e5) h2
  exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), by omega, hd⟩

/-- `Prop`-level guarded implication congruence under hypothesis `H` (cost `750`). -/
theorem dImpIffCongrImp (b0 : EFBuilder hyps extDefs) {H A A' B B' : FregeFormula (n + m)}
    (hA : Derives b0 (.imp H (fregeIff A A'))) (hB : Derives b0 (.imp H (fregeIff B B'))) :
    Step b0 400 (.imp H (fregeIff (.imp A B) (.imp A' B'))) := by
  obtain ⟨b1, e1, l1, ha1⟩ := dImpAndElimL b0 hA
  obtain ⟨b2, e2, l2, ha2⟩ := dImpAndElimR b1 (hA.mono e1)
  obtain ⟨b3, e3, l3, hb1⟩ := dImpAndElimL b2 ((hB.mono e1).mono e2)
  obtain ⟨b4, e4, l4, hb2⟩ := dImpAndElimR b3 (((hB.mono e1).mono e2).mono e3)
  obtain ⟨b5, e5, l5, hF⟩ := dImpCongrDir b4 ((ha2.mono e3).mono e4) (hb1.mono e4)
  obtain ⟨b6, e6, l6, hB'⟩ := dImpCongrDir b5 ((((ha1.mono e2).mono e3).mono e4).mono e5) (hb2.mono e5)
  obtain ⟨b7, e7, l7, hd⟩ := dImpAndIntro b6 (hF.mono e6) hB'
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), by omega, hd⟩

/-- `Prop`-level implication congruence for `fregeIff` (cost `750`). -/
theorem dIffCongrImp (b0 : EFBuilder hyps extDefs) {A A' B B' : FregeFormula (n + m)}
    (hA : Derives b0 (fregeIff A A')) (hB : Derives b0 (fregeIff B B')) :
    Step b0 415 (fregeIff (.imp A B) (.imp A' B')) := by
  obtain ⟨b1, e1, l1, ht⟩ := dTop b0
  obtain ⟨b2, e2, l2, h1⟩ := dWeaken b1 (hA.mono e1) fregeTop
  obtain ⟨b3, e3, l3, h2⟩ := dWeaken b2 ((hB.mono e1).mono e2) fregeTop
  obtain ⟨b4, e4, l4, hc⟩ := dImpIffCongrImp b3 (h1.mono e3) h2
  obtain ⟨b5, e5, l5, hd⟩ := dMP b4 (((ht.mono e2).mono e3).mono e4) hc
  exact ⟨b5, e1.trans (e2.trans (e3.trans (e4.trans e5))), by omega, hd⟩

/-- `Prop`-level negation congruence for `fregeIff` (cost `800`). -/
theorem dIffCongrNot (b0 : EFBuilder hyps extDefs) {A A' : FregeFormula (n + m)}
    (hA : Derives b0 (fregeIff A A')) : Step b0 475 (fregeIff A.neg A'.neg) := by
  obtain ⟨b1, e1, l1, hr⟩ := dIffRefl b0 .falsum
  obtain ⟨b2, e2, l2, hd⟩ := dIffCongrImp b1 (hA.mono e1) hr
  exact ⟨b2, e1.trans e2, by omega, hd⟩

/-- `Prop`-level disjunction congruence for `fregeIff` (cost `1600`). -/
theorem dIffCongrOr (b0 : EFBuilder hyps extDefs) {A A' B B' : FregeFormula (n + m)}
    (hA : Derives b0 (fregeIff A A')) (hB : Derives b0 (fregeIff B B')) :
    Step b0 900 (fregeIff (fregeOr A B) (fregeOr A' B')) := by
  obtain ⟨b1, e1, l1, hn⟩ := dIffCongrNot b0 hA
  obtain ⟨b2, e2, l2, hd⟩ := dIffCongrImp b1 hn (hB.mono e1)
  exact ⟨b2, e1.trans e2, by omega, hd⟩

/-- `Prop`-level conjunction congruence for `fregeIff` (cost `1700`). -/
theorem dIffCongrAnd (b0 : EFBuilder hyps extDefs) {A A' B B' : FregeFormula (n + m)}
    (hA : Derives b0 (fregeIff A A')) (hB : Derives b0 (fregeIff B B')) :
    Step b0 1380 (fregeIff (fregeAnd A B) (fregeAnd A' B')) := by
  obtain ⟨b1, e1, l1, hn⟩ := dIffCongrNot b0 hB
  obtain ⟨b2, e2, l2, hi⟩ := dIffCongrImp b1 (hA.mono e1) hn
  obtain ⟨b3, e3, l3, hd⟩ := dIffCongrNot b2 hi
  exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩

/-- `Prop`-level disjunction elimination deriving `(A ∨ B) → C` from `A → C` and `B → C` (cost `200`). -/
theorem dOrElimImp (b0 : EFBuilder hyps extDefs) {A B Q : FregeFormula (n + m)}
    (hA : Derives b0 (.imp A Q)) (hB : Derives b0 (.imp B Q)) : Step b0 120 (.imp (fregeOr A B) Q) := by
  obtain ⟨b1, e1, l1, hcA⟩ := dContrapos b0 hA
  obtain ⟨b2, e2, l2, h1⟩ := dComp3 b1 Q.neg A.neg B
  obtain ⟨b3, e3, l3, hsw1⟩ := dSwap b2 h1
  obtain ⟨b4, e4, l4, h2⟩ := dMP b3 ((hcA.mono e2).mono e3) hsw1
  obtain ⟨b5, e5, l5, h3⟩ := dComp3 b4 Q.neg B Q
  obtain ⟨b6, e6, l6, h4⟩ := dMP b5 (((((hB.mono e1).mono e2).mono e3).mono e4).mono e5) h3
  obtain ⟨b7, e7, l7, h5⟩ := dSyll b6 ((h2.mono e5).mono e6) h4
  obtain ⟨b8, e8, l8, hs⟩ := dAxS b7 Q.neg Q .falsum
  obtain ⟨b9, e9, l9, hi⟩ := dId b8 Q.neg
  obtain ⟨b10, e10, l10, h6⟩ := dMP b9 hi (hs.mono e9)
  obtain ⟨b11, e11, l11, hdn⟩ := dAxDN b10 Q
  obtain ⟨b12, e12, l12, h7⟩ := dSyll b11 (h6.mono e11) hdn
  obtain ⟨b13, e13, l13, hd⟩ := dSyll b12 (((((h5.mono e8).mono e9).mono e10).mono e11).mono e12) h7
  exact ⟨b13, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13))))))))))), by omega, hd⟩

private theorem dImpOrNeg (b0 : EFBuilder hyps extDefs) (A B : FregeFormula (n + m)) :
    Step b0 550 (fregeIff (fregeOr A.neg B) (.imp A B)) := by
  obtain ⟨b1, e1, l1, h1⟩ := dAxDN b0 A
  obtain ⟨b2, e2, l2, h2⟩ := dDNI b1 A
  obtain ⟨b3, e3, l3, h3⟩ := dIffIntro b2 (h1.mono e2) h2
  obtain ⟨b4, e4, l4, h4⟩ := dIffRefl b3 B
  obtain ⟨b5, e5, l5, hd⟩ := dIffCongrImp b4 (h3.mono e4) h4
  exact ⟨b5, e1.trans (e2.trans (e3.trans (e4.trans e5))), by omega, hd⟩

/-- `Prop`-level guarded transitivity of `fregeIff` under hypothesis `H` (cost `900`). -/
theorem dImpIffTrans (b0 : EFBuilder hyps extDefs) {H A B C : FregeFormula (n + m)}
    (h1 : Derives b0 (.imp H (fregeIff A B))) (h2 : Derives b0 (.imp H (fregeIff B C))) :
    Step b0 310 (.imp H (fregeIff A C)) := by
  obtain ⟨b1, e1, l1, ha1⟩ := dImpAndElimL b0 h1
  obtain ⟨b2, e2, l2, ha2⟩ := dImpAndElimL b1 (h2.mono e1)
  obtain ⟨b3, e3, l3, hF⟩ := dImpSyll b2 (ha1.mono e2) ha2
  obtain ⟨b4, e4, l4, hb2⟩ := dImpAndElimR b3 (((h2.mono e1).mono e2).mono e3)
  obtain ⟨b5, e5, l5, hb1⟩ := dImpAndElimR b4 ((((h1.mono e1).mono e2).mono e3).mono e4)
  obtain ⟨b6, e6, l6, hB⟩ := dImpSyll b5 (hb2.mono e5) hb1
  obtain ⟨b7, e7, l7, hd⟩ := dImpAndIntro b6 (((hF.mono e4).mono e5).mono e6) hB
  exact ⟨b7, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))), by omega, hd⟩

end FlatRules

/-! ### 3.1 Tseitin Clause Extraction for `circuitPairToSplitCNF` -/

/-- Translates a `TseitinTerm N0` into a lifted `FregeFormula (Ntot + E)`. -/
def termToForm {N0 Ntot E : Nat} (hN : N0 ≤ Ntot) :
    BoundedDepthFregeAndInterpolation.TseitinTerm N0 → FregeFormula (Ntot + E)
  | .const true => fregeTop
  | .const false => .falsum
  | .lit l => if l.sign then FregeFormula.var ⟨l.var.val, by omega⟩ else (FregeFormula.var ⟨l.var.val, by omega⟩).neg

/-- Unfolding of `liftFormula E (liftClause w M c)` into right-associated `fregeOr` over literals. -/
theorem liftFormula_liftClause_eq {N0 w M E : Nat} (c : Clause N0) :
    liftFormula E (liftClause (n := N0) w M c) =
      c.foldr (fun l acc => fregeOr (if l.sign then FregeFormula.var ⟨l.var.val, by omega⟩ else (FregeFormula.var ⟨l.var.val, by omega⟩).neg) acc) .falsum := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.foldr_cons]
      dsimp only [liftClause, clauseToFrege, fregeOr, FregeFormula.neg, substFormula, liftFormula] at ih ⊢
      rw [← ih]; cases hs : l.sign <;> simp [litToFrege, hs, FregeFormula.neg, substFormula, liftFormula]

/-- Derives `ts.foldr (fun t acc => fregeOr (termToForm t) acc) .falsum` from derived `termsToClauses ts`. -/
theorem derives_termsToClauses {N0 w M E : Nat} {hyps : List (FregeFormula ((N0 + w) + M))}
    {extDefs : List (FregeFormula (((N0 + w) + M) + E))}
    (b0 : EFBuilder hyps extDefs) (ts : List (BoundedDepthFregeAndInterpolation.TseitinTerm N0))
    (hCl : ∀ c ∈ BoundedDepthFregeAndInterpolation.termsToClauses ts,
      Derives b0 (liftFormula E (liftClause w M c))) :
    Step b0 (120 * ts.length + 20) (ts.foldr (fun t acc => fregeOr (termToForm (by omega) t) acc) .falsum) := by
  let isCT : BoundedDepthFregeAndInterpolation.TseitinTerm N0 → Bool | .const true => true | _ => false
  let toLit : BoundedDepthFregeAndInterpolation.TseitinTerm N0 → Option (Lit N0) | .const _ => none | .lit l => some l
  by_cases hT : ts.any isCT = true
  · have hGo : ∀ (xs : List (BoundedDepthFregeAndInterpolation.TseitinTerm N0)) (b : EFBuilder hyps extDefs),
        xs.any isCT = true → Step b (50 * xs.length + 10) (xs.foldr (fun t acc => fregeOr (termToForm (by omega) t) acc) .falsum) := by
      intro xs; induction xs with
      | nil => intro _ h; cases h
      | cons t rest ih =>
          intro b h; simp only [List.any_cons, Bool.or_eq_true] at h
          by_cases ht : isCT t = true
          · have hteq : t = .const true := by
              rcases t with bv | _
              · cases bv
                · cases ht
                · rfl
              · cases ht
            subst hteq
            obtain ⟨b1, e1, l1, h1⟩ := dTop b
            obtain ⟨b2, e2, l2, h2⟩ := dOrIntroL b1 h1 (rest.foldr (fun t acc => fregeOr (termToForm (by omega) t) acc) .falsum)
            exact ⟨b2, e1.trans e2, by simp only [List.length_cons]; omega, h2⟩
          · obtain ⟨b1, e1, l1, h1⟩ := ih b (h.resolve_left ht)
            obtain ⟨b2, e2, l2, h2⟩ := dOrIntroR b1 (termToForm (by omega) t) h1
            exact ⟨b2, e1.trans e2, by simp only [List.length_cons]; omega, h2⟩
    obtain ⟨b, e, l, hd⟩ := hGo ts b0 hT; exact ⟨b, e, by omega, hd⟩
  · have hNoT : ts.any isCT = false := Bool.eq_false_iff.mpr hT
    have hMem : ts.filterMap toLit ∈ BoundedDepthFregeAndInterpolation.termsToClauses ts := by
      dsimp only [BoundedDepthFregeAndInterpolation.termsToClauses]
      change ts.filterMap toLit ∈ (if ts.any isCT then [] else [ts.filterMap toLit])
      rw [hNoT]; exact List.mem_singleton_self _
    have hi0 := hCl _ hMem; rw [liftFormula_liftClause_eq] at hi0
    have hImp : ∀ (xs : List (BoundedDepthFregeAndInterpolation.TseitinTerm N0)) (b : EFBuilder hyps extDefs),
        xs.any isCT = false →
        Step b (110 * xs.length + 10) (.imp
          ((xs.filterMap toLit).foldr (fun l acc => fregeOr (if l.sign then FregeFormula.var ⟨l.var.val, by omega⟩ else (FregeFormula.var ⟨l.var.val, by omega⟩).neg) acc) .falsum)
          (xs.foldr (fun t acc => fregeOr (termToForm (by omega) t) acc) .falsum)) := by
      intro xs; induction xs with
      | nil => intro b _; obtain ⟨b1, e1, l1, h1⟩ := dId b .falsum; exact ⟨b1, e1, by omega, h1⟩
      | cons t rest ih =>
          intro b h; simp only [List.any_cons, Bool.or_eq_false_iff] at h
          obtain ⟨b1, e1, l1, hR⟩ := ih b h.2
          rcases t with bv | l
          · cases bv
            · simp only [List.filterMap_cons, toLit, List.foldr_cons, termToForm]
              obtain ⟨b2, e2, l2, hK⟩ := dAxK b1 (rest.foldr (fun t acc => fregeOr (termToForm (by omega) t) acc) .falsum) FregeFormula.falsum.neg
              obtain ⟨b3, e3, l3, hd⟩ := dSyll b2 (hR.mono e2) hK
              exact ⟨b3, e1.trans (e2.trans e3), by simp only [List.length_cons]; omega, hd⟩
            · cases h.1
          · simp only [List.filterMap_cons, toLit, List.foldr_cons, termToForm]
            let L : FregeFormula (((N0 + w) + M) + E) := if l.sign then FregeFormula.var ⟨l.var.val, by omega⟩ else (FregeFormula.var ⟨l.var.val, by omega⟩).neg
            let C1 : FregeFormula (((N0 + w) + M) + E) :=
              (rest.filterMap toLit).foldr
                (fun l acc => fregeOr (if l.sign then FregeFormula.var ⟨l.var.val, by omega⟩
                  else (FregeFormula.var ⟨l.var.val, by omega⟩).neg) acc) .falsum
            let C2 : FregeFormula (((N0 + w) + M) + E) := rest.foldr (fun t acc => fregeOr (termToForm (by omega) t) acc) .falsum
            obtain ⟨b2, e2, l2, hc⟩ := dComp3 b1 L.neg C1 C2
            obtain ⟨b3, e3, l3, hd⟩ := dMP b2 (hR.mono e2) hc
            exact ⟨b3, e1.trans (e2.trans e3), by simp only [List.length_cons]; omega, hd⟩
    obtain ⟨b1, e1, l1, hI⟩ := hImp ts b0 hNoT
    obtain ⟨b2, e2, l2, hd⟩ := dMP b1 (hi0.mono e1) hI
    exact ⟨b2, e1.trans e2, by omega, hd⟩

/-- Derives `fregeIff (.var v) (gateForm g)` from `gateTseitinClauses wireTerm v g` (`≤ 2500` steps). -/
theorem derives_gateTseitin {m N0 w M E : Nat} {hyps : List (FregeFormula ((N0 + w) + M))}
    {extDefs : List (FregeFormula (((N0 + w) + M) + E))}
    (wireTerm : InterpWire m → Bool → BoundedDepthFregeAndInterpolation.TseitinTerm N0)
    (hNeg : ∀ (u : InterpWire m) (b : EFBuilder hyps extDefs),
      Step b 100 (fregeIff (termToForm (Ntot := (N0 + w) + M) (E := E) (by omega) (wireTerm u true))
        (termToForm (Ntot := (N0 + w) + M) (E := E) (by omega) (wireTerm u false)).neg))
    (b0 : EFBuilder hyps extDefs) (v : Fin N0) (g : InterpGate m)
    (hCl : ∀ c ∈ BoundedDepthFregeAndInterpolation.gateTseitinClauses wireTerm v g,
      Derives b0 (liftFormula E (liftClause w M c))) :
    let wF : InterpWire m → FregeFormula (((N0 + w) + M) + E) := fun u => termToForm (by omega) (wireTerm u false)
    let gF : FregeFormula (((N0 + w) + M) + E) := match g with
      | .not u => (wF u).neg | .and l r => fregeAnd (wF l) (wF r) | .or l r => fregeOr (wF l) (wF r)
    Step b0 2500 (fregeIff (.var ⟨v.val, by omega⟩) gF) := by
  intro wF gF; let V : FregeFormula (((N0 + w) + M) + E) := .var ⟨v.val, by omega⟩
  have hD2 : ∀ (b : EFBuilder hyps extDefs) (A B : FregeFormula _), Derives b (fregeOr A (fregeOr B .falsum)) → Step b 10 (.imp A.neg B) := fun b A B h => by
    obtain ⟨b1, e1, l1, hd⟩ := dAxDN b B; obtain ⟨b2, e2, l2, ho⟩ := dSyll b1 (h.mono e1) hd; exact ⟨b2, e1.trans e2, by omega, ho⟩
  have hD3 : ∀ (b : EFBuilder hyps extDefs) (A B C : FregeFormula _), Derives b (fregeOr A (fregeOr B (fregeOr C .falsum))) → Step b 20 (.imp A.neg (.imp B.neg C)) := fun b A B C h => by
    obtain ⟨b1, e1, l1, hdn⟩ := dAxDN b C; obtain ⟨b2, e2, l2, hc⟩ := dComp3 b1 B.neg C.neg.neg C
    obtain ⟨b3, e3, l3, h1⟩ := dMP b2 (hdn.mono e2) hc; obtain ⟨b4, e4, l4, ho⟩ := dSyll b3 (((h.mono e1).mono e2).mono e3) h1
    exact ⟨b4, e1.trans (e2.trans (e3.trans e4)), by omega, ho⟩
  cases g with
  | not u =>
      obtain ⟨b1, e1, l1, c1⟩ := derives_termsToClauses b0 [.lit ⟨v, false⟩, wireTerm u true] (fun c hc => hCl c (List.mem_append_left _ hc))
      obtain ⟨b2, e2, l2, c2⟩ := derives_termsToClauses b1 [.lit ⟨v, true⟩, wireTerm u false] (fun c hc => (hCl c (List.mem_append_right _ hc)).mono e1)
      dsimp only [List.foldr, termToForm] at c1 c2
      obtain ⟨b3, e3, l3, d1⟩ := hD2 b2 V.neg _ (c1.mono e2)
      obtain ⟨b4, e4, l4, d2⟩ := hD2 b3 V (wF u) (c2.mono e3)
      obtain ⟨b5, e5, l5, hnu⟩ := hNeg u b4
      obtain ⟨b6, e6, l6, hn1⟩ := dIffMP b5 hnu
      obtain ⟨b7, e7, l7, hdni⟩ := dDNI b6 V
      obtain ⟨b8, e8, l8, hf1⟩ := dSyll b7 hdni ((((d1.mono e4).mono e5).mono e6).mono e7)
      obtain ⟨b9, e9, l9, hF⟩ := dSyll b8 hf1 ((hn1.mono e7).mono e8)
      obtain ⟨b10, e10, l10, hcp⟩ := dContrapos b9 ((((((d2.mono e5).mono e6).mono e7).mono e8).mono e9))
      obtain ⟨b11, e11, l11, hdn⟩ := dAxDN b10 V
      obtain ⟨b12, e12, l12, hB⟩ := dSyll b11 (hcp.mono e11) hdn
      obtain ⟨b13, e13, l13, hd⟩ := dIffIntro b12 (((hF.mono e10).mono e11).mono e12) hB
      exact ⟨b13, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans e13))))))))))),
        by simp only [List.length_cons, List.length_nil] at l1 l2; omega, hd⟩
  | and l r =>
      obtain ⟨b1, e1, l1, c1⟩ := derives_termsToClauses b0 [.lit ⟨v, false⟩, wireTerm l false] (fun c hc => hCl c (List.mem_append_left _ (List.mem_append_left _ hc)))
      obtain ⟨b2, e2, l2, c2⟩ := derives_termsToClauses b1 [.lit ⟨v, false⟩, wireTerm r false] (fun c hc => (hCl c (List.mem_append_left _ (List.mem_append_right _ hc))).mono e1)
      obtain ⟨b3, e3, l3, c3⟩ := derives_termsToClauses b2 [.lit ⟨v, true⟩, wireTerm l true, wireTerm r true] (fun c hc => ((hCl c (List.mem_append_right _ hc)).mono e1).mono e2)
      dsimp only [List.foldr, termToForm] at c1 c2 c3
      obtain ⟨b4, e4, l4, d1⟩ := hD2 b3 V.neg (wF l) ((c1.mono e2).mono e3)
      obtain ⟨b5, e5, l5, d2⟩ := hD2 b4 V.neg (wF r) ((c2.mono e3).mono e4)
      obtain ⟨b6, e6, l6, d3⟩ := hD3 b5 V _ _ ((c3.mono e4).mono e5)
      obtain ⟨b7, e7, l7, hdni⟩ := dDNI b6 V
      obtain ⟨b8, e8, l8, hvl⟩ := dSyll b7 hdni (((d1.mono e5).mono e6).mono e7)
      obtain ⟨b9, e9, l9, hvr⟩ := dSyll b8 (hdni.mono e8) (((d2.mono e6).mono e7).mono e8)
      obtain ⟨b10, e10, l10, hF⟩ := dImpAndIntro b9 (hvl.mono e9) hvr
      let e010 := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans e10))))))))
      have hd3' : Derives b10 (.imp V.neg (.imp (termToForm (by omega) (wireTerm l true)).neg (termToForm (by omega) (wireTerm r true)))) :=
        (((d3.mono e7).mono e8).mono e9).mono e10
      obtain ⟨b11, e11, l11, hnl⟩ := hNeg l b10
      obtain ⟨b12, e12, l12, hnr⟩ := hNeg r b11
      obtain ⟨b13, e13, l13, hnr1⟩ := dIffMP b12 hnr
      obtain ⟨b14, e14, l14, hnrw⟩ := dWeaken b13 hnr1 V.neg
      obtain ⟨b15, e15, l15, hs1⟩ := dImpSyll b14 ((((hd3'.mono e11).mono e12).mono e13).mono e14) hnrw
      obtain ⟨b16, e16, l16, hnl1⟩ := dIffMP b15 ((((hnl.mono e12).mono e13).mono e14).mono e15)
      obtain ⟨b17, e17, l17, hlc⟩ := dContrapos b16 hnl1
      obtain ⟨b18, e18, l18, hld⟩ := dDNI b17 (wF l)
      obtain ⟨b19, e19, l19, hl2⟩ := dSyll b18 hld (hlc.mono e18)
      obtain ⟨b20, e20, l20, hlw⟩ := dWeaken b19 hl2 V.neg
      obtain ⟨b21, e21, l21, hb1⟩ := dImpSyll b20 hlw (((((hs1.mono e16).mono e17).mono e18).mono e19).mono e20)
      obtain ⟨b22, e22, l22, hb2⟩ := dContrapos b21 hb1
      obtain ⟨b23, e23, l23, hdn⟩ := dAxDN b22 V
      obtain ⟨b24, e24, l24, hB⟩ := dSyll b23 (hb2.mono e23) hdn
      let e1024 := e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans (e21.trans (e22.trans (e23.trans e24))))))))))))
      obtain ⟨b25, e25, l25, hd⟩ := dIffIntro b24 (hF.mono e1024) hB
      exact ⟨b25, e010.trans (e1024.trans e25), by simp only [List.length_cons, List.length_nil] at l1 l2 l3; omega, hd⟩
  | or l r =>
      obtain ⟨b1, e1, l1, c1⟩ := derives_termsToClauses b0 [.lit ⟨v, true⟩, wireTerm l true] (fun c hc => hCl c (List.mem_append_left _ (List.mem_append_left _ hc)))
      obtain ⟨b2, e2, l2, c2⟩ := derives_termsToClauses b1 [.lit ⟨v, true⟩, wireTerm r true] (fun c hc => (hCl c (List.mem_append_left _ (List.mem_append_right _ hc))).mono e1)
      obtain ⟨b3, e3, l3, c3⟩ := derives_termsToClauses b2 [.lit ⟨v, false⟩, wireTerm l false, wireTerm r false] (fun c hc => ((hCl c (List.mem_append_right _ hc)).mono e1).mono e2)
      dsimp only [List.foldr, termToForm] at c1 c2 c3
      obtain ⟨b4, e4, l4, d1⟩ := hD2 b3 V _ ((c1.mono e2).mono e3)
      obtain ⟨b5, e5, l5, d2⟩ := hD2 b4 V _ ((c2.mono e3).mono e4)
      obtain ⟨b6, e6, l6, d3⟩ := hD3 b5 V.neg (wF l) (wF r) ((c3.mono e4).mono e5)
      obtain ⟨b7, e7, l7, hdni⟩ := dDNI b6 V
      obtain ⟨b8, e8, l8, hF⟩ := dSyll b7 hdni (d3.mono e7)
      let e08 := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans e8))))))
      have hd1' := (((d1.mono e5).mono e6).mono e7).mono e8
      have hd2' := ((d2.mono e6).mono e7).mono e8
      obtain ⟨b9, e9, l9, hnl⟩ := hNeg l b8
      obtain ⟨b10, e10, l10, hnr⟩ := hNeg r b9
      obtain ⟨b11, e11, l11, hnl1⟩ := dIffMP b10 (hnl.mono e10)
      obtain ⟨b12, e12, l12, hnr1⟩ := dIffMP b11 (hnr.mono e11)
      obtain ⟨b13, e13, l13, hl1⟩ := dSyll b12 ((((hd1'.mono e9).mono e10).mono e11).mono e12) (hnl1.mono e12)
      obtain ⟨b14, e14, l14, hr1⟩ := dSyll b13 (((((hd2'.mono e9).mono e10).mono e11).mono e12).mono e13) (hnr1.mono e13)
      obtain ⟨b15, e15, l15, hdn⟩ := dAxDN b14 V
      obtain ⟨b16, e16, l16, hlc⟩ := dContrapos b15 ((hl1.mono e14).mono e15)
      obtain ⟨b17, e17, l17, hld⟩ := dDNI b16 (wF l)
      obtain ⟨b18, e18, l18, hlv1⟩ := dSyll b17 hld (hlc.mono e17)
      obtain ⟨b19, e19, l19, hlv⟩ := dSyll b18 hlv1 (((hdn.mono e16).mono e17).mono e18)
      obtain ⟨b20, e20, l20, hrc⟩ := dContrapos b19 (((((hr1.mono e15).mono e16).mono e17).mono e18).mono e19)
      obtain ⟨b21, e21, l21, hrd⟩ := dDNI b20 (wF r)
      obtain ⟨b22, e22, l22, hrv1⟩ := dSyll b21 hrd (hrc.mono e21)
      obtain ⟨b23, e23, l23, hrv⟩ := dSyll b22 hrv1 (((((((hdn.mono e16).mono e17).mono e18).mono e19).mono e20).mono e21).mono e22)
      obtain ⟨b24, e24, l24, hB⟩ := dOrElimImp b23 ((((hlv.mono e20).mono e21).mono e22).mono e23) hrv
      let e824 := e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17.trans (e18.trans (e19.trans (e20.trans (e21.trans (e22.trans (e23.trans e24))))))))))))))
      obtain ⟨b25, e25, l25, hd⟩ := dIffIntro b24 (hF.mono e824) hB
      exact ⟨b25, e08.trans (e824.trans e25), by simp only [List.length_cons, List.length_nil] at l1 l2 l3; omega, hd⟩

/-! ### 3.2 `CB`-Inversion Theorems in `EFBuilder` -/

/-- Bundles a wire-to-formula interpretation `wF` and an `EFBuilder` with derived gate equivalences
for every gate in `gs`. -/
structure CBInv {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} (gs : List (InterpGate N))
    (wF : InterpWire N → FregeFormula (Ntot + E)) (b : EFBuilder hyps extDefs) : Prop where
  constTrue : Derives b (fregeIff (wF (.const true)) fregeTop)
  constFalse : Derives b (fregeIff (wF (.const false)) .falsum)
  gate_eq : ∀ (k : Nat) (hk : k < gs.length),
    let gF := match gs[k]'hk with
      | .not u => (wF u).neg | .and l r => fregeAnd (wF l) (wF r) | .or l r => fregeOr (wF l) (wF r)
    Derives b (fregeIff (wF (.gate k)) gF)

/-- `CBInv` gate-biconditional invariants are preserved under `EFBuilder` extension. -/
theorem CBInv.mono {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)} {b1 b2 : EFBuilder hyps extDefs}
    (h : CBInv gs wF b1) (hm : Extends b1 b2) : CBInv gs wF b2 where
  constTrue := h.constTrue.mono hm; constFalse := h.constFalse.mono hm; gate_eq k hk := (h.gate_eq k hk).mono hm

/-- `cb.gates` is a prefix of `gs`. -/
def CBPrefix {N : Nat} (cb : CB N) (gs : List (InterpGate N)) : Prop :=
  cb.gates.length ≤ gs.length ∧ ∀ k (hk : k < cb.gates.length), gs[k]? = some (cb.gates[k]'hk)

/-- Pre-circuit of a `CBRes` operation remains a prefix when its post-circuit is a prefix. -/
theorem CBPrefix.of_res {N : Nat} {cb0 : CB N} {P : Assignment N → Bool}
    {gs : List (InterpGate N)} (r : CBRes N cb0 P) (hP : CBPrefix r.cb gs) : CBPrefix cb0 gs :=
  ⟨Nat.le_trans r.len_ge hP.1, fun k hk => by rw [hP.2 k (Nat.lt_of_lt_of_le hk r.len_ge), r.gates_prefix k hk]⟩

private theorem cbGateAt {N : Nat} {cb : CB N} {gs : List (InterpGate N)}
    (g : InterpGate N) (hg : g.valid cb.gates.length = true) (hP : CBPrefix (cb.push g hg).1 gs) :
    ∃ hk : cb.gates.length < gs.length, gs[cb.gates.length]'hk = g := by
  have hk : cb.gates.length < gs.length := by have := hP.1; rw [CB.push_len] at this; omega
  refine ⟨hk, ?_⟩
  have h1 := hP.2 cb.gates.length (by rw [CB.push_len]; omega); rw [List.getElem?_eq_getElem hk] at h1
  have h2 : (cb.push g hg).1.gates[cb.gates.length]'(by rw [CB.push_len]; omega) = g := by simp [CB.push]
  rw [h2] at h1; exact Option.some.inj h1

/-- Extracts `wF (cbNot ...).wire ↔ ¬wF u` from `CBInv` and `CBPrefix`. -/
theorem cbInv_not {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)} {extDefs : List (FregeFormula (Ntot + E))}
    {gs : List (InterpGate N)} {wF : InterpWire N → FregeFormula (Ntot + E)} {b0 : EFBuilder hyps extDefs}
    (hInv : CBInv gs wF b0) (cb : CB N) (u : InterpWire N) (hu : u.valid cb.gates.length = true)
    (hP : CBPrefix (cbNot cb u hu).cb gs) : Derives b0 (fregeIff (wF (cbNot cb u hu).wire) (wF u).neg) := by
  obtain ⟨hk, hget⟩ := cbGateAt (.not u) hu hP; have h := hInv.gate_eq cb.gates.length hk; rw [hget] at h; exact h

/-- Extracts `wF (cbAnd ...).wire ↔ wF l ∧ wF r` from `CBInv` and `CBPrefix`. -/
theorem cbInv_and {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)} {extDefs : List (FregeFormula (Ntot + E))}
    {gs : List (InterpGate N)} {wF : InterpWire N → FregeFormula (Ntot + E)} {b0 : EFBuilder hyps extDefs}
    (hInv : CBInv gs wF b0) (cb : CB N) (u v : InterpWire N) (hu : u.valid cb.gates.length = true)
    (hv : v.valid cb.gates.length = true) (hP : CBPrefix (cbAnd cb u v hu hv).cb gs) :
    Derives b0 (fregeIff (wF (cbAnd cb u v hu hv).wire) (fregeAnd (wF u) (wF v))) := by
  obtain ⟨hk, hget⟩ := cbGateAt (.and u v) (by simp only [InterpGate.valid, hu, hv, Bool.and_self]) hP
  have h := hInv.gate_eq cb.gates.length hk; rw [hget] at h; exact h

/-- Extracts `wF (cbOr ...).wire ↔ wF l ∨ wF r` from `CBInv` and `CBPrefix`. -/
theorem cbInv_or {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)} {extDefs : List (FregeFormula (Ntot + E))}
    {gs : List (InterpGate N)} {wF : InterpWire N → FregeFormula (Ntot + E)} {b0 : EFBuilder hyps extDefs}
    (hInv : CBInv gs wF b0) (cb : CB N) (u v : InterpWire N) (hu : u.valid cb.gates.length = true)
    (hv : v.valid cb.gates.length = true) (hP : CBPrefix (cbOr cb u v hu hv).cb gs) :
    Derives b0 (fregeIff (wF (cbOr cb u v hu hv).wire) (fregeOr (wF u) (wF v))) := by
  obtain ⟨hk, hget⟩ := cbGateAt (.or u v) (by simp only [InterpGate.valid, hu, hv, Bool.and_self]) hP
  have h := hInv.gate_eq cb.gates.length hk; rw [hget] at h; exact h

/-- Derives `wF (cbImp ...).wire ↔ (wF l → wF r)` from `CBInv` and `CBPrefix`. -/
theorem cbInv_imp {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)} {extDefs : List (FregeFormula (Ntot + E))}
    {gs : List (InterpGate N)} {wF : InterpWire N → FregeFormula (Ntot + E)} {b0 : EFBuilder hyps extDefs}
    (hInv : CBInv gs wF b0) (cb : CB N) (u v : InterpWire N) (hu : u.valid cb.gates.length = true)
    (hv : v.valid cb.gates.length = true) (hP : CBPrefix (cbImp cb u v hu hv).cb gs) :
    Step b0 2100 (fregeIff (wF (cbImp cb u v hu hv).wire) (.imp (wF u) (wF v))) := by
  let r1 := cbNot cb u hu; let r2 := cbOr r1.cb r1.wire v r1.wire_valid (r1.valid_old hv)
  have h1 := cbInv_not hInv cb u hu (CBPrefix.of_res r2 hP)
  have h2 := cbInv_or hInv r1.cb r1.wire v r1.wire_valid (r1.valid_old hv) hP
  obtain ⟨b1, e1, l1, hr⟩ := dIffRefl b0 (wF v)
  obtain ⟨b2, e2, l2, hc⟩ := dIffCongrOr b1 (h1.mono e1) hr
  obtain ⟨b3, e3, l3, ht1⟩ := dIffTrans b2 ((h2.mono e1).mono e2) hc
  obtain ⟨b4, e4, l4, ho⟩ := dImpOrNeg b3 (wF u) (wF v)
  obtain ⟨b5, e5, l5, hd⟩ := dIffTrans b4 (ht1.mono e4) ho
  exact ⟨b5, e1.trans (e2.trans (e3.trans (e4.trans e5))), by omega, hd⟩

/-- Derives `wF (cbIff ...).wire ↔ (wF l ↔ wF r)` from `CBInv` and `CBPrefix`. -/
theorem cbInv_iff {N Ntot E : Nat} {hyps : List (FregeFormula Ntot)} {extDefs : List (FregeFormula (Ntot + E))}
    {gs : List (InterpGate N)} {wF : InterpWire N → FregeFormula (Ntot + E)} {b0 : EFBuilder hyps extDefs}
    (hInv : CBInv gs wF b0) (cb : CB N) (u v : InterpWire N) (hu : u.valid cb.gates.length = true)
    (hv : v.valid cb.gates.length = true) (hP : CBPrefix (cbIff cb u v hu hv).cb gs) :
    Step b0 6000 (fregeIff (wF (cbIff cb u v hu hv).wire) (fregeIff (wF u) (wF v))) := by
  let r1 := cbImp cb u v hu hv; let r2 := cbImp r1.cb v u (r1.valid_old hv) (r1.valid_old hu)
  let r3 := cbAnd r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid
  obtain ⟨b1, e1, l1, h1⟩ := cbInv_imp hInv cb u v hu hv (CBPrefix.of_res r2 (CBPrefix.of_res r3 hP))
  obtain ⟨b2, e2, l2, h2⟩ := cbInv_imp (hInv.mono e1) r1.cb v u (r1.valid_old hv) (r1.valid_old hu) (CBPrefix.of_res r3 hP)
  have h3 := cbInv_and (hInv.mono (e1.trans e2)) r2.cb r1.wire r2.wire (r2.valid_old r1.wire_valid) r2.wire_valid hP
  obtain ⟨b3, e3, l3, hc⟩ := dIffCongrAnd b2 (h1.mono e2) h2
  obtain ⟨b4, e4, l4, hd⟩ := dIffTrans b3 (h3.mono e3) hc
  exact ⟨b4, e1.trans (e2.trans (e3.trans e4)), by omega, hd⟩

/-- Projects any element wire out of a `cbFoldAll` conjunction in `EFBuilder`. -/
theorem cbInv_foldAll_imp {N Ntot E : Nat} {α : Type} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)}
    (P : α → Assignment N → Bool) (step : (x : α) → (cb : CB N) → CBRes N cb (P x))
    (H : FregeFormula (Ntot + E)) (Q : α → FregeFormula (Ntot + E)) (C : Nat)
    (hStep : ∀ (x : α) (cb : CB N) (b : EFBuilder hyps extDefs),
      CBInv gs wF b → CBPrefix (step x cb).cb gs → Derives b (.imp H (wF (step x cb).wire)) → Step b C (.imp H (Q x))) :
    ∀ (xs : List α) (cb : CB N) (b0 : EFBuilder hyps extDefs),
      CBInv gs wF b0 → CBPrefix (cbFoldAll P step xs cb).cb gs →
      Derives b0 (.imp H (wF (cbFoldAll P step xs cb).wire)) →
      ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + (C + 200) * xs.length ∧
        ∀ x ∈ xs, Derives b (.imp H (Q x)) := by
  intro xs; induction xs with
  | nil => intro _ b0 _ _ _; exact ⟨b0, Extends.refl b0, Nat.le_refl _, fun _ h => by cases h⟩
  | cons y rest ih =>
      intro cb b0 hInv hP hH
      let rY := step y cb; let rR := cbFoldAll P step rest rY.cb
      let rA := cbAnd rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid
      have hPR : CBPrefix rR.cb gs := CBPrefix.of_res rA hP
      have hPY : CBPrefix rY.cb gs := CBPrefix.of_res rR hPR
      have hEq := cbInv_and hInv rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid hP
      obtain ⟨b1, e1, l1, hMP⟩ := dIffMP b0 hEq
      obtain ⟨b2, e2, l2, hHA⟩ := dSyll b1 (hH.mono e1) hMP
      obtain ⟨b3, e3, l3, hHY⟩ := dImpAndElimL b2 hHA
      obtain ⟨b4, e4, l4, hHR⟩ := dImpAndElimR b3 (hHA.mono e3)
      let e04 := e1.trans (e2.trans (e3.trans e4))
      obtain ⟨b5, e5, l5, hQY⟩ := hStep y cb b4 (hInv.mono e04) hPY (hHY.mono e4)
      obtain ⟨b6, e6, l6, hRest⟩ := ih rY.cb b5 (hInv.mono (e04.trans e5)) hPR (hHR.mono e5)
      refine ⟨b6, e04.trans (e5.trans e6), by simp only [List.length_cons, Nat.mul_succ]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'; · exact hQY.mono e6
      · exact hRest x hx'

/-- Eliminates a `cbFoldAny` disjunction into target `Q` given per-element implications. -/
theorem cbInv_foldAny_elim {N Ntot E : Nat} {α : Type} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)}
    (P : α → Assignment N → Bool) (step : (x : α) → (cb : CB N) → CBRes N cb (P x))
    (Q : FregeFormula (Ntot + E)) (C : Nat)
    (hStep : ∀ (x : α) (cb : CB N) (b : EFBuilder hyps extDefs),
      CBInv gs wF b → CBPrefix (step x cb).cb gs → Step b C (.imp (wF (step x cb).wire) Q)) :
    ∀ (xs : List α) (cb : CB N) (b0 : EFBuilder hyps extDefs),
      CBInv gs wF b0 → CBPrefix (cbFoldAny P step xs cb).cb gs →
      Step b0 ((C + 250) * xs.length + 100) (.imp (wF (cbFoldAny P step xs cb).wire) Q) := by
  intro xs; induction xs with
  | nil =>
      intro _ b0 hInv _
      obtain ⟨b1, e1, l1, h1⟩ := dIffMP b0 hInv.constFalse
      obtain ⟨b2, e2, l2, h2⟩ := dExFalso b1 Q
      obtain ⟨b3, e3, l3, hd⟩ := dSyll b2 (h1.mono e2) h2
      exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩
  | cons y rest ih =>
      intro cb b0 hInv hP
      let rY := step y cb; let rR := cbFoldAny P step rest rY.cb
      let rO := cbOr rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid
      have hPR : CBPrefix rR.cb gs := CBPrefix.of_res rO hP
      have hPY : CBPrefix rY.cb gs := CBPrefix.of_res rR hPR
      have hEq := cbInv_or hInv rR.cb rY.wire rR.wire (rR.valid_old rY.wire_valid) rR.wire_valid hP
      obtain ⟨b1, e1, l1, hMP⟩ := dIffMP b0 hEq
      obtain ⟨b2, e2, l2, hY⟩ := hStep y cb b1 (hInv.mono e1) hPY
      obtain ⟨b3, e3, l3, hR⟩ := ih rY.cb b2 (hInv.mono (e1.trans e2)) hPR
      obtain ⟨b4, e4, l4, hEl⟩ := dOrElimImp b3 (hY.mono e3) hR
      obtain ⟨b5, e5, l5, hd⟩ := dSyll b4 (((hMP.mono e2).mono e3).mono e4) hEl
      exact ⟨b5, e1.trans (e2.trans (e3.trans (e4.trans e5))), by simp only [List.length_cons, Nat.mul_succ]; omega, hd⟩

/-- Extracts pointwise biconditional `wF (p g) ↔ wF (q g)` from `cbEqMask0`. -/
theorem cbInv_eqMask0_imp {N G Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)}
    (p q : Fin G → InterpWire N) (hp : ∀ k, (p k).valid 0 = true) (hq : ∀ k, (q k).valid 0 = true)
    (H : FregeFormula (Ntot + E)) (cb : CB N) (b0 : EFBuilder hyps extDefs)
    (hInv : CBInv gs wF b0) (hP : CBPrefix (cbEqMask0 p q hp hq cb).cb gs)
    (hH : Derives b0 (.imp H (wF (cbEqMask0 p q hp hq cb).wire))) :
    ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + 6300 * G ∧
      ∀ k : Fin G, Derives b (.imp H (fregeIff (wF (p k)) (wF (q k)))) := by
  have h := cbInv_foldAll_imp (fun k a => (p k).eval a [] == (q k).eval a [])
    (fun j cb1 => (cbIff cb1 (p j) (q j) (InterpWire.valid_mono (Nat.zero_le _) (hp j))
      (InterpWire.valid_mono (Nat.zero_le _) (hq j))).castSem (fun a => by
        rw [InterpWire.eval_valid_zero (hp j), InterpWire.eval_valid_zero (hq j)]))
    H (fun j => fregeIff (wF (p j)) (wF (q j))) 6090
    (fun j cb1 b hI hPj hHj => by
      obtain ⟨b1, e1, l1, hEq⟩ := cbInv_iff hI cb1 (p j) (q j) (InterpWire.valid_mono (Nat.zero_le _) (hp j))
        (InterpWire.valid_mono (Nat.zero_le _) (hq j)) hPj
      obtain ⟨b2, e2, l2, hMP⟩ := dIffMP b1 hEq
      obtain ⟨b3, e3, l3, hd⟩ := dSyll b2 ((hHj.mono e1).mono e2) hMP
      exact ⟨b3, e1.trans (e2.trans e3), by omega, hd⟩)
    (List.finRange G) cb b0 hInv hP hH
  obtain ⟨b, he, hl, hall⟩ := h; rw [List.length_finRange] at hl
  exact ⟨b, he, by omega, fun k => hall k (List.mem_finRange k)⟩

/-! ### 3.3 `fwdRefl`, `V` Extension Definitions, & Anchor Equivalences -/

/-- Builds a `CBInv` for `C.gates` and derives `wF C.output` from derived `circuitPairToSplitCNF` clauses. -/
theorem derives_circuitCBInv {nIn N0 w M E : Nat} {hyps : List (FregeFormula ((N0 + w) + M))}
    {extDefs : List (FregeFormula (((N0 + w) + M) + E))}
    (wireTerm : InterpWire nIn → Bool → BoundedDepthFregeAndInterpolation.TseitinTerm N0)
    (outVar : Nat → Option (Fin N0)) (C : InterpCircuit nIn)
    (hNeg : ∀ (u : InterpWire nIn) (b : EFBuilder hyps extDefs),
      Step b 100 (fregeIff (termToForm (Ntot := (N0 + w) + M) (E := E) (by omega) (wireTerm u true))
        (termToForm (Ntot := (N0 + w) + M) (E := E) (by omega) (wireTerm u false)).neg))
    (hOut : ∀ k < C.gates.length, ∃ v, outVar k = some v ∧ wireTerm (.gate k) false = .lit ⟨v, true⟩)
    (hCT : wireTerm (.const true) false = .const true)
    (hCF : wireTerm (.const false) false = .const false)
    (b0 : EFBuilder hyps extDefs)
    (hGates : ∀ c ∈ BoundedDepthFregeAndInterpolation.tseitinGatesAux wireTerm outVar 0 C.gates,
      Derives b0 (liftFormula E (liftClause w M c)))
    (hOutCl : ∀ c ∈ BoundedDepthFregeAndInterpolation.termsToClauses [wireTerm C.output false],
      Derives b0 (liftFormula E (liftClause w M c))) :
    let wF : InterpWire nIn → FregeFormula (((N0 + w) + M) + E) := fun u => termToForm (by omega) (wireTerm u false)
    ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + (2600 * C.gates.length + 400) ∧
      CBInv C.gates wF b ∧ Derives b (wF C.output) := by
  intro wF
  have hLoop : ∀ (gs : List (InterpGate nIn)) (idx : Nat) (b : EFBuilder hyps extDefs),
      (∀ k, idx ≤ k → k < idx + gs.length → ∃ v, outVar k = some v ∧ wireTerm (.gate k) false = .lit ⟨v, true⟩) →
      (∀ c ∈ BoundedDepthFregeAndInterpolation.tseitinGatesAux wireTerm outVar idx gs,
        Derives b (liftFormula E (liftClause w M c))) →
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + 2500 * gs.length ∧
        ∀ (j : Nat) (hj : j < gs.length),
          let gF := match gs[j]'hj with | .not u => (wF u).neg | .and l r => fregeAnd (wF l) (wF r) | .or l r => fregeOr (wF l) (wF r)
          Derives b' (fregeIff (wF (.gate (idx + j))) gF) := by
    intro gs; induction gs with
    | nil => intro _ b _ _; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | cons g rest ih =>
        intro idx b hOv hCl
        obtain ⟨v, hv, hwt⟩ := hOv idx (Nat.le_refl _) (by simp only [List.length_cons]; omega)
        have hClG : ∀ c ∈ BoundedDepthFregeAndInterpolation.gateTseitinClauses wireTerm v g,
            Derives b (liftFormula E (liftClause w M c)) := fun c hc => by
          apply hCl; dsimp only [BoundedDepthFregeAndInterpolation.tseitinGatesAux]; rw [hv]; exact List.mem_append_left _ hc
        obtain ⟨b1, e1, l1, hG⟩ := derives_gateTseitin wireTerm hNeg b v g hClG
        have hClR : ∀ c ∈ BoundedDepthFregeAndInterpolation.tseitinGatesAux wireTerm outVar (idx + 1) rest,
            Derives b1 (liftFormula E (liftClause w M c)) := fun c hc => by
          refine (hCl c ?_).mono e1; dsimp only [BoundedDepthFregeAndInterpolation.tseitinGatesAux]; rw [hv]; exact List.mem_append_right _ hc
        obtain ⟨b2, e2, l2, hR⟩ := ih (idx + 1) b1 (fun k hk1 hk2 => hOv k (by omega) (by simp only [List.length_cons]; omega)) hClR
        refine ⟨b2, e1.trans e2, by simp only [List.length_cons, Nat.mul_succ]; omega, fun j hj => ?_⟩
        cases j with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have hwEq : wF (.gate idx) = FregeFormula.var ⟨v.val, by omega⟩ := by dsimp only [wF]; rw [hwt]; rfl
            rw [hwEq]; cases g <;> exact hG.mono e2
        | succ j' =>
            have hj' : j' < rest.length := by simp only [List.length_cons] at hj; omega
            have hidx : idx + (j' + 1) = (idx + 1) + j' := by omega
            simpa only [List.getElem_cons_succ, hidx] using hR j' hj'
  obtain ⟨b1, e1, l1, hGAll⟩ := hLoop C.gates 0 b0 (fun k _ hk => hOut k (by simpa using hk)) hGates
  obtain ⟨b2, e2, l2, hT⟩ := dIffRefl b1 fregeTop
  obtain ⟨b3, e3, l3, hF⟩ := dIffRefl b2 .falsum
  obtain ⟨b4, e4, l4, hO1⟩ := derives_termsToClauses b3 [wireTerm C.output false] (fun c hc => (((hOutCl c hc).mono e1).mono e2).mono e3)
  dsimp only [List.foldr] at hO1
  obtain ⟨b5, e5, l5, hO2⟩ := dDN b4 hO1
  let e15 := e2.trans (e3.trans (e4.trans e5))
  refine ⟨b5, e1.trans e15, by simp only [List.length_cons, List.length_nil] at l4; omega,
    ⟨by dsimp only [wF]; rw [hCT]; exact (hT.mono e3).mono (e4.trans e5),
     by dsimp only [wF]; rw [hCF]; exact hF.mono (e4.trans e5),
     fun k hk => by simpa only [Nat.zero_add] using (hGAll k hk).mono e15⟩, hO2⟩

/-- Builds `CBInv` for `C.gates` from `gateEquivHyps C.gates` (`1` step per gate!). -/
theorem derives_combCBInv {N M E : Nat} {hyps : List (FregeFormula (N + M))}
    {extDefs : List (FregeFormula ((N + M) + E))} (gs : List (InterpGate N)) (hM : gs.length = M)
    (hHyps : ∀ φ ∈ gateEquivHyps gs, (hM ▸ φ) ∈ hyps) (b0 : EFBuilder hyps extDefs) :
    let wF : InterpWire N → FregeFormula ((N + M) + E) := fun u => liftFormula E (wireToFrege M u)
    ∃ b, Extends b0 b ∧ b.lines.length ≤ b0.lines.length + (M + 120) ∧ CBInv gs wF b := by
  subst hM; intro wF
  have hLoop : ∀ (k : Nat) (hk : k ≤ gs.length) (b : EFBuilder hyps extDefs),
      ∃ b', Extends b b' ∧ b'.lines.length ≤ b.lines.length + k ∧
        ∀ j (hj : j < k),
          let gF := match gs[j]'(Nat.lt_of_lt_of_le hj hk) with
            | .not u => (wF u).neg | .and l r => fregeAnd (wF l) (wF r) | .or l r => fregeOr (wF l) (wF r)
          Derives b' (fregeIff (wF (.gate j)) gF) := by
    intro k; induction k with
    | zero => intro _ b; exact ⟨b, Extends.refl b, Nat.le_refl _, fun _ h => by cases h⟩
    | succ k ih =>
        intro hk b
        obtain ⟨b1, e1, l1, hPrev⟩ := ih (Nat.le_of_lt hk) b
        have hmem : fregeIff (.var ⟨N + k, by omega⟩) (gateToFrege gs.length (gs[k]'hk)) ∈ gateEquivHyps gs := by
          dsimp only [gateEquivHyps]; exact List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
        let r := bHyp b1 _ (hHyps _ hmem)
        refine ⟨r.b, e1.trans r.mono, by have := r.len_le; omega, fun j hj => ?_⟩
        by_cases hlt : j < k
        · exact (hPrev j hlt).mono r.mono
        · have hjeq : j = k := by omega
          subst hjeq
          have hEqForm : liftFormula E (fregeIff (.var ⟨N + j, by omega⟩) (gateToFrege gs.length (gs[j]'hk))) =
              fregeIff (wF (.gate j)) (match gs[j]'hk with
                | .not u => (wF u).neg | .and l r => fregeAnd (wF l) (wF r) | .or l r => fregeOr (wF l) (wF r)) := by
            have hW : wF (.gate j) = liftFormula E (.var ⟨N + j, by omega⟩) := by
              dsimp only [wF, wireToFrege]; rw [dite_eq_left_of_eq_true (eq_true (by omega : j < gs.length))]
            rw [hW]; cases gs[j]'hk <;> rfl
          dsimp only; rw [← hEqForm]; exact ⟨r.idx, r.has⟩
  obtain ⟨b1, e1, l1, hG⟩ := hLoop gs.length (Nat.le_refl _) b0
  obtain ⟨b2, e2, l2, hT⟩ := dIffRefl b1 fregeTop
  obtain ⟨b3, e3, l3, hF⟩ := dIffRefl b2 .falsum
  exact ⟨b3, e1.trans (e2.trans e3), by omega, ⟨hT.mono e3, hF, fun k hk => ((hG k hk).mono e2).mono e3⟩⟩

/-- Lightweight prefix-preserving `CB` output bundle (without semantic `eval_eq` overhead). -/
structure CBOut (N : Nat) (cb0 : CB N) where
  cb : CB N
  wire : InterpWire N
  wire_valid : wire.valid cb.gates.length = true
  len_ge : cb0.gates.length ≤ cb.gates.length
  gates_prefix : ∀ i (hi : i < cb0.gates.length),
    cb.gates[i]'(Nat.lt_of_lt_of_le hi len_ge) = cb0.gates[i]'hi

/-- Pre-circuit of a `CBOut` operation remains a prefix when its post-circuit is a prefix. -/
theorem CBPrefix.of_out {N : Nat} {cb0 : CB N} {gs : List (InterpGate N)}
    (r : CBOut N cb0) (hP : CBPrefix r.cb gs) : CBPrefix cb0 gs :=
  ⟨Nat.le_trans r.len_ge hP.1, fun k hk => by rw [hP.2 k (Nat.lt_of_lt_of_le hk r.len_ge), r.gates_prefix k hk]⟩

/-- Generic mux-disjunction `CB` builder `⋁_{j ∈ js} (mW j ∧ ws[j])` with prefix & length invariants. -/
def cbMuxFold {N k : Nat} (mW : Fin k → InterpWire N) (hm : ∀ j, (mW j).valid 0 = true)
    (ws : List (InterpWire N)) (hwlen : ws.length = k) :
    (js : List (Fin k)) → (cb : CB N) → (∀ w ∈ ws, w.valid cb.gates.length = true) → CBOut N cb
  | [], cb, _ => ⟨cb, .const false, rfl, Nat.le_refl _, fun _ _ => rfl⟩
  | j :: rest, cb, hwf =>
      let r1 := cbAnd cb (mW j) (ws[j.val]'(by omega)) (InterpWire.valid_mono (Nat.zero_le _) (hm j)) (hwf _ (List.getElem_mem _))
      let r2 := cbMuxFold mW hm ws hwlen rest r1.cb (fun w hw => r1.valid_old (hwf w hw))
      let r3 := cbOr r2.cb r1.wire r2.wire (InterpWire.valid_mono r2.len_ge r1.wire_valid) r2.wire_valid
      ⟨r3.cb, r3.wire, r3.wire_valid, Nat.le_trans r1.len_ge (Nat.le_trans r2.len_ge r3.len_ge),
       fun i hi => (r3.gates_prefix i (Nat.lt_of_lt_of_le hi (Nat.le_trans r1.len_ge r2.len_ge))).trans
         ((r2.gates_prefix i (Nat.lt_of_lt_of_le hi r1.len_ge)).trans (r1.gates_prefix i hi))⟩

/-- Exact gate-count increment (`2 * xs.length`) of `cbMuxFold`. -/
theorem cbMuxFold_len {N k : Nat} (mW : Fin k → InterpWire N) (hm : ∀ j, (mW j).valid 0 = true)
    (ws : List (InterpWire N)) (hwlen : ws.length = k) (js : List (Fin k)) (cb : CB N)
    (hwf : ∀ w ∈ ws, w.valid cb.gates.length = true) :
    (cbMuxFold mW hm ws hwlen js cb hwf).cb.gates.length = cb.gates.length + 2 * js.length := by
  induction js generalizing cb with
  | nil => simp [cbMuxFold]
  | cons j rest ih =>
      dsimp only [cbMuxFold]; rw [cbOr_len, ih, cbAnd_len]; simp only [List.length_cons]; omega

/-- Syntactic mux-disjunction formula `⋁_{(m, v) ∈ ps} (m ∧ v)`. -/
def muxList {N : Nat} (ps : List (FregeFormula N × FregeFormula N)) : FregeFormula N :=
  ps.foldr (fun p acc => fregeOr (fregeAnd p.1 p.2) acc) .falsum

/-- Transitive arithmetic combinator chaining two `EFBuilder` line-count bounds. -/
theorem add_step_le {a b c x y : Nat} (h1 : b ≤ a + x) (h2 : c ≤ b + y) :
    c ≤ a + (x + y) := by omega

/-- Inverts `cbMuxFold` inside `EFBuilder` into `fregeIff (wF out.wire) (muxList ...)` in `O(|js|)` steps. -/
theorem cbInv_muxFold {N k Ntot E : Nat} {hyps : List (FregeFormula Ntot)}
    {extDefs : List (FregeFormula (Ntot + E))} {gs : List (InterpGate N)}
    {wF : InterpWire N → FregeFormula (Ntot + E)}
    (mW : Fin k → InterpWire N) (hm : ∀ j, (mW j).valid 0 = true)
    (ws : List (InterpWire N)) (hwlen : ws.length = k) (vS : Fin k → FregeFormula (Ntot + E)) :
    ∀ (js : List (Fin k)) (cb : CB N) (hwf : ∀ w ∈ ws, w.valid cb.gates.length = true)
      (b0 : EFBuilder hyps extDefs),
      CBInv gs wF b0 → CBPrefix (cbMuxFold mW hm ws hwlen js cb hwf).cb gs →
      (∀ j : Fin k, Derives b0 (fregeIff (wF (ws[j.val]'(by omega))) (vS j))) →
      Step b0 (3000 * js.length + 60)
        (fregeIff (wF (cbMuxFold mW hm ws hwlen js cb hwf).wire) (muxList (js.map fun j => (wF (mW j), vS j)))) := by
  intro js; induction js with
  | nil => intro _ _ b0 hInv _ _; exact ⟨b0, Extends.refl b0, Nat.le_add_right _ _, hInv.constFalse⟩
  | cons j rest ih =>
      intro cb hwf b0 hInv hP hWS
      let r1 := cbAnd cb (mW j) (ws[j.val]'(by omega)) (InterpWire.valid_mono (Nat.zero_le _) (hm j)) (hwf _ (List.getElem_mem _))
      let r2 := cbMuxFold mW hm ws hwlen rest r1.cb (fun w hw => r1.valid_old (hwf w hw))
      let r3 := cbOr r2.cb r1.wire r2.wire (InterpWire.valid_mono r2.len_ge r1.wire_valid) r2.wire_valid
      have hP2 : CBPrefix r2.cb gs := CBPrefix.of_res r3 hP
      have hP1 : CBPrefix r1.cb gs := CBPrefix.of_out r2 hP2
      have hA := cbInv_and hInv cb (mW j) (ws[j.val]'(by omega)) (InterpWire.valid_mono (Nat.zero_le _) (hm j)) (hwf _ (List.getElem_mem _)) hP1
      have hO := cbInv_or hInv r2.cb r1.wire r2.wire (InterpWire.valid_mono r2.len_ge r1.wire_valid) r2.wire_valid hP
      obtain ⟨b1, e1, l1, hR⟩ := ih r1.cb (fun w hw => r1.valid_old (hwf w hw)) b0 hInv hP2 hWS
      obtain ⟨b2, e2, l2, hmRefl⟩ := dIffRefl b1 (wF (mW j))
      obtain ⟨b3, e3, l3, hAC⟩ := dIffCongrAnd b2 hmRefl (((hWS j).mono e1).mono e2)
      obtain ⟨b4, e4, l4, hA1⟩ := dIffTrans b3 (((hA.mono e1).mono e2).mono e3) hAC
      obtain ⟨b5, e5, l5, hOC⟩ := dIffCongrOr b4 hA1 (((hR.mono e2).mono e3).mono e4)
      obtain ⟨b6, e6, l6, hd⟩ := dIffTrans b5 (((((hO.mono e1).mono e2).mono e3).mono e4).mono e5) hOC
      have hlen : b6.lines.length ≤ b0.lines.length + (3000 * (j :: rest).length + 60) :=
        Nat.le_trans (add_step_le (add_step_le (add_step_le (add_step_le (add_step_le l1 l2) l3) l4) l5) l6)
          (Nat.add_le_add_left (by simp only [List.length_cons, Nat.mul_add]; omega) _)
      refine ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), hlen, ?_⟩
      change Derives b6 (fregeIff (wF r3.wire) (fregeOr (fregeAnd (wF (mW j)) (vS j)) (muxList (rest.map fun j => (wF (mW j), vS j)))))
      exact hd

/-- State for building `fwdRefl` nodes `0 .. k - 1` up to `yBase instSize s`. -/
structure FwdState (N0 k : Nat) where
  cb : CB N0
  ws : List (InterpWire N0)
  ws_len : ws.length = k
  ws_valid : ∀ w ∈ ws, w.valid cb.gates.length = true

/-- Constructs `fwdRefl` wires for nodes `0 .. k - 1` (`k ≤ yBase instSize s`). -/
def buildFwdNodes (R : CircuitTFNP) (instSize s n mA mB : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (k : Nat) → k ≤ DagLayout.yBase instSize s →
    FwdState ((s + mA) + (DagLayout.witLenB R instSize s + mB) + n) k
  | 0, _ => ⟨CB.empty _, [], rfl, fun _ h => by cases h⟩
  | k + 1, hk =>
      let st := buildFwdNodes R instSize s n mA mB hs h8s k (Nat.le_of_lt hk)
      let N0 := (s + mA) + (DagLayout.witLenB R instSize s + mB) + n
      if h0 : k = 0 then
        ⟨st.cb, st.ws ++ [.const false], by simp [st.ws_len], fun w hw => by
          rcases List.mem_append.mp hw with h | h; exact st.ws_valid w h; obtain rfl := List.mem_singleton.mp h; rfl⟩
      else if h1 : k = 1 then
        let w0 := st.ws[0]'(by rw [st.ws_len]; omega)
        let r := cbImp st.cb w0 w0 (st.ws_valid _ (List.getElem_mem _)) (st.ws_valid _ (List.getElem_mem _))
        ⟨r.cb, st.ws ++ [r.wire], by simp [st.ws_len], fun w hw => by
          rcases List.mem_append.mp hw with h | h; exact r.valid_old (st.ws_valid w h); obtain rfl := List.mem_singleton.mp h; exact r.wire_valid⟩
      else if h2 : k < 2 + s then
        let xw : InterpWire N0 := .lit (BoundedDepthFregeAndInterpolation.splitVarX (s + mA) (DagLayout.witLenB R instSize s + mB) n ⟨k - 2, by omega⟩) true
        ⟨st.cb, st.ws ++ [xw], by simp [st.ws_len], fun w hw => by
          rcases List.mem_append.mp hw with h | h; exact st.ws_valid w h; obtain rfl := List.mem_singleton.mp h; rfl⟩
      else if h3 : k < 2 + 2 * s then
        let i := k - (2 + s)
        let mZ (isR : Bool) : Fin k → InterpWire N0 := fun j =>
          .lit (BoundedDepthFregeAndInterpolation.splitVarZ (s + mA) (DagLayout.witLenB R instSize s + mB) n
            ⟨DagLayout.zChildBit s i j.val isR, DagLayout.zChildBit_lt hs h8s (by omega) (Nat.lt_trans j.isLt h3) isR⟩) true
        let rL := cbMuxFold (mZ false) (fun _ => rfl) st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
        let rR := cbMuxFold (mZ true) (fun _ => rfl) st.ws st.ws_len (List.finRange k) rL.cb (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
        let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
        ⟨rI.cb, st.ws ++ [rI.wire], by simp [st.ws_len], fun w hw => by
          rcases List.mem_append.mp hw with h | h
          · exact rI.valid_old (InterpWire.valid_mono rR.len_ge (InterpWire.valid_mono rL.len_ge (st.ws_valid w h)))
          · obtain rfl := List.mem_singleton.mp h; exact rI.wire_valid⟩
      else
        let wIdx := k - DagLayout.fwdBase s
        have hwIdx : wIdx < (4 * s + 2 * instSize) + dagBudgetConst * (s * s) := by
          dsimp only [wIdx, DagLayout.yBase, DagLayout.fwdBase] at hk ⊢; omega
        let mW (isR : Bool) : Fin k → InterpWire N0 := fun j =>
          .lit (BoundedDepthFregeAndInterpolation.splitVarY (s + mA) (DagLayout.witLenB R instSize s + mB) n
            ⟨DagLayout.witChildBit (DagLayout.totalNodes R instSize s) wIdx j.val isR,
             Nat.lt_of_lt_of_le (DagLayout.witChildBit_lt R instSize s wIdx j.val isR hwIdx (by
               dsimp only [DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase, DagLayout.uNegBase] at *; omega))
               (Nat.le_add_right _ mB)⟩) true
        let rL := cbMuxFold (mW false) (fun _ => rfl) st.ws st.ws_len (List.finRange k) st.cb st.ws_valid
        let rR := cbMuxFold (mW true) (fun _ => rfl) st.ws st.ws_len (List.finRange k) rL.cb (fun w hw => InterpWire.valid_mono rL.len_ge (st.ws_valid w hw))
        let rI := cbImp rR.cb rL.wire rR.wire (InterpWire.valid_mono rR.len_ge rL.wire_valid) rR.wire_valid
        ⟨rI.cb, st.ws ++ [rI.wire], by simp [st.ws_len], fun w hw => by
          rcases List.mem_append.mp hw with h | h
          · exact rI.valid_old (InterpWire.valid_mono rR.len_ge (InterpWire.valid_mono rL.len_ge (st.ws_valid w h)))
          · obtain rfl := List.mem_singleton.mp h; exact rI.wire_valid⟩

/-- Quadratic gate-count bound for `buildFwdNodes`. -/
theorem buildFwdNodes_len_le (R : CircuitTFNP) (instSize s n mA mB : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    ∀ (k : Nat) (hk : k ≤ DagLayout.yBase instSize s),
      (buildFwdNodes R instSize s n mA mB hs h8s k hk).cb.gates.length ≤ 4 * k * k + 2 * k := by
  intro k; induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
      intro hk; have hprev := ih (Nat.le_of_lt hk)
      have hsq : 4 * (k + 1) * (k + 1) = 4 * k * k + 8 * k + 4 := by simp only [Nat.mul_add, Nat.add_mul]; omega
      dsimp only [buildFwdNodes]; split_ifs
      · dsimp only; omega
      · dsimp only; rw [cbImp_len]; omega
      · dsimp only; omega
      · dsimp only; rw [cbImp_len]; erw [cbMuxFold_len, cbMuxFold_len, List.length_finRange]; omega
      · dsimp only; rw [cbImp_len]; erw [cbMuxFold_len, cbMuxFold_len, List.length_finRange]; omega

/-- Forward reduction circuit `fwdRefl` computing `uNode 0 .. uNode (instSize - 1)` from `(x, wB, z)`. -/
def fwdRefl (R : CircuitTFNP) (instSize s n mA mB : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    MultiCircuit ((s + mA) + (DagLayout.witLenB R instSize s + mB) + n) instSize :=
  let st := buildFwdNodes R instSize s n mA mB hs h8s (DagLayout.yBase instSize s) (Nat.le_refl _)
  { gates := st.cb.gates
    outputs := (List.finRange instSize).map fun k => st.ws.getD (DagLayout.uNode instSize s k.val) (.const false)
    outputs_len := by simp }

/-- `fwdRefl` is a well-formed `MultiCircuit`. -/
theorem fwdRefl_wf (R : CircuitTFNP) (instSize s n mA mB : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (fwdRefl R instSize s n mA mB hs h8s).WellFormed := by
  dsimp only [fwdRefl]
  set st := buildFwdNodes R instSize s n mA mB hs h8s (DagLayout.yBase instSize s) (Nat.le_refl _)
  refine ⟨fun w hw => ?_, st.cb.wf⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hw
  have hlt : DagLayout.uNode instSize s k.val < st.ws.length := by rw [st.ws_len]; dsimp only [DagLayout.uNode, DagLayout.yBase]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact st.ws_valid _ (List.getElem_mem hlt)

/-- Quadratic size bound for `fwdRefl`. -/
theorem fwdRefl_size_le (R : CircuitTFNP) (instSize s n mA mB : Nat) (hs : 0 < s) (h8s : 8 * (s * s) ≤ n) :
    (fwdRefl R instSize s n mA mB hs h8s).size ≤
      4 * (DagLayout.yBase instSize s) * (DagLayout.yBase instSize s) + 2 * DagLayout.yBase instSize s + instSize := by
  dsimp only [fwdRefl, MultiCircuit.size]
  have h := buildFwdNodes_len_le R instSize s n mA mB hs h8s (DagLayout.yBase instSize s) (Nat.le_refl _)
  omega


end Reflection

end PNP.EFTFNPCanonicalPair
