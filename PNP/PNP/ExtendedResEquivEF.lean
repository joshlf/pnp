/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedResAndPRCore
import PNP.ExtendedAndSubstitutionFregeCore
import PNP.ExtendedAndSubstitutionFregeEquiv

/-!
# Polynomial-Size Equivalence `ER ≡_p EF` (`erToEF`, `efToER`, `er_p_equiv_ef`)

This module establishes the constructive bidirectional polynomial-size simulation between
Tseitin (1968) Extended Resolution (`ERProof`) and Cook–Reckhow Extended Frege (`EFProof`,
`PEFDeriv`), and wires `ERProof` refutations directly into `efRefutationVerifier`.

## Main Components

1. **Tseitin `ER → EF` (`erToEF`, `ef_p_simulates_er_steps`, `ef_p_simulates_er`):**
   - Defines AST symbol size (`FregeFormula.formSize`, `EFDeriv.symbolSize`, `EFProof.symbolSize`)
     and symbol-measured Extended Frege (`efSymbolSystem`).
   - Compiles any `ERProof cnf` constructively into an `EFProof cnf` in polynomial step and symbol
     size, and bridges `ERProof` directly to `PEFDeriv` (`erProofToPEFDeriv`) and
     `efRefutationVerifier` (`erProof_accepted_by_efRefutationVerifier`).
2. **Hash-Consed `EF → ER` (`efToER`, `er_p_simulates_ef`, `er_p_equiv_ef`):**
   - Exposes reusable `DAGResStepOut` clausal combinators and raw Tseitin gate tables (`RawWire`,
     `RawGate`, `rawGateToERDef`) for downstream clausal simulations.
   - Two-pass Tseitin wire compiler translating any `EFProof cnf` into an `ERProof cnf` of size
     `≤ 30 * (symbolSize + cnfSize + n + 2)^2`, establishing `er_p_equiv_ef`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedResAndPR

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.ExtendedAndSubstitutionFrege
open PNP.BussFregePHP
open PNP.OptimalProofSystems

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

private theorem litToFrege_eval_cf {n : Nat} (l : Lit n) (a : Assignment n) :
    (litToFrege l).eval a = l.eval a := by
  rcases l with ⟨v, (_ | _)⟩
  · change (!(a v) || false) = (a v == false)
    cases a v <;> rfl
  · change a v = (a v == true)
    cases a v <;> rfl

private theorem clauseToFrege_eval_cf {n : Nat} :
    ∀ (c : Clause n) (a : Assignment n), (clauseToFrege c).eval a = c.eval a
  | [], _ => rfl
  | l :: ls, a => by
      change (!((litToFrege l).neg.eval a) || (clauseToFrege ls).eval a) =
        (l.eval a || Clause.eval ls a)
      rw [clauseToFrege_eval_cf ls a]
      have hl := litToFrege_eval_cf l a
      dsimp only [FregeFormula.neg, FregeFormula.eval]
      rw [hl]
      cases l.eval a <;> rfl

/-- Constructive `Classical.choice`-free soundness of `EFProof` (`[propext, Quot.sound]`). -/
theorem ef_sound_choiceFree {n : Nat} {cnf : CNF n} (π : EFProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hhyps : ∀ φ ∈ cnf.map clauseToFrege, φ.eval a = true := by
        intro φ hφ
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hφ
        rw [clauseToFrege_eval_cf]
        exact (CNF.eval_eq_true_iff cnf a).mp ha c hc
      cases efDeriv_sound π a hhyps

/-! ## Section 1: Tseitin `ER → EF` Compiler (`erToEF`, `ef_p_simulates_er`) -/

/-- Syntactic AST symbol size of a `FregeFormula` (each variable, constant, and implication counts `1`). -/
def _root_.PNP.BoundedDepthFregeAndInterpolation.FregeFormula.formSize {N : Nat} :
    FregeFormula N → Nat
  | .var _ => 1
  | .falsum => 1
  | .imp φ ψ => 1 + φ.formSize + ψ.formSize

/-- Every `FregeFormula` has positive AST symbol size (`1 ≤ φ.formSize`). -/
theorem FregeFormula.formSize_pos {N : Nat} (φ : FregeFormula N) : 1 ≤ φ.formSize := by
  cases φ with
  | var _ => simp [FregeFormula.formSize]
  | falsum => simp [FregeFormula.formSize]
  | imp _ _ => simp [FregeFormula.formSize]; omega

private theorem formSize_liftFormula {n m : Nat} (φ : FregeFormula n) :
    (liftFormula m φ).formSize = φ.formSize := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp α β ih1 ih2 => simp [liftFormula, FregeFormula.formSize, ih1, ih2]

private theorem formSize_litToFrege_le {N : Nat} (l : Lit N) : (litToFrege l).formSize ≤ 3 := by
  dsimp only [litToFrege]
  cases l.sign <;> simp [FregeFormula.neg, FregeFormula.formSize]

private theorem formSize_clauseToFrege_le {N : Nat} :
    ∀ (c : Clause N), (clauseToFrege c).formSize ≤ 6 * c.length + 1
  | [] => by simp [clauseToFrege, FregeFormula.formSize]
  | l :: ls => by
      dsimp only [clauseToFrege, FregeFormula.neg, FregeFormula.formSize, List.length_cons]
      have hl := formSize_litToFrege_le l
      have hls := formSize_clauseToFrege_le ls
      omega

/-- Sum of `FregeFormula.formSize` across a list of formulas. -/
def fregeListFormSize {N : Nat} (fs : List (FregeFormula N)) : Nat :=
  fs.foldl (fun acc φ => acc + φ.formSize) 0

private theorem fregeListFormSize_foldl_add {N : Nat} (fs : List (FregeFormula N)) (init : Nat) :
    fs.foldl (fun acc φ => acc + φ.formSize) init = init + fregeListFormSize fs := by
  induction fs generalizing init with
  | nil => exact (Nat.add_zero init).symm
  | cons φ rest ih =>
      have hcons : fregeListFormSize (φ :: rest) = φ.formSize + fregeListFormSize rest := by
        dsimp only [fregeListFormSize]; simp only [List.foldl_cons, Nat.zero_add]; exact ih φ.formSize
      simp only [List.foldl_cons]
      rw [ih (init + φ.formSize), hcons, Nat.add_assoc]

private theorem fregeListFormSize_le_mul {N : Nat} (fs : List (FregeFormula N)) (B : Nat)
    (hB : ∀ φ ∈ fs, φ.formSize ≤ B) :
    fregeListFormSize fs ≤ fs.length * B := by
  induction fs with
  | nil => simp [fregeListFormSize]
  | cons φ rest ih =>
      dsimp only [fregeListFormSize]
      simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.add_mul, Nat.one_mul]
      rw [fregeListFormSize_foldl_add]
      have h1 := hB φ List.mem_cons_self
      have h2 := ih (fun ψ hψ => hB ψ (List.mem_cons_of_mem _ hψ))
      omega

/-- Cook–Reckhow symbol size of an `EFDeriv`: sum of AST sizes across `extDefs` and all derived lines. -/
def _root_.PNP.ExtendedFregeTFNPWitnessing.EFDeriv.symbolSize {n : Nat}
    {hyps : List (FregeFormula n)} {goal : FregeFormula n} (π : EFDeriv hyps goal) : Nat :=
  fregeListFormSize π.extDefs + fregeListFormSize (efRun π.extDefs [] π.steps)

/-- Cook–Reckhow symbol size of an `EFProof cnf`. -/
def _root_.PNP.ExtendedFregeTFNPWitnessing.EFProof.symbolSize {n : Nat} {cnf : CNF n}
    (π : EFProof cnf) : Nat :=
  EFDeriv.symbolSize π

/-- Cook–Reckhow symbol-measured Extended Frege (`EF`) packaged as a `CNFProofSystem`. -/
def efSymbolSystem : CNFProofSystem where
  Proof := EFProof
  size := EFProof.symbolSize
  sound := ef_sound_choiceFree

private def efMaxForm {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) (B : Nat) : Prop :=
  ∀ φ ∈ b.lines, φ.formSize ≤ B

private theorem efB_push_len {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) :
    (b.push s hs).lines.length = b.lines.length + 1 := by
  dsimp only [EFBuilder.push]; rw [List.length_append, List.length_singleton]

private theorem efB_push_lt {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) :
    b.lines.length < (b.push s hs).lines.length := by
  rw [efB_push_len]; exact Nat.lt_succ_self _

private theorem efB_push_maxForm {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (s : EFStep n m) (hs : s.isValid hyps extDefs b.lines = true) {B : Nat}
    (hb : efMaxForm b B) (hf : (s.formula extDefs b.lines).formSize ≤ B) :
    efMaxForm (b.push s hs) B := by
  intro φ hφ
  dsimp only [EFBuilder.push] at hφ
  rcases List.mem_append.mp hφ with h1 | h2
  · exact hb φ h1
  · obtain rfl := List.mem_singleton.mp h2; exact hf

private theorem efB_hasLine_mem {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {i : Nat} {φ : FregeFormula (n + m)} (h : b.HasLine i φ) : φ ∈ b.lines := by
  obtain ⟨hlt, heq⟩ := h
  rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

private structure EFStepOut {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (bound B : Nat) (goal : FregeFormula (n + m)) where
  out : EFBuilder hyps extDefs
  lt : b.lines.length < out.lines.length
  up : out.lines.length ≤ b.lines.length + bound
  maxF : efMaxForm out B
  mono : ∀ i χ, b.HasLine i χ → out.HasLine i χ
  last : out.HasLine (out.lines.length - 1) goal

private def efStepWeaken {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {k1 k2 B : Nat} {g : FregeFormula (n + m)}
    (s : EFStepOut b k1 B g) (hk : k1 ≤ k2) : EFStepOut b k2 B g where
  out := s.out
  lt := s.lt
  up := by have := s.up; omega
  maxF := s.maxF
  mono := s.mono
  last := s.last

private def efStepCast {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {k1 k2 B : Nat} {g1 g2 : FregeFormula (n + m)}
    (s : EFStepOut b k1 B g1) (hk : k1 ≤ k2) (hg : g1 = g2) : EFStepOut b k2 B g2 where
  out := s.out
  lt := s.lt
  up := by have := s.up; omega
  maxF := s.maxF
  mono := s.mono
  last := hg ▸ s.last

private def efStepSeq {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs}
    {k1 k2 B : Nat} {g1 g2 : FregeFormula (n + m)}
    (s1 : EFStepOut b k1 B g1)
    (s2 : (b1 : EFBuilder hyps extDefs) → efMaxForm b1 B →
      (∀ i χ, b.HasLine i χ → b1.HasLine i χ) →
      (i1 : Nat) → b1.HasLine i1 g1 → EFStepOut b1 k2 B g2) :
    EFStepOut b (k1 + k2) B g2 :=
  let r2 := s2 s1.out s1.maxF s1.mono (s1.out.lines.length - 1) s1.last
  { out := r2.out
    lt := Nat.lt_trans s1.lt r2.lt
    up := by have := s1.up; have := r2.up; omega
    maxF := r2.maxF
    mono := fun i χ hi => r2.mono i χ (s1.mono i χ hi)
    last := r2.last }

private def efPushStepOut {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {B : Nat} (hb : efMaxForm b B) (s : EFStep n m)
    (hs : s.isValid hyps extDefs b.lines = true)
    {goal : FregeFormula (n + m)} (hf : s.formula extDefs b.lines = goal)
    (hfs : goal.formSize ≤ B) : EFStepOut b 1 B goal where
  out := b.push s hs
  lt := efB_push_lt b s hs
  up := Nat.le_of_eq (efB_push_len b s hs)
  maxF := efB_push_maxForm b s hs hb (by rw [hf]; exact hfs)
  mono := fun _ _ hi => b.hasLine_push_old s hs hi
  last := by have hl := b.hasLine_push_last s hs; rwa [hf] at hl

private def efPushK {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (X Y : FregeFormula (n + m))
    (hB : 2 * X.formSize + Y.formSize + 2 ≤ B) :
    EFStepOut b 1 B (X.imp (Y.imp X)) :=
  efPushStepOut b hb (.axK X Y) rfl rfl (by dsimp only [FregeFormula.formSize]; omega)

private def efPushS {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (X Y Z : FregeFormula (n + m))
    (hB : 3 * X.formSize + 2 * Y.formSize + 2 * Z.formSize + 6 ≤ B) :
    EFStepOut b 1 B ((X.imp (Y.imp Z)).imp ((X.imp Y).imp (X.imp Z))) :=
  efPushStepOut b hb (.axS X Y Z) rfl rfl (by dsimp only [FregeFormula.formSize]; omega)

private def efPushDN {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (X : FregeFormula (n + m))
    (hB : 2 * X.formSize + 5 ≤ B) :
    EFStepOut b 1 B (X.neg.neg.imp X) :=
  efPushStepOut b hb (.axDN X) rfl rfl (by dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega)

private def efPushMPB {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) {φ ψ : FregeFormula (n + m)} (iA iImp : Nat)
    (hA : b.HasLine iA φ) (hImp : b.HasLine iImp (φ.imp ψ)) :
    EFStepOut b 1 B ψ :=
  have hv : (EFStep.mp iA iImp).isValid hyps extDefs b.lines = true := by
    simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hA.1, hImp.1, hImp.2, hA.2, and_self]
  have hf : (EFStep.mp iA iImp).formula extDefs b.lines = ψ := by simp only [EFStep.formula, hImp.2]
  have hψB : ψ.formSize ≤ B := by
    have himpB := hb (φ.imp ψ) (efB_hasLine_mem hImp)
    dsimp only [FregeFormula.formSize] at himpB; omega
  efPushStepOut b hb (.mp iA iImp) hv hf hψB

private def efImpId {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (A : FregeFormula (n + m)) (hB : 9 * A.formSize + 8 ≤ B) :
    EFStepOut b 5 B (A.imp A) :=
  efStepWeaken
    (efStepSeq (efPushK b hb A (A.imp A) (by dsimp only [FregeFormula.formSize]; omega))
      fun b1 hb1 _ i1 h1 =>
      efStepSeq (efPushK b1 hb1 A A (by omega)) fun b2 hb2 hm2 i2 h2 =>
        efStepSeq (efPushS b2 hb2 A (A.imp A) A (by dsimp only [FregeFormula.formSize]; omega))
          fun b3 hb3 hm3 i3 h3 =>
          efStepSeq (efPushMPB b3 hb3 i1 i3 (hm3 _ _ (hm2 _ _ h1)) h3) fun b4 hb4 hm4 i4 h4 =>
            efPushMPB b4 hb4 i2 i4 (hm4 _ _ (hm3 _ _ h2)) h4)
    (by decide)

private def efLiftImp {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (C : FregeFormula (n + m)) {A : FregeFormula (n + m)}
    (iA : Nat) (hA : b.HasLine iA A) (hB : 2 * A.formSize + C.formSize + 2 ≤ B) :
    EFStepOut b 2 B (C.imp A) :=
  efStepSeq (efPushK b hb A C hB) fun b1 hb1 hm1 iK hK =>
    efPushMPB b1 hb1 iA iK (hm1 _ _ hA) hK

private def efMPUnder {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) {P X Y : FregeFormula (n + m)} (iPX iPXY : Nat)
    (hPX : b.HasLine iPX (P.imp X)) (hPXY : b.HasLine iPXY (P.imp (X.imp Y)))
    (hB : 3 * P.formSize + 2 * X.formSize + 2 * Y.formSize + 6 ≤ B) :
    EFStepOut b 3 B (P.imp Y) :=
  efStepWeaken
    (efStepSeq (efPushS b hb P X Y hB) fun b1 hb1 hm1 iS hS =>
      efStepSeq (efPushMPB b1 hb1 iPXY iS (hm1 _ _ hPXY) hS) fun b2 hb2 hm2 iM hM =>
        efPushMPB b2 hb2 iPX iM (hm2 _ _ (hm1 _ _ hPX)) hM)
    (by decide)

private def efSyl {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) {A B0 C : FregeFormula (n + m)} (iAB iBC : Nat)
    (hAB : b.HasLine iAB (A.imp B0)) (hBC : b.HasLine iBC (B0.imp C))
    (hB : 3 * A.formSize + 2 * B0.formSize + 2 * C.formSize + 6 ≤ B) :
    EFStepOut b 5 B (A.imp C) :=
  efStepWeaken
    (efStepSeq (efLiftImp b hb A iBC hBC (by dsimp only [FregeFormula.formSize]; omega))
      fun b1 hb1 hm1 i1 h1 =>
      efMPUnder b1 hb1 iAB i1 (hm1 _ _ hAB) h1 hB)
    (by decide)

private def efImpComp {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (X Y Z : FregeFormula (n + m))
    (hB : 7 * X.formSize + 7 * Y.formSize + 7 * Z.formSize + 20 ≤ B) :
    EFStepOut b 7 B ((Y.imp Z).imp ((X.imp Y).imp (X.imp Z))) :=
  efStepWeaken
    (efStepSeq (efPushK b hb (Y.imp Z) X (by dsimp only [FregeFormula.formSize]; omega))
      fun b1 hb1 _ i1 h1 =>
      efStepSeq (efPushS b1 hb1 X Y Z (by omega)) fun b2 hb2 hm2 i2 h2 =>
        efSyl b2 hb2 i1 i2 (hm2 _ _ h1) h2 (by dsimp only [FregeFormula.formSize]; omega))
    (by decide)

private def efEfq {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) (A : FregeFormula (n + m)) (hB : 6 * A.formSize + 20 ≤ B) :
    EFStepOut b 7 B (.imp .falsum A) :=
  efStepWeaken
    (efStepSeq (efPushK b hb .falsum A.neg
        (by dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega)) fun b1 hb1 _ i1 h1 =>
      efStepSeq (efPushDN b1 hb1 A (by omega)) fun b2 hb2 hm2 i2 h2 =>
        efSyl b2 hb2 i1 i2 (hm2 _ _ h1) h2
          (by dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega))
    (by decide)

private def efSwapImp {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) {X Y Z : FregeFormula (n + m)} (iXYZ : Nat)
    (hXYZ : b.HasLine iXYZ (X.imp (Y.imp Z)))
    (hB : 5 * X.formSize + 5 * Y.formSize + 3 * Z.formSize + 12 ≤ B) :
    EFStepOut b 8 B (Y.imp (X.imp Z)) :=
  efStepWeaken
    (efStepSeq (efPushS b hb X Y Z (by omega)) fun b1 hb1 hm1 iS hS =>
      efStepSeq (efPushMPB b1 hb1 iXYZ iS (hm1 _ _ hXYZ) hS) fun b2 hb2 _ i2 h2 =>
        efStepSeq (efPushK b2 hb2 Y X (by omega)) fun b3 hb3 hm3 i3 h3 =>
          efSyl b3 hb3 i3 i2 h3 (hm3 _ _ h2) (by dsimp only [FregeFormula.formSize]; omega))
    (by decide)

private def efContrapose {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) {X Y : FregeFormula (n + m)} (iXY : Nat)
    (hXY : b.HasLine iXY (X.imp Y))
    (hB : 10 * X.formSize + 10 * Y.formSize + 35 ≤ B) :
    EFStepOut b 16 B (Y.neg.imp X.neg) :=
  efStepWeaken
    (efStepSeq (efImpComp b hb X Y .falsum
        (by dsimp only [FregeFormula.formSize]; omega)) fun b1 hb1 hm1 iC hC =>
      efStepSeq (efSwapImp b1 hb1 iC hC
        (by dsimp only [FregeFormula.formSize]; omega)) fun b2 hb2 hm2 iSw hSw =>
        efPushMPB b2 hb2 iXY iSw (hm2 _ _ (hm1 _ _ hXY)) hSw)
    (by decide)

private def efCaseSplit {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) {B : Nat}
    (hb : efMaxForm b B) {L R : FregeFormula (n + m)} (iPos iNeg : Nat)
    (hPos : b.HasLine iPos (L.imp R)) (hNeg : b.HasLine iNeg (L.neg.imp R))
    (hB : 12 * L.formSize + 12 * R.formSize + 45 ≤ B) :
    EFStepOut b 31 B R :=
  efStepWeaken
    (efStepSeq (efContrapose b hb iPos hPos (by omega)) fun b1 hb1 hm1 iC hC =>
      efStepSeq (efSyl b1 hb1 iC iNeg hC (hm1 _ _ hNeg)
        (by dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega)) fun b2 hb2 _ iRR hRR =>
        efStepSeq (efImpId b2 hb2 R.neg
          (by dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega)) fun b3 hb3 hm3 iId hId =>
          efStepSeq (efMPUnder b3 hb3 iRR iId (hm3 _ _ hRR) hId
            (by dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega)) fun b4 hb4 _ iNN hNN =>
            efStepSeq (efPushDN b4 hb4 R (by omega)) fun b5 hb5 hm5 iDN hDN =>
              efPushMPB b5 hb5 iNN iDN (hm5 _ _ hNN) hDN)
    (by decide)

/-- Deduplicated canonical form of a clause ordering variables by `List.finRange N`. -/
def canonClause {N : Nat} (c : Clause N) : Clause N :=
  (List.finRange N).flatMap fun v =>
    (if memBool ⟨v, true⟩ c then [(⟨v, true⟩ : Lit N)] else []) ++
    (if memBool ⟨v, false⟩ c then [(⟨v, false⟩ : Lit N)] else [])

/-- Literal membership in `canonClause c` is equivalent to membership in `c`. -/
theorem mem_canonClause {N : Nat} (c : Clause N) (l : Lit N) :
    l ∈ canonClause c ↔ l ∈ c := by
  dsimp only [canonClause]; rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, _, hv⟩
    rcases List.mem_append.mp hv with h1 | h2
    · by_cases ht : memBool ⟨v, true⟩ c = true
      · rw [ite_pos_eq ht] at h1; obtain rfl := List.mem_singleton.mp h1; exact memBool_iff.mp ht
      · rw [ite_neg_eq ht] at h1; cases h1
    · by_cases hf : memBool ⟨v, false⟩ c = true
      · rw [ite_pos_eq hf] at h2; obtain rfl := List.mem_singleton.mp h2; exact memBool_iff.mp hf
      · rw [ite_neg_eq hf] at h2; cases h2
  · intro hl
    refine ⟨l.var, List.mem_finRange l.var, ?_⟩
    rcases l with ⟨v, (_ | _)⟩
    · refine List.mem_append_right _ ?_; rw [ite_pos_eq (memBool_iff.mpr hl)]; exact List.mem_singleton_self _
    · refine List.mem_append_left _ ?_; rw [ite_pos_eq (memBool_iff.mpr hl)]; exact List.mem_singleton_self _

/-- Canonicalizing the empty clause yields `[]`. -/
theorem canonClause_nil {N : Nat} : canonClause ([] : Clause N) = [] :=
  List.flatMap_eq_nil_iff.mpr fun _ _ => rfl

/-- Every canonicalized clause over `N` variables has length at most `2 * N`. -/
theorem canonClause_length_le {N : Nat} (c : Clause N) :
    (canonClause c).length ≤ 2 * N := by
  dsimp only [canonClause]
  suffices h : ∀ (vs : List (Fin N)),
      (vs.flatMap fun v =>
        (if memBool ⟨v, true⟩ c then [(⟨v, true⟩ : Lit N)] else []) ++
        (if memBool ⟨v, false⟩ c then [(⟨v, false⟩ : Lit N)] else [])).length ≤ 2 * vs.length by
    have hfin := h (List.finRange N)
    rwa [List.length_finRange] at hfin
  intro vs; induction vs with
  | nil => simp
  | cons v vs ih =>
      have hv1 : (if memBool ⟨v, true⟩ c then [(⟨v, true⟩ : Lit N)] else []).length ≤ 1 := by
        cases memBool ⟨v, true⟩ c <;> simp
      have hv2 : (if memBool ⟨v, false⟩ c then [(⟨v, false⟩ : Lit N)] else []).length ≤ 1 := by
        cases memBool ⟨v, false⟩ c <;> simp
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega

private theorem formSize_litNeg_le {N : Nat} (l : Lit N) : (litToFrege l).neg.formSize ≤ 5 := by
  have := formSize_litToFrege_le l
  dsimp only [FregeFormula.neg, FregeFormula.formSize]; omega

private theorem liftFormula_litToFrege {n k : Nat} (l : Lit n) :
    liftFormula k (litToFrege l) = litToFrege (liftLit k l) := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

private theorem liftFormula_clauseToFrege {n k : Nat} :
    ∀ (c : Clause n), liftFormula k (clauseToFrege c) = clauseToFrege (liftClause k c)
  | [] => rfl
  | l :: ls => by
      change ((liftFormula k (litToFrege l)).neg).imp (liftFormula k (clauseToFrege ls)) =
        ((litToFrege (liftLit k l)).neg).imp (clauseToFrege (liftClause k ls))
      rw [liftFormula_litToFrege, liftFormula_clauseToFrege ls]

private def erFormB (W : Nat) : Nat :=
  100 * (W + 3)

private def emitLitImpClause {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {W : Nat} (l : Lit (n + m)) :
    (c2 : Clause (n + m)) → l ∈ c2 → c2.length ≤ W + 1 →
    (b : EFBuilder hyps extDefs) → efMaxForm b (erFormB W) →
    EFStepOut b (6 * c2.length + 19) (erFormB W) ((litToFrege l).imp (clauseToFrege c2))
  | [], hl, _, _, _ => False.elim (by cases hl)
  | x :: xs, hl, hc2W, b, hb =>
      if heq : x = l then
        let L := litToFrege l; let R := clauseToFrege xs
        have hFB : 6 * xs.length + 1 ≤ 6 * W + 7 := by simp only [List.length_cons] at hc2W; omega
        have hL := formSize_litToFrege_le l; have hR := formSize_clauseToFrege_le xs
        efStepCast
          (efStepSeq (efEfq b hb R (by dsimp only [erFormB, R]; omega)) fun b1 hb1 _ i1 h1 =>
            efStepSeq (efLiftImp b1 hb1 L i1 h1
              (by dsimp only [erFormB, L, R, FregeFormula.formSize]; omega)) fun b2 hb2 _ i2 h2 =>
              efStepSeq (efPushS b2 hb2 L .falsum R
                (by dsimp only [erFormB, L, R, FregeFormula.formSize]; omega)) fun b3 hb3 hm3 i3 h3 =>
                efStepSeq (efPushMPB b3 hb3 i2 i3 (hm3 _ _ h2) h3) fun b4 hb4 _ i4 h4 =>
                  efSwapImp b4 hb4 i4 h4
                    (by dsimp only [erFormB, L, R, FregeFormula.neg, FregeFormula.formSize]; omega))
          (by simp only [List.length_cons]; omega)
          (by dsimp only [L, R]; rw [heq]; rfl)
      else
        have hmem_xs : l ∈ xs := (List.mem_cons.mp hl).resolve_left (Ne.symm heq)
        have hxsW : xs.length ≤ W + 1 := by simp only [List.length_cons] at hc2W; omega
        let L := litToFrege l; let Q := (litToFrege x).neg; let R := clauseToFrege xs
        have hL := formSize_litToFrege_le l; have hQ := formSize_litNeg_le x
        have hR := formSize_clauseToFrege_le xs
        efStepWeaken
          (efStepSeq (emitLitImpClause l xs hmem_xs hxsW b hb) fun b1 hb1 _ iSub hSub =>
            efStepSeq (efPushK b1 hb1 R Q
              (by dsimp only [erFormB, R, Q]; omega)) fun b2 hb2 hm2 iK hK =>
              efSyl b2 hb2 iSub iK (hm2 _ _ hSub) hK
                (by dsimp only [erFormB, L, Q, R, clauseToFrege, FregeFormula.formSize]; omega))
          (by simp only [List.length_cons]; omega)

private def emitClauseContraLoop {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {W : Nat} (c2 : Clause (n + m)) (hc2W : c2.length ≤ W + 1) :
    (c1 : Clause (n + m)) → (∀ l ∈ c1, l ∈ c2) → c1.length ≤ W + 1 →
    (b : EFBuilder hyps extDefs) → efMaxForm b (erFormB W) →
    (iCur : Nat) → b.HasLine iCur ((clauseToFrege c2).neg.imp (clauseToFrege c1)) →
    EFStepOut b (c1.length * (6 * c2.length + 38) + 2) (erFormB W) (clauseToFrege c2)
  | [], _, _, b, hb, iCur, hCur =>
      have hB2 := formSize_clauseToFrege_le c2
      efStepWeaken
        (efStepSeq (efPushDN b hb (clauseToFrege c2) (by dsimp only [erFormB]; omega))
          fun b1 hb1 hm1 iDN hDN =>
          efPushMPB b1 hb1 iCur iDN (hm1 _ _ hCur) hDN)
        (by simp)
  | l :: ls, hsub, hc1W, b, hb, iCur, hCur =>
      have hlsW : ls.length ≤ W + 1 := by simp only [List.length_cons] at hc1W; omega
      have hB2 := formSize_clauseToFrege_le c2; have hA := formSize_clauseToFrege_le ls
      have hL := formSize_litToFrege_le l; have hLn := formSize_litNeg_le l
      efStepWeaken
        (efStepSeq (emitLitImpClause l c2 (hsub l List.mem_cons_self) hc2W b hb)
          fun b1 hb1 hm1 iImp hImp =>
          efStepSeq (efContrapose b1 hb1 iImp hImp (by dsimp only [erFormB]; omega))
            fun b2 hb2 hm2 iCon hCon =>
            efStepSeq (efMPUnder b2 hb2 iCon iCur hCon (hm2 _ _ (hm1 _ _ hCur))
              (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
              fun b3 hb3 _ iNext hNext =>
              emitClauseContraLoop c2 hc2W ls (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
                hlsW b3 hb3 iNext hNext)
        (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

private def emitClauseSubEF {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {W : Nat} (b : EFBuilder hyps extDefs)
    (hb : efMaxForm b (erFormB W))
    (c1 c2 : Clause (n + m)) (hsub : ∀ l ∈ c1, l ∈ c2)
    (hc1W : c1.length ≤ W + 1) (hc2W : c2.length ≤ W + 1)
    (i1 : Nat) (h1 : b.HasLine i1 (clauseToFrege c1)) :
    EFStepOut b (46 * (W + 2) * (W + 2)) (erFormB W) (clauseToFrege c2) :=
  have h1s := formSize_clauseToFrege_le c1; have h2s := formSize_clauseToFrege_le c2
  efStepWeaken
    (efStepSeq (efLiftImp b hb (clauseToFrege c2).neg i1 h1
        (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
      fun b1 hb1 _ iCur hCur =>
      emitClauseContraLoop c2 hc2W c1 hsub hc1W b1 hb1 iCur hCur)
    (by have hrhs : 6 * c2.length + 38 ≤ 44 * (W + 2) := by omega
        have hmul : c1.length * (6 * c2.length + 38) ≤ (W + 2) * (44 * (W + 2)) :=
          Nat.mul_le_mul (by omega) hrhs
        have hassoc : (W + 2) * (44 * (W + 2)) = 44 * (W + 2) * (W + 2) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hpos : 4 ≤ 2 * (W + 2) * (W + 2) :=
          Nat.le_trans (by decide : 4 ≤ 2 * 2 * 2)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega))
        have h46 : 44 * (W + 2) * (W + 2) + 2 * (W + 2) * (W + 2) = 46 * (W + 2) * (W + 2) := by
          simp only [← Nat.add_mul]
        omega)

private def findLiftedBaseClause {n k : Nat} :
    (cnf : CNF n) → (c : Clause (n + k)) → c ∈ liftCNF k cnf →
    { D : Clause n // D ∈ cnf ∧ liftClause k D = c }
  | [], _, h => False.elim (by cases h)
  | D :: Ds, c, h =>
      if heq : liftClause k D = c then ⟨D, List.mem_cons_self, heq⟩
      else
        let ⟨D', hm, hf⟩ := findLiftedBaseClause Ds c ((List.mem_cons.mp h).resolve_left (Ne.symm heq))
        ⟨D', List.mem_cons_of_mem _ hm, hf⟩

private def findTseitinExtClause {n k : Nat} (c : Clause (n + k)) :
    (idx : Nat) → (defs : List (ERExtDef (n + k))) → idx + defs.length ≤ k →
    c ∈ erAllExtClauses n k idx defs →
    { p : Fin k × ERExtDef (n + k) //
      defs[p.1.val - idx]? = some p.2 ∧ idx ≤ p.1.val ∧
      c ∈ tseitinAndClauses ⟨n + p.1.val, Nat.add_lt_add_left p.1.isLt n⟩ p.2 }
  | _, [], _, h => False.elim (by cases h)
  | idx, d :: rest, hlen, h =>
      have hik : idx < k := by rw [List.length_cons] at hlen; omega
      have hlt : n + idx < n + k := Nat.add_lt_add_left hik n
      have hmem : c ∈ tseitinAndClauses ⟨n + idx, hlt⟩ d ++ erAllExtClauses n k (idx + 1) rest := by
        dsimp only [erAllExtClauses] at h; rwa [dite_pos_eq hlt] at h
      if hc : memBool c (tseitinAndClauses ⟨n + idx, hlt⟩ d) = true then
        ⟨(⟨idx, hik⟩, d), by rw [Nat.sub_self]; rfl, Nat.le_refl _, memBool_iff.mp hc⟩
      else
        have htail := (List.mem_append.mp hmem).resolve_left (fun hm => hc (memBool_iff.mpr hm))
        let res := findTseitinExtClause c (idx + 1) rest (by rw [List.length_cons] at hlen; omega) htail
        ⟨res.1,
         by have hget := res.2.1; have hle := res.2.2.1
            rw [show res.1.1.val - idx = (res.1.1.val - (idx + 1)) + 1 by omega, List.getElem?_cons_succ]
            exact hget,
         by have := res.2.2.1; omega, res.2.2.2⟩

private theorem clause_length_le_cnfSize {n : Nat} :
    ∀ {cnf : CNF n} {D : Clause n}, D ∈ cnf → D.length ≤ cnfSize cnf
  | [], _, h => False.elim (by cases h)
  | _ :: _, _, h => by
      dsimp only [cnfSize]; rcases List.mem_cons.mp h with rfl | hr
      · omega
      · have := clause_length_le_cnfSize hr; omega

private theorem erDefs_to_efExtValid {n k : Nat} :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))),
      erExtDefsValid n k idx defs = true →
      extDefsValid n k idx (defs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2)) = true
  | _, [], _ => rfl
  | idx, d :: rest, hv => by
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [List.map_cons, extDefsValid, Bool.and_eq_true]
      refine ⟨?_, erDefs_to_efExtValid (idx + 1) rest hv.2⟩
      have hl : ∀ (l : Lit (n + k)), l.var.val < n + idx →
          formulaUsesVarsLt (n + idx) (litToFrege l) = true := fun l hlt => by
        rcases l with ⟨v, (_ | _)⟩ <;> simp [litToFrege, FregeFormula.neg, formulaUsesVarsLt, hlt]
      simp [fregeAnd, FregeFormula.neg, formulaUsesVarsLt, hl d.lit1 hv.1.1, hl d.lit2 hv.1.2]

private def emitNegCancelEF {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {W : Nat} :
    (l : Lit (n + m)) → (b : EFBuilder hyps extDefs) → efMaxForm b (erFormB W) →
    EFStepOut b 5 (erFormB W) ((litToFrege l.neg).neg.imp (litToFrege l))
  | ⟨v, true⟩, b, hb =>
      efStepWeaken (efPushDN b hb (.var v) (by dsimp only [erFormB, FregeFormula.formSize]; omega))
        (by decide)
  | ⟨v, false⟩, b, hb =>
      efImpId b hb (.var v : FregeFormula (n + m)).neg
        (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega)

private def erStepW (n k : Nat) (cnf : CNF n) : Nat :=
  2 * (n + k) + cnfSize cnf + 4

private def emitZtoFZ {n k : Nat} (cnf : CNF n)
    (efDefs : List (FregeFormula (n + k))) (j : Fin k) (hjef : j.val < efDefs.length)
    (d : ERExtDef (n + k))
    (hefGet : efDefs.getD j.val .falsum = fregeAnd (litToFrege d.lit1) (litToFrege d.lit2))
    (b : EFBuilder (cnf.map clauseToFrege) efDefs)
    (hb : efMaxForm b (erFormB (erStepW n k cnf))) :
    EFStepOut b 15 (erFormB (erStepW n k cnf))
      (((litToFrege d.lit1).imp (litToFrege d.lit2).neg).imp
        ((.var ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ : FregeFormula (n + k)).neg.neg.imp .falsum)) :=
  have hjlt : n + j.val < n + k := Nat.add_lt_add_left j.isLt n
  let Z : FregeFormula (n + k) := .var ⟨n + j.val, hjlt⟩
  let L1 := litToFrege d.lit1; let L2 := litToFrege d.lit2
  let F := L1.imp L2.neg
  have hZ : Z.formSize = 1 := rfl
  have h1 := formSize_litToFrege_le d.lit1; have h2 := formSize_litToFrege_le d.lit2
  have hvF : (EFStep.extFwd j.val : EFStep n k).isValid (cnf.map clauseToFrege) efDefs b.lines = true :=
    by simp [EFStep.isValid, j.isLt, hjef]
  have hfF : (EFStep.extFwd j.val : EFStep n k).formula efDefs b.lines = Z.imp F.neg := by
    simp only [EFStep.formula, j.isLt, ↓reduceDIte, hefGet]; rfl
  have hfsF : (Z.imp F.neg).formSize ≤ erFormB (erStepW n k cnf) := by
    dsimp only [erFormB, Z, F, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega
  efStepWeaken
    (efStepSeq (efPushStepOut b hb (.extFwd j.val) hvF hfF hfsF) fun b1 hb1 _ iF hF =>
      efStepSeq (efPushDN b1 hb1 Z (by dsimp only [erFormB]; omega)) fun b2 hb2 hm2 iDN hDN =>
        efStepSeq (efSyl b2 hb2 iDN iF hDN (hm2 _ _ hF)
          (by dsimp only [erFormB, Z, F, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b3 hb3 _ iZF hZF =>
          efSwapImp b3 hb3 iZF hZF
            (by dsimp only [erFormB, Z, F, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
    (by decide)

private def emitTseitin1Clause {n k : Nat} (cnf : CNF n)
    (efDefs : List (FregeFormula (n + k))) (j : Fin k) (hjef : j.val < efDefs.length)
    (d : ERExtDef (n + k))
    (hefGet : efDefs.getD j.val .falsum = fregeAnd (litToFrege d.lit1) (litToFrege d.lit2))
    (c : Clause (n + k)) (hcanW : (canonClause c).length ≤ erStepW n k cnf + 1)
    (hc1 : c = [⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, false⟩, d.lit1])
    (b : EFBuilder (cnf.map clauseToFrege) efDefs)
    (hb : efMaxForm b (erFormB (erStepW n k cnf))) :
    EFStepOut b (92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) + 150)
      (erFormB (erStepW n k cnf)) (clauseToFrege (canonClause c)) :=
  let Z : FregeFormula (n + k) := .var ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
  let L1 := litToFrege d.lit1; let L2 := litToFrege d.lit2
  have hZ : Z.formSize = 1 := rfl
  have h1 := formSize_litToFrege_le d.lit1; have h2 := formSize_litToFrege_le d.lit2
  have emitL1F : ∀ (b0 : EFBuilder (cnf.map clauseToFrege) efDefs),
      efMaxForm b0 (erFormB (erStepW n k cnf)) →
      EFStepOut b0 11 (erFormB (erStepW n k cnf)) (L1.neg.imp (L1.imp L2.neg)) :=
    fun b0 hb0 =>
      efStepWeaken
        (efStepSeq (efEfq b0 hb0 L2.neg
            (by dsimp only [erFormB, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b1 hb1 _ iEfq hEfq =>
          efStepSeq (efLiftImp b1 hb1 L1 iEfq hEfq
            (by dsimp only [erFormB, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b2 hb2 _ iLift hLift =>
            efStepSeq (efPushS b2 hb2 L1 .falsum L2.neg
              (by dsimp only [erFormB, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
              fun b3 hb3 hm3 iS hS =>
              efPushMPB b3 hb3 iLift iS (hm3 _ _ hLift) hS)
        (by decide)
  efStepWeaken
    (efStepSeq (emitZtoFZ cnf efDefs j hjef d hefGet b hb) fun b1 hb1 _ iFZ hFZ =>
      efStepSeq (emitL1F b1 hb1) fun b2 hb2 hm2 iL1F hL1F =>
        efStepSeq (efSyl b2 hb2 iL1F iFZ hL1F (hm2 _ _ hFZ)
          (by dsimp only [erFormB, Z, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b3 hb3 _ iL1Z hL1Z =>
          efStepSeq (efSwapImp b3 hb3 iL1Z hL1Z
            (by dsimp only [erFormB, Z, L1, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b4 hb4 _ iCl hCl =>
            emitClauseSubEF b4 hb4 c (canonClause c)
              (fun l hl => (mem_canonClause c l).mpr hl)
              (by rw [hc1]; simp only [erStepW, List.length_cons, List.length_nil]; omega)
              hcanW iCl (by rw [hc1]; exact hCl))
    (by have hmul : 46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) ≤
            92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        omega)

private def emitTseitin2Clause {n k : Nat} (cnf : CNF n)
    (efDefs : List (FregeFormula (n + k))) (j : Fin k) (hjef : j.val < efDefs.length)
    (d : ERExtDef (n + k))
    (hefGet : efDefs.getD j.val .falsum = fregeAnd (litToFrege d.lit1) (litToFrege d.lit2))
    (c : Clause (n + k)) (hcanW : (canonClause c).length ≤ erStepW n k cnf + 1)
    (hc2 : c = [⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, false⟩, d.lit2])
    (b : EFBuilder (cnf.map clauseToFrege) efDefs)
    (hb : efMaxForm b (erFormB (erStepW n k cnf))) :
    EFStepOut b (92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) + 150)
      (erFormB (erStepW n k cnf)) (clauseToFrege (canonClause c)) :=
  let Z : FregeFormula (n + k) := .var ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
  let L1 := litToFrege d.lit1; let L2 := litToFrege d.lit2
  have hZ : Z.formSize = 1 := rfl
  have h1 := formSize_litToFrege_le d.lit1; have h2 := formSize_litToFrege_le d.lit2
  efStepWeaken
    (efStepSeq (emitZtoFZ cnf efDefs j hjef d hefGet b hb) fun b1 hb1 _ iFZ hFZ =>
      efStepSeq (efPushK b1 hb1 L2.neg L1
        (by dsimp only [erFormB, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
        fun b2 hb2 hm2 iK hK =>
        efStepSeq (efSyl b2 hb2 iK iFZ hK (hm2 _ _ hFZ)
          (by dsimp only [erFormB, Z, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b3 hb3 _ iL2Z hL2Z =>
          efStepSeq (efSwapImp b3 hb3 iL2Z hL2Z
            (by dsimp only [erFormB, Z, L2, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b4 hb4 _ iCl hCl =>
            emitClauseSubEF b4 hb4 c (canonClause c)
              (fun l hl => (mem_canonClause c l).mpr hl)
              (by rw [hc2]; simp only [erStepW, List.length_cons, List.length_nil]; omega)
              hcanW iCl (by rw [hc2]; exact hCl))
    (by have hmul : 46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) ≤
            92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        omega)

private def emitT3ConjIntro {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {W : Nat}
    {N1 N2 L1 L2 : FregeFormula (n + m)}
    (hN1 : N1.formSize ≤ 5) (hN2 : N2.formSize ≤ 5)
    (hL1 : L1.formSize ≤ 3) (hL2 : L2.formSize ≤ 3)
    (b : EFBuilder hyps extDefs) (hb : efMaxForm b (erFormB W))
    (i1 i2 : Nat) (h1 : b.HasLine i1 (N1.imp L1)) (h2 : b.HasLine i2 (N2.imp L2)) :
    EFStepOut b 61 (erFormB W) (N1.imp (N2.imp (fregeAnd L1 L2))) :=
  let F := L1.imp L2.neg
  have partA : ∀ (b0 : EFBuilder hyps extDefs), efMaxForm b0 (erFormB W) →
      b0.HasLine i1 (N1.imp L1) → EFStepOut b0 18 (erFormB W) (N1.imp (F.imp L2.neg)) :=
    fun b0 hb0 hi1 =>
      efStepWeaken
        (efStepSeq (efImpId b0 hb0 F
            (by dsimp only [erFormB, F, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b1 hb1 hm1 iId hId =>
          efStepSeq (efSwapImp b1 hb1 iId hId
            (by dsimp only [erFormB, F, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b2 hb2 hm2 iSw hSw =>
            efSyl b2 hb2 i1 iSw (hm2 _ _ (hm1 _ _ hi1)) hSw
              (by dsimp only [erFormB, F, FregeFormula.neg, FregeFormula.formSize]; omega))
        (by decide)
  have partB1 : ∀ (b0 : EFBuilder hyps extDefs), efMaxForm b0 (erFormB W) →
      b0.HasLine i2 (N2.imp L2) → EFStepOut b0 18 (erFormB W) (N2.imp (L2.neg.imp .falsum)) :=
    fun b0 hb0 hi2 =>
      efStepWeaken
        (efStepSeq (efImpId b0 hb0 L2.neg
            (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b1 hb1 hm1 iId hId =>
          efStepSeq (efSwapImp b1 hb1 iId hId
            (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b2 hb2 hm2 iSw hSw =>
            efSyl b2 hb2 i2 iSw (hm2 _ _ (hm1 _ _ hi2)) hSw
              (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
        (by decide)
  efStepWeaken
    (efStepSeq (partA b hb h1) fun b1 hb1 hm1 iA hA =>
      efStepSeq (partB1 b1 hb1 (hm1 _ _ h2)) fun b2 hb2 hm2 iB1 hB1 =>
        efStepSeq (efImpComp b2 hb2 F L2.neg .falsum
          (by dsimp only [erFormB, F, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b3 hb3 hm3 iComp hComp =>
          efStepSeq (efSyl b3 hb3 iB1 iComp (hm3 _ _ hB1) hComp
            (by dsimp only [erFormB, F, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b4 hb4 hm4 iB2 hB2 =>
            efStepSeq (efSwapImp b4 hb4 iB2 hB2
              (by dsimp only [erFormB, F, FregeFormula.neg, FregeFormula.formSize]; omega))
              fun b5 hb5 hm5 iB3 hB3 =>
              efSyl b5 hb5 iA iB3 (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ hA)))) hB3
                (by dsimp only [erFormB, F, fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega))
    (by decide)

private def emitT3Finish {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {W : Nat}
    {N1 N2 A Z : FregeFormula (n + m)}
    (hN1 : N1.formSize ≤ 5) (hN2 : N2.formSize ≤ 5)
    (hA : A.formSize ≤ 15) (hZ : Z.formSize = 1)
    (b : EFBuilder hyps extDefs) (hb : efMaxForm b (erFormB W))
    (iConj iExt : Nat) (hConj : b.HasLine iConj (N1.imp (N2.imp A)))
    (hExt : b.HasLine iExt (A.imp Z)) :
    EFStepOut b 37 (erFormB W) (Z.neg.imp (N1.imp (N2.imp .falsum))) :=
  have stepNZ : ∀ (b0 : EFBuilder hyps extDefs), efMaxForm b0 (erFormB W) →
      b0.HasLine iConj (N1.imp (N2.imp A)) → b0.HasLine iExt (A.imp Z) →
      EFStepOut b0 9 (erFormB W) (N1.imp (N2.imp Z)) :=
    fun b0 hb0 hc he =>
      efStepWeaken
        (efStepSeq (efLiftImp b0 hb0 N2 iExt he
            (by dsimp only [erFormB, FregeFormula.formSize]; omega)) fun b1 hb1 hm1 iL hL =>
          efStepSeq (efPushS b1 hb1 N2 A Z (by dsimp only [erFormB]; omega))
            fun b2 hb2 hm2 iS hS =>
            efStepSeq (efPushMPB b2 hb2 iL iS (hm2 _ _ hL) hS) fun b3 hb3 hm3 iM hM =>
              efSyl b3 hb3 iConj iM (hm3 _ _ (hm2 _ _ (hm1 _ _ hc))) hM
                (by dsimp only [erFormB, FregeFormula.formSize]; omega))
        (by decide)
  efStepWeaken
    (efStepSeq (stepNZ b hb hConj hExt) fun b1 hb1 _ iNZ hNZ =>
      efStepSeq (efImpComp b1 hb1 N2 Z .falsum
        (by dsimp only [erFormB, FregeFormula.formSize]; omega)) fun b2 hb2 hm2 iC hC =>
        efStepSeq (efSwapImp b2 hb2 iC hC
          (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
          fun b3 hb3 hm3 iSw1 hSw1 =>
          efStepSeq (efSyl b3 hb3 iNZ iSw1 (hm3 _ _ (hm2 _ _ hNZ)) hSw1
            (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
            fun b4 hb4 _ iN1Z hN1Z =>
            efSwapImp b4 hb4 iN1Z hN1Z
              (by dsimp only [erFormB, FregeFormula.neg, FregeFormula.formSize]; omega))
    (by decide)

private def emitTseitinBwdClause {n k : Nat} (cnf : CNF n)
    (efDefs : List (FregeFormula (n + k))) (j : Fin k) (hjef : j.val < efDefs.length)
    (d : ERExtDef (n + k))
    (hefGet : efDefs.getD j.val .falsum = fregeAnd (litToFrege d.lit1) (litToFrege d.lit2))
    (c : Clause (n + k)) (hcanW : (canonClause c).length ≤ erStepW n k cnf + 1)
    (hc3 : c = [⟨⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩, true⟩, d.lit1.neg, d.lit2.neg])
    (b : EFBuilder (cnf.map clauseToFrege) efDefs)
    (hb : efMaxForm b (erFormB (erStepW n k cnf))) :
    EFStepOut b (92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) + 150)
      (erFormB (erStepW n k cnf)) (clauseToFrege (canonClause c)) :=
  let Z : FregeFormula (n + k) := .var ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
  let L1 := litToFrege d.lit1; let L2 := litToFrege d.lit2
  let N1 := (litToFrege d.lit1.neg).neg; let N2 := (litToFrege d.lit2.neg).neg
  have hZ : Z.formSize = 1 := rfl
  have h1 := formSize_litToFrege_le d.lit1; have h2 := formSize_litToFrege_le d.lit2
  have hN1 := formSize_litNeg_le d.lit1.neg; have hN2 := formSize_litNeg_le d.lit2.neg
  have hAnd : (fregeAnd L1 L2).formSize ≤ 15 := by
    dsimp only [fregeAnd, L1, L2, FregeFormula.neg, FregeFormula.formSize]; omega
  have hvB : (EFStep.extBwd j.val : EFStep n k).isValid (cnf.map clauseToFrege) efDefs b.lines = true :=
    by simp [EFStep.isValid, j.isLt, hjef]
  have hfB : (EFStep.extBwd j.val : EFStep n k).formula efDefs b.lines = (fregeAnd L1 L2).imp Z := by
    simp only [EFStep.formula, j.isLt, ↓reduceDIte, hefGet]; rfl
  have hfsB : ((fregeAnd L1 L2).imp Z).formSize ≤ erFormB (erStepW n k cnf) := by
    dsimp only [erFormB, FregeFormula.formSize]; omega
  efStepWeaken
    (efStepSeq (efPushStepOut b hb (.extBwd j.val) hvB hfB hfsB) fun b1 hb1 _ iExt hExt =>
      efStepSeq (emitNegCancelEF d.lit1 b1 hb1) fun b2 hb2 hm2 iNC1 hNC1 =>
        efStepSeq (emitNegCancelEF d.lit2 b2 hb2) fun b3 hb3 hm3 iNC2 hNC2 =>
          efStepSeq (emitT3ConjIntro hN1 hN2 h1 h2 b3 hb3 iNC1 iNC2 (hm3 _ _ hNC1) hNC2)
            fun b4 hb4 hm4 iConj hConj =>
            efStepSeq (emitT3Finish hN1 hN2 hAnd hZ b4 hb4 iConj iExt hConj
              (hm4 _ _ (hm3 _ _ (hm2 _ _ hExt)))) fun b5 hb5 _ iCl hCl =>
              emitClauseSubEF b5 hb5 c (canonClause c)
                (fun l hl => (mem_canonClause c l).mpr hl)
                (by rw [hc3]; simp only [erStepW, List.length_cons, List.length_nil]; omega)
                hcanW iCl (by rw [hc3]; exact hCl))
    (by have hmul : 46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) ≤
            92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        omega)

private def emitResolveClauseEF {n k : Nat} (cnf : CNF n)
    (efDefs : List (FregeFormula (n + k))) (v : Fin (n + k))
    (cL cR c : Clause (n + k))
    (hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (b : EFBuilder (cnf.map clauseToFrege) efDefs)
    (hb : efMaxForm b (erFormB (erStepW n k cnf)))
    (iL iR : Nat) (hML : b.HasLine iL (clauseToFrege (canonClause cL)))
    (hMR : b.HasLine iR (clauseToFrege (canonClause cR))) :
    EFStepOut b (92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) + 150)
      (erFormB (erStepW n k cnf)) (clauseToFrege (canonClause c)) :=
  let R := clauseToFrege (canonClause c)
  have hVt := formSize_litNeg_le (⟨v, true⟩ : Lit (n + k))
  have hRc := formSize_clauseToFrege_le (canonClause c)
  have hcl := canonClause_length_le c
  efStepWeaken
    (efStepSeq (emitClauseSubEF b hb (canonClause cL) (⟨v, true⟩ :: canonClause c)
        (fun l hl => by
          rcases hsL l ((mem_canonClause cL l).mp hl) with rfl | hmc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((mem_canonClause c l).mpr hmc))
        (by have := canonClause_length_le cL; dsimp only [erStepW]; omega)
        (by simp only [List.length_cons]; dsimp only [erStepW]; omega)
        iL hML) fun b1 hb1 hm1 iSubL hSubL =>
      efStepSeq (emitClauseSubEF b1 hb1 (canonClause cR) (⟨v, false⟩ :: canonClause c)
        (fun l hl => by
          rcases hsR l ((mem_canonClause cR l).mp hl) with rfl | hmc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((mem_canonClause c l).mpr hmc))
        (by have := canonClause_length_le cR; dsimp only [erStepW]; omega)
        (by simp only [List.length_cons]; dsimp only [erStepW]; omega)
        iR (hm1 _ _ hMR)) fun b2 hb2 hm2 iSubR hSubR =>
        efCaseSplit b2 hb2 iSubL iSubR (hm2 _ _ hSubL) hSubR
          (by dsimp only [erFormB, erStepW, R]; omega))
    (by have hadd : 46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) +
            46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) =
            92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) := by
          simp only [← Nat.add_mul]
        omega)

private def erStepToEF {n k : Nat} (cnf : CNF n) (erDefs : List (ERExtDef (n + k)))
    (hLen : erDefs.length = k) (prev : List (Clause (n + k))) (s : DAGResStep (n + k))
    (hs : s.isValid (erExtendedCNF cnf erDefs) prev = true)
    (b : EFBuilder (cnf.map clauseToFrege)
      (erDefs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2)))
    (hb : efMaxForm b (erFormB (erStepW n k cnf)))
    (idxMap : Nat → Nat)
    (hMap : ∀ i c, prev[i]? = some c → b.HasLine (idxMap i) (clauseToFrege (canonClause c))) :
    EFStepOut b (92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) + 150)
      (erFormB (erStepW n k cnf)) (clauseToFrege (canonClause s.clause)) :=
  let efDefs := erDefs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2)
  match s with
  | .axiomClause c =>
      have hmem : c ∈ liftCNF k cnf ++ erAllExtClauses n k 0 erDefs := of_decide_eq_true hs
      have hcanW : (canonClause c).length ≤ erStepW n k cnf + 1 := by
        have := canonClause_length_le c; dsimp only [erStepW]; omega
      if hbase : memBool c (liftCNF k cnf) = true then
        let ⟨D, hDm, hDeq⟩ := findLiftedBaseClause cnf c (memBool_iff.mp hbase)
        have hvH : (EFStep.hyp (clauseToFrege D) : EFStep n k).isValid
            (cnf.map clauseToFrege) efDefs b.lines = true :=
          decide_eq_true (List.mem_map.mpr ⟨D, hDm, rfl⟩)
        have hfH : (EFStep.hyp (clauseToFrege D) : EFStep n k).formula efDefs b.lines = clauseToFrege c := by
          dsimp only [EFStep.formula]; rw [liftFormula_clauseToFrege, hDeq]
        have hfsH : (clauseToFrege c).formSize ≤ erFormB (erStepW n k cnf) := by
          rw [← hfH]; dsimp only [EFStep.formula]; rw [formSize_liftFormula]
          have := formSize_clauseToFrege_le D; have := clause_length_le_cnfSize hDm
          dsimp only [erFormB, erStepW]; omega
        have hcW : c.length ≤ erStepW n k cnf + 1 := by
          rw [← hDeq, liftClause, List.length_map]
          have := clause_length_le_cnfSize hDm; dsimp only [erStepW]; omega
        efStepWeaken
          (efStepSeq (efPushStepOut b hb (.hyp (clauseToFrege D)) hvH hfH hfsH)
            fun b1 hb1 _ i1 h1 =>
            emitClauseSubEF b1 hb1 c (canonClause c)
              (fun l hl => (mem_canonClause c l).mpr hl) hcW hcanW i1 h1)
          (by have hmul : 46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) ≤
                  92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
              omega)
      else
        have hext := (List.mem_append.mp hmem).resolve_left (fun hm => hbase (memBool_iff.mpr hm))
        let res := findTseitinExtClause c 0 erDefs (by omega) hext
        let j := res.1.1; let d := res.1.2
        have hjlt : n + j.val < n + k := Nat.add_lt_add_left j.isLt n
        have hjef : j.val < efDefs.length := by dsimp only [efDefs]; rw [List.length_map, hLen]; exact j.isLt
        have hget' : erDefs[j.val]? = some d := by simpa only [Nat.sub_zero] using res.2.1
        have hefGet : efDefs.getD j.val .falsum = fregeAnd (litToFrege d.lit1) (litToFrege d.lit2) := by
          dsimp only [efDefs]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hget', Option.map_some, Option.getD_some]
        if hc1 : c = [⟨⟨n + j.val, hjlt⟩, false⟩, d.lit1] then
          emitTseitin1Clause cnf efDefs j hjef d hefGet c hcanW hc1 b hb
        else if hc2 : c = [⟨⟨n + j.val, hjlt⟩, false⟩, d.lit2] then
          emitTseitin2Clause cnf efDefs j hjef d hefGet c hcanW hc2 b hb
        else
          have hc3 : c = [⟨⟨n + j.val, hjlt⟩, true⟩, d.lit1.neg, d.lit2.neg] := by
            have htc := res.2.2.2; dsimp only [tseitinAndClauses] at htc
            rcases List.mem_cons.mp htc with h | h
            · exact False.elim (hc1 h)
            · rcases List.mem_cons.mp h with h | h
              · exact False.elim (hc2 h)
              · exact List.mem_singleton.mp h
          emitTseitinBwdClause cnf efDefs j hjef d hefGet c hcanW hc3 b hb
  | .weaken idx c =>
      have hprev : ∃ c0, prev[idx]? = some c0 ∧ (∀ l ∈ c0, l ∈ c) := by
        dsimp only [DAGResStep.isValid] at hs
        cases hp : prev[idx]? with
        | none => rw [hp] at hs; cases hs
        | some c0 =>
            rw [hp, List.all_eq_true] at hs; exact ⟨c0, rfl, fun l hl => of_decide_eq_true (hs l hl)⟩
      let c0 := prev[idx]?.getD []
      have hc0_eq : prev[idx]? = some c0 := by obtain ⟨x, hx, _⟩ := hprev; dsimp only [c0]; rw [hx]; rfl
      have hsub0 : ∀ l ∈ c0, l ∈ c := by
        obtain ⟨x, hx, hsubx⟩ := hprev; rw [hc0_eq] at hx; injection hx with heq; subst heq; exact hsubx
      efStepWeaken
        (emitClauseSubEF b hb (canonClause c0) (canonClause c)
          (fun l hl => (mem_canonClause c l).mpr (hsub0 l ((mem_canonClause c0 l).mp hl)))
          (by have := canonClause_length_le c0; dsimp only [erStepW]; omega)
          (by have := canonClause_length_le c; dsimp only [erStepW]; omega)
          (idxMap idx) (hMap idx c0 hc0_eq))
        (by have hmul : 46 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) ≤
                92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
            omega)
  | .resolve v idxL idxR c =>
      have hres : ∃ cL cR, prev[idxL]? = some cL ∧ prev[idxR]? = some cR ∧
          (∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) ∧ (∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) := by
        dsimp only [DAGResStep.isValid] at hs
        cases hpL : prev[idxL]? with
        | none => rw [hpL] at hs; cases hs
        | some cL =>
            cases hpR : prev[idxR]? with
            | none => rw [hpL, hpR] at hs; cases hs
            | some cR =>
                rw [hpL, hpR] at hs
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
                exact ⟨cL, cR, rfl, rfl, hs.1.2, hs.2⟩
      let cL := prev[idxL]?.getD []; let cR := prev[idxR]?.getD []
      have hpL : prev[idxL]? = some cL := by obtain ⟨x, _, hx, _⟩ := hres; dsimp only [cL]; rw [hx]; rfl
      have hpR : prev[idxR]? = some cR := by obtain ⟨_, y, _, hy, _⟩ := hres; dsimp only [cR]; rw [hy]; rfl
      have hsL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c := by
        obtain ⟨x, _, hx, _, hsx, _⟩ := hres; rw [hpL] at hx; injection hx with h; subst h; exact hsx
      have hsR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c := by
        obtain ⟨_, y, _, hy, _, hsy⟩ := hres; rw [hpR] at hy; injection hy with h; subst h; exact hsy
      emitResolveClauseEF cnf efDefs v cL cR c hsL hsR b hb (idxMap idxL) (idxMap idxR)
        (hMap idxL cL hpL) (hMap idxR cR hpR)

private structure ERStepsLoopOut {n k : Nat} (cnf : CNF n) (erDefs : List (ERExtDef (n + k)))
    (b : EFBuilder (cnf.map clauseToFrege)
      (erDefs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2)))
    (ss : List (DAGResStep (n + k))) where
  out : EFBuilder (cnf.map clauseToFrege)
    (erDefs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2))
  le : b.lines.length ≤ out.lines.length
  up : out.lines.length ≤
    b.lines.length + ss.length * (92 * (erStepW n k cnf + 2) * (erStepW n k cnf + 2) + 150)
  maxF : efMaxForm out (erFormB (erStepW n k cnf))
  last : ∀ hne : ss ≠ [],
    out.HasLine (out.lines.length - 1) (clauseToFrege (canonClause (ss.getLast hne).clause))

/-- Inductive step-count helper `b ≤ a + K → c ≤ b + m * K → c ≤ a + (m + 1) * K`. -/
theorem add_succ_mul_le (a b c m K : Nat) (h1 : b ≤ a + K) (h2 : c ≤ b + m * K) :
    c ≤ a + (m + 1) * K := by
  rw [Nat.add_mul, Nat.one_mul]; omega

private def erStepsToEFLoop {n k : Nat} (cnf : CNF n) (erDefs : List (ERExtDef (n + k)))
    (hLen : erDefs.length = k) (ss : List (DAGResStep (n + k))) :
    (prev : List (Clause (n + k))) →
    dagStepsValid (erExtendedCNF cnf erDefs) prev ss = true →
    (b : EFBuilder (cnf.map clauseToFrege)
      (erDefs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2))) →
    efMaxForm b (erFormB (erStepW n k cnf)) →
    (idxMap : Nat → Nat) →
    (∀ i c, prev[i]? = some c → b.HasLine (idxMap i) (clauseToFrege (canonClause c))) →
    ERStepsLoopOut cnf erDefs b ss :=
  match ss with
  | [] => fun _ _ b hb _ _ =>
      ⟨b, Nat.le_refl _, by simp, hb, fun h => False.elim (h rfl)⟩
  | s :: rest => fun prev hv b hb idxMap hMap =>
      have hv' := Bool.and_eq_true_iff.mp hv
      let st1 := erStepToEF cnf erDefs hLen prev s hv'.1 b hb idxMap hMap
      match rest with
      | [] =>
          ⟨st1.out, Nat.le_of_lt st1.lt,
           by simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.one_mul]; exact st1.up,
           st1.maxF,
           fun _ => by simpa only [List.getLast_singleton] using st1.last⟩
      | x :: xs =>
          let idxMap1 : Nat → Nat := fun i => if i = prev.length then st1.out.lines.length - 1 else idxMap i
          let nextPrev := prev ++ [s.clause]
          have hMap1 : ∀ i c, nextPrev[i]? = some c →
              st1.out.HasLine (idxMap1 i) (clauseToFrege (canonClause c)) := fun i c hic => by
            dsimp only [idxMap1, nextPrev] at hic ⊢
            by_cases hlt : i < prev.length
            · rw [List.getElem?_append_left hlt] at hic
              rw [ite_neg_eq (Nat.ne_of_lt hlt)]
              exact st1.mono _ _ (hMap i c hic)
            · by_cases heq : i = prev.length
              · subst heq; rw [ite_pos_eq rfl]
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hic
                injection hic with hceq; subst hceq; exact st1.last
              · rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)] at hic
                cases hic
          let sub := erStepsToEFLoop cnf erDefs hLen (x :: xs) nextPrev hv'.2 st1.out st1.maxF idxMap1 hMap1
          ⟨sub.out, Nat.le_trans (Nat.le_of_lt st1.lt) sub.le,
           add_succ_mul_le b.lines.length st1.out.lines.length sub.out.lines.length (x :: xs).length _ st1.up sub.up,
           sub.maxF,
           fun _ => by
             simpa only [List.getLast_cons (List.cons_ne_nil x xs)] using
               sub.last (List.cons_ne_nil _ _)⟩
termination_by structural ss

@[irreducible] private def erStepConst : Nat := 92 * 36 + 150
@[irreducible] private def erFormConst : Nat := 100 * 6

private theorem erStepConst_spec (W Z : Nat) (hWZ : W + 2 ≤ 6 * Z) (hZZ : 1 ≤ Z * Z) :
    92 * (W + 2) * (W + 2) + 150 ≤ erStepConst * (Z * Z) := by
  unfold erStepConst
  rw [Nat.add_mul]
  refine Nat.add_le_add ?_ (Nat.le_mul_of_pos_right 150 hZZ)
  calc 92 * (W + 2) * (W + 2) ≤ 92 * (6 * Z) * (6 * Z) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 92 hWZ) hWZ
    _ = (92 * (6 * 6)) * (Z * Z) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private theorem erFormConst_spec (W Z : Nat) (hW3 : W + 3 ≤ 6 * Z) :
    erFormB W ≤ erFormConst * Z := by
  unfold erFormB erFormConst
  calc 100 * (W + 3) ≤ 100 * (6 * Z) := Nat.mul_le_mul_left 100 hW3
    _ = (100 * 6) * Z := (Nat.mul_assoc 100 6 Z).symm

private def erToEFWithBounds {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    { π' : EFProof cnf //
      π'.size ≤ (erStepConst + 10) * (π.size + cnfSize cnf + n + 2) ^ 3 ∧
      π'.symbolSize ≤ (erStepConst * erFormConst + 20) * (π.size + cnfSize cnf + n + 2) ^ 4 } :=
  let efDefs := π.extDefs.map fun d => fregeAnd (litToFrege d.lit1) (litToFrege d.lit2)
  have hExtLen : efDefs.length = π.extCount := by rw [List.length_map, π.extLen]
  have hExtVal : extDefsValid n π.extCount 0 efDefs = true := erDefs_to_efExtValid 0 π.extDefs π.extValid
  let b0 := EFBuilder.empty (cnf.map clauseToFrege) efDefs
  have hb0 : efMaxForm b0 (erFormB (erStepW n π.extCount cnf)) :=
    fun _ h => False.elim (by simp [b0, EFBuilder.empty] at h)
  let run := erStepsToEFLoop cnf π.extDefs π.extLen π.resProof.steps [] π.resProof.valid
    b0 hb0 (fun _ => 0) (fun _ _ h => False.elim (by simp at h))
  let bf := run.out
  have hup := run.up
  have hmaxf := run.maxF
  have hLast0 := run.last π.resProof.nonempty
  have hne : bf.steps ≠ [] := fun h => by
    have hlt := hLast0.1; rw [bf.lines_length, h] at hlt; exact Nat.not_lt_zero _ hlt
  have hLastFalsum : bf.HasLine (bf.lines.length - 1) (liftFormula π.extCount .falsum) := by
    rw [π.resProof.last_nil, canonClause_nil] at hLast0; exact hLast0
  let π' : EFProof cnf := bf.toDeriv hExtLen hExtVal hne hLastFalsum
  ⟨π', by
    let Z := π.size + cnfSize cnf + n + 2
    have hZpos : 1 ≤ Z := by dsimp only [Z]; omega
    have hZZ : 1 ≤ Z * Z := Nat.mul_le_mul hZpos hZpos
    have hkZ : π.extCount ≤ Z := by dsimp only [Z, ERProof.size]; omega
    have hsZ : π.resProof.steps.length ≤ Z := by dsimp only [Z, ERProof.size, DAGResProof.size]; omega
    have h1s := π.resProof.one_le_size
    have hW3 : erStepW n π.extCount cnf + 3 ≤ 6 * Z := by
      dsimp only [erStepW, Z, ERProof.size, DAGResProof.size] at h1s ⊢; omega
    have hWZ : erStepW n π.extCount cnf + 2 ≤ 6 * Z := Nat.le_trans (by omega) hW3
    simp only [b0, EFBuilder.empty, List.length_nil, Nat.zero_add] at hup
    have hstep := erStepConst_spec (erStepW n π.extCount cnf) Z hWZ hZZ
    have hlen_le : bf.lines.length ≤ erStepConst * (Z * (Z * Z)) := by
      calc bf.lines.length ≤ Z * (erStepConst * (Z * Z)) := Nat.le_trans hup (Nat.mul_le_mul hsZ hstep)
        _ = erStepConst * (Z * (Z * Z)) := by rw [Nat.mul_left_comm]
    have hp3 : Z ^ 3 = Z * (Z * Z) := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (Z * Z) Z]
    have hp4 : Z ^ 4 = Z * (Z * (Z * Z)) := by
      rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add, Nat.pow_two]; simp only [Nat.mul_assoc]
    refine ⟨?_, ?_⟩
    · dsimp only [π', EFProof.size, EFDeriv.size, EFBuilder.toDeriv]
      rw [← bf.lines_length, hp3, Nat.add_mul, Nat.add_comm (erStepConst * (Z * (Z * Z)))]
      refine Nat.add_le_add ?_ hlen_le
      calc π.extCount ≤ Z := hkZ
        _ = 1 * (Z * 1) := by simp
        _ ≤ 10 * (Z * (Z * Z)) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left Z hZZ)
    · dsimp only [π', EFProof.symbolSize, EFDeriv.symbolSize, EFBuilder.toDeriv]
      rw [← bf.lines_eq]
      have hdefs_fs : fregeListFormSize efDefs ≤ efDefs.length * 15 := by
        refine fregeListFormSize_le_mul efDefs 15 fun φ hφ => ?_
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hφ
        have := formSize_litToFrege_le d.lit1; have := formSize_litToFrege_le d.lit2
        dsimp only [fregeAnd, FregeFormula.neg, FregeFormula.formSize]; omega
      have hlines_fs := fregeListFormSize_le_mul bf.lines _ hmaxf
      have hB_le := erFormConst_spec (erStepW n π.extCount cnf) Z hW3
      have hprod : bf.lines.length * erFormB (erStepW n π.extCount cnf) ≤
          (erStepConst * erFormConst) * Z ^ 4 := by
        rw [hp4]
        calc _ ≤ (erStepConst * (Z * (Z * Z))) * (erFormConst * Z) := Nat.mul_le_mul hlen_le hB_le
          _ = (erStepConst * erFormConst) * (Z * (Z * (Z * Z))) := by
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hdefZ : fregeListFormSize efDefs ≤ 20 * Z ^ 4 := by
        rw [hExtLen] at hdefs_fs; rw [hp4]
        have h3 : Z ≤ Z * (Z * (Z * Z)) := by
          calc Z = Z * 1 := (Nat.mul_one Z).symm
            _ ≤ Z * (Z * (Z * Z)) := Nat.mul_le_mul_left Z (Nat.mul_le_mul hZpos hZZ)
        calc fregeListFormSize efDefs ≤ Z * 15 := Nat.le_trans hdefs_fs (Nat.mul_le_mul_right 15 hkZ)
          _ ≤ 20 * Z := by omega
          _ ≤ 20 * (Z * (Z * (Z * Z))) := Nat.mul_le_mul_left 20 h3
      change fregeListFormSize efDefs + fregeListFormSize bf.lines ≤
        (erStepConst * erFormConst + 20) * Z ^ 4
      rw [Nat.add_mul, Nat.add_comm (erStepConst * erFormConst * Z ^ 4)]
      exact Nat.add_le_add hdefZ (Nat.le_trans hlines_fs hprod)⟩

/-- **Tseitin `ER → EF` Compiler (`erToEF`, `[propext, Quot.sound]`):**
compiles any Extended Resolution refutation `ERProof cnf` constructively into an Extended Frege
refutation `EFProof cnf` with polynomial step and symbol size. -/
def erToEF {n : Nat} {cnf : CNF n} (π : ERProof cnf) : EFProof cnf :=
  (erToEFWithBounds π).1

/-- Polynomial step-size bound for `erToEF` (`efSystem` `p`-simulates `erSystem`). -/
theorem ef_p_simulates_er_steps : PSimulates efSystem erSystem :=
  ⟨erStepConst + 10, 3, fun π => ⟨erToEF π, (erToEFWithBounds π).2.1⟩⟩

/-- **Polynomial Symbol-Size Simulation `EF` `p`-Simulates `ER` (`ef_p_simulates_er`):**
symbol-measured Extended Frege `p`-simulates Tseitin Extended Resolution (`O(S^4)` symbol size). -/
theorem ef_p_simulates_er : PSimulates efSymbolSystem erSystem :=
  ⟨erStepConst * erFormConst + 20, 4, fun π => ⟨erToEF π, (erToEFWithBounds π).2.2⟩⟩


/-- Embed any Extended Resolution refutation `ERProof cnf` constructively into `PEFDeriv`. -/
def erProofToPEFDeriv {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    PEFDeriv ((cnf.map clauseToFrege).map fregeFormulaToPForm) PForm.bot :=
  efDerivToPEFDeriv (erToEF π)

/-- Every `ERProof cnf` compiles constructively into an `EF` certificate accepted by
`ExtendedFregeTFNPWitnessing.efRefutationVerifier`. -/
theorem erProof_accepted_by_efRefutationVerifier {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
      efRefutationVerifier.accepts (SATCertificate.encodeFormula cnf.toFormula) w = true :=
  let d := efProof_to_formulaDeriv (erToEF π)
  ⟨encodeEFDerivWord d, efDeriv_accepted_by_efRefutationVerifier cnf.toFormula d⟩

/-! ## Section 2: Two-Pass Tseitin Subformula Compilation `EF → ER` (`efToER`, `er_p_equiv_ef`) -/

/-- Bounded incremental step combinator over `DAGResBuilder` deriving `goal` in `≤ bound` steps. -/
structure DAGResStepOut {N : Nat} {extCNF : CNF N}
    (b : DAGResBuilder extCNF) (bound : Nat) (goal : Clause N) where
  out : DAGResBuilder extCNF
  lt : b.steps.length < out.steps.length
  up : out.steps.length ≤ b.steps.length + bound
  idx : Nat
  hasC : out.HasClause idx goal
  mono : ∀ i X, b.HasClause i X → out.HasClause i X
  lastEq : ∀ hne : out.steps ≠ [], (out.steps.getLast hne).clause = goal

/-- Relax the step-count upper bound of a `DAGResStepOut` from `k1` to `k2`. -/
def dagStepWeakenBound {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {k1 k2 : Nat} {g : Clause N} (s : DAGResStepOut b k1 g) (hk : k1 ≤ k2) :
    DAGResStepOut b k2 g where
  out := s.out
  lt := s.lt
  up := by have := s.up; omega
  idx := s.idx
  hasC := s.hasC
  mono := s.mono
  lastEq := s.lastEq

/-- Relax the step bound and rewrite the target clause of a `DAGResStepOut`. -/
def dagStepCast {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {k1 k2 : Nat} {g1 g2 : Clause N} (s : DAGResStepOut b k1 g1) (hk : k1 ≤ k2) (hg : g1 = g2) :
    DAGResStepOut b k2 g2 where
  out := s.out
  lt := s.lt
  up := by have := s.up; omega
  idx := s.idx
  hasC := hg ▸ s.hasC
  mono := s.mono
  lastEq := fun hne => (s.lastEq hne).trans hg

/-- Sequentially compose two `DAGResStepOut` derivations, summing their step bounds. -/
def dagStepSeq {N : Nat} {extCNF : CNF N} {b : DAGResBuilder extCNF}
    {k1 k2 : Nat} {g1 g2 : Clause N} (s1 : DAGResStepOut b k1 g1)
    (s2 : (b1 : DAGResBuilder extCNF) →
      (∀ i X, b.HasClause i X → b1.HasClause i X) →
      (i1 : Nat) → b1.HasClause i1 g1 → DAGResStepOut b1 k2 g2) :
    DAGResStepOut b (k1 + k2) g2 :=
  let r2 := s2 s1.out s1.mono s1.idx s1.hasC
  { out := r2.out
    lt := Nat.lt_trans s1.lt r2.lt
    up := by have := s1.up; have := r2.up; omega
    idx := r2.idx
    hasC := r2.hasC
    mono := fun i X hi => r2.mono i X (s1.mono i X hi)
    lastEq := r2.lastEq }

/-- Wrap a single validated `DAGResStep` into a `DAGResStepOut` of bound `1`. -/
def dagPushStep {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (s : DAGResStep N) (hs : s.isValid extCNF b.lines = true) :
    DAGResStepOut b 1 s.clause :=
  let p := b.push s hs
  { out := p.1.1
    lt := by rw [p.2.1]; exact Nat.lt_succ_self _
    up := Nat.le_of_eq p.2.1
    idx := p.1.2
    hasC := p.2.2.2.2.1
    mono := p.2.2.2.2.2.1
    lastEq := p.2.2.2.2.2.2 }

/-- Emit an `.axiomClause` step in `DAGResStepOut` (`bound = 1`). -/
def dagPushAx {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (c : Clause N) (hc : c ∈ extCNF) : DAGResStepOut b 1 c :=
  dagPushStep b (.axiomClause c) (decide_eq_true hc)

/-- Emit a `.weaken` step in `DAGResStepOut` (`bound = 1`). -/
def dagPushWeaken {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (i0 : Nat) (c0 c1 : Clause N) (h0 : b.HasClause i0 c0) (hsub : ∀ l ∈ c0, l ∈ c1) :
    DAGResStepOut b 1 c1 :=
  dagPushStep b (.weaken i0 c1) (by
    dsimp only [DAGResStep.isValid]
    rw [h0]
    exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl))

/-- Emit a `.resolve` step on literal `p` vs `p.neg` in `DAGResStepOut` (`bound = 1`). -/
def dagPushResLit {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (p : Lit N) (i1 i2 : Nat) (c1 c2 out : Clause N)
    (h1 : b.HasClause i1 c1) (h2 : b.HasClause i2 c2)
    (hp1 : p ∈ c1) (hp2 : p.neg ∈ c2)
    (hs1 : ∀ x ∈ c1, x = p ∨ x ∈ out) (hs2 : ∀ x ∈ c2, x = p.neg ∨ x ∈ out) :
    DAGResStepOut b 1 out :=
  if hps : p.sign = true then
    have hpeq : p = ⟨p.var, true⟩ := by
      rcases p with ⟨v, s⟩
      dsimp only at hps
      subst hps
      rfl
    have hpneq : p.neg = ⟨p.var, false⟩ := by
      rcases p with ⟨v, s⟩
      dsimp only at hps
      subst hps
      rfl
    dagPushStep b (.resolve p.var i1 i2 out) (by
      dsimp only [DAGResStep.isValid]
      rw [h1, h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      exact ⟨⟨⟨hpeq ▸ hp1, hpneq ▸ hp2⟩,
        fun x hx => (hs1 x hx).imp (fun h => h.trans hpeq) id⟩,
        fun x hx => (hs2 x hx).imp (fun h => h.trans hpneq) id⟩)
  else
    have hpf : p.sign = false := Bool.eq_false_iff.mpr hps
    have hpeq : p = ⟨p.var, false⟩ := by
      rcases p with ⟨v, s⟩
      dsimp only at hpf
      subst hpf
      rfl
    have hpneq : p.neg = ⟨p.var, true⟩ := by
      rcases p with ⟨v, s⟩
      dsimp only at hpf
      subst hpf
      rfl
    dagPushStep b (.resolve p.var i2 i1 out) (by
      dsimp only [DAGResStep.isValid]
      rw [h2, h1]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      exact ⟨⟨⟨hpneq ▸ hp2, hpeq ▸ hp1⟩,
        fun x hx => (hs2 x hx).imp (fun h => h.trans hpneq) id⟩,
        fun x hx => (hs1 x hx).imp (fun h => h.trans hpeq) id⟩)

private def dagUnitRes2 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (p q : Lit N) (i1 i2 : Nat) (h1 : b.HasClause i1 [p]) (h2 : b.HasClause i2 [p.neg, q]) :
    DAGResStepOut b 1 [q] :=
  dagPushResLit b p i1 i2 [p] [p.neg, q] [q] h1 h2
    List.mem_cons_self List.mem_cons_self
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr hq)

private def dagUnitRes3 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (p q r : Lit N) (i1 i2 : Nat) (h1 : b.HasClause i1 [p]) (h2 : b.HasClause i2 [p.neg, q, r]) :
    DAGResStepOut b 1 [q, r] :=
  dagPushResLit b p i1 i2 [p] [p.neg, q, r] [q, r] h1 h2
    List.mem_cons_self List.mem_cons_self
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hqr
      · exact Or.inl rfl
      · exact Or.inr hqr)

private def dagKillLast3 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (p q r : Lit N) (i3 i1 : Nat) (h3 : b.HasClause i3 [p, q, r]) (h1 : b.HasClause i1 [r.neg]) :
    DAGResStepOut b 1 [p, q] :=
  dagPushResLit b r i3 i1 [p, q, r] [r.neg] [p, q] h3 h1
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    List.mem_cons_self
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h2
      · exact Or.inr List.mem_cons_self
      · rcases List.mem_cons.mp h2 with rfl | h3'
        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Or.inl (List.mem_singleton.mp h3'))
    (fun x hx => Or.inl (List.mem_singleton.mp hx))

private def dagBinRes2 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (t p : Lit N) (i1 i2 : Nat) (h1 : b.HasClause i1 [t, p]) (h2 : b.HasClause i2 [t, p.neg]) :
    DAGResStepOut b 1 [t] :=
  dagPushResLit b p i1 i2 [t, p] [t, p.neg] [t] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hp))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hp))

/-- Binary resolution transitivity `[t, p]` + `[p.neg, q]` → `[t, q]` (`bound = 1`). -/
def dagBinTrans {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (t p q : Lit N) (i1 i2 : Nat) (h1 : b.HasClause i1 [t, p]) (h2 : b.HasClause i2 [p.neg, q]) :
    DAGResStepOut b 1 [t, q] :=
  dagPushResLit b p i1 i2 [t, p] [p.neg, q] [t, q] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hp))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hq))

private def dagBinRes3 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (t p q : Lit N) (i1 i2 : Nat)
    (h1 : b.HasClause i1 [t, p]) (h2 : b.HasClause i2 [t, p.neg, q]) :
    DAGResStepOut b 1 [t, q] :=
  dagPushResLit b p i1 i2 [t, p] [t, p.neg, q] [t, q] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hp))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | h2'
      · exact Or.inr List.mem_cons_self
      · rcases List.mem_cons.mp h2' with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hq))

private def dagBinTern3 {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (t p q r : Lit N) (i1 i2 : Nat)
    (h1 : b.HasClause i1 [t, p]) (h2 : b.HasClause i2 [p.neg, q, r]) :
    DAGResStepOut b 1 [t, q, r] :=
  dagPushResLit b p i1 i2 [t, p] [p.neg, q, r] [t, q, r] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self)
    List.mem_cons_self
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hp
      · exact Or.inr List.mem_cons_self
      · exact Or.inl (List.mem_singleton.mp hp))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hqr
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hqr))

private def ImpGateIn {N : Nat} (extCNF : CNF N) (lImp lX lY : Lit N) : Prop :=
  [lImp, lX] ∈ extCNF ∧ [lImp, lY.neg] ∈ extCNF ∧ [lImp.neg, lX.neg, lY] ∈ extCNF

private def emitImpSelf {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lImp lX : Lit N} (hg : ImpGateIn extCNF lImp lX lX) :
    DAGResStepOut b 3 [lImp] :=
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lImp, lX] hg.1) fun b1 _ i1 h1 =>
      dagStepSeq (dagPushAx b1 [lImp, lX.neg] hg.2.1) fun b2 hm2 i2 h2 =>
        dagBinRes2 b2 lImp lX i1 i2 (hm2 _ _ h1) h2)
    (by decide)

private def emitImpMP {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lImp lX lY : Lit N} (hg : ImpGateIn extCNF lImp lX lY)
    (iX iImp : Nat) (hX : b.HasClause iX [lX]) (hImp : b.HasClause iImp [lImp]) :
    DAGResStepOut b 3 [lY] :=
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lImp.neg, lX.neg, lY] hg.2.2) fun b1 hm1 i3 h3 =>
      dagStepSeq (dagUnitRes3 b1 lImp lX.neg lY iImp i3 (hm1 _ _ hImp) h3) fun b2 hm2 i2 h2 =>
        dagUnitRes2 b2 lX lY iX i2 (hm2 _ _ (hm1 _ _ hX)) h2)
    (by decide)

private def emitImpAxK {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lA lB lMid lTop : Lit N}
    (hgMid : ImpGateIn extCNF lMid lB lA) (hgTop : ImpGateIn extCNF lTop lA lMid) :
    DAGResStepOut b 5 [lTop] :=
  have hm2 : [lMid.neg.neg, lA.neg] ∈ extCNF := by rw [lit_neg_neg]; exact hgMid.2.1
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lTop, lMid.neg] hgTop.2.1) fun b1 _ i1 h1 =>
      dagStepSeq (dagPushAx b1 [lMid.neg.neg, lA.neg] hm2) fun b2 hm2 i2 h2 =>
        dagStepSeq (dagBinTrans b2 lTop lMid.neg lA.neg i1 i2 (hm2 _ _ h1) h2) fun b3 _ i3 h3 =>
          dagStepSeq (dagPushAx b3 [lTop, lA] hgTop.1) fun b4 hm4 i4 h4 =>
            dagBinRes2 b4 lTop lA i4 i3 h4 (hm4 _ _ h3))
    (by decide)

private def emitImpAxDN {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lA lBot lN lNN lTop : Lit N}
    (hgN : ImpGateIn extCNF lN lA lBot) (hgNN : ImpGateIn extCNF lNN lN lBot)
    (hgTop : ImpGateIn extCNF lTop lNN lA)
    (iBotNeg : Nat) (hBotNeg : b.HasClause iBotNeg [lBot.neg]) :
    DAGResStepOut b 8 [lTop] :=
  have hN1 : [lN.neg.neg, lA] ∈ extCNF := by rw [lit_neg_neg]; exact hgN.1
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lNN.neg, lN.neg, lBot] hgNN.2.2) fun b1 hm1 i1 h1 =>
      dagStepSeq (dagKillLast3 b1 lNN.neg lN.neg lBot i1 iBotNeg h1 (hm1 _ _ hBotNeg))
        fun b2 _ i2 h2 =>
        dagStepSeq (dagPushAx b2 [lTop, lNN] hgTop.1) fun b3 hm3 i3 h3 =>
          dagStepSeq (dagBinTrans b3 lTop lNN lN.neg i3 i2 h3 (hm3 _ _ h2)) fun b4 _ i4 h4 =>
            dagStepSeq (dagPushAx b4 [lN.neg.neg, lA] hN1) fun b5 hm5 i5 h5 =>
              dagStepSeq (dagBinTrans b5 lTop lN.neg lA i4 i5 (hm5 _ _ h4) h5) fun b6 _ i6 h6 =>
                dagStepSeq (dagPushAx b6 [lTop, lA.neg] hgTop.2.1) fun b7 hm7 i7 h7 =>
                  dagBinRes2 b7 lTop lA i6 i7 (hm7 _ _ h6) h7)
    (by decide)

private def emitAxS_TACn {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lABC lAB lAC lR lTop : Lit N}
    (hgR : ImpGateIn extCNF lR lAB lAC) (hgTop : ImpGateIn extCNF lTop lABC lR) :
    DAGResStepOut b 3 [lTop, lAC.neg] :=
  have hR2 : [lR.neg.neg, lAC.neg] ∈ extCNF := by rw [lit_neg_neg]; exact hgR.2.1
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lTop, lR.neg] hgTop.2.1) fun b1 _ i1 h1 =>
      dagStepSeq (dagPushAx b1 [lR.neg.neg, lAC.neg] hR2) fun b2 hm2 i2 h2 =>
        dagBinTrans b2 lTop lR.neg lAC.neg i1 i2 (hm2 _ _ h1) h2)
    (by decide)

private def emitAxS_TB {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lA lB lABC lAB lAC lR lTop : Lit N}
    (hgAB : ImpGateIn extCNF lAB lA lB) (hgR : ImpGateIn extCNF lR lAB lAC)
    (hgTop : ImpGateIn extCNF lTop lABC lR)
    (iTA : Nat) (hTA : b.HasClause iTA [lTop, lA]) :
    DAGResStepOut b 6 [lTop, lB] :=
  have hR1 : [lR.neg.neg, lAB] ∈ extCNF := by rw [lit_neg_neg]; exact hgR.1
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lTop, lR.neg] hgTop.2.1) fun b1 hm1 i1 h1 =>
      dagStepSeq (dagPushAx b1 [lR.neg.neg, lAB] hR1) fun b2 hm2 i2 h2 =>
        dagStepSeq (dagBinTrans b2 lTop lR.neg lAB i1 i2 (hm2 _ _ h1) h2) fun b3 hm3 i3 h3 =>
          dagStepSeq (dagPushAx b3 [lAB.neg, lA.neg, lB] hgAB.2.2) fun b4 hm4 i4 h4 =>
            dagStepSeq (dagBinTern3 b4 lTop lAB lA.neg lB i3 i4 (hm4 _ _ h3) h4)
              fun b5 hm5 i5 h5 =>
              dagBinRes3 b5 lTop lA lB iTA i5
                (hm5 _ _ (hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hTA))))) h5)
    (by decide)

private def emitAxS_TBC {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lA lBC lABC lR lTop : Lit N}
    (hgABC : ImpGateIn extCNF lABC lA lBC) (hgTop : ImpGateIn extCNF lTop lABC lR)
    (iTA : Nat) (hTA : b.HasClause iTA [lTop, lA]) :
    DAGResStepOut b 4 [lTop, lBC] :=
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lTop, lABC] hgTop.1) fun b1 hm1 i1 h1 =>
      dagStepSeq (dagPushAx b1 [lABC.neg, lA.neg, lBC] hgABC.2.2) fun b2 hm2 i2 h2 =>
        dagStepSeq (dagBinTern3 b2 lTop lABC lA.neg lBC i1 i2 (hm2 _ _ h1) h2)
          fun b3 hm3 i3 h3 =>
          dagBinRes3 b3 lTop lA lBC iTA i3 (hm3 _ _ (hm2 _ _ (hm1 _ _ hTA))) h3)
    (by decide)

private def emitAxS_fin {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lB lC lBC lTop : Lit N} (hgBC : ImpGateIn extCNF lBC lB lC)
    (iTBC iTB iTCn : Nat)
    (hTBC : b.HasClause iTBC [lTop, lBC])
    (hTB : b.HasClause iTB [lTop, lB])
    (hTCn : b.HasClause iTCn [lTop, lC.neg]) :
    DAGResStepOut b 4 [lTop] :=
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lBC.neg, lB.neg, lC] hgBC.2.2) fun b1 hm1 i1 h1 =>
      dagStepSeq (dagBinTern3 b1 lTop lBC lB.neg lC iTBC i1 (hm1 _ _ hTBC) h1)
        fun b2 hm2 i2 h2 =>
        dagStepSeq (dagBinRes3 b2 lTop lB lC iTB i2 (hm2 _ _ (hm1 _ _ hTB)) h2)
          fun b3 hm3 i3 h3 =>
          dagBinRes2 b3 lTop lC i3 iTCn h3 (hm3 _ _ (hm2 _ _ (hm1 _ _ hTCn))))
    (by decide)

private def emitImpAxS {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    {lA lB lC lBC lABC lAB lAC lR lTop : Lit N}
    (hgBC : ImpGateIn extCNF lBC lB lC)
    (hgABC : ImpGateIn extCNF lABC lA lBC)
    (hgAB : ImpGateIn extCNF lAB lA lB)
    (hgAC : ImpGateIn extCNF lAC lA lC)
    (hgR : ImpGateIn extCNF lR lAB lAC)
    (hgTop : ImpGateIn extCNF lTop lABC lR) :
    DAGResStepOut b 21 [lTop] :=
  have hAC1 : [lAC.neg.neg, lA] ∈ extCNF := by rw [lit_neg_neg]; exact hgAC.1
  have hAC2 : [lAC.neg.neg, lC.neg] ∈ extCNF := by rw [lit_neg_neg]; exact hgAC.2.1
  dagStepWeakenBound
    (dagStepSeq (emitAxS_TACn b hgR hgTop) fun b1 _ iTACn hTACn =>
      dagStepSeq (dagPushAx b1 [lAC.neg.neg, lA] hAC1) fun b2 hm2 iAC1 hAC1 =>
        dagStepSeq (dagBinTrans b2 lTop lAC.neg lA iTACn iAC1 (hm2 _ _ hTACn) hAC1)
          fun b3 hm3 iTA hTA =>
          dagStepSeq (dagPushAx b3 [lAC.neg.neg, lC.neg] hAC2) fun b4 hm4 iAC2 hAC2 =>
            dagStepSeq (dagBinTrans b4 lTop lAC.neg lC.neg iTACn iAC2
              (hm4 _ _ (hm3 _ _ (hm2 _ _ hTACn))) hAC2) fun b5 hm5 iTCn hTCn =>
              dagStepSeq (emitAxS_TB b5 hgAB hgR hgTop iTA (hm5 _ _ (hm4 _ _ hTA)))
                fun b6 hm6 iTB hTB =>
                dagStepSeq (emitAxS_TBC b6 hgABC hgTop iTA
                  (hm6 _ _ (hm5 _ _ (hm4 _ _ hTA)))) fun b7 hm7 iTBC hTBC =>
                  emitAxS_fin b7 hgBC iTBC iTB iTCn hTBC (hm7 _ _ hTB) (hm7 _ _ (hm6 _ _ hTCn)))
    (by decide)

private def emitClauseConsStep {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (P : Clause N) {lL lLs lBot lNegL lOut : Lit N}
    (hgNegL : ImpGateIn extCNF lNegL lL lBot)
    (hgOut : ImpGateIn extCNF lOut lNegL lLs)
    (iBotNeg iIn : Nat)
    (hBotNeg : b.HasClause iBotNeg [lBot.neg])
    (hIn : b.HasClause iIn (lL :: lLs :: P)) :
    DAGResStepOut b 7 (lOut :: P) :=
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [lOut, lLs.neg] hgOut.2.1) fun b1 hm1 i1 h1 =>
      dagStepSeq (dagPushResLit b1 lLs iIn i1 (lL :: lLs :: P) [lOut, lLs.neg] (lL :: lOut :: P)
          (hm1 _ _ hIn) h1
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h2
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp h2 with rfl | hP
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP)))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h2
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact Or.inl (List.mem_singleton.mp h2))) fun b2 hm2 iLO hLO =>
        dagStepSeq (dagPushAx b2 [lNegL.neg, lL.neg, lBot] hgNegL.2.2) fun b3 hm3 i3 h3 =>
          dagStepSeq (dagKillLast3 b3 lNegL.neg lL.neg lBot i3 iBotNeg h3
              (hm3 _ _ (hm2 _ _ (hm1 _ _ hBotNeg)))) fun b4 hm4 i4 h4 =>
            dagStepSeq (dagPushAx b4 [lOut, lNegL] hgOut.1) fun b5 hm5 i5 h5 =>
              dagStepSeq (dagBinTrans b5 lOut lNegL lL.neg i5 i4 h5 (hm5 _ _ h4))
                fun b6 hm6 iOLn hOLn =>
                dagPushResLit b6 lL iLO iOLn (lL :: lOut :: P) [lOut, lL.neg] (lOut :: P)
                  (hm6 _ _ (hm5 _ _ (hm4 _ _ (hm3 _ _ hLO)))) hOLn
                  List.mem_cons_self
                  (List.mem_cons_of_mem _ List.mem_cons_self)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hrest
                    · exact Or.inl rfl
                    · exact Or.inr hrest)
                  (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hln
                    · exact Or.inr List.mem_cons_self
                    · exact Or.inl (List.mem_singleton.mp hln)))
    (by decide)

private def emitHeadLitToWire {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF)
    (P : Clause N) (v' : Fin N) (s : Bool) (lL lLs : Lit N)
    (hPos : s = true → lL = ⟨v', true⟩)
    (hNeg : s = false → [lL, ⟨v', true⟩] ∈ extCNF)
    (iIn : Nat) (hIn : b.HasClause iIn (lLs :: ⟨v', s⟩ :: P)) :
    DAGResStepOut b 2 (lL :: lLs :: P) :=
  if hs : s = true then
    have heq : lL = ⟨v', s⟩ := by rw [hPos hs, hs]
    dagStepWeakenBound
      (dagPushWeaken b iIn (lLs :: ⟨v', s⟩ :: P) (lL :: lLs :: P) hIn (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h2 with rfl | hP
          · rw [heq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP)))
      (by decide)
  else
    have hsf : s = false := Bool.eq_false_iff.mpr hs
    have hIn' : b.HasClause iIn (lLs :: (⟨v', true⟩ : Lit N).neg :: P) := by
      rw [hsf] at hIn; exact hIn
    dagStepWeakenBound
      (dagStepSeq (dagPushAx b [lL, ⟨v', true⟩] (hNeg hsf)) fun b1 hm1 iAx hAx =>
        dagPushResLit b1 ⟨v', true⟩ iAx iIn [lL, ⟨v', true⟩]
          (lLs :: (⟨v', true⟩ : Lit N).neg :: P) (lL :: lLs :: P)
          hAx (hm1 _ _ hIn')
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hv
            · exact Or.inr List.mem_cons_self
            · exact Or.inl (List.mem_singleton.mp hv))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h2
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp h2 with rfl | hP
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP))))
      (by decide)

/-- Raw variable-index and polarity pair `(idx, sign)` for Tseitin gate tables. -/
abbrev RawWire := Nat × Bool
/-- Raw two-input Tseitin conjunction gate `(in1, in2)`. -/
abbrev RawGate := RawWire × RawWire

/-- Flip polarity of a `RawWire`. -/
def negRawWire (w : RawWire) : RawWire :=
  (w.1, !w.2)

private def findRawGateAux (g : RawGate) : Nat → List RawGate → Option Nat
  | _, [] => none
  | i, x :: xs => if x = g then some i else findRawGateAux g (i + 1) xs

private theorem findRawGateAux_some {g : RawGate} :
    ∀ {i r : Nat} {xs : List RawGate},
      findRawGateAux g i xs = some r →
      i ≤ r ∧ r < i + xs.length ∧ xs[r - i]? = some g
  | _, _, [], h => by cases h
  | i, r, x :: xs, h => by
      dsimp only [findRawGateAux] at h
      by_cases hx : x = g
      · rw [ite_pos_eq hx] at h
        injection h with hr
        subst hr
        refine ⟨Nat.le_refl _, ?_, ?_⟩
        · rw [List.length_cons]; omega
        · rw [Nat.sub_self, List.getElem?_cons_zero, hx]
      · rw [ite_neg_eq hx] at h
        obtain ⟨h1, h2, h3⟩ := findRawGateAux_some h
        refine ⟨by omega, by rw [List.length_cons]; omega, ?_⟩
        rw [show r - i = (r - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact h3

private theorem findRawGateAux_prefix {g : RawGate} :
    ∀ {i r : Nat} {xs : List RawGate} (ys : List RawGate),
      findRawGateAux g i xs = some r → findRawGateAux g i (xs ++ ys) = some r
  | _, _, [], _, h => by cases h
  | i, r, x :: xs, ys, h => by
      dsimp only [findRawGateAux, List.cons_append] at h ⊢
      by_cases hx : x = g
      · rw [ite_pos_eq hx] at h ⊢; exact h
      · rw [ite_neg_eq hx] at h ⊢; exact findRawGateAux_prefix ys h

private theorem findRawGateAux_append_self_of_none {g : RawGate} :
    ∀ {i : Nat} {xs : List RawGate},
      findRawGateAux g i xs = none →
      findRawGateAux g i (xs ++ [g]) = some (i + xs.length)
  | i, [], _ => by
      dsimp only [List.nil_append, findRawGateAux, List.length_nil]
      rw [ite_pos_eq rfl, Nat.add_zero]
  | i, x :: xs, h => by
      dsimp only [findRawGateAux, List.cons_append] at h ⊢
      by_cases hx : x = g
      · rw [ite_pos_eq hx] at h; cases h
      · rw [ite_neg_eq hx] at h ⊢
        rw [findRawGateAux_append_self_of_none h, List.length_cons]
        exact congrArg some (by omega)

private def ensureRawGate (g : RawGate) (raw : List RawGate) : List RawGate × Nat :=
  match findRawGateAux g 0 raw with
  | some r => (raw, r)
  | none => (raw ++ [g], raw.length)

/-- Acyclicity check for a `RawGate` at extension offset `idx`. -/
def rawGateValid (n idx : Nat) (g : RawGate) : Bool :=
  decide (g.1.1 < n + idx) && decide (g.2.1 < n + idx)

/-- Sequential acyclicity check across a list of `RawGate`s starting at `idx`. -/
def rawListValid (n : Nat) : Nat → List RawGate → Bool
  | _, [] => true
  | idx, g :: gs => rawGateValid n idx g && rawListValid n (idx + 1) gs

/-- `rawListValid` splits across list concatenation `xs ++ ys`. -/
theorem rawListValid_append (n : Nat) :
    ∀ (idx : Nat) (xs ys : List RawGate),
      rawListValid n idx (xs ++ ys) =
        (rawListValid n idx xs && rawListValid n (idx + xs.length) ys)
  | idx, [], ys => by simp [rawListValid]
  | idx, x :: xs, ys => by
      simp only [List.cons_append, rawListValid, List.length_cons]
      rw [rawListValid_append n (idx + 1) xs ys, Bool.and_assoc]
      rw [show idx + 1 + xs.length = idx + (xs.length + 1) by omega]

private theorem ensureRawGate_spec (n : Nat) (g : RawGate) (raw : List RawGate)
    (hVal : rawListValid n 0 raw = true)
    (hg1 : g.1.1 < n + raw.length) (hg2 : g.2.1 < n + raw.length) :
    let res := ensureRawGate g raw
    (∃ sfx, res.1 = raw ++ sfx ∧ sfx.length ≤ 1) ∧
    rawListValid n 0 res.1 = true ∧
    res.2 < res.1.length ∧
    findRawGateAux g 0 res.1 = some res.2 := by
  dsimp only [ensureRawGate]
  cases hf : findRawGateAux g 0 raw with
  | some r =>
      obtain ⟨_, hlt, _⟩ := findRawGateAux_some hf
      rw [Nat.zero_add] at hlt
      exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, hlt, hf⟩
  | none =>
      refine ⟨⟨[g], rfl, Nat.le_refl 1⟩, ?_, ?_, ?_⟩
      · rw [rawListValid_append, hVal, Bool.true_and, Nat.zero_add]
        simp only [rawListValid, rawGateValid, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hg1, hg2⟩
      · rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
      · have hap := findRawGateAux_append_self_of_none hf
        rwa [Nat.zero_add] at hap

private def evalWire {M : Nat} (n : Nat) (vMap : Nat → RawWire) (raw : List RawGate) :
    FregeFormula M → Option RawWire
  | .var v => some (vMap v.val)
  | .falsum => some (n, true)
  | .imp α β =>
      match evalWire n vMap raw α with
      | none => none
      | some w1 =>
          match evalWire n vMap raw β with
          | none => none
          | some w2 =>
              match findRawGateAux (w1, negRawWire w2) 0 raw with
              | some idx => some (n + idx, false)
              | none => none

private theorem evalWire_append {M : Nat} {n : Nat} {vMap : Nat → RawWire} {raw : List RawGate}
    (sfx : List RawGate) :
    ∀ {φ : FregeFormula M} {w : RawWire},
      evalWire n vMap raw φ = some w → evalWire n vMap (raw ++ sfx) φ = some w
  | .var _, _, h => h
  | .falsum, _, h => h
  | .imp α β, w, h => by
      dsimp only [evalWire] at h ⊢
      cases h1 : evalWire n vMap raw α with
      | none => rw [h1] at h; cases h
      | some w1 =>
          cases h2 : evalWire n vMap raw β with
          | none => rw [h1, h2] at h; cases h
          | some w2 =>
              rw [h1, h2] at h
              dsimp only at h
              cases hf : findRawGateAux (w1, negRawWire w2) 0 raw with
              | none => rw [hf] at h; cases h
              | some idx =>
                  rw [hf] at h
                  rw [evalWire_append sfx h1, evalWire_append sfx h2]
                  dsimp only [evalWire]
                  rw [findRawGateAux_prefix sfx hf]
                  exact h

private theorem evalWire_lt {M : Nat} {n : Nat} {vMap : Nat → RawWire} {raw : List RawGate}
    (hPos : 1 ≤ raw.length) (hv : ∀ u < M, (vMap u).1 < n + raw.length) :
    ∀ {φ : FregeFormula M} {w : RawWire},
      evalWire n vMap raw φ = some w → w.1 < n + raw.length
  | .var v, _, h => by
      injection h with heq
      rw [← heq]
      exact hv v.val v.isLt
  | .falsum, _, h => by
      injection h with heq
      rw [← heq]
      dsimp only
      omega
  | .imp α β, w, h => by
      dsimp only [evalWire] at h
      cases h1 : evalWire n vMap raw α with
      | none => rw [h1] at h; cases h
      | some w1 =>
          cases h2 : evalWire n vMap raw β with
          | none => rw [h1, h2] at h; cases h
          | some w2 =>
              rw [h1, h2] at h
              dsimp only at h
              cases hf : findRawGateAux (w1, negRawWire w2) 0 raw with
              | none => rw [hf] at h; cases h
              | some idx =>
                  rw [hf] at h
                  injection h with hw
                  subst hw
                  obtain ⟨_, hlt, _⟩ := findRawGateAux_some hf
                  dsimp only
                  omega

private theorem evalWire_congr_varsLt {M : Nat} {n B : Nat} {vMap1 vMap2 : Nat → RawWire}
    (raw : List RawGate) (hag : ∀ u < B, vMap1 u = vMap2 u) :
    ∀ {φ : FregeFormula M},
      formulaUsesVarsLt B φ = true →
      evalWire n vMap1 raw φ = evalWire n vMap2 raw φ
  | .var v, hv => by
      dsimp only [formulaUsesVarsLt] at hv
      dsimp only [evalWire]
      rw [hag v.val (of_decide_eq_true hv)]
  | .falsum, _ => rfl
  | .imp α β, hv => by
      simp only [formulaUsesVarsLt, Bool.and_eq_true] at hv
      dsimp only [evalWire]
      rw [evalWire_congr_varsLt raw hag hv.1, evalWire_congr_varsLt raw hag hv.2]

private theorem evalWire_liftFormula {n m : Nat} {vMap : Nat → RawWire} (raw : List RawGate)
    (hbase : ∀ u < n, vMap u = (u, true)) :
    ∀ (ψ : FregeFormula n),
      evalWire n vMap raw (liftFormula m ψ) = evalWire n (fun u => (u, true)) raw ψ
  | .var v => by
      dsimp only [liftFormula, evalWire, Fin.val_castAdd]
      rw [hbase v.val v.isLt]
  | .falsum => rfl
  | .imp α β => by
      dsimp only [liftFormula, evalWire]
      rw [evalWire_liftFormula raw hbase α, evalWire_liftFormula raw hbase β]

private def compileFormulaRaw {M : Nat} (n : Nat) (vMap : Nat → RawWire) (raw : List RawGate) :
    FregeFormula M → List RawGate × RawWire
  | .var v => (raw, vMap v.val)
  | .falsum => (raw, (n, true))
  | .imp α β =>
      let r1 := compileFormulaRaw n vMap raw α
      let r2 := compileFormulaRaw n vMap r1.1 β
      let r3 := ensureRawGate (r1.2, negRawWire r2.2) r2.1
      (r3.1, (n + r3.2, false))

private theorem compileFormulaRaw_spec {M : Nat} (n : Nat) (vMap : Nat → RawWire)
    (raw : List RawGate) (φ : FregeFormula M)
    (hPos : 1 ≤ raw.length) (hVal : rawListValid n 0 raw = true)
    (hv : ∀ u < M, (vMap u).1 < n + raw.length) :
    let res := compileFormulaRaw n vMap raw φ
    (∃ sfx, res.1 = raw ++ sfx ∧ sfx.length ≤ φ.formSize) ∧
    1 ≤ res.1.length ∧
    rawListValid n 0 res.1 = true ∧
    res.2.1 < n + res.1.length ∧
    evalWire n vMap res.1 φ = some res.2 := by
  induction φ generalizing raw with
  | var v =>
      exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hPos, hVal, hv v.val v.isLt, rfl⟩
  | falsum =>
      dsimp only [compileFormulaRaw]
      exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hPos, hVal, by omega, rfl⟩
  | imp α β ih1 ih2 =>
      dsimp only [compileFormulaRaw]
      obtain ⟨⟨s1, hs1, hl1⟩, hPos1, hVal1, hw1, hev1⟩ := ih1 raw hPos hVal hv
      have hv1 : ∀ u < M, (vMap u).1 < n + (compileFormulaRaw n vMap raw α).1.length := fun u hu => by
        have h0 := hv u hu; rw [hs1, List.length_append]; omega
      obtain ⟨⟨s2, hs2, hl2⟩, hPos2, hVal2, hw2, hev2⟩ :=
        ih2 (compileFormulaRaw n vMap raw α).1 hPos1 hVal1 hv1
      have hw1' : (compileFormulaRaw n vMap raw α).2.1 <
          n + (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).1.length := by
        rw [hs2, List.length_append]; omega
      obtain ⟨⟨s3, hs3, hl3⟩, hVal3, hidx3, hfind3⟩ :=
        ensureRawGate_spec n
          ((compileFormulaRaw n vMap raw α).2,
           negRawWire (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).2)
          (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).1
          hVal2 hw1' hw2
      refine ⟨⟨s1 ++ (s2 ++ s3), ?_, ?_⟩, ?_, hVal3, Nat.add_lt_add_left hidx3 n, ?_⟩
      · rw [hs3, hs2, hs1, List.append_assoc, List.append_assoc]
      · simp only [List.length_append, FregeFormula.formSize]; omega
      · rw [hs3, List.length_append]; omega
      · have hev1_2 : evalWire n vMap (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).1 α =
            some (compileFormulaRaw n vMap raw α).2 := by
          rw [hs2]; exact evalWire_append s2 hev1
        have hev1' : evalWire n vMap
            (ensureRawGate ((compileFormulaRaw n vMap raw α).2,
              negRawWire (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).2)
              (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).1).1 α =
            some (compileFormulaRaw n vMap raw α).2 := by
          rw [hs3]; exact evalWire_append s3 hev1_2
        have hev2' : evalWire n vMap
            (ensureRawGate ((compileFormulaRaw n vMap raw α).2,
              negRawWire (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).2)
              (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).1).1 β =
            some (compileFormulaRaw n vMap (compileFormulaRaw n vMap raw α).1 β).2 := by
          rw [hs3]; exact evalWire_append s3 hev2
        dsimp only [evalWire]
        rw [hev1', hev2']
        dsimp only
        rw [hfind3]

private def compileExtDefsRaw {n m : Nat} :
    Nat → (Nat → RawWire) → List RawGate → List (FregeFormula (n + m)) →
    (Nat → RawWire) × List RawGate
  | _, vMap, raw, [] => (vMap, raw)
  | idx, vMap, raw, φ :: rest =>
      let r1 := compileFormulaRaw n vMap raw φ
      let vMap1 : Nat → RawWire := fun u => if u = n + idx then r1.2 else vMap u
      compileExtDefsRaw (idx + 1) vMap1 r1.1 rest

private theorem compileExtDefsRaw_spec {n m : Nat} :
    ∀ (idx : Nat) (vMap : Nat → RawWire) (raw : List RawGate) (defs : List (FregeFormula (n + m))),
      1 ≤ raw.length →
      rawListValid n 0 raw = true →
      (∀ u < n + m, (vMap u).1 < n + raw.length) →
      extDefsValid n m idx defs = true →
      let res := compileExtDefsRaw idx vMap raw defs
      (∃ sfx, res.2 = raw ++ sfx ∧ sfx.length ≤ fregeListFormSize defs) ∧
      1 ≤ res.2.length ∧
      rawListValid n 0 res.2 = true ∧
      (∀ u < n + m, (res.1 u).1 < n + res.2.length) ∧
      (∀ u < n + idx, res.1 u = vMap u) ∧
      (∀ j < defs.length, evalWire n res.1 res.2 (defs.getD j .falsum) = some (res.1 (n + idx + j)))
  | idx, vMap, raw, [], hPos, hVal, hv, _ =>
      ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hPos, hVal, hv,
       fun _ _ => rfl, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | idx, vMap, raw, φ :: rest, hPos, hVal, hv, hExt => by
      simp only [extDefsValid, Bool.and_eq_true] at hExt
      dsimp only [compileExtDefsRaw]
      obtain ⟨⟨s1, hs1, hl1⟩, hPos1, hVal1, hw1, hev1⟩ :=
        compileFormulaRaw_spec n vMap raw φ hPos hVal hv
      let r1 := compileFormulaRaw n vMap raw φ
      let vMap1 : Nat → RawWire := fun u => if u = n + idx then r1.2 else vMap u
      have hv1 : ∀ u < n + m, (vMap1 u).1 < n + r1.1.length := fun u hu => by
        dsimp only [vMap1]
        by_cases heq : u = n + idx
        · rw [ite_pos_eq heq]; exact hw1
        · rw [ite_neg_eq heq]; have := hv u hu; rw [hs1, List.length_append]; omega
      obtain ⟨⟨s2, hs2, hl2⟩, hPos2, hVal2, hv2, hag2, hall2⟩ :=
        compileExtDefsRaw_spec (idx + 1) vMap1 r1.1 rest hPos1 hVal1 hv1 hExt.2
      refine ⟨⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc], ?_⟩, hPos2, hVal2, hv2, ?_, ?_⟩
      · dsimp only [fregeListFormSize]
        simp only [List.foldl_cons, Nat.zero_add, List.length_append]
        rw [fregeListFormSize_foldl_add]
        omega
      · intro u hu
        rw [hag2 u (by omega)]
        dsimp only [vMap1]
        exact ite_neg_eq (by omega)
      · intro j hj
        cases j with
        | zero =>
            simp only [List.getD_cons_zero, Nat.add_zero]
            have hag_phi : ∀ u < n + idx, (compileExtDefsRaw (idx + 1) vMap1 r1.1 rest).1 u = vMap u := by
              intro u hu
              rw [hag2 u (by omega)]
              dsimp only [vMap1]
              exact ite_neg_eq (by omega)
            have hev_congr := evalWire_congr_varsLt (n := n) r1.1 hag_phi hExt.1
            have hev_app := evalWire_append s2 (hev_congr.trans hev1)
            rw [← hs2] at hev_app
            have hval_idx : (compileExtDefsRaw (idx + 1) vMap1 r1.1 rest).1 (n + idx) = r1.2 := by
              rw [hag2 (n + idx) (by omega)]
              dsimp only [vMap1]
              exact ite_pos_eq rfl
            rw [hval_idx]
            exact hev_app
        | succ j' =>
            simp only [List.getD_cons_succ]
            have hj' : j' < rest.length := by rw [List.length_cons] at hj; omega
            have hsub := hall2 j' hj'
            rwa [show n + (idx + 1) + j' = n + idx + (j' + 1) by omega] at hsub

private def compileLinesRaw {M : Nat} (n : Nat) (vMap : Nat → RawWire) :
    List RawGate → List (FregeFormula M) → List RawGate
  | raw, [] => raw
  | raw, φ :: rest => compileLinesRaw n vMap (compileFormulaRaw n vMap raw φ).1 rest

private theorem compileLinesRaw_spec {M : Nat} (n : Nat) (vMap : Nat → RawWire) :
    ∀ (raw : List RawGate) (fs : List (FregeFormula M)),
      1 ≤ raw.length →
      rawListValid n 0 raw = true →
      (∀ u < M, (vMap u).1 < n + raw.length) →
      let rawF := compileLinesRaw n vMap raw fs
      (∃ sfx, rawF = raw ++ sfx ∧ sfx.length ≤ fregeListFormSize fs) ∧
      1 ≤ rawF.length ∧
      rawListValid n 0 rawF = true ∧
      (∀ φ ∈ fs, ∃ w, evalWire n vMap rawF φ = some w)
  | raw, [], hPos, hVal, _ =>
      ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hPos, hVal,
       fun _ h => False.elim (List.not_mem_nil h)⟩
  | raw, φ :: rest, hPos, hVal, hv => by
      dsimp only [compileLinesRaw]
      obtain ⟨⟨s1, hs1, hl1⟩, hPos1, hVal1, _, hev1⟩ :=
        compileFormulaRaw_spec n vMap raw φ hPos hVal hv
      have hv1 : ∀ u < M, (vMap u).1 < n + (compileFormulaRaw n vMap raw φ).1.length := fun u hu => by
        have := hv u hu; rw [hs1, List.length_append]; omega
      obtain ⟨⟨s2, hs2, hl2⟩, hPos2, hVal2, hall2⟩ :=
        compileLinesRaw_spec n vMap (compileFormulaRaw n vMap raw φ).1 rest hPos1 hVal1 hv1
      refine ⟨⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc], ?_⟩, hPos2, hVal2, ?_⟩
      · dsimp only [fregeListFormSize]
        simp only [List.foldl_cons, Nat.zero_add, List.length_append]
        rw [fregeListFormSize_foldl_add]
        omega
      · intro ψ hψ
        rcases List.mem_cons.mp hψ with rfl | hm
        · refine ⟨(compileFormulaRaw n vMap raw ψ).2, ?_⟩
          rw [hs2]
          exact evalWire_append s2 hev1
        · exact hall2 ψ hm

/-- Total conversion from `RawWire` to `Lit N` when `0 < N`. -/
def rawWireToLit {N : Nat} (hN : 0 < N) (w : RawWire) : Lit N :=
  if h : w.1 < N then ⟨⟨w.1, h⟩, w.2⟩ else ⟨⟨0, hN⟩, w.2⟩

/-- `rawWireToLit` commutes with wire negation `negRawWire` and `Lit.neg`. -/
theorem rawWireToLit_neg {N : Nat} (hN : 0 < N) (w : RawWire) :
    rawWireToLit hN (negRawWire w) = (rawWireToLit hN w).neg := by
  dsimp only [rawWireToLit, negRawWire, Lit.neg]
  by_cases h : w.1 < N
  · rw [dite_pos_eq h, dite_pos_eq h]
  · rw [dite_neg_eq h, dite_neg_eq h]

/-- Exact literal value of `rawWireToLit` whenever `w.1 < N`. -/
theorem rawWireToLit_eq_of_lt {N : Nat} (hN : 0 < N) (w : RawWire) (hw : w.1 < N) :
    rawWireToLit hN w = ⟨⟨w.1, hw⟩, w.2⟩ := by
  dsimp only [rawWireToLit]
  exact dite_pos_eq hw

/-- Convert a `RawGate` into an `ERExtDef N`. -/
def rawGateToERDef {N : Nat} (hN : 0 < N) (g : RawGate) : ERExtDef N :=
  ⟨rawWireToLit hN g.1, rawWireToLit hN g.2⟩

/-- Convert `rawListValid` into `erExtDefsValid` on mapped `ERExtDef`s. -/
theorem rawListValid_to_erExtDefsValid {n K : Nat} (hN : 0 < n + K) :
    ∀ (idx : Nat) (gs : List RawGate),
      idx + gs.length ≤ K →
      rawListValid n idx gs = true →
      erExtDefsValid n K idx (gs.map (rawGateToERDef hN)) = true
  | _, [], _, _ => rfl
  | idx, g :: gs, hlen, hv => by
      simp only [rawListValid, rawGateValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : g.1.1 < n + K := by rw [List.length_cons] at hlen; omega
      have h2 : g.2.1 < n + K := by rw [List.length_cons] at hlen; omega
      simp only [List.map_cons, erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, rawListValid_to_erExtDefsValid hN (idx + 1) gs
        (by rw [List.length_cons] at hlen; omega) hv.2⟩
      · rw [rawGateToERDef, rawWireToLit_eq_of_lt hN g.1 h1]; exact hv.1.1
      · rw [rawGateToERDef, rawWireToLit_eq_of_lt hN g.2 h2]; exact hv.1.2

/-- Every Tseitin clause of gate `i` belongs to `erAllExtClauses`. -/
theorem tseitin_sub_erAllExtClauses {n K : Nat} :
    ∀ (idx i : Nat) (defs : List (ERExtDef (n + K))) (d : ERExtDef (n + K))
      (hLen : idx + defs.length ≤ K) (hget : defs[i]? = some d),
      ∀ c ∈ tseitinAndClauses ⟨n + (idx + i), by
          have hi : i < defs.length := (List.getElem?_eq_some_iff.mp hget).1
          omega⟩ d,
        c ∈ erAllExtClauses n K idx defs
  | _, _, [], _, _, hget, _, _ => by cases hget
  | idx, 0, d0 :: rest, d, hLen, hget, c, hc => by
      rw [List.getElem?_cons_zero] at hget
      injection hget with hd
      subst hd
      have hlt : n + idx < n + K := by rw [List.length_cons] at hLen; omega
      dsimp only [erAllExtClauses]
      rw [dite_pos_eq hlt]
      refine List.mem_append_left _ ?_
      simpa only [Nat.add_zero] using hc
  | idx, i + 1, d0 :: rest, d, hLen, hget, c, hc => by
      rw [List.getElem?_cons_succ] at hget
      have hlt : n + idx < n + K := by rw [List.length_cons] at hLen; omega
      dsimp only [erAllExtClauses]
      rw [dite_pos_eq hlt]
      refine List.mem_append_right _ ?_
      have hc' : c ∈ tseitinAndClauses ⟨n + ((idx + 1) + i), by
          have hi : i < rest.length := (List.getElem?_eq_some_iff.mp hget).1
          rw [List.length_cons] at hLen; omega⟩ d := by
        have hfin : (⟨n + ((idx + 1) + i), by
            have hi : i < rest.length := (List.getElem?_eq_some_iff.mp hget).1
            rw [List.length_cons] at hLen; omega⟩ : Fin (n + K)) =
            ⟨n + (idx + (i + 1)), by
              have hi : i < rest.length := (List.getElem?_eq_some_iff.mp hget).1
              rw [List.length_cons] at hLen; omega⟩ := Fin.ext (by dsimp only; omega)
        rwa [hfin]
      exact tseitin_sub_erAllExtClauses (idx + 1) i rest d
        (by rw [List.length_cons] at hLen; omega) hget c hc'

private theorem evalWire_imp_ImpGateIn {M n : Nat} {cnf : CNF n}
    {vMap : Nat → RawWire} {raw : List RawGate}
    (hN : 0 < n + raw.length) (_hPos : 1 ≤ raw.length)
    (_hv : ∀ u < M, (vMap u).1 < n + raw.length)
    {α β : FregeFormula M} {wImp : RawWire}
    (hev : evalWire n vMap raw (.imp α β) = some wImp) :
    ∃ w1 w2 : RawWire,
      evalWire n vMap raw α = some w1 ∧
      evalWire n vMap raw β = some w2 ∧
      ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
        (rawWireToLit hN wImp) (rawWireToLit hN w1) (rawWireToLit hN w2) := by
  dsimp only [evalWire] at hev
  cases h1 : evalWire n vMap raw α with
  | none => rw [h1] at hev; cases hev
  | some w1 =>
      cases h2 : evalWire n vMap raw β with
      | none => rw [h1, h2] at hev; cases hev
      | some w2 =>
          rw [h1, h2] at hev
          dsimp only at hev
          cases hf : findRawGateAux (w1, negRawWire w2) 0 raw with
          | none => rw [hf] at hev; cases hev
          | some idx =>
              rw [hf] at hev
              injection hev with hwImp
              subst hwImp
              obtain ⟨_, hlt, hget⟩ := findRawGateAux_some hf
              rw [Nat.zero_add] at hlt
              rw [Nat.sub_zero] at hget
              let erDefs := raw.map (rawGateToERDef hN)
              have hgetMap : erDefs[idx]? = some (rawGateToERDef hN (w1, negRawWire w2)) := by
                dsimp only [erDefs]; rw [List.getElem?_map, hget]; rfl
              have hmemAll : ∀ c ∈ tseitinAndClauses ⟨n + idx, Nat.add_lt_add_left hlt n⟩
                  (rawGateToERDef hN (w1, negRawWire w2)), c ∈ erExtendedCNF cnf erDefs := by
                intro c hc
                refine List.mem_append_right _ ?_
                have hc0 : c ∈ tseitinAndClauses ⟨n + (0 + idx), by omega⟩
                    (rawGateToERDef hN (w1, negRawWire w2)) := by
                  simpa only [Nat.zero_add] using hc
                exact tseitin_sub_erAllExtClauses 0 idx erDefs
                  (rawGateToERDef hN (w1, negRawWire w2))
                  (by dsimp only [erDefs]; rw [List.length_map]; omega) hgetMap c hc0
              have hlImp : rawWireToLit hN (n + idx, false) =
                  ⟨⟨n + idx, Nat.add_lt_add_left hlt n⟩, false⟩ :=
                rawWireToLit_eq_of_lt hN (n + idx, false) (Nat.add_lt_add_left hlt n)
              refine ⟨w1, w2, rfl, rfl, ?_⟩
              rw [hlImp]
              dsimp only [ImpGateIn, Lit.neg]
              have hd2 : (rawGateToERDef hN (w1, negRawWire w2)).lit2 = (rawWireToLit hN w2).neg :=
                rawWireToLit_neg hN w2
              have hd1 : (rawGateToERDef hN (w1, negRawWire w2)).lit1 = rawWireToLit hN w1 := rfl
              refine ⟨?_, ?_, ?_⟩
              · have hm := hmemAll _ List.mem_cons_self
                rwa [hd1] at hm
              · have hm := hmemAll _ (List.mem_cons_of_mem _ List.mem_cons_self)
                rwa [hd2] at hm
              · have hm := hmemAll _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                rwa [hd1, hd2, lit_neg_neg] at hm

private def emitClauseWire {n K : Nat} {cnf : CNF n} {raw : List RawGate}
    (hn : 0 < n) (hLenK : raw.length = K) (hPos : 1 ≤ raw.length) :
    (D : Clause n) → (P : Clause (n + K)) → {wD : RawWire} →
    evalWire n (fun u => (u, true)) raw (clauseToFrege D) = some wD →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef (Nat.add_pos_left hn K))))) →
    (iBotNeg iDP : Nat) →
    b.HasClause iBotNeg [(⟨⟨n, by omega⟩, true⟩ : Lit (n + K)).neg] →
    b.HasClause iDP (liftClause K D ++ P) →
    DAGResStepOut b (10 * D.length + 1)
      (rawWireToLit (Nat.add_pos_left hn K) wD :: P)
  | [], P, wD, hev, b, _, iDP, _, hDP =>
      have hwD : wD = (n, true) := by
        dsimp only [clauseToFrege, evalWire] at hev
        injection hev with h
        exact h.symm
      have hlD : rawWireToLit (Nat.add_pos_left hn K) wD = ⟨⟨n, by omega⟩, true⟩ := by
        rw [hwD]
        exact rawWireToLit_eq_of_lt (Nat.add_pos_left hn K) (n, true) (by omega)
      dagStepCast
        (dagPushWeaken b iDP P (⟨⟨n, by omega⟩, true⟩ :: P)
          (by simpa only [liftClause, List.map_nil, List.nil_append] using hDP)
          (fun x hx => List.mem_cons_of_mem _ hx))
        (by simp)
        (by rw [hlD])
  | l :: ls, P, wOut, hev, b, iBotNeg, iDP, hBotNeg, hDP =>
      let hN : 0 < n + K := Nat.add_pos_left hn K
      have hvBase : ∀ u < n, ((u, true) : RawWire).1 < n + raw.length := fun u hu => by
        dsimp only; omega
      have hImpTop : ∃ wNegL wLs,
          evalWire n (fun u => (u, true)) raw (litToFrege l).neg = some wNegL ∧
          evalWire n (fun u => (u, true)) raw (clauseToFrege ls) = some wLs ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wOut) (rawWireToLit hN wNegL) (rawWireToLit hN wLs) := by
        have hev' : evalWire n (fun u => (u, true)) raw
            (.imp (litToFrege l).neg (clauseToFrege ls)) = some wOut := hev
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvBase hev'
        subst hLenK
        exact h
      let wNegL : RawWire :=
        (evalWire n (fun u => (u, true)) raw (litToFrege l).neg).getD (0, false)
      let wLs : RawWire :=
        (evalWire n (fun u => (u, true)) raw (clauseToFrege ls)).getD (0, false)
      have hevNegL : evalWire n (fun u => (u, true)) raw (litToFrege l).neg = some wNegL := by
        obtain ⟨x, _, hx, _⟩ := hImpTop
        dsimp only [wNegL]
        rw [hx]
        rfl
      have hevLs : evalWire n (fun u => (u, true)) raw (clauseToFrege ls) = some wLs := by
        obtain ⟨_, y, _, hy, _⟩ := hImpTop
        dsimp only [wLs]
        rw [hy]
        rfl
      have hgOut : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
          (rawWireToLit hN wOut) (rawWireToLit hN wNegL) (rawWireToLit hN wLs) := by
        obtain ⟨x, y, hx, hy, hg⟩ := hImpTop
        rw [hevNegL] at hx; injection hx with hx'
        rw [hevLs] at hy; injection hy with hy'
        subst hx' hy'
        exact hg
      have hImpNeg : ∃ wL wF,
          evalWire n (fun u => (u, true)) raw (litToFrege l) = some wL ∧
          evalWire n (fun u => (u, true)) raw .falsum = some wF ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wNegL) (rawWireToLit hN wL) (rawWireToLit hN wF) := by
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvBase hevNegL
        subst hLenK
        exact h
      let wL : RawWire := (evalWire n (fun u => (u, true)) raw (litToFrege l)).getD (0, false)
      have hevL : evalWire n (fun u => (u, true)) raw (litToFrege l) = some wL := by
        obtain ⟨x, _, hx, _⟩ := hImpNeg
        dsimp only [wL]
        rw [hx]
        rfl
      have hgNegL : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
          (rawWireToLit hN wNegL) (rawWireToLit hN wL) ⟨⟨n, by omega⟩, true⟩ := by
        obtain ⟨x, y, hx, hy, hg⟩ := hImpNeg
        rw [hevL] at hx; injection hx with hx'
        dsimp only [evalWire] at hy; injection hy with hy'
        subst hx'
        rw [← hy', rawWireToLit_eq_of_lt hN (n, true) (by omega)] at hg
        exact hg
      let v' : Fin (n + K) := Fin.castAdd K l.var
      have hPosL : l.sign = true → rawWireToLit hN wL = ⟨v', true⟩ := fun hs => by
        rcases l with ⟨v, s⟩
        dsimp only at hs
        subst hs
        dsimp only [litToFrege, evalWire] at hevL
        injection hevL with hwL
        rw [← hwL]
        exact rawWireToLit_eq_of_lt hN (v.val, true) (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n K))
      have hNegL : l.sign = false →
          [rawWireToLit hN wL, ⟨v', true⟩] ∈ erExtendedCNF cnf (raw.map (rawGateToERDef hN)) :=
        fun hs => by
          rcases l with ⟨v, s⟩
          dsimp only at hs
          subst hs
          have hevL' : evalWire n (fun u => (u, true)) raw ((.var v : FregeFormula n).imp .falsum) =
              some wL := hevL
          have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvBase hevL'
          subst hLenK
          obtain ⟨wV, _, hwV, _, hgV⟩ := h
          dsimp only [evalWire] at hwV
          injection hwV with hwV'
          rw [← hwV', rawWireToLit_eq_of_lt hN (v.val, true)
            (Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n raw.length))] at hgV
          exact hgV.1
      have hDP' : b.HasClause iDP (liftLit K l :: (liftClause K ls ++ P)) := by
        simpa only [liftClause, List.map_cons, List.cons_append] using hDP
      dagStepWeakenBound
        (dagStepSeq
          (dagPushWeaken b iDP (liftLit K l :: (liftClause K ls ++ P))
            (liftClause K ls ++ (liftLit K l :: P)) hDP' (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hrest
              · exact List.mem_append_right _ List.mem_cons_self
              · rcases List.mem_append.mp hrest with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
          fun b1 hm1 i1 h1 =>
          dagStepSeq (emitClauseWire hn hLenK hPos ls (liftLit K l :: P) hevLs b1
              iBotNeg i1 (hm1 _ _ hBotNeg) h1) fun b2 hm2 i2 h2 =>
            dagStepSeq (emitHeadLitToWire b2 P v' l.sign (rawWireToLit hN wL)
                (rawWireToLit hN wLs) hPosL hNegL i2 h2) fun b3 hm3 i3 h3 =>
              emitClauseConsStep b3 P hgNegL hgOut iBotNeg i3
                (hm3 _ _ (hm2 _ _ (hm1 _ _ hBotNeg))) h3)
        (by simp only [List.length_cons]; omega)

private def findHypClause {n : Nat} :
    (cnf : CNF n) → (φ : FregeFormula n) → φ ∈ cnf.map clauseToFrege →
    { D : Clause n // D ∈ cnf ∧ clauseToFrege D = φ }
  | [], _, h => False.elim (List.not_mem_nil h)
  | D :: Ds, φ, h =>
      if heq : clauseToFrege D = φ then
        ⟨D, List.mem_cons_self, heq⟩
      else
        let ⟨D', hm, hf⟩ := findHypClause Ds φ ((List.mem_cons.mp h).resolve_left (Ne.symm heq))
        ⟨D', List.mem_cons_of_mem _ hm, hf⟩

private def emitBotNeg {n K : Nat} (cnf : CNF n) (raw : List RawGate)
    (hn : 0 < n) (hLenK : raw.length = K) (hPos : 1 ≤ raw.length)
    (hRaw0 : raw[0]? = some ((0, true), (0, false)))
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef (Nat.add_pos_left hn K))))) :
    DAGResStepOut b 3 [(⟨⟨n, by omega⟩, true⟩ : Lit (n + K)).neg] :=
  let hN : 0 < n + K := Nat.add_pos_left hn K
  let erDefs := raw.map (rawGateToERDef hN)
  let x0 : Lit (n + K) := ⟨⟨0, hN⟩, true⟩
  let z0Neg : Lit (n + K) := (⟨⟨n, by omega⟩, true⟩ : Lit (n + K)).neg
  have hget0 : erDefs[0]? = some (rawGateToERDef hN ((0, true), (0, false))) := by
    dsimp only [erDefs]; rw [List.getElem?_map, hRaw0]; rfl
  have hmem0 : ∀ c ∈ tseitinAndClauses ⟨n, by omega⟩
      (rawGateToERDef hN ((0, true), (0, false))), c ∈ erExtendedCNF cnf erDefs := by
    intro c hc
    refine List.mem_append_right _ ?_
    have hc0 : c ∈ tseitinAndClauses ⟨n + (0 + 0), by omega⟩
        (rawGateToERDef hN ((0, true), (0, false))) := by
      simpa only [Nat.add_zero] using hc
    exact tseitin_sub_erAllExtClauses 0 0 erDefs (rawGateToERDef hN ((0, true), (0, false)))
      (by dsimp only [erDefs]; rw [List.length_map, hLenK]; omega) hget0 c hc0
  have hd1 : (rawGateToERDef hN ((0, true), (0, false))).lit1 = x0 :=
    rawWireToLit_eq_of_lt hN (0, true) hN
  have hd2 : (rawGateToERDef hN ((0, true), (0, false))).lit2 = x0.neg :=
    rawWireToLit_eq_of_lt hN (0, false) hN
  have hAx1 : [z0Neg, x0] ∈ erExtendedCNF cnf erDefs := by
    have hm := hmem0 _ List.mem_cons_self
    rwa [hd1] at hm
  have hAx2 : [z0Neg, x0.neg] ∈ erExtendedCNF cnf erDefs := by
    have hm := hmem0 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rwa [hd2] at hm
  dagStepWeakenBound
    (dagStepSeq (dagPushAx b [z0Neg, x0] hAx1) fun b1 _ i1 h1 =>
      dagStepSeq (dagPushAx b1 [z0Neg, x0.neg] hAx2) fun b2 hm2 i2 h2 =>
        dagBinRes2 b2 z0Neg x0 i1 i2 (hm2 _ _ h1) h2)
    (by decide)

private def replayEFStep {n m K : Nat} (cnf : CNF n) (extDefs : List (FregeFormula (n + m)))
    (vMap : Nat → RawWire) (raw : List RawGate)
    (hn : 0 < n) (hLenK : raw.length = K) (hPos : 1 ≤ raw.length)
    (hvMap : ∀ u < n + m, (vMap u).1 < n + raw.length)
    (hBaseMap : ∀ u < n, vMap u = (u, true))
    (hExtWires : ∀ j < extDefs.length,
      evalWire n vMap raw (extDefs.getD j .falsum) = some (vMap (n + j)))
    (prev : List (FregeFormula (n + m))) (s : EFStep n m)
    (hs : s.isValid (cnf.map clauseToFrege) extDefs prev = true)
    {wOut : RawWire} (hevOut : evalWire n vMap raw (s.formula extDefs prev) = some wOut)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef (Nat.add_pos_left hn K)))))
    (iBotNeg : Nat) (hBotNeg : b.HasClause iBotNeg [(⟨⟨n, by omega⟩, true⟩ : Lit (n + K)).neg])
    (idxMap : Nat → Nat)
    (hMap : ∀ i < prev.length, ∃ wi,
      evalWire n vMap raw (prev.getD i .falsum) = some wi ∧
      b.HasClause (idxMap i) [rawWireToLit (Nat.add_pos_left hn K) wi]) :
    DAGResStepOut b (10 * cnfSize cnf + 25)
      [rawWireToLit (Nat.add_pos_left hn K) wOut] :=
  let hN : 0 < n + K := Nat.add_pos_left hn K
  match s with
  | .hyp φ =>
      have hmem : φ ∈ cnf.map clauseToFrege := of_decide_eq_true hs
      let ⟨D, hDm, hDeq⟩ := findHypClause cnf φ hmem
      have hevBase : evalWire n (fun u => (u, true)) raw (clauseToFrege D) = some wOut := by
        have h1 : evalWire n vMap raw (liftFormula m (clauseToFrege D)) = some wOut := by
          rw [hDeq]; exact hevOut
        rwa [evalWire_liftFormula raw hBaseMap (clauseToFrege D)] at h1
      have hAxMem : liftClause K D ∈
          erExtendedCNF cnf (raw.map (rawGateToERDef hN)) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨D, hDm, rfl⟩)
      have hDLen : D.length ≤ cnfSize cnf := by
        clear * - hDm
        induction cnf with
        | nil => cases hDm
        | cons c cs ih =>
            dsimp only [cnfSize]
            rcases List.mem_cons.mp hDm with rfl | hr
            · omega
            · have := ih hr; omega
      dagStepWeakenBound
        (dagStepSeq (dagPushAx b (liftClause K D) hAxMem) fun b1 hm1 iAx hAx =>
          emitClauseWire hn hLenK hPos D [] hevBase b1 iBotNeg iAx
            (hm1 _ _ hBotNeg) (by simpa only [List.append_nil] using hAx))
        (by omega)
  | .extFwd j =>
      have hj : j < m ∧ j < extDefs.length := by
        simpa only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hs
      have hevImp : evalWire n vMap raw
          ((FregeFormula.var ⟨n + j, Nat.add_lt_add_left hj.1 n⟩).imp
            (extDefs.getD j .falsum)) = some wOut := by
        dsimp only [EFStep.formula] at hevOut
        rwa [dite_pos_eq hj.1] at hevOut
      have hImp : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
          (rawWireToLit hN wOut) (rawWireToLit hN (vMap (n + j))) (rawWireToLit hN (vMap (n + j))) := by
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevImp
        subst hLenK
        obtain ⟨w1, w2, hw1, hw2, hg⟩ := h
        dsimp only [evalWire] at hw1
        injection hw1 with hw1'
        rw [hExtWires j hj.2] at hw2
        injection hw2 with hw2'
        rwa [← hw1', ← hw2'] at hg
      dagStepWeakenBound (emitImpSelf b hImp) (by omega)
  | .extBwd j =>
      have hj : j < m ∧ j < extDefs.length := by
        simpa only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hs
      have hevImp : evalWire n vMap raw
          ((extDefs.getD j .falsum).imp (.var ⟨n + j, Nat.add_lt_add_left hj.1 n⟩)) = some wOut := by
        dsimp only [EFStep.formula] at hevOut
        rwa [dite_pos_eq hj.1] at hevOut
      have hImp : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
          (rawWireToLit hN wOut) (rawWireToLit hN (vMap (n + j))) (rawWireToLit hN (vMap (n + j))) := by
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevImp
        subst hLenK
        obtain ⟨w1, w2, hw1, hw2, hg⟩ := h
        rw [hExtWires j hj.2] at hw1
        injection hw1 with hw1'
        dsimp only [evalWire] at hw2
        injection hw2 with hw2'
        rwa [← hw1', ← hw2'] at hg
      dagStepWeakenBound (emitImpSelf b hImp) (by omega)
  | .axK α β =>
      have hTop : ∃ wA wMid,
          evalWire n vMap raw α = some wA ∧
          evalWire n vMap raw (β.imp α) = some wMid ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wOut) (rawWireToLit hN wA) (rawWireToLit hN wMid) := by
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevOut
        subst hLenK; exact h
      let wA := (evalWire n vMap raw α).getD (0, false)
      let wMid := (evalWire n vMap raw (β.imp α)).getD (0, false)
      have hevA : evalWire n vMap raw α = some wA := by
        obtain ⟨x, _, hx, _⟩ := hTop; dsimp only [wA]; rw [hx]; rfl
      have hevMid : evalWire n vMap raw (β.imp α) = some wMid := by
        obtain ⟨_, y, _, hy, _⟩ := hTop; dsimp only [wMid]; rw [hy]; rfl
      have hgTop : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
          (rawWireToLit hN wOut) (rawWireToLit hN wA) (rawWireToLit hN wMid) := by
        obtain ⟨x, y, hx, hy, hg⟩ := hTop
        rw [hevA] at hx; injection hx with hx'
        rw [hevMid] at hy; injection hy with hy'
        subst hx' hy'; exact hg
      have hMid : ∃ wB,
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wMid) (rawWireToLit hN wB) (rawWireToLit hN wA) := by
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevMid
        subst hLenK
        obtain ⟨wB, wA', _, hwA', hg⟩ := h
        rw [hevA] at hwA'; injection hwA' with heq; subst heq
        exact ⟨wB, hg⟩
      let wB := (evalWire n vMap raw β).getD (0, false)
      have hgMid : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
          (rawWireToLit hN wMid) (rawWireToLit hN wB) (rawWireToLit hN wA) := by
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevMid
        subst hLenK
        obtain ⟨x, y, hx, hy, hg⟩ := h
        dsimp only [wB]; rw [hx]; rw [Option.getD_some]
        rw [hevA] at hy; injection hy with hy'; subst hy'; exact hg
      dagStepWeakenBound (emitImpAxK b hgMid hgTop) (by omega)
  | .axDN α =>
      let wA := (evalWire n vMap raw α).getD (0, false)
      let wN := (evalWire n vMap raw α.neg).getD (0, false)
      let wNN := (evalWire n vMap raw α.neg.neg).getD (0, false)
      have hAll : evalWire n vMap raw α.neg.neg = some wNN ∧
          evalWire n vMap raw α.neg = some wN ∧
          evalWire n vMap raw α = some wA ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wOut) (rawWireToLit hN wNN) (rawWireToLit hN wA) ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wNN) (rawWireToLit hN wN) ⟨⟨n, by omega⟩, true⟩ ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wN) (rawWireToLit hN wA) ⟨⟨n, by omega⟩, true⟩ := by
        have h1 := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevOut
        subst hLenK
        obtain ⟨xNN, xA, hxNN, hxA, hgTop⟩ := h1
        have h2 := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxNN
        obtain ⟨xN, xF1, hxN, hxF1, hgNN⟩ := h2
        have h3 := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxN
        obtain ⟨xA2, xF2, hxA2, hxF2, hgN⟩ := h3
        dsimp only [evalWire] at hxF1 hxF2
        injection hxF1 with hF1; injection hxF2 with hF2
        rw [hxA] at hxA2; injection hxA2 with hAeq; subst hAeq
        dsimp only [wA, wN, wNN]
        rw [hxNN, hxN, hxA, Option.getD_some, Option.getD_some, Option.getD_some]
        rw [← hF1, rawWireToLit_eq_of_lt hN (n, true) (by omega)] at hgNN
        rw [← hF2, rawWireToLit_eq_of_lt hN (n, true) (by omega)] at hgN
        exact ⟨rfl, rfl, rfl, hgTop, hgNN, hgN⟩
      dagStepWeakenBound (emitImpAxDN b hAll.2.2.2.2.2 hAll.2.2.2.2.1 hAll.2.2.2.1 iBotNeg hBotNeg)
        (by omega)
  | .axS α β γ =>
      let wA := (evalWire n vMap raw α).getD (0, false)
      let wB := (evalWire n vMap raw β).getD (0, false)
      let wC := (evalWire n vMap raw γ).getD (0, false)
      let wBC := (evalWire n vMap raw (β.imp γ)).getD (0, false)
      let wABC := (evalWire n vMap raw (α.imp (β.imp γ))).getD (0, false)
      let wAB := (evalWire n vMap raw (α.imp β)).getD (0, false)
      let wAC := (evalWire n vMap raw (α.imp γ)).getD (0, false)
      let wR := (evalWire n vMap raw ((α.imp β).imp (α.imp γ))).getD (0, false)
      have hS : ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wBC) (rawWireToLit hN wB) (rawWireToLit hN wC) ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wABC) (rawWireToLit hN wA) (rawWireToLit hN wBC) ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wAB) (rawWireToLit hN wA) (rawWireToLit hN wB) ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wAC) (rawWireToLit hN wA) (rawWireToLit hN wC) ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wR) (rawWireToLit hN wAB) (rawWireToLit hN wAC) ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wOut) (rawWireToLit hN wABC) (rawWireToLit hN wR) := by
        have hTop := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevOut
        subst hLenK
        obtain ⟨xABC, xR, hxABC, hxR, hgTop⟩ := hTop
        obtain ⟨xA1, xBC, hxA1, hxBC, hgABC⟩ :=
          evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxABC
        obtain ⟨xB1, xC1, hxB1, hxC1, hgBC⟩ :=
          evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxBC
        obtain ⟨xAB, xAC, hxAB, hxAC, hgR⟩ :=
          evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxR
        obtain ⟨xA2, xB2, hxA2, hxB2, hgAB⟩ :=
          evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxAB
        obtain ⟨xA3, xC3, hxA3, hxC3, hgAC⟩ :=
          evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hxAC
        rw [hxA1] at hxA2 hxA3; injection hxA2 with eA2; injection hxA3 with eA3
        rw [hxB1] at hxB2; injection hxB2 with eB2
        rw [hxC1] at hxC3; injection hxC3 with eC3
        subst eA2 eA3 eB2 eC3
        dsimp only [wA, wB, wC, wBC, wABC, wAB, wAC, wR]
        rw [hxA1, hxB1, hxC1, hxBC, hxABC, hxAB, hxAC, hxR]
        exact ⟨hgBC, hgABC, hgAB, hgAC, hgR, hgTop⟩
      dagStepWeakenBound
        (emitImpAxS b hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2)
        (by omega)
  | .mp i j =>
      have hmp : i < prev.length ∧ j < prev.length ∧
          ∃ α β, prev.getD j .falsum = .imp α β ∧ prev.getD i .falsum = α ∧
            (EFStep.mp i j).formula extDefs prev = β := by
        dsimp only [EFStep.isValid, EFStep.formula] at hs ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        obtain ⟨⟨hi, hj⟩, hm⟩ := hs
        cases hgj : prev.getD j .falsum with
        | var _ => rw [hgj] at hm; cases hm
        | falsum => rw [hgj] at hm; cases hm
        | imp α β =>
            rw [hgj] at hm
            exact ⟨hi, hj, α, β, rfl, of_decide_eq_true hm, rfl⟩
      let wI := (evalWire n vMap raw (prev.getD i .falsum)).getD (0, false)
      let wJ := (evalWire n vMap raw (prev.getD j .falsum)).getD (0, false)
      have hSpec : b.HasClause (idxMap i) [rawWireToLit hN wI] ∧
          b.HasClause (idxMap j) [rawWireToLit hN wJ] ∧
          ImpGateIn (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))
            (rawWireToLit hN wJ) (rawWireToLit hN wI) (rawWireToLit hN wOut) := by
        obtain ⟨hi, hj, α, β, hgj, hgi, hf⟩ := hmp
        obtain ⟨wi, hevi, hcli⟩ := hMap i hi
        obtain ⟨wj, hevj, hclj⟩ := hMap j hj
        dsimp only [wI, wJ]
        rw [hevi, hevj, Option.getD_some, Option.getD_some]
        rw [hgj] at hevj
        rw [hgi] at hevi
        rw [hf] at hevOut
        have h := evalWire_imp_ImpGateIn (cnf := cnf) (by omega) hPos hvMap hevj
        subst hLenK
        obtain ⟨x1, x2, hx1, hx2, hg⟩ := h
        rw [hevi] at hx1; injection hx1 with ex1
        rw [hevOut] at hx2; injection hx2 with ex2
        subst ex1 ex2
        exact ⟨hcli, hclj, hg⟩
      dagStepWeakenBound
        (emitImpMP b hSpec.2.2 (idxMap i) (idxMap j) hSpec.1 hSpec.2.1)
        (by omega)

private structure EFReplayLoopOut {n m K : Nat} (cnf : CNF n)
    (extDefs : List (FregeFormula (n + m)))
    (vMap : Nat → RawWire) (raw : List RawGate) (hn : 0 < n)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef (Nat.add_pos_left hn K)))))
    (prev : List (FregeFormula (n + m))) (ss : List (EFStep n m)) where
  out : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef (Nat.add_pos_left hn K))))
  up : out.steps.length ≤ b.steps.length + ss.length * (10 * cnfSize cnf + 25)
  mono : ∀ i X, b.HasClause i X → out.HasClause i X
  idxMap : Nat → Nat
  hasAll : ∀ i < (efRun extDefs prev ss).length, ∃ wi,
    evalWire n vMap raw ((efRun extDefs prev ss).getD i .falsum) = some wi ∧
    out.HasClause (idxMap i) [rawWireToLit (Nat.add_pos_left hn K) wi]

private def replayEFStepsLoop {n m K : Nat} (cnf : CNF n) (extDefs : List (FregeFormula (n + m)))
    (vMap : Nat → RawWire) (raw : List RawGate)
    (hn : 0 < n) (hLenK : raw.length = K) (hPos : 1 ≤ raw.length)
    (hvMap : ∀ u < n + m, (vMap u).1 < n + raw.length)
    (hBaseMap : ∀ u < n, vMap u = (u, true))
    (hExtWires : ∀ j < extDefs.length,
      evalWire n vMap raw (extDefs.getD j .falsum) = some (vMap (n + j)))
    (ss : List (EFStep n m)) :
    (prev : List (FregeFormula (n + m))) →
    efStepsValid (cnf.map clauseToFrege) extDefs prev ss = true →
    (∀ φ ∈ efRun extDefs prev ss, ∃ w, evalWire n vMap raw φ = some w) →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef (Nat.add_pos_left hn K))))) →
    (iBotNeg : Nat) → b.HasClause iBotNeg [(⟨⟨n, by omega⟩, true⟩ : Lit (n + K)).neg] →
    (idxMap : Nat → Nat) →
    (∀ i < prev.length, ∃ wi,
      evalWire n vMap raw (prev.getD i .falsum) = some wi ∧
      b.HasClause (idxMap i) [rawWireToLit (Nat.add_pos_left hn K) wi]) →
    EFReplayLoopOut cnf extDefs vMap raw hn b prev ss :=
  match ss with
  | [] => fun _ _ _ b _ _ idxMap hMap =>
      ⟨b, by simp, fun _ _ hx => hx, idxMap, hMap⟩
  | s :: rest => fun prev hv hallW b iBotNeg hBotNeg idxMap hMap =>
      have hv' := Bool.and_eq_true_iff.mp hv
      let nextPrev := prev ++ [s.formula extDefs prev]
      have hformMem : s.formula extDefs prev ∈ efRun extDefs prev (s :: rest) := by
        dsimp only [efRun]
        have hsub : ∀ (xs : List (EFStep n m)) (pr : List (FregeFormula (n + m)))
            {x : FregeFormula (n + m)}, x ∈ pr → x ∈ efRun extDefs pr xs := by
          intro xs
          induction xs with
          | nil => intro pr _ hx; exact hx
          | cons t ts ih =>
              intro pr _ hx
              exact ih (pr ++ [t.formula extDefs pr]) (List.mem_append_left _ hx)
        exact hsub rest nextPrev (List.mem_append_right _ List.mem_cons_self)
      let wOut := (evalWire n vMap raw (s.formula extDefs prev)).getD (0, false)
      have hevOut : evalWire n vMap raw (s.formula extDefs prev) = some wOut := by
        obtain ⟨w, hw⟩ := hallW _ hformMem
        dsimp only [wOut]; rw [hw]; rfl
      let st1 := replayEFStep cnf extDefs vMap raw hn hLenK hPos hvMap hBaseMap hExtWires
        prev s hv'.1 hevOut b iBotNeg hBotNeg idxMap hMap
      let idxMap1 : Nat → Nat := fun i => if i = prev.length then st1.idx else idxMap i
      have hMap1 : ∀ i < nextPrev.length, ∃ wi,
          evalWire n vMap raw (nextPrev.getD i .falsum) = some wi ∧
          st1.out.HasClause (idxMap1 i) [rawWireToLit (Nat.add_pos_left hn K) wi] := by
        intro i hi
        dsimp only [nextPrev, idxMap1] at hi ⊢
        rw [List.length_append, List.length_singleton] at hi
        refine if hlt : i < prev.length then ?_ else ?_
        · rw [ite_neg_eq (Nat.ne_of_lt hlt)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
          obtain ⟨wi, hevi, hcli⟩ := hMap i hlt
          exact ⟨wi, hevi, st1.mono _ _ hcli⟩
        · have heq : i = prev.length := by omega
          subst heq
          rw [ite_pos_eq rfl]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact ⟨wOut, hevOut, st1.hasC⟩
      let sub := replayEFStepsLoop cnf extDefs vMap raw hn hLenK hPos hvMap hBaseMap hExtWires
        rest nextPrev hv'.2 hallW st1.out iBotNeg (st1.mono _ _ hBotNeg) idxMap1 hMap1
      { out := sub.out
        up := add_succ_mul_le b.steps.length st1.out.steps.length sub.out.steps.length
          rest.length _ st1.up sub.up
        mono := fun i X hi => sub.mono i X (st1.mono i X hi)
        idxMap := sub.idxMap
        hasAll := sub.hasAll }
termination_by structural ss

private theorem efSteps_length_le_symbolSize {n : Nat} {cnf : CNF n} (π : EFProof cnf) :
    π.steps.length ≤ π.symbolSize := by
  have h1 : ∀ (fs : List (FregeFormula (n + π.extCount))),
      fs.length ≤ fregeListFormSize fs := by
    intro fs
    induction fs with
    | nil => simp [fregeListFormSize]
    | cons φ rest ih =>
        dsimp only [fregeListFormSize]
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [fregeListFormSize_foldl_add]
        have hp := FregeFormula.formSize_pos φ
        omega
  have hrun := h1 (efRun π.extDefs [] π.steps)
  rw [efRun_length, List.length_nil, Nat.zero_add] at hrun
  dsimp only [EFProof.symbolSize, EFDeriv.symbolSize]
  omega

private def efToERWithBounds {n : Nat} {cnf : CNF n} (π : EFProof cnf) :
    { π' : ERProof cnf //
      π'.size ≤ 30 * (π.symbolSize + cnfSize cnf + n + 2) ^ 2 } :=
  match n, cnf, π with
  | 0, [], π0 =>
      False.elim (Bool.noConfusion (ef_sound_choiceFree π0 (fun v => v.elim0)))
  | 0, d :: ds, π0 =>
      have hd : d = [] := by
        cases d with
        | nil => rfl
        | cons l _ => exact l.var.elim0
      have hmem : ([] : Clause 0) ∈ d :: ds := hd ▸ List.mem_cons_self
      let dProof : DAGResProof (d :: ds) :=
        { steps := [.axiomClause []]
          valid := by
            dsimp only [dagStepsValid, DAGResStep.isValid]
            rw [decide_eq_true hmem]
            rfl
          nonempty := List.cons_ne_nil _ _
          last_nil := rfl }
      ⟨dagResToER dProof, by
        rw [dagResToER_size]
        dsimp only [dProof, DAGResProof.size, List.length_singleton]
        let Z := π0.symbolSize + cnfSize (d :: ds) + 0 + 2
        have hZ : 1 ≤ Z := by dsimp only [Z]; omega
        have hZZ : 1 ≤ Z ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hZ hZ
        calc 1 ≤ 1 * Z ^ 2 := by rw [Nat.one_mul]; exact hZZ
          _ ≤ 30 * Z ^ 2 := Nat.mul_le_mul_right _ (by decide)⟩
  | n0 + 1, cnf, π =>
      let n := n0 + 1
      have hn : 0 < n := Nat.succ_pos n0
      let raw0 : List RawGate := [((0, true), (0, false))]
      let vMap0 : Nat → RawWire := fun u => if u < n then (u, true) else (n, true)
      have hPos0 : 1 ≤ raw0.length := Nat.le_refl 1
      have hVal0 : rawListValid n 0 raw0 = true := by
        simp [raw0, rawListValid, rawGateValid, hn]
      have hv0 : ∀ u < n + π.extCount, (vMap0 u).1 < n + raw0.length := fun u _ => by
        dsimp only [vMap0, raw0]
        refine if hu : u < n then ?_ else ?_
        · rw [ite_pos_eq hu]; dsimp only [n, raw0, List.length_singleton]; omega
        · rw [ite_neg_eq hu]; dsimp only [n, raw0, List.length_singleton]; omega
      let pass1a := compileExtDefsRaw 0 vMap0 raw0 π.extDefs
      have hSpec1a := compileExtDefsRaw_spec 0 vMap0 raw0 π.extDefs hPos0 hVal0 hv0 π.extValid
      let vMap := pass1a.1
      let lines := efRun π.extDefs [] π.steps
      let rawF := compileLinesRaw n vMap pass1a.2 lines
      have hSpec1b := compileLinesRaw_spec n vMap pass1a.2 lines
        hSpec1a.2.1 hSpec1a.2.2.1 hSpec1a.2.2.2.1
      let K := rawF.length
      have hN : 0 < n + K := Nat.add_pos_left hn K
      let erDefs := rawF.map (rawGateToERDef hN)
      have hExtLen : erDefs.length = K := List.length_map _
      have hExtVal : erExtDefsValid n K 0 erDefs = true :=
        rawListValid_to_erExtDefsValid hN 0 rawF (by omega) hSpec1b.2.2.1
      have hvMapF : ∀ u < n + π.extCount, (vMap u).1 < n + rawF.length := fun u hu => by
        obtain ⟨sfx, hsfx, _⟩ := hSpec1b.1
        have h1 := hSpec1a.2.2.2.1 u hu
        dsimp only [rawF, vMap, pass1a] at hsfx h1 ⊢
        rw [hsfx, List.length_append]; omega
      have hBaseMap : ∀ u < n, vMap u = (u, true) := fun u hu => by
        have h1 := hSpec1a.2.2.2.2.1 u (by omega)
        dsimp only [vMap, vMap0] at h1 ⊢
        rw [h1, ite_pos_eq hu]
      have hExtWires : ∀ j < π.extDefs.length,
          evalWire n vMap rawF (π.extDefs.getD j .falsum) = some (vMap (n + j)) := fun j hj => by
        obtain ⟨sfx, hsfx, _⟩ := hSpec1b.1
        have h1 := hSpec1a.2.2.2.2.2 j hj
        have hidx : (n0 + 1) + 0 + j = n + j := rfl
        dsimp only [rawF, vMap, n] at hsfx h1 ⊢
        rw [hidx] at h1
        rw [hsfx]
        exact evalWire_append sfx h1
      have hRaw0 : rawF[0]? = some ((0, true), (0, false)) := by
        obtain ⟨s1, hs1, _⟩ := hSpec1a.1
        obtain ⟨s2, hs2, _⟩ := hSpec1b.1
        dsimp only [rawF]
        rw [hs2, hs1, List.append_assoc]
        rfl
      let b0 := DAGResBuilder.empty (erExtendedCNF cnf erDefs)
      let botStep := emitBotNeg cnf rawF hn rfl hSpec1b.2.1 hRaw0 b0
      let rep := replayEFStepsLoop cnf π.extDefs vMap rawF hn rfl hSpec1b.2.1 hvMapF hBaseMap
        hExtWires π.steps [] π.valid hSpec1b.2.2.2 botStep.out botStep.idx botStep.hasC
        (fun _ => 0) (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hStepsPos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hLastLt : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
        rw [efRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hStepsPos Nat.one_pos
      let iLast := rep.idxMap (π.steps.length - 1)
      have hPosK : 1 ≤ K := hSpec1b.2.1
      let lBot : Lit (n + K) := ⟨⟨n, by omega⟩, true⟩
      have hHasBot : rep.out.HasClause iLast [lBot] := by
        obtain ⟨wL, hevL, hclL⟩ := rep.hasAll (π.steps.length - 1) hLastLt
        rw [π.last_eq] at hevL
        dsimp only [liftFormula, evalWire] at hevL
        injection hevL with hwL
        rw [← hwL, rawWireToLit_eq_of_lt hN (n, true) (by omega)] at hclL
        exact hclL
      let finStep := dagPushResLit rep.out lBot iLast botStep.idx [lBot] [lBot.neg] []
        hHasBot (rep.mono _ _ botStep.hasC)
        List.mem_cons_self List.mem_cons_self
        (fun x hx => Or.inl (List.mem_singleton.mp hx))
        (fun x hx => Or.inl (List.mem_singleton.mp hx))
      have hFinNe : finStep.out.steps ≠ [] := fun h => by
        have hlt := finStep.lt; rw [h] at hlt; exact Nat.not_lt_zero _ hlt
      let π' : ERProof cnf :=
        { extCount := K
          extDefs := erDefs
          extLen := hExtLen
          extValid := hExtVal
          resProof :=
            { steps := finStep.out.steps
              valid := finStep.out.valid
              nonempty := hFinNe
              last_nil := finStep.lastEq hFinNe } }
      ⟨π', by
        let Z := π.symbolSize + cnfSize cnf + n + 2
        have hZ : 1 ≤ Z := by dsimp only [Z]; omega
        have hZZ : 1 ≤ Z * Z := Nat.mul_le_mul hZ hZ
        have hK_le : K ≤ 1 + π.symbolSize := by
          obtain ⟨s1, hs1, hl1⟩ := hSpec1a.1
          obtain ⟨s2, hs2, hl2⟩ := hSpec1b.1
          dsimp only [pass1a, lines] at hs1 hs2 hl1 hl2
          dsimp only [K, rawF, lines, EFProof.symbolSize, EFDeriv.symbolSize]
          rw [hs2, hs1, List.length_append, List.length_append]
          dsimp only [raw0, List.length_singleton]
          omega
        have hBotUp : botStep.out.steps.length ≤ 3 := by
          have h := botStep.up
          simpa only [b0, DAGResBuilder.empty, List.length_nil, Nat.zero_add] using h
        have hRepUp := rep.up
        have hFinUp := finStep.up
        have hSl : π.steps.length ≤ Z := by
          have hs := efSteps_length_le_symbolSize π
          dsimp only [Z]; omega
        have hFactor : 10 * cnfSize cnf + 25 ≤ 25 * Z := by dsimp only [Z]; omega
        have hMul : π.steps.length * (10 * cnfSize cnf + 25) ≤ 25 * (Z * Z) := by
          calc π.steps.length * (10 * cnfSize cnf + 25)
              ≤ Z * (25 * Z) := Nat.mul_le_mul hSl hFactor
            _ = 25 * (Z * Z) := by rw [Nat.mul_left_comm]
        have hKZ : K ≤ Z := by dsimp only [Z]; omega
        have hKZ2 : K ≤ Z * Z := by
          calc K ≤ Z := hKZ
            _ = Z * 1 := (Nat.mul_one Z).symm
            _ ≤ Z * Z := Nat.mul_le_mul_left Z hZ
        dsimp only [π', ERProof.size, DAGResProof.size]
        rw [Nat.pow_two]
        dsimp only [Z, n] at hRepUp hFinUp hMul hKZ2 ⊢
        omega⟩

/-- **Hash-Consed Tseitin `EF → ER` Compiler (`efToER`, `[propext, Quot.sound]`):**
compiles any Extended Frege refutation `EFProof cnf` constructively into an Extended Resolution
refutation `ERProof cnf` of size `O((symbolSize + cnfSize + n)^2)`. -/
def efToER {n : Nat} {cnf : CNF n} (π : EFProof cnf) : ERProof cnf :=
  (efToERWithBounds π).1

/-- **Polynomial Simulation `ER` `p`-Simulates `EF` (`er_p_simulates_ef`):**
Tseitin Extended Resolution `p`-simulates symbol-measured Extended Frege (`≤ 30 * Z^2`). -/
theorem er_p_simulates_ef : PSimulates erSystem efSymbolSystem :=
  ⟨30, 2, fun π => ⟨efToER π, (efToERWithBounds π).2⟩⟩

/-- **Polynomial-Size Equivalence `ER ≡_p EF` (`er_p_equiv_ef`, `[propext, Quot.sound]`):**
Tseitin Extended Resolution and Extended Frege mutually `p`-simulate one another. -/
theorem er_p_equiv_ef :
    PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem :=
  ⟨ef_p_simulates_er, er_p_simulates_ef⟩

end PNP.ExtendedResAndPR
