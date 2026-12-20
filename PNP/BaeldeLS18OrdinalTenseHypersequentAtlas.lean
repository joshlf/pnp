/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BaeldeLS18TenseOrdinalSyntaxCore
import PNP.BaeldeLS18HypersequentRulesAndSoundnessCore
import PNP.BaeldeLS18HilbertDerivationsCore
import PNP.BaeldeLS18CompletenessAndCoNPCore
import PNP.BaeldeLS18OrdinalBoundsCore

/-!
# Ordinal Tense Logic Hypersequent Atlas (`HK_t L_l.3` & Section 4)

Capstone formalization and worked examples for David Baelde, Anthony Lick, and Sylvain Schmitz,
*"A Hypersequent Calculus with Clusters for Tense Logic over Ordinals"*,
*FSTTCS 2018*, LIPIcs Vol. 122, pp. 15:1-15:19 (`doi:10.4230/LIPIcs.FSTTCS.2018.15`).

This module closes out the formalization built across the five sealed core modules:
`BaeldeLS18TenseOrdinalSyntaxCore`, `BaeldeLS18HypersequentRulesAndSoundnessCore`,
`BaeldeLS18HilbertDerivationsCore`, `BaeldeLS18CompletenessAndCoNPCore`, and
`BaeldeLS18OrdinalBoundsCore`.

## Contents

1. **Appendix A Hilbert System Bridge (`Section 3`):**
   - Inductive `HilbertDerivable` system (`K_t L_l.3`) with classical tautologies, modus ponens,
     `G`/`H`-necessitation, and all 7 temporal/ordinal schemas (`Kr`, `Kl`, `tr`, `tl`, `.3r`,
     `.3l`, `Ll`).
   - Validity and hypersequent derivability of all 7 schemas (`appendixA_all_valid_and_derivable`),
     soundness (`hilbert_sound`), cut-free translation (`hilbert_to_hypersequent`), and
     `FormulaValid phi <-> Derivable none [Cell.seq (Sequent.mk [] [phi] [])]`.
2. **Paper Worked Examples and Separations (`Section 4`):**
   - `Ex. 2.1` (`phi0` over `WellOrderFrame` vs `Int`; `phi1` over `Ord2Frame (2, 0)` vs `< w*2`),
     `Ex. 3.8` explicit 6-step proof, `Ex. 3.9` & `Ex. 4.3` (`S1` invalid on `(2, 0)` yet valid and
     derivable below `w`), `Ex. 4.5` (`G (G bot -> bot)` invalid at `2` vs exact proof and validity
     at `w`), `Fig. 6` (`coNP` refutation branch + provable/failure leaves), and the future-Loeb
     separation at `w` vs every finite ordinal `(0, m)`.
3. **Negative Controls and Unified `BaeldeLS18Atlas` Bundle (`Section 5`):**
   - Non-well-founded `Int` counterexamples, `Ex. 3.3` well-formedness controls, `RelPos`
     irreflexivity vs cluster reflexivity, `(G_R)` annotation guard, `Ex. 4.5` finite-ordinal
     non-derivability, `Fig. 6` refutation-witness rejection, and `baeldeLS18_atlas`.
-/

set_option autoImplicit false

namespace PNP.BaeldeLS18

universe u

/-! ## Section 3: Appendix A (`K_t L_l.3`) Hilbert Bridge -/

/-- Classical truth-functional evaluation treating `bot` and `imp` as Boolean connectives
and modal/variable formulas as propositional atoms via `v`. -/
def propEval (v : TenseFormula -> Prop) : TenseFormula -> Prop
  | .bot => False
  | .imp a b => propEval v a -> propEval v b
  | phi => v phi

/-- A tense formula is a classical propositional tautology instance when it holds under
every Boolean valuation of its non-implication, non-falsum subformulas. -/
def IsPropTaut (phi : TenseFormula) : Prop :=
  forall v : TenseFormula -> Prop, propEval v phi

private theorem propEval_eval_iff {alpha : Type} (M : Model alpha) (w : alpha) (phi : TenseFormula) :
    propEval (fun psi => eval M w psi) phi <-> eval M w phi := by
  induction phi with
  | bot => exact Iff.rfl
  | var _ => exact Iff.rfl
  | imp a b iha ihb =>
    exact Iff.intro (fun h ha => ihb.mp (h (iha.mpr ha))) (fun h ha => ihb.mpr (h (iha.mp ha)))
  | glob _ => exact Iff.rfl
  | hist _ => exact Iff.rfl

/-- Every classical propositional tautology instance is valid over all ordinal Kripke models. -/
theorem propTaut_valid {phi : TenseFormula} (ht : IsPropTaut phi) : FormulaValid phi :=
  fun M w => (propEval_eval_iff M w phi).mp (ht (fun psi => eval M w psi))

/-- Hilbert-style derivability for Appendix A's logic `K_t L_l.3` over ordinal structures. -/
inductive HilbertDerivable : TenseFormula -> Prop where
  | taut {phi : TenseFormula} (ht : IsPropTaut phi) : HilbertDerivable phi
  | kr (p q : TenseFormula) : HilbertDerivable (axKr p q)
  | kl (p q : TenseFormula) : HilbertDerivable (axKl p q)
  | tr (p : TenseFormula) : HilbertDerivable (axTr p)
  | tl (p : TenseFormula) : HilbertDerivable (axTl p)
  | dot3r (p q : TenseFormula) : HilbertDerivable (axDot3r p q)
  | dot3l (p q : TenseFormula) : HilbertDerivable (axDot3l p q)
  | ll (phi : TenseFormula) : HilbertDerivable (axLl phi)
  | mp {p q : TenseFormula} :
      HilbertDerivable (.imp p q) -> HilbertDerivable p -> HilbertDerivable q
  | necG {p : TenseFormula} : HilbertDerivable p -> HilbertDerivable (.glob p)
  | necH {p : TenseFormula} : HilbertDerivable p -> HilbertDerivable (.hist p)

/-- Propositional schema `K`: `p -> (q -> p)`. -/
theorem hilbert_propK (p q : TenseFormula) : HilbertDerivable (.imp p (.imp q p)) :=
  HilbertDerivable.taut (fun _ hp _ => hp)

/-- Propositional schema `S`: `(p -> (q -> r)) -> ((p -> q) -> (p -> r))`. -/
theorem hilbert_propS (p q r : TenseFormula) :
    HilbertDerivable (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) :=
  HilbertDerivable.taut (fun _ h1 h2 hp => h1 hp (h2 hp))

/-- Double-negation elimination schema: `((p -> bot) -> bot) -> p`. -/
theorem hilbert_propDN (p : TenseFormula) : HilbertDerivable (.imp p.neg.neg p) :=
  HilbertDerivable.taut (fun _ h => Classical.byContradiction (fun hn => h hn))

/-- Every Appendix A Hilbert schema (`Kr`, `Kl`, `tr`, `tl`, `.3r`, `.3l`, `Ll`) is both valid
over all well-ordered Kripke frames and cut-free derivable in `HK_t L_l.3`. -/
theorem appendixA_all_valid_and_derivable (p q phi : TenseFormula) :
    (FormulaValid (axKr p q) /\ Derivable none [Cell.seq (Sequent.mk [] [axKr p q] [])]) /\
    (FormulaValid (axKl p q) /\ Derivable none [Cell.seq (Sequent.mk [] [axKl p q] [])]) /\
    (FormulaValid (axTr p) /\ Derivable none [Cell.seq (Sequent.mk [] [axTr p] [])]) /\
    (FormulaValid (axTl p) /\ Derivable none [Cell.seq (Sequent.mk [] [axTl p] [])]) /\
    (FormulaValid (axDot3r p q) /\ Derivable none [Cell.seq (Sequent.mk [] [axDot3r p q] [])]) /\
    (FormulaValid (axDot3l p q) /\ Derivable none [Cell.seq (Sequent.mk [] [axDot3l p q] [])]) /\
    (FormulaValid (axLl phi) /\ Derivable none [Cell.seq (Sequent.mk [] [axLl phi] [])]) :=
  And.intro (And.intro (derivable_formula_valid (hilbert_axKr p q)) (hilbert_axKr p q))
    (And.intro (And.intro (derivable_formula_valid (hilbert_axKl p q)) (hilbert_axKl p q))
      (And.intro (And.intro (derivable_formula_valid (hilbert_axTr p)) (hilbert_axTr p))
        (And.intro (And.intro (derivable_formula_valid (hilbert_axTl p)) (hilbert_axTl p))
          (And.intro (And.intro (derivable_formula_valid (hilbert_axDot3r p q)) (hilbert_axDot3r p q))
            (And.intro (And.intro (derivable_formula_valid (hilbert_axDot3l p q)) (hilbert_axDot3l p q))
              (And.intro (derivable_formula_valid (hilbert_axLl phi)) (hilbert_axLl phi)))))))

/-- Soundness of the Appendix A Hilbert system `K_t L_l.3` over all well-ordered frames. -/
theorem hilbert_sound {phi : TenseFormula} (hd : HilbertDerivable phi) : FormulaValid phi := by
  induction hd with
  | taut ht => exact propTaut_valid ht
  | kr p q => exact derivable_formula_valid (hilbert_axKr p q)
  | kl p q => exact derivable_formula_valid (hilbert_axKl p q)
  | tr p => exact derivable_formula_valid (hilbert_axTr p)
  | tl p => exact derivable_formula_valid (hilbert_axTl p)
  | dot3r p q => exact derivable_formula_valid (hilbert_axDot3r p q)
  | dot3l p q => exact derivable_formula_valid (hilbert_axDot3l p q)
  | ll psi => exact derivable_formula_valid (hilbert_axLl psi)
  | mp _ _ ih1 ih2 => exact fun M w => ih1 M w (ih2 M w)
  | necG _ ih => exact fun M _ v _ => ih M v
  | necH _ ih => exact fun M _ v _ => ih M v

/-- Cut-free hypersequent translation: every Appendix A Hilbert theorem is derivable in `HK_t L_l.3`. -/
theorem hilbert_to_hypersequent {phi : TenseFormula} (hd : HilbertDerivable phi) :
    Derivable none [Cell.seq (Sequent.mk [] [phi] [])] :=
  theorem_3_15_formula_completeness (hilbert_sound hd)

/-- Equivalence between ordinal formula validity and cut-free `HK_t L_l.3` derivability. -/
theorem formulaValid_iff_derivable (phi : TenseFormula) :
    FormulaValid phi <-> Derivable none [Cell.seq (Sequent.mk [] [phi] [])] :=
  Iff.intro theorem_3_15_formula_completeness derivable_formula_valid

/-! ## Section 4: Paper Worked Examples and Ordinal Separations -/

/-- Strict linear order frame without well-foundedness (`K_t 4.3` semantics). -/
structure LinearOrderFrame (alpha : Type u) where
  -- Strict linear order relation `a < b`.
  lt : alpha -> alpha -> Prop
  -- Irreflexivity of `lt`.
  lt_irrefl : forall a, Not (lt a a)
  -- Transitivity of `lt`.
  lt_trans : forall a b c, lt a b -> lt b c -> lt a c
  -- Linear trichotomy of `lt`.
  lt_trich : forall a b, lt a b \/ a = b \/ lt b a

/-- A tense Kripke model over an arbitrary strict linear order. -/
structure LinearModel (alpha : Type u) where
  -- Underlying linear time flow.
  frame : LinearOrderFrame alpha
  -- Propositional variable valuation.
  val : Nat -> alpha -> Prop

/-- Formula satisfaction `M, w |= phi` over a `LinearModel`. -/
def evalLin {alpha : Type u} (M : LinearModel alpha) (w : alpha) : TenseFormula -> Prop
  | .bot => False
  | .var p => M.val p w
  | .imp phi psi => evalLin M w phi -> evalLin M w psi
  | .glob phi => forall v, M.frame.lt w v -> evalLin M v phi
  | .hist phi => forall v, M.frame.lt v w -> evalLin M v phi

/-- Strict linear order frame on `Int` (non-well-founded on the left). -/
def intOrderFrame : LinearOrderFrame Int where
  lt := fun a b => a < b
  lt_irrefl := Int.lt_irrefl
  lt_trans := fun _ _ _ => Int.lt_trans
  lt_trich := Int.lt_trichotomy

/-- Constant-valuation linear Kripke model over `Int`. -/
def intConstModel (b : Prop) : LinearModel Int where
  frame := intOrderFrame
  val := fun _ _ => b

private theorem evalLin_conj {alpha : Type u} (M : LinearModel alpha) (w : alpha)
    (phi psi : TenseFormula) :
    evalLin M w (phi.conj psi) <-> (evalLin M w phi /\ evalLin M w psi) := by
  dsimp only [TenseFormula.conj, TenseFormula.neg]; simp only [evalLin]
  refine Iff.intro (fun h => And.intro (Classical.byContradiction (fun hn => h (fun hp => False.elim (hn hp))))
    (Classical.byContradiction (fun hn => h (fun _ hp => hn hp)))) (fun h hi => hi h.1 h.2)

private theorem evalLin_past {alpha : Type u} (M : LinearModel alpha) (w : alpha) (phi : TenseFormula) :
    evalLin M w phi.past <-> Exists fun v => M.frame.lt v w /\ evalLin M v phi := by
  dsimp only [TenseFormula.past, TenseFormula.neg]; simp only [evalLin]
  exact Iff.intro
    (fun h => Classical.byContradiction (fun hn => h (fun v hvw hp => hn (Exists.intro v (And.intro hvw hp)))))
    (fun h ha => match h with | Exists.intro v hv => ha v hv.1 hv.2)

private def singletonEmbedding {alpha : Type} (s : Sequent) (F : WellOrderFrame alpha) (w : alpha) :
    Embedding [Cell.seq s] F where
  mu := fun _ => segSuccOf F w
  nonempty := fun _ _ => Exists.intro w (F.le_refl w)
  mono_strict := fun i j hij => by
    unfold StrictRelPos strictRelPosBool at hij
    cases i <;> cases j <;> simp [entryAt, flatEntries, flatEntriesAux, Cell.seqs] at hij
  eq_cluster := fun i j hij => by
    unfold SameClusterPos sameClusterPosBool at hij
    cases i <;> cases j <;> simp [entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at hij
  cluster_iff_limit := fun i hi => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    exact Iff.intro
      (fun h => by simp [isClusterAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at h)
      (fun hl => False.elim (not_segIsLimit_of_segIsSucc (Exists.intro w rfl) hl))

private theorem wellFormed_singleton_seq_gen (s : Sequent) (hs : s.ann = []) :
    WellFormed [Cell.seq s] where
  nonempty := fun h => by cases h
  ann_in_rhs := fun i _ hseq _ hm => by
    cases i with
    | zero => cases hseq; rw [hs] at hm; cases hm
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq
  unique_pos := fun i _ _ _ _ hseq _ hm _ => by
    cases i with
    | zero => cases hseq; rw [hs] at hm; cases hm
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq
  nodup_ann := fun i _ hseq => by
    cases i with
    | zero => cases hseq; rw [hs]; trivial
    | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq

private theorem singleton_ann_respecting_nil {alpha : Type} (M : Model alpha) (s : Sequent)
    (hs : s.ann = []) (w : alpha) :
    AnnotationRespecting M [Cell.seq s] (singletonEmbedding s M.frame w) := fun i _ _ _ hseq ha => by
  cases i with
  | zero => cases hseq; rw [hs] at ha; cases ha
  | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq

private theorem mapSeqAt_zero_seq (s : Sequent) (cs : Hypersequent) (f : Sequent -> Sequent) :
    mapSeqAt (.seq s :: cs) 0 f = .seq (f s) :: cs := by
  unfold mapSeqAt; dsimp only; exact ite_eq_left (Nat.lt_succ_self 0)

/-- Example 2.1 formula `phi0 := P p /\ H (p -> P p)` (with `p = var 0`). -/
def ex2_1_phi0 : TenseFormula :=
  .conj (.past (.var 0)) (.hist (.imp (.var 0) (.past (.var 0))))

/-- Example 2.1 (`phi0` over ordinals): `phi0` is unsatisfiable in every well-ordered model. -/
theorem ex2_1_phi0_unsat_wellOrder {alpha : Type} (M : Model alpha) (w : alpha) :
    Not (eval M w ex2_1_phi0) := by
  intro hev
  have hc := (eval_conj M w (.past (.var 0)) (.hist (.imp (.var 0) (.past (.var 0))))).mp hev
  cases (eval_past M w (.var 0)).mp hc.1 with | intro v hv =>
  cases M.frame.wf_min (fun x => M.frame.lt x w /\ eval M x (.var 0)) (Exists.intro v hv) with | intro m hm =>
  have hmp := hc.2 m hm.1.1 hm.1.2
  cases (eval_past M m (.var 0)).mp hmp with | intro y hy =>
  exact hm.2 y hy.1 (And.intro (M.frame.lt_trans y m w hy.1 hm.1.1) hy.2)

/-- Negation of `phi0` is valid on all well-ordered frames and cut-free derivable in `HK_t L_l.3`. -/
theorem ex2_1_phi0_neg_valid_and_derivable :
    FormulaValid ex2_1_phi0.neg /\ Derivable none [Cell.seq (Sequent.mk [] [ex2_1_phi0.neg] [])] :=
  have hv : FormulaValid ex2_1_phi0.neg := fun M w hev => ex2_1_phi0_unsat_wellOrder M w hev
  And.intro hv (theorem_3_15_formula_completeness hv)

/-- Example 2.1 (`phi0` over `Int`): `phi0` is satisfiable at `0 : Int` in `K_t 4.3`. -/
theorem ex2_1_phi0_sat_int : evalLin (intConstModel True) (0 : Int) ex2_1_phi0 := by
  refine (evalLin_conj _ 0 _ _).mpr (And.intro ((evalLin_past _ 0 _).mpr ?_) (fun v _ _ => ?_))
  . exact Exists.intro (-1) (And.intro (show (-1 : Int) < 0 from by decide) trivial)
  . exact (evalLin_past _ v _).mpr (Exists.intro (v - 1) (And.intro (Int.sub_lt_self v (by decide)) trivial))

/-- Example 2.1 formula `phi1 := G (p -> F p) /\ G (~p -> F ~p) /\ F ~p /\ F (p /\ G p)` (`p = var 0`). -/
def ex2_1_phi1 : TenseFormula :=
  let p := TenseFormula.var 0
  .conj (.glob (.imp p p.fut))
    (.conj (.glob (.imp p.neg p.neg.fut)) (.conj p.neg.fut (.fut (.conj p (.glob p)))))

/-- Witness model on `Ord2Frame (2, 0)` where `p` holds iff the world lies in the second `w`-block. -/
def ord2SplitModel : Model (Ord2Below (2, 0)) where
  frame := Ord2Frame (2, 0)
  val := fun _ x => x.1.1 = 1

/-- Example 2.1 (`phi1` at `w * 2`): `phi1` holds at `(0, 0)` in `ord2SplitModel`. -/
theorem ex2_1_phi1_sat_ord2 :
    eval ord2SplitModel (Subtype.mk (0, 0) (Or.inl (by decide))) ex2_1_phi1 := by
  let p := TenseFormula.var 0
  refine (eval_conj _ _ (.glob (.imp p p.fut)) _).mpr
    (And.intro (fun v _ hp => (eval_fut _ v p).mpr ?_)
      ((eval_conj _ _ (.glob (.imp p.neg p.neg.fut)) _).mpr
        (And.intro (fun v _ hnp => (eval_fut _ v p.neg).mpr ?_)
          ((eval_conj _ _ p.neg.fut _).mpr
            (And.intro ((eval_fut _ _ p.neg).mpr ?_) ((eval_fut _ _ (.conj p (.glob p))).mpr ?_))))))
  . have hv1 : v.1.1 = 1 := hp
    refine Exists.intro (Subtype.mk (1, v.1.2 + 1) (Or.inl Nat.one_lt_two)) (And.intro ?_ rfl)
    exact Or.inr (And.intro hv1 (Nat.lt_succ_self v.1.2))
  . have hv0 : v.1.1 = 0 := match v.2 with
      | .inl h => Nat.le_antisymm
          (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h)
            (fun he => hnp (by change v.1.1 = 1; rw [he]))))
          (Nat.zero_le _)
      | .inr h => False.elim (Nat.not_lt_zero _ h.2)
    refine Exists.intro (Subtype.mk (0, v.1.2 + 1) (Or.inl Nat.zero_lt_two))
      (And.intro (Or.inr (And.intro hv0 (Nat.lt_succ_self v.1.2))) ?_)
    intro h; cases h
  . refine Exists.intro (Subtype.mk (0, 1) (Or.inl Nat.zero_lt_two))
      (And.intro (Or.inr (And.intro rfl Nat.zero_lt_one)) ?_)
    intro h; cases h
  . refine Exists.intro (Subtype.mk (1, 0) (Or.inl Nat.one_lt_two))
      (And.intro (Or.inl Nat.zero_lt_one) ((eval_conj _ _ p (.glob p)).mpr (And.intro rfl (fun u hlt => ?_))))
    change u.1.1 = 1
    have hu1 : 1 <= u.1.1 := match hlt with | .inl h => Nat.le_of_lt h | .inr h => Nat.le_of_eq h.1
    have hu2 : u.1.1 < 2 := match u.2 with | .inl h => h | .inr h => False.elim (Nat.not_lt_zero _ h.2)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp hu2) hu1

private theorem ord2_lt_1m_fst_le {x : Ord2} {m : Nat} (h : ord2Lt x (1, m)) : x.1 <= 1 :=
  match h with | .inl h1 => Nat.le_of_lt h1 | .inr h2 => Nat.le_of_eq h2.1

/-- Helper shared by Ex 2.1 and Ex 4.3: an ascending chain of `~p`-worlds bounded above by a
`p /\ G p` world `u0` forces `1 <= (f u0).1`. -/
private theorem below_u0_forces_fst_pos {alpha : Type} {M : Model alpha} {f : alpha -> Ord2}
    (hfM : forall a b, M.frame.lt a b -> ord2Lt (f a) (f b)) {w0 v0 u0 : alpha}
    (hwv : M.frame.lt w0 v0) (hvu : M.frame.lt v0 u0) (hnv0 : Not (M.val 0 v0))
    (huVal : M.val 0 u0) (huGlob : eval M u0 (.glob (.var 0)))
    (hstep : forall v, M.frame.lt w0 v -> Not (M.val 0 v) ->
      Exists fun v' => M.frame.lt v v' /\ Not (M.val 0 v')) :
    Not ((f u0).1 = 0) := by
  intro hu0
  have hchain : forall n : Nat, Exists fun x =>
      M.frame.lt w0 x /\ M.frame.lt x u0 /\ Not (M.val 0 x) /\ (f v0).2 + n <= (f x).2 := by
    intro n; induction n with
    | zero => exact Exists.intro v0 (And.intro hwv (And.intro hvu (And.intro hnv0 (Nat.le_refl _))))
    | succ k ih =>
      cases ih with | intro x hx =>
      cases hstep x hx.1 hx.2.2.1 with | intro x' hx' =>
      have hwx' := M.frame.lt_trans w0 x x' hx.1 hx'.1
      have hx'u : M.frame.lt x' u0 := match M.frame.lt_trich x' u0 with
        | .inl h => h
        | .inr (.inl e) => False.elim (hx'.2 (by rw [e]; exact huVal))
        | .inr (.inr h) => False.elim (hx'.2 (huGlob x' h))
      have hfx0 : (f x).1 = 0 := match hfM x u0 hx.2.1 with
        | .inl h => False.elim (Nat.not_lt_zero _ (by rw [hu0] at h; exact h))
        | .inr h => h.1.trans hu0
      have hfx'0 : (f x').1 = 0 := match hfM x' u0 hx'u with
        | .inl h => False.elim (Nat.not_lt_zero _ (by rw [hu0] at h; exact h))
        | .inr h => h.1.trans hu0
      have hsnd : (f x).2 < (f x').2 := match hfM x x' hx'.1 with
        | .inl h => False.elim (Nat.lt_irrefl _ (by rw [hfx0, hfx'0] at h; exact h))
        | .inr h => h.2
      exact Exists.intro x' (And.intro hwx' (And.intro hx'u (And.intro hx'.2
        (Nat.le_trans (Nat.succ_le_succ hx.2.2.2) (Nat.succ_le_of_lt hsnd)))))
  cases hchain ((f u0).2 + 1) with | intro x hx =>
  have hltSnd : (f x).2 < (f u0).2 := match hfM x u0 hx.2.1 with
    | .inl h => False.elim (Nat.not_lt_zero _ (by rw [hu0] at h; exact h))
    | .inr h => h.2
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left ((f u0).2 + 1) (f v0).2) hx.2.2.2)
    (Nat.lt_trans hltSnd (Nat.lt_succ_self _))

/-- Example 2.1 (`phi1` lower bound): `phi1` is unsatisfiable on every frame of order type `< w * 2`. -/
theorem ex2_1_phi1_unsat_below_w2 {alpha : Type} {M : Model alpha} (m : Nat)
    (hle : FrameLeOrd2 M.frame (1, m)) (w0 : alpha) : Not (eval M w0 ex2_1_phi1) := by
  intro hev
  cases hle with | intro f hf =>
  let p := TenseFormula.var 0
  have h1 := (eval_conj M w0 (.glob (.imp p p.fut)) _).mp hev
  have h2 := (eval_conj M w0 (.glob (.imp p.neg p.neg.fut)) _).mp h1.2
  have h3 := (eval_conj M w0 p.neg.fut (.fut (.conj p (.glob p)))).mp h2.2
  cases (eval_fut M w0 p.neg).mp h3.1 with | intro v0 hv0 =>
  cases (eval_fut M w0 (.conj p (.glob p))).mp h3.2 with | intro u0 hu0 =>
  have hu0c := (eval_conj M u0 p (.glob p)).mp hu0.2
  have hnv0 : Not (M.val 0 v0) := hv0.2
  have huVal : M.val 0 u0 := hu0c.1
  have huGlob : eval M u0 (.glob p) := hu0c.2
  have hvu : M.frame.lt v0 u0 := match M.frame.lt_trich v0 u0 with
    | .inl h => h
    | .inr (.inl e) => False.elim (hnv0 (by rw [e]; exact huVal))
    | .inr (.inr h) => False.elim (hnv0 (huGlob v0 h))
  have hne0 := below_u0_forces_fst_pos hf.2 hv0.1 hvu hnv0 huVal huGlob (fun v hwv hnv =>
    (eval_fut M v p.neg).mp (h2.1 v hwv hnv))
  have huFst : (f u0).1 = 1 := Nat.le_antisymm (ord2_lt_1m_fst_le (hf.1 u0)) (Nat.pos_of_ne_zero hne0)
  have hup : forall n : Nat, Exists fun y =>
      M.frame.le u0 y /\ M.val 0 y /\ (f u0).2 + n <= (f y).2 := by
    intro n; induction n with
    | zero => exact Exists.intro u0 (And.intro (M.frame.le_refl u0) (And.intro huVal (Nat.le_refl _)))
    | succ k ih =>
      cases ih with | intro y hy =>
      have hwy : M.frame.lt w0 y := M.frame.lt_of_lt_of_le hu0.1 hy.1
      cases (eval_fut M y p).mp (h1.1 y hwy hy.2.1) with | intro y' hy' =>
      have hyVal : M.val 0 y' := hy'.2
      have huy' := M.frame.le_trans hy.1 (Or.inl hy'.1)
      have hfy1 : (f y).1 = 1 := by
        have hge : 1 <= (f y).1 := match hy.1 with
          | .inl h => match hf.2 u0 y h with
            | .inl h1 => Nat.le_trans (Nat.le_of_eq huFst.symm) (Nat.le_of_lt h1)
            | .inr h2 => by rw [<- h2.1, huFst]; exact Nat.le_refl 1
          | .inr e => by rw [<- e, huFst]; exact Nat.le_refl 1
        exact Nat.le_antisymm (ord2_lt_1m_fst_le (hf.1 y)) hge
      have hfy'1 : (f y').1 = 1 := by
        have hge : 1 <= (f y').1 := match hf.2 u0 y' (M.frame.lt_of_le_of_lt hy.1 hy'.1) with
          | .inl h1 => Nat.le_trans (Nat.le_of_eq huFst.symm) (Nat.le_of_lt h1)
          | .inr h2 => by rw [<- h2.1, huFst]; exact Nat.le_refl 1
        exact Nat.le_antisymm (ord2_lt_1m_fst_le (hf.1 y')) hge
      have hsnd : (f y).2 < (f y').2 := match hf.2 y y' hy'.1 with
        | .inl h => False.elim (Nat.lt_irrefl _ (by rw [hfy1, hfy'1] at h; exact h))
        | .inr h => h.2
      exact Exists.intro y' (And.intro huy' (And.intro hyVal
        (Nat.le_trans (Nat.succ_le_succ hy.2.2) (Nat.succ_le_of_lt hsnd))))
  cases hup (m + 1) with | intro y hy =>
  have hfy1 : (f y).1 = 1 := by
    have hge : 1 <= (f y).1 := match hy.1 with
      | .inl h => match hf.2 u0 y h with
        | .inl h1 => Nat.le_trans (Nat.le_of_eq huFst.symm) (Nat.le_of_lt h1)
        | .inr h2 => by rw [<- h2.1, huFst]; exact Nat.le_refl 1
      | .inr e => by rw [<- e, huFst]; exact Nat.le_refl 1
    exact Nat.le_antisymm (ord2_lt_1m_fst_le (hf.1 y)) hge
  have hltM : (f y).2 < m := match hf.1 y with
    | .inl h => False.elim (Nat.lt_irrefl _ (by rw [hfy1] at h; exact h))
    | .inr h => h.2
  exact Nat.not_lt_of_le (Nat.le_trans (Nat.le_add_left (m + 1) (f u0).2) hy.2.2)
    (Nat.lt_trans hltM (Nat.lt_succ_self m))

/-- Example 3.8 sequent `S0 := H (p -> P p) |- H (~p)` (`p = var 0`). -/
def ex3_8_S0 : Sequent :=
  Sequent.mk [.hist (.imp (.var 0) (.past (.var 0)))] [.hist (.neg (.var 0))] []

/-- Example 3.8: explicit cut-free `HK_t L_l.3` derivation of `H (p -> P p) |- H (~p)`. -/
theorem ex3_8_derivable : Derivable none [Cell.seq ex3_8_S0] := by
  let p := TenseFormula.var 0
  let phi0 := TenseFormula.imp p p.past
  refine deriv_histR 0 0 p.neg (c := .seq ex3_8_S0) rfl rfl (List.mem_cons_self ..) ?_
  intro pr hpr
  simp only [histRPremises, insertCellAt, List.take_zero, List.drop_zero, List.nil_append,
    List.cons_append, MemL, List.mem_singleton] at hpr
  subst hpr
  have hlen : 0 < len [.seq (Sequent.mk [.hist p.neg] [p.neg] []), .seq ex3_8_S0] := by decide
  refine deriv_histL 0 1 phi0 (by decide) rfl hlen rfl (List.mem_cons_self ..) ?_
  . rw [mapSeqAt_zero_seq]
    refine deriv_negR 0 p rfl (List.mem_cons_self ..) ?_
    rw [mapSeqAt_zero_seq]
    refine deriv_impL 0 p p.past rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_ ?_
    . rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 p rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
    . rw [mapSeqAt_zero_seq]
      refine deriv_negL 0 (.hist p.neg) rfl (List.mem_cons_self ..) ?_
      rw [mapSeqAt_zero_seq]
      exact deriv_ax 0 (.hist p.neg) rfl
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        (List.mem_cons_self ..)

/-- Example 3.8 validity corollary: `[Cell.seq ex3_8_S0]` is valid on all ordinal frames. -/
theorem ex3_8_valid : Valid [Cell.seq ex3_8_S0] :=
  derivable_valid (wellFormed_singleton_seq_gen ex3_8_S0 rfl) ex3_8_derivable

/-- Example 3.9 sequent `S1 := G (G p -> p), G (p -> F p) |- G p, G (~p \/ ~G p)` (`p = var 0`). -/
def ex3_9_S1 : Sequent :=
  let p := TenseFormula.var 0
  Sequent.mk [.glob (.imp (.glob p) p), .glob (.imp p p.fut)]
    [.glob p, .glob (.disj p.neg (TenseFormula.glob p).neg)] []

/-- Example 3.9: `S1` is invalid on `Ord2Frame (2, 0)` (hence unprovable in `HK_t L_l.3`). -/
theorem ex3_9_S1_invalid :
    Not (Valid [Cell.seq ex3_9_S1]) /\ Not (Derivable none [Cell.seq ex3_9_S1]) := by
  let w0 : Ord2Below (2, 0) := Subtype.mk (0, 0) (Or.inl (by decide))
  let E := singletonEmbedding ex3_9_S1 ord2SplitModel.frame w0
  have hcm : IsCounterModelOf ord2SplitModel [Cell.seq ex3_9_S1] E := by
    refine And.intro (singleton_ann_respecting_nil ord2SplitModel ex3_9_S1 rfl w0)
      (fun i s hi hseq beta hb => ?_)
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; cases hseq
    refine Exists.intro w0 (And.intro hb (And.intro (ord2SplitModel.frame.le_refl w0) (fun hsat => ?_)))
    have hlhs : forall phi, MemL phi ex3_9_S1.lhs -> eval ord2SplitModel w0 phi := fun phi hm => by
      simp only [ex3_9_S1, MemL, List.mem_cons, List.not_mem_nil, or_false] at hm
      cases hm with
      | inl e =>
        subst e; intro v _ hGp; change v.1.1 = 1
        cases v.2 with
        | inl hlt =>
          cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with
          | inl hz =>
            have h0 : v.1.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hz)
            exact False.elim (by
              have hbad : ord2SplitModel.val 0 (Subtype.mk (0, v.1.2 + 1) (Or.inl Nat.zero_lt_two)) :=
                hGp (Subtype.mk (0, v.1.2 + 1) (Or.inl Nat.zero_lt_two))
                  (Or.inr (And.intro h0 (Nat.lt_succ_self v.1.2)))
              cases hbad)
          | inr he => exact he
        | inr h => exact False.elim (Nat.not_lt_zero _ h.2)
      | inr e =>
        subst e; intro v _ hp; change v.1.1 = 1 at hp
        exact (eval_fut _ v _).mpr (Exists.intro (Subtype.mk (1, v.1.2 + 1) (Or.inl Nat.one_lt_two))
          (And.intro (Or.inr (And.intro hp (Nat.lt_succ_self v.1.2))) rfl))
    cases hsat hlhs with | intro psi hpsi =>
    simp only [ex3_9_S1, MemL, List.mem_cons, List.not_mem_nil, or_false] at hpsi
    cases hpsi.1 with
    | inl e =>
      subst e
      have hv : ord2SplitModel.val 0 (Subtype.mk (0, 1) (Or.inl Nat.zero_lt_two)) :=
        hpsi.2 (Subtype.mk (0, 1) (Or.inl Nat.zero_lt_two)) (Or.inr (And.intro rfl Nat.zero_lt_one))
      cases hv
    | inr e =>
      subst e
      have hu := (eval_disj ord2SplitModel _ _ _).mp
        (hpsi.2 (Subtype.mk (1, 0) (Or.inl Nat.one_lt_two)) (Or.inl Nat.zero_lt_one))
      cases hu with
      | inl hnp => exact hnp rfl
      | inr hnGp =>
        apply hnGp; intro u huLt; change u.1.1 = 1
        have hu1 : 1 <= u.1.1 := match huLt with | .inl h => Nat.le_of_lt h | .inr h => Nat.le_of_eq h.1
        have hu2 : u.1.1 < 2 := match u.2 with | .inl h => h | .inr h => False.elim (Nat.not_lt_zero _ h.2)
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp hu2) hu1
  have hnv : Not (Valid [Cell.seq ex3_9_S1]) :=
    (not_valid_iff_hasCounterModel _).mpr (Exists.intro _ (Exists.intro ord2SplitModel (Exists.intro E hcm)))
  exact And.intro hnv (fun hd => hnv (derivable_valid (wellFormed_singleton_seq_gen ex3_9_S1 rfl) hd))

/-- Example 4.3 (validity below `w`): `S1` is valid across all frames of order type `<= w`. -/
theorem ex4_3_S1_valid_below_w : ValidBelowOrd2 (1, 0) [Cell.seq ex3_9_S1] := by
  intro alpha M E hle hann
  cases hle with | intro f hf =>
  have hsucc : segIsSucc M.frame (E.mu 0) :=
    match seg_cases M.frame (E.mu 0) (E.nonempty 0 (by decide)) with
    | .inl hs => hs
    | .inr hl => False.elim (by have h := (E.cluster_iff_limit 0 (by decide)).mpr hl; cases h)
  cases hsucc with | intro w hw =>
  refine And.intro hann (Exists.intro 0 (Exists.intro ex3_9_S1
    (And.intro (by decide) (And.intro rfl (Exists.intro w
      (And.intro (by rw [hw]; exact M.frame.le_refl w) ?_))))))
  intro gamma hwg hgm hlhs
  have heq : gamma = w := M.frame.le_antisymm (by rw [hw] at hgm; exact hgm) hwg
  subst gamma
  let p := TenseFormula.var 0
  have h1 := hlhs (.glob (.imp (.glob p) p)) (List.mem_cons_self ..)
  cases Classical.em (eval M w (.glob p)) with
  | inl hg => exact Exists.intro (.glob p) (And.intro (List.mem_cons_self ..) hg)
  | inr hng =>
    refine Exists.intro (.glob (.disj p.neg (TenseFormula.glob p).neg))
      (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_)
    intro u0 hwu0
    refine (eval_disj M u0 p.neg (TenseFormula.glob p).neg).mpr ?_
    cases Classical.em (eval M u0 p) with
    | inr hnp => exact Or.inl hnp
    | inl hp =>
      cases Classical.em (eval M u0 (.glob p)) with
      | inr hnGp => exact Or.inr hnGp
      | inl hGp =>
        apply False.elim
        have hnv : Exists fun v0 => M.frame.lt w v0 /\ Not (M.val 0 v0) :=
          Classical.byContradiction (fun hn => hng (fun v hwv =>
            Classical.byContradiction (fun hnv => hn (Exists.intro v (And.intro hwv hnv)))))
        cases hnv with | intro v0 hv0 =>
        have hvu : M.frame.lt v0 u0 := match M.frame.lt_trich v0 u0 with
          | .inl h => h
          | .inr (.inl e) => False.elim (hv0.2 (by rw [e]; exact hp))
          | .inr (.inr h) => False.elim (hv0.2 (hGp v0 h))
        have hne0 := below_u0_forces_fst_pos hf.2 hv0.1 hvu hv0.2 hp hGp (fun v hwv hnv =>
          Classical.byContradiction (fun hno => hnv (h1 v hwv (fun y hvy =>
            Classical.byContradiction (fun hny => hno (Exists.intro y (And.intro hvy hny)))))))
        exact hne0 (Nat.lt_one_iff.mp
          (match hf.1 u0 with | .inl h => h | .inr h => False.elim (Nat.not_lt_zero _ h.2)))

/-- Example 4.3 (bounded derivability): `S1` is derivable in `HK_t L_l.3 + (ord_w)`. -/
theorem ex4_3_S1_derivable_below_w : Derivable (some (1, 0)) [Cell.seq ex3_9_S1] :=
  prop_4_2_bounded_complete (wellFormed_singleton_seq_gen ex3_9_S1 rfl) ex4_3_S1_valid_below_w

/-- Example 4.5 inner implication `phi := G bot -> bot`. -/
def ex4_5_phi : TenseFormula := .imp (.glob .bot) .bot

/-- Example 4.5 formula `G (G bot -> bot)`. -/
def ex4_5_gphi : TenseFormula := .glob ex4_5_phi

private theorem ord2_02_not_lt_1 (u : Ord2Below (0, 2))
    (hu : ord2Lt (0, 1) u.1) : False := by
  have hu0 : u.1.1 = 0 := match u.2 with
    | .inl h => False.elim (Nat.not_lt_zero _ h)
    | .inr h => h.1
  have h1 : 1 < u.1.2 := match hu with
    | .inl h => False.elim (Nat.not_lt_zero _ (by rw [hu0] at h; exact h))
    | .inr h => h.2
  have h2 : u.1.2 < 2 := match u.2 with
    | .inl h => False.elim (Nat.not_lt_zero _ h)
    | .inr h => h.2
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h1 h2)

/-- Example 4.5 counterexample: `G (G bot -> bot)` is invalid at ordinal `2`, hence generally invalid. -/
theorem ex4_5_invalid_at_two :
    Not (ValidAtOrd2 (0, 2) ex4_5_gphi) /\ Not (FormulaValid ex4_5_gphi) /\
      Not (Derivable none [Cell.seq (Sequent.mk [] [ex4_5_gphi] [])]) := by
  let M : Model (Ord2Below (0, 2)) := { frame := Ord2Frame (0, 2), val := fun _ _ => False }
  let w0 : Ord2Below (0, 2) := Subtype.mk (0, 0) (Or.inr (And.intro rfl (by decide)))
  let w1 : Ord2Below (0, 2) := Subtype.mk (0, 1) (Or.inr (And.intro rfl (by decide)))
  have hnw : Not (eval M w0 ex4_5_gphi) := fun hg =>
    hg w1 (Or.inr (And.intro rfl Nat.zero_lt_one)) (fun u hu => False.elim (ord2_02_not_lt_1 u hu))
  have hna : Not (ValidAtOrd2 (0, 2) ex4_5_gphi) := fun hv => hnw (hv M (ord2Frame_iso_self (0, 2)) w0)
  have hnv : Not (FormulaValid ex4_5_gphi) := fun hv => hnw (hv M w0)
  exact And.intro hna (And.intro hnv (fun hd => hnv (derivable_formula_valid hd)))

/-- Over `w = (1, 0)`, `[|- G (G bot -> bot) ; {|-}]` is the unique Proposition 4.4 template. -/
theorem ex4_5_exact_template_unique (H : Hypersequent) :
    IsExactOrdTemplate 1 0 ex4_5_gphi H <->
      H = [Cell.seq (Sequent.mk [] [ex4_5_gphi] []), emptyClusterCell] := by
  refine Iff.intro (fun ht => ?_) (fun he => Or.inl (Exists.intro 0 (Exists.intro 0 (And.intro rfl he))))
  cases ht with
  | inl hk =>
    cases hk with | intro k1 h1 => cases h1 with | intro k2 h12 =>
    cases k1 with
    | succ n =>
      exfalso
      have h1 : 1 < (n + 1) + 1 + k2 := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
        (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))) (Nat.le_add_right _ k2))
      rw [h12.1] at h1
      exact Nat.lt_irrefl 1 h1
    | zero =>
      cases k2 with
      | succ n =>
        exfalso
        have h1 : 1 < 0 + 1 + (n + 1) := by
          rw [Nat.zero_add, Nat.add_comm 1 (n + 1)]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))
        rw [h12.1] at h1
        exact Nat.lt_irrefl 1 h1
      | zero => exact h12.2
  | inr hm =>
    cases hm with | intro m1 h1 => cases h1 with | intro m2 h12 =>
    exfalso
    have h0 : 0 < m1 + 1 + m2 := Nat.lt_of_lt_of_le (Nat.zero_lt_succ m1) (Nat.le_add_right (m1 + 1) m2)
    rw [h12.1] at h0
    exact Nat.lt_irrefl 0 h0

/-- Example 4.5 explicit proof in `HK_t L_l.3 + (ord_w)` of `|- G (G bot -> bot) ; {|-}`. -/
theorem ex4_5_derivable_at_w :
    Derivable (some (1, 0)) [Cell.seq (Sequent.mk [] [ex4_5_gphi] []), emptyClusterCell] := by
  let s0 := Sequent.mk [] [ex4_5_gphi] []
  let H0 : Hypersequent := [.seq s0, emptyClusterCell]
  refine Derivable.step (.globR 0 0 ex4_5_phi) rfl ?_
  intro p hp
  dsimp only [globRPremises, H0, s0, emptyClusterCell, emptySeq, Cell.isCluster,
    List.getElem?_cons_succ, List.getElem?_cons_zero] at hp
  simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_append, MemL,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | rfl
  . refine deriv_impR 1 (.glob .bot) .bot rfl (List.mem_cons_self ..) ?_
    have hlen : 2 < len (mapSeqAt (insertCellAt H0 1 (.seq (Sequent.mk [] [ex4_5_phi] [ex4_5_phi]))) 1
        (fun q => addRhs .bot (addLhs (.glob .bot) q))) := by decide
    refine deriv_globL 1 2 .bot (by decide) rfl hlen rfl (List.mem_cons_self ..) ?_
    exact deriv_bot 2 rfl (List.mem_cons_self ..)
  . exact Derivable.ord_close rfl (Or.inl Nat.one_lt_two)
  . change Derivable (some (1, 0))
        [Cell.seq s0, Cell.cluster (Sequent.mk [] [ex4_5_gphi] []) []]
    refine Derivable.step (.globR 1 0 ex4_5_phi) rfl ?_
    intro q hq
    dsimp only [globRPremises, s0, Cell.isCluster, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_nil] at hq
    simp only [ite_true, MemL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    . exact Derivable.ord_close rfl (Or.inr (And.intro rfl Nat.zero_lt_one))
    . exact Derivable.ord_close rfl (Or.inl Nat.one_lt_two)
    . refine deriv_impR 2 (.glob .bot) .bot rfl (List.mem_cons_self ..) ?_
      have hlen : 1 < len (mapSeqAt
          [Cell.seq s0, Cell.cluster (Sequent.mk [] [ex4_5_gphi] []) [Sequent.mk [] [ex4_5_phi] [ex4_5_phi]]]
          2 (fun r => addRhs .bot (addLhs (.glob .bot) r))) := by decide
      refine deriv_globL 2 1 .bot (by decide) rfl hlen rfl (List.mem_cons_self ..) ?_
      exact deriv_bot 1 rfl (List.mem_cons_self ..)

/-- Example 4.5 validity at `w = (1, 0)` derived via `prop_4_4_exact_ord_iff`. -/
theorem ex4_5_valid_at_w : ValidAtOrd2 (1, 0) ex4_5_gphi :=
  (prop_4_4_exact_ord_iff 1 0 ex4_5_gphi).mpr (fun H ht => by
    rw [(ex4_5_exact_template_unique H).mp ht]; exact ex4_5_derivable_at_w)

/-- Figure 6 root hypersequent `|- H a, H b` (`a = var 0`, `b = var 1`). -/
def fig6_H0 : Hypersequent :=
  [Cell.seq (Sequent.mk [] [.hist (.var 0), .hist (.var 1)] [])]

/-- Figure 6 immediately provable branch hypersequent `[H a |- a ; H a |- a ; H b |- b ; |- H a, H b]`. -/
def fig6_provableLeaf : Hypersequent :=
  [Cell.seq (Sequent.mk [.hist (.var 0)] [.var 0] []),
   Cell.seq (Sequent.mk [.hist (.var 0)] [.var 0] []),
   Cell.seq (Sequent.mk [.hist (.var 1)] [.var 1] []),
   Cell.seq (Sequent.mk [] [.hist (.var 0), .hist (.var 1)] [])]

/-- Figure 6 failure leaf (keeping `H b` in cell 0 without weakening). -/
def fig6_failureLeaf : Hypersequent :=
  [Cell.seq (Sequent.mk [.var 1, .hist (.var 1), .hist (.var 0)] [.var 0] []),
   Cell.seq (Sequent.mk [.hist (.var 1)] [.var 1, .hist (.var 0)] []),
   Cell.seq (Sequent.mk [] [.hist (.var 0), .hist (.var 1)] [])]

/-- Exact failure leaf reached by `chooseRule` branch `[0, 2]` from `fig6_H0`. -/
def fig6_searchLeaf : Hypersequent :=
  [Cell.seq (Sequent.mk [.hist (.var 1), .hist (.var 0)] [.var 1, .var 0] []),
   Cell.seq (Sequent.mk [] [.hist (.var 0), .hist (.var 1)] [])]

/-- Figure 6 `coNP` refutation witness check: `branchBound = 48`, branch `[0, 2]` verifies, so `fig6_H0`
is invalid. -/
theorem fig6_refutation_verified :
    branchBound fig6_H0 = 48 /\
      verifyRefutationBranch fig6_H0 [Fin.mk 0 (by decide), Fin.mk 2 (by decide)] = true /\
      Not (Valid fig6_H0) := by
  have hb : branchBound fig6_H0 = 48 := by decide
  have hv : verifyRefutationBranch fig6_H0 [Fin.mk 0 (by decide), Fin.mk 2 (by decide)] = true := by decide
  exact And.intro hb (And.intro hv (verifyRefutationBranch_sound (wellFormed_singleton_seq_gen _ rfl) hv))

/-- Figure 6 immediately provable branch closes in two steps (`(H L)` then `(ax)`). -/
theorem fig6_provable_leaf_derivable : Derivable none fig6_provableLeaf := by
  have hlen : 0 < len fig6_provableLeaf := by decide
  refine deriv_histL 0 1 (.var 0) (by decide) rfl hlen rfl (List.mem_cons_self ..) ?_
  exact deriv_ax 0 (.var 0) rfl (List.mem_cons_self ..) (List.mem_cons_self ..)

/-- Both Figure 6 failure leaves (`fig6_failureLeaf` and `fig6_searchLeaf`) are stuck (`chooseRule = none`)
and yield `IsFailureHypersequent` (and `Not (Valid fig6_searchLeaf)` via Proposition 3.13). -/
theorem fig6_failure_leaves_stuck :
    (chooseRule fig6_failureLeaf = none /\ IsFailureHypersequent fig6_failureLeaf) /\
      (chooseRule fig6_searchLeaf = none /\ IsFailureHypersequent fig6_searchLeaf /\
        Not (Valid fig6_searchLeaf)) := by
  have hc1 : chooseRule fig6_failureLeaf = none := by decide
  have hc2 : chooseRule fig6_searchLeaf = none := by decide
  have hwf2 : WellFormed fig6_searchLeaf := {
    nonempty := fun h => by cases h
    ann_in_rhs := fun i _ hseq _ hm => by
      cases i with
      | zero => cases hseq; cases hm
      | succ k => cases k with
        | zero => cases hseq; cases hm
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq
    unique_pos := fun i _ _ _ _ hseq _ hm _ => by
      cases i with
      | zero => cases hseq; cases hm
      | succ k => cases k with
        | zero => cases hseq; cases hm
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq
    nodup_ann := fun i _ hseq => by
      cases i with
      | zero => cases hseq; trivial
      | succ k => cases k with
        | zero => cases hseq; trivial
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq }
  have hcm2 : Not (Valid fig6_searchLeaf) := by
    cases prop_3_13_failure_has_ord2_counterModel hwf2 (chooseRule_none_isFailure hc2) with
    | intro M hM => cases hM with | intro E hcm =>
      exact (not_valid_iff_hasCounterModel _).mpr (Exists.intro _ (Exists.intro M (Exists.intro E hcm)))
  exact And.intro (And.intro hc1 (chooseRule_none_isFailure hc1))
    (And.intro hc2 (And.intro (chooseRule_none_isFailure hc2) hcm2))

/-- Future-Loeb formula `G (G p -> p) -> G p`, dual to past-Loeb `(Ll)`. -/
def futureLoeb (p : TenseFormula) : TenseFormula :=
  .imp (.glob (.imp (.glob p) p)) (.glob p)

/-- Future-Loeb fails at `w = (1, 0)` (countermodel on `Ord2Frame (1, 0)` with `val := fun _ _ => False`). -/
theorem futureLoeb_invalid_at_w :
    Not (ValidAtOrd2 (1, 0) (futureLoeb (.var 0))) /\
      Not (FormulaValid (futureLoeb (.var 0))) /\
      Not (Derivable none [Cell.seq (Sequent.mk [] [futureLoeb (.var 0)] [])]) := by
  let M : Model (Ord2Below (1, 0)) := { frame := Ord2Frame (1, 0), val := fun _ _ => False }
  let w0 : Ord2Below (1, 0) := Subtype.mk (0, 0) (Or.inl Nat.zero_lt_one)
  have hnw : Not (eval M w0 (futureLoeb (.var 0))) := by
    intro h
    have hG : eval M w0 (.glob (.imp (.glob (.var 0)) (.var 0))) := fun v _ hGp => by
      have hv0 : v.1.1 = 0 := Nat.lt_one_iff.mp
        (match v.2 with | .inl h1 => h1 | .inr h2 => False.elim (Nat.not_lt_zero _ h2.2))
      exact hGp (Subtype.mk (0, v.1.2 + 1) (Or.inl Nat.zero_lt_one))
        (Or.inr (And.intro hv0 (Nat.lt_succ_self v.1.2)))
    exact h hG (Subtype.mk (0, 1) (Or.inl Nat.zero_lt_one)) (Or.inr (And.intro rfl Nat.zero_lt_one))
  have hna : Not (ValidAtOrd2 (1, 0) (futureLoeb (.var 0))) := fun hv => hnw (hv M (ord2Frame_iso_self (1, 0)) w0)
  have hnv : Not (FormulaValid (futureLoeb (.var 0))) := fun hv => hnw (hv M w0)
  exact And.intro hna (And.intro hnv (fun hd => hnv (derivable_formula_valid hd)))

private theorem futureLoeb_eval_of_frameLeFinite {alpha : Type} (m : Nat) (p : TenseFormula)
    (M : Model alpha) (hle : FrameLeOrd2 M.frame (0, m)) (w : alpha) : eval M w (futureLoeb p) := by
  intro hG v hwv
  cases hle with | intro f hf =>
  have hBound : forall x : alpha, (f x).1 = 0 /\ (f x).2 < m := fun x => match hf.1 x with
    | .inl h => False.elim (Nat.not_lt_zero _ h)
    | .inr h => h
  cases Classical.em (eval M v p) with
  | inl hp => exact hp
  | inr hnp =>
    apply False.elim
    let P : Nat -> Prop := fun k => Exists fun x => M.frame.lt w x /\ Not (eval M x p) /\ (f x).2 = k
    have hub : forall k, P k -> k <= m := fun k hk => by
      cases hk with | intro x hx => rw [<- hx.2.2]; exact Nat.le_of_lt (hBound x).2
    cases nat_max_of_bounded P m (Exists.intro (f v).2 (Exists.intro v (And.intro hwv (And.intro hnp rfl)))) hub with
    | intro kMax hkMax =>
      cases hkMax.1 with | intro xMax hxMax =>
      have hGpMax : eval M xMax (.glob p) := fun y hxy => Classical.byContradiction (fun hny => by
        have hltSnd : (f xMax).2 < (f y).2 := match hf.2 xMax y hxy with
          | .inl h => False.elim (Nat.lt_irrefl _ (by rw [(hBound xMax).1, (hBound y).1] at h; exact h))
          | .inr h => h.2
        have hleMax := hkMax.2 (f y).2 (Exists.intro y (And.intro (M.frame.lt_trans w xMax y hxMax.1 hxy)
          (And.intro hny rfl)))
        exact Nat.not_lt_of_le (by rw [<- hxMax.2.2] at hleMax; exact hleMax) hltSnd)
      exact hxMax.2.1 (hG xMax hxMax.1 hGpMax)

/-- Future-Loeb holds on every finite ordinal `(0, m)` (valid, bounded-valid, and bounded-derivable). -/
theorem futureLoeb_valid_finite (m : Nat) (p : TenseFormula) :
    ValidAtOrd2 (0, m) (futureLoeb p) /\
      ValidBelowOrd2 (0, m) [Cell.seq (Sequent.mk [] [futureLoeb p] [])] /\
      Derivable (some (0, m)) [Cell.seq (Sequent.mk [] [futureLoeb p] [])] := by
  have hAt : ValidAtOrd2 (0, m) (futureLoeb p) := fun M hiso w => by
    cases hiso with | intro toOrd h => cases h with | intro _ h =>
    exact futureLoeb_eval_of_frameLeFinite m p M
      (Exists.intro (fun a => (toOrd a).1) (And.intro (fun a => (toOrd a).2)
        (fun a b hab => (h.2.2 a b).mp hab))) w
  have hBel : ValidBelowOrd2 (0, m) [Cell.seq (Sequent.mk [] [futureLoeb p] [])] := by
    intro _ M E hle hann
    have hlen : 0 < len [Cell.seq (Sequent.mk [] [futureLoeb p] [])] := by
      simp [len, flatEntries, flatEntriesAux, Cell.seqs]
    have hsucc : segIsSucc M.frame (E.mu 0) :=
      match seg_cases M.frame (E.mu 0) (E.nonempty 0 hlen) with
      | .inl hs => hs
      | .inr hl => False.elim (by
          have h := (E.cluster_iff_limit 0 hlen).mpr hl
          simp [isClusterAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs, Cell.isCluster] at h)
    cases hsucc with | intro w hw =>
    refine And.intro hann (Exists.intro 0 (Exists.intro (Sequent.mk [] [futureLoeb p] [])
      (And.intro hlen (And.intro (by simp [seqAt, entryAt, flatEntries, flatEntriesAux, Cell.seqs])
        (Exists.intro w (And.intro (by rw [hw]; exact M.frame.le_refl w) ?_))))))
    intro gamma hwg hgm _
    have heq : gamma = w := M.frame.le_antisymm (by rw [hw] at hgm; exact hgm) hwg
    rw [heq]; exact Exists.intro (futureLoeb p) (And.intro (List.mem_cons_self ..)
      (futureLoeb_eval_of_frameLeFinite m p M hle w))
  exact And.intro hAt (And.intro hBel (prop_4_2_bounded_complete (wellFormed_singleton_seq (futureLoeb p)) hBel))

/-! ## Section 5: Structural Negative Controls and Unified Atlas -/

/-- Negative control (`[BLS18-P2]`): both `~phi0` and `Ll` are valid over well-ordered frames
yet fail over the non-well-founded `LinearOrderFrame Int`. -/
theorem not_valid_nonwf :
    FormulaValid ex2_1_phi0.neg /\ Not (evalLin (intConstModel True) (0 : Int) ex2_1_phi0.neg) /\
      FormulaValid (axLl (.var 0)) /\ Not (evalLin (intConstModel False) (0 : Int) (axLl (.var 0))) := by
  have hnf0 : Not (evalLin (intConstModel True) (0 : Int) ex2_1_phi0.neg) :=
    fun hn => hn ex2_1_phi0_sat_int
  have hnfLl : Not (evalLin (intConstModel False) (0 : Int) (axLl (.var 0))) := by
    intro h
    have hH : evalLin (intConstModel False) (0 : Int) (.hist (.imp (.hist (.var 0)) (.var 0))) :=
      fun v _ hHv => False.elim (hHv (v - 1) (Int.sub_lt_self v (by decide)))
    exact h hH (-1) (show (-1 : Int) < 0 from by decide)
  exact And.intro ex2_1_phi0_neg_valid_and_derivable.1
    (And.intro hnf0 (And.intro (derivable_formula_valid (hilbert_axLl (.var 0))) hnfLl))

/-- Example 3.3 well-formed hypersequent `|- p (G p) ; {|- q (G q)}`. -/
def ex3_3_validH : Hypersequent :=
  [Cell.seq (Sequent.mk [] [.var 0] [.var 0]), Cell.cluster (Sequent.mk [] [.var 1] [.var 1]) []]

/-- Example 3.3 ill-formed hypersequent with duplicate annotation `(G q)` across two cells. -/
def ex3_3_dupH : Hypersequent :=
  [Cell.seq (Sequent.mk [] [.var 0, .var 1] [.var 0, .var 1]), Cell.cluster (Sequent.mk [] [.var 1] [.var 1]) []]

/-- Example 3.3 ill-formed hypersequent `|- bot (G p)` missing `p` from RHS. -/
def ex3_3_botAnnH : Hypersequent :=
  [Cell.seq (Sequent.mk [] [.bot] [.var 0])]

/-- Example 3.3 controls: `ex3_3_validH` is `WellFormed`, whereas duplicate annotation
`ex3_3_dupH` and missing-RHS `ex3_3_botAnnH` fail `WellFormed`, `ex3_3_botAnnH` is neither
cut-free derivable nor valid, yet closes under `(ord_{0,0})`. -/
theorem ex3_3_wellFormed_and_derivable_controls :
    WellFormed ex3_3_validH /\ Not (WellFormed ex3_3_dupH) /\ Not (WellFormed ex3_3_botAnnH) /\
      Not (Derivable none ex3_3_botAnnH) /\ Not (Valid ex3_3_botAnnH) /\
      Derivable (some (0, 0)) ex3_3_botAnnH := by
  have hwf : WellFormed ex3_3_validH := {
    nonempty := fun h => by cases h
    ann_in_rhs := fun i _ hs phi hm => by
      cases i with
      | zero => cases hs; exact hm
      | succ k => cases k with
        | zero => cases hs; exact hm
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs; cases hs
    unique_pos := fun i j _ _ phi hsi hsj hai haj => by
      cases i with
      | zero =>
        cases hsi; simp only [MemL, List.mem_singleton] at hai; subst hai
        cases j with | zero => rfl | succ k => cases k with
        | zero => cases hsj; simp only [MemL, List.mem_singleton] at haj; cases haj
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hsj; cases hsj
      | succ ki => cases ki with
        | zero =>
          cases hsi; simp only [MemL, List.mem_singleton] at hai; subst hai
          cases j with
          | zero => cases hsj; simp only [MemL, List.mem_singleton] at haj; cases haj
          | succ kj => cases kj with
            | zero => rfl
            | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hsj; cases hsj
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hsi; cases hsi
    nodup_ann := fun i _ hseq => by
      cases i with
      | zero => cases hseq; exact And.intro (fun h => by cases h) trivial
      | succ k => cases k with
        | zero => cases hseq; exact And.intro (fun h => by cases h) trivial
        | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hseq; cases hseq }
  have hdup : Not (WellFormed ex3_3_dupH) := fun hw => by
    have heq := hw.unique_pos 0 1 (Sequent.mk [] [.var 0, .var 1] [.var 0, .var 1])
      (Sequent.mk [] [.var 1] [.var 1]) (.var 1) rfl rfl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (List.mem_cons_self ..)
    cases heq
  have hbot : Not (WellFormed ex3_3_botAnnH) := fun hw => by
    have hm := hw.ann_in_rhs 0 _ rfl (.var 0) (List.mem_cons_self ..)
    simp only [MemL, List.mem_singleton] at hm
    cases hm
  have hnd : Not (Derivable none ex3_3_botAnnH) := fun hd => by
    have hNone : forall r : RuleId, applyRule ex3_3_botAnnH r = none := fun r => by
      cases r with
      | globR cIdx off _ | histR cIdx off _ => cases cIdx with | succ _ => rfl | zero => cases off <;> rfl
      | ax i _ | bot i | impL i _ _ | impR i _ _ | globClL i _ | histClL i _ => cases i <;> rfl
      | annGCl i phi =>
        cases i with
        | succ _ => rfl
        | zero =>
          simp only [ex3_3_botAnnH, applyRule, isClusterAt, seqAt, entryAt, flatEntries, flatEntriesAux,
            Cell.seqs, Cell.isCluster]
          cases phi <;> simp
      | globL i j _ | histL i j _ =>
        cases i <;> cases j <;> simp [ex3_3_botAnnH, applyRule, relPosBool, entryAt,
          flatEntries, flatEntriesAux, Cell.seqs]
      | annG i j _ | annGBar i j _ =>
        cases i <;> cases j <;> simp [ex3_3_botAnnH, applyRule, strictRelPosBool, entryAt,
          flatEntries, flatEntriesAux, Cell.seqs]
    have aux : forall b H, Derivable b H -> b = none -> H = ex3_3_botAnnH -> False := by
      intro b H hd'; cases hd' with
      | ord_close hb _ => intro hn _; rw [hb] at hn; cases hn
      | step r hApp _ => intro _ hH; subst hH; rw [hNone r] at hApp; cases hApp
    exact aux none ex3_3_botAnnH hd rfl rfl
  have hnv : Not (Valid ex3_3_botAnnH) := fun hv => by
    let sBot := Sequent.mk [] [.bot] [.var 0]
    let M : Model (Ord2Below (0, 1)) := { frame := Ord2Frame (0, 1), val := fun _ _ => True }
    let w0 : Ord2Below (0, 1) := Subtype.mk (0, 0) (Or.inr (And.intro rfl Nat.zero_lt_one))
    let E := singletonEmbedding sBot M.frame w0
    have hann : AnnotationRespecting M [Cell.seq sBot] E := fun i s phi _ hs ha w hnw => by
      cases i with
      | zero => cases hs; simp only [sBot, MemL, List.mem_singleton] at ha; subst ha; exact False.elim (hnw trivial)
      | succ _ => unfold seqAt entryAt flatEntries flatEntriesAux at hs; cases hs
    cases (hv M E hann).2 with | intro i hi => cases hi with | intro s hs =>
    have hi0 : i = 0 := Nat.lt_one_iff.mp hs.1; subst hi0; cases hs.2.1
    cases hs.2.2 with | intro beta hbeta =>
    cases hbeta.2 w0 hbeta.1 (M.frame.le_refl w0) (fun _ h => by cases h) with | intro psi hp =>
    simp only [MemL, List.mem_singleton] at hp; rw [hp.1] at hp; exact hp.2
  exact And.intro hwf (And.intro hdup (And.intro hbot (And.intro hnd (And.intro hnv
    (Derivable.ord_close rfl (Or.inr (And.intro rfl Nat.zero_lt_one)))))))

/-- Negative control: `RelPos` is strictly irreflexive on singleton cells (so `G p |- p` is
underivable and invalid), whereas clusters have reflexive `RelPos` and prove `{G p |- p}`. -/
theorem nonrefl_relPos_seq_vs_cluster :
    let Hs : Hypersequent := [Cell.seq (Sequent.mk [.glob (.var 0)] [.var 0] [])]
    let Hc : Hypersequent := [Cell.cluster (Sequent.mk [.glob (.var 0)] [.var 0] []) []]
    Not (RelPos Hs 0 0) /\ applyRule Hs (.globL 0 0 (.var 0)) = none /\
      applyRule Hs (.globClL 0 (.var 0)) = none /\ Not (Valid Hs) /\
      RelPos Hc 0 0 /\ Derivable none Hc := by
  let sGp := Sequent.mk [.glob (.var 0)] [.var 0] []
  let Hs : Hypersequent := [Cell.seq sGp]
  let Hc : Hypersequent := [Cell.cluster sGp []]
  have hnr : Not (RelPos Hs 0 0) := relPos_nonrefl_of_not_cluster rfl
  have hnv : Not (Valid Hs) := fun hv => by
    let M : Model (Ord2Below (0, 1)) := { frame := Ord2Frame (0, 1), val := fun _ _ => False }
    let w0 : Ord2Below (0, 1) := Subtype.mk (0, 0) (Or.inr (And.intro rfl Nat.zero_lt_one))
    let E := singletonEmbedding sGp M.frame w0
    have hann := singleton_ann_respecting_nil M sGp rfl w0
    cases (hv M E hann).2 with | intro i hi => cases hi with | intro s hs =>
    have hi0 : i = 0 := Nat.lt_one_iff.mp hs.1; subst hi0; cases hs.2.1
    cases hs.2.2 with | intro beta hbeta =>
    cases hbeta.2 w0 hbeta.1 (M.frame.le_refl w0) (fun phi hm => by
      simp only [sGp, MemL, List.mem_singleton] at hm; subst hm
      exact fun v hvLt => False.elim (by
        have hv0 : v.1.1 = 0 := match v.2 with
          | .inl h => False.elim (Nat.not_lt_zero _ h) | .inr h => h.1
        have h1 : 0 < v.1.2 := match hvLt with
          | .inl h => False.elim (Nat.not_lt_zero _ (by rw [hv0] at h; exact h)) | .inr h => h.2
        have h2 : v.1.2 < 1 := match v.2 with
          | .inl h => False.elim (Nat.not_lt_zero _ h) | .inr h => h.2
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h1 h2))) with | intro psi hp =>
    simp only [sGp, MemL, List.mem_singleton] at hp; rw [hp.1] at hp; exact hp.2
  have hcDer : Derivable none Hc := by
    refine deriv_one (.globClL 0 (.var 0)) rfl ?_
    exact deriv_ax 0 (.var 0) rfl (List.mem_cons_self ..) (List.mem_cons_self ..)
  exact And.intro hnr (And.intro rfl (And.intro rfl (And.intro hnv (And.intro (relPos_refl_of_cluster rfl) hcDer))))

/-- Negative control: `(G_R)` is blocked whenever `phi` already annotates any position in `H`. -/
theorem globR_blocked_by_existing_annotation :
    (forall H cIdx offset phi, hasAnnotationBool H phi = true -> applyRule H (.globR cIdx offset phi) = none) /\
      applyRule [Cell.seq (Sequent.mk [] [.glob (.var 0), .var 0] [.var 0])] (.globR 0 0 (.var 0)) = none /\
      (applyRule [Cell.seq (Sequent.mk [] [.glob (.var 0)] [])] (.globR 0 0 (.var 0))).isSome = true := by
  refine And.intro (fun H cIdx offset phi hAnn => ?_) (And.intro rfl rfl)
  cases h1 : H[cIdx]? with
  | none => simp [applyRule, h1]
  | some c =>
    cases h2 : c.seqs[offset]? with
    | none => simp [applyRule, h1, h2]
    | some _ => simp [applyRule, h1, h2, hAnn]

/-- Negative control: `ex4_5_gphi` is non-derivable in `HK_t L_l.3 + (ord_{0,k})` for every `k >= 2`. -/
theorem ex4_5_not_derivable_below_two (k : Nat) (hk : 2 <= k) :
    Not (Derivable (some (0, k)) [Cell.seq (Sequent.mk [] [ex4_5_gphi] [])]) := by
  intro hd
  let sG := Sequent.mk [] [ex4_5_gphi] []
  let M : Model (Ord2Below (0, 2)) := { frame := Ord2Frame (0, 2), val := fun _ _ => False }
  let w0 : Ord2Below (0, 2) := Subtype.mk (0, 0) (Or.inr (And.intro rfl (by decide)))
  let w1 : Ord2Below (0, 2) := Subtype.mk (0, 1) (Or.inr (And.intro rfl (by decide)))
  have hle : FrameLeOrd2 M.frame (0, k) := ord2Frame_le_of_ord2Le
    (match Nat.lt_or_eq_of_le hk with | .inl h => Or.inl (Or.inr (And.intro rfl h)) | .inr e => Or.inr (by rw [e]))
  let E := singletonEmbedding sG M.frame w0
  have hcm : IsCounterModelOf M [Cell.seq sG] E := by
    refine And.intro (singleton_ann_respecting_nil M sG rfl w0) (fun i s hi hs beta hb => ?_)
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; cases hs
    refine Exists.intro w0 (And.intro hb (And.intro (M.frame.le_refl w0) (fun hsat => ?_)))
    cases hsat (fun _ hm => by cases hm) with | intro psi hpsi =>
    simp only [sG, MemL, List.mem_singleton] at hpsi; rw [hpsi.1] at hpsi
    exact hpsi.2 w1 (Or.inr (And.intro rfl Nat.zero_lt_one)) (fun u hu => False.elim (ord2_02_not_lt_1 u hu))
  exact derivable_bounded_sound (wellFormed_singleton_seq ex4_5_gphi) hle hd E hcm

/-- Negative control: `verifyRefutationBranch` rejects empty, provable, and out-of-range branches
on Figure 6. -/
theorem fig6_incomplete_witness_rejected :
    verifyRefutationBranch fig6_H0 [] = false /\
      verifyRefutationBranch fig6_H0 [Fin.mk 0 (by decide), Fin.mk 0 (by decide)] = false /\
      verifyRefutationBranch fig6_H0 [Fin.mk 0 (by decide), Fin.mk 4 (by decide)] = false := by
  decide

/-- Unified capstone package bundling soundness, invertibility, small-branch termination,
completeness, `coNP` proof search, small-model property, bounded and exact ordinal
characterizations, the Appendix A Hilbert bridge, worked paper examples, and negative controls. -/
structure BaeldeLS18Atlas : Prop where
  -- Soundness of `HK_t L_l.3` for well-formed hypersequents and single formulas (`Prop. 3.10`).
  soundness_and_validity :
    (forall {H : Hypersequent}, WellFormed H -> Derivable none H -> Valid H) /\
      (forall {phi : TenseFormula}, Derivable none [Cell.seq (Sequent.mk [] [phi] [])] -> FormulaValid phi)
  -- Invertibility of all 13 rules (`Prop. 3.11`).
  invertibility :
    forall {alpha : Type} {M : Model alpha} {H : Hypersequent} {r : RuleId} {ps : List Hypersequent}
      {p : Hypersequent} {E' : Embedding p M.frame},
      applyRule H r = some ps -> MemL p ps -> IsCounterModelOf M p E' ->
        Exists fun E : Embedding H M.frame => IsCounterModelOf M H E
  -- Quadratic small-branch termination (`Lemma 3.14`) and completeness (`Thm. 3.15`).
  small_branch_and_completeness :
    forall {H : Hypersequent}, WellFormed H ->
      (forall br : List Hypersequent, SearchBranch H br -> br.length <= branchBound H) /\
        (Valid H -> Derivable none H)
  -- Certified `coNP` refutation-branch decision procedure (`Prop. 3.16`).
  conp_refutation :
    forall {H : Hypersequent}, WellFormed H ->
      (Not (Valid H) <-> Exists fun witness : List (Fin 5) =>
        witness.length <= branchBound H /\ verifyRefutationBranch H witness = true)
  -- Single-formula `< w * (|phi| + 2)` small-model property (`Prop. 4.1`).
  small_model_property :
    forall {phi : TenseFormula}, Not (FormulaValid phi) ->
      Exists fun bound : Ord2 => ord2Lt bound (subformulaSize phi + 2, 0) /\
        Exists fun M : Model (Ord2Below bound) => Exists fun w : Ord2Below bound => Not (eval M w phi)
  -- Bounded ordinal soundness and completeness for `HK_t L_l.3 + (ord_bound)` (`Prop. 4.2`).
  bounded_ordinal_completeness :
    forall {bound : Ord2} {H : Hypersequent}, WellFormed H ->
      (Derivable (some bound) H <-> ValidBelowOrd2 bound H)
  -- Well-order frame collapse and exact ordinal validity characterization (`Prop. 4.4`).
  frame_collapse_and_exact_ordinal :
    (forall {alpha : Type} (F : WellOrderFrame alpha) (bound : Ord2),
      FrameLeOrd2 F bound -> Exists fun b : Ord2 => ord2Le b bound /\ FrameIsoOrd2 F b) /\
    (forall (k m : Nat) (phi : TenseFormula),
      ValidAtOrd2 (k, m) phi <-> forall H, IsExactOrdTemplate k m phi H -> Derivable (some (k, m)) H)
  -- Appendix A Hilbert system `K_t L_l.3` soundness and hypersequent equivalence.
  hilbert_bridge :
    (forall {phi : TenseFormula}, HilbertDerivable phi -> FormulaValid phi) /\
      (forall phi : TenseFormula, FormulaValid phi <-> Derivable none [Cell.seq (Sequent.mk [] [phi] [])])
  -- Worked paper examples (`Ex. 2.1`, `3.8`, `3.9`, `4.3`, `4.5`, `Fig. 6`, and future-Loeb).
  worked_examples :
    (forall {alpha : Type} (M : Model alpha) (w : alpha), Not (eval M w ex2_1_phi0)) /\
      evalLin (intConstModel True) (0 : Int) ex2_1_phi0 /\
      (forall {alpha : Type} {M : Model alpha} (m : Nat), FrameLeOrd2 M.frame (1, m) ->
        forall w0, Not (eval M w0 ex2_1_phi1)) /\
      Derivable none [Cell.seq ex3_8_S0] /\
      Not (Valid [Cell.seq ex3_9_S1]) /\
      Derivable (some (1, 0)) [Cell.seq ex3_9_S1] /\
      Not (ValidAtOrd2 (0, 2) ex4_5_gphi) /\
      ValidAtOrd2 (1, 0) ex4_5_gphi /\
      Derivable (some (1, 0)) [Cell.seq (Sequent.mk [] [ex4_5_gphi] []), emptyClusterCell] /\
      Not (Valid fig6_H0) /\
      Not (ValidAtOrd2 (1, 0) (futureLoeb (.var 0))) /\
      (forall (m : Nat) (p : TenseFormula), ValidAtOrd2 (0, m) (futureLoeb p))
  -- Structural negative controls (`[BLS18-P2]`).
  negative_controls :
    (Not (evalLin (intConstModel True) (0 : Int) ex2_1_phi0.neg) /\
        Not (evalLin (intConstModel False) (0 : Int) (axLl (.var 0)))) /\
      (Not (WellFormed ex3_3_dupH) /\ Not (WellFormed ex3_3_botAnnH) /\ Not (Derivable none ex3_3_botAnnH)) /\
      (Not (RelPos [Cell.seq (Sequent.mk [.glob (.var 0)] [.var 0] [])] 0 0) /\
        RelPos [Cell.cluster (Sequent.mk [.glob (.var 0)] [.var 0] []) []] 0 0) /\
      (forall H cIdx off phi, hasAnnotationBool H phi = true -> applyRule H (.globR cIdx off phi) = none) /\
      (forall k, 2 <= k -> Not (Derivable (some (0, k)) [Cell.seq (Sequent.mk [] [ex4_5_gphi] [])])) /\
      (verifyRefutationBranch fig6_H0 [] = false)

/-- **Master Atlas Theorem (`baeldeLS18_atlas`):** end-to-end certification of Baelde, Lick,
and Schmitz (2018) in pure Lean 4 core with zero non-standard kernel assumptions. -/
theorem baeldeLS18_atlas : BaeldeLS18Atlas where
  soundness_and_validity := And.intro derivable_valid derivable_formula_valid
  invertibility := fun hApp hp hcm' => applyRule_invertible hApp hp hcm'
  small_branch_and_completeness := fun hwf =>
    And.intro (fun _ hbr => lemma_3_14_small_branch hwf hbr) (theorem_3_15_completeness hwf)
  conp_refutation := fun hwf => prop_3_16_conp_iff hwf
  small_model_property := fun hnv => prop_4_1_formula_small_model hnv
  bounded_ordinal_completeness := fun hwf => prop_4_2_bounded_iff hwf
  frame_collapse_and_exact_ordinal := And.intro frameLeOrd2_iso_exists prop_4_4_exact_ord_iff
  hilbert_bridge := And.intro hilbert_sound formulaValid_iff_derivable
  worked_examples :=
    And.intro (fun M w => ex2_1_phi0_unsat_wellOrder M w)
      (And.intro ex2_1_phi0_sat_int
        (And.intro (fun m hle w0 => ex2_1_phi1_unsat_below_w2 m hle w0)
          (And.intro ex3_8_derivable
            (And.intro ex3_9_S1_invalid.1
              (And.intro ex4_3_S1_derivable_below_w
                (And.intro ex4_5_invalid_at_two.1
                  (And.intro ex4_5_valid_at_w
                    (And.intro ex4_5_derivable_at_w
                      (And.intro fig6_refutation_verified.2.2
                        (And.intro futureLoeb_invalid_at_w.1
                          (fun m p => (futureLoeb_valid_finite m p).1)))))))))))
  negative_controls :=
    And.intro (And.intro not_valid_nonwf.2.1 not_valid_nonwf.2.2.2)
      (And.intro (And.intro ex3_3_wellFormed_and_derivable_controls.2.1
          (And.intro ex3_3_wellFormed_and_derivable_controls.2.2.1
            ex3_3_wellFormed_and_derivable_controls.2.2.2.1))
        (And.intro (And.intro nonrefl_relPos_seq_vs_cluster.1 nonrefl_relPos_seq_vs_cluster.2.2.2.2.1)
          (And.intro globR_blocked_by_existing_annotation.1
            (And.intro ex4_5_not_derivable_below_two fig6_incomplete_witness_rejected.1))))

end PNP.BaeldeLS18
