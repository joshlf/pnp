/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LhoteMS19SemigroupCore
import PNP.LhoteMS19RamseyAndLettersCore
import PNP.LhoteMS19CountingAndOrderCore

/-!
# Uniformisation Gives the Full Strength of Regular Languages (`Theorem 2`, `Claims 20-22`)

Zero-Mathlib (`ml = 0`, `R = 0`) completion of Nathan Lhote, Vincent Michielini, and Michal
Skrzypczak, *"Uniformisation Gives the Full Strength of Regular Languages"* (*MFCS 2019*,
LIPIcs Vol. 138, Article 61, pp. 61:1-61:13, `doi:10.4230/LIPIcs.MFCS.2019.61`):

1. **Evaluation Relation & Complement (`Claims 20-21`):** `evalRel`, `claim20_proj_evalRel`,
   `polyW`, and `claim21_compl_polyW`.
2. **Exact `(A/S)^+` Delimiter Reduction (`Claim 22`, `Theorem 2`):** `lhoteMS19_thm2`,
   `lhoteMS19_thm2_iff`, `[LhoteMS19-P2-1..5]` controls, and `lhoteMS19_master_atlas`.
-/

namespace PNP.LhoteMS19

/-! ## Section 1: Evaluation-Trace Relation `E` and `Claim 20` -/

/-- Head condition for evaluation traces over `A x S`: first state equals `alpha a`. -/
def HeadOk (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) : List (Prod A S.carrier) -> Prop
  | [] => False
  | (a, r) :: _ => r = alpha a

/-- Adjacent transition condition for evaluation traces: `s = r * alpha b`. -/
def AdjacentOk (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) : List (Prod A S.carrier) -> Prop
  | [] => True
  | [_] => True
  | (_, r) :: (b, s) :: rest => s = S.mul r (alpha b) /\ AdjacentOk S alpha ((b, s) :: rest)

/-- Final second-coordinate state of a nonempty pair `(x :: rest)`. -/
def lastSnd {X Y : Type} : Prod X Y -> List (Prod X Y) -> Y
  | x, [] => x.2
  | _, y :: rest => lastSnd y rest

/-- Final acceptance condition for evaluation traces over `A x S`. -/
def LastIn (S : FinSemigroup) {A : Type} (T : S.carrier -> Prop) : List (Prod A S.carrier) -> Prop
  | [] => False
  | x :: rest => T (lastSnd x rest)

/-- Section 3.7 evaluation relation `E subset (A x S)^+`. -/
def evalRel (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) (T : S.carrier -> Prop) :
    PosLang (Prod A S.carrier) where
  mem := fun z => HeadOk S alpha z /\ AdjacentOk S alpha z /\ LastIn S T z
  nonempty := fun h hw => by subst hw; exact h.1

/-- Adjacent state consistency computes semigroup evaluation along the word projection. -/
theorem eval_lastSnd_of_adj (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    forall (rest : List (Prod A S.carrier)) (a : A) (r : S.carrier),
      AdjacentOk S alpha ((a, r) :: rest) ->
      optMul S (some r) (evalOpt S alpha (rest.map Prod.fst)) = some (lastSnd (a, r) rest)
  | [], _, _, _ => rfl
  | (b, s) :: bs, _, r, hadj => by
      simp only [List.map_cons, evalOpt, <- optMul_assoc]
      change optMul S (some (S.mul r (alpha b))) (evalOpt S alpha (bs.map Prod.fst)) =
        some (lastSnd (b, s) bs)
      rw [<- hadj.1]; exact eval_lastSnd_of_adj S alpha bs b s hadj.2

/-- Auxiliary trace builder accumulating left semigroup product `acc`. -/
def buildEvalAux (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    S.carrier -> List A -> List (Prod A S.carrier)
  | _, [] => []
  | acc, b :: bs => (b, S.mul acc (alpha b)) :: buildEvalAux S alpha (S.mul acc (alpha b)) bs

/-- Canonical evaluation trace attached to a word `w : List A`. -/
def buildEval (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    List A -> List (Prod A S.carrier)
  | [] => []
  | a :: w => (a, alpha a) :: buildEvalAux S alpha (alpha a) w

/-- Properties of `buildEvalAux`: fst projection, adjacency, and final state. -/
theorem buildEvalAux_props (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    forall (w : List A) (a : A) (acc : S.carrier),
      let zs := buildEvalAux S alpha acc w
      zs.map Prod.fst = w /\ AdjacentOk S alpha ((a, acc) :: zs) /\
      optMul S (some acc) (evalOpt S alpha w) = some (lastSnd (a, acc) zs)
  | [], _, _ => And.intro rfl (And.intro True.intro rfl)
  | b :: bs, _, acc => by
      have ih := buildEvalAux_props S alpha bs b (S.mul acc (alpha b))
      refine And.intro (congrArg (List.cons b) ih.1) (And.intro (And.intro rfl ih.2.1) ?_)
      simp only [evalOpt, <- optMul_assoc]; exact ih.2.2

/-- **Claim 20 (`LhoteMS19`, Section 3.7):** `projLang (evalRel S alpha T) = L`. -/
theorem claim20_proj_evalRel (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier)
    (T : S.carrier -> Prop) (L : PosLang A) (hrec : Recognises S alpha T L) :
    projLang (evalRel S alpha T) = L := by
  apply PosLang.ext; intro w; constructor
  . intro h; cases h with | intro z hz => cases z with
    | nil => exact False.elim hz.1.1
    | cons x rest =>
      cases x with | mk x1 x2 =>
      have hhd : x2 = alpha x1 := hz.1.1
      subst hhd
      have hev := eval_lastSnd_of_adj S alpha rest x1 (alpha x1) hz.1.2.1
      rw [<- hz.2, hrec]
      change optMem T (optMul S (some (alpha x1)) (evalOpt S alpha (rest.map Prod.fst)))
      rw [hev]; exact hz.1.2.2
  . intro hw; cases w with
    | nil => exact False.elim (L.nonempty hw rfl)
    | cons a rest =>
      have hp := buildEvalAux_props S alpha rest a (alpha a)
      have hT := (hrec (a :: rest)).mp hw
      change optMem T (optMul S (some (alpha a)) (evalOpt S alpha rest)) at hT
      rw [hp.2.2] at hT
      exact Exists.intro (buildEval S alpha (a :: rest))
        (And.intro (And.intro rfl (And.intro hp.2.1 hT)) (congrArg (List.cons a) hp.1))

/-! ## Section 2: Forbidden-Pattern Polynomial `W` and `Claim 21` -/

/-- Full star factor over `Prod A S.carrier`. -/
def allPairFactor (A : Type) (S : FinSemigroup) : MonomialFactor (Prod A S.carrier) where
  pred := fun _ => True; single := false

/-- Initial-mismatch monomial `{c | c.2 != alpha c.1}^1 * (A x S)^*`. -/
def initBadMono (A : Type) (S : FinSemigroup) (alpha : A -> S.carrier) :
    Monomial (Prod A S.carrier) where
  factors :=
    [ { pred := fun c => Not (c.2 = alpha c.1),
        dec := by intro c; letI := S.decEq; exact inferInstance, single := true },
      allPairFactor A S ]
  hasSingle := Exists.intro _ (And.intro List.mem_cons_self rfl)

/-- Final-mismatch monomial `(A x S)^* * {c | Not (T c.2)}^1`. -/
def finBadMono (A : Type) (S : FinSemigroup) (T : S.carrier -> Prop) [DecidablePred T] :
    Monomial (Prod A S.carrier) where
  factors := [ allPairFactor A S, { pred := fun c => Not (T c.2), single := true } ]
  hasSingle := Exists.intro _ (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) rfl)

/-- Transition-mismatch monomial `(A x S)^* * {(_, r)}^1 * {(b, s)}^1 * (A x S)^*`. -/
def stepBadMono (A : Type) (S : FinSemigroup) [DecidableEq A]
    (r : S.carrier) (b : A) (s : S.carrier) : Monomial (Prod A S.carrier) where
  factors :=
    [ allPairFactor A S,
      { pred := fun c => c.2 = r, dec := by intro c; letI := S.decEq; exact inferInstance, single := true },
      { pred := fun c => c.1 = b /\ c.2 = s,
        dec := by intro c; letI := S.decEq; exact inferInstance, single := true },
      allPairFactor A S ]
  hasSingle := Exists.intro _ (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) rfl)

/-- Enumerated list of invalid adjacent transitions `(r, b, s)` with `s != r * alpha b`. -/
def badTriples (A : Type) [FinType A] (S : FinSemigroup) (alpha : A -> S.carrier) :
    List (Prod S.carrier (Prod A S.carrier)) :=
  letI := S.decEq; let FA := (inferInstance : FinType A)
  S.fin.elems.flatMap (fun r => FA.elems.flatMap (fun b =>
    (S.fin.elems.filter (fun s => decide (Not (s = S.mul r (alpha b))))).map (fun s => (r, (b, s)))))

/-- Polynomial `W` capturing all invalid evaluation traces (`Section 3.7`). -/
def polyW (A : Type) [DecidableEq A] [FinType A] (S : FinSemigroup)
    (alpha : A -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T] :
    Polynomial (Prod A S.carrier) :=
  initBadMono A S alpha :: finBadMono A S T ::
    (badTriples A S alpha).map (fun t => stepBadMono A S t.1 t.2.1 t.2.2)

/-- Splitting a nonempty list at its last element. -/
theorem list_snoc_of_ne_nil {X : Type} :
    forall z : List X, Not (z = []) -> Exists fun u => Exists fun c : X => z = u ++ [c]
  | [], h => False.elim (h rfl)
  | [x], _ => Exists.intro [] (Exists.intro x rfl)
  | x :: y :: ys, _ => by
      cases list_snoc_of_ne_nil (y :: ys) (fun hn => by cases hn) with
      | intro u hu => cases hu with | intro c huc => exact Exists.intro (x :: u) (Exists.intro c (by rw [huc]; rfl))

/-- Last state of `u ++ [c]` equals `c.2`. -/
theorem lastIn_snoc (S : FinSemigroup) {A : Type} (T : S.carrier -> Prop) :
    forall (u : List (Prod A S.carrier)) (c : Prod A S.carrier), LastIn S T (u ++ [c]) <-> T c.2
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | _ :: y :: ys, c => lastIn_snoc S T (y :: ys) c

/-- Unfolding `InMonomial [star]` when `star.single = false` and `forall x, star.pred x`. -/
theorem inMonomial_star_unit {X : Type} (star : MonomialFactor X) (hstar : star.single = false)
    (hsp : forall x, star.pred x) (w : List X) : InMonomial [star] w :=
  Exists.intro w (Exists.intro [] (And.intro (List.append_nil w).symm
    (And.intro (by simp [factorMem, hstar, hsp]) rfl)))

/-- Unfolding a singleton factor `InMonomial (F :: Fs) z` when `F.single = true`. -/
theorem inMonomial_single_cons {X : Type} (F : MonomialFactor X) (hs : F.single = true)
    (Fs : List (MonomialFactor X)) (z : List X) :
    InMonomial (F :: Fs) z <-> Exists fun x => Exists fun rest => z = x :: rest /\ F.pred x /\ InMonomial Fs rest := by
  simp only [InMonomial, factorMem, hs, ite_true]; constructor
  . intro h; cases h with | intro _ h1 => cases h1 with | intro v hv =>
    cases hv.2.1 with | intro x hx =>
    exact Exists.intro x (Exists.intro v (And.intro (by rw [hv.1, hx.2]; rfl) (And.intro hx.1 hv.2.2)))
  . intro h; cases h with | intro x hx => cases hx with | intro rest hr =>
    exact Exists.intro [x] (Exists.intro rest (And.intro hr.1
      (And.intro (Exists.intro x (And.intro hr.2.1 rfl)) hr.2.2)))

/-- Unfolding a full star prefix `InMonomial (star :: Fs) z` when `star` accepts all letters. -/
theorem inMonomial_star_cons {X : Type} (star : MonomialFactor X) (hstar : star.single = false)
    (hsp : forall x, star.pred x) (Fs : List (MonomialFactor X)) (z : List X) :
    InMonomial (star :: Fs) z <-> Exists fun u => Exists fun v => z = u ++ v /\ InMonomial Fs v := by
  simp only [InMonomial, factorMem, hstar]; constructor
  . intro h; cases h with | intro u h1 => cases h1 with | intro v hv =>
    exact Exists.intro u (Exists.intro v (And.intro hv.1 hv.2.2))
  . intro h; cases h with | intro u hu => cases hu with | intro v hv =>
    exact Exists.intro u (Exists.intro v (And.intro hv.1 (And.intro (fun x _ => hsp x) hv.2)))

/-- Enumerating `badTriples` matches invalid transitions `s != S.mul r (alpha b)`. -/
theorem mem_badTriples_iff {A : Type} [FinType A] (S : FinSemigroup) (alpha : A -> S.carrier)
    (r : S.carrier) (b : A) (s : S.carrier) :
    Membership.mem (badTriples A S alpha) (r, (b, s)) <-> Not (s = S.mul r (alpha b)) := by
  letI := S.decEq; let FA := (inferInstance : FinType A)
  simp only [badTriples, List.mem_flatMap, List.mem_map, List.mem_filter]; constructor
  . intro h; cases h with | intro _ hr0 => cases hr0.2 with | intro _ hb0 => cases hb0.2 with | intro _ hs0 =>
    have heq := Prod.mk.inj hs0.2; have heq2 := Prod.mk.inj heq.2
    rw [<- heq.1, <- heq2.1, <- heq2.2]; exact of_decide_eq_true hs0.1.2
  . intro hne; exact Exists.intro r (And.intro (S.fin.complete r) (Exists.intro b (And.intro (FA.complete b)
      (Exists.intro s (And.intro (And.intro (S.fin.complete s) (decide_eq_true hne)) rfl)))))

/-- Membership in `polyLang P` reduces to membership in some constituent monomial `M in P`. -/
theorem mem_polyLang_iff {A : Type} (P : Polynomial A) (z : List A) :
    (polyLang P).mem z <-> Exists fun M => Membership.mem P M /\ (monomialLang M).mem z := by
  simp only [polyLang, mem_listUnionLang, List.mem_map]; constructor
  . intro h; cases h with | intro L hL => cases hL.1 with | intro M hM =>
    exact Exists.intro M (And.intro hM.1 (by rw [hM.2]; exact hL.2))
  . intro h; cases h with | intro M hM =>
    exact Exists.intro (monomialLang M) (And.intro (Exists.intro M (And.intro hM.1 rfl)) hM.2)

/-- Splitting an adjacency violation into an explicit bad adjacent pair `[(a, r), (b, s)]`. -/
theorem not_adjacentOk_iff_split (S : FinSemigroup) {A : Type} (alpha : A -> S.carrier) :
    forall z : List (Prod A S.carrier), Not (AdjacentOk S alpha z) <->
      Exists fun u => Exists fun v => Exists fun a => Exists fun r => Exists fun b => Exists fun s =>
        z = u ++ [(a, r), (b, s)] ++ v /\ Not (s = S.mul r (alpha b))
  | [] => Iff.intro (fun h => False.elim (h True.intro)) (fun h _ => by
      cases h with | intro u hu => cases hu with | intro _ hv => cases hv with | intro _ ha =>
      cases ha with | intro _ hr => cases hr with | intro _ hb => cases hb with | intro _ hs =>
      cases u <;> cases hs.1)
  | [_] => Iff.intro (fun h => False.elim (h True.intro)) (fun h _ => by
      cases h with | intro u hu => cases hu with | intro _ hv => cases hv with | intro _ ha =>
      cases ha with | intro _ hr => cases hr with | intro _ hb => cases hb with | intro _ hs =>
      cases u with | nil => cases hs.1 | cons _ u' => cases u' <;> cases hs.1)
  | (a, r) :: (b, s) :: rest => by
      have ih := not_adjacentOk_iff_split S alpha ((b, s) :: rest); constructor
      . intro h; by_cases heq : s = S.mul r (alpha b)
        . cases ih.mp (fun ha => h (And.intro heq ha)) with
          | intro u hu => cases hu with | intro v hv => cases hv with | intro a' ha =>
          cases ha with | intro r' hr => cases hr with | intro b' hb => cases hb with | intro s' hs =>
          exact Exists.intro ((a, r) :: u) (Exists.intro v (Exists.intro a' (Exists.intro r'
            (Exists.intro b' (Exists.intro s' (And.intro (by rw [hs.1]; rfl) hs.2))))))
        . exact Exists.intro [] (Exists.intro rest (Exists.intro a (Exists.intro r
            (Exists.intro b (Exists.intro s (And.intro rfl heq))))))
      . intro h hadj; cases h with | intro u hu => cases hu with | intro v hv =>
        cases hv with | intro a' ha => cases ha with | intro r' hr =>
        cases hr with | intro b' hb => cases hb with | intro s' hs =>
        cases u with
        | nil => cases hs.1; exact hs.2 hadj.1
        | cons _ u' =>
          exact ih.mpr (Exists.intro u' (Exists.intro v (Exists.intro a' (Exists.intro r'
            (Exists.intro b' (Exists.intro s' (And.intro (List.cons.inj hs.1).2 hs.2))))))) hadj.2

/-- **Claim 21 (`LhoteMS19`, Section 3.7):** `(polyW A S alpha T)^c = evalRel S alpha T`. -/
theorem claim21_compl_polyW {A : Type} [DecidableEq A] [FinType A] (S : FinSemigroup)
    (alpha : A -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T] :
    complLang (polyLang (polyW A S alpha T)) = evalRel S alpha T := by
  apply PosLang.ext; intro z
  have hst := inMonomial_star_cons (allPairFactor A S) rfl (fun _ => trivial)
  have hsu := inMonomial_star_unit (allPairFactor A S) rfl (fun _ => trivial)
  have hpoly : (polyLang (polyW A S alpha T)).mem z <->
      Not (z = []) /\ Not (HeadOk S alpha z /\ AdjacentOk S alpha z /\ LastIn S T z) := by
    rw [mem_polyLang_iff]; simp only [polyW, List.mem_cons, List.mem_map]; constructor
    . intro h; cases h with | intro M hM => cases hM with | intro hMm hMz =>
      refine And.intro (M.hasSingle |> fun _ => (monomialLang M).nonempty hMz) (fun heval => ?_)
      cases hMm with
      | inl heq =>
        rw [heq] at hMz; change InMonomial (initBadMono A S alpha).factors z at hMz
        cases (inMonomial_single_cons _ rfl _ z).mp hMz with | intro c hc => cases hc with | intro v hv =>
        rw [hv.1] at heval; exact hv.2.1 heval.1
      | inr hM1 => cases hM1 with
        | inl heq =>
          rw [heq] at hMz; change InMonomial (finBadMono A S T).factors z at hMz
          cases (hst _ z).mp hMz with | intro u hu => cases hu with | intro v hv =>
          cases (inMonomial_single_cons _ rfl _ v).mp hv.2 with | intro c hc => cases hc with | intro r hr =>
          rw [hr.2.2] at hr; rw [hv.1, hr.1, lastIn_snoc] at heval; exact hr.2.1 heval.2.2
        | inr hM2 => cases hM2 with | intro t ht =>
          have hbad := (mem_badTriples_iff S alpha t.1 t.2.1 t.2.2).mp ht.1
          rw [<- ht.2] at hMz; change InMonomial (stepBadMono A S t.1 t.2.1 t.2.2).factors z at hMz
          cases (hst _ z).mp hMz with | intro u hu => cases hu with | intro v hv =>
          cases (inMonomial_single_cons _ rfl _ v).mp hv.2 with | intro x1 hx1 => cases hx1 with | intro v1 hv1 =>
          cases (inMonomial_single_cons _ rfl _ v1).mp hv1.2.2 with | intro x2 hx2 => cases hx2 with | intro v2 hv2 =>
          exact ((not_adjacentOk_iff_split S alpha z).mpr (Exists.intro u (Exists.intro v2 (Exists.intro x1.1
            (Exists.intro x1.2 (Exists.intro x2.1 (Exists.intro x2.2
              (And.intro (by cases x1; cases x2; rw [hv.1, hv1.1, hv2.1]; simp [List.append_assoc])
                (by rw [hv1.2.1, hv2.2.1.1, hv2.2.1.2]; exact hbad))))))))) heval.2.1
    . intro h; by_cases hhd : HeadOk S alpha z
      . by_cases hadj : AdjacentOk S alpha z
        . have hnf : Not (LastIn S T z) := fun hl => h.2 (And.intro hhd (And.intro hadj hl))
          cases list_snoc_of_ne_nil z h.1 with | intro u hu => cases hu with | intro c huc =>
          rw [huc, lastIn_snoc] at hnf
          exact Exists.intro (finBadMono A S T) (And.intro (Or.inr (Or.inl rfl))
            ((hst _ z).mpr (Exists.intro u (Exists.intro [c] (And.intro huc
              ((inMonomial_single_cons _ rfl _ [c]).mpr (Exists.intro c (Exists.intro []
                (And.intro rfl (And.intro hnf rfl))))))))))
        . cases (not_adjacentOk_iff_split S alpha z).mp hadj with
          | intro u hu => cases hu with | intro v hv => cases hv with | intro a ha =>
          cases ha with | intro r hr => cases hr with | intro b hb => cases hb with | intro s hs =>
          refine Exists.intro (stepBadMono A S r b s) (And.intro (Or.inr (Or.inr
            (Exists.intro (r, (b, s)) (And.intro ((mem_badTriples_iff S alpha r b s).mpr hs.2) rfl)))) ?_)
          exact (hst _ z).mpr (Exists.intro u (Exists.intro ([(a, r), (b, s)] ++ v)
            (And.intro (by rw [hs.1, List.append_assoc])
              ((inMonomial_single_cons _ rfl _ _).mpr (Exists.intro (a, r) (Exists.intro ((b, s) :: v)
                (And.intro rfl (And.intro rfl ((inMonomial_single_cons _ rfl _ _).mpr
                  (Exists.intro (b, s) (Exists.intro v (And.intro rfl
                    (And.intro (And.intro rfl rfl) (hsu v))))))))))))))
      . cases z with | nil => exact False.elim (h.1 rfl) | cons c rest =>
        exact Exists.intro (initBadMono A S alpha) (And.intro (Or.inl rfl)
          ((inMonomial_single_cons _ rfl _ (c :: rest)).mpr (Exists.intro c (Exists.intro rest
            (And.intro rfl (And.intro hhd (hsu rest)))))))
  simp only [complLang, evalRel, hpoly]; constructor
  . intro h; by_cases hn : z = []
    . exact False.elim (h.1 hn)
    . by_cases he : HeadOk S alpha z /\ AdjacentOk S alpha z /\ LastIn S T z
      . exact he
      . exact False.elim (h.2 (And.intro hn he))
  . intro h; exact And.intro (fun hn => by subst hn; exact h.1) (fun hn => hn.2 h)

/-- Evaluation trace relation `E` lies in `Rec V` whenever `Rec V` is self-uniformisable. -/
theorem evalRel_in_rec {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (S : FinSemigroup) (alpha : A -> S.carrier)
    (T : S.carrier -> Prop) [DecidablePred T] : Rec V (evalRel S alpha T) := by
  letI := S.decEq; letI := S.fin
  rw [<- claim21_compl_polyW S alpha T]
  exact rec_complLang (lemma18_poly_rec hPV hV hunif (polyW A S alpha T))

/-! ## Section 3: Exact `(A/S)^+` Reduction (`Claim 22`) and `Theorem 2` -/

/-- Extended tag type `S + Bool` (`inl s` = state `s`, `inr true` = bullet, `inr false` = blank). -/
abbrev DelimTag (S : FinSemigroup) : Type := Sum S.carrier Bool

/-- Bullet marker `inr true` in `DelimTag S`. -/
def thmBullet (S : FinSemigroup) : DelimTag S := Sum.inr true

/-- Blank marker `inr false` in `DelimTag S`. -/
def thmBlank (S : FinSemigroup) : DelimTag S := Sum.inr false

/-- Letter embedding `(a, s) |-> (a, inl s)` into `A x DelimTag S`. -/
def thmIota (A : Type) (S : FinSemigroup) (c : Prod A S.carrier) : Prod A (DelimTag S) :=
  (c.1, Sum.inl c.2)

/-- Lifting `(A x S)` words to `Option A x DelimTag S`. -/
def liftStateWord (A : Type) (S : FinSemigroup) (u : List (Prod A S.carrier)) :
    List (Prod (Option A) (DelimTag S)) :=
  liftWordSome (u.map (thmIota A S))

/-- Option-state factor matching `(some a, Sum.inl s)`. -/
def optStateFactor (A : Type) (S : FinSemigroup) (sg : Bool) :
    MonomialFactor (Prod (Option A) (DelimTag S)) where
  pred := fun c => match c.1, c.2 with | some _, Sum.inl _ => True | _, _ => False
  dec := by
    intro c; cases c with | mk c1 c2 => cases c1 with
    | none => exact isFalse (fun h => h)
    | some _ => cases c2 with | inl _ => exact isTrue trivial | inr _ => exact isFalse (fun h => h)
  single := sg

/-- Singleton bullet factor matching `(none, thmBullet S)`. -/
def bulletFactor (A : Type) [DecidableEq A] (S : FinSemigroup) :
    MonomialFactor (Prod (Option A) (DelimTag S)) where
  pred := fun c => c = (none, thmBullet S)
  dec := by intro c; letI := S.decEq; exact inferInstance
  single := true

/-- Blank star factor matching `(some a, thmBlank S)`. -/
def blankStarFactor (A : Type) (S : FinSemigroup) :
    MonomialFactor (Prod (Option A) (DelimTag S)) where
  pred := fun c => match c.1, c.2 with | some _, Sum.inr false => True | _, _ => False
  dec := by
    intro c; cases c with | mk c1 c2 => cases c1 with
    | none => exact isFalse (fun h => h)
    | some _ => cases c2 with
      | inl _ => exact isFalse (fun h => h)
      | inr b => cases b with | true => exact isFalse (fun h => h) | false => exact isTrue trivial
  single := false

/-- Positive `(A/S)^+ * {(bullet, bullet)} * (A/blank)^*` monomial (`Claim 22`, `[LhoteMS19-P2-2]`). -/
def sPlusBulletBlank (A : Type) [DecidableEq A] (S : FinSemigroup) :
    Monomial (Prod (Option A) (DelimTag S)) where
  factors := [optStateFactor A S true, optStateFactor A S false, bulletFactor A S, blankStarFactor A S]
  hasSingle := Exists.intro _ (And.intro List.mem_cons_self rfl)

/-- Symmetric `(A/blank)^* * {(bullet, bullet)} * (A/S)^+` monomial (`Claim 22`). -/
def blankBulletSPlus (A : Type) [DecidableEq A] (S : FinSemigroup) :
    Monomial (Prod (Option A) (DelimTag S)) where
  factors := [blankStarFactor A S, bulletFactor A S, optStateFactor A S true, optStateFactor A S false]
  hasSingle := Exists.intro _ (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) rfl)

/-- Lifting an `(A x S)` monomial factor to `Option A x DelimTag S`. -/
def liftOptFactor (A : Type) (S : FinSemigroup) (F : MonomialFactor (Prod A S.carrier)) :
    MonomialFactor (Prod (Option A) (DelimTag S)) where
  pred := fun c => match c.1, c.2 with | some a, Sum.inl s => F.pred (a, s) | _, _ => False
  dec := by
    intro c; cases c with | mk c1 c2 => cases c1 with
    | none => exact isFalse (fun h => h)
    | some a => cases c2 with
      | inl s => haveI := F.dec; exact inferInstance
      | inr _ => exact isFalse (fun h => h)
  single := F.single

/-- Lifting a monomial `M` to the left side of `(bullet, bullet)` for `R_1'`. -/
def liftMonoR1 (A : Type) [DecidableEq A] (S : FinSemigroup) (M : Monomial (Prod A S.carrier)) :
    Monomial (Prod (Option A) (DelimTag S)) where
  factors := M.factors.map (liftOptFactor A S) ++ [bulletFactor A S, blankStarFactor A S]
  hasSingle := Exists.intro _ (And.intro (List.mem_append_right _ List.mem_cons_self) rfl)

/-- Lifting a monomial `M` to the right side of `(bullet, bullet)` for `R_2'`. -/
def liftMonoR2 (A : Type) [DecidableEq A] (S : FinSemigroup) (M : Monomial (Prod A S.carrier)) :
    Monomial (Prod (Option A) (DelimTag S)) where
  factors := [blankStarFactor A S, bulletFactor A S] ++ M.factors.map (liftOptFactor A S)
  hasSingle := Exists.intro _ (And.intro (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl)

/-- Unique split of two words around a unique `(none, b)` delimiter. -/
theorem split_at_bullet_eq {X Y : Type} (b : Y) :
    forall (x1 x2 y1 y2 : List (Prod (Option X) Y)),
      (forall c, Membership.mem x1 c -> Not (c.1 = none)) ->
      (forall c, Membership.mem x2 c -> Not (c.1 = none)) ->
      x1 ++ [(none, b)] ++ y1 = x2 ++ [(none, b)] ++ y2 -> x1 = x2 /\ y1 = y2
  | [], [], _, _, _, _, heq => by simp at heq; exact And.intro rfl heq
  | [], c :: _, _, _, _, hx2, heq => by
      simp at heq; exact False.elim (hx2 c List.mem_cons_self (congrArg Prod.fst heq.1).symm)
  | c :: _, [], _, _, hx1, _, heq => by
      simp at heq; exact False.elim (hx1 c List.mem_cons_self (congrArg Prod.fst heq.1))
  | c1 :: xs1, c2 :: xs2, y1, y2, hx1, hx2, heq => by
      simp only [List.cons_append, List.cons.injEq] at heq
      have ihr := split_at_bullet_eq b xs1 xs2 y1 y2
        (fun c hc => hx1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => hx2 c (List.mem_cons_of_mem _ hc)) heq.2
      exact And.intro (by rw [heq.1, ihr.1]) ihr.2

/-- Injectivity of `liftStateWord A S`. -/
theorem liftStateWord_inj {A : Type} {S : FinSemigroup} :
    forall {u1 u2 : List (Prod A S.carrier)},
      liftStateWord A S u1 = liftStateWord A S u2 -> u1 = u2 := by
  intro u1 u2 h
  have hm : u1.map (thmIota A S) = u2.map (thmIota A S) :=
    list_map_inj (fun x y heq => by
      have h1 := Option.some.inj (Prod.mk.inj heq).1
      exact Prod.ext h1 (Prod.mk.inj heq).2) h
  exact list_map_inj (fun x y heq => by
    have h1 := (Prod.mk.inj heq).1
    have h2 := Sum.inl.inj (Prod.mk.inj heq).2
    exact Prod.ext h1 h2) hm

/-- Every letter in `liftStateWord A S u` and `blankWord (thmBlank S) v` has `c.1 != none`. -/
theorem liftStateWord_ne_none {A : Type} {S : FinSemigroup} (u : List (Prod A S.carrier)) :
    forall c, Membership.mem (liftStateWord A S u) c -> Not (c.1 = none) := fun c hc hn => by
  simp only [liftStateWord, liftWordSome, List.mem_map] at hc
  cases hc with | intro x hx => rw [<- hx.2] at hn; cases hn

/-- Every letter in `blankWord (thmBlank S) v` has `c.1 != none`. -/
theorem blankWord_ne_none {A : Type} {S : FinSemigroup} (v : List A) :
    forall c, Membership.mem (blankWord (thmBlank S) v) c -> Not (c.1 = none) := fun c hc hn => by
  simp only [blankWord, List.mem_map] at hc
  cases hc with | intro a ha => rw [<- ha.2] at hn; cases hn

/-- Factor lifting equivalence between `factorMem F u` and `factorMem (liftOptFactor F) z`. -/
theorem factorMem_liftOpt_iff {A : Type} (S : FinSemigroup) (F : MonomialFactor (Prod A S.carrier))
    (z : List (Prod (Option A) (DelimTag S))) :
    factorMem (liftOptFactor A S F) z <->
      Exists fun u : List (Prod A S.carrier) => z = liftStateWord A S u /\ factorMem F u := by
  cases hs : F.single with
  | true =>
    simp only [factorMem, liftOptFactor, hs, ite_true]; constructor
    . intro h; cases h with | intro c hc => cases c with | mk c1 c2 => cases c1 with
      | none => exact False.elim hc.1
      | some a => cases c2 with
        | inr _ => exact False.elim hc.1
        | inl s => exact Exists.intro [(a, s)] (And.intro hc.2 (Exists.intro (a, s) (And.intro hc.1 rfl)))
    . intro h; cases h with | intro u hu => cases hu.2 with | intro x hx =>
      rw [hx.2] at hu; exact Exists.intro (some x.1, Sum.inl x.2) (And.intro hx.1 hu.1)
  | false =>
    simp only [factorMem, liftOptFactor, hs]; constructor
    . intro hall; induction z with
      | nil => exact Exists.intro [] (And.intro rfl (fun _ h => absurd h List.not_mem_nil))
      | cons c cs ih =>
        match ih (fun y hy => hall y (List.mem_cons_of_mem _ hy)) with
        | Exists.intro u (And.intro hu hfu) =>
          have hc := hall c List.mem_cons_self; cases c with | mk c1 c2 => cases c1 with
          | none => exact False.elim hc
          | some a => cases c2 with
            | inr _ => exact False.elim hc
            | inl s =>
              refine Exists.intro ((a, s) :: u) (And.intro (by rw [hu]; rfl) (fun y hy => ?_))
              rcases List.mem_cons.mp hy with rfl | hy'; exact hc; exact hfu y hy'
    . intro h
      cases h with
      | intro u hu =>
          intro c hc
          simp only [hu.1, liftStateWord, liftWordSome, thmIota, List.mem_map] at hc
          cases hc with | intro p hp => cases hp.1 with | intro x hx =>
          rw [<- hp.2, <- hx.2]; exact hu.2 x hx.1

/-- Lifting `InMonomial` along `liftOptFactor`. -/
theorem inMonomial_liftOpt_iff {A : Type} (S : FinSemigroup) :
    forall (Fs : List (MonomialFactor (Prod A S.carrier))) (z : List (Prod (Option A) (DelimTag S))),
      InMonomial (Fs.map (liftOptFactor A S)) z <->
        Exists fun u : List (Prod A S.carrier) => z = liftStateWord A S u /\ InMonomial Fs u
  | [], z => Iff.intro (fun hw => Exists.intro [] (And.intro hw rfl))
      (fun h => by cases h with | intro u hu => rw [hu.2] at hu; exact hu.1)
  | F :: Fs, z => by
      have ih := inMonomial_liftOpt_iff S Fs; constructor
      . intro h; cases h with | intro u1 h1 => cases h1 with | intro u2 hu =>
        cases (factorMem_liftOpt_iff S F u1).mp hu.2.1 with | intro v1 hv1 =>
        cases (ih u2).mp hu.2.2 with | intro v2 hv2 =>
        exact Exists.intro (v1 ++ v2) (And.intro
          (by rw [hu.1, hv1.1, hv2.1]; simp [liftStateWord, liftWordSome, List.map_append])
          (Exists.intro v1 (Exists.intro v2 (And.intro rfl (And.intro hv1.2 hv2.2)))))
      . intro h; cases h with | intro u hu => cases hu.2 with | intro v1 h1 => cases h1 with | intro v2 hv =>
        refine Exists.intro (liftStateWord A S v1) (Exists.intro (liftStateWord A S v2) (And.intro
          (by rw [hu.1, hv.1]; simp [liftStateWord, liftWordSome, List.map_append])
          (And.intro ((factorMem_liftOpt_iff S F _).mpr (Exists.intro v1 (And.intro rfl hv.2.1)))
            ((ih _).mpr (Exists.intro v2 (And.intro rfl hv.2.2))))))

/-- Positive state prefix `[optStateOne, optStateStar]` iff nonempty `liftStateWord`. -/
theorem inMonomial_optStatePlus_iff {A : Type} (S : FinSemigroup)
    (z : List (Prod (Option A) (DelimTag S))) :
    InMonomial [optStateFactor A S true, optStateFactor A S false] z <->
      Exists fun u : List (Prod A S.carrier) => Not (u = []) /\ z = liftStateWord A S u := by
  have heq : [optStateFactor A S true, optStateFactor A S false] =
      ([ { pred := fun _ => True, dec := inferInstance, single := true },
         { pred := fun _ => True, dec := inferInstance, single := false } ] :
        List (MonomialFactor (Prod A S.carrier))).map (liftOptFactor A S) := by
    simp [optStateFactor, liftOptFactor]
  rw [heq, inMonomial_liftOpt_iff]; constructor
  . intro h; cases h with | intro u hu =>
    cases u with
    | nil => cases hu.2 with | intro w1 hw => cases hw with | intro _ hw2 =>
      cases hw2.2.1 with | intro x hx => rw [hx.2] at hw2; cases hw2.1
    | cons _ _ => exact Exists.intro _ (And.intro (fun hn => by cases hn) hu.1)
  . intro h; cases h with | intro u hu => cases u with
    | nil => exact False.elim (hu.1 rfl)
    | cons x xs =>
      exact Exists.intro (x :: xs) (And.intro hu.2 (Exists.intro [x] (Exists.intro xs
        (And.intro rfl (And.intro (Exists.intro x (And.intro trivial rfl))
          (Exists.intro xs (Exists.intro [] (And.intro (List.append_nil xs).symm
            (And.intro (fun _ _ => trivial) rfl)))))))))

/-- Blank star factor characterization via `blankWord`. -/
theorem all_blankStar_iff {A : Type} (S : FinSemigroup) :
    forall z : List (Prod (Option A) (DelimTag S)),
      (forall c, Membership.mem z c -> (blankStarFactor A S).pred c) <->
        Exists fun v : List A => z = blankWord (thmBlank S) v
  | [] => Iff.intro (fun _ => Exists.intro [] rfl) (fun _ _ h => absurd h List.not_mem_nil)
  | c :: cs => by
      have ih := all_blankStar_iff S cs; constructor
      . intro hall; cases (ih.mp (fun x hx => hall x (List.mem_cons_of_mem _ hx))) with | intro vs hvs =>
        have hc := hall c List.mem_cons_self; cases c with | mk c1 c2 => cases c1 with
        | none => exact False.elim hc
        | some a => cases c2 with
          | inl _ => exact False.elim hc
          | inr b => cases b with
            | true => exact False.elim hc
            | false => exact Exists.intro (a :: vs) (by simp [blankWord, thmBlank, hvs])
      . intro h
        cases h with
        | intro v hv =>
            intro x hx
            rw [hv] at hx; simp only [blankWord, thmBlank, List.mem_map] at hx
            cases hx with | intro a ha => rw [<- ha.2]; exact trivial

/-- Exact word decomposition of `sPlusBulletBlank`. -/
theorem mem_sPlusBulletBlank_iff {A : Type} [DecidableEq A] (S : FinSemigroup)
    (z : List (Prod (Option A) (DelimTag S))) :
    (monomialLang (sPlusBulletBlank A S)).mem z <->
      Exists fun u : List (Prod A S.carrier) => Exists fun v : List A =>
        Not (u = []) /\ z = liftStateWord A S u ++ [(none, thmBullet S)] ++ blankWord (thmBlank S) v := by
  have hconc : (sPlusBulletBlank A S).factors =
      [optStateFactor A S true, optStateFactor A S false] ++ [bulletFactor A S, blankStarFactor A S] := rfl
  simp only [monomialLang, hconc, inMonomial_append, inMonomial_optStatePlus_iff]; constructor
  . intro h; cases h with | intro u1 hu1 => cases hu1 with | intro u2 hu2 =>
    cases hu2.2.1 with | intro u hu =>
    cases (inMonomial_single_cons _ rfl _ u2).mp hu2.2.2 with | intro b hb => cases hb with | intro v hv =>
    match hv.2.2 with
    | Exists.intro w1 (Exists.intro w2 hw2) =>
    have hw1' := hw2.1; rw [hw2.2.2, List.append_nil] at hw1'
    cases (all_blankStar_iff S w1).mp hw2.2.1 with | intro v' hv' =>
    exact Exists.intro u (Exists.intro v' (And.intro hu.1
      (by rw [hu2.1, hu.2, hv.1, hv.2.1, hw1', hv']; simp [List.append_assoc])))
  . intro h; cases h with | intro u hu => cases hu with | intro v hv =>
    refine Exists.intro (liftStateWord A S u) (Exists.intro ([(none, thmBullet S)] ++ blankWord (thmBlank S) v)
      (And.intro (by rw [hv.2, List.append_assoc]) (And.intro (Exists.intro u (And.intro hv.1 rfl)) ?_)))
    exact (inMonomial_single_cons _ rfl _ _).mpr (Exists.intro (none, thmBullet S)
      (Exists.intro (blankWord (thmBlank S) v) (And.intro rfl (And.intro rfl
        (Exists.intro (blankWord (thmBlank S) v) (Exists.intro [] (And.intro (List.append_nil _).symm
          (And.intro ((all_blankStar_iff S _).mpr (Exists.intro v rfl)) rfl))))))))

/-- Exact word decomposition of `blankBulletSPlus`. -/
theorem mem_blankBulletSPlus_iff {A : Type} [DecidableEq A] (S : FinSemigroup)
    (z : List (Prod (Option A) (DelimTag S))) :
    (monomialLang (blankBulletSPlus A S)).mem z <->
      Exists fun v : List A => Exists fun u : List (Prod A S.carrier) =>
        Not (u = []) /\ z = blankWord (thmBlank S) v ++ [(none, thmBullet S)] ++ liftStateWord A S u := by
  have hconc : (blankBulletSPlus A S).factors =
      [blankStarFactor A S, bulletFactor A S] ++ [optStateFactor A S true, optStateFactor A S false] := rfl
  simp only [monomialLang, hconc, inMonomial_append, inMonomial_optStatePlus_iff]; constructor
  . intro h; cases h with | intro u1 hu1 => cases hu1 with | intro u2 hu2 =>
    cases hu2.2.2 with | intro u hu =>
    match hu2.2.1 with
    | Exists.intro w1 (Exists.intro w2 hw2) =>
    cases (inMonomial_single_cons _ rfl _ w2).mp hw2.2.2 with | intro b hb => cases hb with | intro t ht =>
    rw [ht.2.2] at ht; rw [ht.1, ht.2.1] at hw2
    cases (all_blankStar_iff S w1).mp hw2.2.1 with | intro v hv =>
    exact Exists.intro v (Exists.intro u (And.intro hu.1
      (by rw [hu2.1, hw2.1, hv, hu.2, List.append_assoc])))
  . intro h; cases h with | intro v hv => cases hv with | intro u hu =>
    refine Exists.intro (blankWord (thmBlank S) v ++ [(none, thmBullet S)]) (Exists.intro (liftStateWord A S u)
      (And.intro (by rw [hu.2]) (And.intro ?_ (Exists.intro u (And.intro hu.1 rfl)))))
    exact Exists.intro (blankWord (thmBlank S) v) (Exists.intro [(none, thmBullet S)] (And.intro rfl
      (And.intro ((all_blankStar_iff S _).mpr (Exists.intro v rfl))
        ((inMonomial_single_cons _ rfl _ _).mpr (Exists.intro (none, thmBullet S) (Exists.intro []
          (And.intro rfl (And.intro rfl rfl))))))))

/-- **`Claim 22` (`LhoteMS19`, `[LhoteMS19-P2-2]`):** Exact `(A/S)^+` characterizations of `R1`, `R2`. -/
theorem claim22_factR1_eq {A : Type} [DecidableEq A] [FinType A] (S : FinSemigroup)
    (alpha : A -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T] :
    factR1 (thmBullet S) (thmBlank S) (embedLang (thmIota A S) (evalRel S alpha T)) =
      interLang (monomialLang (sPlusBulletBlank A S))
        (complLang (polyLang ((polyW A S alpha T).map (liftMonoR1 A S)))) := by
  letI := S.decEq; letI := S.fin
  apply PosLang.ext; intro z; simp only [factR1, interLang, complLang]; constructor
  . intro h; cases h with | intro u' hu' => cases hu' with | intro v hv =>
    cases hv.1 with | intro u hu =>
    have hsp : (monomialLang (sPlusBulletBlank A S)).mem z :=
      (mem_sPlusBulletBlank_iff S z).mpr (Exists.intro u (Exists.intro v
        (And.intro (evalRel S alpha T |>.nonempty hu.2) (by rw [hv.2, <- hu.1]; rfl))))
    refine And.intro hsp (And.intro ((monomialLang _).nonempty hsp) (fun hp => ?_))
    rw [mem_polyLang_iff] at hp; cases hp with | intro M' hM' =>
    simp only [List.mem_map] at hM'; cases hM'.1 with | intro M hM =>
    have hm : InMonomial (liftMonoR1 A S M).factors z := by rw [<- hM.2] at hM'; exact hM'.2
    simp only [liftMonoR1, inMonomial_append] at hm
    cases hm with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
    cases (inMonomial_liftOpt_iff S M.factors z1).mp hz2.2.1 with | intro u2 hu2 =>
    cases (inMonomial_single_cons _ rfl _ z2).mp hz2.2.2 with | intro b hb => cases hb with | intro z3 hz3 =>
    match hz3.2.2 with
    | Exists.intro w1 (Exists.intro w2 hw2) =>
    have hw1' := hw2.1; rw [hw2.2.2, List.append_nil] at hw1'
    cases (all_blankStar_iff S w1).mp hw2.2.1 with | intro v2 hv2 =>
    have heq : liftStateWord A S u ++ [(none, thmBullet S)] ++ blankWord (thmBlank S) v =
        liftStateWord A S u2 ++ [(none, thmBullet S)] ++ blankWord (thmBlank S) v2 := by
      change liftWordSome (u.map (thmIota A S)) ++ [(none, thmBullet S)] ++ blankWord (thmBlank S) v = _
      rw [hu.1, <- hv.2, hz2.1, hu2.1, hz3.1, hz3.2.1, hw1', hv2]
      simp only [List.append_assoc, List.singleton_append]
    have hsp2 := split_at_bullet_eq (thmBullet S) _ _ _ _ (liftStateWord_ne_none u) (liftStateWord_ne_none u2) heq
    have hu_eq : u = u2 := liftStateWord_inj hsp2.1
    rw [<- hu_eq] at hu2
    have hcl : (complLang (polyLang (polyW A S alpha T))).mem u := by rw [claim21_compl_polyW S alpha T]; exact hu.2
    exact hcl.2 ((mem_polyLang_iff _ u).mpr (Exists.intro M (And.intro hM.1 hu2.2)))
  . intro h
    cases (mem_sPlusBulletBlank_iff S z).mp h.1 with | intro u hu => cases hu with | intro v hv =>
    have hev : (evalRel S alpha T).mem u := by
      rw [<- claim21_compl_polyW S alpha T]; refine And.intro hv.1 (fun hp => h.2.2 ?_)
      rw [mem_polyLang_iff] at hp |-; cases hp with | intro M hM =>
      refine Exists.intro (liftMonoR1 A S M) (And.intro (List.mem_map.mpr (Exists.intro M (And.intro hM.1 rfl))) ?_)
      change InMonomial (M.factors.map (liftOptFactor A S) ++ [bulletFactor A S, blankStarFactor A S]) z
      rw [inMonomial_append]
      exact Exists.intro (liftStateWord A S u) (Exists.intro ([(none, thmBullet S)] ++ blankWord (thmBlank S) v)
        (And.intro (by rw [hv.2, List.append_assoc])
          (And.intro ((inMonomial_liftOpt_iff S M.factors _).mpr (Exists.intro u (And.intro rfl hM.2)))
            ((inMonomial_single_cons _ rfl _ _).mpr (Exists.intro (none, thmBullet S)
              (Exists.intro (blankWord (thmBlank S) v) (And.intro rfl (And.intro rfl
                (Exists.intro (blankWord (thmBlank S) v) (Exists.intro [] (And.intro (List.append_nil _).symm
                  (And.intro ((all_blankStar_iff S _).mpr (Exists.intro v rfl)) rfl))))))))))))
    exact Exists.intro (u.map (thmIota A S)) (Exists.intro v (And.intro (Exists.intro u (And.intro rfl hev)) hv.2))

/-- Symmetric `Claim 22` characterization of `factR2`. -/
theorem claim22_factR2_eq {A : Type} [DecidableEq A] [FinType A] (S : FinSemigroup)
    (alpha : A -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T] :
    factR2 (thmBullet S) (thmBlank S) (embedLang (thmIota A S) (evalRel S alpha T)) =
      interLang (monomialLang (blankBulletSPlus A S))
        (complLang (polyLang ((polyW A S alpha T).map (liftMonoR2 A S)))) := by
  letI := S.decEq; letI := S.fin
  apply PosLang.ext; intro z; simp only [factR2, interLang, complLang]; constructor
  . intro h; cases h with | intro v hv => cases hv with | intro u' hu' =>
    cases hu'.1 with | intro u hu =>
    have hsp : (monomialLang (blankBulletSPlus A S)).mem z :=
      (mem_blankBulletSPlus_iff S z).mpr (Exists.intro v (Exists.intro u
        (And.intro (evalRel S alpha T |>.nonempty hu.2) (by rw [hu'.2, <- hu.1]; rfl))))
    refine And.intro hsp (And.intro ((monomialLang _).nonempty hsp) (fun hp => ?_))
    rw [mem_polyLang_iff] at hp; cases hp with | intro M' hM' =>
    simp only [List.mem_map] at hM'; cases hM'.1 with | intro M hM =>
    have hm : InMonomial (liftMonoR2 A S M).factors z := by rw [<- hM.2] at hM'; exact hM'.2
    simp only [liftMonoR2, inMonomial_append] at hm
    cases hm with | intro z1 hz1 => cases hz1 with | intro z2 hz2 =>
    match hz2.2.1 with
    | Exists.intro w1 (Exists.intro w2 hw2) =>
      cases (inMonomial_single_cons _ rfl _ w2).mp hw2.2.2 with | intro b hb => cases hb with | intro t ht =>
      rw [ht.2.2] at ht; rw [ht.1, ht.2.1] at hw2
      cases (all_blankStar_iff S w1).mp hw2.2.1 with | intro v2 hv2 =>
      cases (inMonomial_liftOpt_iff S M.factors z2).mp hz2.2.2 with | intro u2 hu2 =>
      have heq : blankWord (thmBlank S) v ++ [(none, thmBullet S)] ++ liftStateWord A S u =
          blankWord (thmBlank S) v2 ++ [(none, thmBullet S)] ++ liftStateWord A S u2 := by
        change blankWord (thmBlank S) v ++ [(none, thmBullet S)] ++ liftWordSome (u.map (thmIota A S)) = _
        rw [hu.1, <- hu'.2, hz2.1, hw2.1, hv2, hu2.1]
      have hsp2 := split_at_bullet_eq (thmBullet S) _ _ _ _ (blankWord_ne_none v) (blankWord_ne_none v2) heq
      have hu_eq : u = u2 := liftStateWord_inj hsp2.2
      rw [<- hu_eq] at hu2
      have hcl : (complLang (polyLang (polyW A S alpha T))).mem u := by rw [claim21_compl_polyW S alpha T]; exact hu.2
      exact hcl.2 ((mem_polyLang_iff _ u).mpr (Exists.intro M (And.intro hM.1 hu2.2)))
  . intro h
    cases (mem_blankBulletSPlus_iff S z).mp h.1 with | intro v hv => cases hv with | intro u hu =>
    have hev : (evalRel S alpha T).mem u := by
      rw [<- claim21_compl_polyW S alpha T]; refine And.intro hu.1 (fun hp => h.2.2 ?_)
      rw [mem_polyLang_iff] at hp |-; cases hp with | intro M hM =>
      refine Exists.intro (liftMonoR2 A S M) (And.intro (List.mem_map.mpr (Exists.intro M (And.intro hM.1 rfl))) ?_)
      change InMonomial ([blankStarFactor A S, bulletFactor A S] ++ M.factors.map (liftOptFactor A S)) z
      rw [inMonomial_append]
      exact Exists.intro (blankWord (thmBlank S) v ++ [(none, thmBullet S)]) (Exists.intro (liftStateWord A S u)
        (And.intro hu.2 (And.intro (Exists.intro (blankWord (thmBlank S) v) (Exists.intro [(none, thmBullet S)]
          (And.intro rfl (And.intro ((all_blankStar_iff S _).mpr (Exists.intro v rfl))
            ((inMonomial_single_cons _ rfl _ _).mpr (Exists.intro (none, thmBullet S) (Exists.intro []
              (And.intro rfl (And.intro rfl rfl)))))))))
          ((inMonomial_liftOpt_iff S M.factors _).mpr (Exists.intro u (And.intro rfl hM.2))))))
    exact Exists.intro v (Exists.intro (u.map (thmIota A S)) (And.intro (Exists.intro u (And.intro rfl hev)) hu.2))

/-- Any regular positive language lies in `Rec V` when `Rec V` is self-uniformisable (`Theorem 2`). -/
theorem lhoteMS19_thm2 {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A : Type} [DecidableEq A] [FinType A] (L : PosLang A) (hreg : IsRegular L) : Rec V L := by
  match hreg with
  | Exists.intro S (Exists.intro alpha (Exists.intro T hrec)) =>
    letI := S.decEq; letI := S.fin; letI : DecidablePred T := fun _ => Classical.propDecidable _
    let E' := embedLang (thmIota A S) (evalRel S alpha T)
    have hnb : forall z, E'.mem z -> Not (z.map Prod.snd = List.replicate z.length (thmBlank S)) := by
      intro z hz hrep; cases hz with | intro u hu =>
      cases u with
      | nil => exact (evalRel S alpha T).nonempty hu.2 rfl
      | cons x xs =>
        rw [<- hu.1] at hrep
        simp only [List.map_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at hrep
        cases hrep.1
    have hR1 : Rec V (factR1 (thmBullet S) (thmBlank S) E') := by
      rw [claim22_factR1_eq S alpha T]
      exact rec_interLang hPV (lemma18_monomial_rec hPV hV hunif (sPlusBulletBlank A S))
        (rec_complLang (lemma18_poly_rec hPV hV hunif ((polyW A S alpha T).map (liftMonoR1 A S))))
    have hR2 : Rec V (factR2 (thmBullet S) (thmBlank S) E') := by
      rw [claim22_factR2_eq S alpha T]
      exact rec_interLang hPV (lemma18_monomial_rec hPV hV hunif (blankBulletSPlus A S))
        (rec_complLang (lemma18_poly_rec hPV hV hunif ((polyW A S alpha T).map (liftMonoR2 A S))))
    have hproj := fact16_proj_in_rec hunif (thmBullet S) (thmBlank S) E' hnb (rec_unionLang hPV hR1 hR2)
    refine rec_of_ext (fun w => ?_) hproj
    have hEeq : projLang E' = L := by
      have hp : projLang E' = projLang (evalRel S alpha T) := by
        apply PosLang.ext; intro v; simp only [projLang, E', embedLang]; constructor
        . intro h; cases h with | intro z hz => cases hz.1 with | intro u hu =>
          exact Exists.intro u (And.intro hu.2 (by rw [<- hz.2, <- hu.1]; simp [thmIota]))
        . intro h; cases h with | intro u hu =>
          exact Exists.intro (u.map (thmIota A S))
            (And.intro (Exists.intro u (And.intro rfl hu.1))
              (by
                have hcomp : Function.comp Prod.fst (thmIota A S) = Prod.fst := rfl
                rw [List.map_map, hcomp]; exact hu.2))
      rw [hp]; exact claim20_proj_evalRel S alpha T L hrec
    rw [hEeq]

/-- **Theorem 2 (`LhoteMS19`, Complete Bidirectional Equivalence):**
    A nonempty pseudo-variety `V` satisfies `SelfUniformisable (Rec V)` iff `Rec V = REG`. -/
theorem lhoteMS19_thm2_iff {V : FinSemigroup -> Prop} (hPV : PseudoVariety V) (hV : Exists fun S => V S) :
    SelfUniformisable (Rec V) <->
      (forall {A : Type} [DecidableEq A] [FinType A] (L : PosLang A), Rec V L <-> IsRegular L) := by
  constructor
  . intro hunif A _ _ L; constructor
    . intro h
      cases h with | intro S hS => cases hS.2 with | intro a ha => cases ha with | intro T hr =>
      exact Exists.intro S (Exists.intro a (Exists.intro T hr))
    . intro hr; exact lhoteMS19_thm2 hPV hV hunif L hr
  . intro hiff A B _ _ _ _ R hR
    cases reg_selfUniformisable R ((hiff R).mp hR) with
    | intro F hF => exact Exists.intro F (And.intro ((hiff F).mpr hF.1) hF.2)

/-! ## Section 4: Adversarial Controls `[LhoteMS19-P2-1..5]` and Master Atlas -/

/-- All-blank witness relation `{[((), false)]}` over `Unit x Bool` violating `Fact 16`'s guard. -/
def p21BlankRel : PosLang (Prod Unit Bool) where
  mem := fun z => z = [((), false)]
  nonempty := fun h hw => by subst hw; cases h

/-- Non-blank witness relation `{[((), true)]}` over `Unit x Bool` satisfying `Fact 16`'s guard. -/
def p21NonblankRel : PosLang (Prod Unit Bool) where
  mem := fun z => z = [((), true)]
  nonempty := fun h hw => by subst hw; cases h

/-- **`[LhoteMS19-P2-1]` Control:** dropping `hnonblank` from `Fact 16` lets `R1` and `R2` collide,
    whereas enforcing `hnonblank` keeps `factR1` and `factR2` strictly disjoint. -/
theorem p2_1_fact16_nonblank_control :
    (Not (forall z, p21BlankRel.mem z -> Not (z.map Prod.snd = List.replicate z.length false))) /\
    (Exists fun z => (factR1 true false p21BlankRel).mem z /\ (factR2 true false p21BlankRel).mem z) /\
    (forall z, p21NonblankRel.mem z -> Not (z.map Prod.snd = List.replicate z.length false)) /\
    (forall z, Not ((factR1 true false p21NonblankRel).mem z /\
      (factR2 true false p21NonblankRel).mem z)) := by
  refine And.intro (fun h => h [((), false)] rfl rfl) (And.intro ?_ (And.intro ?_ ?_))
  . refine Exists.intro [(some (), false), (none, true), (some (), false)] (And.intro ?_ ?_)
    . exact Exists.intro [((), false)] (Exists.intro [()] (And.intro rfl rfl))
    . exact Exists.intro [()] (Exists.intro [((), false)] (And.intro rfl rfl))
  . intro z hz heq; subst hz; simp at heq
  . intro z h
    match h.1, h.2 with
    | Exists.intro u1 (Exists.intro v1 (And.intro hu1 hz1)),
      Exists.intro v2 (Exists.intro u2 (And.intro hu2 hz2)) =>
      have heq : (u1.map Prod.fst).map some ++ [none] ++ v1.map some =
          v2.map some ++ [none] ++ (u2.map Prod.fst).map some := by
        have hfst := congrArg (List.map Prod.fst) (hz1.symm.trans hz2)
        simpa [List.map_append, liftWordSome_map_fst, blankWord_map_fst] using hfst
      have hsp := split_none_unique (u1.map Prod.fst) v2 v1 (u2.map Prod.fst) heq
      have hv2 : v2 = [()] := by rw [<- hsp.1, hu1]; rfl
      have hv1 : v1 = [()] := by rw [hsp.2, hu2]; rfl
      have hbad := hz1.symm.trans hz2
      rw [hu1, hu2, hv1, hv2] at hbad
      cases hbad

/-- Naive `(A/S)^* * {(bullet, bullet)} * (A/blank)^*` monomial without the `+` prefix guard. -/
def starBulletBlank (A : Type) [DecidableEq A] (S : FinSemigroup) :
    Monomial (Prod (Option A) (DelimTag S)) where
  factors := [optStateFactor A S false, bulletFactor A S, blankStarFactor A S]
  hasSingle := Exists.intro _ (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) rfl)

/-- **`[LhoteMS19-P2-2]` Control:** replacing `(A/S)^+` by `(A/S)^*` in `Claim 22` admits the
    bullet-only word `[(none, thmBullet S)]`, whereas `sPlusBulletBlank` and `factR1` reject it. -/
theorem p2_2_claim22_empty_prefix_control (S : FinSemigroup)
    (alpha : Unit -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T] :
    (monomialLang (starBulletBlank Unit S)).mem [(none, thmBullet S)] /\
    Not ((monomialLang (sPlusBulletBlank Unit S)).mem [(none, thmBullet S)]) /\
    Not ((factR1 (thmBullet S) (thmBlank S)
      (embedLang (thmIota Unit S) (evalRel S alpha T))).mem [(none, thmBullet S)]) := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact Exists.intro [] (Exists.intro [(none, thmBullet S)]
      (And.intro rfl (And.intro (fun _ h => absurd h List.not_mem_nil)
        (Exists.intro [(none, thmBullet S)] (Exists.intro []
          (And.intro rfl (And.intro (Exists.intro (none, thmBullet S) (And.intro rfl rfl))
            (Exists.intro [] (Exists.intro [] (And.intro rfl
              (And.intro (fun _ h => absurd h List.not_mem_nil) rfl)))))))))))
  . intro h
    match (mem_sPlusBulletBlank_iff S [(none, thmBullet S)]).mp h with
    | Exists.intro u (Exists.intro v (And.intro hu hzeq)) =>
      cases u with
      | nil => exact hu rfl
      | cons x xs =>
        have hlen := congrArg List.length hzeq
        simp [liftStateWord, liftWordSome, blankWord] at hlen
  . rw [claim22_factR1_eq S alpha T]
    intro h
    match (mem_sPlusBulletBlank_iff S [(none, thmBullet S)]).mp h.1 with
    | Exists.intro u (Exists.intro v (And.intro hu hzeq)) =>
      cases u with
      | nil => exact hu rfl
      | cons x xs =>
        have hlen := congrArg List.length hzeq
        simp [liftStateWord, liftWordSome, blankWord] at hlen

/-- **`[LhoteMS19-P2-3]` Control:** `thm3_ramsey_n2_padded` yields nonempty outer pieces `z0, z3`
    at `>= thm3Bound S + 2` (so `length >= 4`), whereas words of length `<= 3` fail 4-way splits. -/
theorem p2_3_lemma6_padding_control (S : FinSemigroup) :
    (forall {A : Type} (alpha : A -> S.carrier) (w : List A),
      thm3Bound S + 2 <= w.length ->
      Exists fun z0 => Exists fun w0 => Exists fun w1 => Exists fun z3 => Exists fun e =>
        S.mul e e = e /\ Not (z0 = []) /\ Not (w0 = []) /\ Not (w1 = []) /\ Not (z3 = []) /\
        evalOpt S alpha w0 = some e /\ evalOpt S alpha w1 = some e /\
        w = z0 ++ w0 ++ w1 ++ z3 /\ 4 <= w.length) /\
    (forall w : List Unit, w.length <= 3 ->
      Not (Exists fun z0 => Exists fun w0 => Exists fun w1 => Exists fun z3 : List Unit =>
        Not (z0 = []) /\ Not (w0 = []) /\ Not (w1 = []) /\ Not (z3 = []) /\
        w = z0 ++ w0 ++ w1 ++ z3)) := by
  constructor
  . intro A alpha w hlen
    match thm3_ramsey_n2_padded S alpha w hlen with
    | Exists.intro z0 (Exists.intro w0 (Exists.intro w1 (Exists.intro z3 (Exists.intro e h)))) =>
      have hl4 : 4 <= w.length := by
        have hsp := congrArg List.length h.2.2.2.2.2.2.2
        match z0, w0, w1, z3 with
        | _ :: _, _ :: _, _ :: _, _ :: _ =>
          simp only [List.length_cons, List.length_append] at hsp; omega
        | [], _, _, _ => exact absurd rfl h.2.1
        | _, [], _, _ => exact absurd rfl h.2.2.1
        | _, _, [], _ => exact absurd rfl h.2.2.2.1
        | _, _, _, [] => exact absurd rfl h.2.2.2.2.1
      refine Exists.intro z0 (Exists.intro w0 (Exists.intro w1 (Exists.intro z3 (Exists.intro e ?_))))
      exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1
        (And.intro h.2.2.2.2.1 (And.intro h.2.2.2.2.2.1
          (And.intro h.2.2.2.2.2.2.1 (And.intro h.2.2.2.2.2.2.2 hl4)))))))
  . intro w hle h
    match h with
    | Exists.intro z0 (Exists.intro w0 (Exists.intro w1 (Exists.intro z3
        (And.intro hz0 (And.intro hw0 (And.intro hw1 (And.intro hz3 heq))))))) =>
      have hsp := congrArg List.length heq
      match z0, w0, w1, z3 with
      | _ :: _, _ :: _, _ :: _, _ :: _ =>
        simp only [List.length_cons, List.length_append] at hsp; omega
      | [], _, _, _ => exact absurd rfl hz0
      | _, [], _, _ => exact absurd rfl hw0
      | _, _, [], _ => exact absurd rfl hw1
      | _, _, _, [] => exact absurd rfl hz3

/-- **`[LhoteMS19-P2-4]` Control:** `lemma8_empty_alphabet_guard` embeds empty-alphabet
    languages into `Rec V` even when inhabited `A2` admits no backward retraction `A2 -> Empty`. -/
theorem p2_4_lemma8_empty_guard_control {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V))
    {A2 : Type} [DecidableEq A2] [FinType A2] (a2 : A2) (L1 : PosLang Empty) :
    (forall S, V S -> Rec V L1) /\
    Rec V (embedLang (@Empty.elim A2) L1) /\
    Not (Exists fun _ : A2 -> Empty => True) := by
  refine And.intro (fun S hVS => ?_) (And.intro ?_ (fun h => match h with | Exists.intro g _ => Empty.elim (g a2)))
  . refine Exists.intro S (And.intro hVS (Exists.intro Empty.elim (Exists.intro (fun _ => False) (fun w => ?_))))
    cases w with
    | nil => exact Iff.intro (fun hw => absurd rfl (L1.nonempty hw)) False.elim
    | cons e _ => exact Empty.elim e
  . have hL1 : Rec V L1 := match hV with
      | Exists.intro S hVS => Exists.intro S (And.intro hVS (Exists.intro Empty.elim (Exists.intro (fun _ => False)
          (fun w => match w with
            | [] => Iff.intro (fun hw => absurd rfl (L1.nonempty hw)) False.elim
            | e :: _ => Empty.elim e))))
    exact lemma8_empty_alphabet_guard hPV hV hunif L1 hL1

/-- **`[LhoteMS19-P2-5]` Control:** `p = 0` collapses `l10Lx 0` and `l10Ly 0` on `[(l10Z, l10Odot)]`,
    whereas `p, q >= 1` keeps `l10Lx p` and `l10Ly q` disjoint and `l10_claim12` certifies count `1`. -/
theorem p2_5_claim11_12_index_control {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) (hunif : SelfUniformisable (Rec V)) :
    ((l10Lx 0).mem [(l10Z, l10Odot)] /\ (l10Ly 0).mem [(l10Z, l10Odot)]) /\
    (forall p q, 1 <= p -> 1 <= q -> forall w, Not ((l10Lx p).mem w /\ (l10Ly q).mem w)) /\
    ((l10Lx 1).mem [(l10X, l10Otimes)] /\ Not ((l10Lx 2).mem [(l10X, l10Otimes)])) /\
    ((l10Lx 2).mem [(l10X, l10Otimes), (l10X, l10Otimes)] /\
      Not ((l10Lx 1).mem [(l10X, l10Otimes), (l10X, l10Otimes)])) /\
    (Rec V (l10Lx 1) \/ Rec V (l10Ly 1)) := by
  refine And.intro (And.intro ?_ ?_) (And.intro ?_ (And.intro ?_ (And.intro ?_ (l10_claim12 hPV hV hunif))))
  . exact And.intro (by decide) (And.intro (fun c hc => by simp at hc; exact Or.inr hc) (by decide))
  . exact And.intro (by decide) (And.intro (fun c hc => by simp at hc; exact Or.inr hc) (by decide))
  . intro p q hp _ w h
    have hfilt_ne : Not (w.filter (fun c => decide (c = (l10X, l10Otimes))) = []) := by
      intro hnil; have hl := h.1.2.2; rw [hnil] at hl; simp at hl; omega
    match List.exists_mem_of_ne_nil _ hfilt_ne with
    | Exists.intro c hc =>
      have hcw := List.mem_filter.mp hc
      have hcx : c = (l10X, l10Otimes) := of_decide_eq_true hcw.2
      have hmx : Membership.mem w (l10X, l10Otimes) := Eq.subst hcx hcw.1
      rcases h.2.2.1 _ hmx with hb | hb <;> exact absurd hb (by decide)
  . exact And.intro
      (And.intro (by decide) (And.intro (fun c hc => by simp at hc; exact Or.inl hc) (by decide)))
      (fun h => absurd h.2.2 (by decide))
  . exact And.intro
      (And.intro (by decide) (And.intro (fun c hc => by simp at hc; exact Or.inl hc) (by decide)))
      (fun h => absurd h.2.2 (by decide))

/-- **Master Formalization Atlas (`LhoteMS19`):** complete capstone uniting `Theorem 2`,
    `Claims 20-22`, `Fact 16`, `Lemma 18`, `Claim 12`, and controls `[LhoteMS19-P2-1..5]`. -/
theorem lhoteMS19_master_atlas {V : FinSemigroup -> Prop}
    (hPV : PseudoVariety V) (hV : Exists fun S => V S) :
    (SelfUniformisable (Rec V) <->
      (forall {A : Type} [DecidableEq A] [FinType A] (L : PosLang A), Rec V L <-> IsRegular L)) /\
    (forall {A : Type} [DecidableEq A] [FinType A] (S : FinSemigroup)
      (alpha : A -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T] (L : PosLang A),
      Recognises S alpha T L ->
        projLang (evalRel S alpha T) = L /\
        evalRel S alpha T = complLang (polyLang (polyW A S alpha T)) /\
        factR1 (thmBullet S) (thmBlank S) (embedLang (thmIota A S) (evalRel S alpha T)) =
          interLang (monomialLang (sPlusBulletBlank A S))
            (complLang (polyLang ((polyW A S alpha T).map (liftMonoR1 A S)))) /\
        factR2 (thmBullet S) (thmBlank S) (embedLang (thmIota A S) (evalRel S alpha T)) =
          interLang (monomialLang (blankBulletSPlus A S))
            (complLang (polyLang ((polyW A S alpha T).map (liftMonoR2 A S))))) /\
    (SelfUniformisable (Rec V) ->
      (forall {A : Type} [DecidableEq A] [FinType A] (M : Monomial A) (P : List (Monomial A)),
        Rec V (monomialLang M) /\ Rec V (polyLang P)) /\
      (forall {A B : Type} [DecidableEq A] [FinType A] [DecidableEq B] [FinType B]
        (bulletB blankB : B) (R : PosLang (Prod A B)),
        (forall z, R.mem z -> Not (z.map Prod.snd = List.replicate z.length blankB)) ->
        Rec V (unionLang (factR1 bulletB blankB R) (factR2 bulletB blankB R)) ->
        Rec V (projLang R)) /\
      (Rec V (l10Lx 1) \/ Rec V (l10Ly 1)) /\
      (forall {A2 : Type} [DecidableEq A2] [FinType A2], A2 -> forall (L1 : PosLang Empty),
        (forall S, V S -> Rec V L1) /\
        Rec V (embedLang (@Empty.elim A2) L1) /\
        Not (Exists fun _ : A2 -> Empty => True)) /\
      (((l10Lx 0).mem [(l10Z, l10Odot)] /\ (l10Ly 0).mem [(l10Z, l10Odot)]) /\
        (forall p q, 1 <= p -> 1 <= q -> forall w, Not ((l10Lx p).mem w /\ (l10Ly q).mem w)) /\
        ((l10Lx 1).mem [(l10X, l10Otimes)] /\ Not ((l10Lx 2).mem [(l10X, l10Otimes)])) /\
        ((l10Lx 2).mem [(l10X, l10Otimes), (l10X, l10Otimes)] /\
          Not ((l10Lx 1).mem [(l10X, l10Otimes), (l10X, l10Otimes)])) /\
        (Rec V (l10Lx 1) \/ Rec V (l10Ly 1)))) /\
    p21NonblankRel.mem [((), true)] /\
    ((Not (forall z, p21BlankRel.mem z -> Not (z.map Prod.snd = List.replicate z.length false))) /\
      (Exists fun z => (factR1 true false p21BlankRel).mem z /\ (factR2 true false p21BlankRel).mem z) /\
      (forall z, p21NonblankRel.mem z -> Not (z.map Prod.snd = List.replicate z.length false)) /\
      (forall z, Not ((factR1 true false p21NonblankRel).mem z /\
        (factR2 true false p21NonblankRel).mem z))) /\
    (forall (S : FinSemigroup) (alpha : Unit -> S.carrier) (T : S.carrier -> Prop) [DecidablePred T],
      (monomialLang (starBulletBlank Unit S)).mem [(none, thmBullet S)] /\
      Not ((monomialLang (sPlusBulletBlank Unit S)).mem [(none, thmBullet S)]) /\
      Not ((factR1 (thmBullet S) (thmBlank S)
        (embedLang (thmIota Unit S) (evalRel S alpha T))).mem [(none, thmBullet S)])) /\
    (forall S : FinSemigroup,
      (forall {A : Type} (alpha : A -> S.carrier) (w : List A),
        thm3Bound S + 2 <= w.length ->
        Exists fun z0 => Exists fun w0 => Exists fun w1 => Exists fun z3 => Exists fun e =>
          S.mul e e = e /\ Not (z0 = []) /\ Not (w0 = []) /\ Not (w1 = []) /\ Not (z3 = []) /\
          evalOpt S alpha w0 = some e /\ evalOpt S alpha w1 = some e /\
          w = z0 ++ w0 ++ w1 ++ z3 /\ 4 <= w.length) /\
      (forall w : List Unit, w.length <= 3 ->
        Not (Exists fun z0 => Exists fun w0 => Exists fun w1 => Exists fun z3 : List Unit =>
          Not (z0 = []) /\ Not (w0 = []) /\ Not (w1 = []) /\ Not (z3 = []) /\
          w = z0 ++ w0 ++ w1 ++ z3))) := by
  refine And.intro (lhoteMS19_thm2_iff hPV hV) (And.intro ?_ (And.intro ?_ (And.intro rfl ?_)))
  . intro A _ _ S alpha T _ L hrec
    exact And.intro (claim20_proj_evalRel S alpha T L hrec)
      (And.intro (claim21_compl_polyW S alpha T).symm
        (And.intro (claim22_factR1_eq S alpha T) (claim22_factR2_eq S alpha T)))
  . intro hunif
    refine And.intro (fun M P => And.intro (lemma18_monomial_rec hPV hV hunif M)
      (lemma18_poly_rec hPV hV hunif P)) ?_
    refine And.intro (fun bulletB blankB R hnb hR => fact16_proj_in_rec hunif bulletB blankB R hnb hR) ?_
    refine And.intro (l10_claim12 hPV hV hunif) ?_
    exact And.intro (fun a2 L1 => p2_4_lemma8_empty_guard_control hPV hV hunif a2 L1)
      (p2_5_claim11_12_index_control hPV hV hunif)
  . exact And.intro p2_1_fact16_nonblank_control
      (And.intro p2_2_claim22_empty_prefix_control p2_3_lemma6_padding_control)

end PNP.LhoteMS19
