/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.BaudruDLMRT22ConcreteSemiringsCore
import PNP.BaudruDLMRT22CountableKleeneCore
import PNP.BaudruDLMRT22RegularLanguageSemiringCore
import PNP.BaudruDLMRT22WeightedAutomatonCore
import PNP.BaudruDLMRT22KleenePreRationalTheorem
import PNP.BaudruDLMRT22MunnInverseMonoidTheorem

/-!
# Pre-Rational Weighted Automata, Monoid Algebra, and Master Atlas (Baudru et al. 2022)

Master pure-Lean (`ml = 0`, `R = 0`) atlas unifying and certifying the formalization of
Nicolas Baudru, Louis-Marie Dando, Nathan Lhote, Benjamin Monmege, Pierre-Alain Reynier, and
Jean-Marc Talbot, *"Weighted Automata and Expressions over Pre-Rational Monoids"*, *CSL 2022*,
LIPIcs Vol. 216, Article No. 6, pp. 6:1-6:16 (`doi:10.4230/LIPIcs.CSL.2022.6`, full version
`arXiv:2110.12395v1`, `doi:10.48550/arXiv.2110.12395`).

## Contents

1. **Concrete Semirings:** Full language semiring `Language M` (`2^M`) as a non-commutative
   `RationallyAdditiveSemiring`, plus `ConcreteSemiringAtlas` over `Bool`, `NatInfty`, `TropicalInt`,
   `QPlusInfty`, `RatLang A`, `Language M`, and `Prod K1 K2`.
2. **Pre-Rational Monoids:** Isomorphism invariance, finite monoids, `Prod`, `DirectPower` (`Fin k -> M`),
   `FreeCommMonoid A`, `MonoidSubmonoid`/`MonoidSubgroup` (with torsion obstruction), and `QuotientMonoid`
   (finite-class preservation and negative `List Bool -> Int` quotient).
3. **Executable Witnesses:** `(Nat x Nat, +)` `Theorem 16`/`Repaired Theorem 19` round-trip (`(2,0)->10[1]`,
   `(1,1)->29[2]`, `(0,2)->21[1]`), `Figure 1` `[1,-1,0,3]`, `QPlusInfty` binary fraction `5/8`, and
   `Section 7` two-way equivalences.
4. **Controls & Master Atlas:** `[Baudru21-P2-1..5]` witnesses and `baudru21_master_atlas`.
-/

set_option autoImplicit false

namespace PNP.Baudru21

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Arbitrary Language Semiring `Language M` and Semiring Atlas -/

/-- Semiring of all subsets (`M -> Prop`) over a monoid `M` (`2^M`, Section 2). -/
structure Language (M : Type) where
  pred : M -> Prop

/-- Extensionality principle for `Language M`. -/
theorem Language.ext {M : Type} {x y : Language M} (h : forall m : M, x.pred m <-> y.pred m) :
    x = y := by
  have hp : x.pred = y.pred := funext (fun m => propext (h m))
  cases x; cases y; subst hp; rfl

/-- Semiring structure on `(Language M, union, subset_mul, empty, {1})`. -/
instance (M : Type) [MonoidStr M] : SemiringStr (Language M) where
  zero := { pred := fun _ => False }
  one := { pred := fun m => m = MonoidStr.one }
  add x y := { pred := fun m => x.pred m \/ y.pred m }
  mul x y :=
    { pred := fun m => Exists fun p : Prod M M => MonoidStr.mul p.1 p.2 = m /\ x.pred p.1 /\ y.pred p.2 }
  add_assoc _ _ _ := Language.ext (fun _ => or_assoc)
  zero_add _ := Language.ext (fun _ => Iff.intro (fun h => h.elim False.elim id) Or.inr)
  add_zero _ := Language.ext (fun _ => Iff.intro (fun h => h.elim id False.elim) Or.inl)
  add_comm _ _ := Language.ext (fun _ => or_comm)
  mul_assoc _ _ _ := Language.ext (fun _ => Iff.intro
    (fun | Exists.intro (u12, u3) (And.intro h23 (And.intro (Exists.intro (u1, u2)
            (And.intro h12 (And.intro hx hy))) hz)) => by
          subst h12; exact Exists.intro (u1, MonoidStr.mul u2 u3)
            (And.intro (by rw [<- MonoidStr.mul_assoc, h23])
              (And.intro hx (Exists.intro (u2, u3) (And.intro rfl (And.intro hy hz))))))
    (fun | Exists.intro (u1, u23) (And.intro h12 (And.intro hx (Exists.intro (u2, u3)
            (And.intro hv (And.intro hy hz))))) => by
          subst hv; exact Exists.intro (MonoidStr.mul u1 u2, u3)
            (And.intro (by rw [MonoidStr.mul_assoc, h12])
              (And.intro (Exists.intro (u1, u2) (And.intro rfl (And.intro hx hy))) hz))))
  one_mul _ := Language.ext (fun _ => Iff.intro
    (fun h => by cases h with | intro p hp => rw [<- hp.1, hp.2.1, MonoidStr.one_mul]; exact hp.2.2)
    (fun h => Exists.intro (MonoidStr.one, _) (And.intro (MonoidStr.one_mul _) (And.intro rfl h))))
  mul_one _ := Language.ext (fun _ => Iff.intro
    (fun h => by cases h with | intro p hp => rw [<- hp.1, hp.2.2, MonoidStr.mul_one]; exact hp.2.1)
    (fun h => Exists.intro (_, MonoidStr.one) (And.intro (MonoidStr.mul_one _) (And.intro h rfl))))
  zero_mul _ := Language.ext (fun _ => Iff.intro
    (fun h => match h with | Exists.intro _ (And.intro _ (And.intro hf _)) => hf) False.elim)
  mul_zero _ := Language.ext (fun _ => Iff.intro
    (fun h => match h with | Exists.intro _ (And.intro _ (And.intro _ hf)) => hf) False.elim)
  left_distrib _ _ _ := Language.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro p (And.intro hc (And.intro hx hyz)) =>
        hyz.elim (fun hy => Or.inl (Exists.intro p (And.intro hc (And.intro hx hy))))
                 (fun hz => Or.inr (Exists.intro p (And.intro hc (And.intro hx hz)))))
    (fun h => h.elim
      (fun h1 => match h1 with
        | Exists.intro p hp => Exists.intro p (And.intro hp.1 (And.intro hp.2.1 (Or.inl hp.2.2))))
      (fun h2 => match h2 with
        | Exists.intro p hp => Exists.intro p (And.intro hp.1 (And.intro hp.2.1 (Or.inr hp.2.2))))))
  right_distrib _ _ _ := Language.ext (fun _ => Iff.intro
    (fun h => match h with
      | Exists.intro p (And.intro hc (And.intro hxy hz)) =>
        hxy.elim (fun hx => Or.inl (Exists.intro p (And.intro hc (And.intro hx hz))))
                 (fun hy => Or.inr (Exists.intro p (And.intro hc (And.intro hy hz)))))
    (fun h => h.elim
      (fun h1 => match h1 with
        | Exists.intro p hp => Exists.intro p (And.intro hp.1 (And.intro (Or.inl hp.2.1) hp.2.2)))
      (fun h2 => match h2 with
        | Exists.intro p hp => Exists.intro p (And.intro hp.1 (And.intro (Or.inr hp.2.1) hp.2.2)))))

/-- Inclusion order on `Language M`. -/
def langOrder (M : Type) [MonoidStr M] : LUBOrder (Language M) where
  le x y := forall m : M, x.pred m -> y.pred m
  le_refl _ _ h := h
  le_trans h1 h2 m hm := h2 m (h1 m hm)
  le_antisymm h1 h2 := Language.ext (fun m => Iff.intro (h1 m) (h2 m))
  zero_le _ _ h := False.elim h
  add_le_add h1 h2 _ hm := by
    cases hm with | inl hx => exact Or.inl (h1 _ hx) | inr hy => exact Or.inr (h2 _ hy)

private theorem finPrefixSum_lang_iff {M : Type} [MonoidStr M]
    (f : Nat -> Option (Language M)) (N : Nat) (m : M) :
    (finPrefixSum f N).pred m <->
      Exists fun n : Nat => Exists fun x : Language M => n < N /\ f n = some x /\ x.pred m := by
  induction N with
  | zero => exact Iff.intro False.elim (fun | Exists.intro _ (Exists.intro _ (And.intro hn _)) => by cases hn)
  | succ k ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with
      | inl hl => match ih.mp hl with
        | Exists.intro n (Exists.intro x (And.intro hn hx)) =>
          exact Exists.intro n (Exists.intro x (And.intro (Nat.lt_succ_of_lt hn) hx))
      | inr hr => cases hk : f k with
        | none => simp [hk, Option.getD_none] at hr; cases hr
        | some x =>
          rw [hk, Option.getD_some] at hr
          exact Exists.intro k (Exists.intro x (And.intro (Nat.lt_succ_self k) (And.intro hk hr)))
    . match h with
      | Exists.intro n (Exists.intro x (And.intro hn (And.intro hfn hxm))) =>
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt | heq
        . exact Or.inl (ih.mpr (Exists.intro n (Exists.intro x (And.intro hlt (And.intro hfn hxm)))))
        . subst heq; refine Or.inr ?_; rw [hfn, Option.getD_some]; exact hxm

/-- Least-upper-bound characterization in `Language M`: `IsLUB` is exact countable union. -/
theorem lang_isLUB_iff {M : Type} [MonoidStr M] (f : Nat -> Option (Language M)) (s : Language M) :
    IsLUB (langOrder M) f s <->
      (forall m : M, s.pred m <-> Exists fun n : Nat => Exists fun x : Language M => f n = some x /\ x.pred m) := by
  classical
  refine Iff.intro (fun hlub m => Iff.intro (fun hsm => ?_) (fun hu => ?_)) (fun hunion => ?_)
  . by_cases hmem : Exists fun n : Nat => Exists fun x : Language M => f n = some x /\ x.pred m
    . exact hmem
    . let B : Language M := { pred := fun u => s.pred u /\ Not (u = m) }
      have hB : forall N, (langOrder M).le (finPrefixSum f N) B := fun N u hu => by
        refine And.intro (hlub.1 N u hu) (fun heq => ?_)
        rw [heq] at hu
        match (finPrefixSum_lang_iff f N m).mp hu with
        | Exists.intro n (Exists.intro x (And.intro _ hx)) => exact hmem (Exists.intro n (Exists.intro x hx))
      exact False.elim ((hlub.2 B hB m hsm).2 rfl)
  . match hu with
    | Exists.intro n (Exists.intro x (And.intro hfn hxm)) =>
      exact hlub.1 (n + 1) m ((finPrefixSum_lang_iff f (n + 1) m).mpr
        (Exists.intro n (Exists.intro x (And.intro (Nat.lt_succ_self n) (And.intro hfn hxm)))))
  . refine And.intro (fun N m hm => ?_) (fun B hB m hm => ?_)
    . match (finPrefixSum_lang_iff f N m).mp hm with
      | Exists.intro n (Exists.intro x (And.intro _ hx)) => exact (hunion m).mpr (Exists.intro n (Exists.intro x hx))
    . match (hunion m).mp hm with
      | Exists.intro n (Exists.intro x (And.intro hfn hxm)) =>
        exact hB (n + 1) m ((finPrefixSum_lang_iff f (n + 1) m).mpr
          (Exists.intro n (Exists.intro x (And.intro (Nat.lt_succ_self n) (And.intro hfn hxm)))))

private def listProdM {M : Type} [MonoidStr M] : List M -> M
  | [] => MonoidStr.one
  | x :: xs => MonoidStr.mul x (listProdM xs)

private theorem powK_lang_iff {M : Type} [MonoidStr M] (a : Language M) (n : Nat) (m : M) :
    (powK a n).pred m <->
      Exists fun xs : List M => xs.length = n /\ listProdM xs = m /\ forall u, Membership.mem xs u -> a.pred u := by
  induction n generalizing m with
  | zero =>
    exact Iff.intro (fun h => Exists.intro [] (And.intro rfl (And.intro h.symm (fun _ hm => by cases hm))))
      (fun h => match h with
        | Exists.intro xs (And.intro hl (And.intro hf _)) => by
          cases xs with | nil => rw [<- hf]; rfl | cons _ _ => cases hl)
  | succ k ih =>
    refine Iff.intro (fun | Exists.intro (u, v) (And.intro hc (And.intro hu hv)) => ?_) (fun hm => ?_)
    . match (ih v).mp hv with
      | Exists.intro xs (And.intro hl (And.intro hf hmem)) =>
        refine Exists.intro (u :: xs) (And.intro (congrArg Nat.succ hl) (And.intro ?_ (fun x hx => ?_)))
        . change MonoidStr.mul u (listProdM xs) = m; rw [hf, hc]
        . cases hx with | head => exact hu | tail _ ht => exact hmem x ht
    . match hm with
      | Exists.intro xs (And.intro hl (And.intro hf hmem)) =>
        cases xs with
        | nil => cases hl
        | cons u xs =>
          injection hl with hl'; simp only [listProdM] at hf
          exact Exists.intro (u, listProdM xs) (And.intro hf
            (And.intro (hmem u (List.Mem.head _)) ((ih (listProdM xs)).mpr
              (Exists.intro xs (And.intro hl' (And.intro rfl (fun x hx => hmem x (List.Mem.tail _ hx))))))))

private theorem lang_partition_iff {M : Type} [MonoidStr M]
    {f : Nat -> Option (Language M)} {blocks : Nat -> Nat -> Option (Language M)}
    {activeJ : Nat -> Prop} {r : Nat -> Option (Language M)}
    (hpart : PartitionOf f blocks activeJ)
    (hr_act : forall j, activeJ j -> Exists fun rj =>
      r j = some rj /\ lubSumOp (langOrder M) (blocks j) = some rj)
    (hr_none : forall j, Not (activeJ j) -> r j = none) (m : M) :
    (Exists fun j => Exists fun rj => r j = some rj /\ rj.pred m) <->
      (Exists fun i => Exists fun x => f i = some x /\ x.pred m) := by
  refine Iff.intro (fun hm => ?_) (fun hm => ?_)
  . match hm with
    | Exists.intro j (Exists.intro rj (And.intro hrj hrjm)) =>
      by_cases hj : activeJ j
      . match hr_act j hj with
        | Exists.intro rj' (And.intro hrj' hblk) =>
          rw [hrj] at hrj'; injection hrj' with heq; subst heq
          rw [lubSumOp_eq_some_iff, lang_isLUB_iff] at hblk
          match (hblk m).mp hrjm with
          | Exists.intro i (Exists.intro x (And.intro hbi hxm)) =>
            exact Exists.intro i (Exists.intro x (And.intro (hpart.block_sub j i x hbi) hxm))
      . rw [hr_none j hj] at hrj; cases hrj
  . match hm with
    | Exists.intro i (Exists.intro x (And.intro hfi hxm)) =>
      match hpart.some_unique i x hfi with
      | Exists.intro j (And.intro hj (And.intro hbi _)) =>
        match hr_act j hj with
        | Exists.intro rj (And.intro hrj hblk) =>
          rw [lubSumOp_eq_some_iff, lang_isLUB_iff] at hblk
          exact Exists.intro j (Exists.intro rj (And.intro hrj
            ((hblk m).mpr (Exists.intro i (Exists.intro x (And.intro hbi hxm))))))

private theorem lang_lubSum_map {M : Type} [MonoidStr M]
    (g : Language M -> Language M) (rel : M -> M -> Prop)
    (hg : forall u m, (g u).pred m <-> Exists fun x : M => rel m x /\ u.pred x)
    (f : Nat -> Option (Language M)) (s : Language M)
    (hs : lubSumOp (langOrder M) f = some s) :
    lubSumOp (langOrder M) (fun n => (f n).map g) = some (g s) := by
  rw [lubSumOp_eq_some_iff, lang_isLUB_iff] at hs
  rw [lubSumOp_eq_some_iff, lang_isLUB_iff]
  intro m; refine Iff.intro (fun hm => ?_) (fun hm => ?_)
  . match (hg s m).mp hm with
    | Exists.intro x (And.intro hrel hsx) =>
      match (hs x).mp hsx with
      | Exists.intro n (Exists.intro y (And.intro hfn hyx)) =>
        refine Exists.intro n (Exists.intro (g y) (And.intro (by rw [hfn]; rfl) ?_))
        exact (hg y m).mpr (Exists.intro x (And.intro hrel hyx))
  . match hm with
    | Exists.intro n (Exists.intro z (And.intro hmap hzm)) =>
      cases hfn : f n with
      | none => rw [hfn] at hmap; cases hmap
      | some y =>
        rw [hfn, Option.map_some] at hmap; injection hmap with hz; rw [<- hz] at hzm
        match (hg y m).mp hzm with
        | Exists.intro x (And.intro hrel hyx) =>
          refine (hg s m).mpr (Exists.intro x (And.intro hrel ?_))
          exact (hs x).mpr (Exists.intro n (Exists.intro y (And.intro hfn hyx)))

/-- Full language semiring `Language M` is a non-commutative rationally additive semiring (`Section 2`). -/
noncomputable
instance languageRAS (M : Type) [MonoidStr M] : RationallyAdditiveSemiring (Language M) where
  sumOp := lubSumOp (langOrder M)
  ax1_finite f N hN := (lubSumOp_eq_some_iff (langOrder M) f (finPrefixSum f N)).mpr
    ((lang_isLUB_iff f (finPrefixSum f N)).mpr (fun m => Iff.intro
      (fun hm => match (finPrefixSum_lang_iff f N m).mp hm with
        | Exists.intro n (Exists.intro x (And.intro _ hx)) => Exists.intro n (Exists.intro x hx))
      (fun hu => match hu with
        | Exists.intro n (Exists.intro x (And.intro hfn hxm)) =>
          have hlt : n < N := by
            by_cases h : N <= n
            . rw [hN n h] at hfn; cases hfn
            . exact Nat.lt_of_not_le h
          (finPrefixSum_lang_iff f N m).mpr (Exists.intro n (Exists.intro x (And.intro hlt (And.intro hfn hxm)))))))
  ax2_geom a := by
    let st : Language M :=
      { pred := fun m => Exists fun xs : List M => listProdM xs = m /\ forall u, Membership.mem xs u -> a.pred u }
    refine Exists.intro st ((lubSumOp_eq_some_iff (langOrder M) _ st).mpr
      ((lang_isLUB_iff _ st).mpr (fun m => Iff.intro (fun hm => ?_) (fun hm => ?_))))
    . match hm with
      | Exists.intro xs (And.intro hf hmem) =>
        exact Exists.intro xs.length (Exists.intro (powK a xs.length)
          (And.intro rfl ((powK_lang_iff a xs.length m).mpr (Exists.intro xs (And.intro rfl (And.intro hf hmem))))))
    . match hm with
      | Exists.intro n (Exists.intro x (And.intro hfn hx)) =>
        injection hfn with hpow; rw [<- hpow] at hx
        match (powK_lang_iff a n m).mp hx with
        | Exists.intro xs (And.intro _ (And.intro hf hmem)) => exact Exists.intro xs (And.intro hf hmem)
  ax3_mul_left f s beta hs := lang_lubSum_map (SemiringStr.mul beta)
    (fun m x => Exists fun p : Prod M M => MonoidStr.mul p.1 p.2 = m /\ beta.pred p.1 /\ p.2 = x)
    (fun _ _ => Iff.intro
      (fun hm => match hm with
        | Exists.intro p (And.intro hc (And.intro hb hu)) =>
          Exists.intro p.2 (And.intro (Exists.intro p (And.intro hc (And.intro hb rfl))) hu))
      (fun hm => match hm with
        | Exists.intro _ (And.intro (Exists.intro p (And.intro hc (And.intro hb hp))) hu) =>
          Exists.intro p (And.intro hc (And.intro hb (by rw [hp]; exact hu)))))
    f s hs
  ax3_mul_right f s beta hs := lang_lubSum_map (fun u => SemiringStr.mul u beta)
    (fun m x => Exists fun p : Prod M M => MonoidStr.mul p.1 p.2 = m /\ p.1 = x /\ beta.pred p.2)
    (fun _ _ => Iff.intro
      (fun hm => match hm with
        | Exists.intro p (And.intro hc (And.intro hu hb)) =>
          Exists.intro p.1 (And.intro (Exists.intro p (And.intro hc (And.intro rfl hb))) hu))
      (fun hm => match hm with
        | Exists.intro _ (And.intro (Exists.intro p (And.intro hc (And.intro hp hb))) hu) =>
          Exists.intro p (And.intro hc (And.intro (by rw [hp]; exact hu) hb))))
    f s hs
  ax4_partition_join f blocks activeJ r s hpart hr_act hr_none hrs := by
    rw [lubSumOp_eq_some_iff, lang_isLUB_iff] at hrs; rw [lubSumOp_eq_some_iff, lang_isLUB_iff]
    exact fun m => (hrs m).trans (lang_partition_iff hpart hr_act hr_none m)
  ax5_partition_split f blocks activeJ r s hpart hs hr_act hr_none := by
    rw [lubSumOp_eq_some_iff, lang_isLUB_iff] at hs; rw [lubSumOp_eq_some_iff, lang_isLUB_iff]
    exact fun m => (hs m).trans (lang_partition_iff hpart hr_act hr_none m).symm

/-- Embed rational languages `RatLang A` faithfully into `Language (List A)`. -/
def ratLangToLanguage {A : Type} (r : RatLang A) : Language (List A) :=
  { pred := r.pred }

/-- `ratLangToLanguage` preserves semiring operations `0`, `1`, `+`, and `*`. -/
theorem ratLangToLanguage_hom {A : Type} (x y : RatLang A) :
    ratLangToLanguage (SemiringStr.zero : RatLang A) = SemiringStr.zero /\
    ratLangToLanguage (SemiringStr.one : RatLang A) = SemiringStr.one /\
    ratLangToLanguage (SemiringStr.add x y) = SemiringStr.add (ratLangToLanguage x) (ratLangToLanguage y) /\
    ratLangToLanguage (SemiringStr.mul x y) = SemiringStr.mul (ratLangToLanguage x) (ratLangToLanguage y) :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Unified package bundling all six `RationallyAdditiveSemiring` witnesses (`Bool`, `NatInfty`,
`TropicalInt`, `QPlusInfty`, `RatLang A`, `Language M`) and `Prod K1 K2`. -/
structure ConcreteSemiringAtlas (A M K1 K2 : Type) [DecidableEq A] [MonoidStr M]
    [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2] : Type where
  bool_ras : RationallyAdditiveSemiring Bool
  natInfty_ras : RationallyAdditiveSemiring NatInfty
  tropicalInt_ras : RationallyAdditiveSemiring TropicalInt
  qPlusInfty_ras : RationallyAdditiveSemiring QPlusInfty
  ratLang_ras : RationallyAdditiveSemiring (RatLang A)
  language_ras : RationallyAdditiveSemiring (Language M)
  prod_ras : RationallyAdditiveSemiring (Prod K1 K2)
  nontrivial : Not ((SemiringStr.one : Bool) = SemiringStr.zero) /\
    Not ((SemiringStr.one : NatInfty) = SemiringStr.zero) /\
    Not ((SemiringStr.one : TropicalInt) = SemiringStr.zero) /\
    Not ((SemiringStr.one : QPlusInfty) = SemiringStr.zero) /\
    Not ((SemiringStr.one : RatLang A) = SemiringStr.zero) /\
    Not ((SemiringStr.one : Language M) = SemiringStr.zero)

/-- Constructive certification of `ConcreteSemiringAtlas`. -/
noncomputable def concrete_semirings_atlas (A M K1 K2 : Type) [DecidableEq A] [MonoidStr M]
    [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2] : ConcreteSemiringAtlas A M K1 K2 where
  bool_ras := inferInstance; natInfty_ras := natInftyRAS; tropicalInt_ras := tropicalIntRAS
  qPlusInfty_ras := qPlusRAS; ratLang_ras := ratLangRAS A; language_ras := languageRAS M; prod_ras := prodRAS
  nontrivial := And.intro (by decide) (And.intro (fun h => by cases h) (And.intro (fun h => by cases h)
    (And.intro (fun h => by cases h) (And.intro
      (fun h => Eq.mp (congrArg (fun r : RatLang A => r.pred []) h : (([] : List A) = []) = False) rfl)
      (fun h => Eq.mp (congrArg (fun r : Language M => r.pred MonoidStr.one) h :
        (MonoidStr.one = (MonoidStr.one : M)) = False) rfl)))))

/-! ## Section 2: Pre-Rational Monoid Algebra (`Product`, `DirectPower`, `Subgroup`, `FreeCommMonoid`, `Quotient`) -/

/-- Monoid isomorphism `M ~= N` with explicit two-sided inverse. -/
structure MonoidIso (M N : Type) [MonoidStr M] [MonoidStr N] where
  hom : MonoidMorphism M N
  invFun : N -> M
  left_inv : forall x : M, invFun (hom.toFun x) = x
  right_inv : forall y : N, hom.toFun (invFun y) = y

private theorem iso_inv_mul {M N : Type} [MonoidStr M] [MonoidStr N] (iso : MonoidIso M N) (y1 y2 : N) :
    iso.invFun (MonoidStr.mul y1 y2) = MonoidStr.mul (iso.invFun y1) (iso.invFun y2) := by
  have h := congrArg iso.invFun (iso.hom.map_mul (iso.invFun y1) (iso.invFun y2))
  rw [iso.left_inv, iso.right_inv, iso.right_inv] at h
  exact h.symm

/-- `PreRationalMonoid` is invariant under monoid isomorphism (`Section 2`). -/
theorem preRational_of_iso {M N : Type} [MonoidStr M] [MonoidStr N]
    (iso : MonoidIso M N) (hM : PreRationalMonoid M) : PreRationalMonoid N := by
  intro A _ _ mu n
  let muM : MonoidMorphism (List A) M :=
    { toFun := fun w => iso.invFun (mu.toFun w)
      map_one := by rw [mu.map_one, <- iso.hom.map_one, iso.left_inv]
      map_mul := fun u v => by rw [mu.map_mul, iso_inv_mul] }
  match hM A muM (iso.invFun n) with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
    refine Iff.intro (fun h => congrArg iso.invFun h) (fun h => ?_)
    have h1 := congrArg iso.hom.toFun h
    rwa [iso.right_inv, iso.right_inv] at h1

/-- `EffectivePreRational` is invariant under monoid isomorphism. -/
def effectivePreRational_of_iso {M N : Type} [MonoidStr M] [MonoidStr N]
    (iso : MonoidIso M N) (hM : EffectivePreRational M) : EffectivePreRational N where
  dfaFor f n := hM.dfaFor (fun a => iso.invFun (f a)) (iso.invFun n)
  dfaFor_spec f n w := by
    rw [hM.dfaFor_spec]
    have hev : evalWord (fun a => iso.invFun (f a)) w = iso.invFun (evalWord f w) := by
      induction w with
      | nil => change MonoidStr.one = iso.invFun MonoidStr.one; rw [<- iso.hom.map_one, iso.left_inv]
      | cons a w ih => dsimp only [evalWord]; rw [ih, iso_inv_mul]
    rw [hev]
    exact Iff.intro (fun h => by have := congrArg iso.hom.toFun h; rwa [iso.right_inv, iso.right_inv] at this)
      (congrArg iso.invFun)

/-- Every finite monoid `[FinAlpha M] [DecidableEq M]` is effectively pre-rational (`Section 2`). -/
def finiteMonoid_effectivePreRational (M : Type) [MonoidStr M] [FinAlpha M] [DecidableEq M] :
    EffectivePreRational M where
  dfaFor f m :=
    { Q := M
      start := MonoidStr.one
      step := fun q a => MonoidStr.mul q (f a)
      accept := fun q => decide (q = m) }
  dfaFor_spec f m w := by
    let d : FinDFA _ :=
      { Q := M, start := MonoidStr.one, step := fun s a => MonoidStr.mul s (f a), accept := fun s => decide (s = m) }
    have hstep : forall (q : M) (u : List _), d.run q u = MonoidStr.mul q (evalWord f u) := by
      intro q u; induction u generalizing q with
      | nil => exact (MonoidStr.mul_one q).symm
      | cons a u ih =>
        dsimp only [FinDFA.run, evalWord]
        change d.run (MonoidStr.mul q (f a)) u = _
        rw [ih (MonoidStr.mul q (f a)), MonoidStr.mul_assoc]
    change d.Accepts w <-> evalWord f w = m
    dsimp only [FinDFA.Accepts]
    rw [hstep MonoidStr.one w, MonoidStr.one_mul]
    exact decide_eq_true_iff

/-- Every finite monoid is pre-rational. -/
theorem finiteMonoid_preRational (M : Type) [MonoidStr M] [FinAlpha M] [DecidableEq M] :
    PreRationalMonoid M :=
  effectivePreRational_to_preRational (finiteMonoid_effectivePreRational M)

private theorem evalWord_prod_fst {A M1 M2 : Type} [MonoidStr M1] [MonoidStr M2]
    (f : A -> Prod M1 M2) (w : List A) :
    (evalWord f w).1 = evalWord (fun a => (f a).1) w := by
  induction w with | nil => rfl | cons a w ih => dsimp only [evalWord]; exact congrArg (MonoidStr.mul (f a).1) ih

private theorem evalWord_prod_snd {A M1 M2 : Type} [MonoidStr M1] [MonoidStr M2]
    (f : A -> Prod M1 M2) (w : List A) :
    (evalWord f w).2 = evalWord (fun a => (f a).2) w := by
  induction w with | nil => rfl | cons a w ih => dsimp only [evalWord]; exact congrArg (MonoidStr.mul (f a).2) ih

private theorem finDFA_prod_run_local {A : Type} (d1 d2 : FinDFA A) (comb : Bool -> Bool -> Bool)
    (q1 : d1.Q) (q2 : d2.Q) (w : List A) :
    (FinDFA.prod d1 d2 comb).run (q1, q2) w = (d1.run q1 w, d2.run q2 w) := by
  induction w generalizing q1 q2 with
  | nil => rfl
  | cons a w ih => exact ih (d1.step q1 a) (d2.step q2 a)

/-- Product of two effectively pre-rational monoids is effectively pre-rational (`PreRationalProduct`). -/
def effectivePreRationalProduct {M1 M2 : Type} [MonoidStr M1] [MonoidStr M2]
    (h1 : EffectivePreRational M1) (h2 : EffectivePreRational M2) :
    EffectivePreRational (Prod M1 M2) where
  dfaFor f p := FinDFA.prod (h1.dfaFor (fun a => (f a).1) p.1) (h2.dfaFor (fun a => (f a).2) p.2) Bool.and
  dfaFor_spec f p w := by
    let d1 := h1.dfaFor (fun a => (f a).1) p.1
    let d2 := h2.dfaFor (fun a => (f a).2) p.2
    change (FinDFA.prod d1 d2 Bool.and).accept
      ((FinDFA.prod d1 d2 Bool.and).run (d1.start, d2.start) w) = true <-> _
    rw [finDFA_prod_run_local]; dsimp only [FinDFA.prod]; rw [Bool.and_eq_true]
    change (d1.Accepts w /\ d2.Accepts w) <-> _
    rw [h1.dfaFor_spec _ p.1 w, h2.dfaFor_spec _ p.2 w, <- evalWord_prod_fst, <- evalWord_prod_snd]
    exact Iff.intro (fun h => Prod.ext h.1 h.2) (fun h => And.intro (congrArg Prod.fst h) (congrArg Prod.snd h))

/-- Product of two pre-rational monoids is pre-rational (`PreRationalProduct`). -/
theorem preRationalProduct {M1 M2 : Type} [MonoidStr M1] [MonoidStr M2]
    (h1 : PreRationalMonoid M1) (h2 : PreRationalMonoid M2) : PreRationalMonoid (Prod M1 M2) := by
  intro A _ _ mu p
  let mu1 : MonoidMorphism (List A) M1 :=
    { toFun := fun w => (mu.toFun w).1, map_one := congrArg Prod.fst mu.map_one,
      map_mul := fun u v => congrArg Prod.fst (mu.map_mul u v) }
  let mu2 : MonoidMorphism (List A) M2 :=
    { toFun := fun w => (mu.toFun w).2, map_one := congrArg Prod.snd mu.map_one,
      map_mul := fun u v => congrArg Prod.snd (mu.map_mul u v) }
  match isRegular_inter (h1 A mu1 p.1) (h2 A mu2 p.2) with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
    exact Iff.intro (fun h => And.intro (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun h => Prod.ext h.1 h.2)

private theorem mem_prodList_local {alpha beta : Type} {xs : List alpha} {ys : List beta}
    {p : Prod alpha beta} (ha : Membership.mem xs p.1) (hb : Membership.mem ys p.2) :
    Membership.mem (prodList xs ys) p := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [prodList, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with h1 | hmem
    . exact Or.inl (Exists.intro p.2 (And.intro hb (Prod.ext h1.symm rfl)))
    . exact Or.inr (ih hmem)

/-- Finite-prefix property is closed under direct products. -/
theorem finitePrefixesProduct {M1 M2 : Type} [MonoidStr M1] [MonoidStr M2]
    (h1 : FinitePrefixes M1) (h2 : FinitePrefixes M2) : FinitePrefixes (Prod M1 M2) := by
  intro m
  match h1 m.1, h2 m.2 with
  | Exists.intro ps1 hps1, Exists.intro ps2 hps2 =>
    refine Exists.intro (prodList ps1 ps2) (fun p hp => ?_)
    match hp with
    | Exists.intro p' hmul =>
      have hp1 : Membership.mem ps1 p.1 := hps1 p.1 (Exists.intro p'.1 (congrArg Prod.fst hmul))
      have hp2 : Membership.mem ps2 p.2 := hps2 p.2 (Exists.intro p'.2 (congrArg Prod.snd hmul))
      exact mem_prodList_local hp1 hp2

/-- Finite direct power monoid `DirectPower k M := Fin k -> M`. -/
def DirectPower (k : Nat) (M : Type) : Type := Fin k -> M

/-- Pointwise monoid structure on `DirectPower k M`. -/
instance {k : Nat} {M : Type} [MonoidStr M] : MonoidStr (DirectPower k M) where
  one _ := MonoidStr.one; mul f g i := MonoidStr.mul (f i) (g i)
  mul_assoc f g h := funext (fun i => MonoidStr.mul_assoc (f i) (g i) (h i))
  one_mul f := funext (fun i => MonoidStr.one_mul (f i))
  mul_one f := funext (fun i => MonoidStr.mul_one (f i))

/-- `DecidableEq` instance for `DirectPower k M`. -/
instance {k : Nat} {M : Type} [DecidableEq M] : DecidableEq (DirectPower k M) := fun f g =>
  if h : (finList k).all (fun i => decide (f i = g i)) = true then
    isTrue (funext (fun i => of_decide_eq_true ((List.all_eq_true.mp h) i (mem_finList i))))
  else isFalse (fun heq => h (List.all_eq_true.mpr (fun i _ => decide_eq_true (congrFun heq i))))

private def encodeDP {M : Type} [CountableType M] : {k : Nat} -> DirectPower k M -> Nat
  | 0, _ => 0
  | _ + 1, f => pairNat (CountableType.encode (f 0)) (encodeDP (fun i => f i.succ))

private def decodeDP {M : Type} [CountableType M] : (k : Nat) -> Nat -> Option (DirectPower k M)
  | 0, 0 => some Fin.elim0 | 0, _ + 1 => none
  | k + 1, z => let uv := unpairNat z
    match CountableType.decode uv.1, decodeDP k uv.2 with
    | some x0, some rest => some (fun i => Fin.cases x0 rest i) | _, _ => none

private theorem decodeDP_encodeDP {M : Type} [CountableType M] :
    forall (k : Nat) (f : DirectPower k M), decodeDP k (encodeDP f) = some f := fun k => by
  induction k with
  | zero => intro f; exact congrArg some (funext (fun i => Fin.elim0 i))
  | succ k ih =>
    intro f; dsimp only [encodeDP, decodeDP]
    rw [unpairNat_pairNat, CountableType.decode_encode, ih (fun i => f i.succ)]
    exact congrArg some (funext (fun i => Fin.cases rfl (fun _ => rfl) i))

/-- `CountableType` instance for `DirectPower k M`. -/
instance {k : Nat} {M : Type} [CountableType M] : CountableType (DirectPower k M) where
  encode := encodeDP; decode := decodeDP k; decode_encode := decodeDP_encodeDP k

private def directPowerSuccIso (k : Nat) (M : Type) [MonoidStr M] :
    MonoidIso (Prod M (DirectPower k M)) (DirectPower (k + 1) M) where
  hom := { toFun := fun p i => Fin.cases p.1 p.2 i
           map_one := funext (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> rfl)
           map_mul := fun _ _ => funext (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> rfl) }
  invFun f := (f 0, fun i => f i.succ); left_inv _ := Prod.ext rfl rfl
  right_inv _ := funext (fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> rfl)

private def unitAllDFA (A : Type) : FinDFA A where
  Q := Unit; start := (); step _ _ := (); accept _ := true

private theorem unitAllDFA_accepts {A : Type} (w : List A) : (unitAllDFA A).Accepts w := by
  have hrun : forall (q : Unit) (u : List A), (unitAllDFA A).run q u = () := fun _ u => by
    induction u with | nil => rfl | cons _ _ ih => exact ih
  change (unitAllDFA A).accept ((unitAllDFA A).run () w) = true; rw [hrun () w]; rfl

/-- Every finite direct power `DirectPower k M` of an `EffectivePreRational` monoid is `EffectivePreRational`. -/
def directPower_effectivePreRational {M : Type} [MonoidStr M]
    (hM : EffectivePreRational M) : (k : Nat) -> EffectivePreRational (DirectPower k M)
  | 0 => { dfaFor := fun {A} _ _ _ _ => unitAllDFA A
           dfaFor_spec := fun _ _ w => Iff.intro (fun _ => funext (fun i => Fin.elim0 i))
             (fun _ => unitAllDFA_accepts w) }
  | k + 1 => effectivePreRational_of_iso (directPowerSuccIso k M)
      (effectivePreRationalProduct hM (directPower_effectivePreRational hM k))

/-- Every finite direct power `DirectPower k M` of a `PreRationalMonoid` is pre-rational. -/
theorem directPower_preRational {M : Type} [MonoidStr M]
    (hM : PreRationalMonoid M) (k : Nat) : PreRationalMonoid (DirectPower k M) := by
  induction k with
  | zero => intro A _ _ _ _; exact Exists.intro (unitAllDFA A) (fun w =>
      Iff.intro (fun _ => unitAllDFA_accepts w) (fun _ => funext (fun i => Fin.elim0 i)))
  | succ k ih => exact preRational_of_iso (directPowerSuccIso k M) (preRationalProduct hM ih)

/-- Submonoid predicate closed under identity and monoid multiplication. -/
structure MonoidSubmonoid (M : Type) [MonoidStr M] where
  mem : M -> Prop
  one_mem : mem MonoidStr.one
  mul_mem : forall {a b : M}, mem a -> mem b -> mem (MonoidStr.mul a b)

/-- Subtype monoid instance on a `MonoidSubmonoid`. -/
instance {M : Type} [MonoidStr M] (S : MonoidSubmonoid M) : MonoidStr (Subtype S.mem) where
  one := Subtype.mk MonoidStr.one S.one_mem
  mul a b := Subtype.mk (MonoidStr.mul a.val b.val) (S.mul_mem a.property b.property)
  mul_assoc a b c := Subtype.ext (MonoidStr.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (MonoidStr.one_mul a.val)
  mul_one a := Subtype.ext (MonoidStr.mul_one a.val)

private theorem evalWord_subtype_val {A M : Type} [MonoidStr M] (S : MonoidSubmonoid M)
    (f : A -> Subtype S.mem) (w : List A) :
    (evalWord f w).val = evalWord (fun a => (f a).val) w := by
  induction w with | nil => rfl | cons a w ih => dsimp only [evalWord]; exact congrArg (MonoidStr.mul (f a).val) ih

/-- Every submonoid of an `EffectivePreRational` monoid is effectively pre-rational. -/
def submonoid_effectivePreRational {M : Type} [MonoidStr M] (S : MonoidSubmonoid M)
    (hM : EffectivePreRational M) : EffectivePreRational (Subtype S.mem) where
  dfaFor f s := hM.dfaFor (fun a => (f a).val) s.val
  dfaFor_spec f s w := by
    rw [hM.dfaFor_spec, <- evalWord_subtype_val]
    exact Iff.intro Subtype.ext (congrArg Subtype.val)

/-- Every submonoid of a `PreRationalMonoid` is pre-rational. -/
theorem submonoid_preRational {M : Type} [MonoidStr M] (S : MonoidSubmonoid M)
    (hM : PreRationalMonoid M) : PreRationalMonoid (Subtype S.mem) := by
  intro A _ _ mu s
  let muM : MonoidMorphism (List A) M :=
    { toFun := fun w => (mu.toFun w).val
      map_one := congrArg Subtype.val mu.map_one
      map_mul := fun u v => congrArg Subtype.val (mu.map_mul u v) }
  match hM A muM s.val with
  | Exists.intro d hd =>
    refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
    exact Iff.intro (congrArg Subtype.val) Subtype.ext

/-- Subgroup of a monoid `M`: submonoid closed under two-sided inverses. -/
structure MonoidSubgroup (M : Type) [MonoidStr M] extends MonoidSubmonoid M where
  inv : M -> M
  inv_mem : forall {a : M}, mem a -> mem (inv a)
  mul_inv : forall {a : M}, mem a -> MonoidStr.mul a (inv a) = MonoidStr.one
  inv_mul : forall {a : M}, mem a -> MonoidStr.mul (inv a) a = MonoidStr.one

/-- Every subgroup of a `PreRationalMonoid` is pre-rational (`MonoidSubgroup`). -/
theorem subgroup_preRational {M : Type} [MonoidStr M] (G : MonoidSubgroup M)
    (hM : PreRationalMonoid M) : PreRationalMonoid (Subtype G.mem) :=
  submonoid_preRational G.toMonoidSubmonoid hM

/-- Iterated monoid power `g^k` in any `MonoidStr M`. -/
def powM {M : Type} [MonoidStr M] (g : M) : Nat -> M
  | 0 => MonoidStr.one
  | n + 1 => MonoidStr.mul g (powM g n)

private theorem powM_add {M : Type} [MonoidStr M] (g : M) (a b : Nat) :
    MonoidStr.mul (powM g a) (powM g b) = powM g (a + b) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact MonoidStr.one_mul _
  | succ k ih =>
    dsimp only [powM]; rw [Nat.succ_add, MonoidStr.mul_assoc, ih]; rfl

private theorem powM_mul_inv_cancel {M : Type} [MonoidStr M] (g gInv : M)
    (hc : MonoidStr.mul g gInv = MonoidStr.one) (i j : Nat) :
    MonoidStr.mul (powM g (i + j)) (powM gInv i) = powM g j := by
  induction i with
  | zero => simp [powM, MonoidStr.mul_one]
  | succ k ih =>
    rw [Nat.succ_add, <- powM_add g (k + j) 1, powM, MonoidStr.mul_assoc]
    have hstep : MonoidStr.mul (MonoidStr.mul g (powM g 0)) (powM gInv (k + 1)) = powM gInv k := by
      change MonoidStr.mul (MonoidStr.mul g MonoidStr.one) (MonoidStr.mul gInv (powM gInv k)) = powM gInv k
      rw [MonoidStr.mul_one, <- MonoidStr.mul_assoc, hc, MonoidStr.one_mul]
    rw [hstep]; exact ih

private theorem evalWord_rep_powM {M : Type} [MonoidStr M] (g gInv : M) (b : Bool) (k : Nat) :
    evalWord (fun c : Bool => if c then g else gInv) (List.replicate k b) =
      if b then powM g k else powM gInv k := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih =>
    cases b <;> dsimp only [List.replicate_succ, evalWord] <;> rw [ih] <;> rfl

private theorem pigeonhole_range {Q : Type} [FinAlpha Q] [DecidableEq Q] (f : Nat -> Q) :
    Exists fun i : Nat => Exists fun j : Nat => i < j /\ f i = f j := by
  classical
  let m := (FinAlpha.univ : List Q).length + 1
  by_cases hnd : ((List.range m).map f).Nodup
  . exfalso
    have hrec : forall (xs ys : List Q), xs.Nodup ->
        (forall x, Membership.mem xs x -> Membership.mem ys x) -> xs.length <= ys.length := by
      intro xs; induction xs with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a xs ih =>
        intro ys hn hs; have hc := List.nodup_cons.mp hn
        have he := PNP.OlkhovskyO21LinConjGrammarCore.length_eraseFirst_of_mem (hs a (List.Mem.head _))
        have hih := ih (PNP.OlkhovskyO21LinConjGrammarCore.eraseFirst a ys) hc.2 (fun x hx => by
          have hy := hs x (List.Mem.tail _ hx); have hne : Not (x = a) := fun h => hc.1 (by subst h; exact hx)
          clear ih hc he hn hs
          induction ys with
          | nil => cases hy
          | cons y ys ih2 =>
            simp only [PNP.OlkhovskyO21LinConjGrammarCore.eraseFirst]; split
            . next hya => exact (List.mem_cons.mp hy).resolve_left (fun hxy => hne (hxy.trans hya))
            . rcases List.mem_cons.mp hy with rfl | hyt
              . exact List.mem_cons.mpr (Or.inl rfl)
              . exact List.mem_cons.mpr (Or.inr (ih2 hyt)))
        simp only [List.length_cons] at *; omega
    have hle := hrec _ (FinAlpha.univ : List Q) hnd (fun q _ => FinAlpha.mem_univ q)
    simp only [List.length_map, List.length_range, m] at hle; omega
  . have hfind : forall n, Not ((List.range n).map f).Nodup ->
        Exists fun i : Nat => Exists fun j : Nat => i < j /\ f i = f j := by
      intro n hn; induction n with
      | zero => exact False.elim (hn List.nodup_nil)
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.nodup_append] at hn
        by_cases hk : ((List.range k).map f).Nodup
        . refine Classical.byContradiction (fun hno => hn (And.intro hk (And.intro (by simp)
            (fun x hx y hy heq => ?_))))
          match List.mem_map.mp hx, List.mem_map.mp hy with
          | Exists.intro i (And.intro hi hx'), Exists.intro _ (And.intro hy' hy2) =>
            simp only [List.mem_singleton] at hy'; rw [hy'] at hy2
            exact hno (Exists.intro i (Exists.intro k
              (And.intro (List.mem_range.mp hi) (hx'.trans (heq.trans hy2.symm)))))
        . exact ih hk
    exact hfind m hnd

/-- **Torsion Obstruction (`MonoidSubgroup`):** Every invertible element `g` inside a
`MonoidSubgroup` of a `PreRationalMonoid` must have finite order (`g^k = 1` for `k > 0`). -/
theorem subgroup_torsion_of_preRational {M : Type} [MonoidStr M]
    (hM : PreRationalMonoid M) (G : MonoidSubgroup M) {g : M} (hg : G.mem g) :
    Exists fun k : Nat => 0 < k /\ powM g k = MonoidStr.one := by
  let f : Bool -> M := fun b => if b then g else G.inv g
  match hM Bool (evalWordMorphism f) MonoidStr.one with
  | Exists.intro d hd =>
    let qSeq : Nat -> d.Q := fun k => d.run d.start (List.replicate k true)
    match pigeonhole_range qSeq with
    | Exists.intro i (Exists.intro j (And.intro hij heq)) =>
      have hrun : d.run d.start (List.replicate i true ++ List.replicate i false) =
          d.run d.start (List.replicate j true ++ List.replicate i false) := by
        rw [FinDFA.run_append, FinDFA.run_append]; exact congrArg (fun q => d.run q _) heq
      have hacc1 : d.Accepts (List.replicate i true ++ List.replicate i false) := (hd _).mp (by
        change evalWord f (List.replicate i true ++ List.replicate i false) = MonoidStr.one
        rw [evalWord_append, evalWord_rep_powM, evalWord_rep_powM]
        rw [<- Nat.add_zero i]; exact powM_mul_inv_cancel g (G.inv g) (G.mul_inv hg) i 0)
      have hacc2 : d.Accepts (List.replicate j true ++ List.replicate i false) := by
        change d.accept (d.run d.start (List.replicate j true ++ List.replicate i false)) = true
        rw [<- hrun]; exact hacc1
      have hev2 := (hd _).mpr hacc2
      change evalWord f (List.replicate j true ++ List.replicate i false) = MonoidStr.one at hev2
      rw [evalWord_append, evalWord_rep_powM, evalWord_rep_powM] at hev2
      have hdecomp : powM g j = powM g (i + (j - i)) :=
        congrArg (powM g) (Nat.add_sub_of_le (Nat.le_of_lt hij)).symm
      change MonoidStr.mul (powM g j) (powM (G.inv g) i) = MonoidStr.one at hev2
      rw [hdecomp, powM_mul_inv_cancel g (G.inv g) (G.mul_inv hg) i (j - i)] at hev2
      exact Exists.intro (j - i) (And.intro (Nat.sub_pos_of_lt hij) hev2)

/-- Finite cyclic group elements `Z/(n+1)Z` witnessing a pre-rational `MonoidSubgroup`. -/
structure ZModElem (n : Nat) where
  val : Fin (n + 1)
  deriving DecidableEq

/-- `FinAlpha` instance for `ZModElem n`. -/
instance (n : Nat) : FinAlpha (ZModElem n) where
  univ := (finList (n + 1)).map ZModElem.mk
  mem_univ x := List.mem_map.mpr (Exists.intro x.val (And.intro (mem_finList x.val) rfl))
  nodup_univ := by
    have hrec : forall xs : List (Fin (n + 1)), xs.Nodup -> (xs.map ZModElem.mk).Nodup := by
      intro xs hn; induction xs with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
        have hc := List.nodup_cons.mp hn
        refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (ih hc.2))
        match List.mem_map.mp hm with
        | Exists.intro b (And.intro hb heq) => injection heq with hab; subst hab; exact hc.1 hb
    exact hrec _ (nodup_finList (n + 1))

/-- Modular addition monoid on `ZModElem n`. -/
instance (n : Nat) : MonoidStr (ZModElem n) where
  one := { val := Fin.mk 0 (Nat.zero_lt_succ n) }
  mul a b := { val := Fin.mk ((a.val.val + b.val.val) % (n + 1)) (Nat.mod_lt _ (Nat.zero_lt_succ n)) }
  mul_assoc a b c := congrArg ZModElem.mk (Fin.ext (by
    change ((a.val.val + b.val.val) % (n + 1) + c.val.val) % (n + 1) =
      (a.val.val + (b.val.val + c.val.val) % (n + 1)) % (n + 1)
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]))
  one_mul a := congrArg ZModElem.mk (Fin.ext (by
    change (0 + a.val.val) % (n + 1) = a.val.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.val.isLt]))
  mul_one a := congrArg ZModElem.mk (Fin.ext (by
    change (a.val.val + 0) % (n + 1) = a.val.val; rw [Nat.add_zero, Nat.mod_eq_of_lt a.val.isLt]))

/-- Full `MonoidSubgroup` structure on finite cyclic group `ZModElem n`. -/
def zmodSubgroup (n : Nat) : MonoidSubgroup (ZModElem n) where
  mem _ := True; one_mem := trivial; mul_mem _ _ := trivial
  inv a := { val := Fin.mk ((n + 1 - a.val.val) % (n + 1)) (Nat.mod_lt _ (Nat.zero_lt_succ n)) }
  inv_mem _ := trivial
  mul_inv {a} _ := congrArg ZModElem.mk (Fin.ext (by
    change (a.val.val + (n + 1 - a.val.val) % (n + 1)) % (n + 1) = 0
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.le_of_lt a.val.isLt), Nat.mod_self]))
  inv_mul {a} _ := congrArg ZModElem.mk (Fin.ext (by
    change ((n + 1 - a.val.val) % (n + 1) + a.val.val) % (n + 1) = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.val.isLt), Nat.mod_self]))

/-- Every finite cyclic group `ZModElem n` (and its `MonoidSubgroup`) is pre-rational. -/
theorem zmodSubgroup_preRational (n : Nat) :
    PreRationalMonoid (Subtype (zmodSubgroup n).mem) :=
  subgroup_preRational (zmodSubgroup n) (finiteMonoid_preRational (ZModElem n))

/-- Full additive integer group `Int` as a `MonoidSubgroup Int`, which fails pre-rationality. -/
def intFullSubgroup : MonoidSubgroup Int where
  mem _ := True
  one_mem := trivial
  mul_mem _ _ := trivial
  inv a := -a
  inv_mem _ := trivial
  mul_inv _ := Int.add_right_neg _
  inv_mul _ := Int.add_left_neg _

/-- Negative subgroup separation: `intFullSubgroup` fails `PreRationalMonoid`. -/
theorem intSubgroup_not_preRational : Not (PreRationalMonoid (Subtype intFullSubgroup.mem)) := fun h => by
  let iso : MonoidIso (Subtype intFullSubgroup.mem) Int :=
    { hom := { toFun := Subtype.val, map_one := rfl, map_mul := fun _ _ => rfl }
      invFun := fun z => Subtype.mk z trivial
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hint : PreRationalMonoid Int := preRational_of_iso iso h
  have ht := subgroup_torsion_of_preRational hint intFullSubgroup (g := (1 : Int)) trivial
  match ht with
  | Exists.intro k (And.intro hk heq) =>
    have hpow : forall m : Nat, powM (1 : Int) m = (m : Int) := fun m => by
      induction m with | zero => rfl | succ m ih => change 1 + powM (1 : Int) m = _; rw [ih]; omega
    rw [hpow k] at heq
    change (k : Int) = 0 at heq
    omega

/-- Free commutative monoid `(A -> Nat, +, 0)` over alphabet `A` (`Section 2`). -/
structure FreeCommMonoid (A : Type) : Type where
  count : A -> Nat

/-- Extensionality for `FreeCommMonoid A`. -/
theorem FreeCommMonoid.ext {A : Type} {x y : FreeCommMonoid A}
    (h : forall a : A, x.count a = y.count a) : x = y := by
  have hc : x.count = y.count := funext h
  cases x; cases y; subst hc; rfl

/-- Additive monoid structure on `FreeCommMonoid A`. -/
instance {A : Type} : MonoidStr (FreeCommMonoid A) where
  one := { count := fun _ => 0 }
  mul x y := { count := fun a => x.count a + y.count a }
  mul_assoc x y z := FreeCommMonoid.ext (fun a => Nat.add_assoc (x.count a) (y.count a) (z.count a))
  one_mul x := FreeCommMonoid.ext (fun a => Nat.zero_add (x.count a))
  mul_one x := FreeCommMonoid.ext (fun a => Nat.add_zero (x.count a))

/-- Commutativity of multiplication in `FreeCommMonoid A`. -/
theorem FreeCommMonoid.mul_comm {A : Type} (x y : FreeCommMonoid A) :
    MonoidStr.mul x y = MonoidStr.mul y x :=
  FreeCommMonoid.ext (fun a => Nat.add_comm (x.count a) (y.count a))

/-- `DecidableEq` instance for `FreeCommMonoid A` over finite `[FinAlpha A]`. -/
instance {A : Type} [FinAlpha A] : DecidableEq (FreeCommMonoid A) := fun x y =>
  if h : (FinAlpha.univ : List A).all (fun a => decide (x.count a = y.count a)) = true then
    isTrue (FreeCommMonoid.ext (fun a => of_decide_eq_true ((List.all_eq_true.mp h) a (FinAlpha.mem_univ a))))
  else
    isFalse (fun heq => h (List.all_eq_true.mpr (fun a _ => decide_eq_true (congrArg (fun z => z.count a) heq))))

private def fcmLookup {A : Type} [DecidableEq A] : List A -> List Nat -> A -> Nat
  | a :: as, n :: ns, x => if x = a then n else fcmLookup as ns x
  | _, _, _ => 0

private theorem fcmLookup_map {A : Type} [DecidableEq A] (as : List A) (hn : as.Nodup) (f : A -> Nat)
    {x : A} (hx : Membership.mem as x) : fcmLookup as (as.map f) x = f x := by
  induction as with
  | nil => cases hx
  | cons a as ih =>
    have hc := List.nodup_cons.mp hn
    dsimp only [List.map, fcmLookup]
    by_cases hxa : x = a
    . subst hxa; simp
    . simp only [hxa, ite_false]
      exact ih hc.2 ((List.mem_cons.mp hx).resolve_left hxa)

/-- `CountableType` instance for `FreeCommMonoid A` over finite `[FinAlpha A] [DecidableEq A]`. -/
instance {A : Type} [FinAlpha A] [DecidableEq A] : CountableType (FreeCommMonoid A) where
  encode x := encodeList ((FinAlpha.univ : List A).map x.count)
  decode k := (decodeList k).map (fun ns => { count := fcmLookup FinAlpha.univ ns })
  decode_encode x := by
    rw [decodeList_encodeList]; dsimp only [Option.map]
    exact congrArg some (FreeCommMonoid.ext (fun a =>
      fcmLookup_map FinAlpha.univ FinAlpha.nodup_univ x.count (FinAlpha.mem_univ a)))

private def fcmPrefixesAux {A : Type} [DecidableEq A] : List A -> (A -> Nat) -> List (A -> Nat)
  | [], _ => [fun _ => 0]
  | a :: as, g =>
    (List.range (g a + 1)).flatMap (fun k =>
      (fcmPrefixesAux as g).map (fun rest x => if x = a then k else rest x))

private theorem fcmPrefixesAux_complete {A : Type} [DecidableEq A] (as : List A) (hn : as.Nodup)
    (f g : A -> Nat) (hle : forall a, Membership.mem as a -> f a <= g a) :
    Exists fun h => Membership.mem (fcmPrefixesAux as g) h /\ forall a, Membership.mem as a -> h a = f a := by
  induction as with
  | nil => exact Exists.intro (fun _ => 0) (And.intro (List.Mem.head _) (fun _ hm => by cases hm))
  | cons a as ih =>
    have hc := List.nodup_cons.mp hn
    match ih hc.2 (fun x hx => hle x (List.Mem.tail _ hx)) with
    | Exists.intro rest (And.intro hmem hrest) =>
      refine Exists.intro (fun x => if x = a then f a else rest x) (And.intro ?_ (fun x hx => ?_))
      . simp only [fcmPrefixesAux, List.mem_flatMap, List.mem_map]
        refine Exists.intro (f a) (And.intro (List.mem_range.mpr (Nat.lt_succ_of_le (hle a (List.Mem.head _))))
          (Exists.intro rest (And.intro hmem rfl)))
      . rcases List.mem_cons.mp hx with rfl | hxt
        . simp
        . have hne : Not (x = a) := fun he => hc.1 (by subst he; exact hxt)
          simp [hne, hrest x hxt]

/-- Computable prefix enumeration for `FreeCommMonoid A`. -/
def freeCommMonoid_effectivePrefixes {A : Type} [FinAlpha A] [DecidableEq A] :
    EffectivePrefixes (FreeCommMonoid A) where
  prefixesOf g := (fcmPrefixesAux FinAlpha.univ g.count).map FreeCommMonoid.mk
  mem_prefixesOf g p p' hmul := by
    have hle : forall a : A, Membership.mem (FinAlpha.univ : List A) a -> p.count a <= g.count a := fun a _ => by
      have ha := congrArg (fun z : FreeCommMonoid A => z.count a) hmul
      change p.count a + p'.count a = g.count a at ha
      omega
    match fcmPrefixesAux_complete FinAlpha.univ FinAlpha.nodup_univ p.count g.count hle with
    | Exists.intro h (And.intro hmem heq) =>
      refine List.mem_map.mpr (Exists.intro h (And.intro hmem ?_))
      exact FreeCommMonoid.ext (fun a => heq a (FinAlpha.mem_univ a))

/-- `FreeCommMonoid A` has the finite-prefix property (`Lemma 2`). -/
theorem freeCommMonoid_finitePrefixes {A : Type} [FinAlpha A] [DecidableEq A] :
    FinitePrefixes (FreeCommMonoid A) :=
  fun g => Exists.intro (freeCommMonoid_effectivePrefixes.prefixesOf g)
    (fun p hp => by cases hp with | intro p' hmul => exact freeCommMonoid_effectivePrefixes.mem_prefixesOf g p p' hmul)

/-- `FreeCommMonoid A` is effectively pre-rational (`Section 2`). -/
def freeCommMonoid_effectivePreRational {A : Type} [FinAlpha A] [DecidableEq A] :
    EffectivePreRational (FreeCommMonoid A) :=
  lemma2_effectivePrefixes_effectivePreRational freeCommMonoid_effectivePrefixes

/-- `FreeCommMonoid A` is pre-rational (`Section 2`). -/
theorem freeCommMonoid_preRational {A : Type} [FinAlpha A] [DecidableEq A] :
    PreRationalMonoid (FreeCommMonoid A) :=
  effectivePreRational_to_preRational freeCommMonoid_effectivePreRational

/-- Monoid congruence relation on `M`: equivalence relation compatible with multiplication. -/
structure MonoidCongruence (M : Type) [MonoidStr M] where
  rel : M -> M -> Prop
  refl : forall x : M, rel x x
  symm : forall {x y : M}, rel x y -> rel y x
  trans : forall {x y z : M}, rel x y -> rel y z -> rel x z
  mul_congr : forall {a1 a2 b1 b2 : M}, rel a1 a2 -> rel b1 b2 -> rel (MonoidStr.mul a1 b1) (MonoidStr.mul a2 b2)

/-- Convert a `MonoidCongruence M` into a Lean `Setoid M`. -/
def MonoidCongruence.toSetoid {M : Type} [MonoidStr M] (C : MonoidCongruence M) : Setoid M where
  r := C.rel
  iseqv := { refl := C.refl, symm := C.symm, trans := C.trans }

/-- Quotient monoid `M / C` formed by a `MonoidCongruence`. -/
abbrev QuotientMonoid {M : Type} [MonoidStr M] (C : MonoidCongruence M) : Type :=
  Quotient C.toSetoid

private def quotLift2 {M B : Type} {s : Setoid M} (f : M -> M -> B)
    (h : forall a1 a2 b1 b2, s.r a1 a2 -> s.r b1 b2 -> f a1 b1 = f a2 b2)
    (x y : Quotient s) : B :=
  Quotient.lift (fun a => Quotient.lift (f a) (fun _ _ hb => h a a _ _ (s.iseqv.refl a) hb) y)
    (fun a1 a2 ha => by
      induction y using Quotient.ind with | _ b => exact h a1 a2 b b ha (s.iseqv.refl b)) x

/-- Induced monoid structure on `QuotientMonoid C`. -/
instance {M : Type} [MonoidStr M] (C : MonoidCongruence M) : MonoidStr (QuotientMonoid C) where
  one := Quotient.mk C.toSetoid MonoidStr.one
  mul := quotLift2 (fun a b => Quotient.mk C.toSetoid (MonoidStr.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (C.mul_congr ha hb))
  mul_assoc := Quotient.ind (fun a => Quotient.ind (fun b => Quotient.ind (fun c =>
    congrArg (Quotient.mk C.toSetoid) (MonoidStr.mul_assoc a b c))))
  one_mul := Quotient.ind (fun a => congrArg (Quotient.mk C.toSetoid) (MonoidStr.one_mul a))
  mul_one := Quotient.ind (fun a => congrArg (Quotient.mk C.toSetoid) (MonoidStr.mul_one a))

private theorem isRegular_foldUnion {A M : Type} [FinAlpha A] [DecidableEq A] [MonoidStr M]
    (f : A -> M) (hpre : forall x : M, IsRegular (fun w : List A => evalWord f w = x))
    (xs : List M) : IsRegular (fun w : List A => Exists fun x => Membership.mem xs x /\ evalWord f w = x) := by
  induction xs with
  | nil =>
    refine Exists.intro { Q := Unit, start := (), step := fun _ _ => (), accept := fun _ => false } (fun w => ?_)
    have hrun : forall (q : Unit) (u : List A),
        FinDFA.run ({ Q := Unit, start := (), step := fun _ _ => (), accept := fun _ => false } : FinDFA A)
          q u = () := fun _ u => by induction u with | nil => rfl | cons _ _ ih => exact ih
    refine Iff.intro (fun h => match h with | Exists.intro _ (And.intro hm _) => by cases hm)
      (fun h => by change false = true at h; have _ := hrun () w; cases h)
  | cons a xs ih =>
    match isRegular_union (hpre a) ih with
    | Exists.intro d hd =>
      refine Exists.intro d (fun w => Iff.trans ?_ (hd w))
      refine Iff.intro (fun h => match h with
        | Exists.intro x (And.intro hm hev) => (List.mem_cons.mp hm).elim
            (fun r => Or.inl (by rw [<- r]; exact hev)) (fun ht => Or.inr (Exists.intro x (And.intro ht hev))))
        (fun h => h.elim (fun hev => Exists.intro a (And.intro (List.Mem.head _) hev)) (fun htail =>
          match htail with | Exists.intro x (And.intro ht hev) => Exists.intro x (And.intro (List.Mem.tail _ ht) hev)))

/-- A quotient of a `PreRationalMonoid` by a congruence whose classes are finite is pre-rational. -/
theorem quotientMonoid_preRational_of_finiteClasses {M : Type} [MonoidStr M]
    (hM : PreRationalMonoid M) (C : MonoidCongruence M)
    (hfin : forall m : M, Exists fun reps : List M => forall x : M, C.rel m x -> Membership.mem reps x) :
    PreRationalMonoid (QuotientMonoid C) := by
  classical
  intro A _ _ mu q
  match Quotient.exists_rep q with
  | Exists.intro m hm =>
    let f : A -> M := fun a => Classical.choose (Quotient.exists_rep (mu.toFun [a]))
    have hf : forall a : A, Quotient.mk C.toSetoid (f a) = mu.toFun [a] :=
      fun a => Classical.choose_spec (Quotient.exists_rep (mu.toFun [a]))
    have hlift : forall w : List A, Quotient.mk C.toSetoid (evalWord f w) = mu.toFun w := fun w => by
      induction w with
      | nil => exact mu.map_one.symm
      | cons a w ih =>
        have hc : (a :: w) = MonoidStr.mul [a] w := rfl
        have hmul : Quotient.mk C.toSetoid (MonoidStr.mul (f a) (evalWord f w)) =
            MonoidStr.mul (Quotient.mk C.toSetoid (f a)) (Quotient.mk C.toSetoid (evalWord f w)) := rfl
        change Quotient.mk C.toSetoid (MonoidStr.mul (f a) (evalWord f w)) = mu.toFun (a :: w)
        rw [hmul, hc, mu.map_mul, <- hf a, <- ih]
    match hfin m with
    | Exists.intro reps hreps =>
      let exactReps := reps.filter (fun x => decide (C.rel m x))
      have hreg := isRegular_foldUnion f (fun x => hM A (evalWordMorphism f) x) exactReps
      match hreg with
      | Exists.intro d hd =>
        refine Exists.intro d (fun w => Iff.trans (Iff.intro (fun hw => ?_) (fun hw => ?_)) (hd w))
        . have hrel : C.rel m (evalWord f w) := Quotient.exact (hm.trans (hw.symm.trans (hlift w).symm))
          have hmem : Membership.mem exactReps (evalWord f w) :=
            List.mem_filter.mpr (And.intro (hreps _ hrel) (decide_eq_true hrel))
          exact Exists.intro (evalWord f w) (And.intro hmem rfl)
        . match hw with
          | Exists.intro x (And.intro hx hev) =>
            have hs := Quotient.sound (s := C.toSetoid) (of_decide_eq_true (List.mem_filter.mp hx).2)
            dsimp only; rw [<- hlift w, hev, <- hm]; exact hs.symm

private def boolToInt (b : Bool) : Int := if b then 1 else -1

/-- Congruence on `List Bool` equating words with the same signed sum in `Int`. -/
def intSumCongr : MonoidCongruence (List Bool) where
  rel u v := evalWord boolToInt u = evalWord boolToInt v
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2
  mul_congr {u1 u2 v1 v2} h1 h2 := by
    change evalWord boolToInt (u1 ++ v1) = evalWord boolToInt (u2 ++ v2)
    rw [evalWord_append, evalWord_append, h1, h2]

private theorem evalWord_boolToInt_rep (b : Bool) (n : Nat) :
    evalWord boolToInt (List.replicate n b) = if b then (n : Int) else -(n : Int) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih => cases b <;> simp [List.replicate_succ, evalWord, boolToInt, ih, MonoidStr.mul] <;> omega

private theorem evalWord_boolToInt_ofInt (z : Int) :
    evalWord boolToInt
      (if 0 <= z then List.replicate z.toNat true else List.replicate (-z).toNat false) = z := by
  split <;> rw [evalWord_boolToInt_rep] <;> simp <;> omega

/-- Negative quotient separation: `List Bool` is effectively pre-rational, yet its congruence
quotient `QuotientMonoid intSumCongr` (isomorphic to `Int`) is NOT pre-rational. -/
theorem quotientMonoid_int_not_preRational :
    Not (PreRationalMonoid (QuotientMonoid intSumCongr)) := by
  let toInt : QuotientMonoid intSumCongr -> Int := Quotient.lift (evalWord boolToInt) (fun _ _ h => h)
  let ofInt : Int -> QuotientMonoid intSumCongr := fun z => Quotient.mk intSumCongr.toSetoid
    (if 0 <= z then List.replicate z.toNat true else List.replicate (-z).toNat false)
  have iso : MonoidIso (QuotientMonoid intSumCongr) Int :=
    { hom :=
        { toFun := toInt
          map_one := rfl
          map_mul := fun x y => by
            induction x using Quotient.ind with | _ u =>
            induction y using Quotient.ind with | _ v =>
            change evalWord boolToInt (u ++ v) = evalWord boolToInt u + evalWord boolToInt v
            exact evalWord_append boolToInt u v }
      invFun := ofInt
      left_inv := Quotient.ind (fun u =>
        Quotient.sound (s := intSumCongr.toSetoid) (evalWord_boolToInt_ofInt (evalWord boolToInt u)))
      right_inv := evalWord_boolToInt_ofInt }
  exact fun h => int_not_preRational (preRational_of_iso iso h)

/-- Letter-count permutation congruence on `List A`. -/
def permCongr (A : Type) [DecidableEq A] : MonoidCongruence (List A) where
  rel u v := forall a : A, u.count a = v.count a
  refl _ _ := rfl
  symm h a := (h a).symm
  trans h1 h2 a := (h1 a).trans (h2 a)
  mul_congr {u1 u2 v1 v2} h1 h2 a := by
    change (u1 ++ v1).count a = (u2 ++ v2).count a
    rw [List.count_append, List.count_append, h1 a, h2 a]

private def permRepList {A : Type} : List A -> FreeCommMonoid A -> List A
  | [], _ => []
  | a :: as, f => List.replicate (f.count a) a ++ permRepList as f

private theorem permRepList_count {A : Type} [DecidableEq A] (as : List A) (hn : as.Nodup)
    (f : FreeCommMonoid A) (x : A) :
    (permRepList as f).count x = if Membership.mem as x then f.count x else 0 := by
  induction as with
  | nil => simp [permRepList]
  | cons a as ih =>
    have hc := List.nodup_cons.mp hn
    dsimp only [permRepList]
    rw [List.count_append, List.count_replicate, ih hc.2]
    by_cases hxa : x = a
    . subst hxa; simp [hc.1]
    . have hne : Not (a = x) := fun h => hxa h.symm
      simp [hxa, hne]

/-- Permutation quotient `QuotientMonoid (permCongr A)` is isomorphic to `FreeCommMonoid A`
and is therefore pre-rational. -/
theorem permQuotient_preRational {A : Type} [FinAlpha A] [DecidableEq A] :
    PreRationalMonoid (QuotientMonoid (permCongr A)) := by
  let wordToFCM : List A -> FreeCommMonoid A := fun w => { count := fun a => w.count a }
  let g := permRepList (FinAlpha.univ : List A)
  have hg : forall f a, (g f).count a = f.count a := fun f a => by
    rw [permRepList_count FinAlpha.univ FinAlpha.nodup_univ f a]; simp [FinAlpha.mem_univ]
  have iso : MonoidIso (FreeCommMonoid A) (QuotientMonoid (permCongr A)) :=
    { hom :=
        { toFun := fun f => Quotient.mk (permCongr A).toSetoid (g f)
          map_one := Quotient.sound (fun a => by
            change (g MonoidStr.one).count a = ([] : List A).count a; rw [hg]; rfl)
          map_mul := fun f1 f2 => Quotient.sound (s := (permCongr A).toSetoid) (fun a => by
            change (g (MonoidStr.mul f1 f2)).count a = (g f1 ++ g f2).count a
            rw [List.count_append, hg, hg, hg]; rfl) }
      invFun := Quotient.lift wordToFCM (fun _ _ h => FreeCommMonoid.ext h)
      left_inv := fun f => FreeCommMonoid.ext (fun a => hg f a)
      right_inv := Quotient.ind (fun u => Quotient.sound (fun a => hg (wordToFCM u) a)) }
  exact preRational_of_iso iso freeCommMonoid_preRational

/-! ## Section 3: Executable Realizations (`Nat x Nat`, `Figure 1`, Binary Fractions, `Section 7`) -/

private theorem isSem_scaleGen_prod {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M]
    [CountableType M] [DecidableEq M] (c : K) (m0 : M) :
    (WExp.mul (WExp.const c) (WExp.gen m0)).IsSem
      (fun m => if m = m0 then c else SemiringStr.zero) := by
  refine WExp.IsSem.mul (WExp.IsSem.const c _ (fun _ => rfl)) (WExp.IsSem.gen m0 _ (fun _ => rfl))
    (fun m => ?_)
  let f : Prod M M -> K := fun p => SemiringStr.mul (if p.1 = MonoidStr.one then c else SemiringStr.zero)
    (if p.2 = m0 then SemiringStr.one else SemiringStr.zero)
  by_cases hm : m = m0
  . subst hm; simp only [ite_true]
    have hs := sumOver_singleton (K := K) (MonoidStr.one, m) f
    have hval : f (MonoidStr.one, m) = c := by simp [f, SemiringStr.mul_one]
    rw [hval] at hs
    refine (sumOver_support (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m) f c).mpr ?_
    have hs' := (sumOver_support (fun p : Prod M M => p = (MonoidStr.one, m)) f c).mp hs
    exact (sumOver_congr (fun p => by
      refine Iff.intro (fun h => And.intro (by rw [h.1]; exact MonoidStr.one_mul m) h.2)
        (fun h => And.intro ?_ h.2)
      by_cases h1 : p.1 = MonoidStr.one
      . by_cases h2 : p.2 = m
        . cases p; simp_all
        . exfalso; apply h.2; simp [f, h2, SemiringStr.mul_zero]
      . exfalso; apply h.2; simp [f, h1, SemiringStr.zero_mul]) (fun _ _ => rfl)).mp hs'
  . simp only [hm, ite_false]
    refine sumOver_allZero (K := K) (fun p : Prod M M => MonoidStr.mul p.1 p.2 = m) f (fun p hab => ?_)
    by_cases ha : p.1 = MonoidStr.one
    . have hbm : Not (p.2 = m0) := by intro hb; apply hm; rw [<- hab, ha, hb, MonoidStr.one_mul]
      simp [f, ha, hbm, SemiringStr.mul_zero]
    . simp [f, ha, SemiringStr.zero_mul]

/-- Concrete weighted expression `(2*(1,0) + 3*(0,1)) * (5*(1,0) + 7*(0,1))` over
`NatInfty` and `(Nat x Nat, +)`. -/
def nat2SampleWExp : WExp NatInfty (Prod Nat Nat) :=
  .mul
    (.add (.mul (.const (.finite 2)) (.gen (1, 0))) (.mul (.const (.finite 3)) (.gen (0, 1))))
    (.add (.mul (.const (.finite 5)) (.gen (1, 0))) (.mul (.const (.finite 7)) (.gen (0, 1))))

/-- Exact quantitative semantics of `nat2SampleWExp`:
`(2, 0) -> 10`, `(1, 1) -> 29`, `(0, 2) -> 21`, and `0` elsewhere. -/
def nat2SampleSem : Prod Nat Nat -> NatInfty
  | (2, 0) => .finite 10 | (1, 1) => .finite 29 | (0, 2) => .finite 21 | _ => .finite 0

/-- Exact ambiguity profile of `nat2SampleWExp`:
`(2, 0) -> 1`, `(1, 1) -> 2`, `(0, 2) -> 1`, and `0` elsewhere. -/
def nat2SampleAmb : Prod Nat Nat -> NatInfty
  | (2, 0) => .finite 1 | (1, 1) => .finite 2 | (0, 2) => .finite 1 | _ => .finite 0

private theorem isSem_nat2_bi_mul {K : Type} [RationallyAdditiveSemiring K]
    (a10 a01 b10 b01 : K) (s : Prod Nat Nat -> K)
    (h20 : s (2, 0) = SemiringStr.mul a10 b10)
    (h11 : s (1, 1) = SemiringStr.add (SemiringStr.mul a10 b01) (SemiringStr.mul a01 b10))
    (h02 : s (0, 2) = SemiringStr.mul a01 b01)
    (hz : forall m, Not (m = (2, 0)) -> Not (m = (1, 1)) -> Not (m = (0, 2)) -> s m = SemiringStr.zero) :
    (WExp.mul
      (.add (.mul (.const a10) (.gen (1, 0))) (.mul (.const a01) (.gen (0, 1))))
      (.add (.mul (.const b10) (.gen (1, 0))) (.mul (.const b01) (.gen (0, 1))))).IsSem s := by
  let sU : Prod Nat Nat -> K := fun m => SemiringStr.add (if m = (1, 0) then a10 else SemiringStr.zero)
    (if m = (0, 1) then a01 else SemiringStr.zero)
  let sV : Prod Nat Nat -> K := fun m => SemiringStr.add (if m = (1, 0) then b10 else SemiringStr.zero)
    (if m = (0, 1) then b01 else SemiringStr.zero)
  refine WExp.IsSem.mul
    (WExp.IsSem.add (isSem_scaleGen_prod a10 (1, 0)) (isSem_scaleGen_prod a01 (0, 1)) (fun _ => rfl))
    (WExp.IsSem.add (isSem_scaleGen_prod b10 (1, 0)) (isSem_scaleGen_prod b01 (0, 1)) (fun _ => rfl))
    (fun m => ?_)
  let f := fun p : Prod (Prod Nat Nat) (Prod Nat Nat) => SemiringStr.mul (sU p.1) (sV p.2)
  have hchar : forall p : Prod (Prod Nat Nat) (Prod Nat Nat), Not (f p = SemiringStr.zero) ->
      (p.1 = (1, 0) \/ p.1 = (0, 1)) /\ (p.2 = (1, 0) \/ p.2 = (0, 1)) := fun p hnz => by
    have h1 : p.1 = (1, 0) \/ p.1 = (0, 1) :=
      if ha : p.1 = (1, 0) then Or.inl ha else if hb : p.1 = (0, 1) then Or.inr hb
      else False.elim (hnz (by simp [f, sU, ha, hb, SemiringStr.zero_add, SemiringStr.zero_mul]))
    have h2 : p.2 = (1, 0) \/ p.2 = (0, 1) :=
      if ha : p.2 = (1, 0) then Or.inl ha else if hb : p.2 = (0, 1) then Or.inr hb
      else False.elim (hnz (by simp [f, sV, ha, hb, SemiringStr.zero_add, SemiringStr.mul_zero]))
    exact And.intro h1 h2
  have hsup : forall p1 p2 : Prod Nat Nat,
      (forall q : Prod (Prod Nat Nat) (Prod Nat Nat),
        MonoidStr.mul q.1 q.2 = MonoidStr.mul p1 p2 -> Not (f q = SemiringStr.zero) -> q = (p1, p2)) ->
      SumOver K (fun q => MonoidStr.mul q.1 q.2 = MonoidStr.mul p1 p2) f (f (p1, p2)) := fun p1 p2 huniq => by
    refine (sumOver_support _ f (f (p1, p2))).mpr ?_
    by_cases hfz : f (p1, p2) = SemiringStr.zero
    . rw [hfz]; exact sumOver_allZero _ _ (fun q hq => False.elim (hq.2 (by rw [huniq q hq.1 hq.2]; exact hfz)))
    . have hs := (sumOver_support (fun q => q = (p1, p2)) f (f (p1, p2))).mp (sumOver_singleton (p1, p2) f)
      exact (sumOver_congr (fun q => Iff.intro (fun hq => And.intro (by rw [hq.1]) hq.2)
        (fun hq => And.intro (huniq q hq.1 hq.2) hq.2)) (fun _ _ => rfl)).mp hs
  have hdiag : forall d : Prod Nat Nat, (d = (1, 0) \/ d = (0, 1)) ->
      forall q : Prod (Prod Nat Nat) (Prod Nat Nat),
        MonoidStr.mul q.1 q.2 = MonoidStr.mul d d -> Not (f q = SemiringStr.zero) -> q = (d, d) := by
    intro d hd q hqm hnz; have hc := hchar q hnz
    rcases hd with rfl | rfl <;> rcases hc.1 with h1 | h1 <;> rcases hc.2 with h2 | h2 <;>
      simp [h1, h2, MonoidStr.mul] at hqm
    . exact Prod.ext h1 h2
    . exact Prod.ext h1 h2
  by_cases hm20 : m = (2, 0)
  . subst hm20
    have hf20 : f ((1, 0), (1, 0)) = SemiringStr.mul a10 b10 := by simp [f, sU, sV, SemiringStr.add_zero]
    rw [h20, <- hf20]; exact hsup (1, 0) (1, 0) (hdiag (1, 0) (Or.inl rfl))
  . by_cases hm11 : m = (1, 1)
    . subst hm11; rw [h11]
      let pA : Prod (Prod Nat Nat) (Prod Nat Nat) := ((1, 0), (0, 1))
      let pB : Prod (Prod Nat Nat) (Prod Nat Nat) := ((0, 1), (1, 0))
      have hfA : f pA = SemiringStr.mul a10 b01 := by simp [f, pA, sU, sV, SemiringStr.add_zero, SemiringStr.zero_add]
      have hfB : f pB = SemiringStr.mul a01 b10 := by simp [f, pB, sU, sV, SemiringStr.add_zero, SemiringStr.zero_add]
      rw [<- hfA, <- hfB]
      have hu := (sumOver_support (fun q => q = pA \/ q = pB) f (SemiringStr.add (f pA) (f pB))).mp
        (sumOver_disjoint_union (K := K) (P1 := fun q => q = pA) (P2 := fun q => q = pB) (f := f)
          (fun q h => by have he := h.1.symm.trans h.2; simp [pA, pB] at he)
          (sumOver_singleton pA f) (sumOver_singleton pB f))
      refine (sumOver_support _ f (SemiringStr.add (f pA) (f pB))).mpr ((sumOver_congr (fun q => Iff.intro
        (fun hq => And.intro (by rcases hq.1 with rfl | rfl <;> rfl) hq.2) (fun hq => And.intro (by
          have hc := hchar q hq.2
          rcases hc.1 with h1 | h1 <;> rcases hc.2 with h2 | h2 <;> simp [h1, h2, MonoidStr.mul] at hq
          . exact Or.inl (Prod.ext h1 h2)
          . exact Or.inr (Prod.ext h1 h2)) hq.2)) (fun _ _ => rfl)).mp hu)
    . by_cases hm02 : m = (0, 2)
      . subst hm02
        have hf02 : f ((0, 1), (0, 1)) = SemiringStr.mul a01 b01 := by simp [f, sU, sV, SemiringStr.zero_add]
        rw [h02, <- hf02]; exact hsup (0, 1) (0, 1) (hdiag (0, 1) (Or.inr rfl))
      . rw [hz m hm20 hm11 hm02]
        refine sumOver_allZero _ f (fun q hqm => Classical.byContradiction (fun hnz => ?_))
        have hc := hchar q hnz
        rcases hc.1 with h1 | h1 <;> rcases hc.2 with h2 | h2 <;>
          first | exact hm20 (by rw [<- hqm, h1, h2]; rfl) | exact hm11 (by rw [<- hqm, h1, h2]; rfl)
                | exact hm02 (by rw [<- hqm, h1, h2]; rfl)

private theorem nat2Sample_off_zero (m : Prod Nat Nat)
    (h1 : Not (m = (2, 0))) (h2 : Not (m = (1, 1))) (h3 : Not (m = (0, 2))) :
    nat2SampleSem m = NatInfty.finite 0 /\ nat2SampleAmb m = NatInfty.finite 0 := by
  cases m with
  | mk a b =>
    match a, b with
    | 2, 0 => exact False.elim (h1 rfl)
    | 1, 1 => exact False.elim (h2 rfl)
    | 0, 2 => exact False.elim (h3 rfl)
    | 0, 0 | 0, 1 | 0, _ + 3 | 1, 0 | 1, _ + 2 | 2, _ + 1 | _ + 3, _ => exact And.intro rfl rfl

/-- `nat2SampleWExp` evaluates to `nat2SampleSem` (`(2,0)->10, (1,1)->29, (0,2)->21`)
with ambiguity `nat2SampleAmb` (`(2,0)->1, (1,1)->2, (0,2)->1`), witnessing both
`Theorem 16` and `Repaired Theorem 19` round-trip translation over `(Nat x Nat, +)`. -/
theorem nat2Sample_roundTrip :
    nat2SampleWExp.IsSem nat2SampleSem /\
    nat2SampleWExp.AmbSem nat2SampleSem nat2SampleAmb /\
    (forall m : Prod Nat Nat, (wexpToAutomaton nat2SampleWExp).Sem m (nat2SampleSem m)) /\
    (automatonToWExp (wexpToAutomaton nat2SampleWExp)).IsSem nat2SampleSem /\
    (Exists fun B : WAutomaton NatInfty (Prod Nat Nat) =>
      B.AmbSem nat2SampleSem nat2SampleAmb) := by
  have hsem : nat2SampleWExp.IsSem nat2SampleSem :=
    isSem_nat2_bi_mul (NatInfty.finite 2) (NatInfty.finite 3) (NatInfty.finite 5) (NatInfty.finite 7)
      nat2SampleSem rfl rfl rfl (fun m h1 h2 h3 => (nat2Sample_off_zero m h1 h2 h3).1)
  have hamb : nat2SampleWExp.AmbSem nat2SampleSem nat2SampleAmb := by
    have hw : nat2SampleWExp.mapWeight liftAmbK = WExp.mul
        (.add (.mul (.const (NatInfty.finite 2, NatInfty.finite 1)) (.gen (1, 0)))
              (.mul (.const (NatInfty.finite 3, NatInfty.finite 1)) (.gen (0, 1))))
        (.add (.mul (.const (NatInfty.finite 5, NatInfty.finite 1)) (.gen (1, 0)))
              (.mul (.const (NatInfty.finite 7, NatInfty.finite 1)) (.gen (0, 1)))) := rfl
    unfold WExp.AmbSem; rw [hw]
    exact isSem_nat2_bi_mul (K := Prod NatInfty NatInfty)
      (NatInfty.finite 2, NatInfty.finite 1) (NatInfty.finite 3, NatInfty.finite 1)
      (NatInfty.finite 5, NatInfty.finite 1) (NatInfty.finite 7, NatInfty.finite 1)
      (fun m => (nat2SampleSem m, nat2SampleAmb m)) rfl rfl rfl
      (fun m h1 h2 h3 => by have hz := nat2Sample_off_zero m h1 h2 h3; exact Prod.ext hz.1 hz.2)
  have hpre : PreRationalMonoid (Prod Nat Nat) :=
    preRationalProduct (effectivePreRational_to_preRational nat_effectivePreRational)
      (effectivePreRational_to_preRational nat_effectivePreRational)
  have ht16 := kleeneTheorem_equivalence (K := NatInfty) hpre
  have hauto : forall m, (wexpToAutomaton nat2SampleWExp).Sem m (nat2SampleSem m) :=
    (ht16.1 nat2SampleWExp nat2SampleSem).mp hsem
  have hrt : (automatonToWExp (wexpToAutomaton nat2SampleWExp)).IsSem nat2SampleSem :=
    (ht16.2 (wexpToAutomaton nat2SampleWExp) nat2SampleSem).mpr hauto
  have h10 : Not ((SemiringStr.one : NatInfty) = SemiringStr.zero) := fun h => by cases h
  match (repaired_theorem19 (K := NatInfty) hpre h10).1 nat2SampleWExp with
  | Exists.intro B hB =>
    exact And.intro hsem (And.intro hamb (And.intro hauto (And.intro hrt
      (Exists.intro B ((hB nat2SampleSem nat2SampleAmb).mp hamb)))))

/-- Concrete `Section 7` realizations bundling `Figure 1` (`[1, -1, 0, 3]` over `TropicalInt`),
binary fractions (`0.101 = 5/8` over `QPlusInfty`), and two-way Kleene/ambiguity equivalences. -/
theorem section7_twoWay_and_concrete_witnesses (A K : Type)
    [FinAlpha A] [DecidableEq A] [DecidableEq K] [RationallyAdditiveSemiring K]
    (h10 : Not ((SemiringStr.one : K) = SemiringStr.zero)) :
    fig1SignedLenWExp.IsSem (fun T : MunnTree Bool => TropicalInt.finite (signedWordLen T.fin)) /\
    (TropicalInt.finite (signedWordLen (evalMunn fig1T1).fin) = .finite 1 /\
      TropicalInt.finite (signedWordLen (evalMunn fig1T2).fin) = .finite (-1) /\
      TropicalInt.finite (signedWordLen (evalMunn fig1T3).fin) = .finite 0 /\
      TropicalInt.finite (signedWordLen (evalMunn fig1T4).fin) = .finite 3) /\
    (binFracWExp.IsSem binFracSem /\ binFracSem (twoWayWordMunn [true, false, true]) =
      QPlusInfty.finite { num := 5, den := 8, den_pos := by omega, coprime := by decide }) /\
    ((forall (W : WExp K (MunnTree (TwoWayAlpha A))) (s : MunnTree (TwoWayAlpha A) -> K),
        W.IsSem s <-> forall m, (wexpToAutomaton W).Sem m (s m)) /\
      (forall (W : WExp K (MunnTree (TwoWayAlpha A))),
        Exists fun B : WAutomaton K (MunnTree (TwoWayAlpha A)) =>
          forall (s : MunnTree (TwoWayAlpha A) -> K) (amb : MunnTree (TwoWayAlpha A) -> NatInfty),
            W.AmbSem s amb <-> B.AmbSem s amb)) :=
  And.intro fig1SignedLenWExp_isSem
    (And.intro fig1_signedLengths
      (And.intro (And.intro binFracWExp_isSem
        ((binFracSem_twoWay [true, false, true]).trans (congrArg QPlusInfty.finite binFracRat_101)))
        (And.intro (twoWay_kleene_equivalence (A := A) (K := K)).1
          (twoWay_amb_equivalence (A := A) (K := K) h10).1)))

/-! ## Section 4: `[Baudru21-P2-1..5]` Controls and `baudru21_master_atlas` -/

/-- **`[Baudru21-P2-1]` Control & Repair:** Literal `Lemma 13` counterexample over `(Int, +)`
and `RatLang Bool`, paired with `repaired_lemma13` (`ExprValidCond` with `F^n`) and `Theorem 12`. -/
theorem baudru21_p2_1_lemma13_ce_and_repair :
    (Exists fun lam : Fin 6 -> Int => Exists fun pi : Fin 6 -> RatLang Bool => Exists fun F : KleeneRegex (Fin 6) =>
      IsUnambigRegex (.star F) /\ ExprValidCond lam pi F /\
      (forall m : Int, Exists (ExprFiberSum lam pi (.star F) m)) /\
      Not ((substRegex lam pi (.star F)).Valid)) /\
    (forall {K M A : Type} [RationallyAdditiveSemiring K] [MonoidStr M] [CountableType M] [DecidableEq M]
      [CountableType A] (lam : A -> M) (pi : A -> K) {E : KleeneRegex A}, IsUnambigRegex E ->
        ((substRegex lam pi E).Valid <-> ExprValidCond lam pi E)) /\
    (forall {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M] [CountableType M] [DecidableEq M],
      PreRationalMonoid M -> forall W : WExp K M, W.Valid) :=
  And.intro literal_lemma13_counterexample
    (And.intro (fun lam pi _ hu => (repaired_lemma13 lam pi hu).1) (fun hpre W => weightedExp_valid hpre W))

private def zeroEdgeAuto : WAutomaton NatInfty Nat where
  Q := Bool; E := Unit; src _ := false; dst _ := true
  label _ := 0; weight _ := SemiringStr.zero; isInit q := !q; isFinal q := q

/-- **`[Baudru21-P2-2]` Control & Repair:** `k = 0` ambiguity counterexample (`amb_zero_counterexample`),
explicit `0`-weight edge pruning separation on `zeroEdgeAuto` (`pruneZero` vs unpruned `amb = 1`),
and `repaired_theorem19` for all `k : Nat`. -/
theorem baudru21_p2_2_thm19_k0_and_zero_pruning :
    (Exists fun s1 : Nat -> Prod NatInfty NatInfty =>
      ((WExp.const (SemiringStr.zero : NatInfty)).mapWeight (fun k => (k, SemiringStr.one))).IsSem s1 /\
        (s1 0).2 = NatInfty.finite 1) /\
    (forall _ : zeroEdgeAuto.pruneZero.E, False) /\
    zeroEdgeAuto.AmbSem (fun _ => SemiringStr.zero) (fun _ => SemiringStr.zero) /\
    (zeroEdgeAuto.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))).Sem 0
      (SemiringStr.zero, NatInfty.finite 1) /\
    (forall {K M : Type} [RationallyAdditiveSemiring K] [DecidableEq K] [MonoidStr M]
      [CountableType M] [DecidableEq M], PreRationalMonoid M ->
      Not ((SemiringStr.one : K) = SemiringStr.zero) ->
      (forall W : WExp K M, Exists fun B : WAutomaton K M =>
        forall s amb, W.AmbSem s amb <-> B.AmbSem s amb)) := by
  have hpr : zeroEdgeAuto.AmbSem (fun _ => SemiringStr.zero) (fun _ => SemiringStr.zero) := fun m => by
    letI : CountableType (zeroEdgeAuto.pruneZero.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))).E :=
      countableOfFinAlpha
    refine sumOver_allZero _ _ (fun u hu => ?_)
    cases u with
    | nil =>
      have hacc : zeroEdgeAuto.pruneZero.AcceptsRun [] := hu.1
      have hno : ((FinAlpha.univ : List Bool).any (fun q => zeroEdgeAuto.isInit q && zeroEdgeAuto.isFinal q)) =
          false := by decide
      change ((FinAlpha.univ : List Bool).any (fun q => zeroEdgeAuto.isInit q && zeroEdgeAuto.isFinal q)) =
        true at hacc
      rw [hno] at hacc; cases hacc
    | cons e _ => exact False.elim (e.property rfl)
  have hunp : (zeroEdgeAuto.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))).Sem 0
      (SemiringStr.zero, NatInfty.finite 1) := by
    let A1 := zeroEdgeAuto.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))
    change WAutomaton.Sem A1 0 (SemiringStr.zero, NatInfty.finite 1)
    unfold WAutomaton.Sem
    letI : CountableType A1.E := countableOfFinAlpha
    have hr_dead : forall u : List A1.E, A1.runDFA.run .dead u = .dead := fun u => by
      induction u with | nil => rfl | cons _ _ ih => exact ih
    have hacc_iff : forall w : List A1.E, (A1.AcceptsRun w /\ evalWord A1.label w = 0) <-> w = [()] := by
      intro w; refine Iff.intro (fun hw => ?_) (fun h => by subst h; exact And.intro rfl rfl)
      cases w with
      | nil =>
        have hno : ((FinAlpha.univ : List Bool).any (fun q => A1.isInit q && A1.isFinal q)) = false := by decide
        have hacc : ((FinAlpha.univ : List Bool).any (fun q => A1.isInit q && A1.isFinal q)) = true := hw.1
        rw [hno] at hacc; cases hacc
      | cons _ tl =>
        cases tl with
        | nil => rfl
        | cons _ _ =>
          have hdead : A1.runDFA.accept (A1.runDFA.run .dead _) = true := hw.1
          rw [hr_dead] at hdead; cases hdead
    have hval : (SemiringStr.zero, NatInfty.finite 1) = evalWordMult A1.weight ([()] : List A1.E) := rfl
    rw [hval]
    exact (sumOver_congr hacc_iff (fun _ _ => rfl)).mpr
      (sumOver_singleton (K := Prod NatInfty NatInfty) ([()] : List A1.E) (evalWordMult A1.weight))
  exact And.intro amb_zero_counterexample.1 (And.intro (fun e => e.property rfl)
    (And.intro hpr (And.intro hunp (fun hpre h10 => (repaired_theorem19 hpre h10).1))))

/-- Explicit two-branch sample weighted expression used in `[Baudru21-P2-3]`. -/
def sampleColW : WExp NatInfty Nat :=
  .add (.mul (.const (.finite 1)) (.gen 0)) (.mul (.const (.finite 1)) (.gen 0))

/-- **`[Baudru21-P2-3]` Control & Bridge:** Disjoint positional coloring `col` over `Sum K M`,
`IsPrefixCode` / `IsUnambigRegex` structural invariant (`Lemma 15`), and semantic preservation (`Lemma 14`). -/
theorem baudru21_p2_3_disjoint_col_and_prefix_code :
    (colAtoms sampleColW).length = 4 /\
    colAtoms sampleColW = [.inl (.finite 1), .inr 0, .inl (.finite 1), .inr 0] /\
    IsUnambigRegex (colFinRegex sampleColW) /\ IsPrefixCode (colFinRegex sampleColW).Lang /\
    (forall {K M : Type} [RationallyAdditiveSemiring K] [MonoidStr M] [CountableType M] [DecidableEq M]
      (W : WExp K M), IsUnambigRegex (colFinRegex W) /\
      (forall s, (substRegex (colLam W) (colPi W) (colFinRegex W)).IsSem s <-> W.IsSem s)) :=
  And.intro rfl (And.intro rfl (And.intro (lemma15_col_unambig sampleColW).1
    (And.intro (lemma15_col_unambig sampleColW).2
      (fun W => And.intro (lemma15_col_unambig W).1 (lemma14_col_sem W)))))

/-- **`[Baudru21-P2-4]` Control & Bridge:** Pre-rationality vs. finite prefixes (`NatInfty`, `Lemma 2`),
torsion & quotient obstructions (`Int`, `intSubgroup`, `intSumCongr`), and `Proposition 21` (`<= |V| * 2^|V|`). -/
theorem baudru21_p2_4_prerat_boundaries_and_quotient :
    (PreRationalMonoid NatInfty /\ Not (FinitePrefixes NatInfty)) /\
    Not (PreRationalMonoid Int) /\ Not (PreRationalMonoid (Subtype intFullSubgroup.mem)) /\
    Not (PreRationalMonoid (QuotientMonoid intSumCongr)) /\
    (forall (A : Type) [FinAlpha A] [DecidableEq A],
      PreRationalMonoid (MunnTree A) /\ PreRationalMonoid (FIM A) /\
      forall T : MunnTree A, (munnPrefixes T).length <= T.verts.length * 2 ^ T.verts.length) :=
  And.intro (And.intro natInfty_preRational natInfty_not_finitePrefixes)
    (And.intro int_not_preRational (And.intro intSubgroup_not_preRational
      (And.intro quotientMonoid_int_not_preRational (fun _ =>
        And.intro proposition21_munn_preRational (And.intro proposition21_fim_preRational munnPrefixes_length_le)))))

/-- **`[Baudru21-P2-5]` Realization Bridge:** Bundles `(Nat x Nat, +)` `Theorem 16`/`19` round-trip,
`Figure 1` `[1, -1, 0, 3]` over `TropicalInt`, `QPlusInfty` binary fraction `5/8`, and `Section 7` two-way
equivalence. -/
theorem baudru21_p2_5_cross_semiring_and_twoWay_bridge :
    (nat2SampleWExp.IsSem nat2SampleSem /\ nat2SampleWExp.AmbSem nat2SampleSem nat2SampleAmb /\
      Exists fun B : WAutomaton NatInfty (Prod Nat Nat) => B.AmbSem nat2SampleSem nat2SampleAmb) /\
    (TropicalInt.finite (signedWordLen (evalMunn fig1T1).fin) = .finite 1 /\
      TropicalInt.finite (signedWordLen (evalMunn fig1T2).fin) = .finite (-1) /\
      TropicalInt.finite (signedWordLen (evalMunn fig1T3).fin) = .finite 0 /\
      TropicalInt.finite (signedWordLen (evalMunn fig1T4).fin) = .finite 3) /\
    (binFracWExp.IsSem binFracSem /\ binFracSem (twoWayWordMunn [true, false, true]) =
      QPlusInfty.finite { num := 5, den := 8, den_pos := by omega, coprime := by decide }) :=
  And.intro (And.intro nat2Sample_roundTrip.1 (And.intro nat2Sample_roundTrip.2.1 nat2Sample_roundTrip.2.2.2.2))
    (And.intro fig1_signedLengths (And.intro binFracWExp_isSem
      ((binFracSem_twoWay [true, false, true]).trans (congrArg QPlusInfty.finite binFracRat_101))))

/-- Master `Section 4.4` atlas record bundling all `Baudru21` theorems across M0-M4. -/
structure Baudru21MasterAtlas (A M K1 K2 : Type)
    [FinAlpha A] [DecidableEq A] [CountableType A] [MonoidStr M]
    [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2] : Prop where
  semirings_nonempty :
    Nonempty (RationallyAdditiveSemiring Bool) /\ Nonempty (RationallyAdditiveSemiring NatInfty) /\
    Nonempty (RationallyAdditiveSemiring TropicalInt) /\ Nonempty (RationallyAdditiveSemiring QPlusInfty) /\
    Nonempty (RationallyAdditiveSemiring (RatLang A)) /\ Nonempty (RationallyAdditiveSemiring (Language M)) /\
    Nonempty (RationallyAdditiveSemiring (Prod K1 K2))
  monoids_prerat :
    PreRationalMonoid (List A) /\ PreRationalMonoid Nat /\ PreRationalMonoid NatInfty /\
    PreRationalMonoid (FreeCommMonoid A) /\ PreRationalMonoid (MunnTree A) /\ PreRationalMonoid (FIM A) /\
    PreRationalMonoid (QuotientMonoid (permCongr A)) /\ PreRationalMonoid (Subtype (zmodSubgroup 3).mem) /\
    (forall k : Nat, PreRationalMonoid (DirectPower k Nat)) /\
    (forall {N1 N2 : Type} [MonoidStr N1] [MonoidStr N2],
      PreRationalMonoid N1 -> PreRationalMonoid N2 -> PreRationalMonoid (Prod N1 N2))
  kleene_schutzenberger :
    (forall {K N : Type} [RationallyAdditiveSemiring K] [MonoidStr N] [CountableType N] [DecidableEq N],
      PreRationalMonoid N -> (forall A0 : WAutomaton K N, A0.Valid) /\ (forall W : WExp K N, W.Valid) /\
      (forall (W : WExp K N) (s : N -> K), W.IsSem s <-> forall m : N, (wexpToAutomaton W).Sem m (s m)) /\
      (forall (A0 : WAutomaton K N) (s : N -> K), (automatonToWExp A0).IsSem s <-> forall m : N, A0.Sem m (s m)))
  fim_laws :
    (forall T : MunnTree A,
      MonoidStr.mul (MonoidStr.mul T T.inv) T = T /\ MonoidStr.mul (MonoidStr.mul T.inv T) T.inv = T.inv /\
      (MonoidStr.mul T T = T <-> T.fin = []) /\ T.inv.inv = T) /\
    (forall T : MunnTree A, munnToFim.toFun (fimToMunn.toFun (munnToFim.toFun T)) = munnToFim.toFun T) /\
    (forall x : FIM A, munnToFim.toFun (fimToMunn.toFun x) = x)
  p2_controls :
    (Exists fun lam : Fin 6 -> Int => Exists fun pi : Fin 6 -> RatLang Bool => Exists fun F : KleeneRegex (Fin 6) =>
      IsUnambigRegex (.star F) /\ ExprValidCond lam pi F /\
      (forall m : Int, Exists (ExprFiberSum lam pi (.star F) m)) /\
      Not ((substRegex lam pi (.star F)).Valid)) /\
    (zeroEdgeAuto.AmbSem (fun _ => SemiringStr.zero) (fun _ => SemiringStr.zero) /\
      (zeroEdgeAuto.mapWeight (fun k => (k, (SemiringStr.one : NatInfty)))).Sem 0
        (SemiringStr.zero, NatInfty.finite 1)) /\
    Not (PreRationalMonoid Int) /\ Not (PreRationalMonoid (QuotientMonoid intSumCongr)) /\
    (nat2SampleWExp.IsSem nat2SampleSem /\ nat2SampleWExp.AmbSem nat2SampleSem nat2SampleAmb)

/-- **Master Theorem (`baudru21_master_atlas`):** Certifies all concrete rationally additive
semirings, pre-rational monoid closures, Kleene-Schutzenberger equivalences, free inverse monoid
laws, two-way realizations, and `[Baudru21-P2-1..5]` controls across M0-M4. -/
theorem baudru21_master_atlas (A M K1 K2 : Type)
    [FinAlpha A] [DecidableEq A] [CountableType A] [MonoidStr M]
    [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2] :
    Baudru21MasterAtlas A M K1 K2 where
  semirings_nonempty := And.intro (Nonempty.intro inferInstance) (And.intro (Nonempty.intro natInftyRAS)
    (And.intro (Nonempty.intro tropicalIntRAS) (And.intro (Nonempty.intro qPlusRAS)
      (And.intro (Nonempty.intro (ratLangRAS A))
        (And.intro (Nonempty.intro (languageRAS M)) (Nonempty.intro prodRAS))))))
  monoids_prerat := And.intro (effectivePreRational_to_preRational (freeMonoid_effectivePreRational A))
    (And.intro (effectivePreRational_to_preRational nat_effectivePreRational)
      (And.intro natInfty_preRational (And.intro freeCommMonoid_preRational
        (And.intro proposition21_munn_preRational (And.intro proposition21_fim_preRational
          (And.intro permQuotient_preRational (And.intro (zmodSubgroup_preRational 3)
            (And.intro (directPower_preRational (effectivePreRational_to_preRational nat_effectivePreRational))
              preRationalProduct))))))))
  kleene_schutzenberger hpre :=
    And.intro (weightedAutomaton_valid hpre) (And.intro (weightedExp_valid hpre) (kleeneTheorem_equivalence hpre))
  fim_laws := And.intro (fun T => And.intro (munn_mul_inv_mul T) (And.intro (munn_inv_mul_inv T)
    (And.intro (munn_idem_iff_fin_nil T) T.inv_inv)))
    (And.intro (fun T => congrArg munnToFim.toFun (fimToMunn_munnToFim T)) munnToFim_fimToMunn)
  p2_controls := And.intro literal_lemma13_counterexample
    (And.intro (And.intro baudru21_p2_2_thm19_k0_and_zero_pruning.2.2.1
      baudru21_p2_2_thm19_k0_and_zero_pruning.2.2.2.1)
      (And.intro int_not_preRational (And.intro quotientMonoid_int_not_preRational
        (And.intro nat2Sample_roundTrip.1 nat2Sample_roundTrip.2.1))))

end PNP.Baudru21
