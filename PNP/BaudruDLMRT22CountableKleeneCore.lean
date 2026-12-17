/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BaudruDLMRT22RationallyAdditiveCore
import PNP.BaudruDLMRT22ConcreteSemiringsCore

/-!
# Countable Sums, Product Semirings, and Unambiguous Kleene Calculus (Baudru et al. 2022)

Zero-Mathlib formalization of Section 2 (countable sums, `Prod K1 K2`) and Section 3 (`Lemma 8`:
Book-Even-Greibach-Ott unambiguous Kleene calculus via inline McNaughton-Yamada) of Nicolas Baudru,
Louis-Marie Dando, Nathan Lhote, Benjamin Monmege, Pierre-Alain Reynier, and Jean-Marc Talbot,
*"Weighted Automata and Expressions over Pre-Rational Monoids"*, *CSL 2022*
(`doi:10.4230/LIPIcs.CSL.2022.6`, full version `arXiv:2110.12395v1`, `doi:10.48550/arXiv.2110.12395`).

## Contents

1. **Countable-Sum Infrastructure (`CountableType`, `SumOver`, `Prod K1 K2`):**
   - Cantor-paired countable encodings (`Nat`, `Bool`, `Int`, `Fin n`, `Option`, `Sum`, `Prod`, `List`),
     fiber partition lemmas (`sumOver_fiber_join`, `sumOver_fiber_split`), and product rationally
     additive semirings (`Prod K1 K2`).
2. **Unambiguous Kleene Calculus (`0`-Black-Box Book-Even-Greibach-Ott 1971) and Lemma 8:**
   - Prefix-code unambiguous regexes (`IsPrefixCode`, `IsUnambigRegex`), `StarOracle`, exact
     `unambigRegex_sum`, inline McNaughton-Yamada (`dfaToRegex` -> `dfaBetweenRegex_unambig`), and
     **Lemma 8** (`lemma8_regular_summable`).
-/

set_option autoImplicit false

namespace PNP.Baudru21

/-! ## Section 1: Countable-Sum Infrastructure (`CountableType`, `SumOver`, `Prod K1 K2`) -/

/-- A type equipped with an explicit injection into `Nat` and partial inverse `decode`. -/
class CountableType (alpha : Type) where
  encode : alpha -> Nat
  decode : Nat -> Option alpha
  decode_encode : forall x : alpha, decode (encode x) = some x

/-- Injectivity of `CountableType.encode`. -/
theorem CountableType.encode_inj {alpha : Type} [CountableType alpha] {x y : alpha}
    (h : CountableType.encode x = CountableType.encode y) : x = y := by
  have hx := CountableType.decode_encode x
  have hy := CountableType.decode_encode y
  rw [h] at hx
  rw [hx] at hy
  injection hy

/-- Construct a `CountableType` instance on `Nat`. -/
instance : CountableType Nat where
  encode n := n
  decode n := some n
  decode_encode _ := rfl

/-- Construct a `CountableType` instance on `Bool`. -/
instance : CountableType Bool where
  encode b := if b then 1 else 0
  decode
    | 0 => some false
    | 1 => some true
    | _ + 2 => none
  decode_encode b := by cases b <;> rfl

/-- Encode an integer to `Nat` using zigzag bijection. -/
def encodeInt (z : Int) : Nat :=
  match z with
  | Int.ofNat n => 2 * n
  | Int.negSucc n => 2 * n + 1

/-- Decode a natural number back to `Int` via zigzag bijection. -/
def decodeInt (k : Nat) : Int :=
  if k % 2 = 0 then Int.ofNat (k / 2) else Int.negSucc (k / 2)

/-- `decodeInt` inverts `encodeInt`. -/
theorem decodeInt_encodeInt (z : Int) : decodeInt (encodeInt z) = z := by
  cases z with
  | ofNat n =>
    simp only [encodeInt, decodeInt]
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [hmod, hdiv]
  | negSucc n =>
    simp only [encodeInt, decodeInt]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    simp [hdiv]

/-- Construct a `CountableType` instance on `Int`. -/
instance : CountableType Int where
  encode := encodeInt
  decode n := some (decodeInt n)
  decode_encode z := by rw [decodeInt_encodeInt]

/-- Construct a `CountableType` instance on `Fin n`. -/
instance (n : Nat) : CountableType (Fin n) where
  encode x := x.val
  decode k := if h : k < n then some (Fin.mk k h) else none
  decode_encode x := by simp [x.isLt]

/-- Construct a `CountableType` instance on `Option alpha`. -/
instance {alpha : Type} [CountableType alpha] : CountableType (Option alpha) where
  encode
    | none => 0
    | some x => CountableType.encode x + 1
  decode
    | 0 => some none
    | k + 1 => (CountableType.decode k).map some
  decode_encode x := by
    cases x with
    | none => rfl
    | some a => simp [CountableType.decode_encode]

/-- Construct a `CountableType` instance on `Sum alpha beta`. -/
instance {alpha beta : Type} [CountableType alpha] [CountableType beta] :
    CountableType (Sum alpha beta) where
  encode
    | Sum.inl a => 2 * CountableType.encode a
    | Sum.inr b => 2 * CountableType.encode b + 1
  decode k :=
    if k % 2 = 0 then (CountableType.decode (k / 2)).map Sum.inl
    else (CountableType.decode (k / 2)).map Sum.inr
  decode_encode x := by
    cases x with
    | inl a =>
      have hdiv : (2 * CountableType.encode a) / 2 = CountableType.encode a := by omega
      simp [hdiv, CountableType.decode_encode]
    | inr b =>
      have hdiv : (2 * CountableType.encode b + 1) / 2 = CountableType.encode b := by omega
      simp [hdiv, CountableType.decode_encode]

/-- Construct a `CountableType` instance on `Prod alpha beta`. -/
instance {alpha beta : Type} [CountableType alpha] [CountableType beta] :
    CountableType (Prod alpha beta) where
  encode p := pairNat (CountableType.encode p.1) (CountableType.encode p.2)
  decode k :=
    let p := unpairNat k
    match CountableType.decode p.1, CountableType.decode p.2 with
    | some a, some b => some (a, b)
    | _, _ => none
  decode_encode p := by
    simp only [unpairNat_pairNat, CountableType.decode_encode]

/-- Encode a list into `Nat` via shifted Cantor pairing (`0` for `[]`, `pairNat + 1` for `cons`). -/
def encodeList {alpha : Type} [CountableType alpha] : List alpha -> Nat
  | [] => 0
  | a :: xs => pairNat (CountableType.encode a) (encodeList xs) + 1

/-- Decode a natural number back into `Option (List alpha)`. -/
def decodeList {alpha : Type} [CountableType alpha] : Nat -> Option (List alpha)
  | 0 => some []
  | k + 1 =>
    let p := unpairNat k
    if _h : p.2 < k + 1 then
      match CountableType.decode p.1, decodeList p.2 with
      | some a, some xs => some (a :: xs)
      | _, _ => none
    else none
termination_by n => n

/-- `decodeList` inverts `encodeList`. -/
theorem decodeList_encodeList {alpha : Type} [CountableType alpha] (xs : List alpha) :
    decodeList (encodeList xs) = some xs := by
  induction xs with
  | nil => simp [encodeList, decodeList]
  | cons a xs ih =>
    simp only [encodeList]
    rw [decodeList]
    simp only [unpairNat_pairNat]
    have hlt : encodeList xs < pairNat (CountableType.encode a) (encodeList xs) + 1 := by
      have := snd_le_pairNat (CountableType.encode a) (encodeList xs)
      omega
    simp [hlt, CountableType.decode_encode, ih]

/-- Construct a `CountableType` instance on `List alpha`. -/
instance {alpha : Type} [CountableType alpha] : CountableType (List alpha) where
  encode := encodeList
  decode := decodeList
  decode_encode := decodeList_encodeList

/-- Encode a predicate-restricted family over a `[CountableType alpha]` into `Nat -> Option K`. -/
noncomputable def familyOf {K alpha : Type} [CountableType alpha]
    (P : alpha -> Prop) (val : alpha -> K) : Nat -> Option K := by
  classical
  exact fun n => match CountableType.decode n with
    | some x => if CountableType.encode x = n /\ P x then some (val x) else none
    | none => none

/-- Countable sum over `{x : alpha | P x}` of `val x` in `K`. -/
def SumOver (K : Type) [RationallyAdditiveSemiring K] {alpha : Type} [CountableType alpha]
    (P : alpha -> Prop) (val : alpha -> K) (s : K) : Prop :=
  HasSum K (familyOf P val) s

/-- Existence of a countable sum over `{x : alpha | P x}`. -/
def SummableOver (K : Type) [RationallyAdditiveSemiring K] {alpha : Type} [CountableType alpha]
    (P : alpha -> Prop) (val : alpha -> K) : Prop :=
  Exists fun s : K => SumOver K P val s

/-- Extensional equivalence on `P` and `val` preserves `SumOver`. -/
theorem sumOver_congr {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    {P Q : alpha -> Prop} {f g : alpha -> K} {s : K}
    (hpq : forall x, P x <-> Q x) (hfg : forall x, P x -> f x = g x) :
    SumOver K P f s <-> SumOver K Q g s := by
  classical
  have hfn : familyOf P f = familyOf Q g := by
    funext n
    simp only [familyOf]
    cases CountableType.decode (alpha := alpha) n with
    | none => rfl
    | some x =>
      by_cases he : CountableType.encode x = n
      . by_cases hp : P x
        . have hq := (hpq x).mp hp
          simp [he, hp, hq, hfg x hp]
        . have hq : Not (Q x) := fun h => hp ((hpq x).mpr h)
          simp [he, hp, hq]
      . simp [he]
  unfold SumOver
  rw [hfn]

/-- Characterization of `familyOf P val n = some v`. -/
theorem familyOf_eq_some_iff {K alpha : Type} [CountableType alpha]
    {P : alpha -> Prop} {val : alpha -> K} {n : Nat} {v : K} :
    familyOf P val n = some v <->
      Exists fun x : alpha => CountableType.encode x = n /\ P x /\ val x = v := by
  classical
  simp only [familyOf]
  constructor
  . intro h
    cases hd : CountableType.decode (alpha := alpha) n with
    | none => simp [hd] at h
    | some x =>
      simp only [hd] at h
      split at h
      . next hc =>
        injection h with hv
        exact Exists.intro x (And.intro hc.1 (And.intro hc.2 hv))
      . cases h
  . intro h
    cases h with
    | intro x hx =>
      rw [<- hx.1, CountableType.decode_encode]
      simp [hx.2.1, hx.2.2]

/-- Bijection invariance for `SumOver` across distinct countable index types. -/
theorem sumOver_bijection {K alpha beta : Type} [RationallyAdditiveSemiring K]
    [CountableType alpha] [CountableType beta]
    {P : alpha -> Prop} {Q : beta -> Prop} {f : alpha -> K} {g : beta -> K}
    (toB : alpha -> beta) (toA : beta -> alpha)
    (h1 : forall x, P x -> Q (toB x) /\ toA (toB x) = x /\ g (toB x) = f x)
    (h2 : forall y, Q y -> P (toA y) /\ toB (toA y) = y /\ f (toA y) = g y)
    (s : K) : SumOver K P f s <-> SumOver K Q g s := by
  classical
  let mapB : Nat -> Nat := fun n =>
    match CountableType.decode (alpha := alpha) n with
    | some x => CountableType.encode (toB x)
    | none => 0
  let mapA : Nat -> Nat := fun m =>
    match CountableType.decode (alpha := beta) m with
    | some y => CountableType.encode (toA y)
    | none => 0
  have hbij := sum_bijection_equiv (familyOf P f) (familyOf Q g) mapB mapA
    (fun n v hn => by
      match familyOf_eq_some_iff.mp hn with
      | Exists.intro x (And.intro hxn (And.intro hpx hfx)) =>
        have hb := h1 x hpx
        have hmapB : mapB n = CountableType.encode (toB x) := by
          simp only [mapB, <- hxn, CountableType.decode_encode]
        have hmapA : mapA (mapB n) = n := by
          rw [hmapB]
          simp only [mapA, CountableType.decode_encode, hb.2.1, hxn]
        refine And.intro ?_ hmapA
        rw [hmapB]
        exact familyOf_eq_some_iff.mpr
          (Exists.intro (toB x) (And.intro rfl (And.intro hb.1 (hb.2.2.trans hfx)))))
    (fun m w hm => by
      match familyOf_eq_some_iff.mp hm with
      | Exists.intro y (And.intro hym (And.intro hqy hgy)) =>
        have ha := h2 y hqy
        have hmapA : mapA m = CountableType.encode (toA y) := by
          simp only [mapA, <- hym, CountableType.decode_encode]
        have hmapB : mapB (mapA m) = m := by
          rw [hmapA]
          simp only [mapB, CountableType.decode_encode, ha.2.1, hym]
        refine And.intro ?_ hmapB
        rw [hmapA]
        exact familyOf_eq_some_iff.mpr
          (Exists.intro (toA y) (And.intro rfl (And.intro ha.1 (ha.2.2.trans hgy)))))
  unfold SumOver HasSum
  rw [hbij]

/-- Support invariance for `SumOver`: adding `0`-terms or dropping `0`-terms preserves sums. -/
theorem sumOver_support {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (P : alpha -> Prop) (f : alpha -> K) (s : K) :
    SumOver K P f s <-> SumOver K (fun x => P x /\ Not (f x = SemiringStr.zero)) f s := by
  classical
  have h1 : suppFamily (familyOf P f) = familyOf (fun x => P x /\ Not (f x = SemiringStr.zero)) f := by
    funext n
    simp only [suppFamily, familyOf]
    cases CountableType.decode (alpha := alpha) n with
    | none => rfl
    | some x =>
      by_cases hc : CountableType.encode x = n /\ P x
      . by_cases hfx : f x = SemiringStr.zero
        . simp [hc, hfx]
        . simp [hc, hfx]
      . have hc' : Not (CountableType.encode x = n /\ P x /\ Not (f x = SemiringStr.zero)) :=
          fun h => hc (And.intro h.1 h.2.1)
        simp [hc, hc']
  unfold SumOver HasSum
  rw [lemma4_support (familyOf P f), h1]

/-- Uniqueness of `SumOver`. -/
theorem sumOver_unique {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    {P : alpha -> Prop} {f : alpha -> K} {s1 s2 : K}
    (h1 : SumOver K P f s1) (h2 : SumOver K P f s2) : s1 = s2 :=
  hasSum_unique h1 h2

/-- Sum of an all-zero family (or false predicate) equals zero. -/
theorem sumOver_allZero {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (P : alpha -> Prop) (f : alpha -> K) (hz : forall x, P x -> f x = SemiringStr.zero) :
    SumOver K P f SemiringStr.zero := by
  refine hasSum_allZero (familyOf P f) (fun n => ?_)
  cases hn : familyOf P f n with
  | none => exact Or.inl rfl
  | some v =>
    match familyOf_eq_some_iff.mp hn with
    | Exists.intro a (And.intro _ (And.intro hpa hfx)) =>
      exact Or.inr (congrArg some (hfx.symm.trans (hz a hpa)))

/-- Sum over a singleton predicate `{x | x = x0}` equals `f x0`. -/
theorem sumOver_singleton {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (x0 : alpha) (f : alpha -> K) :
    SumOver K (fun x => x = x0) f (f x0) := by
  classical
  have h1 : familyOf (fun x => x = x0) f = fun n =>
      if n = CountableType.encode x0 then some (f x0) else none := by
    funext n; simp only [familyOf]
    cases hd : CountableType.decode (alpha := alpha) n with
    | none =>
      have hne : Not (n = CountableType.encode x0) := fun he => by
        rw [he, CountableType.decode_encode] at hd; cases hd
      simp [hne]
    | some x =>
      by_cases hxn : CountableType.encode x = n
      . by_cases hx0 : x = x0
        . subst hx0; simp [hxn]
        . have hne : Not (n = CountableType.encode x0) := fun he => hx0 (CountableType.encode_inj (hxn.trans he))
          simp [hxn, hx0, hne]
      . by_cases he : n = CountableType.encode x0
        . subst he; rw [CountableType.decode_encode] at hd; injection hd with hxx; exact False.elim (hxn (by rw [hxx]))
        . simp [hxn, he]
  unfold SumOver; rw [h1]; exact hasSum_singleton (CountableType.encode x0) (f x0)

/-- Left multiplication distributes over `SumOver` (`Ax.3`). -/
theorem sumOver_mul_left {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (beta : K) {P : alpha -> Prop} {f : alpha -> K} {s : K}
    (h : SumOver K P f s) :
    SumOver K P (fun x => SemiringStr.mul beta (f x)) (SemiringStr.mul beta s) := by
  classical
  have hmap : familyOf P (fun x => SemiringStr.mul beta (f x)) =
      fun n => (familyOf P f n).map (SemiringStr.mul beta) := by
    funext n; simp only [familyOf]
    cases CountableType.decode (alpha := alpha) n with
    | none => rfl
    | some x => by_cases hc : CountableType.encode x = n /\ P x <;> simp [hc]
  unfold SumOver; rw [hmap]
  exact RationallyAdditiveSemiring.ax3_mul_left (familyOf P f) s beta h

/-- Right multiplication distributes over `SumOver` (`Ax.3`). -/
theorem sumOver_mul_right {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    (beta : K) {P : alpha -> Prop} {f : alpha -> K} {s : K}
    (h : SumOver K P f s) :
    SumOver K P (fun x => SemiringStr.mul (f x) beta) (SemiringStr.mul s beta) := by
  classical
  have hmap : familyOf P (fun x => SemiringStr.mul (f x) beta) =
      fun n => (familyOf P f n).map (fun x => SemiringStr.mul x beta) := by
    funext n; simp only [familyOf]
    cases CountableType.decode (alpha := alpha) n with
    | none => rfl
    | some x => by_cases hc : CountableType.encode x = n /\ P x <;> simp [hc]
  unfold SumOver; rw [hmap]
  exact RationallyAdditiveSemiring.ax3_mul_right (familyOf P f) s beta h

private noncomputable def fiberBlocks {K alpha beta : Type} [CountableType alpha] [CountableType beta]
    (proj : alpha -> beta) (P : alpha -> Prop) (active : beta -> Prop) (val : alpha -> K) :
    Nat -> Nat -> Option K := by
  classical
  exact fun j n => match CountableType.decode (alpha := beta) j with
    | some b => if CountableType.encode b = j /\ active b then
        familyOf (fun a => P a /\ proj a = b) val n else none
    | none => none

private theorem fiberBlocks_eq_some {K alpha beta : Type} [CountableType alpha] [CountableType beta]
    (proj : alpha -> beta) (P : alpha -> Prop) (active : beta -> Prop) (val : alpha -> K)
    {b : beta} {j n : Nat} (hbj : CountableType.encode b = j) (hba : active b) :
    fiberBlocks proj P active val j n = familyOf (fun a => P a /\ proj a = b) val n := by
  classical
  simp only [fiberBlocks, <- hbj, CountableType.decode_encode, hba, and_self, ite_true]

private theorem fiberBlocks_fn_eq {K alpha beta : Type} [CountableType alpha] [CountableType beta]
    (proj : alpha -> beta) (P : alpha -> Prop) (active : beta -> Prop) (val : alpha -> K)
    {b : beta} {j : Nat} (hbj : CountableType.encode b = j) (hba : active b) :
    fiberBlocks proj P active val j = familyOf (fun a => P a /\ proj a = b) val :=
  funext fun _ => fiberBlocks_eq_some proj P active val hbj hba

private theorem sumOver_fiber_partition {K alpha beta : Type} [RationallyAdditiveSemiring K]
    [CountableType alpha] [CountableType beta]
    (proj : alpha -> beta) (P : alpha -> Prop) (active : beta -> Prop) (val : alpha -> K)
    (hact : forall a, P a -> active (proj a)) :
    PartitionOf (familyOf P val) (fiberBlocks proj P active val)
      (fun j => Exists fun b : beta => CountableType.encode b = j /\ active b) := by
  classical
  refine {
    inactive_none := fun j n hj => by
      simp only [fiberBlocks]
      cases hd : CountableType.decode (alpha := beta) j with
      | none => rfl
      | some b =>
        by_cases hc : CountableType.encode b = j /\ active b
        . exact False.elim (hj (Exists.intro b hc))
        . simp [hc]
    none_all_none := fun n hn j => by
      simp only [fiberBlocks]
      cases hd : CountableType.decode (alpha := beta) j with
      | none => rfl
      | some b =>
        by_cases hc : CountableType.encode b = j /\ active b
        . simp only [hc]
          cases hblk : familyOf (fun a => P a /\ proj a = b) val n with
          | none => rfl
          | some v =>
            match familyOf_eq_some_iff.mp hblk with
            | Exists.intro a (And.intro ha (And.intro hpa hva)) =>
              have h1 : familyOf P val n = some v :=
                familyOf_eq_some_iff.mpr (Exists.intro a (And.intro ha (And.intro hpa.1 hva)))
              rw [h1] at hn; cases hn
        . simp [hc]
    some_unique := fun n x hx => by
      match familyOf_eq_some_iff.mp hx with
      | Exists.intro a (And.intro han (And.intro hpa hva)) =>
        refine Exists.intro (CountableType.encode (proj a)) (And.intro
          (Exists.intro (proj a) (And.intro rfl (hact a hpa))) (And.intro ?_ (fun j' hj' => ?_)))
        . rw [fiberBlocks_eq_some proj P active val rfl (hact a hpa)]
          exact familyOf_eq_some_iff.mpr (Exists.intro a (And.intro han (And.intro (And.intro hpa rfl) hva)))
        . simp only [fiberBlocks]
          cases hd : CountableType.decode (alpha := beta) j' with
          | none => rfl
          | some b =>
            by_cases hc : CountableType.encode b = j' /\ active b
            . simp only [hc]
              cases hblk : familyOf (fun a' => P a' /\ proj a' = b) val n with
              | none => rfl
              | some v =>
                match familyOf_eq_some_iff.mp hblk with
                | Exists.intro a' (And.intro ha' (And.intro hpa' _)) =>
                  have haa : a' = a := CountableType.encode_inj (ha'.trans han.symm)
                  have hpb : proj a = b := by rw [<- haa]; exact hpa'.2
                  rw [<- hpb] at hc; exact False.elim (hj' hc.1.symm)
            . simp [hc]
    block_sub := fun j n x hblk => by
      simp only [fiberBlocks] at hblk
      cases hd : CountableType.decode (alpha := beta) j with
      | none => simp [hd] at hblk
      | some b =>
        simp only [hd] at hblk
        split at hblk
        . match familyOf_eq_some_iff.mp hblk with
          | Exists.intro a (And.intro ha (And.intro hpa hva)) =>
            exact familyOf_eq_some_iff.mpr (Exists.intro a (And.intro ha (And.intro hpa.1 hva)))
        . cases hblk }

/-- Fiber-sum join (`Ax.4` on `CountableType`): fiber sums + outer sum imply total sum. -/
theorem sumOver_fiber_join {K alpha beta : Type} [RationallyAdditiveSemiring K]
    [CountableType alpha] [CountableType beta]
    (proj : alpha -> beta) (P : alpha -> Prop) (active : beta -> Prop) (val : alpha -> K) (r : beta -> K)
    (hact : forall a, P a -> active (proj a))
    (hfib : forall b, active b -> SumOver K (fun a => P a /\ proj a = b) val (r b))
    {s : K} (hs : SumOver K active r s) : SumOver K P val s := by
  classical
  refine RationallyAdditiveSemiring.ax4_partition_join _ _ _ (familyOf active r) s
    (sumOver_fiber_partition proj P active val hact) (fun j hj => ?_) (fun j hj => ?_) hs
  . match hj with
    | Exists.intro b (And.intro hbj hba) =>
      refine Exists.intro (r b) (And.intro
        (familyOf_eq_some_iff.mpr (Exists.intro b (And.intro hbj (And.intro hba rfl)))) ?_)
      change RationallyAdditiveSemiring.sumOp (fiberBlocks proj P active val j) = some (r b)
      rw [fiberBlocks_fn_eq proj P active val hbj hba]; exact hfib b hba
  . cases hd : familyOf active r j with
    | none => rfl
    | some v =>
      match familyOf_eq_some_iff.mp hd with
      | Exists.intro b hb => exact False.elim (hj (Exists.intro b (And.intro hb.1 hb.2.1)))

/-- Fiber-sum split (`Ax.5` on `CountableType`): total sum + fiber sums imply outer sum. -/
theorem sumOver_fiber_split {K alpha beta : Type} [RationallyAdditiveSemiring K]
    [CountableType alpha] [CountableType beta]
    (proj : alpha -> beta) (P : alpha -> Prop) (active : beta -> Prop) (val : alpha -> K) (r : beta -> K)
    (hact : forall a, P a -> active (proj a))
    (hfib : forall b, active b -> SumOver K (fun a => P a /\ proj a = b) val (r b))
    {s : K} (hs : SumOver K P val s) : SumOver K active r s := by
  classical
  refine RationallyAdditiveSemiring.ax5_partition_split _ _ _ (familyOf active r) s
    (sumOver_fiber_partition proj P active val hact) hs (fun j hj => ?_) (fun j hj => ?_)
  . match hj with
    | Exists.intro b (And.intro hbj hba) =>
      refine Exists.intro (r b) (And.intro
        (familyOf_eq_some_iff.mpr (Exists.intro b (And.intro hbj (And.intro hba rfl)))) ?_)
      change RationallyAdditiveSemiring.sumOp (fiberBlocks proj P active val j) = some (r b)
      rw [fiberBlocks_fn_eq proj P active val hbj hba]; exact hfib b hba
  . cases hd : familyOf active r j with
    | none => rfl
    | some v =>
      match familyOf_eq_some_iff.mp hd with
      | Exists.intro b hb => exact False.elim (hj (Exists.intro b (And.intro hb.1 hb.2.1)))

/-- Binary sum over a `Bool`-indexed family. -/
theorem sumOver_bool {K : Type} [RationallyAdditiveSemiring K] (f : Bool -> K) :
    SumOver K (fun _ : Bool => True) f (SemiringStr.add (f false) (f true)) := by
  classical
  let f0 : Nat -> Option K := fun n => if n = 0 then some (f false) else none
  let f1 : Nat -> Option K := fun n => if n = 1 then some (f true) else none
  have hsum := lemma5_disjoint_sum f0 f1
    (fun i a b h0 h1 => by
      by_cases hi : i = 0
      . simp [f1, hi] at h1
      . simp [f0, hi] at h0)
    (hasSum_singleton 0 (f false)) (hasSum_singleton 1 (f true))
  have hfn : familyOf (fun _ : Bool => True) f = addFamily f0 f1 := by
    funext n
    cases n with
    | zero =>
      have hl : familyOf (fun _ : Bool => True) f 0 = some (f false) :=
        familyOf_eq_some_iff.mpr (Exists.intro false (And.intro rfl (And.intro trivial rfl)))
      rw [hl]; rfl
    | succ k =>
      cases k with
      | zero =>
        have hl : familyOf (fun _ : Bool => True) f 1 = some (f true) :=
          familyOf_eq_some_iff.mpr (Exists.intro true (And.intro rfl (And.intro trivial rfl)))
        rw [hl]; rfl
      | succ m =>
        have hr : addFamily f0 f1 (m + 2) = none := by simp [addFamily, f0, f1]
        rw [hr]
        cases h : familyOf (fun _ : Bool => True) f (m + 2) with
        | none => rfl
        | some v =>
          match familyOf_eq_some_iff.mp h with
          | Exists.intro b (And.intro hb _) => cases b <;> cases hb
  unfold SumOver; rw [hfn]; exact hsum

/-- Sum over a disjoint union of two predicates equals the sum of their separate sums. -/
theorem sumOver_disjoint_union {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    {P1 P2 : alpha -> Prop} {f : alpha -> K} {s1 s2 : K}
    (hdisj : forall x, Not (P1 x /\ P2 x))
    (h1 : SumOver K P1 f s1) (h2 : SumOver K P2 f s2) :
    SumOver K (fun x => P1 x \/ P2 x) f (SemiringStr.add s1 s2) := by
  classical
  let toB : Sum alpha alpha -> alpha := Sum.elim id id
  let toA : alpha -> Sum alpha alpha := fun x => if P1 x then Sum.inl x else Sum.inr x
  have hbij := sumOver_bijection (K := K) (alpha := Sum alpha alpha) (beta := alpha)
    (P := Sum.elim P1 P2) (Q := fun x => P1 x \/ P2 x)
    (f := fun s => f (Sum.elim id id s)) (g := f) toB toA
    (fun s hs => by
      cases s with
      | inl x =>
        simp only [Sum.elim_inl] at hs
        simp [toB, toA, hs]
      | inr x =>
        simp only [Sum.elim_inr] at hs
        have hnp : Not (P1 x) := fun hp1 => hdisj x (And.intro hp1 hs)
        simp [toB, toA, hnp, hs])
    (fun x hx => by
      by_cases hp1 : P1 x
      . simp [toA, toB, hp1]
      . simp [toA, toB, hp1, hx.resolve_left hp1])
    (SemiringStr.add s1 s2)
  apply hbij.mp
  refine sumOver_fiber_join (K := K) (Sum.elim (fun _ => false) (fun _ => true)) (Sum.elim P1 P2)
    (fun _ : Bool => True) _ (fun b => if b then s2 else s1) (fun _ _ => trivial) (fun b _ => ?_) (sumOver_bool _)
  cases b with
  | false =>
    exact (sumOver_bijection (K := K) Sum.inl (Sum.elim id id)
      (fun x hx => And.intro (And.intro hx rfl) (And.intro rfl rfl))
      (fun s hs => by
        cases s with
        | inl x => exact And.intro hs.1 (And.intro rfl rfl)
        | inr x => simp at hs) s1).mp h1
  | true =>
    exact (sumOver_bijection (K := K) Sum.inr (Sum.elim id id)
      (fun x hx => And.intro (And.intro hx rfl) (And.intro rfl rfl))
      (fun s hs => by
        cases s with
        | inl x => simp at hs
        | inr x => exact And.intro hs.1 (And.intro rfl rfl)) s2).mp h2

/-- Pointwise addition of two `SumOver` sums over the same predicate (`Lemma 5`). -/
theorem sumOver_add_pointwise {K alpha : Type} [RationallyAdditiveSemiring K] [CountableType alpha]
    {P : alpha -> Prop} {f g : alpha -> K} {s1 s2 : K}
    (h1 : SumOver K P f s1) (h2 : SumOver K P g s2) :
    SumOver K P (fun x => SemiringStr.add (f x) (g x)) (SemiringStr.add s1 s2) := by
  have hjoin : SumOver K (fun s : Sum alpha alpha => Sum.elim P P s) (Sum.elim f g) (SemiringStr.add s1 s2) := by
    refine sumOver_fiber_join (K := K) (Sum.elim (fun _ => false) (fun _ => true)) _
      (fun _ : Bool => True) _ (fun b => if b then s2 else s1) (fun _ _ => trivial)
      (fun b _ => ?_) (sumOver_bool _)
    cases b with
    | false =>
      exact (sumOver_bijection (K := K) Sum.inl (Sum.elim id id)
        (fun x hx => And.intro (And.intro hx rfl) (And.intro rfl rfl))
        (fun s hs => by cases s with | inl x => exact And.intro hs.1 (And.intro rfl rfl) | inr x => simp at hs)
        s1).mp h1
    | true =>
      exact (sumOver_bijection (K := K) Sum.inr (Sum.elim id id)
        (fun x hx => And.intro (And.intro hx rfl) (And.intro rfl rfl))
        (fun s hs => by cases s with | inl x => simp at hs | inr x => exact And.intro hs.1 (And.intro rfl rfl))
        s2).mp h2
  refine sumOver_fiber_split (K := K) (Sum.elim id id) (Sum.elim P P) P (Sum.elim f g)
    (fun x => SemiringStr.add (f x) (g x)) (fun s hs => by cases s <;> exact hs) (fun x hx => ?_) hjoin
  exact (sumOver_bijection (K := K) (fun b : Bool => if b then Sum.inr x else Sum.inl x)
    (Sum.elim (fun _ => false) (fun _ => true))
    (fun b _ => by cases b <;> simp [hx])
    (fun s hs => by
      cases s with
      | inl y => match hs with | And.intro _ hy => dsimp at hy; subst hy; exact And.intro trivial (And.intro rfl rfl)
      | inr y => match hs with | And.intro _ hy => dsimp at hy; subst hy; exact And.intro trivial (And.intro rfl rfl))
    (SemiringStr.add (f x) (g x))).mp (sumOver_bool (fun b => if b then g x else f x))

/-- Cauchy product over product indices `Prod alpha beta` (`Ax.3 + Ax.4`). -/
theorem sumOver_prod {K alpha beta : Type} [RationallyAdditiveSemiring K]
    [CountableType alpha] [CountableType beta]
    {P1 : alpha -> Prop} {P2 : beta -> Prop} {f1 : alpha -> K} {f2 : beta -> K} {s1 s2 : K}
    (h1 : SumOver K P1 f1 s1) (h2 : SumOver K P2 f2 s2) :
    SumOver K (fun p : Prod alpha beta => P1 p.1 /\ P2 p.2)
      (fun p => SemiringStr.mul (f1 p.1) (f2 p.2)) (SemiringStr.mul s1 s2) := by
  refine sumOver_fiber_join (K := K) Prod.fst _ P1 _ (fun a => SemiringStr.mul (f1 a) s2)
    (fun _ hp => hp.1) (fun a ha => ?_) (sumOver_mul_right s2 h1)
  exact (sumOver_bijection (K := K) (fun b => (a, b)) Prod.snd
    (fun b hb => And.intro (And.intro (And.intro ha hb) rfl) (And.intro rfl rfl))
    (fun p hp => by
      match hp with
      | And.intro (And.intro _ hp2) hpa => subst hpa; exact And.intro hp2 (And.intro rfl rfl))
    (SemiringStr.mul (f1 a) s2)).mp (sumOver_mul_left (f1 a) h2)

private def finAlphaIdx? {alpha : Type} [DecidableEq alpha] : (xs : List alpha) -> alpha -> Option (Fin xs.length)
  | [], _ => none
  | y :: ys, x => if _h : x = y then some (Fin.mk 0 (Nat.zero_lt_succ _)) else (finAlphaIdx? ys x).map Fin.succ

private theorem finAlphaIdx?_some {alpha : Type} [DecidableEq alpha]
    {xs : List alpha} {x : alpha} {i : Fin xs.length} (h : finAlphaIdx? xs x = some i) : xs.get i = x := by
  induction xs with
  | nil => simp [finAlphaIdx?] at h
  | cons y ys ih =>
    simp only [finAlphaIdx?] at h
    split at h
    . next heq => injection h with hi; subst hi; exact heq.symm
    . cases hs : finAlphaIdx? ys x with
      | none => simp [hs] at h
      | some j =>
        rw [hs, Option.map_some] at h; injection h with hi; subst hi
        exact ih hs

private theorem finAlphaIdx?_eq_none {alpha : Type} [DecidableEq alpha]
    {xs : List alpha} {x : alpha} (h : finAlphaIdx? xs x = none) : Not (Membership.mem xs x) := by
  induction xs with
  | nil => intro hm; cases hm
  | cons y ys ih =>
    simp only [finAlphaIdx?] at h
    split at h
    . cases h
    . next hne =>
      cases hs : finAlphaIdx? ys x with
      | some j => rw [hs, Option.map_some] at h; cases h
      | none =>
        intro hm; cases hm with
        | head => exact hne rfl
        | tail _ ht => exact ih hs ht

/-- Build a `CountableType` instance from any `FinAlpha` type with `[DecidableEq]`. -/
@[instance_reducible]
def countableOfFinAlpha {alpha : Type} [FinAlpha alpha] [DecidableEq alpha] : CountableType alpha where
  encode x := match finAlphaIdx? FinAlpha.univ x with | some i => i.val | none => 0
  decode k := if h : k < (FinAlpha.univ : List alpha).length then some (FinAlpha.univ.get (Fin.mk k h)) else none
  decode_encode x := by
    have hmem : Membership.mem (FinAlpha.univ : List alpha) x := FinAlpha.mem_univ x
    cases hfind : finAlphaIdx? (FinAlpha.univ : List alpha) x with
    | none => exact False.elim (finAlphaIdx?_eq_none hfind hmem)
    | some i =>
      have hi : (FinAlpha.univ : List alpha).get i = x := finAlphaIdx?_some hfind
      dsimp only
      split
      . exact congrArg some (by rw [<- hi])
      . next hno => exact False.elim (hno i.isLt)

/-- Product semiring `Prod K1 K2`. -/
instance {K1 K2 : Type} [SemiringStr K1] [SemiringStr K2] : SemiringStr (Prod K1 K2) where
  zero := (SemiringStr.zero, SemiringStr.zero); one := (SemiringStr.one, SemiringStr.one)
  add a b := (SemiringStr.add a.1 b.1, SemiringStr.add a.2 b.2)
  mul a b := (SemiringStr.mul a.1 b.1, SemiringStr.mul a.2 b.2)
  add_assoc _ _ _ := Prod.ext (SemiringStr.add_assoc _ _ _) (SemiringStr.add_assoc _ _ _)
  zero_add _ := Prod.ext (SemiringStr.zero_add _) (SemiringStr.zero_add _)
  add_zero _ := Prod.ext (SemiringStr.add_zero _) (SemiringStr.add_zero _)
  add_comm _ _ := Prod.ext (SemiringStr.add_comm _ _) (SemiringStr.add_comm _ _)
  mul_assoc _ _ _ := Prod.ext (SemiringStr.mul_assoc _ _ _) (SemiringStr.mul_assoc _ _ _)
  one_mul _ := Prod.ext (SemiringStr.one_mul _) (SemiringStr.one_mul _)
  mul_one _ := Prod.ext (SemiringStr.mul_one _) (SemiringStr.mul_one _)
  zero_mul _ := Prod.ext (SemiringStr.zero_mul _) (SemiringStr.zero_mul _)
  mul_zero _ := Prod.ext (SemiringStr.mul_zero _) (SemiringStr.mul_zero _)
  left_distrib _ _ _ := Prod.ext (SemiringStr.left_distrib _ _ _) (SemiringStr.left_distrib _ _ _)
  right_distrib _ _ _ := Prod.ext (SemiringStr.right_distrib _ _ _) (SemiringStr.right_distrib _ _ _)

private theorem prod_partition_proj {K1 K2 : Type} [SemiringStr K1] [SemiringStr K2]
    {K3 : Type} [SemiringStr K3] (proj : Prod K1 K2 -> K3)
    {f : Nat -> Option (Prod K1 K2)} {blocks : Nat -> Nat -> Option (Prod K1 K2)} {activeJ : Nat -> Prop}
    (hpart : PartitionOf f blocks activeJ) :
    PartitionOf (fun n => (f n).map proj) (fun j n => (blocks j n).map proj) activeJ where
  inactive_none j n hj := by rw [hpart.inactive_none j n hj]; rfl
  none_all_none n hn j := by
    cases hf : f n with
    | some v => rw [hf] at hn; cases hn
    | none => rw [hpart.none_all_none n hf j]; rfl
  some_unique n x hx := by
    cases hf : f n with
    | none => rw [hf] at hx; cases hx
    | some v =>
      rw [hf, Option.map_some] at hx; injection hx with hv
      match hpart.some_unique n v hf with
      | Exists.intro j0 (And.intro ha (And.intro hb hu)) =>
        exact Exists.intro j0 (And.intro ha (And.intro (by rw [hb]; simp [hv])
          (fun j' hj' => by rw [hu j' hj']; rfl)))
  block_sub j n x hblk := by
    cases hb : blocks j n with
    | none => rw [hb] at hblk; cases hblk
    | some v =>
      rw [hb, Option.map_some] at hblk; injection hblk with hv
      rw [hpart.block_sub j n v hb]; simp [hv]

private theorem prod_finPrefixSum_fst {K1 K2 : Type} [SemiringStr K1] [SemiringStr K2]
    (f : Nat -> Option (Prod K1 K2)) (N : Nat) :
    finPrefixSum (fun n => (f n).map Prod.fst) N = (finPrefixSum f N).1 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    cases hfk : f k with
    | none => simp only [finPrefixSum, hfk]; exact congrArg (fun x => SemiringStr.add x SemiringStr.zero) ih
    | some v => simp only [finPrefixSum, hfk]; exact congrArg (fun x => SemiringStr.add x v.1) ih

private theorem prod_finPrefixSum_snd {K1 K2 : Type} [SemiringStr K1] [SemiringStr K2]
    (f : Nat -> Option (Prod K1 K2)) (N : Nat) :
    finPrefixSum (fun n => (f n).map Prod.snd) N = (finPrefixSum f N).2 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    cases hfk : f k with
    | none => simp only [finPrefixSum, hfk]; exact congrArg (fun x => SemiringStr.add x SemiringStr.zero) ih
    | some v => simp only [finPrefixSum, hfk]; exact congrArg (fun x => SemiringStr.add x v.2) ih

private theorem prod_powK_fst {K1 K2 : Type} [SemiringStr K1] [SemiringStr K2] (a : Prod K1 K2) (n : Nat) :
    (powK a n).1 = powK a.1 n := by
  induction n with | zero => rfl | succ k ih => exact congrArg (SemiringStr.mul a.1) ih

private theorem prod_powK_snd {K1 K2 : Type} [SemiringStr K1] [SemiringStr K2] (a : Prod K1 K2) (n : Nat) :
    (powK a n).2 = powK a.2 n := by
  induction n with | zero => rfl | succ k ih => exact congrArg (SemiringStr.mul a.2) ih

private theorem prod_block_sum_fst {K1 K2 : Type} [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2]
    {blocks : Nat -> Nat -> Option (Prod K1 K2)} {activeJ : Nat -> Prop} {r : Nat -> Option (Prod K1 K2)}
    (hr : forall j, activeJ j -> Exists fun rj =>
      r j = some rj /\
      (match RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.fst),
          RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.snd) with
        | some s1, some s2 => some (s1, s2) | _, _ => none) = some rj)
    (j : Nat) (hj : activeJ j) :
    Exists fun rj1 => (r j).map Prod.fst = some rj1 /\
      RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.fst) = some rj1 := by
  match hr j hj with
  | Exists.intro rj (And.intro h1 h2) =>
    cases ha1 : RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.fst) with
    | none => rw [ha1] at h2; cases h2
    | some a1 =>
      cases ha2 : RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.snd) with
      | none => rw [ha1, ha2] at h2; cases h2
      | some a2 =>
        rw [ha1, ha2] at h2; injection h2 with heq
        exact Exists.intro a1 (And.intro (by rw [h1, Option.map_some, <- heq]) rfl)

private theorem prod_block_sum_snd {K1 K2 : Type} [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2]
    {blocks : Nat -> Nat -> Option (Prod K1 K2)} {activeJ : Nat -> Prop} {r : Nat -> Option (Prod K1 K2)}
    (hr : forall j, activeJ j -> Exists fun rj =>
      r j = some rj /\
      (match RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.fst),
          RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.snd) with
        | some s1, some s2 => some (s1, s2) | _, _ => none) = some rj)
    (j : Nat) (hj : activeJ j) :
    Exists fun rj2 => (r j).map Prod.snd = some rj2 /\
      RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.snd) = some rj2 := by
  match hr j hj with
  | Exists.intro rj (And.intro h1 h2) =>
    cases ha1 : RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.fst) with
    | none => rw [ha1] at h2; cases h2
    | some a1 =>
      cases ha2 : RationallyAdditiveSemiring.sumOp (fun n => (blocks j n).map Prod.snd) with
      | none => rw [ha1, ha2] at h2; cases h2
      | some a2 =>
        rw [ha1, ha2] at h2; injection h2 with heq
        exact Exists.intro a2 (And.intro (by rw [h1, Option.map_some, <- heq]) rfl)

/-- Product of two rationally additive semirings is rationally additive (`Section 6`). -/
noncomputable
instance prodRAS {K1 K2 : Type} [RationallyAdditiveSemiring K1] [RationallyAdditiveSemiring K2] :
    RationallyAdditiveSemiring (Prod K1 K2) where
  sumOp f := match RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.fst),
      RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.snd) with
    | some s1, some s2 => some (s1, s2)
    | _, _ => none
  ax1_finite f N hN := by
    have h1 := RationallyAdditiveSemiring.ax1_finite (fun n => (f n).map Prod.fst) N (fun n hn => by rw [hN n hn]; rfl)
    have h2 := RationallyAdditiveSemiring.ax1_finite (fun n => (f n).map Prod.snd) N (fun n hn => by rw [hN n hn]; rfl)
    have hp : (finPrefixSum (fun n => (f n).map Prod.fst) N, finPrefixSum (fun n => (f n).map Prod.snd) N) =
        finPrefixSum f N := Prod.ext (prod_finPrefixSum_fst f N) (prod_finPrefixSum_snd f N)
    change (match RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.fst),
        RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.snd) with
      | some s1, some s2 => some (s1, s2) | _, _ => none) = some (finPrefixSum f N)
    rw [h1, h2]; exact congrArg some hp
  ax2_geom a := by
    match RationallyAdditiveSemiring.ax2_geom a.1, RationallyAdditiveSemiring.ax2_geom a.2 with
    | Exists.intro s1 h1, Exists.intro s2 h2 =>
      have hp1 : (fun n => (some (powK a n)).map Prod.fst) = fun n => some (powK a.1 n) := by
        funext n; exact congrArg some (prod_powK_fst a n)
      have hp2 : (fun n => (some (powK a n)).map Prod.snd) = fun n => some (powK a.2 n) := by
        funext n; exact congrArg some (prod_powK_snd a n)
      exact Exists.intro (s1, s2) (by
        change (match RationallyAdditiveSemiring.sumOp (fun n => (some (powK a n)).map Prod.fst),
            RationallyAdditiveSemiring.sumOp (fun n => (some (powK a n)).map Prod.snd) with
          | some x1, some x2 => some (x1, x2) | _, _ => none) = some (s1, s2)
        rw [hp1, hp2, h1, h2])
  ax3_mul_left f s beta h := by
    cases h1 : RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.fst) with
    | none => rw [h1] at h; cases h
    | some s1 =>
      cases h2 : RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.snd) with
      | none => rw [h1, h2] at h; cases h
      | some s2 =>
        rw [h1, h2] at h; injection h with hs; subst hs
        have g1 := RationallyAdditiveSemiring.ax3_mul_left (fun n => (f n).map Prod.fst) s1 beta.1 h1
        have g2 := RationallyAdditiveSemiring.ax3_mul_left (fun n => (f n).map Prod.snd) s2 beta.2 h2
        have eq1 : (fun n => ((f n).map (SemiringStr.mul beta)).map Prod.fst) =
            fun n => ((f n).map Prod.fst).map (SemiringStr.mul beta.1) := by funext n; cases f n <;> rfl
        have eq2 : (fun n => ((f n).map (SemiringStr.mul beta)).map Prod.snd) =
            fun n => ((f n).map Prod.snd).map (SemiringStr.mul beta.2) := by funext n; cases f n <;> rfl
        rw [eq1, eq2, g1, g2]; rfl
  ax3_mul_right f s beta h := by
    cases h1 : RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.fst) with
    | none => rw [h1] at h; cases h
    | some s1 =>
      cases h2 : RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.snd) with
      | none => rw [h1, h2] at h; cases h
      | some s2 =>
        rw [h1, h2] at h; injection h with hs; subst hs
        have g1 := RationallyAdditiveSemiring.ax3_mul_right (fun n => (f n).map Prod.fst) s1 beta.1 h1
        have g2 := RationallyAdditiveSemiring.ax3_mul_right (fun n => (f n).map Prod.snd) s2 beta.2 h2
        have eq1 : (fun n => ((f n).map (fun x => SemiringStr.mul x beta)).map Prod.fst) =
            fun n => ((f n).map Prod.fst).map (fun x => SemiringStr.mul x beta.1) := by funext n; cases f n <;> rfl
        have eq2 : (fun n => ((f n).map (fun x => SemiringStr.mul x beta)).map Prod.snd) =
            fun n => ((f n).map Prod.snd).map (fun x => SemiringStr.mul x beta.2) := by funext n; cases f n <;> rfl
        rw [eq1, eq2, g1, g2]; rfl
  ax4_partition_join f blocks activeJ r s hpart hr_act hr_none hrs := by
    cases hs1 : RationallyAdditiveSemiring.sumOp (fun n => (r n).map Prod.fst) with
    | none => rw [hs1] at hrs; cases hrs
    | some s1 =>
      cases hs2 : RationallyAdditiveSemiring.sumOp (fun n => (r n).map Prod.snd) with
      | none => rw [hs1, hs2] at hrs; cases hrs
      | some s2 =>
        rw [hs1, hs2] at hrs; injection hrs with hs; subst hs
        have hb1 := RationallyAdditiveSemiring.ax4_partition_join _ _ _ _ s1
          (prod_partition_proj Prod.fst hpart) (prod_block_sum_fst hr_act)
          (fun j hj => by rw [hr_none j hj]; rfl) hs1
        have hb2 := RationallyAdditiveSemiring.ax4_partition_join _ _ _ _ s2
          (prod_partition_proj Prod.snd hpart) (prod_block_sum_snd hr_act)
          (fun j hj => by rw [hr_none j hj]; rfl) hs2
        rw [hb1, hb2]
  ax5_partition_split f blocks activeJ r s hpart hf hr_act hr_none := by
    cases hs1 : RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.fst) with
    | none => rw [hs1] at hf; cases hf
    | some s1 =>
      cases hs2 : RationallyAdditiveSemiring.sumOp (fun n => (f n).map Prod.snd) with
      | none => rw [hs1, hs2] at hf; cases hf
      | some s2 =>
        rw [hs1, hs2] at hf; injection hf with hs; subst hs
        have hb1 := RationallyAdditiveSemiring.ax5_partition_split _ _ _ _ s1
          (prod_partition_proj Prod.fst hpart) hs1 (prod_block_sum_fst hr_act)
          (fun j hj => by rw [hr_none j hj]; rfl)
        have hb2 := RationallyAdditiveSemiring.ax5_partition_split _ _ _ _ s2
          (prod_partition_proj Prod.snd hpart) hs2 (prod_block_sum_snd hr_act)
          (fun j hj => by rw [hr_none j hj]; rfl)
        rw [hb1, hb2]

/-! ## Section 2: Unambiguous Kleene Calculus (`0`-BB Book-Even-Greibach-Ott) and Lemma 8 -/

/-- Multiplicative word weight `evalWordMult pi [a1, ..., ak] = pi a1 * ... * pi ak`. -/
def evalWordMult {K A : Type} [SemiringStr K] (pi : A -> K) : List A -> K
  | [] => SemiringStr.one
  | a :: w => SemiringStr.mul (pi a) (evalWordMult pi w)

/-- Word multiplication distributes over list concatenation. -/
theorem evalWordMult_append {K A : Type} [SemiringStr K] (pi : A -> K) (u v : List A) :
    evalWordMult pi (u ++ v) = SemiringStr.mul (evalWordMult pi u) (evalWordMult pi v) := by
  induction u with
  | nil => simp [evalWordMult, SemiringStr.one_mul]
  | cons a u ih => simp [evalWordMult, ih, SemiringStr.mul_assoc]

/-- Product of `f` values along a list. -/
def listProdK {K alpha : Type} [SemiringStr K] (f : alpha -> K) : List alpha -> K
  | [] => SemiringStr.one
  | x :: xs => SemiringStr.mul (f x) (listProdK f xs)

/-- `evalWordMult` over a flattened list of words equals the product of block weights. -/
theorem evalWordMult_flatten {K A : Type} [SemiringStr K] (pi : A -> K) (ws : List (List A)) :
    evalWordMult pi ws.flatten = listProdK (evalWordMult pi) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.flatten, evalWordMult_append, listProdK, ih]

/-- Regular expressions over alphabet `A`. -/
inductive KleeneRegex (A : Type) : Type
  | empty : KleeneRegex A
  | eps : KleeneRegex A
  | atom : A -> KleeneRegex A
  | alt : KleeneRegex A -> KleeneRegex A -> KleeneRegex A
  | cat : KleeneRegex A -> KleeneRegex A -> KleeneRegex A
  | star : KleeneRegex A -> KleeneRegex A

/-- Language denoted by a `KleeneRegex`. -/
def KleeneRegex.Lang {A : Type} : KleeneRegex A -> List A -> Prop
  | .empty => fun _ => False
  | .eps => fun w => w = []
  | .atom a => fun w => w = [a]
  | .alt r1 r2 => fun w => r1.Lang w \/ r2.Lang w
  | .cat r1 r2 => fun w => Exists fun p : Prod (List A) (List A) =>
      p.1 ++ p.2 = w /\ r1.Lang p.1 /\ r2.Lang p.2
  | .star r => fun w => Exists fun xs : List (List A) =>
      xs.flatten = w /\ (forall u, Membership.mem xs u -> r.Lang u)

/-- Non-empty prefix code predicate (`eps`-free prefix-free language, Definition 15 / Section 4). -/
def IsPrefixCode {A : Type} (P : List A -> Prop) : Prop :=
  (forall w, P w -> Not (w = [])) /\ (forall u v r, P u -> P v -> u ++ r = v -> r = [])

/-- Book-Even-Greibach-Ott unambiguous regular expressions. -/
inductive IsUnambigRegex {A : Type} : KleeneRegex A -> Prop
  | empty : IsUnambigRegex .empty
  | eps : IsUnambigRegex .eps
  | atom (a : A) : IsUnambigRegex (.atom a)
  | alt {r1 r2} : IsUnambigRegex r1 -> IsUnambigRegex r2 ->
      (forall w, Not (r1.Lang w /\ r2.Lang w)) -> IsUnambigRegex (.alt r1 r2)
  | cat {r1 r2} : IsUnambigRegex r1 -> IsUnambigRegex r2 ->
      (forall u1 v1 u2 v2, r1.Lang u1 -> r2.Lang v1 -> r1.Lang u2 -> r2.Lang v2 ->
        u1 ++ v1 = u2 ++ v2 -> u1 = u2 /\ v1 = v2) ->
      IsUnambigRegex (.cat r1 r2)
  | star {r} : IsUnambigRegex r -> IsPrefixCode r.Lang -> IsUnambigRegex (.star r)

/-- Star oracle delivering geometric-series sums (`Ax.2`) for constructive `evalKExpr`. -/
structure StarOracle (K : Type) [RationallyAdditiveSemiring K] where
  star : K -> K
  star_spec : forall x : K, HasSum K (fun n => some (powK x n)) (star x)

/-- Classical star oracle extracted from `RationallyAdditiveSemiring.ax2_geom`. -/
noncomputable def classicalStarOracle (K : Type) [RationallyAdditiveSemiring K] : StarOracle K where
  star x := Classical.choose (RationallyAdditiveSemiring.ax2_geom x)
  star_spec x := Classical.choose_spec (RationallyAdditiveSemiring.ax2_geom x)

/-- Evaluates a `KleeneRegex` over `K` using a `starK` operation and atom weights `pi`. -/
def evalKExpr {K A : Type} [SemiringStr K] (starK : K -> K) (pi : A -> K) : KleeneRegex A -> K
  | .empty => SemiringStr.zero
  | .eps => SemiringStr.one
  | .atom a => pi a
  | .alt r1 r2 => SemiringStr.add (evalKExpr starK pi r1) (evalKExpr starK pi r2)
  | .cat r1 r2 => SemiringStr.mul (evalKExpr starK pi r1) (evalKExpr starK pi r2)
  | .star r => starK (evalKExpr starK pi r)

/-- Elementary prefix comparison for two equal list concatenations. -/
theorem append_prefix_case {alpha : Type} (u a v b : List alpha) (h : u ++ a = v ++ b) :
    (Exists fun r => u ++ r = v) \/ (Exists fun r => v ++ r = u) := by
  induction u generalizing v with
  | nil => exact Or.inl (Exists.intro v rfl)
  | cons x xs ih =>
    cases v with
    | nil => exact Or.inr (Exists.intro (x :: xs) rfl)
    | cons y ys =>
      simp only [List.cons_append] at h
      injection h with hxy htail
      subst hxy
      match ih ys htail with
      | Or.inl (Exists.intro r hr) => exact Or.inl (Exists.intro r (by simp [hr]))
      | Or.inr (Exists.intro r hr) => exact Or.inr (Exists.intro r (by simp [hr]))

/-- Unique flattening on word lists drawn from a non-empty prefix code. -/
theorem isPrefixCode_flatten_inj {A : Type} {P : List A -> Prop} (hpc : IsPrefixCode P)
    {xs ys : List (List A)}
    (hx : forall u, Membership.mem xs u -> P u) (hy : forall v, Membership.mem ys v -> P v)
    (hflat : xs.flatten = ys.flatten) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons v ys' =>
      have hv : P v := hy v (List.Mem.head ys')
      cases v with
      | nil => exact False.elim (hpc.1 [] hv rfl)
      | cons a vs => simp [List.flatten] at hflat
  | cons u xs' ih =>
    cases ys with
    | nil =>
      have hu : P u := hx u (List.Mem.head xs')
      cases u with
      | nil => exact False.elim (hpc.1 [] hu rfl)
      | cons a us => simp [List.flatten] at hflat
    | cons v ys' =>
      have hu : P u := hx u (List.Mem.head xs')
      have hv : P v := hy v (List.Mem.head ys')
      have heq : u ++ xs'.flatten = v ++ ys'.flatten := by simpa [List.flatten] using hflat
      have huv : u = v := by
        match append_prefix_case u xs'.flatten v ys'.flatten heq with
        | Or.inl (Exists.intro r hr) => have := hpc.2 u v r hu hv hr; subst this; simpa using hr
        | Or.inr (Exists.intro r hr) => have := hpc.2 v u r hv hu hr; subst this; simpa using hr.symm
      subst huv
      have htail : xs'.flatten = ys'.flatten := List.append_cancel_left heq
      exact congrArg (List.cons u)
        (ih (fun w hw => hx w (List.Mem.tail u hw)) (fun w hw => hy w (List.Mem.tail u hw)) htail)

private theorem sumOver_star_fiber {K A : Type} [RationallyAdditiveSemiring K] [CountableType A]
    (pi : A -> K) (P : List A -> Prop) {s0 : K} (hs0 : SumOver K P (evalWordMult pi) s0) (n : Nat) :
    SumOver K (fun xs : List (List A) => (forall u, Membership.mem xs u -> P u) /\ xs.length = n)
      (listProdK (evalWordMult pi)) (powK s0 n) := by
  induction n with
  | zero =>
    have hcongr : SumOver K (fun xs : List (List A) => (forall u, Membership.mem xs u -> P u) /\ xs.length = 0)
        (listProdK (evalWordMult pi)) (powK s0 0) <->
        SumOver K (fun xs : List (List A) => xs = []) (listProdK (evalWordMult pi)) (listProdK (evalWordMult pi) []) :=
      sumOver_congr
        (fun xs => Iff.intro (fun h => List.length_eq_zero_iff.mp h.2)
          (fun h => And.intro (fun u hu => by subst h; cases hu) (by subst h; rfl)))
        (fun _ _ => rfl)
    exact hcongr.mpr (sumOver_singleton [] _)
  | succ k ih =>
    have hprod := sumOver_prod hs0 ih
    refine (sumOver_bijection (K := K) (alpha := Prod (List A) (List (List A))) (beta := List (List A))
      (fun p => p.1 :: p.2) (fun xs => match xs with | u :: us => (u, us) | [] => ([], []))
      (fun p hp => And.intro (And.intro (fun w hw => by
        cases hw with | head => exact hp.1 | tail _ ht => exact hp.2.1 w ht)
        (by simp [hp.2.2])) (And.intro rfl (by simp [listProdK])))
      (fun xs hxs => by
        cases xs with
        | nil => simp at hxs
        | cons u us =>
          exact And.intro (And.intro (hxs.1 u (List.Mem.head us))
            (And.intro (fun w hw => hxs.1 w (List.Mem.tail u hw)) (Nat.succ_inj.mp hxs.2)))
            (And.intro rfl rfl))
      (powK s0 (k + 1))).mp hprod

/-- Every `IsUnambigRegex` evaluates to the exact countable `SumOver` of its accepted word weights. -/
theorem unambigRegex_sum {K A : Type} [RationallyAdditiveSemiring K] [CountableType A]
    (so : StarOracle K) (pi : A -> K) {r : KleeneRegex A} (hu : IsUnambigRegex r) :
    SumOver K r.Lang (evalWordMult pi) (evalKExpr so.star pi r) := by
  classical
  induction hu with
  | empty => exact sumOver_allZero _ _ (fun _ hf => False.elim hf)
  | eps =>
    exact (sumOver_congr (fun _ => Iff.intro (fun h => h) (fun h => h)) (fun _ _ => rfl)).mpr
      (sumOver_singleton ([] : List A) (evalWordMult pi))
  | atom a =>
    have h1 : evalWordMult pi [a] = pi a := by simp [evalWordMult, SemiringStr.mul_one]
    have hs := sumOver_singleton [a] (evalWordMult pi)
    rw [h1] at hs; exact hs
  | @alt r1 r2 _ _ hdisj ih1 ih2 =>
    exact sumOver_disjoint_union hdisj ih1 ih2
  | @cat r1 r2 _ _ hsplit ih1 ih2 =>
    have hprod := sumOver_prod ih1 ih2
    let toA : List A -> Prod (List A) (List A) := fun w =>
      if h : (KleeneRegex.cat r1 r2).Lang w then Classical.choose h else ([], [])
    refine (sumOver_bijection (K := K) (alpha := Prod (List A) (List A)) (beta := List A)
      (fun p => p.1 ++ p.2) toA
      (fun p hp => by
        have hc : (KleeneRegex.cat r1 r2).Lang (p.1 ++ p.2) :=
          Exists.intro p (And.intro rfl (And.intro hp.1 hp.2))
        have hspec := Classical.choose_spec hc
        have hu := hsplit _ _ p.1 p.2 hspec.2.1 hspec.2.2 hp.1 hp.2 hspec.1
        have hpeq : Classical.choose hc = p := Prod.ext hu.1 hu.2
        have hta : toA (p.1 ++ p.2) = Classical.choose hc := by
          dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hc)
        exact And.intro hc (And.intro (by rw [hta, hpeq]) (evalWordMult_append pi p.1 p.2)))
      (fun w hw => by
        have hspec := Classical.choose_spec hw
        have hta : toA w = Classical.choose hw := by
          dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hw)
        rw [hta]
        exact And.intro hspec.2 (And.intro hspec.1
          ((evalWordMult_append pi _ _).symm.trans (congrArg (evalWordMult pi) hspec.1))))
      (SemiringStr.mul (evalKExpr so.star pi r1) (evalKExpr so.star pi r2))).mp hprod
  | @star r _ hpc ih =>
    let toA : List A -> List (List A) := fun w =>
      if h : (KleeneRegex.star r).Lang w then Classical.choose h else []
    have hnat : SumOver K (fun _ : Nat => True) (fun n => powK (evalKExpr so.star pi r) n)
        (so.star (evalKExpr so.star pi r)) := by
      have hfn : familyOf (fun _ : Nat => True) (fun n => powK (evalKExpr so.star pi r) n) =
          fun n => some (powK (evalKExpr so.star pi r) n) := by
        funext n
        have he : CountableType.encode (n : Nat) = n := rfl
        have hd : CountableType.decode (alpha := Nat) n = some n := rfl
        simp [familyOf, he, hd]
      unfold SumOver; rw [hfn]; exact so.star_spec _
    have hjoin : SumOver K (fun xs : List (List A) => forall u, Membership.mem xs u -> r.Lang u)
        (listProdK (evalWordMult pi)) (so.star (evalKExpr so.star pi r)) :=
      sumOver_fiber_join List.length _ (fun _ : Nat => True) _ _ (fun _ _ => trivial)
        (fun n _ => sumOver_star_fiber pi r.Lang ih n) hnat
    refine (sumOver_bijection (K := K) List.flatten toA
      (fun xs hxs => by
        have hc : (KleeneRegex.star r).Lang xs.flatten := Exists.intro xs (And.intro rfl hxs)
        have hspec := Classical.choose_spec hc
        have heq := isPrefixCode_flatten_inj hpc hspec.2 hxs hspec.1
        have hta : toA xs.flatten = Classical.choose hc := by
          dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hc)
        exact And.intro hc (And.intro (by rw [hta, heq]) (evalWordMult_flatten pi xs)))
      (fun w hw => by
        have hspec := Classical.choose_spec hw
        have hta : toA w = Classical.choose hw := by
          dsimp only [toA]; split; rfl; next hno => exact False.elim (hno hw)
        rw [hta]
        exact And.intro hspec.2 (And.intro hspec.1
          ((evalWordMult_flatten pi _).symm.trans (congrArg (evalWordMult pi) hspec.1))))
      (evalKExpr so.star pi (.star r))).mp hjoin

private theorem nodup_get_inj {alpha : Type} {xs : List alpha} (hn : xs.Nodup)
    {i j : Fin xs.length} (h : xs.get i = xs.get j) : i = j := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons y ys ih =>
    have hcons := List.nodup_cons.mp hn
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        change y = ys.get k at h
        have hm : Membership.mem ys (ys.get k) := List.get_mem ys k
        rw [<- h] at hm; exact False.elim (hcons.1 hm)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        change ys.get i' = y at h
        have hm : Membership.mem ys (ys.get i') := List.get_mem ys i'
        rw [h] at hm; exact False.elim (hcons.1 hm)
      | succ k => exact congrArg Fin.succ (ih hcons.2 h)

/-- Canonical `0 .. |Q|-1` index of a `FinDFA` state via `FinAlpha.univ`. -/
def dfaIdx {A : Type} (d : FinDFA A) (q : d.Q) : Nat :=
  match finAlphaIdx? FinAlpha.univ q with | some i => i.val | none => 0

private theorem dfaIdx_lt {A : Type} (d : FinDFA A) (q : d.Q) :
    dfaIdx d q < (FinAlpha.univ : List d.Q).length := by
  unfold dfaIdx
  cases hf : finAlphaIdx? (FinAlpha.univ : List d.Q) q with
  | none => exact False.elim (finAlphaIdx?_eq_none hf (FinAlpha.mem_univ q))
  | some i => exact i.isLt

private theorem dfaIdx_inj {A : Type} (d : FinDFA A) {q1 q2 : d.Q} (h : dfaIdx d q1 = dfaIdx d q2) :
    q1 = q2 := by
  unfold dfaIdx at h
  cases h1 : finAlphaIdx? (FinAlpha.univ : List d.Q) q1 with
  | none => exact False.elim (finAlphaIdx?_eq_none h1 (FinAlpha.mem_univ q1))
  | some i1 =>
    cases h2 : finAlphaIdx? (FinAlpha.univ : List d.Q) q2 with
    | none => exact False.elim (finAlphaIdx?_eq_none h2 (FinAlpha.mem_univ q2))
    | some i2 =>
      rw [h1, h2] at h; dsimp only at h
      have hi : i1 = i2 := Fin.ext h
      have e1 := finAlphaIdx?_some h1; have e2 := finAlphaIdx?_some h2
      rw [<- e1, <- e2, hi]

private theorem dfaIdx_get {A : Type} (d : FinDFA A) {k : Nat}
    (hk : k < (FinAlpha.univ : List d.Q).length) :
    dfaIdx d ((FinAlpha.univ : List d.Q).get (Fin.mk k hk)) = k := by
  unfold dfaIdx
  cases hf : finAlphaIdx? (FinAlpha.univ : List d.Q) ((FinAlpha.univ : List d.Q).get (Fin.mk k hk)) with
  | none => exact False.elim (finAlphaIdx?_eq_none hf (FinAlpha.mem_univ _))
  | some i => exact congrArg Fin.val (nodup_get_inj FinAlpha.nodup_univ (finAlphaIdx?_some hf))

private def firstHitPrefix {A : Type} (d : FinDFA A) (q0 qk : d.Q) :
    List A -> Option (Prod (List A) (List A))
  | [] => none
  | [_] => none
  | a :: b :: rest =>
    let q1 := d.step q0 a
    if q1 = qk then some ([a], b :: rest)
    else match firstHitPrefix d q1 qk (b :: rest) with
      | some (u, v) => some (a :: u, v)
      | none => none

private theorem firstHitPrefix_none {A : Type} (d : FinDFA A) (q0 qk : d.Q) (w : List A)
    (h : firstHitPrefix d q0 qk w = none) :
    forall u v, Not (u = []) -> Not (v = []) -> u ++ v = w -> Not (d.run q0 u = qk) := by
  induction w generalizing q0 with
  | nil => intro u v hu _ huv; cases u; exact False.elim (hu rfl); cases huv
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro u v hu hv huv
      cases u with
      | nil => exact False.elim (hu rfl)
      | cons x us =>
        injection huv with hx ht
        cases us with
        | nil => cases v with | nil => exact False.elim (hv rfl) | cons _ _ => cases ht
        | cons _ _ => cases ht
    | cons b bs =>
      intro u v hu hv huv hrun
      simp only [firstHitPrefix] at h
      split at h
      . cases h
      . next hne =>
        cases hf : firstHitPrefix d (d.step q0 a) qk (b :: bs) with
        | some p => rw [hf] at h; cases h
        | none =>
          cases u with
          | nil => exact False.elim (hu rfl)
          | cons x us =>
            simp only [List.cons_append] at huv; injection huv with hx ht; subst hx
            cases us with
            | nil => exact hne hrun
            | cons c us' => exact ih (d.step q0 x) hf (c :: us') v (by simp) hv ht hrun

private theorem firstHitPrefix_some {A : Type} (d : FinDFA A) (q0 qk : d.Q) (w u v : List A)
    (h : firstHitPrefix d q0 qk w = some (u, v)) :
    Not (u = []) /\ Not (v = []) /\ u ++ v = w /\ d.run q0 u = qk /\
      (forall u' v', Not (u' = []) -> Not (v' = []) -> u' ++ v' = u -> Not (d.run q0 u' = qk)) := by
  induction w generalizing q0 u v with
  | nil => cases h
  | cons a rest ih =>
    cases rest with
    | nil => cases h
    | cons b bs =>
      simp only [firstHitPrefix] at h
      split at h
      . next heq =>
        injection h with hp; have hu : u = [a] := congrArg Prod.fst hp.symm
        have hv : v = b :: bs := congrArg Prod.snd hp.symm
        subst hu; subst hv
        refine And.intro (by simp) (And.intro (by simp) (And.intro rfl (And.intro heq ?_)))
        intro u' v' hu' hv' huv
        cases u' with
        | nil => exact False.elim (hu' rfl)
        | cons x xs =>
          injection huv with _ ht
          cases xs with
          | nil =>
            cases v' with
            | nil => exact False.elim (hv' rfl)
            | cons _ _ => cases ht
          | cons _ _ => cases ht
      . next hne =>
        cases hf : firstHitPrefix d (d.step q0 a) qk (b :: bs) with
        | none => rw [hf] at h; cases h
        | some p =>
          rw [hf] at h; injection h with hp
          have hu : u = a :: p.1 := congrArg Prod.fst hp.symm
          have hv : v = p.2 := congrArg Prod.snd hp.symm
          subst hu; subst hv
          have ih_rec := ih (d.step q0 a) p.1 p.2 hf
          refine And.intro (by simp) (And.intro ih_rec.2.1 (And.intro (by simp [ih_rec.2.2.1])
            (And.intro ih_rec.2.2.2.1 ?_)))
          intro u' v' hu' hv' huv hrun
          cases u' with | nil => exact False.elim (hu' rfl) | cons x xs =>
            simp only [List.cons_append] at huv; injection huv with hx ht; subst hx
            cases xs with
            | nil => exact hne hrun
            | cons c xs' => exact ih_rec.2.2.2.2 (c :: xs') v' (by simp) hv' ht hrun

/-- Disjoint `alt`-fold mapping `f` over a list `xs`. -/
def foldAltMap {alpha A : Type} (f : alpha -> KleeneRegex A) : List alpha -> KleeneRegex A
  | [] => .empty
  | x :: xs => .alt (f x) (foldAltMap f xs)

private theorem foldAltMap_lang {alpha A : Type} (f : alpha -> KleeneRegex A) (xs : List alpha) (w : List A) :
    (foldAltMap f xs).Lang w <-> Exists fun x => Membership.mem xs x /\ (f x).Lang w := by
  induction xs with
  | nil =>
    refine Iff.intro (fun h => False.elim h) (fun h => match h with | Exists.intro _ hp => by cases hp.1)
  | cons y ys ih =>
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . cases h with
      | inl hy => exact Exists.intro y (And.intro (List.Mem.head ys) hy)
      | inr hys => match ih.mp hys with
        | Exists.intro z hz => exact Exists.intro z (And.intro (List.Mem.tail y hz.1) hz.2)
    . match h with
      | Exists.intro z (And.intro hm hz) =>
        cases hm with
        | head => exact Or.inl hz
        | tail _ hty => exact Or.inr (ih.mpr (Exists.intro z (And.intro hty hz)))

private theorem foldAltMap_unambig {alpha A : Type} (f : alpha -> KleeneRegex A) (xs : List alpha)
    (hn : xs.Nodup) (hu : forall x, Membership.mem xs x -> IsUnambigRegex (f x))
    (hdisj : forall x y w, Not (x = y) -> Membership.mem xs x -> Membership.mem xs y ->
      Not ((f x).Lang w /\ (f y).Lang w)) :
    IsUnambigRegex (foldAltMap f xs) := by
  induction xs with
  | nil => exact IsUnambigRegex.empty
  | cons y ys ih =>
    have hcons := List.nodup_cons.mp hn
    refine IsUnambigRegex.alt (hu y (List.Mem.head ys))
      (ih hcons.2 (fun z hz => hu z (List.Mem.tail y hz))
        (fun a b w hab ha hb => hdisj a b w hab (List.Mem.tail y ha) (List.Mem.tail y hb)))
      (fun w hc => ?_)
    match (foldAltMap_lang f ys w).mp hc.2 with
    | Exists.intro z (And.intro hzm hzw) =>
      have hne : Not (y = z) := fun hyz => hcons.1 (Eq.subst hyz.symm hzm)
      exact hdisj y z w hne (List.Mem.head ys) (List.Mem.tail y hzm) (And.intro hc.1 hzw)

/-- Non-empty words driving `d` from `i` to `j` with all strictly intermediate state indices `< k`. -/
def dfaRunBetween {A : Type} (d : FinDFA A) (i j : d.Q) (k : Nat) (w : List A) : Prop :=
  Not (w = []) /\ d.run i w = j /\
    (forall u v, Not (u = []) -> Not (v = []) -> u ++ v = w -> dfaIdx d (d.run i u) < k)

/-- McNaughton-Yamada base-step regex (`k = 0`) between DFA states `i` and `j`. -/
def dfaStepRegex {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (i j : d.Q) : KleeneRegex A :=
  foldAltMap KleeneRegex.atom (FinAlpha.univ.filter (fun a => decide (d.step i a = j)))

/-- McNaughton-Yamada inductive regex `R_ne(i, j, k)` between states `i` and `j` via indices `< k`. -/
def dfaBetweenRegex {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (i j : d.Q) :
    Nat -> KleeneRegex A
  | 0 => dfaStepRegex d i j
  | k + 1 =>
    if _h : k < (FinAlpha.univ : List d.Q).length then
      let qk := (FinAlpha.univ : List d.Q).get (Fin.mk k _h)
      .alt (dfaBetweenRegex d i j k)
        (.cat (dfaBetweenRegex d i qk k)
          (.cat (.star (dfaBetweenRegex d qk qk k)) (dfaBetweenRegex d qk j k)))
    else dfaBetweenRegex d i j k

/-- Unambiguous regex recognizing the exact language of `d : FinDFA A` (Book-Even-Greibach-Ott 1971). -/
def dfaToRegex {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) : KleeneRegex A :=
  let accNE := foldAltMap
    (fun q => dfaBetweenRegex d d.start q (FinAlpha.univ : List d.Q).length)
    (FinAlpha.univ.filter d.accept)
  if d.accept d.start then .alt .eps accNE else accNE

private theorem dfaStepRegex_spec {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (i j : d.Q)
    (w : List A) : (dfaStepRegex d i j).Lang w <-> dfaRunBetween d i j 0 w := by
  simp only [dfaStepRegex, foldAltMap_lang, KleeneRegex.Lang]
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . match h with
    | Exists.intro a (And.intro hm hw) =>
      subst hw
      have hst : d.step i a = j := by simpa [FinAlpha.mem_univ] using hm
      refine And.intro (by simp) (And.intro (by simp [FinDFA.run, hst]) ?_)
      intro u v hu hv huv
      cases u with
      | nil => exact False.elim (hu rfl)
      | cons x xs =>
        injection huv with _ ht
        cases xs with
        | nil => cases v with | nil => exact False.elim (hv rfl) | cons _ _ => cases ht
        | cons _ _ => cases ht
  . cases w with
    | nil => exact False.elim (h.1 rfl)
    | cons a rest =>
      cases rest with
      | nil =>
        have hst : d.step i a = j := h.2.1
        exact Exists.intro a (And.intro (by simp [FinAlpha.mem_univ, hst]) rfl)
      | cons b bs =>
        have hlt := h.2.2 [a] (b :: bs) (by simp) (by simp) rfl
        omega

private theorem dfaRunBetween_mono {A : Type} (d : FinDFA A) {i j : d.Q} {k1 k2 : Nat}
    (hk : k1 <= k2) {w : List A} (h : dfaRunBetween d i j k1 w) : dfaRunBetween d i j k2 w :=
  And.intro h.1 (And.intro h.2.1 (fun u v hu hv huv => Nat.lt_of_lt_of_le (h.2.2 u v hu hv huv) hk))

private theorem dfaRunBetween_append {A : Type} (d : FinDFA A) {i m j : d.Q} {k : Nat} {u v : List A}
    (hidx : dfaIdx d m < k) (hu : dfaRunBetween d i m k u) (hv : dfaRunBetween d m j k v) :
    dfaRunBetween d i j k (u ++ v) := by
  refine And.intro (by cases u with | nil => exact False.elim (hu.1 rfl) | cons _ _ => simp)
    (And.intro (by rw [FinDFA.run_append, hu.2.1, hv.2.1]) ?_)
  intro x y hx hy hxy
  match append_prefix_case x y u v hxy with
  | Or.inl (Exists.intro r hr) =>
    cases r with
    | nil => rw [List.append_nil] at hr; subst hr; rw [hu.2.1]; exact hidx
    | cons c cs =>
      have hxu : x ++ (c :: cs) = u := hr
      exact hu.2.2 x (c :: cs) hx (by simp) hxu
  | Or.inr (Exists.intro r hr) =>
    cases r with
    | nil => rw [List.append_nil] at hr; subst hr; rw [hu.2.1]; exact hidx
    | cons c cs =>
      have hux : u ++ (c :: cs) = x := hr
      have hc : (c :: cs) ++ y = v := by
        rw [<- hux, List.append_assoc] at hxy; exact List.append_cancel_left hxy
      rw [<- hux, FinDFA.run_append, hu.2.1]
      exact hv.2.2 (c :: cs) y (by simp) hy hc

private theorem dfaRunBetween_star {A : Type} (d : FinDFA A) (qk : d.Q) (k : Nat) (hk : dfaIdx d qk < k + 1)
    (ys : List (List A)) (hys : forall u, Membership.mem ys u -> dfaRunBetween d qk qk k u) :
    d.run qk ys.flatten = qk /\
      (forall x y, Not (x = []) -> Not (y = []) -> x ++ y = ys.flatten -> dfaIdx d (d.run qk x) < k + 1) := by
  induction ys with
  | nil =>
    refine And.intro rfl (fun x _ hx _ hxy => by cases x; exact False.elim (hx rfl); cases hxy)
  | cons u us ih =>
    have hu := hys u (List.Mem.head us)
    have ihs := ih (fun v hv => hys v (List.Mem.tail u hv))
    refine And.intro (by simp [List.flatten, FinDFA.run_append, hu.2.1, ihs.1]) ?_
    intro x y hx hy hxy
    simp only [List.flatten] at hxy
    match append_prefix_case x y u us.flatten hxy with
    | Or.inl (Exists.intro r hr) =>
      cases r with
      | nil => rw [List.append_nil] at hr; subst hr; rw [hu.2.1]; exact hk
      | cons c cs => exact Nat.lt_succ_of_lt (hu.2.2 x (c :: cs) hx (by simp) hr)
    | Or.inr (Exists.intro r hr) =>
      cases r with
      | nil => rw [List.append_nil] at hr; subst hr; rw [hu.2.1]; exact hk
      | cons c cs =>
        have hcy : (c :: cs) ++ y = us.flatten := by
          rw [<- hr, List.append_assoc] at hxy; exact List.append_cancel_left hxy
        rw [<- hr, FinDFA.run_append, hu.2.1]
        exact ihs.2 (c :: cs) y (by simp) hy hcy

private theorem dfaRunBetween_nohit_lt {A : Type} (d : FinDFA A) {i j qk : d.Q} {k : Nat}
    (hk : dfaIdx d qk = k) {w : List A} (hw : dfaRunBetween d i j (k + 1) w)
    (hno : forall u v, Not (u = []) -> Not (v = []) -> u ++ v = w -> Not (d.run i u = qk)) :
    dfaRunBetween d i j k w := by
  refine And.intro hw.1 (And.intro hw.2.1 ?_)
  intro u v hu hv huv
  have hlt := hw.2.2 u v hu hv huv
  have hne : Not (dfaIdx d (d.run i u) = k) := fun he =>
    hno u v hu hv huv (dfaIdx_inj d (he.trans hk.symm))
  omega

private theorem dfaRunBetween_tail_k1 {A : Type} (d : FinDFA A) {i j qk : d.Q} {k : Nat}
    {u v : List A} (hu : Not (u = [])) (hru : d.run i u = qk)
    (hw : dfaRunBetween d i j (k + 1) (u ++ v)) :
    v = [] \/ dfaRunBetween d qk j (k + 1) v := by
  cases v with
  | nil => exact Or.inl rfl
  | cons a rest =>
    refine Or.inr (And.intro (by simp) (And.intro ?_ ?_))
    . have h := hw.2.1; rw [FinDFA.run_append, hru] at h; exact h
    . intro x y hx hy hxy
      have hlt := hw.2.2 (u ++ x) y (by cases u with | nil => exact False.elim (hu rfl) | cons _ _ => simp) hy
        (by rw [List.append_assoc, hxy])
      rwa [FinDFA.run_append, hru] at hlt

private theorem dfaRunBetween_prefix_lt {A : Type} (d : FinDFA A) {i j qk : d.Q} {k : Nat}
    (hk : dfaIdx d qk = k) {u v : List A} (hu : Not (u = [])) (_hv : Not (v = []))
    (hru : d.run i u = qk) (hw : dfaRunBetween d i j (k + 1) (u ++ v))
    (hmin : forall x y, Not (x = []) -> Not (y = []) -> x ++ y = u -> Not (d.run i x = qk)) :
    dfaRunBetween d i qk k u := by
  refine And.intro hu (And.intro hru ?_)
  intro x y hx hy hxy
  have hv_ne : Not (y ++ v = []) := by cases y with | nil => exact False.elim (hy rfl) | cons _ _ => simp
  have hlt := hw.2.2 x (y ++ v) hx hv_ne (by rw [<- List.append_assoc, hxy])
  have hne : Not (dfaIdx d (d.run i x) = k) := fun he =>
    hmin x y hx hy hxy (dfaIdx_inj d (he.trans hk.symm))
  omega

private theorem dfaRunBetween_loop_split {A : Type} (d : FinDFA A) {j qk : d.Q} {k : Nat}
    (hk : dfaIdx d qk = k) (n : Nat) (v : List A) (hlen : v.length <= n)
    (hv : dfaRunBetween d qk j (k + 1) v) :
    Exists fun p : Prod (List (List A)) (List A) => p.1.flatten ++ p.2 = v /\
      (forall y, Membership.mem p.1 y -> dfaRunBetween d qk qk k y) /\ dfaRunBetween d qk j k p.2 := by
  induction n generalizing v with
  | zero =>
    have hv0 : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    exact False.elim (hv.1 hv0)
  | succ m ih =>
    cases hf : firstHitPrefix d qk qk v with
    | none =>
      exact Exists.intro ([], v) (And.intro rfl (And.intro (fun y hy => by cases hy)
        (dfaRunBetween_nohit_lt d hk hv (firstHitPrefix_none d qk qk v hf))))
    | some p =>
      have hp := firstHitPrefix_some d qk qk v p.1 p.2 hf
      have hy : dfaRunBetween d qk qk k p.1 :=
        dfaRunBetween_prefix_lt d hk hp.1 hp.2.1 hp.2.2.2.1 (Eq.subst hp.2.2.1.symm hv) hp.2.2.2.2
      have hrest : dfaRunBetween d qk j (k + 1) p.2 :=
        match dfaRunBetween_tail_k1 d hp.1 hp.2.2.2.1 (Eq.subst hp.2.2.1.symm hv) with
        | Or.inl hnil => False.elim (hp.2.1 hnil)
        | Or.inr hr => hr
      have hlen1 : p.1.length >= 1 := Nat.pos_of_ne_zero (fun hz => hp.1 (List.length_eq_zero_iff.mp hz))
      have hlen2 : p.2.length <= m := by
        have hsum : p.1.length + p.2.length = v.length := by rw [<- List.length_append, hp.2.2.1]
        omega
      match ih p.2 hlen2 hrest with
      | Exists.intro q (And.intro hq1 (And.intro hq2 hq3)) =>
        refine Exists.intro (p.1 :: q.1, q.2) (And.intro ?_ (And.intro ?_ hq3))
        . rw [List.flatten_cons, List.append_assoc, hq1, hp.2.2.1]
        . intro y hy'; cases hy' with | head => exact hy | tail _ ht => exact hq2 y ht

/-- Equivalence between `dfaBetweenRegex d i j k` and `dfaRunBetween d i j k`. -/
theorem dfaBetweenRegex_spec {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (i j : d.Q) (k : Nat)
    (w : List A) : (dfaBetweenRegex d i j k).Lang w <-> dfaRunBetween d i j k w := by
  induction k generalizing i j w with
  | zero => exact dfaStepRegex_spec d i j w
  | succ k ih =>
    simp only [dfaBetweenRegex]
    split
    . next hk =>
      let qk := (FinAlpha.univ : List d.Q).get (Fin.mk k hk)
      have hidx : dfaIdx d qk = k := dfaIdx_get d hk
      refine Iff.intro (fun hw => ?_) (fun hw => ?_)
      . cases hw with
        | inl hl => exact dfaRunBetween_mono d (Nat.le_succ k) ((ih i j w).mp hl)
        | inr hr =>
          match hr with
          | Exists.intro p1 (And.intro hcat1 (And.intro hu1 (Exists.intro p2
              (And.intro hcat2 (And.intro hys hv2))))) =>
            match hys with
            | Exists.intro ys (And.intro hflat hys_m) =>
              have hu1' := dfaRunBetween_mono d (Nat.le_succ k) ((ih i qk p1.1).mp hu1)
              have hv2' := dfaRunBetween_mono d (Nat.le_succ k) ((ih qk j p2.2).mp hv2)
              have hstar := dfaRunBetween_star d qk k (by omega) ys (fun y hy => (ih qk qk y).mp (hys_m y hy))
              have hz' : dfaRunBetween d qk j (k + 1) p1.2 := by
                refine And.intro (by
                  rw [<- hcat2, <- hflat]
                  have hne := hv2'.1
                  cases hp2 : p2.2 with | nil => exact False.elim (hne hp2) | cons _ _ => simp)
                  (And.intro (by rw [<- hcat2, <- hflat, FinDFA.run_append, hstar.1, hv2'.2.1]) ?_)
                intro x y hx hy hxy
                rw [<- hcat2, <- hflat] at hxy
                match append_prefix_case x y ys.flatten p2.2 hxy with
                | Or.inl (Exists.intro r hr) =>
                  cases r with
                  | nil =>
                    rw [List.append_nil] at hr; subst hr; rw [hstar.1]; omega
                  | cons c cs => exact hstar.2 x (c :: cs) hx (by simp) hr
                | Or.inr (Exists.intro r hr) =>
                  cases r with
                  | nil => rw [List.append_nil] at hr; subst hr; rw [hstar.1]; omega
                  | cons c cs =>
                    have hcy : (c :: cs) ++ y = p2.2 := by
                      rw [<- hr, List.append_assoc] at hxy; exact List.append_cancel_left hxy
                    rw [<- hr, FinDFA.run_append, hstar.1]
                    exact hv2'.2.2 (c :: cs) y (by simp) hy hcy
              rw [<- hcat1]; exact dfaRunBetween_append d (by omega) hu1' hz'
      . cases hf : firstHitPrefix d i qk w with
        | none => exact Or.inl ((ih i j w).mpr (dfaRunBetween_nohit_lt d hidx hw (firstHitPrefix_none d i qk w hf)))
        | some p =>
          have hp := firstHitPrefix_some d i qk w p.1 p.2 hf
          have hu1 := dfaRunBetween_prefix_lt d hidx hp.1 hp.2.1 hp.2.2.2.1 (Eq.subst hp.2.2.1.symm hw) hp.2.2.2.2
          have hrest : dfaRunBetween d qk j (k + 1) p.2 :=
            match dfaRunBetween_tail_k1 d hp.1 hp.2.2.2.1 (Eq.subst hp.2.2.1.symm hw) with
            | Or.inl hnil => False.elim (hp.2.1 hnil)
            | Or.inr hr => hr
          match dfaRunBetween_loop_split d hidx p.2.length p.2 (Nat.le_refl _) hrest with
          | Exists.intro q (And.intro hcat2 (And.intro hys hv2)) =>
            refine Or.inr (Exists.intro (p.1, p.2) (And.intro hp.2.2.1 (And.intro ((ih i qk p.1).mpr hu1) ?_)))
            exact Exists.intro (q.1.flatten, q.2) (And.intro hcat2
              (And.intro (Exists.intro q.1 (And.intro rfl (fun y hy => (ih qk qk y).mpr (hys y hy))))
                ((ih qk j q.2).mpr hv2)))
    . next hno =>
      refine Iff.intro (fun hw => dfaRunBetween_mono d (Nat.le_succ k) ((ih i j w).mp hw)) (fun hw => ?_)
      refine (ih i j w).mpr (And.intro hw.1 (And.intro hw.2.1 (fun u _ _ _ _ => ?_)))
      exact Nat.lt_of_lt_of_le (dfaIdx_lt d (d.run i u)) (Nat.le_of_not_lt hno)

private theorem dfaBetween_prefixCode {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (qk : d.Q)
    (k : Nat) (hk : dfaIdx d qk = k) : IsPrefixCode (dfaBetweenRegex d qk qk k).Lang := by
  refine And.intro (fun w hw => ((dfaBetweenRegex_spec d qk qk k w).mp hw).1) ?_
  intro u v r hu hv hur
  have hu' := (dfaBetweenRegex_spec d qk qk k u).mp hu
  have hv' := (dfaBetweenRegex_spec d qk qk k v).mp hv
  cases r with
  | nil => rfl
  | cons c cs =>
    have hlt := hv'.2.2 u (c :: cs) hu'.1 (by simp) hur
    rw [hu'.2.1, hk] at hlt; omega

private theorem dfaBetween_star_cat_inj {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A)
    (qk j : d.Q) (k : Nat) (hk : dfaIdx d qk = k)
    (ys1 ys2 : List (List A)) (v1 v2 : List A)
    (hys1 : forall y, Membership.mem ys1 y -> (dfaBetweenRegex d qk qk k).Lang y)
    (hys2 : forall y, Membership.mem ys2 y -> (dfaBetweenRegex d qk qk k).Lang y)
    (hv1 : (dfaBetweenRegex d qk j k).Lang v1) (hv2 : (dfaBetweenRegex d qk j k).Lang v2)
    (heq : ys1.flatten ++ v1 = ys2.flatten ++ v2) : ys1.flatten = ys2.flatten /\ v1 = v2 := by
  have hpc := dfaBetween_prefixCode d qk k hk
  have hinj : ys1 = ys2 /\ v1 = v2 := by
    induction ys1 generalizing ys2 with
    | nil =>
      cases ys2 with
      | nil => exact And.intro rfl heq
      | cons y ys2' =>
        have hy := (dfaBetweenRegex_spec d qk qk k y).mp (hys2 y (List.Mem.head ys2'))
        have hv1' := (dfaBetweenRegex_spec d qk j k v1).mp hv1
        have hv2' := (dfaBetweenRegex_spec d qk j k v2).mp hv2
        have hne : Not (ys2'.flatten ++ v2 = []) := by
          cases v2 with | nil => exact False.elim (hv2'.1 rfl) | cons _ _ => simp
        have hlt := hv1'.2.2 y (ys2'.flatten ++ v2) hy.1 hne
          (by simpa [List.flatten, List.append_assoc] using heq.symm)
        rw [hy.2.1, hk] at hlt; omega
    | cons y ys1' ih =>
      cases ys2 with
      | nil =>
        have hy := (dfaBetweenRegex_spec d qk qk k y).mp (hys1 y (List.Mem.head ys1'))
        have hv1' := (dfaBetweenRegex_spec d qk j k v1).mp hv1
        have hv2' := (dfaBetweenRegex_spec d qk j k v2).mp hv2
        have hne : Not (ys1'.flatten ++ v1 = []) := by
          cases v1 with | nil => exact False.elim (hv1'.1 rfl) | cons _ _ => simp
        have hlt := hv2'.2.2 y (ys1'.flatten ++ v1) hy.1 hne
          (by simpa [List.flatten, List.append_assoc] using heq)
        rw [hy.2.1, hk] at hlt; omega
      | cons y2 ys2' =>
        have hy1 := hys1 y (List.Mem.head ys1')
        have hy2 := hys2 y2 (List.Mem.head ys2')
        have heq' : y ++ (ys1'.flatten ++ v1) = y2 ++ (ys2'.flatten ++ v2) := by
          simpa [List.flatten, List.append_assoc] using heq
        have hyy : y = y2 := by
          match append_prefix_case y _ y2 _ heq' with
          | Or.inl (Exists.intro r hr) => have := hpc.2 y y2 r hy1 hy2 hr; subst this; simpa using hr
          | Or.inr (Exists.intro r hr) => have := hpc.2 y2 y r hy2 hy1 hr; subst this; simpa using hr.symm
        subst hyy
        have rec_pair := ih ys2' (fun z hz => hys1 z (List.Mem.tail y hz))
          (fun z hz => hys2 z (List.Mem.tail y hz)) (List.append_cancel_left heq')
        exact And.intro (congrArg (List.cons y) rec_pair.1) rec_pair.2
  exact And.intro (congrArg List.flatten hinj.1) hinj.2

private theorem nodup_filter {alpha : Type} (p : alpha -> Bool) {xs : List alpha} (h : xs.Nodup) :
    (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hc := List.nodup_cons.mp h
    simp only [List.filter]
    cases p x with
    | false => exact ih hc.2
    | true =>
      exact List.nodup_cons.mpr (And.intro (fun hm => hc.1 (List.mem_filter.mp hm).1) (ih hc.2))

/-- Every `dfaBetweenRegex d i j k` is unambiguous. -/
theorem dfaBetweenRegex_unambig {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (i j : d.Q) (k : Nat) :
    IsUnambigRegex (dfaBetweenRegex d i j k) := by
  induction k generalizing i j with
  | zero =>
    refine foldAltMap_unambig KleeneRegex.atom _ (nodup_filter _ FinAlpha.nodup_univ)
      (fun a _ => IsUnambigRegex.atom a) (fun x y w hxy _ _ hc => ?_)
    have h1 := hc.1; have h2 := hc.2; simp only [KleeneRegex.Lang] at h1 h2
    rw [h1] at h2; injection h2 with hxy'; exact hxy hxy'
  | succ k ih =>
    simp only [dfaBetweenRegex]
    split
    . next hk =>
      let qk := (FinAlpha.univ : List d.Q).get (Fin.mk k hk)
      have hidx : dfaIdx d qk = k := dfaIdx_get d hk
      have hpc := dfaBetween_prefixCode d qk k hidx
      have hinner : IsUnambigRegex (.cat (.star (dfaBetweenRegex d qk qk k)) (dfaBetweenRegex d qk j k)) := by
        refine IsUnambigRegex.cat (IsUnambigRegex.star (ih qk qk) hpc) (ih qk j) ?_
        intro z1 v1 z2 v2 hz1 hv1 hz2 hv2 hcat
        match hz1, hz2 with
        | Exists.intro ys1 (And.intro hf1 hys1), Exists.intro ys2 (And.intro hf2 hys2) =>
          subst hf1; subst hf2
          exact dfaBetween_star_cat_inj d qk j k hidx ys1 ys2 v1 v2 hys1 hys2 hv1 hv2 hcat
      have houter : IsUnambigRegex (.cat (dfaBetweenRegex d i qk k)
          (.cat (.star (dfaBetweenRegex d qk qk k)) (dfaBetweenRegex d qk j k))) := by
        refine IsUnambigRegex.cat (ih i qk) hinner ?_
        intro u1 z1 u2 z2 hu1 hz1 hu2 hz2 hcat
        have hu1' := (dfaBetweenRegex_spec d i qk k u1).mp hu1
        have hu2' := (dfaBetweenRegex_spec d i qk k u2).mp hu2
        have huu : u1 = u2 := by
          match append_prefix_case u1 z1 u2 z2 hcat with
          | Or.inl (Exists.intro r hr) =>
            cases r with | nil => simpa using hr | cons c cs =>
              have hlt := hu2'.2.2 u1 (c :: cs) hu1'.1 (by simp) hr
              rw [hu1'.2.1, hidx] at hlt; omega
          | Or.inr (Exists.intro r hr) =>
            cases r with | nil => simpa using hr.symm | cons c cs =>
              have hlt := hu1'.2.2 u2 (c :: cs) hu2'.1 (by simp) hr
              rw [hu2'.2.1, hidx] at hlt; omega
        subst huu; exact And.intro rfl (List.append_cancel_left hcat)
      refine IsUnambigRegex.alt (ih i j) houter (fun w hc => ?_)
      have hl := (dfaBetweenRegex_spec d i j k w).mp hc.1
      match hc.2 with
      | Exists.intro p1 (And.intro hcat1 (And.intro hu1 (Exists.intro p2
          (And.intro hcat2 (And.intro _ hv2))))) =>
        have hu1' := (dfaBetweenRegex_spec d i qk k p1.1).mp hu1
        have hv2' := (dfaBetweenRegex_spec d qk j k p2.2).mp hv2
        have hzne : Not (p1.2 = []) := by
          rw [<- hcat2]
          have hne := hv2'.1
          cases hp2 : p2.2 with | nil => exact False.elim (hne hp2) | cons _ _ => simp
        have hlt := hl.2.2 p1.1 p1.2 hu1'.1 hzne hcat1
        rw [hu1'.2.1, hidx] at hlt; omega
    . exact ih i j

/-- Language correctness of `dfaToRegex d`. -/
theorem dfaToRegex_spec {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) (w : List A) :
    (dfaToRegex d).Lang w <-> d.Accepts w := by
  unfold dfaToRegex FinDFA.Accepts
  have hne : (foldAltMap (fun q => dfaBetweenRegex d d.start q (FinAlpha.univ : List d.Q).length)
      (FinAlpha.univ.filter d.accept)).Lang w <-> Not (w = []) /\ d.accept (d.run d.start w) = true := by
    rw [foldAltMap_lang]
    refine Iff.intro (fun h => ?_) (fun h => ?_)
    . match h with
      | Exists.intro q (And.intro hm hq) =>
        have hrun := (dfaBetweenRegex_spec d d.start q _ w).mp hq
        have hacc : d.accept q = true := by simpa [FinAlpha.mem_univ] using hm
        exact And.intro hrun.1 (by rw [hrun.2.1]; exact hacc)
    . refine Exists.intro (d.run d.start w) (And.intro (by simp [FinAlpha.mem_univ, h.2]) ?_)
      exact (dfaBetweenRegex_spec d d.start (d.run d.start w) _ w).mpr
        (And.intro h.1 (And.intro rfl (fun u _ _ _ _ => dfaIdx_lt d (d.run d.start u))))
  cases ha : d.accept d.start with
  | true =>
    simp [KleeneRegex.Lang, hne]
    cases w with
    | nil => simp [FinDFA.run, ha]
    | cons a ws => simp
  | false =>
    simp [hne]
    cases w with
    | nil => simp [FinDFA.run, ha]
    | cons a ws => simp

/-- Unambiguity of `dfaToRegex d`. -/
theorem dfaToRegex_unambig {A : Type} [FinAlpha A] [DecidableEq A] (d : FinDFA A) :
    IsUnambigRegex (dfaToRegex d) := by
  unfold dfaToRegex
  have hacc : IsUnambigRegex (foldAltMap
      (fun q => dfaBetweenRegex d d.start q (FinAlpha.univ : List d.Q).length)
      (FinAlpha.univ.filter d.accept)) := by
    refine foldAltMap_unambig _ _ (nodup_filter _ FinAlpha.nodup_univ)
      (fun q _ => dfaBetweenRegex_unambig d d.start q _) (fun q1 q2 w hne _ _ hc => ?_)
    have h1 := (dfaBetweenRegex_spec d d.start q1 _ w).mp hc.1
    have h2 := (dfaBetweenRegex_spec d d.start q2 _ w).mp hc.2
    exact hne (h1.2.1.symm.trans h2.2.1)
  cases ha : d.accept d.start with
  | true =>
    simp
    refine IsUnambigRegex.alt IsUnambigRegex.eps hacc (fun w hc => ?_)
    match (foldAltMap_lang _ _ w).mp hc.2 with
    | Exists.intro q (And.intro _ hq) =>
      exact ((dfaBetweenRegex_spec d d.start q _ w).mp hq).1 hc.1
  | false => simp; exact hacc

/-- **Lemma 8 (Baudru et al. 2022):** Every regular language over a finite alphabet has a
countable multiplicative weight sum in any rationally additive semiring `K`. -/
theorem lemma8_regular_summable {K A : Type} [RationallyAdditiveSemiring K]
    [FinAlpha A] [DecidableEq A] [CountableType A]
    {L : List A -> Prop} (hreg : IsRegular L) (pi : A -> K) :
    SummableOver K L (evalWordMult pi) := by
  match hreg with
  | Exists.intro d hd =>
    have hsum := unambigRegex_sum (classicalStarOracle K) pi (dfaToRegex_unambig d)
    exact Exists.intro _ ((sumOver_congr (fun w => (hd w).trans (dfaToRegex_spec d w).symm)
      (fun _ _ => rfl)).mpr hsum)
