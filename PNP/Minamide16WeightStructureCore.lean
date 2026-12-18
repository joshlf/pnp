/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Minamide16StackSignatureAndIndexedSemiringCore

/-!
# Weight Structures and Height Semiring (Minamide 2016, Section 6)

Zero-Mathlib formalization of Section 6 of Yasuhiko Minamide, *"Weighted Pushdown Systems with
Indexed Weight Domains"* (*Logical Methods in Computer Science*, Vol. 12(2:9):1-27, 2016,
`doi:10.2168/lmcs-12(2:9)2016`, `arXiv:1603.07790`).

## Main Components

1. **Weight Structures (`Definition 6.1`):** `WeightStructure` restricting multiplication `scMul`
   to strictly compatible proper signatures `w1 / w` and `w / w2`, plus top-adjoined extension
   `toD`, `toExt`, and `toTensor`.
2. **Conversion Functoriality and Associativity (`Lemmas 6.3-6.4`, `Theorem 6.2`):**
   Both left and right conversion commutation laws (`toExt_mul_left`, `toExt_mul_right`,
   `toExt_mul`, **Lemma 6.4**), 5-case tensor associativity (`toTensor_assoc`, **Lemma 6.3**),
   and the induced `ConvIndexedSemiring (StackSig Gamma)` (**Theorem 6.2**).
3. **Stack-Height Domain (`Examples 5.3 and 6.5`):** Computable height weight structure
   `heightWeightStruct` over `HeightDom` and induced `heightIndexedSemiring`.
-/

set_option autoImplicit false

namespace PNP.Minamide16

open PNP.Baudru21

/-! ## Section 6: Weight Structures (`Definition 6.1`, `Theorem 6.2`, `Lemmas 6.3-6.4`, `Ex 6.5`) -/

/-- Proper stack signatures `Gamma^* x Gamma^*` for weight structures (`Section 6`). -/
abbrev ProperSig (Gamma : Type) : Type := Prod (List Gamma) (List Gamma)

/-- Order `ProperSig.le s1 s2` (`w1 / w2 <= w1 w / w2 w`). -/
abbrev ProperSig.le {Gamma : Type} (s1 s2 : ProperSig Gamma) : Prop :=
  Exists fun w : List Gamma => s2.1 = s1.1 ++ w /\ s2.2 = s1.2 ++ w

/-- Reflexivity of `ProperSig.le`. -/
theorem ProperSig.le_refl {Gamma : Type} (s : ProperSig Gamma) : ProperSig.le s s :=
  Exists.intro [] (And.intro (List.append_nil s.1).symm (List.append_nil s.2).symm)

/-- Transitivity of `ProperSig.le`. -/
theorem ProperSig.le_trans {Gamma : Type} {s1 s2 s3 : ProperSig Gamma}
    (h12 : ProperSig.le s1 s2) (h23 : ProperSig.le s2 s3) : ProperSig.le s1 s3 := by
  cases h12 with | intro d1 _hu_107 =>
  cases _hu_107 with | intro h1a h1b =>
  cases h23 with | intro d2 _hu_108 =>
  cases _hu_108 with | intro h2a h2b =>
  exact Exists.intro (d1 ++ d2)
    (And.intro (by rw [h2a, h1a, List.append_assoc]) (by rw [h2b, h1b, List.append_assoc]))

/-- Canonical suffix extension witness for `ProperSig.le`. -/
theorem ProperSig.le_append {Gamma : Type} (w1 w2 w : List Gamma) :
    ProperSig.le (w1, w2) (w1 ++ w, w2 ++ w) :=
  Exists.intro w (And.intro rfl rfl)

/-- Compatibility of `ProperSig.le` with strictly compatible composition `(w1/w) * (w/w2)`. -/
theorem ProperSig.le_scMul {Gamma : Type} {s1 s1' s2 s2' : ProperSig Gamma}
    (h1 : ProperSig.le s1 s1') (h2 : ProperSig.le s2 s2')
    (hsc : s1.2 = s2.1) (hsc' : s1'.2 = s2'.1) :
    ProperSig.le (s1.1, s2.2) (s1'.1, s2'.2) := by
  cases h1 with | intro d1 _hu_109 =>
  cases _hu_109 with | intro ha1 hb1 =>
  cases h2 with | intro d2 _hu_110 =>
  cases _hu_110 with | intro ha2 hb2 =>
  have hd : d1 = d2 := list_append_cancel_left s1.2 d1 d2 (by rw [<- hb1, hsc', ha2, hsc])
  subst hd
  exact Exists.intro d1 (And.intro ha1 hb2)

/-- Conversion between `ProperSig.le` and `sigLe` on proper signatures. -/
theorem properSig_le_iff_sigLe {Gamma : Type} (s1 s2 : ProperSig Gamma) :
    ProperSig.le s1 s2 <-> sigLe (.proper s1.1 s1.2) (.proper s2.1 s2.2) :=
  Iff.rfl

/-- Weight structure over alphabet `Gamma` (**Definition 6.1**): multiplication `scMul` is
defined only for strictly compatible proper stack signatures `s1.2 = s2.1`. -/
structure WeightStructure (Gamma : Type) where
  -- Weight domain for each proper signature `w1 / w2`.
  D : ProperSig Gamma -> Type
  -- Idempotent addition on each fiber `D s`.
  add : forall {s : ProperSig Gamma}, D s -> D s -> D s
  -- Additive zero at each proper signature `s`.
  zero : forall s : ProperSig Gamma, D s
  -- Strictly compatible multiplication `D (w1, w) -> D (w, w2) -> D (w1, w2)`.
  scMul : forall {s1 s2 : ProperSig Gamma}, s1.2 = s2.1 -> D s1 -> D s2 -> D (s1.1, s2.2)
  -- Indexed neutral element `1_{w/w}` for `eps/eps <= w/w`.
  one : forall w : List Gamma, D (w, w)
  -- Associativity of `add`.
  add_assoc : forall {s : ProperSig Gamma} (a b c : D s), add (add a b) c = add a (add b c)
  -- Left identity of `add`.
  zero_add : forall {s : ProperSig Gamma} (a : D s), add (zero s) a = a
  -- Right identity of `add`.
  add_zero : forall {s : ProperSig Gamma} (a : D s), add a (zero s) = a
  -- Commutativity of `add`.
  add_comm : forall {s : ProperSig Gamma} (a b : D s), add a b = add b a
  -- Idempotence of `add`.
  add_idem : forall {s : ProperSig Gamma} (a : D s), add a a = a
  -- Associativity of strictly compatible `scMul`.
  scMul_assoc : forall {s1 s2 s3 : ProperSig Gamma}
      (h12 : s1.2 = s2.1) (h23 : s2.2 = s3.1) (a : D s1) (b : D s2) (c : D s3),
    scMul (s1 := (s1.1, s2.2)) h23 (scMul h12 a b) c =
      scMul (s2 := (s2.1, s3.2)) h12 a (scMul h23 b c)
  -- Left unit `1_{s.1} * a = a`.
  one_scMul : forall {s : ProperSig Gamma} (a : D s), scMul rfl (one s.1) a = a
  -- Right unit `a * 1_{s.2} = a`.
  scMul_one : forall {s : ProperSig Gamma} (a : D s), scMul rfl a (one s.2) = a
  -- Left distributivity of `scMul` over `add`.
  left_distrib : forall {s1 s2 : ProperSig Gamma} (h : s1.2 = s2.1)
      (a : D s1) (b c : D s2),
    scMul h a (add b c) = add (scMul h a b) (scMul h a c)
  -- Right distributivity of `scMul` over `add`.
  right_distrib : forall {s1 s2 : ProperSig Gamma} (h : s1.2 = s2.1)
      (a b : D s1) (c : D s2),
    scMul h (add a b) c = add (scMul h a c) (scMul h b c)
  -- Left annihilation by `zero`.
  zero_scMul : forall {s1 s2 : ProperSig Gamma} (h : s1.2 = s2.1) (b : D s2),
    scMul h (zero s1) b = zero (s1.1, s2.2)
  -- Right annihilation by `zero`.
  scMul_zero : forall {s1 s2 : ProperSig Gamma} (h : s1.2 = s2.1) (a : D s1),
    scMul h a (zero s2) = zero (s1.1, s2.2)
  -- Conversion map `D s1 -> D s2` for `s1 <= s2`.
  ext : forall {s1 s2 : ProperSig Gamma}, ProperSig.le s1 s2 -> D s1 -> D s2
  -- Conversion along reflexivity is the identity.
  ext_refl : forall {s : ProperSig Gamma} (a : D s), ext (ProperSig.le_refl s) a = a
  -- Functoriality of conversion.
  ext_trans : forall {s1 s2 s3 : ProperSig Gamma}
      (h12 : ProperSig.le s1 s2) (h23 : ProperSig.le s2 s3) (a : D s1),
    ext h23 (ext h12 a) = ext (ProperSig.le_trans h12 h23) a
  -- Conversion preserves `zero`.
  ext_zero : forall {s1 s2 : ProperSig Gamma} (h : ProperSig.le s1 s2),
    ext h (zero s1) = zero s2
  -- Conversion distributes over `add`.
  ext_add : forall {s1 s2 : ProperSig Gamma} (h : ProperSig.le s1 s2) (a b : D s1),
    ext h (add a b) = add (ext h a) (ext h b)
  -- Conversion distributes over strictly compatible `scMul`.
  ext_scMul : forall {s1 s1' s2 s2' : ProperSig Gamma}
      (h1 : ProperSig.le s1 s1') (h2 : ProperSig.le s2 s2')
      (hsc : s1.2 = s2.1) (hsc' : s1'.2 = s2'.1) (a : D s1) (b : D s2),
    ext (ProperSig.le_scMul h1 h2 hsc hsc') (scMul hsc a b) = scMul hsc' (ext h1 a) (ext h2 b)
  -- Conversion maps `1_w` to `1_{w'}`.
  ext_one : forall {w w' : List Gamma} (h : ProperSig.le (w, w) (w', w')),
    ext h (one w) = one w'

/-- Carrier extension `D'` adjoined with singleton `D_top = Unit` (`Section 6`). -/
@[reducible]
def WeightStructure.toD {Gamma : Type} (W : WeightStructure Gamma) : StackSig Gamma -> Type
  | .proper w1 w2 => W.D (w1, w2)
  | .top => Unit

/-- `W.toD .top` is a subsingleton (`D_top = {*}`). -/
instance weightStruct_top_subsingleton {Gamma : Type} (W : WeightStructure Gamma) :
    Subsingleton (W.toD .top) :=
  Subsingleton.intro (fun _ _ => rfl)

/-- Addition lifted to `W.toD`. -/
def WeightStructure.toAdd {Gamma : Type} (W : WeightStructure Gamma) :
    {s : StackSig Gamma} -> W.toD s -> W.toD s -> W.toD s
  | .proper _ _, a, b => W.add a b
  | .top, _, _ => ()

/-- Zero lifted to `W.toD`. -/
def WeightStructure.toZero {Gamma : Type} (W : WeightStructure Gamma) :
    (s : StackSig Gamma) -> W.toD s
  | .proper w1 w2 => W.zero (w1, w2)
  | .top => ()

/-- Conversion lifted to `W.toD`. -/
def WeightStructure.toExt {Gamma : Type} (W : WeightStructure Gamma) :
    {s1 s2 : StackSig Gamma} -> sigLe s1 s2 -> W.toD s1 -> W.toD s2
  | .proper w1 w2, .proper u1 u2, h, a => W.ext (s1 := (w1, w2)) (s2 := (u1, u2)) h a
  | _, .top, _, _ => ()
  | .top, .proper _ _, h, _ => False.elim h

private def WeightStructure.toTensorAux {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) (w1 w1' w2 w2' : List Gamma)
    (a : W.D (w1, w1')) (b : W.D (w2, w2')) :
    (o1 : Option (List Gamma)) -> o1 = dropPrefix? w2 w1' ->
    (o2 : Option (List Gamma)) -> o2 = dropPrefix? w1' w2 ->
    W.toD (sigMul (.proper w1 w1') (.proper w2 w2'))
  | some r, h1, _, _ =>
    let hle : ProperSig.le (w2, w2') (w1', w2' ++ r) :=
      Exists.intro r (And.intro ((dropPrefix?_eq_some_iff w2 w1' r).mp h1.symm) rfl)
    have hmul : sigMul (.proper w1 w1') (.proper w2 w2') = .proper w1 (w2' ++ r) := by
      simp only [sigMul, <- h1]
    castD W.toD hmul.symm (W.scMul rfl a (W.ext hle b))
  | none, h1, some r, h2 =>
    let hle : ProperSig.le (w1, w1') (w1 ++ r, w2) :=
      Exists.intro r (And.intro rfl ((dropPrefix?_eq_some_iff w1' w2 r).mp h2.symm))
    have hmul : sigMul (.proper w1 w1') (.proper w2 w2') = .proper (w1 ++ r) w2' := by
      simp only [sigMul, <- h1, <- h2]
    castD W.toD hmul.symm (W.scMul rfl (W.ext hle a) b)
  | none, h1, none, h2 =>
    have hmul : sigMul (.proper w1 w1') (.proper w2 w2') = .top := by
      simp only [sigMul, <- h1, <- h2]
    castD W.toD hmul.symm ()

private theorem WeightStructure.ext_eq_castD {Gamma : Type} (W : WeightStructure Gamma)
    {s1 s2 : ProperSig Gamma} (heq : s1 = s2) (hle : ProperSig.le s1 s2) (a : W.D s1) :
    W.ext hle a = castD W.D heq a := by
  subst heq; exact W.ext_refl a

private theorem WeightStructure.castD_mk_toD {Gamma : Type} (W : WeightStructure Gamma)
    {w1 w2 u2 : List Gamma} (h : w2 = u2) (x : W.D (w1, w2)) :
    castD W.D (congrArg (Prod.mk w1) h) x =
      castD W.toD (congrArg (StackSig.proper w1) h) x := by
  cases h; rfl

private theorem WeightStructure.castD_pair_toD {Gamma : Type} (W : WeightStructure Gamma)
    {w1 w1' u1 u1' : List Gamma} (h1 : w1 = u1) (h2 : w1' = u1') (a : W.D (w1, w1')) :
    castD W.D (congr (congrArg Prod.mk h1) h2) a =
      castD W.toD (congr (congrArg StackSig.proper h1) h2) a := by
  cases h1; cases h2; rfl

private theorem WeightStructure.toAdd_castD {Gamma : Type} (W : WeightStructure Gamma)
    {s1 s2 : StackSig Gamma} (h : s1 = s2) (a b : W.toD s1) :
    castD W.toD h (W.toAdd a b) = W.toAdd (castD W.toD h a) (castD W.toD h b) := by
  cases h; rfl

private theorem WeightStructure.toZero_castD {Gamma : Type} (W : WeightStructure Gamma)
    {s1 s2 : StackSig Gamma} (h : s1 = s2) :
    castD W.toD h (W.toZero s1) = W.toZero s2 := by
  cases h; rfl

private theorem WeightStructure.scMul_castD_snd {Gamma : Type} (W : WeightStructure Gamma)
    {w1 w w2 u2 : List Gamma} (h : w2 = u2) (a : W.D (w1, w)) (b : W.D (w, w2)) :
    W.scMul rfl a (castD W.D (congrArg (Prod.mk w) h) b) =
      castD W.D (congrArg (Prod.mk w1) h) (W.scMul rfl a b) := by
  cases h; rfl

private theorem WeightStructure.toTensorAux_eq {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) (w1 w1' w2 w2' : List Gamma)
    (a : W.D (w1, w1')) (b : W.D (w2, w2'))
    {o1 o1' o2 o2' : Option (List Gamma)}
    (h1 : o1 = dropPrefix? w2 w1') (h1' : o1' = dropPrefix? w2 w1')
    (h2 : o2 = dropPrefix? w1' w2) (h2' : o2' = dropPrefix? w1' w2) :
    W.toTensorAux w1 w1' w2 w2' a b o1 h1 o2 h2 =
      W.toTensorAux w1 w1' w2 w2' a b o1' h1' o2' h2' := by
  have ho1 : o1 = o1' := h1.trans h1'.symm
  subst ho1
  have ho2 : o2 = o2' := h2.trans h2'.symm
  subst ho2
  rfl

/-- Multiplication `otimes_{s1, s2}` constructed from `W.scMul` and `W.ext` (`Section 6`). -/
def WeightStructure.toTensor {Gamma : Type} [DecidableEq Gamma] (W : WeightStructure Gamma) :
    {s1 s2 : StackSig Gamma} -> W.toD s1 -> W.toD s2 -> W.toD (sigMul s1 s2)
  | .top, _, _, _ => ()
  | .proper _ _, .top, _, _ => ()
  | .proper w1 w1', .proper w2 w2', a, b =>
    W.toTensorAux w1 w1' w2 w2' a b (dropPrefix? w2 w1') rfl (dropPrefix? w1' w2) rfl

private theorem WeightStructure.toTensorAux_some_nil {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {w1 w w2 : List Gamma}
    (h1 : some ([] : List Gamma) = dropPrefix? w w) (h2 : dropPrefix? w w = dropPrefix? w w)
    (a : W.D (w1, w)) (b : W.D (w, w2)) :
    W.toTensorAux w1 w w w2 a b (some []) h1 (dropPrefix? w w) h2 =
      castD W.toD (sigMul_proper_strict w1 w w2).symm (W.scMul rfl a b) := by
  dsimp only [WeightStructure.toTensorAux]
  have hnil := (List.append_nil w2).symm
  rw [W.ext_eq_castD (congrArg (Prod.mk w) hnil) _ b,
    W.scMul_castD_snd hnil, W.castD_mk_toD hnil, castD_trans]

/-- Transport commutes with `toTensor` on the left. -/
theorem WeightStructure.toTensor_castD_left {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s1' s2 : StackSig Gamma}
    (h : s1 = s1') (a : W.toD s1) (b : W.toD s2) :
    W.toTensor (castD W.toD h a) b =
      castD W.toD (congrArg (fun x => sigMul x s2) h) (W.toTensor a b) := by
  cases h; rfl

/-- Transport commutes with `toTensor` on the right. -/
theorem WeightStructure.toTensor_castD_right {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s2 s2' : StackSig Gamma}
    (h : s2 = s2') (a : W.toD s1) (b : W.toD s2) :
    W.toTensor a (castD W.toD h b) =
      castD W.toD (congrArg (sigMul s1) h) (W.toTensor a b) := by
  cases h; rfl

/-- Left-lift evaluation of `toTensor` (`s1 <= s1'` and `StrictCompat s1' s2`). -/
theorem WeightStructure.toTensor_strict_left {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s1' s2 : StackSig Gamma}
    (hle : sigLe s1 s1') (hsc : StrictCompat s1' s2)
    (a : W.toD s1) (b : W.toD s2) :
    castD W.toD (sigMul_eq_of_le_strict_left hle hsc) (W.toTensor a b) =
      W.toTensor (W.toExt hle a) b := by
  cases s1 with
  | top =>
    cases s1' with
    | top => cases hsc
    | proper _ _ => exact False.elim hle
  | proper w1 w1' =>
    cases s1' with
    | top => cases hsc
    | proper u1 u1' =>
      cases s2 with
      | top => cases hsc
      | proper w2 w2' =>
        cases hle with | intro r _hu_111 =>
        cases _hu_111 with | intro hu1 hu1' =>
        dsimp only [StrictCompat] at hsc
        subst hu1; subst hu1'; subst hsc
        cases hdp1 : dropPrefix? (w1' ++ r) w1' with
        | some s =>
          have hs := (dropPrefix?_eq_some_iff (w1' ++ r) w1' s).mp hdp1
          have hrs : r ++ s = [] := list_append_cancel_left w1' (r ++ s) []
            ((List.append_assoc w1' r s).symm.trans (hs.symm.trans (List.append_nil w1').symm))
          have _hx_112 := List.append_eq_nil_iff.mp hrs
          cases _hx_112 with | intro hr0 hs0 =>
          subst hr0; subst hs0
          have hw1 := (List.append_nil w1).symm
          have hw1' := (List.append_nil w1').symm
          dsimp only [WeightStructure.toExt]
          rw [W.ext_eq_castD (congr (congrArg Prod.mk hw1) hw1'),
            W.castD_pair_toD hw1 hw1', W.toTensor_castD_left]
        | none =>
          have hdp2 : dropPrefix? w1' (w1' ++ r) = some r := dropPrefix?_append_self w1' r
          have hnil : dropPrefix? (w1' ++ r) (w1' ++ r) = some [] := dropPrefix?_self (w1' ++ r)
          dsimp only [WeightStructure.toTensor, WeightStructure.toExt]
          rw [W.toTensorAux_eq w1 w1' (w1' ++ r) w2' a b rfl hdp1.symm rfl hdp2.symm]
          rw [W.toTensorAux_eq (w1 ++ r) (w1' ++ r) (w1' ++ r) w2' _ b rfl hnil.symm rfl rfl]
          rw [W.toTensorAux_some_nil hnil.symm rfl _ b]
          dsimp only [WeightStructure.toTensorAux]
          rw [castD_trans]

/-- Right-lift evaluation of `toTensor` (`s2 <= s2'` and `StrictCompat s1 s2'`). -/
theorem WeightStructure.toTensor_strict_right {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s2 s2' : StackSig Gamma}
    (hle : sigLe s2 s2') (hsc : StrictCompat s1 s2')
    (a : W.toD s1) (b : W.toD s2) :
    castD W.toD (sigMul_eq_of_le_strict_right hle hsc) (W.toTensor a b) =
      W.toTensor a (W.toExt hle b) := by
  cases s1 with
  | top => cases s2' with | top => cases hsc | proper _ _ => cases hsc
  | proper w1 w1' =>
    cases s2' with
    | top => cases hsc
    | proper u2 u2' =>
      cases s2 with
      | top => exact False.elim hle
      | proper w2 w2' =>
        cases hle with | intro r _hu_113 =>
        cases _hu_113 with | intro hu2 hu2' =>
        dsimp only [StrictCompat] at hsc
        subst hu2; subst hu2'; subst hsc
        have hdp1 : dropPrefix? w2 (w2 ++ r) = some r := dropPrefix?_append_self w2 r
        have hnil : dropPrefix? (w2 ++ r) (w2 ++ r) = some [] := dropPrefix?_self (w2 ++ r)
        dsimp only [WeightStructure.toTensor, WeightStructure.toExt]
        rw [W.toTensorAux_eq w1 (w2 ++ r) w2 w2' a b rfl hdp1.symm rfl rfl]
        rw [W.toTensorAux_eq w1 (w2 ++ r) (w2 ++ r) (w2' ++ r) a _ rfl hnil.symm rfl rfl]
        rw [W.toTensorAux_some_nil hnil.symm rfl a _]
        dsimp only [WeightStructure.toTensorAux]
        rw [castD_trans]

/-- Strictly compatible `toTensor` equals `W.scMul` modulo `sigMul_proper_strict`. -/
theorem WeightStructure.toTensor_strict_eq {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {w1 w w2 : List Gamma}
    (a : W.D (w1, w)) (b : W.D (w, w2)) :
    W.toTensor (s1 := .proper w1 w) (s2 := .proper w w2) a b =
      castD W.toD (sigMul_proper_strict w1 w w2).symm (W.scMul rfl a b) := by
  dsimp only [WeightStructure.toTensor]
  rw [W.toTensorAux_eq w1 w w w2 a b rfl (dropPrefix?_self w).symm rfl rfl]
  exact W.toTensorAux_some_nil (dropPrefix?_self w).symm rfl a b

/-- Congruence of `W.toExt` under index equalities. -/
theorem WeightStructure.toExt_congr {Gamma : Type} (W : WeightStructure Gamma)
    {s1 s1' s2 s2' : StackSig Gamma} (h1 : s1 = s1') (h2 : s2 = s2')
    (hle : sigLe s1 s2) (hle' : sigLe s1' s2') (a : W.toD s1) :
    castD W.toD h2 (W.toExt hle a) = W.toExt hle' (castD W.toD h1 a) := by
  cases h1; cases h2; rfl

/-- Associativity of `toTensor` on a strictly compatible triple `w1/w2`, `w2/w3`, `w3/w4`. -/
theorem WeightStructure.toTensor_assoc_strict {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {w1 w2 w3 w4 : List Gamma}
    (a : W.D (w1, w2)) (b : W.D (w2, w3)) (c : W.D (w3, w4)) :
    castD W.toD (sigMul_assoc (.proper w1 w2) (.proper w2 w3) (.proper w3 w4))
      (W.toTensor (W.toTensor (s1 := .proper w1 w2) (s2 := .proper w2 w3) a b)
        (s2 := .proper w3 w4) c) =
      W.toTensor (s1 := .proper w1 w2) a
        (W.toTensor (s1 := .proper w2 w3) (s2 := .proper w3 w4) b c) := by
  have h1 := W.toTensor_strict_eq a b
  have h2 := W.toTensor_strict_eq b c
  rw [h1, W.toTensor_castD_left,
    W.toTensor_strict_eq (W.scMul rfl a b) c,
    h2, W.toTensor_castD_right,
    W.toTensor_strict_eq a (W.scMul rfl b c)]
  simp only [castD_trans]
  rw [W.scMul_assoc rfl rfl a b c]

/-- Extension commutes with strictly compatible `toTensor`. -/
theorem WeightStructure.toExt_scMul {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {w1 w2 w3 u1 u2 u3 : List Gamma}
    (h1 : sigLe (.proper w1 w2) (.proper u1 u2))
    (h2 : sigLe (.proper w2 w3) (.proper u2 u3))
    (a : W.D (w1, w2)) (b : W.D (w2, w3)) :
    W.toExt (sigMul_le_sigMul h1 h2)
      (W.toTensor (s1 := .proper w1 w2) (s2 := .proper w2 w3) a b) =
      W.toTensor (s1 := .proper u1 u2) (s2 := .proper u2 u3)
        (W.toExt h1 a) (W.toExt h2 b) := by
  rw [W.toTensor_strict_eq a b, W.toTensor_strict_eq (W.toExt h1 a) (W.toExt h2 b)]
  have h1' : ProperSig.le (w1, w2) (u1, u2) := h1
  have h2' : ProperSig.le (w2, w3) (u2, u3) := h2
  have hle : sigLe (.proper w1 w3) (.proper u1 u3) :=
    ProperSig.le_scMul (s1 := (w1, w2)) (s1' := (u1, u2))
      (s2 := (w2, w3)) (s2' := (u2, u3)) h1' h2' rfl rfl
  have hc := W.toExt_congr (sigMul_proper_strict w1 w2 w3).symm
    (sigMul_proper_strict u1 u2 u3).symm hle (sigMul_le_sigMul h1 h2) (W.scMul rfl a b)
  rw [<- hc]
  dsimp only [WeightStructure.toExt]
  rw [W.ext_scMul h1' h2' rfl rfl a b]

/-- Transitivity of `W.toExt`. -/
theorem WeightStructure.toExt_trans {Gamma : Type} (W : WeightStructure Gamma)
    {s1 s2 s3 : StackSig Gamma} (h12 : sigLe s1 s2) (h23 : sigLe s2 s3) (a : W.toD s1) :
    W.toExt h23 (W.toExt h12 a) = W.toExt (sigLe_trans h12 h23) a := by
  cases s1 with
  | top =>
    cases s2 with
    | top => cases s3 <;> rfl
    | proper _ _ => exact False.elim h12
  | proper w1 w2 =>
    cases s3 with
    | top => rfl
    | proper u1 u2 =>
      cases s2 with
      | top => exact False.elim h23
      | proper v1 v2 => exact W.ext_trans (s1 := (w1, w2)) (s2 := (v1, v2)) (s3 := (u1, u2)) h12 h23 a

/-- Extending along an equality-induced `sigLe` reduces to `castD`. -/
theorem WeightStructure.toExt_eq_castD {Gamma : Type} (W : WeightStructure Gamma)
    {s1 s2 : StackSig Gamma} (heq : s1 = s2) (hle : sigLe s1 s2) (a : W.toD s1) :
    W.toExt hle a = castD W.toD heq a := by
  subst heq
  cases s1 with
  | top => rfl
  | proper w1 w2 => exact W.ext_refl (s := (w1, w2)) a

/-- **Lemma 6.4 (`lem:stackstructure2`, left half):** Left `toExt` commutes with `toTensor`. -/
theorem WeightStructure.toExt_mul_left {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s1' s2 : StackSig Gamma}
    (h1 : sigLe s1 s1') (a : W.toD s1) (b : W.toD s2) :
    W.toExt (sigMul_le_left h1) (W.toTensor a b) = W.toTensor (W.toExt h1 a) b := by
  by_cases htop : sigMul s1' s2 = .top
  . have hsub : Subsingleton (W.toD (sigMul s1' s2)) := by
      rw [htop]; exact weightStruct_top_subsingleton W
    exact Subsingleton.elim _ _
  . have hcmp' : Compat s1' s2 := (sigMul_ne_top_iff s1' s2).mp htop
    cases s1' with
    | top => cases hcmp'
    | proper u1 u1' =>
      cases s2 with
      | top => cases hcmp'
      | proper w2 w2' =>
        cases s1 with
        | top => cases (sigLe_top_iff (.proper u1 u1')).mp h1
        | proper w1 w1' =>
          cases h1 with | intro r _hu_114 =>
          cases _hu_114 with | intro hu1 hu1' =>
          subst hu1; subst hu1'
          have hr_le : sigLe (.proper w1 w1') (.proper (w1 ++ r) (w1' ++ r)) :=
            Exists.intro r (And.intro rfl rfl)
          rcases hcmp' with _hl_115 | _hr_116
          . cases _hl_115 with | intro d hd =>
            rcases list_prefix_dichotomy hd with _hl_117 | _hr_118
            . cases _hl_117 with | intro p _hu_119 =>
              cases _hu_119 with | intro hw2 hr =>
              subst hw2; subst hr
              let u1s : StackSig Gamma := .proper (w1 ++ p) (w1' ++ p)
              let v2 : StackSig Gamma := .proper (w1' ++ (p ++ d)) (w2' ++ d)
              have h1u : sigLe (.proper w1 w1') u1s := sigLe_proper_append w1 w1' p
              have hu1s : sigLe (.proper (w1 ++ p) (w1' ++ p))
                  (.proper (w1 ++ (p ++ d)) (w1' ++ (p ++ d))) := by
                change sigLe (.proper (w1 ++ p) (w1' ++ p))
                  (.proper (w1 ++ (p ++ d)) (w1' ++ (p ++ d)))
                rw [<- List.append_assoc w1 p d, <- List.append_assoc w1' p d]
                exact sigLe_proper_append (w1 ++ p) (w1' ++ p) d
              have h2v : sigLe (.proper (w1' ++ p) w2')
                  (.proper (w1' ++ (p ++ d)) (w2' ++ d)) := by
                change sigLe (.proper (w1' ++ p) w2')
                  (.proper (w1' ++ (p ++ d)) (w2' ++ d))
                rw [<- List.append_assoc w1' p d]
                exact sigLe_proper_append (w1' ++ p) w2' d
              have hr_le' : sigLe (.proper w1 w1')
                  (.proper (w1 ++ (p ++ d)) (w1' ++ (p ++ d))) :=
                sigLe_proper_append w1 w1' (p ++ d)
              have hsc1 : StrictCompat u1s (.proper (w1' ++ p) w2') := rfl
              have hsc2 : StrictCompat (.proper (w1 ++ (p ++ d)) (w1' ++ (p ++ d))) v2 := rfl
              have heq1 := sigMul_eq_of_le_strict_left h1u hsc1
              have heq2 := sigMul_eq_of_le_strict_right h2v hsc2
              have hL := (castD_eq_iff W.toD heq1).mp (W.toTensor_strict_left h1u hsc1 a b)
              have hR := W.toTensor_strict_right h2v hsc2 (W.toExt hr_le' a) b
              rw [hL]
              rw [<- W.toExt_congr heq1.symm heq2.symm (sigMul_le_sigMul hu1s h2v)
                (sigMul_le_left hr_le')]
              have hscM := W.toExt_scMul (w1 := w1 ++ p) (w2 := w1' ++ p) (w3 := w2')
                (u1 := w1 ++ (p ++ d)) (u2 := w1' ++ (p ++ d)) (u3 := w2' ++ d) hu1s h2v
                (W.toExt h1u a) b
              rw [W.toExt_trans h1u hu1s] at hscM
              rw [hscM, <- hR, castD_trans]
              rfl
            . cases _hr_118 with | intro p _hu_120 =>
              cases _hu_120 with | intro hw1' hd2 =>
              subst hw1'; subst hd2
              let v2 : StackSig Gamma := .proper (w2 ++ p) (w2' ++ p)
              let v2' : StackSig Gamma := .proper (w2 ++ p ++ r) (w2' ++ p ++ r)
              have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' p
              have hvv : sigLe v2 v2' := sigLe_proper_append (w2 ++ p) (w2' ++ p) r
              have hsc1 : StrictCompat (.proper w1 (w2 ++ p)) v2 := rfl
              have hsc2 : StrictCompat (.proper (w1 ++ r) (w2 ++ p ++ r)) v2' := rfl
              have heq1 := sigMul_eq_of_le_strict_right h2v hsc1
              have heq2 := sigMul_eq_of_le_strict_right (sigLe_trans h2v hvv) hsc2
              have hL := (castD_eq_iff W.toD heq1).mp (W.toTensor_strict_right h2v hsc1 a b)
              have hR := W.toTensor_strict_right (sigLe_trans h2v hvv) hsc2 (W.toExt hr_le a) b
              rw [hL]
              rw [<- W.toExt_congr heq1.symm heq2.symm (sigMul_le_sigMul hr_le hvv)
                (sigMul_le_left hr_le)]
              have hscM := W.toExt_scMul (w1 := w1) (w2 := w2 ++ p) (w3 := w2' ++ p)
                (u1 := w1 ++ r) (u2 := w2 ++ p ++ r) (u3 := w2' ++ p ++ r) hr_le hvv
                a (W.toExt h2v b)
              rw [W.toExt_trans h2v hvv] at hscM
              rw [hscM, <- hR, castD_trans]
              rfl
          . cases _hr_116 with | intro s hs =>
            let u : StackSig Gamma := .proper (w1 ++ (r ++ s)) (w1' ++ (r ++ s))
            have hsu : sigLe (.proper w1 w1') u := sigLe_proper_append w1 w1' (r ++ s)
            have hsu' : sigLe (.proper (w1 ++ r) (w1' ++ r)) u := by
              change sigLe (.proper (w1 ++ r) (w1' ++ r)) u
              dsimp only [u]; rw [<- List.append_assoc w1 r s, <- List.append_assoc w1' r s]
              exact sigLe_proper_append (w1 ++ r) (w1' ++ r) s
            have hsc : StrictCompat u (.proper w2 w2') := by
              dsimp only [StrictCompat, u]; rw [hs, List.append_assoc]
            have hL := W.toTensor_strict_left hsu hsc a b
            have hR := W.toTensor_strict_left hsu' hsc (W.toExt hr_le a) b
            have heq1 : sigMul (.proper w1 w1') (.proper w2 w2') =
                sigMul (.proper (w1 ++ r) (w1' ++ r)) (.proper w2 w2') :=
              (sigMul_eq_of_le_strict_left hsu hsc).trans
                (sigMul_eq_of_le_strict_left hsu' hsc).symm
            rw [W.toExt_eq_castD heq1]
            rw [W.toExt_trans hr_le hsu'] at hR
            rw [<- hL, castD_eq_iff, castD_trans] at hR
            exact hR.symm

/-- **Lemma 6.4 (`lem:stackstructure2`, right half):** Right `toExt` commutes with `toTensor`. -/
theorem WeightStructure.toExt_mul_right {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s2 s2' : StackSig Gamma}
    (h2 : sigLe s2 s2') (a : W.toD s1) (b : W.toD s2) :
    W.toExt (sigMul_le_right h2) (W.toTensor a b) = W.toTensor a (W.toExt h2 b) := by
  by_cases htop : sigMul s1 s2' = .top
  . have hsub : Subsingleton (W.toD (sigMul s1 s2')) := by
      rw [htop]; exact weightStruct_top_subsingleton W
    exact Subsingleton.elim _ _
  . have hcmp' : Compat s1 s2' := (sigMul_ne_top_iff s1 s2').mp htop
    cases s1 with
    | top => cases hcmp'
    | proper w1 w1' =>
      cases s2' with
      | top => cases hcmp'
      | proper u2 u2' =>
        cases s2 with
        | top => cases (sigLe_top_iff (.proper u2 u2')).mp h2
        | proper w2 w2' =>
          cases h2 with | intro r _hu_121 =>
          cases _hu_121 with | intro hu2 hu2' =>
          subst hu2; subst hu2'
          have hr_le : sigLe (.proper w2 w2') (.proper (w2 ++ r) (w2' ++ r)) :=
            Exists.intro r (And.intro rfl rfl)
          rcases hcmp' with _hl_122 | _hr_123
          . cases _hl_122 with | intro d hd =>
            let v2 : StackSig Gamma := .proper (w2 ++ (r ++ d)) (w2' ++ (r ++ d))
            have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' (r ++ d)
            have h2v' : sigLe (.proper (w2 ++ r) (w2' ++ r)) v2 := by
              change sigLe (.proper (w2 ++ r) (w2' ++ r)) v2
              dsimp only [v2]; rw [<- List.append_assoc w2 r d, <- List.append_assoc w2' r d]
              exact sigLe_proper_append (w2 ++ r) (w2' ++ r) d
            have hsc : StrictCompat (.proper w1 w1') v2 := by
              dsimp only [StrictCompat, v2]; rw [hd, List.append_assoc]
            have hL := W.toTensor_strict_right h2v hsc a b
            have hR := W.toTensor_strict_right h2v' hsc a (W.toExt hr_le b)
            have heq1 : sigMul (.proper w1 w1') (.proper w2 w2') =
                sigMul (.proper w1 w1') (.proper (w2 ++ r) (w2' ++ r)) :=
              (sigMul_eq_of_le_strict_right h2v hsc).trans
                (sigMul_eq_of_le_strict_right h2v' hsc).symm
            rw [W.toExt_eq_castD heq1]
            rw [W.toExt_trans hr_le h2v'] at hR
            rw [<- hL, castD_eq_iff, castD_trans] at hR
            exact hR.symm
          . cases _hr_123 with | intro s hs =>
            rcases list_prefix_dichotomy hs with _hl_124 | _hr_125
            . cases _hl_124 with | intro p _hu_126 =>
              cases _hu_126 with | intro hw1' hr =>
              subst hw1'; subst hr
              let v2 : StackSig Gamma := .proper (w2 ++ p) (w2' ++ p)
              let u1 : StackSig Gamma := .proper (w1 ++ s) (w2 ++ (p ++ s))
              have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' p
              have hvs : sigLe (.proper (w2 ++ p) (w2' ++ p))
                  (.proper (w2 ++ (p ++ s)) (w2' ++ (p ++ s))) := by
                change sigLe (.proper (w2 ++ p) (w2' ++ p))
                  (.proper (w2 ++ (p ++ s)) (w2' ++ (p ++ s)))
                rw [<- List.append_assoc w2 p s, <- List.append_assoc w2' p s]
                exact sigLe_proper_append (w2 ++ p) (w2' ++ p) s
              have h1u : sigLe (.proper w1 (w2 ++ p)) (.proper (w1 ++ s) (w2 ++ (p ++ s))) := by
                change sigLe (.proper w1 (w2 ++ p)) (.proper (w1 ++ s) (w2 ++ (p ++ s)))
                rw [<- List.append_assoc w2 p s]
                exact sigLe_proper_append w1 (w2 ++ p) s
              have hr_le' : sigLe (.proper w2 w2')
                  (.proper (w2 ++ (p ++ s)) (w2' ++ (p ++ s))) :=
                sigLe_proper_append w2 w2' (p ++ s)
              have hsc1 : StrictCompat (.proper w1 (w2 ++ p)) v2 := rfl
              have hsc2 : StrictCompat u1 (.proper (w2 ++ (p ++ s)) (w2' ++ (p ++ s))) := rfl
              have heq1 := sigMul_eq_of_le_strict_right h2v hsc1
              have heq2 := sigMul_eq_of_le_strict_left h1u hsc2
              have hL := (castD_eq_iff W.toD heq1).mp (W.toTensor_strict_right h2v hsc1 a b)
              have hR := W.toTensor_strict_left h1u hsc2 a (W.toExt hr_le' b)
              rw [hL]
              rw [<- W.toExt_congr heq1.symm heq2.symm (sigMul_le_sigMul h1u hvs)
                (sigMul_le_right hr_le')]
              have hscM := W.toExt_scMul (w1 := w1) (w2 := w2 ++ p) (w3 := w2' ++ p)
                (u1 := w1 ++ s) (u2 := w2 ++ (p ++ s)) (u3 := w2' ++ (p ++ s)) h1u hvs
                a (W.toExt h2v b)
              rw [W.toExt_trans h2v hvs] at hscM
              rw [hscM, <- hR, castD_trans]
              rfl
            . cases _hr_125 with | intro p _hu_127 =>
              cases _hu_127 with | intro hw2 hs2 =>
              subst hw2; subst hs2
              let u1 : StackSig Gamma := .proper (w1 ++ p) (w1' ++ p)
              let u1' : StackSig Gamma := .proper (w1 ++ p ++ r) (w1' ++ p ++ r)
              have h1u : sigLe (.proper w1 w1') u1 := sigLe_proper_append w1 w1' p
              have huu : sigLe u1 u1' := sigLe_proper_append (w1 ++ p) (w1' ++ p) r
              have hsc1 : StrictCompat u1 (.proper (w1' ++ p) w2') := rfl
              have hsc2 : StrictCompat u1' (.proper (w1' ++ p ++ r) (w2' ++ r)) := rfl
              have heq1 := sigMul_eq_of_le_strict_left h1u hsc1
              have heq2 := sigMul_eq_of_le_strict_left (sigLe_trans h1u huu) hsc2
              have hL := (castD_eq_iff W.toD heq1).mp (W.toTensor_strict_left h1u hsc1 a b)
              have hR := W.toTensor_strict_left (sigLe_trans h1u huu) hsc2 a (W.toExt hr_le b)
              rw [hL]
              rw [<- W.toExt_congr heq1.symm heq2.symm (sigMul_le_sigMul huu hr_le)
                (sigMul_le_right hr_le)]
              have hscM := W.toExt_scMul (w1 := w1 ++ p) (w2 := w1' ++ p) (w3 := w2')
                (u1 := w1 ++ p ++ r) (u2 := w1' ++ p ++ r) (u3 := w2' ++ r) huu hr_le
                (W.toExt h1u a) b
              rw [W.toExt_trans h1u huu] at hscM
              rw [hscM, <- hR, castD_trans]
              rfl

/-- **Lemma 6.4 (`lem:stackstructure2`):** General functoriality of `toExt` with `toTensor`. -/
theorem WeightStructure.toExt_mul {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s1' s2 s2' : StackSig Gamma}
    (h1 : sigLe s1 s1') (h2 : sigLe s2 s2') (a : W.toD s1) (b : W.toD s2) :
    W.toExt (sigMul_le_sigMul h1 h2) (W.toTensor a b) =
      W.toTensor (W.toExt h1 a) (W.toExt h2 b) := by
  have h12 : sigLe (sigMul s1 s2) (sigMul s1' s2) := sigMul_le_left h1
  have h23 : sigLe (sigMul s1' s2) (sigMul s1' s2') := sigMul_le_right h2
  calc W.toExt (sigMul_le_sigMul h1 h2) (W.toTensor a b)
      = W.toExt h23 (W.toExt h12 (W.toTensor a b)) := (W.toExt_trans h12 h23 _).symm
    _ = W.toExt h23 (W.toTensor (W.toExt h1 a) b) := by rw [W.toExt_mul_left h1 a b]
    _ = W.toTensor (W.toExt h1 a) (W.toExt h2 b) := W.toExt_mul_right h2 _ b

private theorem WeightStructure.toTensor_assoc_lift {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s2 s3 u1 u2 u3 : StackSig Gamma}
    (h1 : sigLe s1 u1) (h2 : sigLe s2 u2) (h3 : sigLe s3 u3)
    {w1 w2 w3 w4 : List Gamma}
    (hu1 : u1 = .proper w1 w2) (hu2 : u2 = .proper w2 w3) (hu3 : u3 = .proper w3 w4)
    (heqL : sigMul (sigMul s1 s2) s3 = sigMul (sigMul u1 u2) u3)
    (a : W.toD s1) (b : W.toD s2) (c : W.toD s3) :
    castD W.toD (sigMul_assoc s1 s2 s3) (W.toTensor (W.toTensor a b) c) =
      W.toTensor a (W.toTensor b c) := by
  subst hu1; subst hu2; subst hu3
  have heqR : sigMul s1 (sigMul s2 s3) =
      sigMul (.proper w1 w2) (sigMul (.proper w2 w3) (.proper w3 w4)) :=
    (sigMul_assoc s1 s2 s3).symm.trans (heqL.trans (sigMul_assoc _ _ _))
  have hL : castD W.toD heqL (W.toTensor (W.toTensor a b) c) =
      W.toTensor (W.toTensor (W.toExt h1 a) (W.toExt h2 b)) (W.toExt h3 c) := by
    rw [<- W.toExt_eq_castD heqL (sigMul_le_sigMul (sigMul_le_sigMul h1 h2) h3)]
    rw [W.toExt_mul (sigMul_le_sigMul h1 h2) h3, W.toExt_mul h1 h2]
  have hR : castD W.toD heqR (W.toTensor a (W.toTensor b c)) =
      W.toTensor (W.toExt h1 a) (W.toTensor (W.toExt h2 b) (W.toExt h3 c)) := by
    rw [<- W.toExt_eq_castD heqR (sigMul_le_sigMul h1 (sigMul_le_sigMul h2 h3))]
    rw [W.toExt_mul h1 (sigMul_le_sigMul h2 h3), W.toExt_mul h2 h3]
  have hass := W.toTensor_assoc_strict (W.toExt h1 a) (W.toExt h2 b) (W.toExt h3 c)
  rw [<- hL, <- hR, castD_trans] at hass
  have hret := (castD_eq_iff W.toD heqR).mp hass.symm
  rw [castD_trans] at hret
  exact hret.symm

/-- **Lemma 6.3 (`lem:stackstucture1`):** Associativity of `WeightStructure.toTensor`
across all five cases of Lemma A.2. -/
theorem WeightStructure.toTensor_assoc {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) {s1 s2 s3 : StackSig Gamma}
    (a : W.toD s1) (b : W.toD s2) (c : W.toD s3) :
    castD W.toD (sigMul_assoc s1 s2 s3) (W.toTensor (W.toTensor a b) c) =
      W.toTensor a (W.toTensor b c) := by
  by_cases htop : sigMul (sigMul s1 s2) s3 = .top
  . have htopR : sigMul s1 (sigMul s2 s3) = .top := (sigMul_assoc s1 s2 s3).symm.trans htop
    have hsub : Subsingleton (W.toD (sigMul s1 (sigMul s2 s3))) := by
      rw [htopR]; exact weightStruct_top_subsingleton W
    exact Subsingleton.elim _ _
  . rcases sigMul_assoc_cases htop with _hc1 | _hc2 | _hc3 | _hc4 | _hc5
    . cases _hc1 with | intro s1' _hu_128 =>
      cases _hu_128 with | intro s3' _hu_129 =>
      cases _hu_129 with | intro h1 _hu_130 =>
      cases _hu_130 with | intro h3 _hu_131 =>
      cases _hu_131 with | intro hsc12 hsc23 =>
      cases s1' with | top => cases hsc12 | proper u1 u1' =>
      cases s2 with | top => cases hsc12 | proper w2 w2' =>
      cases s3' with | top => cases hsc23 | proper u3 u3' =>
      have hu12 : u1' = w2 := hsc12
      have hu23 : w2' = u3 := hsc23
      have heq12 := sigMul_eq_of_le_strict_left h1 hsc12
      have heqL : sigMul (sigMul s1 (.proper w2 w2')) s3 =
          sigMul (sigMul (.proper u1 u1') (.proper w2 w2')) (.proper u3 u3') := by
        rw [heq12, <- hu12, sigMul_proper_strict]
        exact sigMul_eq_of_le_strict_right h3
          (show StrictCompat (.proper u1 w2') (.proper u3 u3') from hu23)
      exact W.toTensor_assoc_lift h1 (sigLe_refl _) h3 rfl
        (congrArg (fun x => StackSig.proper x w2') hu12.symm)
        (congrArg (fun x => StackSig.proper x u3') hu23.symm) heqL a b c
    . cases _hc2 with | intro s1' _hu_132 =>
      cases _hu_132 with | intro s2' _hu_133 =>
      cases _hu_133 with | intro h1 _hu_134 =>
      cases _hu_134 with | intro h2 _hu_135 =>
      cases _hu_135 with | intro hsc12 hsc23 =>
      cases s1' with | top => cases hsc12 | proper u1 u1' =>
      cases s2 with | top => cases hsc12 | proper w2 w2' =>
      cases s2' with | top => cases hsc23 | proper v2 v2' =>
      cases s3 with | top => cases hsc23 | proper w3 w3' =>
      have hu12 : u1' = w2 := hsc12
      have hu23 : v2' = w3 := hsc23
      cases h2 with | intro r _hu_136 =>
      cases _hu_136 with | intro hv2 hv2' =>
      let u1s : StackSig Gamma := .proper (u1 ++ r) (u1' ++ r)
      have hu1' : sigLe (.proper u1 u1') u1s := sigLe_proper_append u1 u1' r
      have h2' : sigLe (.proper w2 w2') (.proper v2 v2') := Exists.intro r (And.intro hv2 hv2')
      have heq12 := sigMul_eq_of_le_strict_left h1 hsc12
      have heqL : sigMul (sigMul s1 (.proper w2 w2')) (.proper w3 w3') =
          sigMul (sigMul u1s (.proper v2 v2')) (.proper w3 w3') := by
        rw [heq12, <- hu12, sigMul_proper_strict]
        have heqR : u1s = .proper (u1 ++ r) v2 := by
          dsimp only [u1s]; rw [hu12, hv2]
        rw [heqR, sigMul_proper_strict, <- hu23, sigMul_proper_strict, hv2', sigMul_proper_right rfl]
      exact W.toTensor_assoc_lift (sigLe_trans h1 hu1') h2' (sigLe_refl _) rfl
        (congrArg (fun x => StackSig.proper x v2') (hv2.trans (congrArg (fun y => y ++ r) hu12.symm)))
        (congrArg (fun x => StackSig.proper x w3') hu23.symm) heqL a b c
    . cases _hc3 with | intro s3' _hu_137 =>
      cases _hu_137 with | intro s2' _hu_138 =>
      cases _hu_138 with | intro h3 _hu_139 =>
      cases _hu_139 with | intro h2 _hu_140 =>
      cases _hu_140 with | intro hsc23 hsc12 =>
      cases s1 with | top => cases hsc12 | proper w1 w1' =>
      cases s2 with | top => cases hsc23 | proper w2 w2' =>
      cases s2' with | top => cases hsc12 | proper v2 v2' =>
      cases s3' with | top => cases hsc23 | proper u3 u3' =>
      have hu12 : w1' = v2 := hsc12
      have hu23 : w2' = u3 := hsc23
      cases h2 with | intro r _hu_141 =>
      cases _hu_141 with | intro hv2 hv2' =>
      let u3s : StackSig Gamma := .proper (u3 ++ r) (u3' ++ r)
      have hu3' : sigLe (.proper u3 u3') u3s := sigLe_proper_append u3 u3' r
      have h2' : sigLe (.proper w2 w2') (.proper v2 v2') := Exists.intro r (And.intro hv2 hv2')
      have heq12 := sigMul_eq_of_le_strict_right h2' hsc12
      have heqL : sigMul (sigMul (.proper w1 w1') (.proper w2 w2')) s3 =
          sigMul (sigMul (.proper w1 w1') (.proper v2 v2')) u3s := by
        rw [heq12, <- hu12, sigMul_proper_strict]
        exact sigMul_eq_of_le_strict_right (sigLe_trans h3 hu3')
          (show StrictCompat (.proper w1 v2') u3s from by
            dsimp only [StrictCompat, u3s]; rw [hv2', hu23])
      exact W.toTensor_assoc_lift (sigLe_refl _) h2' (sigLe_trans h3 hu3') rfl
        (congrArg (fun x => StackSig.proper x v2') hu12.symm)
        (congrArg (fun x => StackSig.proper x (u3' ++ r))
          ((congrArg (fun y => y ++ r) hu23.symm).trans hv2'.symm))
        heqL a b c
    . cases _hc4 with | intro s2' _hu_142 =>
      cases _hu_142 with | intro s2'' _hu_143 =>
      cases _hu_143 with | intro h2 _hu_144 =>
      cases _hu_144 with | intro h2' _hu_145 =>
      cases _hu_145 with | intro hsc12 hsc23 =>
      cases s1 with | top => cases hsc12 | proper w1 w1' =>
      cases s2' with | top => cases hsc12 | proper u2 u2' =>
      cases s2'' with | top => cases hsc23 | proper v2 v2' =>
      cases s3 with | top => cases hsc23 | proper w3 w3' =>
      have hu12 : w1' = u2 := hsc12
      have hu23 : v2' = w3 := hsc23
      cases h2' with | intro r _hu_146 =>
      cases _hu_146 with | intro hv2 hv2' =>
      let u1s : StackSig Gamma := .proper (w1 ++ r) (w1' ++ r)
      have hu1 : sigLe (.proper w1 w1') u1s := sigLe_proper_append w1 w1' r
      have h2'' : sigLe (.proper u2 u2') (.proper v2 v2') := Exists.intro r (And.intro hv2 hv2')
      have heqL : sigMul (sigMul (.proper w1 w1') s2) (.proper w3 w3') =
          sigMul (sigMul u1s (.proper v2 v2')) (.proper w3 w3') := by
        rw [sigMul_eq_of_le_strict_right h2 hsc12, <- hu12, sigMul_proper_strict]
        have heqR : u1s = .proper (w1 ++ r) v2 := by
          dsimp only [u1s]; rw [hu12, hv2]
        rw [heqR, sigMul_proper_strict, <- hu23, sigMul_proper_strict, hv2', sigMul_proper_right rfl]
      exact W.toTensor_assoc_lift hu1 (sigLe_trans h2 h2'') (sigLe_refl _) rfl
        (congrArg (fun x => StackSig.proper x v2') (hv2.trans (congrArg (fun y => y ++ r) hu12.symm)))
        (congrArg (fun x => StackSig.proper x w3') hu23.symm) heqL a b c
    . cases _hc5 with | intro s2' _hu_147 =>
      cases _hu_147 with | intro s2'' _hu_148 =>
      cases _hu_148 with | intro h2 _hu_149 =>
      cases _hu_149 with | intro h2' _hu_150 =>
      cases _hu_150 with | intro hsc12 hsc23 =>
      cases s1 with | top => cases hsc12 | proper w1 w1' =>
      cases s2' with | top => cases hsc23 | proper u2 u2' =>
      cases s2'' with | top => cases hsc12 | proper v2 v2' =>
      cases s3 with | top => cases hsc23 | proper w3 w3' =>
      have hu12 : w1' = v2 := hsc12
      have hu23 : u2' = w3 := hsc23
      cases h2' with | intro r _hu_151 =>
      cases _hu_151 with | intro hv2 hv2' =>
      let u3s : StackSig Gamma := .proper (w3 ++ r) (w3' ++ r)
      have hu3 : sigLe (.proper w3 w3') u3s := sigLe_proper_append w3 w3' r
      have h2'' : sigLe (.proper u2 u2') (.proper v2 v2') := Exists.intro r (And.intro hv2 hv2')
      have heq12 := sigMul_eq_of_le_strict_right (sigLe_trans h2 h2'') hsc12
      have heqL : sigMul (sigMul (.proper w1 w1') s2) (.proper w3 w3') =
          sigMul (sigMul (.proper w1 w1') (.proper v2 v2')) u3s := by
        rw [heq12, <- hu12, sigMul_proper_strict]
        exact sigMul_eq_of_le_strict_right hu3
          (show StrictCompat (.proper w1 v2') u3s from by
            dsimp only [StrictCompat, u3s]; rw [hv2', hu23])
      exact W.toTensor_assoc_lift (sigLe_refl _) (sigLe_trans h2 h2'') hu3 rfl
        (congrArg (fun x => StackSig.proper x v2') hu12.symm)
        (congrArg (fun x => StackSig.proper x (w3' ++ r))
          ((congrArg (fun y => y ++ r) hu23.symm).trans hv2'.symm))
        heqL a b c

/-- **Theorem 6.2 (`thm:weightstruct`):** Any `WeightStructure Gamma` induces a
`ConvIndexedSemiring (StackSig Gamma)` satisfying `Subsingleton (D .top)`. -/
def WeightStructure.toConvIndexedSemiring {Gamma : Type} [DecidableEq Gamma]
    (W : WeightStructure Gamma) : ConvIndexedSemiring (StackSig Gamma) where
  D := W.toD
  add := W.toAdd
  zero := W.toZero
  mul := W.toTensor
  one := W.one []
  add_assoc {s} a b c := by
    cases s with | top => rfl | proper _ _ => exact W.add_assoc a b c
  zero_add {s} a := by
    cases s with | top => rfl | proper _ _ => exact W.zero_add a
  add_zero {s} a := by
    cases s with | top => rfl | proper _ _ => exact W.add_zero a
  add_comm {s} a b := by
    cases s with | top => rfl | proper _ _ => exact W.add_comm a b
  add_idem {s} a := by
    cases s with | top => rfl | proper _ _ => exact W.add_idem a
  mul_assoc := W.toTensor_assoc
  one_mul {s} a := by
    cases s with
    | top => rfl
    | proper w1 w2 =>
      let h1 : sigLe (.proper [] []) (.proper w1 w1) := Exists.intro w1 (And.intro rfl rfl)
      have hsc : StrictCompat (.proper w1 w1) (.proper w1 w2) := rfl
      have ht := W.toTensor_strict_left h1 hsc (W.one []) a
      have hex1 : W.toExt h1 (W.one []) = W.one w1 := W.ext_one h1
      rw [hex1, W.toTensor_strict_eq (W.one w1) a, W.one_scMul] at ht
      have ht2 := (castD_eq_iff W.toD (sigMul_proper_strict w1 w1 w2).symm).mp ht.symm
      rw [castD_trans] at ht2
      exact ht2.symm
  mul_one {s} a := by
    cases s with
    | top => rfl
    | proper w1 w2 =>
      let h2 : sigLe (.proper [] []) (.proper w2 w2) := Exists.intro w2 (And.intro rfl rfl)
      have hsc : StrictCompat (.proper w1 w2) (.proper w2 w2) := rfl
      have ht := W.toTensor_strict_right h2 hsc a (W.one [])
      have hex2 : W.toExt h2 (W.one []) = W.one w2 := W.ext_one h2
      rw [hex2, W.toTensor_strict_eq a (W.one w2), W.scMul_one] at ht
      have ht2 := (castD_eq_iff W.toD (sigMul_proper_strict w1 w2 w2).symm).mp ht.symm
      rw [castD_trans] at ht2
      exact ht2.symm
  left_distrib {s1 s2} a b c := by
    by_cases htop : sigMul s1 s2 = .top
    . have hsub : Subsingleton (W.toD (sigMul s1 s2)) := by
        rw [htop]; exact weightStruct_top_subsingleton W
      exact Subsingleton.elim _ _
    . have hcmp := (sigMul_ne_top_iff s1 s2).mp htop
      cases s1 with | top => cases hcmp | proper w1 w1' =>
      cases s2 with | top => cases hcmp | proper w2 w2' =>
      rcases hcmp with _hl_152 | _hr_153
      . cases _hl_152 with | intro d hd =>
        subst hd
        let v2 : StackSig Gamma := .proper (w2 ++ d) (w2' ++ d)
        have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' d
        have hsc : StrictCompat (.proper w1 (w2 ++ d)) v2 := rfl
        have heq := sigMul_eq_of_le_strict_right h2v hsc
        refine castD_inj W.toD heq ?_
        rw [W.toAdd_castD heq, W.toTensor_strict_right h2v hsc a (W.toAdd b c),
          show W.toAdd (s := .proper w2 w2') b c = W.add b c from rfl,
          W.toTensor_strict_eq a (W.toExt h2v (W.add b c)),
          show W.toExt h2v (W.add b c) = W.add (W.toExt h2v b) (W.toExt h2v c) from
            W.ext_add (s1 := (w2, w2')) (s2 := (w2 ++ d, w2' ++ d)) h2v b c,
          W.left_distrib rfl a (W.toExt h2v b) (W.toExt h2v c),
          W.toTensor_strict_right h2v hsc a b, W.toTensor_strict_right h2v hsc a c,
          W.toTensor_strict_eq a (W.toExt h2v b), W.toTensor_strict_eq a (W.toExt h2v c),
          show W.add (W.scMul rfl a (W.toExt h2v b)) (W.scMul rfl a (W.toExt h2v c)) =
            W.toAdd (s := .proper w1 (w2' ++ d)) _ _ from rfl,
          W.toAdd_castD]
      . cases _hr_153 with | intro s hs =>
        subst hs
        let u1 : StackSig Gamma := .proper (w1 ++ s) (w1' ++ s)
        have h1u : sigLe (.proper w1 w1') u1 := sigLe_proper_append w1 w1' s
        have hsc : StrictCompat u1 (.proper (w1' ++ s) w2') := rfl
        have heq := sigMul_eq_of_le_strict_left h1u hsc
        refine castD_inj W.toD heq ?_
        rw [W.toAdd_castD heq, W.toTensor_strict_left h1u hsc a (W.toAdd b c),
          show W.toAdd (s := .proper (w1' ++ s) w2') b c = W.add b c from rfl,
          W.toTensor_strict_eq (W.toExt h1u a) (W.add b c),
          W.left_distrib rfl (W.toExt h1u a) b c,
          W.toTensor_strict_left h1u hsc a b, W.toTensor_strict_left h1u hsc a c,
          W.toTensor_strict_eq (W.toExt h1u a) b, W.toTensor_strict_eq (W.toExt h1u a) c,
          show W.add (W.scMul rfl (W.toExt h1u a) b) (W.scMul rfl (W.toExt h1u a) c) =
            W.toAdd (s := .proper (w1 ++ s) w2') _ _ from rfl,
          W.toAdd_castD]
  right_distrib {s1 s2} a b c := by
    by_cases htop : sigMul s1 s2 = .top
    . have hsub : Subsingleton (W.toD (sigMul s1 s2)) := by
        rw [htop]; exact weightStruct_top_subsingleton W
      exact Subsingleton.elim _ _
    . have hcmp := (sigMul_ne_top_iff s1 s2).mp htop
      cases s1 with | top => cases hcmp | proper w1 w1' =>
      cases s2 with | top => cases hcmp | proper w2 w2' =>
      rcases hcmp with _hl_154 | _hr_155
      . cases _hl_154 with | intro d hd =>
        subst hd
        let v2 : StackSig Gamma := .proper (w2 ++ d) (w2' ++ d)
        have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' d
        have hsc : StrictCompat (.proper w1 (w2 ++ d)) v2 := rfl
        have heq := sigMul_eq_of_le_strict_right h2v hsc
        refine castD_inj W.toD heq ?_
        rw [W.toAdd_castD heq, W.toTensor_strict_right h2v hsc (W.toAdd a b) c,
          W.toTensor_strict_eq (W.toAdd a b) (W.toExt h2v c),
          show W.toAdd (s := .proper w1 (w2 ++ d)) a b = W.add a b from rfl,
          W.right_distrib rfl a b (W.toExt h2v c),
          W.toTensor_strict_right h2v hsc a c, W.toTensor_strict_right h2v hsc b c,
          W.toTensor_strict_eq a (W.toExt h2v c), W.toTensor_strict_eq b (W.toExt h2v c),
          show W.add (W.scMul rfl a (W.toExt h2v c)) (W.scMul rfl b (W.toExt h2v c)) =
            W.toAdd (s := .proper w1 (w2' ++ d)) _ _ from rfl,
          W.toAdd_castD]
      . cases _hr_155 with | intro s hs =>
        subst hs
        let u1 : StackSig Gamma := .proper (w1 ++ s) (w1' ++ s)
        have h1u : sigLe (.proper w1 w1') u1 := sigLe_proper_append w1 w1' s
        have hsc : StrictCompat u1 (.proper (w1' ++ s) w2') := rfl
        have heq := sigMul_eq_of_le_strict_left h1u hsc
        refine castD_inj W.toD heq ?_
        rw [W.toAdd_castD heq, W.toTensor_strict_left h1u hsc (W.toAdd a b) c,
          show W.toAdd (s := .proper w1 w1') a b = W.add a b from rfl,
          show W.toExt h1u (W.add a b) = W.add (W.toExt h1u a) (W.toExt h1u b) from
            W.ext_add (s1 := (w1, w1')) (s2 := (w1 ++ s, w1' ++ s)) h1u a b,
          W.toTensor_strict_eq (W.add (W.toExt h1u a) (W.toExt h1u b)) c,
          W.right_distrib rfl (W.toExt h1u a) (W.toExt h1u b) c,
          W.toTensor_strict_left h1u hsc a c, W.toTensor_strict_left h1u hsc b c,
          W.toTensor_strict_eq (W.toExt h1u a) c, W.toTensor_strict_eq (W.toExt h1u b) c,
          show W.add (W.scMul rfl (W.toExt h1u a) c) (W.scMul rfl (W.toExt h1u b) c) =
            W.toAdd (s := .proper (w1 ++ s) w2') _ _ from rfl,
          W.toAdd_castD]
  zero_mul {s1 s2} b := by
    by_cases htop : sigMul s1 s2 = .top
    . have hsub : Subsingleton (W.toD (sigMul s1 s2)) := by
        rw [htop]; exact weightStruct_top_subsingleton W
      exact Subsingleton.elim _ _
    . have hcmp := (sigMul_ne_top_iff s1 s2).mp htop
      cases s1 with | top => cases hcmp | proper w1 w1' =>
      cases s2 with | top => cases hcmp | proper w2 w2' =>
      rcases hcmp with _hl_156 | _hr_157
      . cases _hl_156 with | intro d hd =>
        subst hd
        let v2 : StackSig Gamma := .proper (w2 ++ d) (w2' ++ d)
        have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' d
        have hsc : StrictCompat (.proper w1 (w2 ++ d)) v2 := rfl
        have heq := sigMul_eq_of_le_strict_right h2v hsc
        dsimp only [MonoidStr.mul]
        refine castD_inj W.toD heq ?_
        rw [W.toZero_castD heq, W.toTensor_strict_right h2v hsc (W.toZero _) b,
          show W.toZero (.proper w1 (w2 ++ d)) = W.zero (w1, w2 ++ d) from rfl,
          W.toTensor_strict_eq (W.zero (w1, w2 ++ d)) (W.toExt h2v b),
          W.zero_scMul]
        dsimp only
        rw [show W.zero (w1, w2' ++ d) = W.toZero (.proper w1 (w2' ++ d)) from rfl, W.toZero_castD]
      . cases _hr_157 with | intro s hs =>
        subst hs
        let u1 : StackSig Gamma := .proper (w1 ++ s) (w1' ++ s)
        have h1u : sigLe (.proper w1 w1') u1 := sigLe_proper_append w1 w1' s
        have hsc : StrictCompat u1 (.proper (w1' ++ s) w2') := rfl
        have heq := sigMul_eq_of_le_strict_left h1u hsc
        dsimp only [MonoidStr.mul]
        refine castD_inj W.toD heq ?_
        rw [W.toZero_castD heq, W.toTensor_strict_left h1u hsc (W.toZero _) b,
          show W.toExt h1u (W.toZero (.proper w1 w1')) = W.zero (w1 ++ s, w1' ++ s) from
            W.ext_zero (s1 := (w1, w1')) (s2 := (w1 ++ s, w1' ++ s)) h1u,
          W.toTensor_strict_eq (W.zero (w1 ++ s, w1' ++ s)) b,
          W.zero_scMul]
        dsimp only
        rw [show W.zero (w1 ++ s, w2') = W.toZero (.proper (w1 ++ s) w2') from rfl, W.toZero_castD]
  mul_zero {s1 s2} a := by
    by_cases htop : sigMul s1 s2 = .top
    . have hsub : Subsingleton (W.toD (sigMul s1 s2)) := by
        rw [htop]; exact weightStruct_top_subsingleton W
      exact Subsingleton.elim _ _
    . have hcmp := (sigMul_ne_top_iff s1 s2).mp htop
      cases s1 with | top => cases hcmp | proper w1 w1' =>
      cases s2 with | top => cases hcmp | proper w2 w2' =>
      rcases hcmp with _hl_158 | _hr_159
      . cases _hl_158 with | intro d hd =>
        subst hd
        let v2 : StackSig Gamma := .proper (w2 ++ d) (w2' ++ d)
        have h2v : sigLe (.proper w2 w2') v2 := sigLe_proper_append w2 w2' d
        have hsc : StrictCompat (.proper w1 (w2 ++ d)) v2 := rfl
        have heq := sigMul_eq_of_le_strict_right h2v hsc
        dsimp only [MonoidStr.mul]
        refine castD_inj W.toD heq ?_
        rw [W.toZero_castD heq, W.toTensor_strict_right h2v hsc a (W.toZero _),
          show W.toExt h2v (W.toZero (.proper w2 w2')) = W.zero (w2 ++ d, w2' ++ d) from
            W.ext_zero (s1 := (w2, w2')) (s2 := (w2 ++ d, w2' ++ d)) h2v,
          W.toTensor_strict_eq a (W.zero (w2 ++ d, w2' ++ d)),
          W.scMul_zero]
        dsimp only
        rw [show W.zero (w1, w2' ++ d) = W.toZero (.proper w1 (w2' ++ d)) from rfl, W.toZero_castD]
      . cases _hr_159 with | intro s hs =>
        subst hs
        let u1 : StackSig Gamma := .proper (w1 ++ s) (w1' ++ s)
        have h1u : sigLe (.proper w1 w1') u1 := sigLe_proper_append w1 w1' s
        have hsc : StrictCompat u1 (.proper (w1' ++ s) w2') := rfl
        have heq := sigMul_eq_of_le_strict_left h1u hsc
        dsimp only [MonoidStr.mul]
        refine castD_inj W.toD heq ?_
        rw [W.toZero_castD heq, W.toTensor_strict_left h1u hsc a (W.toZero _),
          show W.toZero (.proper (w1' ++ s) w2') = W.zero (w1' ++ s, w2') from rfl,
          W.toTensor_strict_eq (W.toExt h1u a) (W.zero (w1' ++ s, w2')),
          W.scMul_zero]
        dsimp only
        rw [show W.zero (w1 ++ s, w2') = W.toZero (.proper (w1 ++ s) w2') from rfl, W.toZero_castD]
  ext := W.toExt
  ext_refl {s} a := by
    cases s with | top => rfl | proper _ _ => exact W.ext_refl a
  ext_trans {s1 s2 s3} h12 h23 a := W.toExt_trans h12 h23 a
  ext_zero {s1 s2} h := by
    cases s1 with
    | top => cases s2 with | top => rfl | proper _ _ => exact False.elim h
    | proper w1 w1' =>
      cases s2 with | top => rfl | proper u1 u1' =>
        exact W.ext_zero (s1 := (w1, w1')) (s2 := (u1, u1')) h
  ext_add {s1 s2} h a b := by
    cases s1 with
    | top => cases s2 with | top => rfl | proper _ _ => exact False.elim h
    | proper w1 w1' =>
      cases s2 with | top => rfl | proper u1 u1' =>
        exact W.ext_add (s1 := (w1, w1')) (s2 := (u1, u1')) h a b
  ext_mul := W.toExt_mul

private def heightInv {Gamma : Type} (s : ProperSig Gamma) : Option Nat -> Prop
  | none => True
  | some k => s.1.length <= k /\ s.2.length <= k

/-- Height domain `{ k in Nat_bot | k >= max(|w1|, |w2|) }` (**Examples 5.3 and 6.5**).
`none` denotes `+infty` (additive identity), `some k` denotes minimum maximum stack height `k`. -/
def HeightDom {Gamma : Type} (s : ProperSig Gamma) : Type :=
  { x : Option Nat // heightInv s x }

/-- Equality criterion on `HeightDom`. -/
theorem HeightDom.ext_val {Gamma : Type} {s : ProperSig Gamma} {a b : HeightDom s}
    (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- Constructor for finite stack height `k >= max(|w1|, |w2|)`. -/
def HeightDom.mkSome {Gamma : Type} (s : ProperSig Gamma) (k : Nat)
    (h1 : s.1.length <= k) (h2 : s.2.length <= k) : HeightDom s :=
  Subtype.mk (some k) (And.intro h1 h2)

private def optMin : Option Nat -> Option Nat -> Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

private def optMax : Option Nat -> Option Nat -> Option Nat
  | none, _ => none
  | _, none => none
  | some a, some b => some (max a b)

private theorem optMin_assoc (a b c : Option Nat) :
    optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, Nat.min_assoc]

private theorem optMin_comm (a b : Option Nat) : optMin a b = optMin b a := by
  cases a <;> cases b <;> simp [optMin, Nat.min_comm]

private theorem optMin_idem (a : Option Nat) : optMin a a = a := by
  cases a <;> simp [optMin]

private theorem optMax_assoc (a b c : Option Nat) :
    optMax (optMax a b) c = optMax a (optMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMax, Nat.max_assoc]

private theorem nat_max_le_max_left (x : Nat) {y z : Nat} (h : y <= z) : max x y <= max x z :=
  Nat.max_le.mpr (And.intro (Nat.le_max_left x z) (Nat.le_trans h (Nat.le_max_right x z)))

private theorem optMax_optMin_left (a b c : Option Nat) :
    optMax a (optMin b c) = optMin (optMax a b) (optMax a c) := by
  cases a with
  | none => cases b <;> cases c <;> rfl
  | some x =>
    cases b with
    | none => cases c <;> rfl
    | some y =>
      cases c with
      | none => rfl
      | some z =>
        simp only [optMax, optMin]
        congr 1
        by_cases hyz : y <= z
        . rw [Nat.min_eq_left hyz]
          exact (Nat.min_eq_left (nat_max_le_max_left x hyz)).symm
        . have hzy : z <= y := Nat.le_of_not_ge hyz
          rw [Nat.min_eq_right hzy]
          exact (Nat.min_eq_right (nat_max_le_max_left x hzy)).symm

private theorem optMax_optMin_right (a b c : Option Nat) :
    optMax (optMin a b) c = optMin (optMax a c) (optMax b c) := by
  have h1 : forall u v : Option Nat, optMax u v = optMax v u := by
    intro u v; cases u <;> cases v <;> simp [optMax, Nat.max_comm]
  rw [h1 (optMin a b) c, optMax_optMin_left, h1 c a, h1 c b]

private theorem optMin_inv {Gamma : Type} {s : ProperSig Gamma} {a b : Option Nat}
    (ha : heightInv s a) (hb : heightInv s b) : heightInv s (optMin a b) := by
  cases a with
  | none => exact hb
  | some k1 =>
    cases b with
    | none => exact ha
    | some k2 =>
      by_cases hle : k1 <= k2
      . show s.1.length <= min k1 k2 /\ s.2.length <= min k1 k2
        rw [Nat.min_eq_left hle]; exact ha
      . show s.1.length <= min k1 k2 /\ s.2.length <= min k1 k2
        rw [Nat.min_eq_right (Nat.le_of_not_ge hle)]; exact hb

private theorem optMax_inv {Gamma : Type} {s1 s2 : ProperSig Gamma} {a b : Option Nat}
    (ha : heightInv s1 a) (hb : heightInv s2 b) :
    heightInv (s1.1, s2.2) (optMax a b) := by
  cases a with
  | none => trivial
  | some k1 =>
    cases b with
    | none => trivial
    | some k2 =>
      exact And.intro (Nat.le_trans ha.1 (Nat.le_max_left k1 k2))
        (Nat.le_trans hb.2 (Nat.le_max_right k1 k2))

/-- Stack-height `WeightStructure Gamma` (**Example 6.5**). -/
def heightWeightStruct (Gamma : Type) : WeightStructure Gamma where
  D := HeightDom
  add a b := Subtype.mk (optMin a.1 b.1) (optMin_inv a.2 b.2)
  zero _ := Subtype.mk none trivial
  scMul _ a b := Subtype.mk (optMax a.1 b.1) (optMax_inv a.2 b.2)
  one w := Subtype.mk (some w.length) (And.intro (Nat.le_refl _) (Nat.le_refl _))
  add_assoc _ _ _ := HeightDom.ext_val (optMin_assoc _ _ _)
  zero_add a := by cases a with | mk v _ => cases v <;> exact HeightDom.ext_val rfl
  add_zero a := by cases a with | mk v _ => cases v <;> exact HeightDom.ext_val rfl
  add_comm _ _ := HeightDom.ext_val (optMin_comm _ _)
  add_idem _ := HeightDom.ext_val (optMin_idem _)
  scMul_assoc _ _ _ _ _ := HeightDom.ext_val (optMax_assoc _ _ _)
  one_scMul {s} a := by
    apply HeightDom.ext_val
    cases a with | mk va ha =>
    cases va with
    | none => rfl
    | some k => exact congrArg some (Nat.max_eq_right ha.1)
  scMul_one {s} a := by
    apply HeightDom.ext_val
    cases a with | mk va ha =>
    cases va with
    | none => rfl
    | some k => exact congrArg some (Nat.max_eq_left ha.2)
  left_distrib _ _ _ _ := HeightDom.ext_val (optMax_optMin_left _ _ _)
  right_distrib _ _ _ _ := HeightDom.ext_val (optMax_optMin_right _ _ _)
  zero_scMul _ _ := HeightDom.ext_val rfl
  scMul_zero {s1 s2} _ a := by
    apply HeightDom.ext_val
    cases a with | mk va _ => cases va <;> rfl
  ext {s1 s2} hle a :=
    Subtype.mk (match a.1 with | none => none | some k => some (k + (s2.1.length - s1.1.length))) (by
      cases a with | mk va ha =>
      cases va with
      | none => trivial
      | some k =>
        cases hle with | intro r _hu_160 =>
        cases _hu_160 with | intro hr1 hr2 =>
        have hd1 : s2.1.length - s1.1.length = r.length := by
          rw [hr1, List.length_append, Nat.add_sub_cancel_left]
        refine And.intro ?_ ?_
        . rw [hd1, hr1, List.length_append]; exact Nat.add_le_add_right ha.1 r.length
        . rw [hd1, hr2, List.length_append]; exact Nat.add_le_add_right ha.2 r.length)
  ext_refl a := by
    apply HeightDom.ext_val
    cases a with | mk va _ =>
    cases va with
    | none => rfl
    | some k => simp only [Nat.sub_self, Nat.add_zero]
  ext_trans {s1 s2 s3} h12 h23 a := by
    apply HeightDom.ext_val
    cases a with | mk va _ =>
    cases va with
    | none => rfl
    | some k =>
      cases h12 with | intro r1 _hu_161 =>
      cases _hu_161 with | intro hr1 _ =>
      cases h23 with | intro r2 _hu_162 =>
      cases _hu_162 with | intro hr2 _ =>
      have hl1 : s1.1.length <= s2.1.length := by
        rw [hr1, List.length_append]; exact Nat.le_add_right _ _
      have hl2 : s2.1.length <= s3.1.length := by
        rw [hr2, List.length_append]; exact Nat.le_add_right _ _
      dsimp only
      congr 1
      rw [Nat.add_assoc, Nat.add_left_cancel_iff, Nat.add_comm]
      exact Nat.sub_add_sub_cancel hl2 hl1
  ext_zero _ := HeightDom.ext_val rfl
  ext_add {s1 s2} _ a b := by
    apply HeightDom.ext_val
    cases a with | mk va _ =>
    cases b with | mk vb _ =>
    cases va with
    | none => cases vb <;> rfl
    | some k1 =>
      cases vb with
      | none => rfl
      | some k2 =>
        simp only [optMin]
        congr 1
        by_cases hle : k1 <= k2
        . rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.add_le_add_right hle _)]
        . have hgt := Nat.le_of_not_ge hle
          rw [Nat.min_eq_right hgt, Nat.min_eq_right (Nat.add_le_add_right hgt _)]
  ext_scMul {s1 s1' s2 s2'} h1 h2 hsc hsc' a b := by
    apply HeightDom.ext_val
    cases h1 with | intro r1 _hu_163 =>
    cases _hu_163 with | intro ha1 hb1 =>
    cases h2 with | intro r2 _hu_164 =>
    cases _hu_164 with | intro ha2 hb2 =>
    have hr : r1 = r2 := list_append_cancel_left s1.2 r1 r2 (by rw [<- hb1, hsc', ha2, hsc])
    subst hr
    have hd1 : s1'.1.length - s1.1.length = r1.length := by
      rw [ha1, List.length_append, Nat.add_sub_cancel_left]
    have hd2 : s2'.1.length - s2.1.length = r1.length := by
      rw [ha2, List.length_append, Nat.add_sub_cancel_left]
    cases a with | mk va _ =>
    cases b with | mk vb _ =>
    cases va with
    | none => cases vb <;> rfl
    | some k1 =>
      cases vb with
      | none => rfl
      | some k2 =>
        simp only [optMax, hd1, hd2]
        congr 1
        by_cases hle : k1 <= k2
        . rw [Nat.max_eq_right hle, Nat.max_eq_right (Nat.add_le_add_right hle _)]
        . have hgt := Nat.le_of_not_ge hle
          rw [Nat.max_eq_left hgt, Nat.max_eq_left (Nat.add_le_add_right hgt _)]
  ext_one {w w'} h := by
    apply HeightDom.ext_val
    cases h with | intro r _hu_165 =>
    cases _hu_165 with | intro hw _ =>
    dsimp only at hw; dsimp only
    have hle : w.length <= w'.length := by rw [hw, List.length_append]; exact Nat.le_add_right _ _
    congr 1; exact Nat.add_sub_of_le hle

/-- Stack-height `ConvIndexedSemiring (StackSig Gamma)` (**Examples 5.3 and 6.5**). -/
def heightIndexedSemiring (Gamma : Type) [DecidableEq Gamma] :
    ConvIndexedSemiring (StackSig Gamma) :=
  (heightWeightStruct Gamma).toConvIndexedSemiring

end PNP.Minamide16

