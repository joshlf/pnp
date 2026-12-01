/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineSoundCore

/-!
# Dual Light Affine Logic (`DLAL`): Token Primitives & Substitution Engines

This module implements the preorder Polish token serialization for type-erased `DLALSkel` terms
and the `CorePolyTimeFn` variable-shift and substitution engines consumed by `PNP.DualLightAffineSound`:

1. **Preorder Token Serialization (`SkelTok`, `toSkelToks`, `encTokList`) & List Primitives:**
   Encodes `DLALSkel` into 11 prefix-free 4-bit-tagged tokens plus unary payloads, with
   `CorePolyTimeFn` primitives for list reversal, copying, indexing, guarded length capping, and
   stack-based subtree / spine splitting (`splitSubtreeW`, `splitManySubtreesW`).
2. **Capture-Avoiding Depth-`0` Substitution & Shift Engines:**
   Dual-context preorder mapper (`mapActiveToksW`), linear and intuitionistic variable shifts
   (`shiftLinTokW`, `shiftImpTokW`), and windowed parallel linear substitution (`substLinWinTokW`,
   realizing both `substLin0TokW` and `paraMergeTokW`), exported to `PNP.DualLightAffineSoundImp`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

/-! ## Section 1: Preorder Token Representation & `CorePolyTimeFn` List/Subtree Primitives -/

/-- Preorder Polish tokens for type-erased `DLALSkel` terms and `para` argument items. -/
inductive SkelTok : Type where
  -- Linear variable `var i`.
  | var (i : Nat)
  -- Linear abstraction `lamLin`.
  | lamLin
  -- Linear application `appLin`.
  | appLin
  -- Intuitionistic abstraction `lamImp`.
  | lamImp
  -- Closed-slot intuitionistic application `appImp _ none _`.
  | appImpNone
  -- Captured-slot intuitionistic application `appImp _ (some k) _`.
  | appImpSome (k : Nat)
  -- Paragraph box `para` with `n` argument spine items followed by body.
  | para (n : Nat)
  -- Intuitionistic capture `Sum.inl k` inside a `para` argument spine.
  | argInl (k : Nat)
  -- Linear `§`-argument wrapper `Sum.inr u` inside a `para` argument spine.
  | argInr
  -- Type abstraction `tLam`.
  | tLam
  -- Type application `tApp`.
  | tApp
  deriving DecidableEq, Repr

/-- 4-bit opcode tag `0..10` for `SkelTok`. -/
def SkelTok.tag : SkelTok → Nat
  | .var _ => 0
  | .lamLin => 1
  | .appLin => 2
  | .lamImp => 3
  | .appImpNone => 4
  | .appImpSome _ => 5
  | .para _ => 6
  | .argInl _ => 7
  | .argInr => 8
  | .tLam => 9
  | .tApp => 10

/-- Unary numerical payload attached to a `SkelTok`. -/
def SkelTok.payload : SkelTok → Nat
  | .var i => i
  | .appImpSome k => k
  | .para n => n
  | .argInl k => k
  | _ => 0

/-- Arity (number of immediately following sub-items in preorder) of a `SkelTok`. -/
def SkelTok.arity : SkelTok → Nat
  | .var _ => 0
  | .lamLin => 1
  | .appLin => 2
  | .lamImp => 1
  | .appImpNone => 2
  | .appImpSome _ => 2
  | .para n => n + 1
  | .argInl _ => 0
  | .argInr => 1
  | .tLam => 1
  | .tApp => 1

mutual
  /-- Preorder Polish serialization of a `DLALSkel`. -/
  def toSkelToks : DLALSkel → List SkelTok
    | .var i => [.var i]
    | .lamLin b => .lamLin :: toSkelToks b
    | .appLin f a => .appLin :: (toSkelToks f ++ toSkelToks a)
    | .lamImp b => .lamImp :: toSkelToks b
    | .appImp f none a => .appImpNone :: (toSkelToks f ++ toSkelToks a)
    | .appImp f (some k) a => .appImpSome k :: (toSkelToks f ++ toSkelToks a)
    | .para args b => .para args.length :: (toSkelToksArgs args ++ toSkelToks b)
    | .tLam b => .tLam :: toSkelToks b
    | .tApp f => .tApp :: toSkelToks f

  /-- Preorder Polish serialization of a `DLALSkel` `para` argument spine. -/
  def toSkelToksArgs : List (Sum Nat DLALSkel) → List SkelTok
    | [] => []
    | .inl k :: as => .argInl k :: toSkelToksArgs as
    | .inr u :: as => .argInr :: (toSkelToks u ++ toSkelToksArgs as)
end

/-- Serialize a single `para` argument entry `Sum Nat DLALSkel`. -/
def toSkelTokArg : Sum Nat DLALSkel → List SkelTok
  | .inl k => [.argInl k]
  | .inr u => .argInr :: toSkelToks u

/-- Cons unfolding lemma for `toSkelToksArgs`. -/
@[simp] theorem toSkelToksArgs_cons (x : Sum Nat DLALSkel) (as : List (Sum Nat DLALSkel)) :
    toSkelToksArgs (x :: as) = toSkelTokArg x ++ toSkelToksArgs as := by
  cases x <;> rfl

mutual
  /-- Token count of `DLALSkel` matching `(toSkelToks s).length`. -/
  def skelSize : DLALSkel → Nat
    | .var _ => 1
    | .lamLin b => 1 + skelSize b
    | .appLin f a => 1 + skelSize f + skelSize a
    | .lamImp b => 1 + skelSize b
    | .appImp f _ a => 1 + skelSize f + skelSize a
    | .para args b => 1 + skelSizeArgs args + skelSize b
    | .tLam b => 1 + skelSize b
    | .tApp f => 1 + skelSize f

  /-- Token count of a `para` argument spine matching `(toSkelToksArgs as).length`. -/
  def skelSizeArgs : List (Sum Nat DLALSkel) → Nat
    | [] => 0
    | .inl _ :: as => 1 + skelSizeArgs as
    | .inr u :: as => 1 + skelSize u + skelSizeArgs as
end

/-- Token list length equals `skelSize` / `skelSizeArgs`. -/
theorem toSkelToks_length_all :
    (∀ s : DLALSkel, (toSkelToks s).length = skelSize s) ∧
    (∀ as : List (Sum Nat DLALSkel), (toSkelToksArgs as).length = skelSizeArgs as) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro b ih; simp [toSkelToks, skelSize, ih]; omega
  · intro f a ihf iha; simp [toSkelToks, skelSize, ihf, iha]; omega
  · intro b ih; simp [toSkelToks, skelSize, ih]; omega
  · intro f s a ihf iha; cases s <;> simp [toSkelToks, skelSize, ihf, iha] <;> omega
  · intro args b ihas ihb; simp [toSkelToks, skelSize, ihas, ihb]; omega
  · intro b ih; simp [toSkelToks, skelSize, ih]; omega
  · intro f ih; simp [toSkelToks, skelSize, ih]; omega
  · rfl
  · intro k as ihas; simp [toSkelToksArgs, skelSizeArgs, ihas]; omega
  · intro u as ihu ihas; simp [toSkelToksArgs, skelSizeArgs, ihu, ihas]; omega

/-- Every `DLALSkel` has at least one token (`1 ≤ skelSize s`). -/
theorem skelSize_pos (s : DLALSkel) : 1 ≤ skelSize s := by
  cases s <;> simp [skelSize] <;> omega

private theorem skelSize_eraseTy_le :
    (∀ t : DLALTerm, skelSize (eraseTy t) + 1 ≤ 2 * fullSize t) ∧
    (∀ as : List (Sum Nat DLALTerm), skelSizeArgs (eraseTyArgs as) ≤ 2 * fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [eraseTy, eraseTyArgs, skelSize, skelSizeArgs, fullSize, fullSizeArgs] at * <;> omega

private theorem payload_le_of_eraseTy :
    (∀ t : DLALTerm, ∀ tk ∈ toSkelToks (eraseTy t), tk.payload ≤ maxIdxSkel (eraseTy t) + fullSize t) ∧
    (∀ as : List (Sum Nat DLALTerm), ∀ tk ∈ toSkelToksArgs (eraseTyArgs as),
      tk.payload ≤ maxIdxSkelArgs (eraseTyArgs as) + fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i tk htk
    simp only [eraseTy, toSkelToks, List.mem_singleton] at htk
    subst htk; simp [SkelTok.payload, eraseTy, maxIdxSkel]
  · intro _ b ih tk htk
    simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · exact Nat.zero_le _
    · have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro f a ihf iha tk htk
    simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · exact Nat.zero_le _
    · rcases List.mem_append.mp hmem with hf | ha
      · have := ihf tk hf; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
      · have := iha tk ha; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro _ b ih tk htk
    simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · exact Nat.zero_le _
    · have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro f s a ihf iha tk htk
    cases s with
    | none =>
        simp only [eraseTy, toSkelToks, List.mem_cons] at htk
        rcases htk with rfl | hmem
        · exact Nat.zero_le _
        · rcases List.mem_append.mp hmem with hf | ha
          · have := ihf tk hf; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
          · have := iha tk ha; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
    | some k =>
        simp only [eraseTy, toSkelToks, List.mem_cons] at htk
        rcases htk with rfl | hmem
        · simp [SkelTok.payload, eraseTy, maxIdxSkel]; omega
        · rcases List.mem_append.mp hmem with hf | ha
          · have := ihf tk hf; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
          · have := iha tk ha; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro args b ihas ihb tk htk
    simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · have hlen : (eraseTyArgs args).length ≤ fullSizeArgs args := by
        rw [eraseTyArgs_length]
        clear ihas ihb
        induction args with
        | nil => exact Nat.zero_le _
        | cons x xs ihx => cases x with
            | inl _ => simp [fullSizeArgs]; omega
            | inr u =>
                have hp := Nat.le_trans (size0_pos u) (size0_le_fullSize u)
                simp [fullSizeArgs]; omega
      simp only [SkelTok.payload, eraseTy, maxIdxSkel, fullSize]; omega
    · rcases List.mem_append.mp hmem with has | hb
      · have := ihas tk has; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
      · have := ihb tk hb; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro b ih tk htk
    simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · exact Nat.zero_le _
    · have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro f _ ih tk htk
    simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · exact Nat.zero_le _
    · have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro tk htk; cases htk
  · intro k as ihas tk htk
    simp only [eraseTyArgs, toSkelToksArgs, List.mem_cons] at htk
    rcases htk with rfl | has
    · simp [SkelTok.payload, eraseTyArgs, maxIdxSkelArgs]; omega
    · have := ihas tk has; simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs] at this ⊢; omega
  · intro u as ihu ihas tk htk
    simp only [eraseTyArgs, toSkelToksArgs, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · exact Nat.zero_le _
    · rcases List.mem_append.mp hmem with hu | has
      · have := ihu tk hu; simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs] at this ⊢; omega
      · have := ihas tk has; simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs] at this ⊢; omega

/-- Fixed 4-bit LSB-first encoding of a natural number `0..10` (clamped at `10`). -/
def encTag4 : Nat → Word
  | 0 => [false, false, false, false]
  | 1 => [true, false, false, false]
  | 2 => [false, true, false, false]
  | 3 => [true, true, false, false]
  | 4 => [false, false, true, false]
  | 5 => [true, false, true, false]
  | 6 => [false, true, true, false]
  | 7 => [true, true, true, false]
  | 8 => [false, false, false, true]
  | 9 => [true, false, false, true]
  | _ => [false, true, false, true]

/-- Unary representation `List.replicate n true` of a natural number on `Word`. -/
def encNat (n : Nat) : Word := List.replicate n true

/-- Encode a single `SkelTok` as its 4-bit opcode followed by its unary payload. -/
def encTok (tk : SkelTok) : Word := encTag4 tk.tag ++ encNat tk.payload

/-- Prefix-free self-delimiting binary encoding of a `List Word`. -/
def encWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encWordList ws)

/-- Binary encoding of a token list. -/
def encTokList (ts : List SkelTok) : Word := encWordList (ts.map encTok)

/-- Binary encoding of a list of token lists. -/
def encTokListList (tss : List (List SkelTok)) : Word := encWordList (tss.map encTokList)

/-- Cons form of `encTokList`. -/
theorem encTokList_cons_eq (tk : SkelTok) (ts : List SkelTok) :
    encTokList (tk :: ts) = pairWord (encTok tk) (encTokList ts) := rfl

/-- Cons form of `encWordList`. -/
theorem encWordList_cons_eq (w : Word) (ws : List Word) :
    encWordList (w :: ws) = pairWord w (encWordList ws) := rfl

/-- Bit-length lower bound for `encWordList`. -/
theorem encWordList_length_ge : ∀ ws : List Word, ws.length ≤ (encWordList ws).length
  | [] => Nat.le_refl 0
  | w :: ws => by
      simp only [encWordList, List.length_cons, pairWord_length]
      have := encWordList_length_ge ws; omega

private theorem encTag4_length (n : Nat) : (encTag4 n).length = 4 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => rfl

private theorem unpairWord_sound_local {z x y : Word} (h : unpairWord z = some (x, y)) :
    z = pairWord x y := by
  dsimp only [unpairWord] at h
  cases hpu : SATCertificate.parseUnary z with
  | none => rw [hpu] at h; cases h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hpu] at h
      by_cases hle : n ≤ rest.length
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hps := SATCertificate.parseUnary_sound hpu
        rw [pairWord, List.length_take_of_le hle, List.append_assoc, List.take_append_drop, ← hps]
      · simp only [hle, ↓reduceIte, reduceCtorEq] at h

/-- Decomposition bit-length bound for `fstWord` and `sndWord`. -/
theorem pairWord_decomp_le (z : Word) :
    2 * (fstWord z).length + (sndWord z).length ≤ z.length := by
  have h := unpairWord_pairWord (fstWord z) (sndWord z)
  cases hu : unpairWord z with
  | none =>
      have h0 : fstWord z = [] ∧ sndWord z = [] := by
        simp [fstWord, sndWord, hu]
      rw [h0.1, h0.2]; exact Nat.zero_le _
  | some p =>
      have hz := unpairWord_sound_local hu
      have hf : fstWord z = p.1 := by simp [fstWord, hu]
      have hs : sndWord z = p.2 := by simp [sndWord, hu]
      rw [hf, hs, hz, pairWord_length]; omega

/-- Strict decomposition bit-length bound for non-empty words. -/
theorem pairWord_decomp_lt {z : Word} (hz : z ≠ []) :
    2 * (fstWord z).length + (sndWord z).length + 1 ≤ z.length := by
  cases hu : unpairWord z with
  | none =>
      have hf : fstWord z = [] := by simp [fstWord, hu]
      have hs : sndWord z = [] := by simp [sndWord, hu]
      rw [hf, hs]; simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
      cases z with | nil => exact absurd rfl hz | cons _ _ => simp
  | some p =>
      have hz' := unpairWord_sound_local hu
      have hf : fstWord z = p.1 := by simp [fstWord, hu]
      have hs : sndWord z = p.2 := by simp [sndWord, hu]
      rw [hf, hs, hz', pairWord_length]

/-- `pairWord a b` is always non-empty. -/
theorem pairWord_isEmpty_eq_false (a b : Word) : (pairWord a b).isEmpty = false := by
  have hlen := pairWord_length a b
  cases hp : pairWord a b with
  | nil => rw [hp] at hlen; cases hlen
  | cons _ _ => rfl

/-- Bound the bit-length of `encTokList (toSkelToks (eraseTy t))` for any well-typed closed `t`. -/
theorem encTokList_toSkelToks_length_le {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType [] [] t A) :
    (encTokList (toSkelToks (eraseTy t))).length ≤ 22 * (fullSize t + 1) ^ 2 := by
  have hmax := hasDLALType_maxIdxSkel_le ht
  simp only [List.length_nil, Nat.zero_add] at hmax
  have hsz := skelSize_eraseTy_le.1 t
  have hlen : (toSkelToks (eraseTy t)).length ≤ 2 * fullSize t := by
    rw [toSkelToks_length_all.1]; exact Nat.le_trans (Nat.le_succ _) hsz
  have hpay : ∀ tk ∈ toSkelToks (eraseTy t), tk.payload ≤ 2 * fullSize t := fun tk htk => by
    have := payload_le_of_eraseTy.1 t tk htk
    omega
  suffices hgen : ∀ ts : List SkelTok, (∀ tk ∈ ts, tk.payload ≤ 2 * fullSize t) →
      (encTokList ts).length ≤ ts.length * (4 * fullSize t + 9) by
    have h1 := hgen _ hpay
    have h2 := Nat.mul_le_mul hlen (Nat.le_refl (4 * fullSize t + 9))
    have h3 : 2 * fullSize t * (4 * fullSize t + 9) ≤ 22 * (fullSize t + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      nlinarith
    exact Nat.le_trans (Nat.le_trans h1 h2) h3
  intro ts; induction ts with
  | nil => intro _; exact Nat.zero_le _
  | cons tk rest ih =>
      intro hpk
      have htk := hpk tk List.mem_cons_self
      have hrt := ih fun x hx => hpk x (List.mem_cons_of_mem _ hx)
      have hlen_tk : (encTok tk).length ≤ 2 * fullSize t + 4 := by
        simp only [encTok, encTag4_length, encNat, List.length_append, List.length_replicate]; omega
      simp only [encTokList_cons_eq, pairWord_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Environment-passing bounded iteration combinator in `CorePolyTimeFn`. -/
theorem core_iter_env {xsFn initFn : Word → Word} {step : Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn fun p => step (fstWord p) (sndWord p))
    (P : Word → Word → Prop) (cB kB : Nat) (hP0 : ∀ u : Word, P u (initFn u))
    (hPstep : ∀ u acc : Word, P u acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ P u (step acc u)) :
    CorePolyTimeFn (fun u => Nat.iterate (fun a => step a u) (xsFn u).length (initFn u)) := by
  have hfold := core_loopBits_bounded (stepFn := fun _ acc u => step acc u) hxs hinit
    ((core_comp hstep core_snd).of_eq fun _ => rfl) P cB kB hP0 (fun u _ acc hp => hPstep u acc hp)
  refine hfold.of_eq fun u => ?_
  suffices ∀ (xs : Word) (a : Word), xs.foldl (fun acc _ => step acc u) a =
      Nat.iterate (fun acc => step acc u) xs.length a from this (xsFn u) (initFn u)
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons _ xs ih =>
      intro a
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih (step a u)

private theorem core_headBit_of' {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  (core_comp core_headBit hf).of_eq fun _ => rfl

/-- Bool logical negation combinator in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Bool conjunction combinator in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Bool disjunction combinator in `CorePolyTimeFn`. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Non-emptiness predicate combinator in `CorePolyTimeFn`. -/
theorem core_isNonEmpty {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [!(f x).isEmpty]) :=
  core_notBool (core_isNil_of hf)

/-- Leading-bit extraction (default `false`) combinator in `CorePolyTimeFn`. -/
theorem core_headD_bit {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_ite (core_headBit_of' hf) (core_const [true]) (core_const [false])).of_eq fun x => by
    cases f x with | nil => rfl | cons b _ => cases b <;> rfl

/-- Extract the leading 4 bits of `w` (defaulting missing bits to `false`). -/
def take4W (w : Word) : Word :=
  let b0 := w.headD false
  let w1 := w.tail
  let b1 := w1.headD false
  let w2 := w1.tail
  let b2 := w2.headD false
  let b3 := w2.tail.headD false
  [b0, b1, b2, b3]

/-- `take4W` combinator in `CorePolyTimeFn`. -/
theorem core_take4_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => take4W (f x)) := by
  let f1 := fun x => (f x).tail
  let f2 := fun x => (f1 x).tail
  let f3 := fun x => (f2 x).tail
  have h1 := core_tailW_of hf
  have h2 := core_tailW_of h1
  have h3 := core_tailW_of h2
  exact (core_append (core_headD_bit hf) (core_append (core_headD_bit h1)
    (core_append (core_headD_bit h2) (core_headD_bit h3)))).of_eq fun _ => rfl

/-- `take4W` recovers `encTag4 tok.tag` on encoded tokens. -/
theorem take4W_encTok (tok : SkelTok) : take4W (encTok tok) = encTag4 tok.tag := by
  cases tok <;> rfl

/-- Drop the 4-bit opcode prefix of an encoded token to obtain its unary payload. -/
def drop4W (w : Word) : Word := w.tail.tail.tail.tail

/-- `drop4W` combinator in `CorePolyTimeFn`. -/
theorem core_drop4_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => drop4W (f x)) :=
  core_tailW_of (core_tailW_of (core_tailW_of (core_tailW_of hf)))

/-- `drop4W` recovers `encNat tok.payload` on encoded tokens. -/
theorem drop4W_encTok (tok : SkelTok) : drop4W (encTok tok) = encNat tok.payload := by
  cases tok <;> rfl

/-- Bit-length bound for `drop4W`. -/
theorem drop4W_length_le (w : Word) : (drop4W w).length ≤ w.length := by
  have h : ∀ u : Word, u.tail.length ≤ u.length := fun u => by simp only [List.length_tail]; exact Nat.sub_le _ 1
  exact Nat.le_trans (h _) (Nat.le_trans (h _) (Nat.le_trans (h _) (h _)))

/-- Exact 4-bit opcode comparison theorem for `SkelTok`. -/
theorem take4_beq (t : SkelTok) (k : Nat) :
    (take4W (encTok t) == encTag4 k) = decide (t.tag = min k 10) := by
  have h : ∀ x < 11, ∀ y < 11, (encTag4 x == encTag4 y) = decide (x = y) := by decide
  have hm : ∀ a, encTag4 a = encTag4 (min a 10) := fun a => by
    match a with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
    | _ + 11 => rw [Nat.min_eq_right (by omega)]; rfl
  have hle : t.tag ≤ 10 := by cases t <;> simp only [SkelTok.tag] <;> omega
  rw [take4W_encTok, hm t.tag, hm k, Nat.min_eq_left hle]; exact h _ (by omega) _ (by omega)

/-- Disjointness of `take4W` opcode tags. -/
theorem take4_beq_false {t : SkelTok} {k : Nat} (h : t.tag ≠ min k 10) :
    (take4W (encTok t) == encTag4 k) = false := by
  rw [take4_beq]; exact decide_eq_false h

/-- Elementary `BEq` reduction equations for `List Bool` and `Bool`. -/
theorem tok_beq_simps :
    ((([] : List Bool) == []) = true) ∧
    (∀ (a b : Bool) (as bs : List Bool), ((a :: as) == (b :: bs)) = ((a == b) && (as == bs))) ∧
    ((true == true) = true) ∧ ((false == false) = true) ∧
    ((true == false) = false) ∧ ((false == true) = false) :=
  ⟨rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

/-- Unary addition on `encNat` (`encNat a ++ encNat b = encNat (a + b)`). -/
theorem encNat_add (a b : Nat) : encNat a ++ encNat b = encNat (a + b) := by
  induction a with
  | zero => simp [encNat]
  | succ a ih =>
      simp only [encNat, List.replicate_succ, List.cons_append, Nat.succ_add] at ih ⊢
      exact congrArg (true :: ·) ih

local syntax "sdec" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| sdec $[$loc]?) => `(tactic| simp only [
      fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.or_self, Bool.false_or, Bool.not_false,
      Bool.and_false, Bool.false_and, List.length_cons, List.length_nil, List.length_replicate,
      List.nil_append, List.append_nil, SkelTok.tag, ↓reduceIte, List.headD_cons, List.tail_cons] $[$loc]?)
  | `(tactic| sdec [$xs,*] $[$loc]?) => `(tactic| simp only [
      $xs,*, fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.or_self, Bool.false_or, Bool.not_false,
      Bool.and_false, Bool.false_and, List.length_cons, List.length_nil, List.length_replicate,
      List.nil_append, List.append_nil, SkelTok.tag, ↓reduceIte, List.headD_cons, List.tail_cons] $[$loc]?)

/-- Token opcode equality combinator in `CorePolyTimeFn`. -/
theorem core_tagEq {f : Word → Word} (hf : CorePolyTimeFn f) (k : Nat) :
    CorePolyTimeFn (fun x => [take4W (f x) == encTag4 k]) :=
  core_eq (core_take4_of hf) (core_const (encTag4 k))

/-- Unary subtraction `a - b` (`List.tail` iterated `b.length` times). -/
def subNatW (a b : Word) : Word := Nat.iterate List.tail b.length a

private theorem tail_iter_length_le (a : Word) : ∀ n, (Nat.iterate List.tail n a).length ≤ a.length
  | 0 => Nat.le_refl _
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact Nat.le_trans (by simp only [List.length_tail]; exact Nat.sub_le _ 1) (tail_iter_length_le a n)

/-- `subNatW` realizes subtraction on unary `encNat`. -/
theorem subNatW_encNat (a b : Nat) : subNatW (encNat a) (encNat b) = encNat (a - b) := by
  unfold subNatW encNat; rw [List.length_replicate]
  induction b generalizing a with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
  | succ b ih =>
      rw [Function.iterate_succ_apply]
      cases a with
      | zero => simpa only [List.replicate_zero, List.tail_nil, Nat.zero_sub] using ih 0
      | succ a' => simpa only [List.replicate_succ, List.tail_cons, Nat.succ_sub_succ] using ih a'

/-- `subNatW` combinator in `CorePolyTimeFn`. -/
theorem core_subNat {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => subNatW (fa x) (fb x)) := by
  have hbase : CorePolyTimeFn (fun u => subNatW (fstWord u) (sndWord u)) :=
    core_iter_env core_snd core_fst (core_tailW_of core_fst)
      (fun u acc => acc.length ≤ (fstWord u).length) 1 1
      (fun _ => Nat.le_refl _)
      (fun u acc h => ⟨Nat.le_trans h (Nat.le_trans (fstWord_length_le u)
        (by simp only [Nat.one_mul, Nat.pow_one]; exact Nat.le_add_right _ 1)),
        Nat.le_trans (by simp only [List.length_tail]; exact Nat.sub_le _ 1) h⟩)
  exact (core_comp hbase (core_pair ha hb)).of_eq fun _ => by sdec

/-- Unary strict less-than `a < b` as a `Bool`. -/
def ltNatW (a b : Word) : Bool := !(subNatW b a).isEmpty

/-- `ltNatW` realizes `<` on unary `encNat`. -/
theorem ltNatW_encNat (a b : Nat) : ltNatW (encNat a) (encNat b) = decide (a < b) := by
  rw [ltNatW, subNatW_encNat]
  unfold encNat
  by_cases h : a < b
  · cases hsub : b - a with
    | zero => omega
    | succ k => sdec [h, decide_true, List.replicate_succ]
  · have hz : b - a = 0 := by omega
    rw [hz]; sdec [h, decide_false, List.replicate_zero, Bool.not_true]

/-- `ltNatW` combinator in `CorePolyTimeFn`. -/
theorem core_ltNat {fa fb : Word → Word} (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [ltNatW (fa x) (fb x)]) :=
  core_isNonEmpty (core_subNat hb ha)

/-- Length-capped pass-through: returns `w` when `w.length ≤ cap.length`, else `[]`. -/
def capGuardW (cap w : Word) : Word := if ltNatW cap w then [] else w

/-- `capGuardW` acts as the identity below the length cap. -/
theorem capGuardW_eq {cap w : Word} (h : w.length ≤ cap.length) :
    capGuardW cap w = w := by
  have hfalse : ltNatW cap w = false := by
    unfold ltNatW subNatW
    have hz : (Nat.iterate List.tail cap.length w).length = 0 := by
      have aux : ∀ n (xs : Word), (Nat.iterate List.tail n xs).length = xs.length - n := by
        intro n; induction n with
        | zero => intro xs; simp
        | succ n ih =>
            intro xs; rw [Function.iterate_succ_apply', List.length_tail, ih]
            omega
      rw [aux]; omega
    rw [List.length_eq_zero_iff.mp hz]; rfl
  simp [capGuardW, hfalse]

/-- Unconditional bit-length bound for `capGuardW`. -/
theorem capGuardW_len_le (cap w : Word) : (capGuardW cap w).length ≤ cap.length := by
  unfold capGuardW ltNatW subNatW
  split_ifs with h
  · exact Nat.zero_le _
  · simp only [Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at h
    have aux : ∀ n (xs : Word), (Nat.iterate List.tail n xs).length = xs.length - n := by
      intro n; induction n with
      | zero => intro xs; simp
      | succ n ih =>
          intro xs; rw [Function.iterate_succ_apply', List.length_tail, ih]
          omega
    have h0 := congrArg List.length h
    rw [aux] at h0; simp only [List.length_nil] at h0
    omega

/-- `capGuardW` combinator in `CorePolyTimeFn`. -/
theorem core_capGuard {fc fw : Word → Word} (hc : CorePolyTimeFn fc) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun x => capGuardW (fc x) (fw x)) :=
  (core_iteBool (core_ltNat hc hw) (core_const []) hw).of_eq fun _ => rfl

private def revListStepW (acc : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) out)

private theorem core_revListStepW : CorePolyTimeFn revListStepW :=
  (core_iteBool (core_isNil_of core_fst) core_id
    (core_pair (core_snd_of core_fst) (core_pair (core_fst_of core_fst) core_snd))).of_eq fun _ => rfl

/-- Reverse-append two `encWordList`-encoded lists. -/
def revAppendW (xs ys : Word) : Word :=
  sndWord (Nat.iterate revListStepW xs.length (pairWord xs ys))

private theorem revListStepW_len_inv (acc : Word) :
    (fstWord (revListStepW acc)).length + (sndWord (revListStepW acc)).length ≤
      (fstWord acc).length + (sndWord acc).length := by
  unfold revListStepW; dsimp only
  cases hrem : fstWord acc with
  | nil => sdec [hrem, Nat.le_refl]
  | cons b bs =>
      sdec [pairWord_length]
      have hlt := pairWord_decomp_lt (z := b :: bs) (List.cons_ne_nil _ _)
      sdec at hlt ⊢; omega

/-- Bit-length bound for `revAppendW`. -/
theorem revAppendW_len_le (xs ys : Word) : (revAppendW xs ys).length ≤ xs.length + ys.length := by
  have hinv : ∀ n acc,
      (fstWord (Nat.iterate revListStepW n acc)).length + (sndWord (Nat.iterate revListStepW n acc)).length ≤
        (fstWord acc).length + (sndWord acc).length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih => intro acc; rw [Function.iterate_succ_apply']; exact Nat.le_trans (revListStepW_len_inv _) (ih acc)
  have h := hinv xs.length (pairWord xs ys)
  sdec at h
  unfold revAppendW; omega

private theorem revListStepW_encWordList :
    ∀ (xs ys : List Word) (n : Nat), xs.length ≤ n →
      Nat.iterate revListStepW n (pairWord (encWordList xs) (encWordList ys)) =
        pairWord [] (encWordList (xs.reverse ++ ys))
  | [], ys, n, _ => by
      induction n with
      | zero => rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply]
          simpa only [revListStepW, fstWord_pairWord, sndWord_pairWord, encWordList,
            List.isEmpty_nil, ↓reduceIte] using ih (Nat.zero_le _)
  | w :: ws, ys, n, hn => by
      cases n with
      | zero => sdec at hn; omega
      | succ n' =>
          rw [Function.iterate_succ_apply]
          sdec [encWordList, revListStepW]
          have ih := revListStepW_encWordList ws (w :: ys) n' (by sdec at hn; omega)
          simpa only [encWordList, List.reverse_cons, List.append_assoc, List.singleton_append] using ih

/-- `revAppendW` realizes `List.reverse ++ _` on `encWordList`. -/
theorem revAppendW_encWordList (xs ys : List Word) :
    revAppendW (encWordList xs) (encWordList ys) = encWordList (xs.reverse ++ ys) := by
  unfold revAppendW
  rw [revListStepW_encWordList xs ys _ (encWordList_length_ge xs), sndWord_pairWord]

/-- `revAppendW` realizes `List.reverse ++ _` on `encTokList`. -/
theorem revAppendW_encTokList (xs ys : List SkelTok) :
    revAppendW (encTokList xs) (encTokList ys) = encTokList (xs.reverse ++ ys) := by
  simpa only [encTokList, List.map_reverse, List.map_append] using
    revAppendW_encWordList (xs.map encTok) (ys.map encTok)

/-- `revAppendW` combinator in `CorePolyTimeFn`. -/
theorem core_revAppend {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => revAppendW (f x) (g x)) := by
  have hbase : CorePolyTimeFn (fun u => revAppendW (fstWord u) (sndWord u)) :=
    core_snd_of (core_iter_env core_fst (core_pair core_fst core_snd) (core_comp core_revListStepW core_fst)
      (fun u acc => ∃ r o, acc = pairWord r o ∧ r.length + o.length ≤ (fstWord u).length + (sndWord u).length) 3 1
      (fun u => ⟨fstWord u, sndWord u, rfl, Nat.le_refl _⟩)
      (fun u acc ⟨r, o, hacc, hl⟩ => by
        subst hacc
        have hfs := pairWord_decomp_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold revListStepW; rw [fstWord_pairWord, sndWord_pairWord]
        cases hr : r with
        | nil => exact ⟨[], o, by sdec, by simpa only [hr] using hl⟩
        | cons b bs =>
            refine ⟨sndWord (b :: bs), pairWord (fstWord (b :: bs)) o, by sdec, ?_⟩
            have hlt := pairWord_decomp_lt (z := b :: bs) (List.cons_ne_nil _ _)
            rw [pairWord_length]; rw [hr] at hl; omega))
  exact (core_comp hbase (core_pair hf hg)).of_eq fun _ => by sdec

/-- Reverse an `encWordList`-encoded list. -/
def revListW (xs : Word) : Word := revAppendW xs []

/-- `revListW` reverses `encWordList`. -/
theorem revListW_encWordList (xs : List Word) : revListW (encWordList xs) = encWordList xs.reverse := by
  simpa only [revListW, encWordList, List.append_nil] using revAppendW_encWordList xs []

/-- Bit-length bound for `revListW`. -/
theorem revListW_len_le (xs : Word) : (revListW xs).length ≤ xs.length := by
  simpa only [revListW, List.length_nil, Nat.add_zero] using revAppendW_len_le xs []

/-- `revListW` combinator in `CorePolyTimeFn`. -/
theorem core_revList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => revListW (f x)) := core_revAppend hf (core_const [])

/-- Concatenate two `encWordList`-encoded lists. -/
def appendListW (xs ys : Word) : Word := revAppendW (revListW xs) ys

/-- `appendListW` concatenates `encWordList`s. -/
theorem appendListW_encWordList (xs ys : List Word) :
    appendListW (encWordList xs) (encWordList ys) = encWordList (xs ++ ys) := by
  simp only [appendListW, revListW_encWordList, revAppendW_encWordList, List.reverse_reverse]

/-- `appendListW` concatenates `encTokList`s. -/
theorem appendListW_encTokList (xs ys : List SkelTok) :
    appendListW (encTokList xs) (encTokList ys) = encTokList (xs ++ ys) := by
  simpa only [encTokList, List.map_append] using appendListW_encWordList (xs.map encTok) (ys.map encTok)

/-- `encWordList (xs ++ ys)` splits via `appendListW`. -/
theorem encWordList_append (xs ys : List Word) :
    encWordList (xs ++ ys) = appendListW (encWordList xs) (encWordList ys) :=
  (appendListW_encWordList xs ys).symm

/-- Bit-length bound for `appendListW`. -/
theorem appendListW_len_le (xs ys : Word) : (appendListW xs ys).length ≤ xs.length + ys.length :=
  Nat.le_trans (revAppendW_len_le _ _) (Nat.add_le_add_right (revListW_len_le xs) _)

/-- `appendListW` combinator in `CorePolyTimeFn`. -/
theorem core_appendList {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => appendListW (f x) (g x)) := core_revAppend (core_revList hf) hg

/-- Index into an `encWordList`-encoded list by unary `idx` (`xs[idx.length]?.getD []`). -/
def nthListW (idx xs : Word) : Word := fstWord (Nat.iterate sndWord idx.length xs)

/-- `nthListW` indexes `encWordList` by unary natural number. -/
theorem nthListW_encWordList :
    ∀ (i : Nat) (xs : List Word), nthListW (encNat i) (encWordList xs) = xs[i]?.getD []
  | 0, [] => rfl
  | 0, _ :: _ => by simp [nthListW, encNat, encWordList]
  | _ + 1, [] => by
      simp only [nthListW, encNat, List.length_replicate, List.getElem?_nil, Option.getD_none]
      induction ‹Nat› + 1 with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply]; exact ih
  | i + 1, _ :: xs => by
      have ih := nthListW_encWordList i xs
      simp only [nthListW, encNat, List.length_replicate, Function.iterate_succ_apply,
        encWordList, sndWord_pairWord, List.getElem?_cons_succ] at ih ⊢
      exact ih

/-- `nthListW` combinator in `CorePolyTimeFn`. -/
theorem core_nthList {fi fxs : Word → Word} (hi : CorePolyTimeFn fi) (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun x => nthListW (fi x) (fxs x)) := by
  have hbase : CorePolyTimeFn (fun u => nthListW (fstWord u) (sndWord u)) :=
    core_fst_of (core_iter_env core_fst core_snd (core_snd_of core_fst)
      (fun u acc => acc.length ≤ (sndWord u).length) 1 1
      (fun _ => Nat.le_refl _)
      (fun u acc h => ⟨Nat.le_trans h (Nat.le_trans (sndWord_length_le u)
        (by simp only [Nat.one_mul, Nat.pow_one]; exact Nat.le_add_right _ 1)),
        Nat.le_trans (sndWord_length_le acc) h⟩))
  exact (core_comp hbase (core_pair hi hxs)).of_eq fun _ => by sdec

/-- Prepend `m.length` copies of `elem` onto an `encWordList`-encoded list `stk`. -/
def pushCopiesW (m elem stk : Word) : Word :=
  Nat.iterate (fun s => pairWord elem s) m.length stk

/-- `pushCopiesW` prepends replicated entries to `encWordList`. -/
theorem pushCopiesW_encWordList (m : Nat) (elem : Word) (stk : List Word) :
    pushCopiesW (encNat m) elem (encWordList stk) = encWordList (List.replicate m elem ++ stk) := by
  unfold pushCopiesW encNat; rw [List.length_replicate]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ, List.cons_append, encWordList]

/-- `pushCopiesW` prepends `w.length` copies onto `encWordList`. -/
theorem pushCopiesW_eq (w elem : Word) (ws : List Word) :
    pushCopiesW w elem (encWordList ws) = encWordList (List.replicate w.length elem ++ ws) := by
  simpa only [pushCopiesW, encNat, List.length_replicate] using pushCopiesW_encWordList w.length elem ws

/-- `pushCopiesW` combinator in `CorePolyTimeFn`. -/
theorem core_pushCopies {fm fe fstk : Word → Word}
    (hm : CorePolyTimeFn fm) (he : CorePolyTimeFn fe) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushCopiesW (fm x) (fe x) (fstk x)) := by
  let step : Word → Word → Word := fun acc u =>
    let remM := fstWord acc; let s := sndWord acc
    if remM.isEmpty then acc else pairWord remM.tail (pairWord (fstWord (sndWord u)) s)
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of (core_fst_of core_fst)) core_fst
      (core_pair (core_tailW_of (core_fst_of core_fst))
        (core_pair (core_fst_of (core_snd_of core_snd)) (core_snd_of core_fst)))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => pushCopiesW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) := by
    have hloop := core_iter_env core_fst (core_pair core_fst (core_snd_of core_snd)) hstep
      (fun u acc => ∃ remM s, acc = pairWord remM s ∧ remM.length ≤ (fstWord u).length ∧
        s.length ≤ (sndWord (sndWord u)).length +
          ((fstWord u).length - remM.length) * (2 * (fstWord (sndWord u)).length + 1)) 6 2
      (fun u => ⟨fstWord u, sndWord (sndWord u), rfl, Nat.le_refl _, by rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]⟩)
      (fun u acc ⟨remM, s, hacc, hr, hs⟩ => by
        subst hacc; have hu1 := fstWord_length_le u; have hu2 := sndWord_length_le u
        have he1 := Nat.le_trans (fstWord_length_le _) hu2; have hst1 := Nat.le_trans (sndWord_length_le _) hu2
        refine ⟨?_, ?_⟩
        · have h1 := Nat.mul_le_mul (show (fstWord u).length - remM.length ≤ u.length + 1 by omega)
            (show 2 * (fstWord (sndWord u)).length + 1 ≤ 2 * (u.length + 1) by omega)
          rw [Nat.mul_left_comm (u.length + 1) 2 (u.length + 1)] at h1
          have hsq1 : u.length + 1 ≤ (u.length + 1) * (u.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          rw [pairWord_length, Nat.pow_succ, Nat.pow_one]; omega
        · unfold step; sdec
          cases hrm : remM with
          | nil => exact ⟨[], s, by sdec, Nat.zero_le _, by rw [hrm] at hs; exact hs⟩
          | cons _ rs =>
              refine ⟨rs, pairWord (fstWord (sndWord u)) s, by sdec, by rw [hrm] at hr; sdec at hr; omega, ?_⟩
              rw [pairWord_length]; rw [hrm] at hr hs; sdec at hr hs
              have hsub : (fstWord u).length - rs.length = ((fstWord u).length - (rs.length + 1)) + 1 := by omega
              rw [hsub, Nat.add_mul, Nat.one_mul]; omega)
    exact (core_snd_of hloop).of_eq fun u => by
      dsimp only [pushCopiesW]
      have hgen : ∀ (k : Nat) (rem acc : Word), rem.length = k →
          sndWord (Nat.iterate (fun a => step a u) k (pairWord rem acc)) =
            Nat.iterate (fun x => pairWord (fstWord (sndWord u)) x) k acc := by
        intro k; induction k with
        | zero => intro _ _ _; sdec [Function.iterate_zero, id_eq]
        | succ k ih =>
            intro rem acc hr
            cases rem with | nil => cases hr | cons _ rs =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              sdec [step]; exact ih rs _ (Nat.succ.inj hr)
      exact hgen _ (fstWord u) (sndWord (sndWord u)) rfl
  exact (core_comp hbase (core_pair hm (core_pair he hstk))).of_eq fun _ => by sdec

/-- Unary arity `encNat tok.arity` decoded from a 4-bit-tagged `SkelTok` word. -/
def tokArityW (tok : Word) : Word :=
  let tg := take4W tok
  if (tg == encTag4 0) || (tg == encTag4 7) then []
  else if tg == encTag4 2 || tg == encTag4 4 || tg == encTag4 5 then [true, true]
  else if tg == encTag4 6 then true :: drop4W tok
  else [true]

/-- `tokArityW` recovers `encNat tok.arity` on encoded tokens. -/
theorem tokArityW_encTok (tok : SkelTok) : tokArityW (encTok tok) = encNat tok.arity := by
  dsimp only [tokArityW]; rw [take4W_encTok, drop4W_encTok]
  cases tok <;> rfl

/-- `tokArityW` combinator in `CorePolyTimeFn`. -/
theorem core_tokArity {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => tokArityW (f x)) :=
  (core_iteBool (core_orBool (core_tagEq hf 0) (core_tagEq hf 7)) (core_const [])
    (core_iteBool (core_orBool (core_orBool (core_tagEq hf 2) (core_tagEq hf 4)) (core_tagEq hf 5))
      (core_const [true, true])
      (core_iteBool (core_tagEq hf 6) (core_consBit_of (core_drop4_of hf) true) (core_const [true])))).of_eq
    fun _ => rfl

private def splitTokStepW (acc : Word) : Word :=
  let need := fstWord acc
  let revAcc := fstWord (sndWord acc)
  let rem := sndWord (sndWord acc)
  if need.isEmpty || rem.isEmpty then acc
  else
    let tok := fstWord rem
    pairWord (need.tail ++ tokArityW tok) (pairWord (pairWord tok revAcc) (sndWord rem))

private def splitTokStep : Nat × List SkelTok × List SkelTok → Nat × List SkelTok × List SkelTok
  | (0, revAcc, rem) => (0, revAcc, rem)
  | (need, revAcc, []) => (need, revAcc, [])
  | (need + 1, revAcc, tok :: rem) => (need + tok.arity, tok :: revAcc, rem)

private theorem splitTokStep_zero (revAcc rem : List SkelTok) :
    ∀ n, Nat.iterate splitTokStep n (0, revAcc, rem) = (0, revAcc, rem)
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact splitTokStep_zero revAcc rem n

private theorem splitTokStepW_enc (need : Nat) (revAcc rem : List SkelTok) :
    splitTokStepW (pairWord (encNat need) (pairWord (encTokList revAcc) (encTokList rem))) =
      let st := splitTokStep (need, revAcc, rem)
      pairWord (encNat st.1) (pairWord (encTokList st.2.1) (encTokList st.2.2)) := by
  cases need with
  | zero => sdec [splitTokStepW, splitTokStep, encNat, List.replicate_zero]
  | succ k =>
      cases rem with
      | nil => sdec [splitTokStepW, splitTokStep, encNat, encTokList, encWordList, List.map_nil]
      | cons tok rest =>
          sdec [splitTokStepW, splitTokStep, encNat, encTokList_cons_eq, List.replicate_succ,
            tokArityW_encTok, List.replicate_add]

private theorem splitTokStep_iter_all :
    (∀ (s : DLALSkel) (need : Nat) (revAcc suf : List SkelTok),
      Nat.iterate splitTokStep (toSkelToks s).length (need + 1, revAcc, toSkelToks s ++ suf) =
        (need, (toSkelToks s).reverse ++ revAcc, suf)) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (need : Nat) (revAcc suf : List SkelTok),
      Nat.iterate splitTokStep (toSkelToksArgs as).length (need + as.length, revAcc, toSkelToksArgs as ++ suf) =
        (need, (toSkelToksArgs as).reverse ++ revAcc, suf)) := by
  have h1 : ∀ (ta tb : List SkelTok) (n₁ n₂ n₃ : Nat),
      (∀ r s, Nat.iterate splitTokStep ta.length (n₃ + n₂ + n₁, r, ta ++ s) = (n₃ + n₂, ta.reverse ++ r, s)) →
      (∀ r s, Nat.iterate splitTokStep tb.length (n₃ + n₂, r, tb ++ s) = (n₃, tb.reverse ++ r, s)) →
      ∀ r s, Nat.iterate splitTokStep (ta ++ tb).length (n₃ + (n₁ + n₂), r, (ta ++ tb) ++ s) =
        (n₃, (ta ++ tb).reverse ++ r, s) := by
    intro ta tb n₁ n₂ n₃ ha hb r s
    rw [List.length_append, Nat.add_comm ta.length tb.length, Function.iterate_add_apply, List.append_assoc,
      show n₃ + (n₁ + n₂) = n₃ + n₂ + n₁ by omega, ha r (tb ++ s), hb _ s]
    simp [List.reverse_append, List.append_assoc]
  have hstep1 : ∀ (tok : SkelTok) (body : List SkelTok) (ar need : Nat), tok.arity = ar →
      (∀ r s, Nat.iterate splitTokStep body.length (need + ar, r, body ++ s) = (need, body.reverse ++ r, s)) →
      ∀ r s, Nat.iterate splitTokStep (tok :: body).length (need + 1, r, (tok :: body) ++ s) =
        (need, (tok :: body).reverse ++ r, s) := by
    intro tok body ar need har hb r s
    rw [List.length_cons, Function.iterate_succ_apply, List.cons_append]
    simp only [splitTokStep, har, hb (tok :: r) s, List.reverse_cons,
      List.append_assoc, List.singleton_append]
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i need r s
    simp only [toSkelToks, List.length_singleton, Function.iterate_one, List.singleton_append, splitTokStep,
      SkelTok.arity, Nat.add_zero, List.reverse_singleton]
  · exact fun b ih need => hstep1 .lamLin (toSkelToks b) 1 need rfl (ih need)
  · exact fun f a ihf iha need => hstep1 .appLin (toSkelToks f ++ toSkelToks a) 2 need rfl
      (h1 (toSkelToks f) (toSkelToks a) 1 1 need (ihf (need + 1)) (iha need))
  · exact fun b ih need => hstep1 .lamImp (toSkelToks b) 1 need rfl (ih need)
  · intro f s a ihf iha need
    cases s with
    | none =>
        exact hstep1 .appImpNone (toSkelToks f ++ toSkelToks a) 2 need rfl
          (h1 (toSkelToks f) (toSkelToks a) 1 1 need (ihf (need + 1)) (iha need))
    | some k =>
        exact hstep1 (.appImpSome k) (toSkelToks f ++ toSkelToks a) 2 need rfl
          (h1 (toSkelToks f) (toSkelToks a) 1 1 need (ihf (need + 1)) (iha need))
  · exact fun args b ihas ihb need =>
      hstep1 (.para args.length) (toSkelToksArgs args ++ toSkelToks b) (args.length + 1) need rfl
        (h1 (toSkelToksArgs args) (toSkelToks b) args.length 1 need (ihas (need + 1)) (ihb need))
  · exact fun b ih need => hstep1 .tLam (toSkelToks b) 1 need rfl (ih need)
  · exact fun f ih need => hstep1 .tApp (toSkelToks f) 1 need rfl (ih need)
  · intro need r s; simp [toSkelToksArgs]
  · intro k as ihas need r s
    rw [toSkelToksArgs_cons, toSkelTokArg, List.length_append, List.length_singleton,
      Nat.add_comm 1, Function.iterate_add_apply, List.append_assoc, List.singleton_append,
      List.length_cons, show need + (as.length + 1) = (need + as.length) + 1 by omega,
      Function.iterate_one, splitTokStep, SkelTok.arity, Nat.add_zero]
    rw [ihas need (.argInl k :: r) s]
    simp [List.append_assoc]
  · intro u as ihu ihas need r s
    rw [toSkelToksArgs_cons, toSkelTokArg, List.length_append, List.length_cons,
      Nat.add_comm ((toSkelToks u).length + 1), Function.iterate_add_apply, List.append_assoc,
      List.cons_append, List.length_cons,
      show need + (as.length + 1) = (need + as.length) + 1 by omega]
    have hst := hstep1 .argInr (toSkelToks u) 1 (need + as.length) rfl (ihu (need + as.length)) r
      (toSkelToksArgs as ++ s)
    rw [List.length_cons, List.cons_append] at hst
    rw [hst, ihas need _ s]
    simp [List.reverse_append, List.append_assoc]

/-- Word-level prefix subtree splitter: returns `pairWord (encTokList sub) (encTokList rest)`. -/
def splitSubtreeW (ts : Word) : Word :=
  let res := Nat.iterate splitTokStepW ts.length (pairWord [true] (pairWord [] ts))
  pairWord (revListW (fstWord (sndWord res))) (sndWord (sndWord res))

/-- `splitSubtreeW` splits a serialized `DLALSkel` from any suffix. -/
theorem splitSubtreeW_enc (s : DLALSkel) (suf : List SkelTok) :
    splitSubtreeW (encTokList (toSkelToks s ++ suf)) =
      pairWord (encTokList (toSkelToks s)) (encTokList suf) := by
  have hiter : ∀ n need revAcc rem,
      Nat.iterate splitTokStepW n (pairWord (encNat need) (pairWord (encTokList revAcc) (encTokList rem))) =
        let st := Nat.iterate splitTokStep n (need, revAcc, rem)
        pairWord (encNat st.1) (pairWord (encTokList st.2.1) (encTokList st.2.2)) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro _ _ _
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, splitTokStepW_enc]; exact ih _ _ _
  unfold splitSubtreeW
  have hge : (toSkelToks s).length ≤ (encTokList (toSkelToks s ++ suf)).length := by
    have h1 := encWordList_length_ge ((toSkelToks s ++ suf).map encTok)
    simp only [List.length_map, List.length_append] at h1
    change _ ≤ (encWordList ((toSkelToks s ++ suf).map encTok)).length; omega
  have hiter0 := hiter (encTokList (toSkelToks s ++ suf)).length 1 [] (toSkelToks s ++ suf)
  have hsplit : (encTokList (toSkelToks s ++ suf)).length =
      ((encTokList (toSkelToks s ++ suf)).length - (toSkelToks s).length) + (toSkelToks s).length := by omega
  have hrhs : Nat.iterate splitTokStep (encTokList (toSkelToks s ++ suf)).length (1, [], toSkelToks s ++ suf) =
      (0, (toSkelToks s).reverse, suf) := by
    rw [hsplit, Function.iterate_add_apply, splitTokStep_iter_all.1 s 0 [] suf, splitTokStep_zero]
    simp
  dsimp only at hiter0; rw [hrhs] at hiter0
  change pairWord (revListW (fstWord (sndWord (Nat.iterate splitTokStepW _
    (pairWord (encNat 1) (pairWord (encTokList []) (encTokList (toSkelToks s ++ suf))))))))
    (sndWord (sndWord (Nat.iterate splitTokStepW _
    (pairWord (encNat 1) (pairWord (encTokList []) (encTokList (toSkelToks s ++ suf))))))) = _
  rw [hiter0]; sdec [encTokList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]

/-- `splitSubtreeW` also splits a single `para` argument entry `toSkelTokArg x`. -/
theorem splitSubtreeW_arg_enc (x : Sum Nat DLALSkel) (suf : List SkelTok) :
    splitSubtreeW (encTokList (toSkelTokArg x ++ suf)) =
      pairWord (encTokList (toSkelTokArg x)) (encTokList suf) := by
  have hiter : ∀ n need revAcc rem,
      Nat.iterate splitTokStepW n (pairWord (encNat need) (pairWord (encTokList revAcc) (encTokList rem))) =
        let st := Nat.iterate splitTokStep n (need, revAcc, rem)
        pairWord (encNat st.1) (pairWord (encTokList st.2.1) (encTokList st.2.2)) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
        intro _ _ _
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, splitTokStepW_enc]; exact ih _ _ _
  have hbase : Nat.iterate splitTokStep (toSkelTokArg x).length (1, [], toSkelTokArg x ++ suf) =
      (0, (toSkelTokArg x).reverse, suf) := by
    have := splitTokStep_iter_all.2 [x] 0 [] suf
    simpa [toSkelToksArgs] using this
  unfold splitSubtreeW
  have hge : (toSkelTokArg x).length ≤ (encTokList (toSkelTokArg x ++ suf)).length := by
    have h1 := encWordList_length_ge ((toSkelTokArg x ++ suf).map encTok)
    simp only [List.length_map, List.length_append] at h1
    change _ ≤ (encWordList ((toSkelTokArg x ++ suf).map encTok)).length; omega
  have hiter0 := hiter (encTokList (toSkelTokArg x ++ suf)).length 1 [] (toSkelTokArg x ++ suf)
  have hsplit : (encTokList (toSkelTokArg x ++ suf)).length =
      ((encTokList (toSkelTokArg x ++ suf)).length - (toSkelTokArg x).length) + (toSkelTokArg x).length := by omega
  have hrhs : Nat.iterate splitTokStep (encTokList (toSkelTokArg x ++ suf)).length (1, [], toSkelTokArg x ++ suf) =
      (0, (toSkelTokArg x).reverse, suf) := by
    rw [hsplit, Function.iterate_add_apply, hbase, splitTokStep_zero]
  dsimp only at hiter0; rw [hrhs] at hiter0
  change pairWord (revListW (fstWord (sndWord (Nat.iterate splitTokStepW _
    (pairWord (encNat 1) (pairWord (encTokList []) (encTokList (toSkelTokArg x ++ suf))))))))
    (sndWord (sndWord (Nat.iterate splitTokStepW _
    (pairWord (encNat 1) (pairWord (encTokList []) (encTokList (toSkelTokArg x ++ suf))))))) = _
  rw [hiter0]; sdec [encTokList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]

private theorem splitTokStepW_len_inv (u acc : Word)
    (h : ∃ nd ra rm, acc = pairWord nd (pairWord ra rm) ∧
      nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length) :
    ∃ nd ra rm, splitTokStepW acc = pairWord nd (pairWord ra rm) ∧
      nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length := by
  rcases h with ⟨nd, ra, rm, rfl, hnd, hra⟩
  unfold splitTokStepW; sdec
  cases hnd0 : nd with
  | nil => exact ⟨[], ra, rm, by sdec [hnd0], by rw [hnd0] at hnd; exact hnd, hra⟩
  | cons nb nbs =>
      cases hrm0 : rm with
      | nil =>
          rw [hnd0] at hnd; rw [hrm0] at hnd hra
          exact ⟨nb :: nbs, ra, [], by sdec [hnd0, hrm0], hnd, hra⟩
      | cons rb rbs =>
          have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
          have hd4 := drop4W_length_le (fstWord (rb :: rbs))
          have har_le : (tokArityW (fstWord (rb :: rbs))).length ≤ (fstWord (rb :: rbs)).length + 2 := by
            dsimp only [tokArityW]; split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega
          rw [hnd0] at hnd; rw [hrm0] at hnd hra
          simp only [List.length_cons] at hnd hra hlt
          refine ⟨(nb :: nbs).tail ++ tokArityW (fstWord (rb :: rbs)),
            pairWord (fstWord (rb :: rbs)) ra, sndWord (rb :: rbs), by sdec, ?_, ?_⟩
          · simp only [List.length_append, List.length_tail, List.length_cons, Nat.add_sub_cancel]; omega
          · rw [pairWord_length]; omega

/-- `splitSubtreeW` combinator in `CorePolyTimeFn`. -/
theorem core_splitSubtree {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => splitSubtreeW (f x)) := by
  have hstep : CorePolyTimeFn splitTokStepW :=
    (core_iteBool (core_orBool (core_isNil_of core_fst) (core_isNil_of (core_snd_of core_snd))) core_id
      (core_pair (core_append (core_tailW_of core_fst) (core_tokArity (core_fst_of (core_snd_of core_snd))))
        (core_pair (core_pair (core_fst_of (core_snd_of core_snd)) (core_fst_of core_snd))
          (core_snd_of (core_snd_of core_snd))))).of_eq fun _ => rfl
  have hloop := core_iter_env core_id (core_pair (core_const [true]) (core_pair (core_const []) core_id))
    (core_comp hstep core_fst)
    (fun u acc => ∃ nd ra rm, acc = pairWord nd (pairWord ra rm) ∧
      nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length) 10 1
    (fun u => ⟨[true], [], u, rfl, Nat.le_refl _, by rw [List.length_nil, Nat.zero_add]⟩)
    (fun u acc h => by
      refine ⟨?_, splitTokStepW_len_inv u acc h⟩
      rcases h with ⟨nd, ra, rm, rfl, hnd, hra⟩
      rw [pairWord_length, pairWord_length, Nat.pow_one]; omega)
  have hbase : CorePolyTimeFn splitSubtreeW :=
    (core_pair (core_revList (core_fst_of (core_snd_of hloop))) (core_snd_of (core_snd_of hloop))).of_eq
      fun _ => rfl
  exact core_comp hbase hf

private def splitManyStepW (acc : Word) : Word :=
  let remM := fstWord acc
  let revItems := fstWord (sndWord acc)
  let r := sndWord (sndWord acc)
  if remM.isEmpty then acc
  else let sp := splitSubtreeW r; pairWord remM.tail (pairWord (pairWord (fstWord sp) revItems) (sndWord sp))

/-- Word-level multi-item splitter: returns `pairWord (encTokListList items) rest`. -/
def splitManySubtreesW (m rem : Word) : Word :=
  let res := Nat.iterate splitManyStepW m.length (pairWord m (pairWord [] rem))
  pairWord (revListW (fstWord (sndWord res))) (sndWord (sndWord res))

/-- `splitManySubtreesW` splits `args.length` consecutive `para` argument items. -/
theorem splitManySubtreesW_args_enc (args : List (Sum Nat DLALSkel)) (suf : List SkelTok) :
    splitManySubtreesW (encNat args.length) (encTokList (toSkelToksArgs args ++ suf)) =
      pairWord (encTokListList (args.map toSkelTokArg)) (encTokList suf) := by
  suffices ∀ (xs : List (Sum Nat DLALSkel)) (revItems : List (List SkelTok)),
      Nat.iterate splitManyStepW xs.length (pairWord (encNat xs.length) (pairWord (encTokListList revItems)
        (encTokList (toSkelToksArgs xs ++ suf)))) =
        pairWord [] (pairWord (encTokListList ((xs.map toSkelTokArg).reverse ++ revItems)) (encTokList suf)) by
    unfold splitManySubtreesW; dsimp only
    have h := this args []
    sdec at h
    have hlen : (encNat args.length).length = args.length := List.length_replicate
    rw [hlen]
    change pairWord (revListW (fstWord (sndWord (Nat.iterate splitManyStepW args.length
      (pairWord (encNat args.length) (pairWord (encTokListList []) (encTokList (toSkelToksArgs args ++ suf))))))))
      (sndWord (sndWord (Nat.iterate splitManyStepW args.length
      (pairWord (encNat args.length) (pairWord (encTokListList []) (encTokList (toSkelToksArgs args ++ suf))))))) = _
    rw [h]; sdec [encTokListList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]
  intro xs; induction xs with
  | nil => intro _; rfl
  | cons x tl ih =>
      intro revItems
      rw [List.length_cons, Function.iterate_succ_apply]
      have hst : splitManyStepW (pairWord (encNat (tl.length + 1))
          (pairWord (encTokListList revItems) (encTokList (toSkelToksArgs (x :: tl) ++ suf)))) =
          pairWord (encNat tl.length) (pairWord (encTokListList (toSkelTokArg x :: revItems))
            (encTokList (toSkelToksArgs tl ++ suf))) := by
        sdec [splitManyStepW, encNat, List.replicate_succ, toSkelToksArgs_cons, List.append_assoc,
          splitSubtreeW_arg_enc]
        rfl
      rw [hst, ih (toSkelTokArg x :: revItems)]
      sdec [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append]

/-- Bit-length bound for `splitSubtreeW`. -/
theorem splitSubtreeW_len_le (u : Word) :
    (fstWord (splitSubtreeW u)).length + (sndWord (splitSubtreeW u)).length ≤ u.length := by
  have hinv : ∀ n acc,
      (∃ nd ra rm : Word, acc = pairWord nd (pairWord ra rm) ∧
        nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length) →
      ∃ nd ra rm : Word, Nat.iterate splitTokStepW n acc = pairWord nd (pairWord ra rm) ∧
        nd.length + 3 * rm.length ≤ 1 + 3 * u.length ∧ ra.length + rm.length ≤ u.length := by
    intro n; induction n with
    | zero => intro acc h; exact h
    | succ n ih =>
        intro acc h
        rw [Function.iterate_succ_apply']
        exact splitTokStepW_len_inv u _ (ih acc h)
  rcases hinv u.length (pairWord [true] (pairWord [] u))
      ⟨[true], [], u, rfl, Nat.le_refl _, by rw [List.length_nil, Nat.zero_add]⟩ with
    ⟨nd, ra, rm, hres, _, hle⟩
  unfold splitSubtreeW; dsimp only; rw [hres]; sdec
  have hr := revListW_len_le ra; omega

/-- Strict suffix bit-length shrink of `splitSubtreeW` on non-empty words. -/
theorem splitSubtreeW_snd_lt {u : Word} (hu : u ≠ []) :
    (sndWord (splitSubtreeW u)).length + 1 ≤ u.length := by
  have hrm_le : ∀ acc, (sndWord (sndWord (splitTokStepW acc))).length ≤ (sndWord (sndWord acc)).length := by
    intro acc; dsimp only [splitTokStepW]; split_ifs
    · exact Nat.le_refl _
    · sdec [sndWord_length_le]
  have hrm_iter : ∀ n acc, (sndWord (sndWord (Nat.iterate splitTokStepW n acc))).length ≤
      (sndWord (sndWord acc)).length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih => intro acc; rw [Function.iterate_succ_apply']; exact Nat.le_trans (hrm_le _) (ih acc)
  cases hu0 : u with
  | nil => exact absurd hu0 hu
  | cons rb rbs =>
      unfold splitSubtreeW; dsimp only; rw [sndWord_pairWord]
      have h1 : (rb :: rbs).length = rbs.length + 1 := rfl
      rw [h1, Function.iterate_succ_apply]
      have hs0 : splitTokStepW (pairWord [true] (pairWord [] (rb :: rbs))) =
          pairWord (tokArityW (fstWord (rb :: rbs)))
            (pairWord (pairWord (fstWord (rb :: rbs)) []) (sndWord (rb :: rbs))) := by
        unfold splitTokStepW; sdec
      have hle1 := hrm_iter rbs.length (splitTokStepW (pairWord [true] (pairWord [] (rb :: rbs))))
      rw [hs0, sndWord_pairWord, sndWord_pairWord] at hle1
      rw [hs0]
      have hlt := pairWord_decomp_lt hu; rw [hu0] at hlt; omega

/-- `splitManySubtreesW` combinator in `CorePolyTimeFn`. -/
theorem core_splitManySubtrees {fm frem : Word → Word}
    (hm : CorePolyTimeFn fm) (hrem : CorePolyTimeFn frem) :
    CorePolyTimeFn (fun x => splitManySubtreesW (fm x) (frem x)) := by
  have hacc := core_fst
  have hremM := core_fst_of hacc
  have hrev := core_fst_of (core_snd_of hacc)
  have hr := core_snd_of (core_snd_of hacc)
  have hsp := core_splitSubtree hr
  have hstep : CorePolyTimeFn (fun p => splitManyStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hremM) hacc
      (core_pair (core_tailW_of hremM)
        (core_pair (core_pair (core_fst_of hsp) hrev) (core_snd_of hsp)))).of_eq fun p => by
      unfold splitManyStepW; rfl
  have hloop := core_iter_env (step := fun a _ => splitManyStepW a) core_fst
    (core_pair core_fst (core_pair (core_const []) core_snd)) hstep
    (fun u acc => ∃ remM ri r, acc = pairWord remM (pairWord ri r) ∧
      ri.length + 2 * r.length + remM.length ≤ 2 * (sndWord u).length + (fstWord u).length) 8 1
    (fun u => ⟨fstWord u, [], sndWord u, rfl, by rw [List.length_nil]; omega⟩)
    (fun u acc ⟨remM, ri, r, hacc, hlen⟩ => by
      subst hacc; have hfu := fstWord_length_le u; have hsu := sndWord_length_le u
      refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
      unfold splitManyStepW
      cases remM with
      | nil => exact ⟨[], ri, r, by sdec, hlen⟩
      | cons b bs =>
          have hsp := splitSubtreeW_len_le r
          refine ⟨bs, pairWord (fstWord (splitSubtreeW r)) ri, sndWord (splitSubtreeW r), by sdec, ?_⟩
          rw [pairWord_length]; sdec at hlen ⊢; omega)
  exact (core_comp (core_pair (core_revList (core_fst_of (core_snd_of hloop)))
    (core_snd_of (core_snd_of hloop))) (core_pair hm hrem)).of_eq fun x => by
      unfold splitManySubtreesW; rw [fstWord_pairWord, sndWord_pairWord]

/-! ## Section 2: Capture-Avoiding Depth-`0` Substitution & Shift Engines -/

/-- Linear skeleton renaming by `id` is the identity. -/
theorem renLinSkel_id_all :
    (∀ s : DLALSkel, renLinSkel id s = s) ∧
    (∀ as : List (Sum Nat DLALSkel), renLinSkelArgs id as = as) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro b ih
    have hl : liftRen 1 id = id := funext fun x => by cases x <;> rfl
    simp [renLinSkel, hl, ih]
  · intro f a ihf iha; simp [renLinSkel, ihf, iha]
  · intro b ih; simp [renLinSkel, ih]
  · intro f s a ihf _; simp [renLinSkel, ihf]
  · intro args b ihas _; simp [renLinSkel, ihas]
  · intro b ih; simp [renLinSkel, ih]
  · intro f ih; simp [renLinSkel, ih]
  · rfl
  · intro k as ihas; simp [renLinSkelArgs, ihas]
  · intro u as ihu ihas; simp [renLinSkelArgs, ihu, ihas]

private theorem renImpSkel_id_all :
    (∀ s : DLALSkel, renImpSkel id s = s) ∧
    (∀ as : List (Sum Nat DLALSkel), renImpSkelArgs id as = as) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro b ih; simp [renImpSkel, ih]
  · intro f a ihf iha; simp [renImpSkel, ihf, iha]
  · intro b ih
    have hl : liftRen 1 id = id := funext fun x => by cases x <;> rfl
    simp [renImpSkel, hl, ih]
  · intro f s a ihf _
    have hs : s.map id = s := by cases s <;> rfl
    simp [renImpSkel, ihf, hs]
  · intro args b ihas _; simp [renImpSkel, ihas]
  · intro b ih; simp [renImpSkel, ih]
  · intro f ih; simp [renImpSkel, ih]
  · rfl
  · intro k as ihas; simp [renImpSkelArgs, ihas]
  · intro u as ihu ihas; simp [renImpSkelArgs, ihu, ihas]

/-- Linear skeleton renaming composes functorially. -/
theorem renLinSkel_comp_all :
    (∀ (s : DLALSkel) (f g : Nat → Nat), renLinSkel f (renLinSkel g s) = renLinSkel (f ∘ g) s) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (f g : Nat → Nat),
      renLinSkelArgs f (renLinSkelArgs g as) = renLinSkelArgs (f ∘ g) as) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro b ih f g
    have hl : liftRen 1 f ∘ liftRen 1 g = liftRen 1 (f ∘ g) := funext fun x => by
      cases x with
      | zero => rfl
      | succ n => simp [liftRen]
    simp only [renLinSkel, ih, hl]
  · intro f a ihf iha r1 r2; simp [renLinSkel, ihf, iha]
  · intro b ih r1 r2; simp [renLinSkel, ih]
  · intro f s a ihf _ r1 r2; simp [renLinSkel, ihf]
  · intro args b ihas _ r1 r2; simp [renLinSkel, ihas]
  · intro b ih r1 r2; simp [renLinSkel, ih]
  · intro f ih r1 r2; simp [renLinSkel, ih]
  · intro _ _; rfl
  · intro k as ihas r1 r2; simp [renLinSkelArgs, ihas]
  · intro u as ihu ihas r1 r2; simp [renLinSkelArgs, ihu, ihas]

private theorem renImpSkel_comp_all :
    (∀ (s : DLALSkel) (f g : Nat → Nat), renImpSkel f (renImpSkel g s) = renImpSkel (f ∘ g) s) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (f g : Nat → Nat),
      renImpSkelArgs f (renImpSkelArgs g as) = renImpSkelArgs (f ∘ g) as) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro b ih r1 r2; simp [renImpSkel, ih]
  · intro f a ihf iha r1 r2; simp [renImpSkel, ihf, iha]
  · intro b ih f g
    have hl : liftRen 1 f ∘ liftRen 1 g = liftRen 1 (f ∘ g) := funext fun x => by
      cases x with
      | zero => rfl
      | succ n => simp [liftRen]
    simp only [renImpSkel, ih, hl]
  · intro f s a ihf _ r1 r2
    have hs : (s.map r2).map r1 = s.map (r1 ∘ r2) := by cases s <;> rfl
    simp [renImpSkel, ihf, hs]
  · intro args b ihas _ r1 r2; simp [renImpSkel, ihas]
  · intro b ih r1 r2; simp [renImpSkel, ih]
  · intro f ih r1 r2; simp [renImpSkel, ih]
  · intro _ _; rfl
  · intro k as ihas r1 r2; simp [renImpSkelArgs, ihas]
  · intro u as ihu ihas r1 r2; simp [renImpSkelArgs, ihu, ihas]

private theorem renLinSkel_renImpSkel_comm_all :
    (∀ (s : DLALSkel) (ρL ρI : Nat → Nat),
      renLinSkel ρL (renImpSkel ρI s) = renImpSkel ρI (renLinSkel ρL s)) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (ρL ρI : Nat → Nat),
      renLinSkelArgs ρL (renImpSkelArgs ρI as) = renImpSkelArgs ρI (renLinSkelArgs ρL as)) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _; rfl
  · intro b ih ρL ρI; simp [renLinSkel, renImpSkel, ih]
  · intro f a ihf iha ρL ρI; simp [renLinSkel, renImpSkel, ihf, iha]
  · intro b ih ρL ρI; simp [renLinSkel, renImpSkel, ih]
  · intro f s a ihf _ ρL ρI; simp [renLinSkel, renImpSkel, ihf]
  · intro args b ihas _ ρL ρI; simp [renLinSkel, renImpSkel, ihas]
  · intro b ih ρL ρI; simp [renLinSkel, renImpSkel, ih]
  · intro f ih ρL ρI; simp [renLinSkel, renImpSkel, ih]
  · intro _ _; rfl
  · intro k as ihas ρL ρI; simp [renLinSkelArgs, renImpSkelArgs, ihas]
  · intro u as ihu ihas ρL ρI; simp [renLinSkelArgs, renImpSkelArgs, ihu, ihas]

private def liftDualSubst (dL dI : Nat) (σ : Nat → DLALSkel) (i : Nat) : DLALSkel :=
  if i < dL then .var i
  else renImpSkel (· + dI) (renLinSkel (· + dL) (σ (i - dL)))

private theorem liftDualSubst_zero (σ : Nat → DLALSkel) : liftDualSubst 0 0 σ = σ := by
  funext i
  simp only [liftDualSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  have hr1 : (fun x : Nat => x) = id := rfl
  rw [hr1, renLinSkel_id_all.1, renImpSkel_id_all.1]

private theorem liftLinSkelSubst_liftDualSubst (dL dI : Nat) (σ : Nat → DLALSkel) :
    liftLinSkelSubst (liftDualSubst dL dI σ) = liftDualSubst (dL + 1) dI σ := by
  funext i
  cases i with
  | zero => simp [liftLinSkelSubst, liftDualSubst]
  | succ n =>
      simp only [liftLinSkelSubst, liftDualSubst]
      by_cases h : n < dL
      · have h1 : n + 1 < dL + 1 := by omega
        simp [h, h1, renLinSkel]
      · have h1 : ¬ n + 1 < dL + 1 := by omega
        simp only [h, ↓reduceIte, h1, Nat.add_sub_add_right]
        rw [renLinSkel_renImpSkel_comm_all.1, renLinSkel_comp_all.1]
        exact congrArg (fun ρ => renImpSkel (· + dI) (renLinSkel ρ (σ (n - dL))))
          (funext fun x => by dsimp only [Function.comp]; omega)

private theorem shiftImpInLinSkelSubst_liftDualSubst (dL dI : Nat) (σ : Nat → DLALSkel) :
    shiftImpInLinSkelSubst (liftDualSubst dL dI σ) = liftDualSubst dL (dI + 1) σ := by
  funext i
  simp only [shiftImpInLinSkelSubst, liftDualSubst]
  by_cases h : i < dL
  · simp [h, renImpSkel]
  · simp only [h, ↓reduceIte]
    rw [renImpSkel_comp_all.1]
    exact congrArg (fun ρ => renImpSkel ρ (renLinSkel (· + dL) (σ (i - dL))))
      (funext fun x => by dsimp only [Function.comp]; omega)

/-- Extensional congruence for `substLinSkel` and `substLinSkelArgs`. -/
theorem substLinSkel_congr_all :
    (∀ (s : DLALSkel) (σ₁ σ₂ : Nat → DLALSkel),
      (∀ i, σ₁ i = σ₂ i) → substLinSkel σ₁ s = substLinSkel σ₂ s) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (σ₁ σ₂ : Nat → DLALSkel),
      (∀ i, σ₁ i = σ₂ i) → substLinSkelArgs σ₁ as = substLinSkelArgs σ₂ as) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ₁ σ₂ h; exact h i
  · intro b ih σ₁ σ₂ h
    exact congrArg DLALSkel.lamLin (ih _ _ fun x => by
      cases x with
      | zero => rfl
      | succ n => simp [liftLinSkelSubst, h n])
  · intro f a ihf iha σ₁ σ₂ h; simp only [substLinSkel, ihf _ _ h, iha _ _ h]
  · intro b ih σ₁ σ₂ h
    exact congrArg DLALSkel.lamImp (ih _ _ fun x => by simp [shiftImpInLinSkelSubst, h x])
  · intro f s a ihf _ σ₁ σ₂ h; exact congrArg (fun x => DLALSkel.appImp x s a) (ihf _ _ h)
  · intro args b ihas _ σ₁ σ₂ h; exact congrArg (fun x => DLALSkel.para x b) (ihas _ _ h)
  · intro b ih σ₁ σ₂ h; exact congrArg DLALSkel.tLam (ih _ _ h)
  · intro f ih σ₁ σ₂ h; exact congrArg DLALSkel.tApp (ih _ _ h)
  · intro _ _ _; rfl
  · intro k as ihas σ₁ σ₂ h; exact congrArg (.inl k :: ·) (ihas _ _ h)
  · intro u as ihu ihas σ₁ σ₂ h; simp only [substLinSkelArgs, ihu _ _ h, ihas _ _ h]

private def pushChildDepthsLinW (d tok stk : Word) : Word :=
  if d.isEmpty then pushCopiesW (tokArityW tok) [] stk
  else
    let tg := take4W tok
    let dL := fstWord d
    let dI := sndWord d
    if (tg == encTag4 0) || (tg == encTag4 7) then stk
    else if tg == encTag4 1 then pairWord (pairWord (true :: dL) dI) stk
    else if tg == encTag4 2 then pairWord d (pairWord d stk)
    else if tg == encTag4 3 then pairWord (pairWord dL (true :: dI)) stk
    else if (tg == encTag4 4) || (tg == encTag4 5) then pairWord d (pairWord [] stk)
    else if tg == encTag4 6 then pushCopiesW (drop4W tok) d (pairWord [] stk)
    else pairWord d stk

private def pushChildDepthsLin : Option (Nat × Nat) → SkelTok → List (Option (Nat × Nat)) →
    List (Option (Nat × Nat))
  | none, tok, stk => List.replicate tok.arity none ++ stk
  | some _, .var _, stk => stk
  | some _, .argInl _, stk => stk
  | some (dL, dI), .lamLin, stk => some (dL + 1, dI) :: stk
  | some (dL, dI), .appLin, stk => some (dL, dI) :: some (dL, dI) :: stk
  | some (dL, dI), .lamImp, stk => some (dL, dI + 1) :: stk
  | some (dL, dI), .appImpNone, stk => some (dL, dI) :: none :: stk
  | some (dL, dI), .appImpSome _, stk => some (dL, dI) :: none :: stk
  | some (dL, dI), .para n, stk => List.replicate n (some (dL, dI)) ++ none :: stk
  | some (dL, dI), .argInr, stk => some (dL, dI) :: stk
  | some (dL, dI), .tLam, stk => some (dL, dI) :: stk
  | some (dL, dI), .tApp, stk => some (dL, dI) :: stk

private def encOptDepth : Option (Nat × Nat) → Word
  | none => []
  | some (dL, dI) => pairWord (encNat dL) (encNat dI)

private theorem encOptDepth_isEmpty (d : Option (Nat × Nat)) :
    (encOptDepth d).isEmpty = decide (d = none) := by
  cases d with
  | none => rfl
  | some _ => sdec [encOptDepth, pairWord_isEmpty_eq_false, reduceCtorEq, decide_false]

private theorem pushChildDepthsLinW_enc (d : Option (Nat × Nat)) (tok : SkelTok)
    (stk : List (Option (Nat × Nat))) :
    pushChildDepthsLinW (encOptDepth d) (encTok tok) (encWordList (stk.map encOptDepth)) =
      encWordList ((pushChildDepthsLin d tok stk).map encOptDepth) := by
  cases d with
  | none =>
      sdec [pushChildDepthsLinW, encOptDepth, pushChildDepthsLin, tokArityW_encTok, pushCopiesW_encWordList,
        List.map_append, List.map_replicate]
  | some p =>
      rcases p with ⟨dL, dI⟩
      unfold pushChildDepthsLinW pushChildDepthsLin
      sdec [encOptDepth, take4W_encTok, drop4W_encTok]
      cases tok with
      | var _ =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.true_or, ↓reduceIte]
      | argInl _ =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.false_or, ↓reduceIte]
      | lamLin =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, encOptDepth, encWordList_cons_eq, List.map_cons, encNat, List.replicate_succ]
      | lamImp =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, encOptDepth, encWordList_cons_eq, List.map_cons, encNat, List.replicate_succ]
      | appLin | argInr | tLam | tApp =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, encOptDepth, encWordList_cons_eq, List.map_cons]
      | appImpNone =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.or_self, Bool.true_or,
            Bool.false_eq_true, ↓reduceIte, encOptDepth, encWordList_cons_eq, List.map_cons]
      | appImpSome _ =>
          simp only [encTag4, tok_beq_simps, Bool.and_false, Bool.and_true, Bool.or_self, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, encOptDepth, encWordList_cons_eq, List.map_cons]
      | para n =>
          simp only [SkelTok.payload, encTag4, tok_beq_simps, Bool.and_false, Bool.and_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          rw [show pairWord [] (encWordList (stk.map encOptDepth)) =
            encWordList ((none :: stk).map encOptDepth) from rfl, pushCopiesW_encWordList]
          simp [encOptDepth, List.map_append, List.map_replicate]

private theorem core_pushChildDepthsLin {fd ftok fstk : Word → Word}
    (hd : CorePolyTimeFn fd) (htok : CorePolyTimeFn ftok) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushChildDepthsLinW (fd x) (ftok x) (fstk x)) := by
  have hdL := core_fst_of hd
  have hdI := core_snd_of hd
  exact (core_iteBool (core_isNil_of hd)
    (core_pushCopies (core_tokArity htok) (core_const []) hstk)
    (core_iteBool (core_orBool (core_tagEq htok 0) (core_tagEq htok 7)) hstk
      (core_iteBool (core_tagEq htok 1)
        (core_pair (core_pair (core_consBit_of hdL true) hdI) hstk)
        (core_iteBool (core_tagEq htok 2) (core_pair hd (core_pair hd hstk))
          (core_iteBool (core_tagEq htok 3)
            (core_pair (core_pair hdL (core_consBit_of hdI true)) hstk)
            (core_iteBool (core_orBool (core_tagEq htok 4) (core_tagEq htok 5))
              (core_pair hd (core_pair (core_const []) hstk))
              (core_iteBool (core_tagEq htok 6)
                (core_pushCopies (core_drop4_of htok) hd (core_pair (core_const []) hstk))
                (core_pair hd hstk)))))))).of_eq fun _ => rfl

/-- Bounds on stack list length and element length for `encWordList`. -/
def ValidDepthStk (maxCnt maxElem : Nat) (w : Word) : Prop :=
  ∃ ds : List Word, w = encWordList ds ∧ ds.length ≤ maxCnt ∧ ∀ d ∈ ds, d.length ≤ maxElem

/-- Bit-length bound for `ValidDepthStk`. -/
theorem validDepthStk_len_le {maxCnt maxElem : Nat} {w : Word}
    (hv : ValidDepthStk maxCnt maxElem w) : w.length ≤ maxCnt * (2 * maxElem + 3) := by
  rcases hv with ⟨ds, rfl, hlen, hmax⟩
  suffices ∀ xs : List Word, (∀ d ∈ xs, d.length ≤ maxElem) →
      (encWordList xs).length ≤ xs.length * (2 * maxElem + 3) by
    have h1 := this ds hmax
    have h2 := Nat.mul_le_mul_right (2 * maxElem + 3) hlen
    exact Nat.le_trans h1 h2
  intro xs; induction xs with
  | nil => intro _; exact Nat.zero_le _
  | cons d xs ih =>
      intro hd
      have h1 := hd d List.mem_cons_self
      have h2 := ih fun y hy => hd y (List.mem_cons_of_mem _ hy)
      simp only [encWordList_cons_eq, pairWord_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega

private theorem pushChildDepthsLinW_valid {maxCnt maxElem : Nat} {d tok stk : Word}
    (hd : d.length ≤ maxElem) (hstk : ValidDepthStk maxCnt maxElem stk) :
    ValidDepthStk (maxCnt + tok.length + 2) (maxElem + 3) (pushChildDepthsLinW d tok stk) := by
  rcases hstk with ⟨ds, rfl, hlen, hmax⟩
  have hn : ∀ (m : Word) (ds' : List Word), ds'.length ≤ maxCnt + 1 → (∀ x ∈ ds', x.length ≤ maxElem) →
      m.length ≤ tok.length + 1 → d.length ≤ maxElem →
      ValidDepthStk (maxCnt + tok.length + 2) (maxElem + 3) (pushCopiesW m d (encWordList ds')) := by
    intro m ds' hl hm hmt hd'
    rw [pushCopiesW_eq]
    refine ⟨List.replicate m.length d ++ ds', rfl,
      by simp [List.length_append, List.length_replicate]; omega, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx <;> [omega; exact Nat.le_trans (hm x hx) (by omega)]
  have hd4 := drop4W_length_le tok
  have hdp := pairWord_decomp_le d
  have h1 : (pairWord (true :: fstWord d) (sndWord d)).length ≤ maxElem + 3 := by
    rw [pairWord_length, List.length_cons]; omega
  have h2 : (pairWord (fstWord d) (true :: sndWord d)).length ≤ maxElem + 3 := by
    rw [pairWord_length, List.length_cons]; omega
  unfold pushChildDepthsLinW
  by_cases hd0 : d.isEmpty = true
  · simp only [hd0, ↓reduceIte]
    have hle : (tokArityW tok).length ≤ tok.length + 1 := by
      rcases tok with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · decide
      · cases b0 <;> decide
      · cases b0 <;> cases b1 <;> decide
      · cases b0 <;> cases b1 <;> cases b2 <;> decide
      · dsimp only [tokArityW, drop4W, List.tail_cons]
        split_ifs <;> simp only [List.length_nil, List.length_cons] <;> omega
    rw [pushCopiesW_eq]
    refine ⟨List.replicate (tokArityW tok).length [] ++ ds, rfl,
      by simp [List.length_append, List.length_replicate]; omega, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx <;> [exact Nat.zero_le _; exact Nat.le_trans (hmax x hx) (by omega)]
  · have hd0' : d.isEmpty = false := Bool.eq_false_iff.mpr hd0
    simp only [hd0', Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ⟨ds, rfl, by omega, fun x hx => Nat.le_trans (hmax x hx) (by omega)⟩
    · exact ⟨pairWord (true :: fstWord d) (sndWord d) :: ds, rfl, by simp; omega, fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx <;> [exact h1; exact Nat.le_trans (hmax x hx) (by omega)]⟩
    · exact ⟨d :: d :: ds, rfl, by simp; omega, fun x hx => by
        simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx <;>
          [omega; omega; exact Nat.le_trans (hmax x hx) (by omega)]⟩
    · exact ⟨pairWord (fstWord d) (true :: sndWord d) :: ds, rfl, by simp; omega, fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx <;> [exact h2; exact Nat.le_trans (hmax x hx) (by omega)]⟩
    · exact ⟨d :: [] :: ds, rfl, by simp; omega, fun x hx => by
        simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx <;>
          [omega; exact Nat.zero_le _; exact Nat.le_trans (hmax x hx) (by omega)]⟩
    · exact hn (drop4W tok) ([] :: ds) (by simp; omega)
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx <;> [exact Nat.zero_le _; exact hmax x hx])
        (by omega) hd
    · exact ⟨d :: ds, rfl, by simp; omega, fun x hx => by
        simp only [List.mem_cons] at hx; rcases hx with rfl | hx <;> [omega; exact Nat.le_trans (hmax x hx) (by omega)]⟩

private def mapActiveToksStepW (onTokW : Word → Word) (acc env : Word) : Word :=
  let stk := fstWord acc; let revAcc := fstWord (sndWord acc); let rem := sndWord (sndWord acc)
  if stk.isEmpty || rem.isEmpty then acc
  else
    let d := fstWord stk; let stk' := sndWord stk
    let tok := fstWord rem; let rem' := sndWord rem
    let outRev :=
      if d.isEmpty then pairWord tok revAcc
      else revAppendW (onTokW (pairWord (pairWord d tok) env)) revAcc
    pairWord (pushChildDepthsLinW d tok stk') (pairWord outRev rem')

/-- Generic `CorePolyTimeFn` dual-depth preorder mapper: `u = pairWord (pairWord env d0) ts`. -/
def mapActiveToksW (onTokW : Word → Word) (u : Word) : Word :=
  let env := fstWord (fstWord u); let d0 := sndWord (fstWord u); let ts := sndWord u
  revListW (fstWord (sndWord (Nat.iterate (fun a => mapActiveToksStepW onTokW a env) ts.length
    (pairWord (pairWord d0 []) (pairWord [] ts)))))

/-- Polynomial degree-step bound helper `x * (C * n ^ d) ≤ C * n ^ (d + 1)`. -/
theorem nat_mul_pow_succ_le' {x n d C : Nat} (hx : x ≤ n) :
    x * (C * n ^ d) ≤ C * n ^ (d + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm (n ^ d) n, Nat.mul_left_comm C n (n ^ d)]; exact Nat.mul_le_mul_right _ hx

private theorem core_mapActiveToksW (onTokW : Word → Word) (hon : CorePolyTimeFn onTokW) :
    CorePolyTimeFn (mapActiveToksW onTokW) := by
  rcases hon with ⟨won⟩
  let step : Word → Word → Word := fun acc envAll => mapActiveToksStepW onTokW acc (fstWord (fstWord envAll))
  have hacc := core_fst
  have henv := core_fst_of (core_fst_of core_snd)
  have hstk := core_fst_of hacc; have hra := core_fst_of (core_snd_of hacc)
  have hrm := core_snd_of (core_snd_of hacc); have hd := core_fst_of hstk
  have hstk' := core_snd_of hstk; have htok := core_fst_of hrm; have hrm' := core_snd_of hrm
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_orBool (core_isNil_of hstk) (core_isNil_of hrm)) hacc
      (core_pair (core_pushChildDepthsLin hd htok hstk')
        (core_pair
          (core_iteBool (core_isNil_of hd)
            (core_pair htok hra)
            (core_revAppend (core_comp ⟨won⟩ (core_pair (core_pair hd htok) henv)) hra))
          hrm'))).of_eq fun _ => rfl
  let M_c := won.coeff * (20 ^ won.deg) + 2
  have hloop := core_iter_env (step := step) core_snd
    (core_pair (core_pair (core_snd_of core_fst) (core_const [])) (core_pair (core_const []) core_snd)) hstep
    (fun u acc => ∃ stk ra rm, acc = pairWord stk (pairWord ra rm) ∧ rm.length ≤ (sndWord u).length ∧
      ValidDepthStk (1 + 2 * ((sndWord u).length - rm.length))
        ((sndWord (fstWord u)).length + 3 * ((sndWord u).length - rm.length)) stk ∧
      ra.length ≤ ((sndWord u).length - rm.length) * (M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2))
    (72 + 2 * M_c) (won.deg + 2)
    (fun u => ⟨pairWord (sndWord (fstWord u)) [], [], sndWord u, rfl, Nat.le_refl _,
      ⟨[sndWord (fstWord u)], rfl, by simp, fun x hx => by
        rw [List.mem_singleton.mp hx, Nat.sub_self, Nat.mul_zero, Nat.add_zero]⟩,
      by simp⟩)
    (fun u acc ⟨stk, ra, rm, hacc, hrm_le, hvs, hra_le⟩ => by
      subst hacc
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hfu := fstWord_length_le u; have hsu := sndWord_length_le u
      have henv_le : (fstWord (fstWord u)).length ≤ u.length := Nat.le_trans (fstWord_length_le _) hfu
      have hd0u : (sndWord (fstWord u)).length ≤ u.length := Nat.le_trans (sndWord_length_le _) hfu
      have h1d : 1 ≤ (u.length + 1) ^ won.deg := Nat.one_le_pow _ _ hn
      refine ⟨?_, ?_⟩
      · have hsl := validDepthStk_len_le hvs
        have hstk_le : stk.length ≤ 32 * (u.length + 1) ^ 2 := by
          have h1 : 1 + 2 * ((sndWord u).length - rm.length) ≤ 4 * (u.length + 1) := by omega
          have h2 : 2 * ((sndWord (fstWord u)).length + 3 * ((sndWord u).length - rm.length)) + 3 ≤
              8 * (u.length + 1) := by omega
          have h := Nat.le_trans hsl (Nat.mul_le_mul h1 h2)
          have h4 : 4 * (u.length + 1) * (8 * (u.length + 1)) = 32 * ((u.length + 1) * (u.length + 1)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (u.length + 1) 8, ← Nat.mul_assoc 4 8]
          rw [Nat.pow_succ, Nat.pow_one]; exact Nat.le_trans h h4.le
        have hpw2 : (u.length + 1) ^ 2 ≤ (u.length + 1) ^ (won.deg + 2) :=
          Nat.pow_le_pow_right hn (by omega)
        have hpw_ge1 : u.length + 1 ≤ (u.length + 1) ^ (won.deg + 2) :=
          Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
        have hlin : ra.length ≤ (M_c + 2) * (u.length + 1) ^ (won.deg + 2) := by
          have h2a : 2 * u.length + 2 ≤ 2 * (u.length + 1) * (u.length + 1) ^ won.deg := by
            have h2m := Nat.mul_le_mul_left (2 * (u.length + 1)) h1d
            rw [Nat.mul_one, Nat.mul_add] at h2m; exact h2m
          have h2b : M_c * (u.length + 1) ^ won.deg ≤ M_c * (u.length + 1) * (u.length + 1) ^ won.deg := by
            rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ hn
          have h2 : M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2 ≤
              (M_c + 2) * (u.length + 1) ^ (won.deg + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm _ (u.length + 1), ← Nat.mul_assoc,
              Nat.add_mul M_c 2, Nat.add_mul (M_c * (u.length + 1))]; omega
          have h3 := Nat.le_trans hra_le (Nat.mul_le_mul (show (sndWord u).length - rm.length ≤ u.length by omega) h2)
          exact Nat.le_trans h3 (nat_mul_pow_succ_le' (Nat.le_succ u.length))
        have h1p : 1 ≤ (u.length + 1) ^ (won.deg + 2) := Nat.one_le_pow _ _ hn
        have hrm_p : rm.length ≤ (u.length + 1) ^ (won.deg + 2) := Nat.le_trans (by omega) hpw_ge1
        have hstk_w := Nat.le_trans hstk_le (Nat.mul_le_mul_left 32 hpw2)
        have h72 : (72 + 2 * M_c) * (u.length + 1) ^ (won.deg + 2) =
            72 * (u.length + 1) ^ (won.deg + 2) + 2 * (M_c * (u.length + 1) ^ (won.deg + 2)) := by
          rw [Nat.add_mul 72 (2 * M_c), Nat.mul_assoc 2 M_c]
        have hm2 : (M_c + 2) * (u.length + 1) ^ (won.deg + 2) =
            M_c * (u.length + 1) ^ (won.deg + 2) + 2 * (u.length + 1) ^ (won.deg + 2) := Nat.add_mul _ _ _
        rw [hm2] at hlin
        rw [pairWord_length, pairWord_length, h72]; omega
      · dsimp only [step]; unfold mapActiveToksStepW; sdec
        cases hstk0 : stk with
        | nil => exact ⟨[], ra, rm, by sdec, hrm_le, by simpa only [hstk0] using hvs, hra_le⟩
        | cons sb sbs =>
            cases hrm0 : rm with
            | nil =>
                exact ⟨sb :: sbs, ra, [], by sdec, Nat.zero_le _,
                  by simpa only [hstk0, hrm0] using hvs, by simpa only [hrm0] using hra_le⟩
            | cons rb rbs =>
                rcases hvs with ⟨ds, hds_eq, hds_len, hds_max⟩
                cases ds with
                | nil => rw [hstk0] at hds_eq; simp [encWordList] at hds_eq
                | cons d ds' =>
                    have hpop : fstWord (sb :: sbs) = d ∧ sndWord (sb :: sbs) = encWordList ds' := by
                      rw [hstk0] at hds_eq; rw [hds_eq, encWordList]
                      exact ⟨fstWord_pairWord _ _, sndWord_pairWord _ _⟩
                    have hd_le : d.length ≤
                        (sndWord (fstWord u)).length + 3 * ((sndWord u).length - (rb :: rbs).length) := by
                      rw [hrm0] at hds_max; exact hds_max d List.mem_cons_self
                    have hds'_valid : ValidDepthStk (1 + 2 * ((sndWord u).length - (rb :: rbs).length))
                        ((sndWord (fstWord u)).length +
                          3 * ((sndWord u).length - (rb :: rbs).length)) (encWordList ds') := by
                      rw [hrm0] at hds_len hds_max
                      exact ⟨ds', rfl, by sdec at hds_len ⊢; omega, fun x hx => hds_max x (List.mem_cons_of_mem _ hx)⟩
                    have hrm_lt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
                    let tok := fstWord (rb :: rbs); let rm' := sndWord (rb :: rbs)
                    have hsub_inc : (sndWord u).length - rm'.length ≥
                        ((sndWord u).length - (rb :: rbs).length) + 1 := by
                      rw [hrm0] at hrm_le; dsimp only [rm']; omega
                    have hsub_tok : (sndWord u).length - rm'.length ≥
                        ((sndWord u).length - (rb :: rbs).length) + tok.length + 1 := by
                      rw [hrm0] at hrm_le; dsimp only [tok, rm']; omega
                    have hnext_v0 := pushChildDepthsLinW_valid (tok := tok) hd_le hds'_valid
                    have hnext_v : ValidDepthStk (1 + 2 * ((sndWord u).length - rm'.length))
                        ((sndWord (fstWord u)).length + 3 * ((sndWord u).length - rm'.length))
                        (pushChildDepthsLinW d tok (encWordList ds')) := by
                      rcases hnext_v0 with ⟨es, hes, hel, hem⟩
                      exact ⟨es, hes, by omega, fun x hx => Nat.le_trans (hem x hx) (by omega)⟩
                    refine ⟨pushChildDepthsLinW d tok (encWordList ds'), _, rm',
                      by sdec [hpop.1, hpop.2]; rfl, by rw [hrm0] at hrm_le; omega, hnext_v, ?_⟩
                    have htok_le : tok.length ≤ u.length := by dsimp only [tok]; rw [hrm0] at hrm_le; omega
                    have hinc : ((sndWord u).length - (rb :: rbs).length + 1) *
                        (M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2) ≤
                        ((sndWord u).length - rm'.length) * (M_c * (u.length + 1) ^ won.deg + 2 * u.length + 2) :=
                      Nat.mul_le_mul_right _ hsub_inc
                    rw [Nat.add_mul, Nat.one_mul] at hinc; rw [hrm0] at hra_le
                    split_ifs
                    · rw [pairWord_length]; dsimp only [tok] at htok_le; omega
                    · have harg_len :
                          (pairWord (pairWord d tok) (fstWord (fstWord u))).length + 1 ≤ 20 * (u.length + 1) := by
                        rw [pairWord_length, pairWord_length]; dsimp only [tok] at htok_le; omega
                      have hon_len : (onTokW (pairWord (pairWord d tok) (fstWord (fstWord u)))).length ≤
                          M_c * (u.length + 1) ^ won.deg := by
                        have h1 := won.len_le (pairWord (pairWord d tok) (fstWord (fstWord u)))
                        have h3 := Nat.mul_le_mul_left won.coeff (Nat.pow_le_pow_left harg_len won.deg)
                        rw [Nat.mul_pow, ← Nat.mul_assoc] at h3
                        dsimp only [M_c]; rw [Nat.add_mul]; omega
                      have hrev := revAppendW_len_le (onTokW (pairWord (pairWord d tok) (fstWord (fstWord u)))) ra
                      dsimp only [tok] at hrev hon_len ⊢; omega)
  exact (core_revList (core_fst_of (core_snd_of hloop))).of_eq fun _ => rfl

private def mapActiveStep (onTok : Nat → Nat → SkelTok → List SkelTok) :
    List (Option (Nat × Nat)) × List SkelTok × List SkelTok →
      List (Option (Nat × Nat)) × List SkelTok × List SkelTok
  | ([], revAcc, rem) => ([], revAcc, rem)
  | (stk, revAcc, []) => (stk, revAcc, [])
  | (d :: stk, revAcc, tok :: rem) =>
      let outRev := match d with
        | none => tok :: revAcc
        | some (dL, dI) => (onTok dL dI tok).reverse ++ revAcc
      (pushChildDepthsLin d tok stk, outRev, rem)

private theorem mapActiveStep_stop (onTok : Nat → Nat → SkelTok → List SkelTok) (n : Nat) (revAcc : List SkelTok) :
    Nat.iterate (mapActiveStep onTok) n ([], revAcc, []) = ([], revAcc, []) := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private theorem mapActiveToksW_iter_enc (onTok : Nat → Nat → SkelTok → List SkelTok) (onTokW : Word → Word)
    (env : Word)
    (hmatch : ∀ dL dI tk, onTokW (pairWord (pairWord (encOptDepth (some (dL, dI))) (encTok tk)) env) =
      encTokList (onTok dL dI tk))
    (stk0 : List (Option (Nat × Nat))) (rev0 rem0 : List SkelTok) (n : Nat) :
    let res := Nat.iterate (mapActiveStep onTok) n (stk0, rev0, rem0)
    Nat.iterate (fun a => mapActiveToksStepW onTokW a env) n
      (pairWord (encWordList (stk0.map encOptDepth)) (pairWord (encTokList rev0) (encTokList rem0))) =
      pairWord (encWordList (res.1.map encOptDepth)) (pairWord (encTokList res.2.1) (encTokList res.2.2)) := by
  have hstep : ∀ stk revAcc rem,
      mapActiveToksStepW onTokW
        (pairWord (encWordList (stk.map encOptDepth)) (pairWord (encTokList revAcc) (encTokList rem))) env =
        let st := mapActiveStep onTok (stk, revAcc, rem)
        pairWord (encWordList (st.1.map encOptDepth)) (pairWord (encTokList st.2.1) (encTokList st.2.2)) := by
    intro stk revAcc rem
    cases stk with
    | nil => sdec [mapActiveToksStepW, mapActiveStep, encWordList, List.map_nil]
    | cons d stk' =>
        cases rem with
        | nil => sdec [mapActiveToksStepW, mapActiveStep, encWordList, encTokList, List.map_nil,
            List.map_cons, encOptDepth_isEmpty, pairWord_isEmpty_eq_false]
        | cons tk rem' =>
            cases d with
            | none =>
                sdec [mapActiveToksStepW, mapActiveStep, encWordList, List.map_cons, encTokList_cons_eq,
                  pairWord_isEmpty_eq_false]
                change pairWord (pushChildDepthsLinW (encOptDepth none) (encTok tk)
                    (encWordList (stk'.map encOptDepth)))
                  (pairWord (pairWord (encTok tk) (encTokList revAcc)) (encTokList rem')) = _
                rw [pushChildDepthsLinW_enc]
            | some p =>
                rcases p with ⟨dL, dI⟩
                sdec [mapActiveToksStepW, mapActiveStep, encWordList, List.map_cons, encTokList_cons_eq,
                  encOptDepth_isEmpty, reduceCtorEq, decide_false, Bool.false_eq_true, pairWord_isEmpty_eq_false,
                  hmatch, revAppendW_encTokList]
                rw [show encOptDepth (some (dL, dI)) = pairWord (encNat dL) (encNat dI) from rfl] at *
                rw [← encOptDepth.eq_2, pushChildDepthsLinW_enc]
  induction n generalizing stk0 rev0 rem0 with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]; exact ih _ _ _

private theorem mapActiveToksW_all
    (onTok : Nat → Nat → SkelTok → List SkelTok)
    (fActive : Nat → Nat → DLALSkel → DLALSkel)
    (hvar : ∀ dL dI i, onTok dL dI (.var i) = toSkelToks (fActive dL dI (.var i)))
    (hlamLin : ∀ dL dI b, fActive dL dI (.lamLin b) = .lamLin (fActive (dL + 1) dI b) ∧
      onTok dL dI .lamLin = [.lamLin])
    (happLin : ∀ dL dI f a, fActive dL dI (.appLin f a) = .appLin (fActive dL dI f) (fActive dL dI a) ∧
      onTok dL dI .appLin = [.appLin])
    (hlamImp : ∀ dL dI b, fActive dL dI (.lamImp b) = .lamImp (fActive dL (dI + 1) b) ∧
      onTok dL dI .lamImp = [.lamImp])
    (happImpNone : ∀ dL dI f a, fActive dL dI (.appImp f none a) = .appImp (fActive dL dI f) none a ∧
      onTok dL dI .appImpNone = [.appImpNone])
    (happImpSome : ∀ dL dI f k a, ∃ k',
      fActive dL dI (.appImp f (some k) a) = .appImp (fActive dL dI f) (some k') a ∧
      onTok dL dI (.appImpSome k) = [.appImpSome k'])
    (hpara : ∀ dL dI args b, ∃ args',
      fActive dL dI (.para args b) = .para args' b ∧
      onTok dL dI (.para args.length) = [.para args'.length] ∧
      toSkelToksArgs args' = (args.flatMap fun
        | .inl k => onTok dL dI (.argInl k)
        | .inr u => onTok dL dI .argInr ++ toSkelToks (fActive dL dI u)))
    (htLam : ∀ dL dI b, fActive dL dI (.tLam b) = .tLam (fActive dL dI b) ∧ onTok dL dI .tLam = [.tLam])
    (htApp : ∀ dL dI f, fActive dL dI (.tApp f) = .tApp (fActive dL dI f) ∧ onTok dL dI .tApp = [.tApp]) :
    (∀ (s : DLALSkel) (d : Option (Nat × Nat)) (stk : List (Option (Nat × Nat))) (revAcc suf : List SkelTok),
      let resT := match d with | none => s | some (dL, dI) => fActive dL dI s
      Nat.iterate (mapActiveStep onTok) (toSkelToks s).length (d :: stk, revAcc, toSkelToks s ++ suf) =
        (stk, (toSkelToks resT).reverse ++ revAcc, suf)) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (d : Option (Nat × Nat)) (stk : List (Option (Nat × Nat)))
        (revAcc suf : List SkelTok),
      let outToks : List SkelTok := match d with
        | none => toSkelToksArgs as
        | some (dL, dI) => as.flatMap fun
            | .inl k => onTok dL dI (.argInl k)
            | .inr u => onTok dL dI .argInr ++ toSkelToks (fActive dL dI u)
      Nat.iterate (mapActiveStep onTok) (toSkelToksArgs as).length
          (List.replicate as.length d ++ stk, revAcc, toSkelToksArgs as ++ suf) =
        (stk, outToks.reverse ++ revAcc, suf)) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i d stk revAcc suf
    cases d with
    | none => simp [toSkelToks, mapActiveStep, pushChildDepthsLin, SkelTok.arity]
    | some p =>
        rcases p with ⟨dL, dI⟩
        simp [toSkelToks, mapActiveStep, pushChildDepthsLin, hvar dL dI i]
  · intro b ih d stk revAcc suf
    rw [toSkelToks, List.length_cons, Function.iterate_succ_apply, List.cons_append]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_one, List.singleton_append]
        rw [ih none stk (.lamLin :: revAcc) suf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        obtain ⟨hf, ho⟩ := hlamLin dL dI b
        simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
        rw [ih (some (dL + 1, dI)) stk (.lamLin :: revAcc) suf, hf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
  · intro f a ihf iha d stk revAcc suf
    rw [toSkelToks, List.length_cons, Function.iterate_succ_apply,
      List.cons_append, List.length_append, Nat.add_comm (toSkelToks f).length (toSkelToks a).length,
      Function.iterate_add_apply, List.append_assoc]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_succ, List.replicate_zero,
          List.cons_append, List.nil_append]
        rw [ihf none (none :: stk) (.appLin :: revAcc) (toSkelToks a ++ suf), iha none stk _ suf]
        simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        obtain ⟨hf, ho⟩ := happLin dL dI f a
        simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
        rw [ihf (some (dL, dI)) (some (dL, dI) :: stk) (.appLin :: revAcc) (toSkelToks a ++ suf),
          iha (some (dL, dI)) stk _ suf, hf]
        simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro b ih d stk revAcc suf
    rw [toSkelToks, List.length_cons, Function.iterate_succ_apply, List.cons_append]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_one, List.singleton_append]
        rw [ih none stk (.lamImp :: revAcc) suf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        obtain ⟨hf, ho⟩ := hlamImp dL dI b
        simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
        rw [ih (some (dL, dI + 1)) stk (.lamImp :: revAcc) suf, hf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
  · intro f s a ihf iha d stk revAcc suf
    cases s with
    | none =>
        rw [toSkelToks, List.length_cons, Function.iterate_succ_apply,
          List.cons_append, List.length_append, Nat.add_comm (toSkelToks f).length (toSkelToks a).length,
          Function.iterate_add_apply, List.append_assoc]
        cases d with
        | none =>
            simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_succ, List.replicate_zero,
              List.cons_append, List.nil_append]
            rw [ihf none (none :: stk) (.appImpNone :: revAcc) (toSkelToks a ++ suf), iha none stk _ suf]
            simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
        | some p =>
            rcases p with ⟨dL, dI⟩
            obtain ⟨hf, ho⟩ := happImpNone dL dI f a
            simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
            rw [ihf (some (dL, dI)) (none :: stk) (.appImpNone :: revAcc) (toSkelToks a ++ suf),
              iha none stk _ suf, hf]
            simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
    | some k =>
        rw [toSkelToks, List.length_cons, Function.iterate_succ_apply,
          List.cons_append, List.length_append, Nat.add_comm (toSkelToks f).length (toSkelToks a).length,
          Function.iterate_add_apply, List.append_assoc]
        cases d with
        | none =>
            simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_succ, List.replicate_zero,
              List.cons_append, List.nil_append]
            rw [ihf none (none :: stk) (.appImpSome k :: revAcc) (toSkelToks a ++ suf), iha none stk _ suf]
            simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
        | some p =>
            rcases p with ⟨dL, dI⟩
            obtain ⟨k', hf, ho⟩ := happImpSome dL dI f k a
            simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
            rw [ihf (some (dL, dI)) (none :: stk) (.appImpSome k' :: revAcc) (toSkelToks a ++ suf),
              iha none stk _ suf, hf]
            simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro args b ihas ihb d stk revAcc suf
    rw [toSkelToks, List.length_cons, Function.iterate_succ_apply,
      List.cons_append, List.length_append, Nat.add_comm (toSkelToksArgs args).length (toSkelToks b).length,
      Function.iterate_add_apply, List.append_assoc]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_add, List.replicate_one,
          List.append_assoc, List.singleton_append]
        rw [ihas none (none :: stk) (.para args.length :: revAcc) (toSkelToks b ++ suf), ihb none stk _ suf]
        simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        obtain ⟨args', hf, ho, hasEq⟩ := hpara dL dI args b
        simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
        rw [ihas (some (dL, dI)) (none :: stk) (.para args'.length :: revAcc) (toSkelToks b ++ suf),
          ihb none stk _ suf, hf]
        dsimp only; rw [← hasEq]; simp [toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro b ih d stk revAcc suf
    rw [toSkelToks, List.length_cons, Function.iterate_succ_apply, List.cons_append]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_one, List.singleton_append]
        rw [ih none stk (.tLam :: revAcc) suf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        obtain ⟨hf, ho⟩ := htLam dL dI b
        simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
        rw [ih (some (dL, dI)) stk (.tLam :: revAcc) suf, hf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
  · intro f ih d stk revAcc suf
    rw [toSkelToks, List.length_cons, Function.iterate_succ_apply, List.cons_append]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_one, List.singleton_append]
        rw [ih none stk (.tApp :: revAcc) suf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        obtain ⟨hf, ho⟩ := htApp dL dI f
        simp only [mapActiveStep, ho, List.reverse_singleton, List.singleton_append, pushChildDepthsLin]
        rw [ih (some (dL, dI)) stk (.tApp :: revAcc) suf, hf]
        simp [toSkelToks, List.reverse_cons, List.append_assoc]
  · intro d stk revAcc suf
    cases d <;> simp [toSkelToksArgs]
  · intro k as ihas d stk revAcc suf
    rw [toSkelToksArgs_cons, toSkelTokArg, List.length_append, List.length_singleton,
      Nat.add_comm 1, Function.iterate_succ_apply, List.append_assoc, List.singleton_append,
      List.length_cons, List.replicate_succ, List.cons_append]
    cases d with
    | none =>
        change (mapActiveStep onTok)^[(toSkelToksArgs as).length]
          (mapActiveStep onTok (none :: (List.replicate as.length none ++ stk), revAcc,
            .argInl k :: (toSkelToksArgs as ++ suf))) = _
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity, List.replicate_zero, List.nil_append]
        rw [ihas none stk (.argInl k :: revAcc) suf]
        simp [List.reverse_cons, List.append_assoc]
    | some p =>
        rcases p with ⟨dL, dI⟩
        change (mapActiveStep onTok)^[(toSkelToksArgs as).length]
          (mapActiveStep onTok (some (dL, dI) :: (List.replicate as.length (some (dL, dI)) ++ stk), revAcc,
            .argInl k :: (toSkelToksArgs as ++ suf))) = _
        simp only [mapActiveStep, pushChildDepthsLin]
        rw [ihas (some (dL, dI)) stk ((onTok dL dI (.argInl k)).reverse ++ revAcc) suf]
        simp [List.flatMap_cons, List.reverse_append, List.append_assoc]
  · intro u as ihu ihas d stk revAcc suf
    rw [toSkelToksArgs_cons, toSkelTokArg, List.length_append, List.length_cons,
      Nat.add_comm ((toSkelToks u).length + 1), Function.iterate_add_apply, Function.iterate_succ_apply,
      List.append_assoc, List.cons_append, List.length_cons, List.replicate_succ, List.cons_append]
    cases d with
    | none =>
        simp only [mapActiveStep, pushChildDepthsLin, SkelTok.arity]
        change (mapActiveStep onTok)^[(toSkelToksArgs as).length]
          ((mapActiveStep onTok)^[(toSkelToks u).length]
            (none :: (List.replicate as.length none ++ stk), .argInr :: revAcc,
              toSkelToks u ++ (toSkelToksArgs as ++ suf))) = _
        rw [ihu none (List.replicate as.length none ++ stk) (.argInr :: revAcc) (toSkelToksArgs as ++ suf),
          ihas none stk _ suf]
        simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
    | some p =>
        rcases p with ⟨dL, dI⟩
        simp only [mapActiveStep, pushChildDepthsLin]
        change (mapActiveStep onTok)^[(toSkelToksArgs as).length]
          ((mapActiveStep onTok)^[(toSkelToks u).length]
            (some (dL, dI) :: (List.replicate as.length (some (dL, dI)) ++ stk),
              (onTok dL dI .argInr).reverse ++ revAcc, toSkelToks u ++ (toSkelToksArgs as ++ suf))) = _
        rw [ihu (some (dL, dI)) (List.replicate as.length (some (dL, dI)) ++ stk)
            ((onTok dL dI .argInr).reverse ++ revAcc) (toSkelToksArgs as ++ suf),
          ihas (some (dL, dI)) stk _ suf]
        simp only [List.flatMap_cons, List.reverse_append, List.append_assoc]

private theorem mapActiveToksW_run_enc
    (onTok : Nat → Nat → SkelTok → List SkelTok) (onTokW : Word → Word)
    (env : Word)
    (hmatch : ∀ dL dI tk, onTokW (pairWord (pairWord (encOptDepth (some (dL, dI))) (encTok tk)) env) =
      encTokList (onTok dL dI tk))
    (fActive : Nat → Nat → DLALSkel → DLALSkel)
    (hvar : ∀ dL dI i, onTok dL dI (.var i) = toSkelToks (fActive dL dI (.var i)))
    (hlamLin : ∀ dL dI b, fActive dL dI (.lamLin b) = .lamLin (fActive (dL + 1) dI b) ∧
      onTok dL dI .lamLin = [.lamLin])
    (happLin : ∀ dL dI f a, fActive dL dI (.appLin f a) = .appLin (fActive dL dI f) (fActive dL dI a) ∧
      onTok dL dI .appLin = [.appLin])
    (hlamImp : ∀ dL dI b, fActive dL dI (.lamImp b) = .lamImp (fActive dL (dI + 1) b) ∧
      onTok dL dI .lamImp = [.lamImp])
    (happImpNone : ∀ dL dI f a, fActive dL dI (.appImp f none a) = .appImp (fActive dL dI f) none a ∧
      onTok dL dI .appImpNone = [.appImpNone])
    (happImpSome : ∀ dL dI f k a, ∃ k',
      fActive dL dI (.appImp f (some k) a) = .appImp (fActive dL dI f) (some k') a ∧
      onTok dL dI (.appImpSome k) = [.appImpSome k'])
    (hpara : ∀ dL dI args b, ∃ args',
      fActive dL dI (.para args b) = .para args' b ∧
      onTok dL dI (.para args.length) = [.para args'.length] ∧
      toSkelToksArgs args' = (args.flatMap fun
        | .inl k => onTok dL dI (.argInl k)
        | .inr u => onTok dL dI .argInr ++ toSkelToks (fActive dL dI u)))
    (htLam : ∀ dL dI b, fActive dL dI (.tLam b) = .tLam (fActive dL dI b) ∧ onTok dL dI .tLam = [.tLam])
    (htApp : ∀ dL dI f, fActive dL dI (.tApp f) = .tApp (fActive dL dI f) ∧ onTok dL dI .tApp = [.tApp])
    (dL0 dI0 : Nat) (s : DLALSkel) :
    mapActiveToksW onTokW (pairWord (pairWord env (encOptDepth (some (dL0, dI0)))) (encTokList (toSkelToks s))) =
      encTokList (toSkelToks (fActive dL0 dI0 s)) := by
  have hall := (mapActiveToksW_all onTok fActive
    hvar hlamLin happLin hlamImp happImpNone happImpSome hpara htLam htApp).1 s (some (dL0, dI0)) [] [] []
  sdec at hall
  have hiter := mapActiveToksW_iter_enc onTok onTokW env hmatch [some (dL0, dI0)] [] (toSkelToks s)
    (encTokList (toSkelToks s)).length
  have hge : (toSkelToks s).length ≤ (encTokList (toSkelToks s)).length := by
    simpa only [encTokList, List.length_map] using encWordList_length_ge ((toSkelToks s).map encTok)
  have hsplit : (encTokList (toSkelToks s)).length =
      ((encTokList (toSkelToks s)).length - (toSkelToks s).length) + (toSkelToks s).length := by omega
  unfold mapActiveToksW; sdec
  change revListW (fstWord (sndWord (Nat.iterate (fun a => mapActiveToksStepW onTokW a env)
    (encTokList (toSkelToks s)).length (pairWord (encWordList ([some (dL0, dI0)].map encOptDepth))
      (pairWord (encTokList []) (encTokList (toSkelToks s))))))) = _
  rw [hiter, hsplit, Function.iterate_add_apply, hall, mapActiveStep_stop]
  sdec [encTokList, revListW_encWordList, ← List.map_reverse, List.reverse_reverse]

private def onTokRenLinW (p : Word) : Word :=
  let dL := fstWord (fstWord (fstWord p))
  let tok := sndWord (fstWord p)
  let sh := sndWord p
  let outTok :=
    if take4W tok == encTag4 0 then
      let i := drop4W tok
      encTag4 0 ++ (if ltNatW i dL then i else i ++ sh)
    else tok
  pairWord outTok []

private theorem take4_beq_true {t : SkelTok} {k : Nat} (h : t.tag = min k 10) :
    (take4W (encTok t) == encTag4 k) = true := by
  rw [take4_beq]; exact decide_eq_true h

/-- Word-level depth-`0` linear shift `renLinSkel (liftRen dL0 (· + sh))`. -/
def shiftLinTokW (dL0 sh ts : Word) : Word :=
  mapActiveToksW onTokRenLinW (pairWord (pairWord sh (pairWord dL0 [])) ts)

/-- `shiftLinTokW` combinator in `CorePolyTimeFn`. -/
theorem core_shiftLinTokW {fd fsh fts : Word → Word}
    (hd : CorePolyTimeFn fd) (hsh : CorePolyTimeFn fsh) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => shiftLinTokW (fd x) (fsh x) (fts x)) := by
  have hdL := core_fst_of (core_fst_of core_fst)
  have htok := core_snd_of core_fst
  have hshW := core_snd
  have hi := core_drop4_of htok
  have hon : CorePolyTimeFn onTokRenLinW :=
    (core_pair (core_iteBool (core_tagEq htok 0)
      (core_append (core_const (encTag4 0)) (core_iteBool (core_ltNat hi hdL) hi (core_append hi hshW)))
      htok) (core_const [])).of_eq fun _ => rfl
  exact (core_comp (core_mapActiveToksW onTokRenLinW hon)
    (core_pair (core_pair hsh (core_pair hd (core_const []))) hts)).of_eq fun _ => rfl

/-- `shiftLinTokW` realizes `renLinSkel (liftRen dL0 (· + sh))` on encoded terms. -/
theorem shiftLinTokW_enc (dL0 sh : Nat) (s : DLALSkel) :
    shiftLinTokW (encNat dL0) (encNat sh) (encTokList (toSkelToks s)) =
      encTokList (toSkelToks (renLinSkel (liftRen dL0 (· + sh)) s)) := by
  let onTok : Nat → Nat → SkelTok → List SkelTok := fun dL _ tk =>
    match tk with
    | .var i => [.var (liftRen dL (· + sh) i)]
    | _ => [tk]
  let fAct : Nat → Nat → DLALSkel → DLALSkel := fun dL _ u => renLinSkel (liftRen dL (· + sh)) u
  have hlift : ∀ dL, liftRen 1 (liftRen dL (· + sh)) = liftRen (dL + 1) (· + sh) := fun dL =>
    funext fun x => by
      cases x with
      | zero => simp [liftRen]
      | succ n =>
          simp only [liftRen]
          split_ifs with h1 h2 h3 <;> omega
  refine mapActiveToksW_run_enc onTok onTokRenLinW (encNat sh)
    (fun dL _ tk => by
      dsimp only [onTokRenLinW, encOptDepth]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases tk with
      | var i =>
          rw [take4_beq_true rfl, drop4W_encTok, ltNatW_encNat]
          simp only [SkelTok.payload, ↓reduceIte]
          by_cases h : i < dL
          · simp only [onTok, liftRen, h, decide_true, ↓reduceIte, encTokList, encWordList, encTok,
              SkelTok.tag, SkelTok.payload, List.map_cons, List.map_nil]
          · simp only [onTok, liftRen, h, decide_false, Bool.false_eq_true, ↓reduceIte, encTokList, encWordList,
              encTok, SkelTok.tag, SkelTok.payload, encNat_add, List.map_cons, List.map_nil]
            rw [show i + sh = i - dL + sh + dL by omega]
      | lamLin | appLin | lamImp | appImpNone | appImpSome _ | para _ | argInl _ | argInr | tLam | tApp =>
          rw [take4_beq_false (by simp [SkelTok.tag])]; rfl)
    fAct
    (fun _ _ _ => rfl)
    (fun dL _ b => ⟨by simp [fAct, renLinSkel, hlift dL], rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ k _ => ⟨k, rfl, rfl⟩)
    (fun dL _ args b => by
      refine ⟨renLinSkelArgs (liftRen dL (· + sh)) args, rfl, ?_, ?_⟩
      · have hlen : args.length = (renLinSkelArgs (liftRen dL (· + sh)) args).length := by
          induction args with | nil => rfl | cons x xs ih => cases x <;> simp [renLinSkelArgs, ih]
        simp [onTok, hlen]
      · induction args with
        | nil => rfl
        | cons x xs ih =>
            cases x with
            | inl k => simp only [renLinSkelArgs, toSkelToksArgs_cons, toSkelTokArg, List.flatMap_cons, onTok, ih]
            | inr u =>
                simp only [renLinSkelArgs, toSkelToksArgs_cons, toSkelTokArg, List.flatMap_cons]
                rw [ih]; simp [onTok, fAct])
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    dL0 0 s

private def onTokRenImpW (p : Word) : Word :=
  let dI := sndWord (fstWord (fstWord p))
  let tok := sndWord (fstWord p)
  let sh := sndWord p
  let tg := take4W tok
  let outTok :=
    if (tg == encTag4 5) || (tg == encTag4 7) then
      let k := drop4W tok
      tg ++ (if ltNatW k dI then k else k ++ sh)
    else tok
  pairWord outTok []

/-- Word-level depth-`0` intuitionistic shift `renImpSkel (liftRen dI0 (· + sh))`. -/
def shiftImpTokW (dI0 sh ts : Word) : Word :=
  mapActiveToksW onTokRenImpW (pairWord (pairWord sh (pairWord [] dI0)) ts)

private theorem core_shiftImpTokW {fd fsh fts : Word → Word}
    (hd : CorePolyTimeFn fd) (hsh : CorePolyTimeFn fsh) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => shiftImpTokW (fd x) (fsh x) (fts x)) := by
  have hdI := core_snd_of (core_fst_of core_fst)
  have htok := core_snd_of core_fst
  have hshW := core_snd
  have hk := core_drop4_of htok
  have hon : CorePolyTimeFn onTokRenImpW :=
    (core_pair (core_iteBool (core_orBool (core_tagEq htok 5) (core_tagEq htok 7))
      (core_append (core_take4_of htok) (core_iteBool (core_ltNat hk hdI) hk (core_append hk hshW)))
      htok) (core_const [])).of_eq fun _ => rfl
  exact (core_comp (core_mapActiveToksW onTokRenImpW hon)
    (core_pair (core_pair hsh (core_pair (core_const []) hd)) hts)).of_eq fun _ => rfl

private theorem shiftImpTokW_enc (dI0 sh : Nat) (s : DLALSkel) :
    shiftImpTokW (encNat dI0) (encNat sh) (encTokList (toSkelToks s)) =
      encTokList (toSkelToks (renImpSkel (liftRen dI0 (· + sh)) s)) := by
  let onTok : Nat → Nat → SkelTok → List SkelTok := fun _ dI tk =>
    match tk with
    | .appImpSome k => [.appImpSome (liftRen dI (· + sh) k)]
    | .argInl k => [.argInl (liftRen dI (· + sh) k)]
    | _ => [tk]
  let fAct : Nat → Nat → DLALSkel → DLALSkel := fun _ dI u => renImpSkel (liftRen dI (· + sh)) u
  have hlift : ∀ dI, liftRen 1 (liftRen dI (· + sh)) = liftRen (dI + 1) (· + sh) := fun dI =>
    funext fun x => by
      cases x with
      | zero => simp [liftRen]
      | succ n =>
          simp only [liftRen]
          split_ifs with h1 h2 h3 <;> omega
  refine mapActiveToksW_run_enc onTok onTokRenImpW (encNat sh)
    (fun _ dI tk => by
      dsimp only [onTokRenImpW, encOptDepth]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases tk with
      | appImpSome k =>
          rw [take4_beq_true rfl, take4W_encTok, drop4W_encTok, ltNatW_encNat]
          simp only [SkelTok.tag, SkelTok.payload, Bool.true_or, ↓reduceIte]
          by_cases h : k < dI
          · simp only [onTok, liftRen, h, decide_true, ↓reduceIte, encTokList, encWordList, encTok,
              SkelTok.tag, SkelTok.payload, List.map_cons, List.map_nil]
          · simp only [onTok, liftRen, h, decide_false, Bool.false_eq_true, ↓reduceIte, encTokList, encWordList,
              encTok, SkelTok.tag, SkelTok.payload, encNat_add, List.map_cons, List.map_nil]
            rw [show k + sh = k - dI + sh + dI by omega]
      | argInl k =>
          rw [take4_beq_false (by simp [SkelTok.tag]), take4_beq_true rfl, take4W_encTok, drop4W_encTok, ltNatW_encNat]
          simp only [SkelTok.tag, SkelTok.payload, Bool.false_or, ↓reduceIte]
          by_cases h : k < dI
          · simp only [onTok, liftRen, h, decide_true, ↓reduceIte, encTokList, encWordList, encTok,
              SkelTok.tag, SkelTok.payload, List.map_cons, List.map_nil]
          · simp only [onTok, liftRen, h, decide_false, Bool.false_eq_true, ↓reduceIte, encTokList, encWordList,
              encTok, SkelTok.tag, SkelTok.payload, encNat_add, List.map_cons, List.map_nil]
            rw [show k + sh = k - dI + sh + dI by omega]
      | var _ | lamLin | appLin | lamImp | appImpNone | para _ | argInr | tLam | tApp =>
          rw [take4_beq_false (by simp [SkelTok.tag]), take4_beq_false (by simp [SkelTok.tag])]; rfl)
    fAct
    (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ dI b => ⟨by simp [fAct, renImpSkel, hlift dI], rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ dI _ k _ => ⟨liftRen dI (· + sh) k, rfl, rfl⟩)
    (fun _ dI args b => by
      refine ⟨renImpSkelArgs (liftRen dI (· + sh)) args, rfl, ?_, ?_⟩
      · have hlen : args.length = (renImpSkelArgs (liftRen dI (· + sh)) args).length := by
          induction args with | nil => rfl | cons x xs ih => cases x <;> simp [renImpSkelArgs, ih]
        simp [onTok, hlen]
      · induction args with
        | nil => rfl
        | cons x xs ih =>
            cases x with
            | inl k => simp only [renImpSkelArgs, toSkelToksArgs_cons, toSkelTokArg, List.flatMap_cons, onTok, ih]
            | inr u =>
                simp only [renImpSkelArgs, toSkelToksArgs_cons, toSkelTokArg, List.flatMap_cons]
                rw [ih]; simp [onTok, fAct])
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    0 dI0 s

private def onTokSubstLinWinW (p : Word) : Word :=
  let d := fstWord (fstWord p)
  let dL := fstWord d; let dI := sndWord d
  let tok := sndWord (fstWord p)
  let env := sndWord p
  let skip := fstWord env
  let vals := fstWord (sndWord env)
  let drop := fstWord (sndWord (sndWord env))
  let shOut := sndWord (sndWord (sndWord env))
  if take4W tok == encTag4 0 then
    let i := drop4W tok
    if ltNatW i dL then pairWord tok []
    else
      let x := subNatW i dL
      if ltNatW x skip then pairWord tok []
      else
        let xs := subNatW x skip
        if ltNatW xs drop then
          let v := nthListW xs vals
          shiftImpTokW [] dI (shiftLinTokW [] dL (if v.isEmpty then pairWord (encTag4 0) [] else v))
        else pairWord (encTag4 0 ++ dL ++ shOut ++ subNatW xs drop) []
  else pairWord tok []

/-- Word-level windowed parallel linear substitution `substLinWinTokW skip vals drop shOut ts`. -/
def substLinWinTokW (skip vals drop shOut ts : Word) : Word :=
  mapActiveToksW onTokSubstLinWinW
    (pairWord (pairWord (pairWord skip (pairWord vals (pairWord drop shOut))) (pairWord [] [])) ts)

/-- `substLinWinTokW` combinator in `CorePolyTimeFn`. -/
theorem core_substLinWinTokW {fsk fvs fdr fsh fts : Word → Word}
    (hsk : CorePolyTimeFn fsk) (hvs : CorePolyTimeFn fvs) (hdr : CorePolyTimeFn fdr)
    (hsh : CorePolyTimeFn fsh) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => substLinWinTokW (fsk x) (fvs x) (fdr x) (fsh x) (fts x)) := by
  have hd := core_fst_of core_fst
  have hdL := core_fst_of hd; have hdI := core_snd_of hd
  have htok := core_snd_of core_fst
  have henv := core_snd
  have hskW := core_fst_of henv
  have hvsW := core_fst_of (core_snd_of henv)
  have hdrW := core_fst_of (core_snd_of (core_snd_of henv))
  have hshW := core_snd_of (core_snd_of (core_snd_of henv))
  have hi := core_drop4_of htok
  have hx := core_subNat hi hdL
  have hxs := core_subNat hx hskW
  have hv := core_nthList hxs hvsW
  have hvDef := core_iteBool (core_isNil_of hv) (core_const (pairWord (encTag4 0) [])) hv
  have hon : CorePolyTimeFn onTokSubstLinWinW :=
    (core_iteBool (core_tagEq htok 0)
      (core_iteBool (core_ltNat hi hdL) (core_pair htok (core_const []))
        (core_iteBool (core_ltNat hx hskW) (core_pair htok (core_const []))
          (core_iteBool (core_ltNat hxs hdrW)
            (core_shiftImpTokW (core_const []) hdI (core_shiftLinTokW (core_const []) hdL hvDef))
            (core_pair (core_append (core_append (core_append (core_const (encTag4 0)) hdL) hshW)
              (core_subNat hxs hdrW)) (core_const [])))))
      (core_pair htok (core_const []))).of_eq fun _ => rfl
  exact (core_comp (core_mapActiveToksW onTokSubstLinWinW hon)
    (core_pair (core_pair (core_pair hsk (core_pair hvs (core_pair hdr hsh))) (core_const (pairWord [] [])))
      hts)).of_eq fun _ => rfl

private theorem substLinSkelArgs_length (σ : Nat → DLALSkel) :
    ∀ as : List (Sum Nat DLALSkel), (substLinSkelArgs σ as).length = as.length
  | [] => rfl
  | .inl _ :: xs => congrArg Nat.succ (substLinSkelArgs_length σ xs)
  | .inr _ :: xs => congrArg Nat.succ (substLinSkelArgs_length σ xs)

/-- `substLinWinTokW` realizes windowed parallel linear substitution on encoded terms. -/
theorem substLinWinTokW_enc (skip : Nat) (vs : List DLALSkel) (shOut : Nat) (s : DLALSkel) :
    substLinWinTokW (encNat skip) (encTokListList (vs.map toSkelToks)) (encNat vs.length)
        (encNat shOut) (encTokList (toSkelToks s)) =
      encTokList (toSkelToks (substLinSkel
        (fun i => if i < skip then .var i
          else if i - skip < vs.length then vs[i - skip]?.getD (.var 0)
          else .var (shOut + (i - skip - vs.length))) s)) := by
  let σ : Nat → DLALSkel := fun i =>
    if i < skip then .var i
    else if i - skip < vs.length then vs[i - skip]?.getD (.var 0)
    else .var (shOut + (i - skip - vs.length))
  let onTok : Nat → Nat → SkelTok → List SkelTok := fun dL dI tk =>
    match tk with
    | .var i => toSkelToks (liftDualSubst dL dI σ i)
    | _ => [tk]
  let fAct : Nat → Nat → DLALSkel → DLALSkel := fun dL dI u =>
    substLinSkel (liftDualSubst dL dI σ) u
  have hbase : fAct 0 0 s = substLinSkel σ s := by
    simp only [fAct, liftDualSubst_zero]
  rw [← hbase]
  refine mapActiveToksW_run_enc onTok onTokSubstLinWinW
    (pairWord (encNat skip) (pairWord (encTokListList (vs.map toSkelToks))
      (pairWord (encNat vs.length) (encNat shOut))))
    (fun dL dI tk => by
      dsimp only [onTokSubstLinWinW, encOptDepth]; simp only [fstWord_pairWord, sndWord_pairWord]
      cases tk with
      | var i =>
          rw [take4_beq_true rfl, drop4W_encTok]
          simp only [SkelTok.payload, ltNatW_encNat, subNatW_encNat, ↓reduceIte]
          by_cases h1 : i < dL
          · simp [onTok, liftDualSubst, h1, encTokList, encWordList, encTok, SkelTok.payload, toSkelToks]
          · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : i - dL < skip
            · simp [onTok, liftDualSubst, h1, h2, σ, renLinSkel, renImpSkel, toSkelToks, encTokList, encWordList,
                encTok, SkelTok.payload, Nat.sub_add_cancel (Nat.le_of_not_lt h1)]
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : i - dL - skip < vs.length
              · simp only [h3, decide_true, ↓reduceIte]
                have hget : nthListW (encNat (i - dL - skip)) (encTokListList (vs.map toSkelToks)) =
                    encTokList (toSkelToks vs[i - dL - skip]) := by
                  unfold encTokListList
                  rw [nthListW_encWordList, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem h3]; rfl
                have hne : (encTokList (toSkelToks vs[i - dL - skip])).isEmpty = false := by
                  have hpos : 0 < (toSkelToks vs[i - dL - skip]).length := by
                    rw [toSkelToks_length_all.1]; exact skelSize_pos _
                  cases ht : toSkelToks vs[i - dL - skip] with
                  | nil => rw [ht] at hpos; cases hpos
                  | cons t _ => simp [encTokList, encWordList_cons_eq, pairWord_isEmpty_eq_false]
                rw [hget, hne]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hl0 : (liftRen 0 (· + dL)) = (· + dL) := funext fun _ => rfl
                have hi0 : (liftRen 0 (· + dI)) = (· + dI) := funext fun _ => rfl
                simp only [onTok, liftDualSubst, h1, h2, h3, σ, ↓reduceIte, List.getElem?_eq_getElem h3,
                  Option.getD_some]
                rw [show (shiftImpTokW [] (encNat dI) (shiftLinTokW [] (encNat dL)
                    (encTokList (toSkelToks vs[i - dL - skip])))) =
                    shiftImpTokW (encNat 0) (encNat dI) (shiftLinTokW (encNat 0) (encNat dL)
                    (encTokList (toSkelToks vs[i - dL - skip]))) from rfl,
                  shiftLinTokW_enc, shiftImpTokW_enc, hl0, hi0]
              · simp only [onTok, liftDualSubst, h1, h2, h3, σ, decide_false, Bool.false_eq_true, ↓reduceIte,
                  renLinSkel, renImpSkel, toSkelToks, encTokList, encWordList, encTok, SkelTok.tag, SkelTok.payload,
                  List.map_cons, List.map_nil, encNat_add, List.append_assoc]
                rw [show dL + shOut + (i - dL - skip - vs.length) = shOut + (i - dL - skip - vs.length) + dL
                  by omega]
      | lamLin | appLin | lamImp | appImpNone | appImpSome _ | para _ | argInl _ | argInr | tLam | tApp =>
          rw [take4_beq_false (by simp [SkelTok.tag])]; rfl)
    fAct
    (fun _ _ _ => rfl)
    (fun dL dI b => ⟨by simp only [fAct, substLinSkel, liftLinSkelSubst_liftDualSubst], rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun dL dI b => ⟨by simp only [fAct, substLinSkel, shiftImpInLinSkelSubst_liftDualSubst], rfl⟩)
    (fun _ _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ k _ => ⟨k, rfl, rfl⟩)
    (fun dL dI args b => by
      refine ⟨substLinSkelArgs (liftDualSubst dL dI σ) args, rfl,
        by simp [onTok, substLinSkelArgs_length], ?_⟩
      induction args with
      | nil => rfl
      | cons x xs ih =>
          cases x with
          | inl k => simp [substLinSkelArgs, toSkelToksArgs_cons, toSkelTokArg, onTok, ih]
          | inr u => simp [substLinSkelArgs, toSkelToksArgs_cons, toSkelTokArg, onTok, fAct, ih])
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    0 0 s

/-- Word-level `substLin0Skel a b` via `substLinWinTokW`. -/
def substLin0TokW (a b : Word) : Word :=
  substLinWinTokW [] (pairWord a []) [true] [] b

/-- `substLin0TokW` combinator in `CorePolyTimeFn`. -/
theorem core_substLin0TokW {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => substLin0TokW (fa x) (fb x)) :=
  (core_substLinWinTokW (core_const []) (core_pair ha (core_const [])) (core_const [true]) (core_const [])
    hb).of_eq fun _ => rfl

/-- `substLin0TokW` realizes `substLin0Skel` on encoded terms. -/
theorem substLin0TokW_enc (a b : DLALSkel) :
    substLin0TokW (encTokList (toSkelToks a)) (encTokList (toSkelToks b)) =
      encTokList (toSkelToks (substLin0Skel a b)) := by
  have h := substLinWinTokW_enc 0 [a] 0 b
  have h0 : encNat 0 = [] := rfl
  have h1 : encNat ([a] : List DLALSkel).length = [true] := rfl
  have h2 : encTokListList ([a].map toSkelToks) = pairWord (encTokList (toSkelToks a)) [] := rfl
  rw [h0, h1, h2] at h
  have hcongr : substLinSkel (fun i => if i < 0 then .var i
      else if i - 0 < [a].length then [a][i - 0]?.getD (.var 0)
      else .var (0 + (i - 0 - [a].length))) b = substLin0Skel a b :=
    substLinSkel_congr_all.1 b _ _ fun i => by cases i <;> simp
  unfold substLin0TokW; rw [h, hcongr]

/-- Word-level `paraMergeLinSkel preLen uLen bu b` via `substLinWinTokW`. -/
def paraMergeTokW (preLen uLen bu b : Word) : Word :=
  let sbu := shiftLinTokW [] preLen bu
  substLinWinTokW preLen (pairWord sbu []) [true] (preLen ++ uLen) b

/-- `paraMergeTokW` combinator in `CorePolyTimeFn`. -/
theorem core_paraMergeTokW {fpre fu fbu fb : Word → Word}
    (hpre : CorePolyTimeFn fpre) (hu : CorePolyTimeFn fu)
    (hbu : CorePolyTimeFn fbu) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => paraMergeTokW (fpre x) (fu x) (fbu x) (fb x)) :=
  (core_substLinWinTokW hpre
    (core_pair (core_shiftLinTokW (core_const []) hpre hbu) (core_const []))
    (core_const [true]) (core_append hpre hu) hb).of_eq fun _ => rfl

/-- `paraMergeTokW` realizes `paraMergeLinSkel` on encoded terms. -/
theorem paraMergeTokW_enc (preLen uLen : Nat) (bu b : DLALSkel) :
    paraMergeTokW (encNat preLen) (encNat uLen) (encTokList (toSkelToks bu)) (encTokList (toSkelToks b)) =
      encTokList (toSkelToks (paraMergeLinSkel preLen uLen bu b)) := by
  let sbu := renLinSkel (· + preLen) bu
  have hs := shiftLinTokW_enc 0 preLen bu
  have hl0 : liftRen 0 (· + preLen) = (· + preLen) := funext fun _ => rfl
  rw [hl0] at hs
  have hw := substLinWinTokW_enc preLen [sbu] (preLen + uLen) b
  have h1 : encNat ([sbu] : List DLALSkel).length = [true] := rfl
  have h2 : encTokListList ([sbu].map toSkelToks) = pairWord (encTokList (toSkelToks sbu)) [] := rfl
  have h3 : encNat preLen ++ encNat uLen = encNat (preLen + uLen) := encNat_add preLen uLen
  rw [h1, h2] at hw
  have hcongr : substLinSkel (fun i => if i < preLen then .var i
      else if i - preLen < [sbu].length then [sbu][i - preLen]?.getD (.var 0)
      else .var (preLen + uLen + (i - preLen - [sbu].length))) b =
      paraMergeLinSkel preLen uLen bu b := by
    refine substLinSkel_congr_all.1 b _ _ fun i => ?_
    dsimp only [paraMergeSkelSubst, sbu]
    by_cases h1 : i < preLen
    · simp [h1]
    · by_cases h2 : i = preLen
      · subst h2; simp
      · have hne : ¬ i - preLen < 1 := by omega
        simp only [h1, ↓reduceIte, h2, List.length_singleton, hne]
        exact congrArg DLALSkel.var (by omega)
  have h0' : shiftLinTokW [] (encNat preLen) (encTokList (toSkelToks bu)) = encTokList (toSkelToks sbu) := hs
  unfold paraMergeTokW
  rw [h0', h3, hw]
  exact congrArg (fun t => encTokList (toSkelToks t)) hcongr

end PNP.DualLightAffineLogic
