import PNP.UniformEPrMANearMaxCore
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Verified Polynomial-Time `Val` Primitives and `GF(2^q)` Arithmetic
This module builds a verified polynomial-time (`ValPolyComp`) library on top of the first-order
functional compiler in `PNP.UniformEPrMANearMaxCore`, supplying the data-structure and finite-field
primitives used by downstream `OracleCircuit`, `QBF`, Shamir sum-check, and Kannan-reduction
compilers.
## Main Components
- **Section 1 (Combinators, Codecs, and `Nat`/`Word`/`List` Primitives):** Compositional
  `ValPolyComp` combinators, canonical LSB-first binary natural encoding (`natToVal`), bitwise
  arithmetic, list/word operations, binary-indexed lookup/update, and framing (`frameWord`,
  `unframeWord`, `bmPairWord`, `encodeNatVec`, `decodeNatVec`).
- **Section 2 (`GF(2^q)` Arithmetic):** Verified `ValPolyComp` compilation of carryless
  multiplication (`f2Mul`), `F_2[X]` remainder (`f2Mod`) with strict spine-length capping,
  Serret trinomial exponent search (`serretExpFor`, `serretPoly`), and univariate Horner
  evaluation (`evalGFPoly`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformEPrMANearMaxShamir

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore

/-! ## Section 1: `ValPolyComp` Combinator Library, Canonical Codecs, and Primitives -/

section ValPrimitives

/-- Shorthand for `valPolyComp_id`. -/
theorem vp_id : ValPolyComp (fun a => a) := valPolyComp_id
/-- Shorthand for `valPolyComp_const`. -/
theorem vp_const (v : Val) : ValPolyComp (fun _ => v) := valPolyComp_const v
/-- Shorthand for `valPolyComp_fst`. -/
theorem vp_fst : ValPolyComp valFst := valPolyComp_fst
/-- Shorthand for `valPolyComp_snd`. -/
theorem vp_snd : ValPolyComp valSnd := valPolyComp_snd
/-- Shorthand for `valPolyComp_pair`. -/
theorem vp_pair {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => .cons (f a) (g a)) := valPolyComp_pair hf hg
/-- Shorthand for `valPolyComp_comp`. -/
theorem vp_comp {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => f (g a)) := valPolyComp_comp hf hg
/-- Apply a binary `ValPolyComp` function `h (.cons x y)` to two `ValPolyComp` subexpressions. -/
theorem vp_map2 {h f g : Val → Val}
    (hh : ValPolyComp h) (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => h (.cons (f a) (g a))) :=
  vp_comp hh (vp_pair hf hg)
/-- Apply a ternary `ValPolyComp` function `h (.cons x (.cons y z))` to three subexpressions. -/
theorem vp_map3 {h f1 f2 f3 : Val → Val}
    (hh : ValPolyComp h) (h1 : ValPolyComp f1) (h2 : ValPolyComp f2) (h3 : ValPolyComp f3) :
    ValPolyComp (fun a => h (.cons (f1 a) (.cons (f2 a) (f3 a)))) :=
  vp_comp hh (vp_pair h1 (vp_pair h2 h3))
/-- Apply a 4-argument `ValPolyComp` function to four subexpressions. -/
theorem vp_map4 {h f1 f2 f3 f4 : Val → Val}
    (hh : ValPolyComp h) (h1 : ValPolyComp f1) (h2 : ValPolyComp f2)
    (h3 : ValPolyComp f3) (h4 : ValPolyComp f4) :
    ValPolyComp (fun a => h (.cons (f1 a) (.cons (f2 a) (.cons (f3 a) (f4 a))))) :=
  vp_comp hh (vp_pair h1 (vp_pair h2 (vp_pair h3 h4)))
/-- Let-binding combinator: evaluate `f a` once and pass `.cons (f a) a` to `g`. -/
theorem vp_let {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => g (.cons (f a) a)) :=
  vp_map2 hg hf vp_id
/-- Compose `valFst` after a `ValPolyComp` function. -/
theorem vp_fstOf {f : Val → Val} (hf : ValPolyComp f) : ValPolyComp (fun a => valFst (f a)) :=
  vp_comp vp_fst hf
/-- Compose `valSnd` after a `ValPolyComp` function. -/
theorem vp_sndOf {f : Val → Val} (hf : ValPolyComp f) : ValPolyComp (fun a => valSnd (f a)) :=
  vp_comp vp_snd hf
/-- Projection of the 2nd field `valFst (valSnd a)` of a right-nested tuple. -/
theorem vp_p2 : ValPolyComp (fun a => valFst (valSnd a)) := vp_fstOf vp_snd
/-- Projection of the 3rd field `valFst (valSnd (valSnd a))`. -/
theorem vp_p3 : ValPolyComp (fun a => valFst (valSnd (valSnd a))) := vp_fstOf (vp_sndOf vp_snd)
/-- Projection of the 4th field `valFst (valSnd (valSnd (valSnd a)))`. -/
theorem vp_p4 : ValPolyComp (fun a => valFst (valSnd (valSnd (valSnd a)))) :=
  vp_fstOf (vp_sndOf (vp_sndOf vp_snd))
/-- Tail after skipping 2 fields `valSnd (valSnd a)`. -/
theorem vp_t2 : ValPolyComp (fun a => valSnd (valSnd a)) := vp_sndOf vp_snd
/-- Tail after skipping 3 fields `valSnd (valSnd (valSnd a))`. -/
theorem vp_t3 : ValPolyComp (fun a => valSnd (valSnd (valSnd a))) := vp_sndOf vp_t2
/-- Tail after skipping 4 fields. -/
theorem vp_t4 : ValPolyComp (fun a => valSnd (valSnd (valSnd (valSnd a)))) := vp_sndOf vp_t3
/-- Shorthand for `valPolyComp_ite`. -/
theorem vp_ite {p t e : Val → Val}
    (hp : ValPolyComp p) (ht : ValPolyComp t) (he : ValPolyComp e) :
    ValPolyComp (fun a => match p a with | .nil => e a | .cons _ _ => t a) :=
  valPolyComp_ite hp ht he
/-- Monadic bind combinator on `optToVal`-encoded options (`none ↦ .nil`, `some v ↦ .cons .nil v`). -/
theorem vp_opt_bind {f g : Val → Val} (hf : ValPolyComp f) (hg : ValPolyComp g) :
    ValPolyComp (fun a => match f a with | .nil => .nil | .cons _ v => g (.cons v a)) :=
  valPolyComp_congr (fun a => by cases f a <;> rfl)
    (valPolyComp_match hf (vp_const .nil) (vp_comp hg vp_snd))
/-- Execute `valFoldAux step (xs a) (acc a) (ctx a)` with additive step-growth bound. -/
theorem vp_fold_add {step xs acc ctx : Val → Val} (hstep : ValPolyComp step) (cD kD : Nat)
    (hsz : ∀ h ac ct : Val,
      encSize (step (.cons h (.cons ac ct))) ≤ encSize ac + cD * (encSize h + encSize ct) ^ kD)
    (hxs : ValPolyComp xs) (hacc : ValPolyComp acc) (hctx : ValPolyComp ctx) :
    ValPolyComp (fun a => valFoldAux step (xs a) (acc a) (ctx a)) :=
  vp_map3 (valPolyComp_fold_add hstep cD kD hsz) hxs hacc hctx
/-- Execute `valFoldAux step (xs a) (acc a) (ctx a)` with explicit uniform `valFoldBound`. -/
theorem vp_fold {step xs acc ctx : Val → Val} (hstep : ValPolyComp step)
    (hbound : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound step x ac ct (cM * (encSize (.cons x (.cons ac ct))) ^ kM))
    (hxs : ValPolyComp xs) (hacc : ValPolyComp acc) (hctx : ValPolyComp ctx) :
    ValPolyComp (fun a => valFoldAux step (xs a) (acc a) (ctx a)) :=
  vp_map3 (valPolyComp_fold hstep hbound) hxs hacc hctx
/-- Monotonicity of `valFoldBound` in the size bound `M`. -/
theorem valFoldBound_mono {step : Val → Val} {xs acc ctx : Val} {M₁ M₂ : Nat}
    (hle : M₁ ≤ M₂) (hb : valFoldBound step xs acc ctx M₁) :
    valFoldBound step xs acc ctx M₂ := by
  induction xs generalizing acc with
  | nil => exact Nat.le_trans hb hle
  | cons _ _ _ ih => exact ⟨Nat.le_trans hb.1 hle, ih hb.2⟩
/-- Execute `valTreeRec onNil onLeaf onBranch (t a) (ctx a)` with explicit `valTreeBound`. -/
theorem vp_tree {onNil onLeaf onBranch t ctx : Val → Val}
    (hN : ValPolyComp onNil) (hL : ValPolyComp onLeaf) (hB : ValPolyComp onBranch)
    (hbound : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ tv cv : Val,
      valTreeBound onNil onLeaf onBranch tv cv (cM * (encSize (.cons tv cv)) ^ kM))
    (ht : ValPolyComp t) (hc : ValPolyComp ctx) :
    ValPolyComp (fun a => valTreeRec onNil onLeaf onBranch (t a) (ctx a)) :=
  vp_map2 (valPolyComp_treeRec hN hL hB hbound) ht hc

/-! ### Canonical Data Codecs (`Option`, `List`, Unary, and Canonical Binary `Nat`) -/
/-- Canonical `Val` encoding of `Option α`: `none ↦ .nil`, `some x ↦ .cons .nil (enc x)`. -/
def optToVal {α : Type} (enc : α → Val) : Option α → Val
  | none => .nil
  | some x => .cons .nil (enc x)
/-- Canonical `Val` encoding of `List α` as a right-nested `.cons` spine terminated by `.nil`. -/
def listToVal {α : Type} (enc : α → Val) : List α → Val
  | [] => .nil
  | x :: xs => .cons (enc x) (listToVal enc xs)
/-- `wordToVal w` equals `listToVal boolToVal w`. -/
theorem wordToVal_eq_listToVal (w : Word) : wordToVal w = listToVal boolToVal w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [wordToVal, listToVal, ih]
/-- Right-spine unary encoding of `n` as `n` copies of `.nil` (`encSize = 2 * n + 1`). -/
def unaryVal : Nat → Val
  | 0 => .nil
  | n + 1 => .cons .nil (unaryVal n)
/-- Exact bit size of `unaryVal n`. -/
theorem encSize_unaryVal (n : Nat) : encSize (unaryVal n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unaryVal, encSize, ih]; omega
/-- Spine length of `unaryVal n` equals `n`. -/
theorem valSpineLen_unaryVal (n : Nat) : valSpineLen (unaryVal n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unaryVal, valSpineLen, ih]; omega
/-- Spine length of `listToVal enc xs` equals `xs.length`. -/
theorem valSpineLen_listToVal {α : Type} (enc : α → Val) (xs : List α) :
    valSpineLen (listToVal enc xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [listToVal, valSpineLen, List.length_cons, ih]; omega
/-- Spine length of `wordToVal w` equals `w.length`. -/
theorem valSpineLen_wordToVal (w : Word) : valSpineLen (wordToVal w) = w.length := by
  rw [wordToVal_eq_listToVal, valSpineLen_listToVal]
/-- Canonical LSB-first binary bit list of `n : Nat` (`0 ↦ []`, no trailing `false` bits). -/
def natBits (n : Nat) : Word :=
  if h : n = 0 then []
  else
    have _ : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    decide (n % 2 = 1) :: natBits (n / 2)
termination_by n
/-- Unfolding equation `natBits 0 = []`. -/
@[simp] theorem natBits_zero : natBits 0 = [] := by unfold natBits; rfl
/-- Unfolding equation for positive `n`. -/
theorem natBits_pos {n : Nat} (hn : 0 < n) :
    natBits n = decide (n % 2 = 1) :: natBits (n / 2) := by
  conv_lhs => unfold natBits
  simp [Nat.ne_of_gt hn]
/-- Exact bit length `(natBits n).length = SanthanamMA1LowerBound.bitLen n`. -/
theorem natBits_length (n : Nat) : (natBits n).length = SanthanamMA1LowerBound.bitLen n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [natBits_zero, SanthanamMA1LowerBound.bitLen]
      · have hp : 0 < n := Nat.pos_of_ne_zero h0
        have hlt : n / 2 < n := Nat.div_lt_self hp (by decide)
        rw [natBits_pos hp, List.length_cons, ih (n / 2) hlt,
          SanthanamMA1LowerBound.bitLen_div_two hp]
/-- Round-trip inverse: `SanthanamMA1LowerBound.wordToNat (natBits n) = n`. -/
theorem wordToNat_natBits (n : Nat) : SanthanamMA1LowerBound.wordToNat (natBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [natBits_zero, SanthanamMA1LowerBound.wordToNat]
      · have hp : 0 < n := Nat.pos_of_ne_zero h0
        have hlt : n / 2 < n := Nat.div_lt_self hp (by decide)
        rw [natBits_pos hp, SanthanamMA1LowerBound.wordToNat, ih (n / 2) hlt]
        by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega
/-- Injectivity of `natBits`. -/
theorem natBits_injective {a b : Nat} (h : natBits a = natBits b) : a = b := by
  have := congrArg SanthanamMA1LowerBound.wordToNat h
  rwa [wordToNat_natBits, wordToNat_natBits] at this
/-- Canonical `Val` encoding of a natural number as `wordToVal (natBits n)`. -/
def natToVal (n : Nat) : Val := wordToVal (natBits n)
/-- Logarithmic size bound `encSize (natToVal n) ≤ 4 * bitLen n + 1`. -/
theorem encSize_natToVal (n : Nat) :
    encSize (natToVal n) ≤ 4 * SanthanamMA1LowerBound.bitLen n + 1 := by
  simpa only [natToVal, natBits_length] using encSize_wordToVal (natBits n)
/-- Canonical `Val` encoding of `0 : Nat` is `.nil`. -/
@[simp] theorem natToVal_zero : natToVal 0 = .nil := by
  simp [natToVal, natBits_zero, wordToVal]
/-- Canonical Boolean values in `Val`. -/
def valTrue : Val := boolToVal true
/-- Canonical `false` value in `Val`. -/
def valFalse : Val := boolToVal false
/-- Boolean negation on `Val` (`nil ↦ cons nil nil`, `cons _ _ ↦ nil`). -/
def valNot (a : Val) : Val := match a with | .nil => valTrue | .cons _ _ => .nil
/-- `valNot` computes `Bool.not` on `boolToVal`. -/
theorem valNot_bool (b : Bool) : valNot (boolToVal b) = boolToVal (!b) := by cases b <;> rfl
/-- `valNot` is `ValPolyComp`. -/
theorem vp_valNot : ValPolyComp valNot :=
  vp_ite vp_id (vp_const .nil) (vp_const valTrue)
/-- Boolean conjunction on `Val` pairs `.cons a b`. -/
def valAnd (p : Val) : Val :=
  match valFst p with | .nil => .nil | .cons _ _ => match valSnd p with | .nil => .nil | .cons _ _ => valTrue
/-- `valAnd` computes `&&` on `boolToVal` pairs. -/
theorem valAnd_bool (a b : Bool) : valAnd (.cons (boolToVal a) (boolToVal b)) = boolToVal (a && b) := by
  cases a <;> cases b <;> rfl
/-- `valAnd` is `ValPolyComp`. -/
theorem vp_valAnd : ValPolyComp valAnd :=
  vp_ite vp_fst (vp_ite vp_snd (vp_const valTrue) (vp_const .nil)) (vp_const .nil)
/-- Boolean disjunction on `Val` pairs `.cons a b`. -/
def valOr (p : Val) : Val :=
  match valFst p with | .nil => (match valSnd p with | .nil => .nil | .cons _ _ => valTrue) | .cons _ _ => valTrue
/-- `valOr` computes `||` on `boolToVal` pairs. -/
theorem valOr_bool (a b : Bool) : valOr (.cons (boolToVal a) (boolToVal b)) = boolToVal (a || b) := by
  cases a <;> cases b <;> rfl
/-- `valOr` is `ValPolyComp`. -/
theorem vp_valOr : ValPolyComp valOr :=
  vp_ite vp_fst (vp_const valTrue) (vp_ite vp_snd (vp_const valTrue) (vp_const .nil))
/-- Boolean XOR on `Val` pairs `.cons a b`. -/
def valXorB (p : Val) : Val :=
  match valFst p with
  | .nil => match valSnd p with | .nil => .nil | .cons _ _ => valTrue
  | .cons _ _ => match valSnd p with | .nil => valTrue | .cons _ _ => .nil
/-- `valXorB` computes `xor` on `boolToVal` pairs. -/
theorem valXorB_bool (a b : Bool) :
    valXorB (.cons (boolToVal a) (boolToVal b)) = boolToVal (xor a b) := by
  cases a <;> cases b <;> rfl
/-- `valXorB` is `ValPolyComp`. -/
theorem vp_valXorB : ValPolyComp valXorB :=
  vp_ite vp_fst (vp_ite vp_snd (vp_const .nil) (vp_const valTrue))
    (vp_ite vp_snd (vp_const valTrue) (vp_const .nil))
/-- Boolean equality on `Val` pairs `.cons a b`. -/
def valEqB (p : Val) : Val := valNot (valXorB p)
/-- `valEqB` computes `==` on `boolToVal` pairs. -/
theorem valEqB_bool (a b : Bool) : valEqB (.cons (boolToVal a) (boolToVal b)) = boolToVal (a == b) := by
  cases a <;> cases b <;> rfl
/-- `valEqB` is `ValPolyComp`. -/
theorem vp_valEqB : ValPolyComp valEqB := by unfold valEqB; exact vp_comp vp_valNot vp_valXorB
/-- `encSize (valNot a) ≤ 3`. -/
theorem encSize_valNot_le (a : Val) : encSize (valNot a) ≤ 3 := by
  cases a <;> simp [valNot, valTrue, boolToVal, encSize]
/-- `encSize (valAnd p) ≤ 3`. -/
theorem encSize_valAnd_le (p : Val) : encSize (valAnd p) ≤ 3 := by
  dsimp only [valAnd]; cases valFst p <;> cases valSnd p <;> simp [valTrue, boolToVal, encSize]
/-- `encSize (valOr p) ≤ 3`. -/
theorem encSize_valOr_le (p : Val) : encSize (valOr p) ≤ 3 := by
  dsimp only [valOr]; cases valFst p <;> cases valSnd p <;> simp [valTrue, boolToVal, encSize]
/-- `encSize (valXorB p) ≤ 3`. -/
theorem encSize_valXorB_le (p : Val) : encSize (valXorB p) ≤ 3 := by
  dsimp only [valXorB]; cases valFst p <;> cases valSnd p <;> simp [valTrue, boolToVal, encSize]
/-- `encSize (valEqB p) ≤ 3`. -/
theorem encSize_valEqB_le (p : Val) : encSize (valEqB p) ≤ 3 := encSize_valNot_le _

/-! ### List & Word Primitives (`rev`, `append`, `take`, `drop`, `getD`, `upd`, unary products) -/
/-- Reverse-append of right-spine `Val` lists via `valFoldAux`. -/
def valRevAppend (xs acc : Val) : Val :=
  valFoldAux (fun a => .cons (valFst a) (valFst (valSnd a))) xs acc .nil
/-- `valRevAppend` reverses `listToVal enc xs` onto `listToVal enc acc`. -/
theorem valRevAppend_list {α : Type} (enc : α → Val) (xs acc : List α) :
    valRevAppend (listToVal enc xs) (listToVal enc acc) = listToVal enc (xs.reverseAux acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)
/-- Reverse of a right-spine `Val` list. -/
def valRev (xs : Val) : Val := valRevAppend xs .nil
/-- `valRev` computes `List.reverse` on `listToVal enc`. -/
theorem valRev_list {α : Type} (enc : α → Val) (xs : List α) :
    valRev (listToVal enc xs) = listToVal enc xs.reverse :=
  valRevAppend_list enc xs []
/-- `valRev` computes `List.reverse` on `wordToVal`. -/
theorem valRev_word (w : Word) : valRev (wordToVal w) = wordToVal w.reverse := by
  simpa only [wordToVal_eq_listToVal] using valRev_list boolToVal w
/-- `valRevAppend` is `ValPolyComp` on pairs `.cons xs acc`. -/
theorem vp_valRevAppend : ValPolyComp (fun p => valRevAppend (valFst p) (valSnd p)) :=
  vp_fold_add (vp_pair vp_fst vp_p2) 2 1
    (fun h acc ctx => by
      dsimp only [valFst, valSnd, encSize]; rw [Nat.pow_one]
      have := encSize_pos ctx; omega)
    vp_fst vp_snd (vp_const .nil)
/-- `valRev` is `ValPolyComp`. -/
theorem vp_valRev : ValPolyComp valRev := vp_map2 vp_valRevAppend vp_id (vp_const .nil)
/-- Append of two right-spine `Val` lists (`valRevAppend (valRev xs) ys`). -/
def valAppend (xs ys : Val) : Val := valRevAppend (valRev xs) ys
/-- `valAppend` computes `++` on `listToVal enc`. -/
theorem valAppend_list {α : Type} (enc : α → Val) (xs ys : List α) :
    valAppend (listToVal enc xs) (listToVal enc ys) = listToVal enc (xs ++ ys) := by
  rw [valAppend, valRev_list, valRevAppend_list, List.reverseAux_eq_append]
  change listToVal enc (xs.reverse.reverse ++ ys) = listToVal enc (xs ++ ys)
  rw [List.reverse_reverse]
/-- `valAppend` computes `++` on `wordToVal`. -/
theorem valAppend_word (x y : Word) : valAppend (wordToVal x) (wordToVal y) = wordToVal (x ++ y) := by
  simpa only [wordToVal_eq_listToVal] using valAppend_list boolToVal x y
/-- Exact `encSize` identity for `valRevAppend`: `encSize (valRevAppend u v) + 1 = encSize u + encSize v`. -/
theorem encSize_valRevAppend (u v : Val) :
    encSize (valRevAppend u v) + 1 = encSize u + encSize v := by
  induction u generalizing v with
  | nil => simp [valRevAppend, valFoldAux, encSize]; omega
  | cons h t _ iht =>
      have h1 := iht (.cons h v)
      dsimp only [valRevAppend, valFoldAux, valFst, valSnd, encSize] at h1 ⊢; omega
/-- `valRev` preserves `encSize` exactly. -/
theorem encSize_valRev (xs : Val) : encSize (valRev xs) = encSize xs := by
  have h := encSize_valRevAppend xs .nil
  dsimp only [valRev, encSize] at h ⊢; omega
/-- `valAppend` preserves `encSize` additively (`encSize (valAppend xs ys) ≤ encSize xs + encSize ys`). -/
theorem encSize_valAppend_le (xs ys : Val) : encSize (valAppend xs ys) ≤ encSize xs + encSize ys := by
  have h1 := encSize_valRevAppend (valRev xs) ys
  rw [encSize_valRev] at h1
  dsimp only [valAppend]; omega
/-- `valAppend` is `ValPolyComp` on pairs `.cons xs ys`. -/
theorem vp_valAppend : ValPolyComp (fun p => valAppend (valFst p) (valSnd p)) :=
  vp_map2 vp_valRevAppend (vp_comp vp_valRev vp_fst) vp_snd
/-- `valAppend` on `unaryVal` adds unary lengths. -/
theorem valAppend_unary (a b : Nat) : valAppend (unaryVal a) (unaryVal b) = unaryVal (a + b) := by
  have hun : ∀ n, unaryVal n = listToVal (fun _ : Unit => .nil) (List.replicate n ()) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [unaryVal, listToVal, List.replicate_succ, ih]
  rw [hun, hun, hun, valAppend_list, ← List.replicate_add]
/-- Strip leading `false` (`.nil`) entries from a `Val` list. -/
def valStripHeadFalse (xs : Val) : Val :=
  valFst (valFoldAux
    (fun a =>
      let h := valFst a
      let acc := valFst (valSnd a)
      let revOut := valFst acc
      let started := valSnd acc
      match started with
      | .nil => match h with | .nil => .cons .nil .nil | .cons _ _ => .cons (.cons h .nil) valTrue
      | .cons _ _ => .cons (.cons h revOut) valTrue)
    xs (.cons .nil .nil) .nil)
private def stripHeadFalseWord : Word → Word
  | [] => []
  | false :: xs => stripHeadFalseWord xs
  | true :: xs => true :: xs
/-- `valStripHeadFalse (wordToVal w)` returns `wordToVal (stripHeadFalseWord w).reverse`. -/
theorem valStripHeadFalse_word (w : Word) :
    valStripHeadFalse (wordToVal w) = wordToVal (stripHeadFalseWord w).reverse := by
  have hgen : ∀ (v revOut : Word) (st : Bool), (st = false → revOut = []) →
      valFst (valFoldAux
        (fun a =>
          let h := valFst a; let acc := valFst (valSnd a)
          let r := valFst acc; let s := valSnd acc
          match s with
          | .nil => match h with | .nil => .cons .nil .nil | .cons _ _ => .cons (.cons h .nil) valTrue
          | .cons _ _ => .cons (.cons h r) valTrue)
        (wordToVal v) (.cons (wordToVal revOut) (boolToVal st)) .nil) =
      wordToVal (if st then v.reverseAux revOut else (stripHeadFalseWord v).reverse) := by
    intro v; induction v with
    | nil =>
        intro revOut st hst0
        cases st with
        | true => rfl
        | false => rw [hst0 rfl]; rfl
    | cons b vs ih =>
        intro revOut st _
        cases st with
        | true =>
            simpa only [wordToVal, valFoldAux, valFst, valSnd, boolToVal, valTrue, ↓reduceIte,
              List.reverseAux_cons] using ih (b :: revOut) true (fun h => Bool.noConfusion h)
        | false =>
            cases b with
            | false =>
                simpa only [wordToVal, valFoldAux, valFst, valSnd, boolToVal, stripHeadFalseWord,
                  Bool.false_eq_true, ↓reduceIte] using ih [] false (fun _ => rfl)
            | true =>
                have h := ih [true] true (fun h => Bool.noConfusion h)
                rw [List.reverseAux_eq_append] at h
                simp only [↓reduceIte] at h
                change valFst (valFoldAux _ (wordToVal vs) (.cons (wordToVal [true]) valTrue) .nil) =
                  wordToVal (vs.reverse ++ [true]) at h
                simpa only [wordToVal, valFoldAux, valFst, valSnd, boolToVal, valTrue,
                  stripHeadFalseWord, Bool.false_eq_true, ↓reduceIte, List.reverse_cons] using h
  simpa only [valStripHeadFalse, wordToVal, boolToVal, Bool.false_eq_true, ↓reduceIte] using
    hgen w [] false (fun _ => rfl)
/-- Strip trailing `false` bits from an LSB-first word (`wordToVal w ↦ natToVal (wordToNat w)`). -/
def valWordToNat (w : Val) : Val := valStripHeadFalse (valRev w)
private theorem stripHeadFalseWord_rev_eq_natBits (w : Word) :
    (stripHeadFalseWord w.reverse).reverse = natBits (SanthanamMA1LowerBound.wordToNat w) := by
  have hstep : ∀ (u : Word) (b : Bool),
      (stripHeadFalseWord (u.reverse ++ [b])).reverse =
        match (stripHeadFalseWord u.reverse).reverse, b with
        | [], false => []
        | r, b => b :: r := by
    intro u b
    induction u.reverse with
    | nil => cases b <;> rfl
    | cons x xs ih =>
        cases x with
        | false => exact ih
        | true => simp [stripHeadFalseWord, List.reverse_append]
  induction w with
  | nil => simp [stripHeadFalseWord, SanthanamMA1LowerBound.wordToNat, natBits_zero]
  | cons b ws ih =>
      rw [List.reverse_cons, hstep ws b, ih]
      dsimp only [SanthanamMA1LowerBound.wordToNat]
      set n := SanthanamMA1LowerBound.wordToNat ws
      cases hn : n with
      | zero =>
          cases b with
          | false => simp [natBits_zero]
          | true =>
              simp only [natBits_zero, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
              rw [natBits_pos (by decide)]; simp [natBits_zero]
      | succ m =>
          have hpos : 0 < (if b then 1 else 0) + 2 * (m + 1) := by cases b <;> simp
          have hdiv : ((if b then 1 else 0) + 2 * (m + 1)) / 2 = m + 1 := by
            cases b with | false => simp | true => simp; omega
          have hmod : decide (((if b then 1 else 0) + 2 * (m + 1)) % 2 = 1) = b := by
            cases b with
            | false =>
                have : (0 + 2 * (m + 1)) % 2 = 0 := by omega
                simp [this]
            | true =>
                have : (1 + 2 * (m + 1)) % 2 = 1 := by omega
                simp [this]
          have hne : natBits (m + 1) ≠ [] := by rw [natBits_pos (Nat.succ_pos m)]; simp
          rw [natBits_pos hpos, hdiv, hmod]
          cases hnb : natBits (m + 1) with
          | nil => exact absurd hnb hne
          | cons _ _ => rfl
/-- `valStripHeadFalse` on an MSB-first word `w.reverse` directly yields `natToVal (wordToNat w)`. -/
theorem valStripHeadFalse_rev_word (w : Word) :
    valStripHeadFalse (wordToVal w.reverse) = natToVal (SanthanamMA1LowerBound.wordToNat w) := by
  rw [valStripHeadFalse_word, stripHeadFalseWord_rev_eq_natBits]; rfl
/-- `valWordToNat` maps every `wordToVal w` to `natToVal (wordToNat w)`. -/
theorem valWordToNat_word (w : Word) :
    valWordToNat (wordToVal w) = natToVal (SanthanamMA1LowerBound.wordToNat w) := by
  rw [valWordToNat, valRev_word, valStripHeadFalse_rev_word]
/-- `valStripHeadFalse` is `ValPolyComp`. -/
theorem vp_valStripHeadFalse : ValPolyComp valStripHeadFalse :=
  vp_fstOf (vp_fold_add
    (vp_ite (vp_sndOf vp_p2)
      (vp_pair (vp_pair vp_fst (vp_fstOf vp_p2)) (vp_const valTrue))
      (vp_ite vp_fst (vp_pair (vp_pair vp_fst (vp_const .nil)) (vp_const valTrue))
        (vp_const (.cons .nil .nil))))
    10 1
    (fun h acc ctx => by
      dsimp only [valFst, valSnd, valTrue, boolToVal]
      have hc := encSize_pos ctx; have hf := encSize_pos (valFst acc)
      cases acc with
      | nil => cases h <;> simp [valFst, valSnd, encSize] <;> omega
      | cons r s => cases s <;> cases h <;> simp [valFst, valSnd, encSize] <;> omega)
    vp_id (vp_const (.cons .nil .nil)) (vp_const .nil))
/-- `valWordToNat` is `ValPolyComp`. -/
theorem vp_valWordToNat : ValPolyComp valWordToNat := by
  unfold valWordToNat; exact vp_comp vp_valStripHeadFalse vp_valRev
/-- Prepend a single bit `b` onto a canonical binary `Nat` (`2 * n + b`, keeping `0` as `.nil`). -/
def valNatConsBit (p : Val) : Val :=
  match valFst p with
  | .nil => match valSnd p with | .nil => .nil | .cons _ _ => .cons .nil (valSnd p)
  | .cons _ _ => .cons valTrue (valSnd p)
/-- `valNatConsBit` computes `2 * n + (if b then 1 else 0)` on `natToVal`. -/
theorem valNatConsBit_nat (b : Bool) (n : Nat) :
    valNatConsBit (.cons (boolToVal b) (natToVal n)) =
      natToVal ((if b then 1 else 0) + 2 * n) := by
  cases b with
  | false =>
      cases n with
      | zero => simp [valNatConsBit, valFst, valSnd, natToVal_zero, boolToVal]
      | succ m =>
          have hpos : 0 < 2 * (m + 1) := by omega
          have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
          have hmod : decide ((2 * (m + 1)) % 2 = 1) = false := by
            have : (2 * (m + 1)) % 2 = 0 := by omega
            simp [this]
          have hne : natToVal (m + 1) = .cons (boolToVal (decide ((m + 1) % 2 = 1)))
              (natToVal ((m + 1) / 2)) := by
            dsimp only [natToVal]; rw [natBits_pos (Nat.succ_pos m)]; rfl
          simp only [valNatConsBit, valFst, valSnd, boolToVal, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_add]
          rw [hne]; dsimp only [natToVal]
          rw [natBits_pos hpos, hdiv, hmod]
          conv_rhs => rw [natBits_pos (Nat.succ_pos m)]
          rfl
  | true =>
      have hpos : 0 < 1 + 2 * n := by omega
      have hdiv : (1 + 2 * n) / 2 = n := by omega
      have hmod : decide ((1 + 2 * n) % 2 = 1) = true := by
        have : (1 + 2 * n) % 2 = 1 := by omega
        simp [this]
      simp only [valNatConsBit, valFst, valSnd, boolToVal, valTrue, ↓reduceIte, natToVal]
      rw [natBits_pos hpos, hdiv, hmod]; rfl
/-- `valNatConsBit` is `ValPolyComp`. -/
theorem vp_valNatConsBit : ValPolyComp valNatConsBit :=
  vp_ite vp_fst (vp_pair (vp_const valTrue) vp_snd)
    (vp_ite vp_snd (vp_pair (vp_const .nil) vp_snd) (vp_const .nil))
/-- Parallel bit-by-bit fold over two `Word`s `(u, v)` with step `step (.cons b1 (.cons b2 cur))`,
padding the shorter word with `false` (`.nil`). -/
def valBitZipFold (step : Val → Val) (u v init : Val) : Val :=
  let st := valFoldAux
    (fun a =>
      let b1 := valFst a; let ac := valFst (valSnd a)
      let vRem := valFst ac; let cur := valSnd ac
      .cons (valSnd vRem) (step (.cons b1 (.cons (valFst vRem) cur))))
    u (.cons v init) .nil
  valFoldAux (fun a => step (.cons .nil (.cons (valFst a) (valFst (valSnd a)))))
    (valFst st) (valSnd st) .nil
/-- Reference parallel bit-by-bit fold on Lean `Word`s. -/
def wordBitZipFold {α : Type} (step : Bool → Bool → α → α) : Word → Word → α → α
  | [], [], cur => cur
  | [], b2 :: v, cur => wordBitZipFold step [] v (step false b2 cur)
  | b1 :: u, [], cur => wordBitZipFold step u [] (step b1 false cur)
  | b1 :: u, b2 :: v, cur => wordBitZipFold step u v (step b1 b2 cur)
/-- Simulation theorem: `valBitZipFold` faithfully implements `wordBitZipFold` on `wordToVal`. -/
theorem valBitZipFold_word {α : Type} (enc : α → Val) (step : Bool → Bool → α → α)
    (stepV : Val → Val)
    (hstep : ∀ b1 b2 cur,
      stepV (.cons (boolToVal b1) (.cons (boolToVal b2) (enc cur))) = enc (step b1 b2 cur))
    (u v : Word) (init : α) :
    valBitZipFold stepV (wordToVal u) (wordToVal v) (enc init) = enc (wordBitZipFold step u v init) := by
  have htail : ∀ (vs : Word) (cur : α),
      valFoldAux (fun a => stepV (.cons .nil (.cons (valFst a) (valFst (valSnd a)))))
        (wordToVal vs) (enc cur) .nil = enc (wordBitZipFold step [] vs cur) := by
    intro vs; induction vs with
    | nil => intro cur; simp [wordToVal, valFoldAux, wordBitZipFold]
    | cons b2 vs ih =>
        intro cur
        simp only [wordBitZipFold]
        change valFoldAux _ (wordToVal vs)
          (stepV (Val.cons (boolToVal false) (Val.cons (boolToVal b2) (enc cur)))) Val.nil =
            enc (wordBitZipFold step [] vs (step false b2 cur))
        rw [hstep]; exact ih _
  dsimp only [valBitZipFold]
  induction u generalizing v init with
  | nil => exact htail v init
  | cons b1 us ih =>
      cases v with
      | nil =>
          simp only [wordBitZipFold]
          let s1 := stepV (Val.cons (boolToVal b1) (Val.cons (boolToVal false) (enc init)))
          change (let st := valFoldAux _ (wordToVal us) (Val.cons (wordToVal []) s1) Val.nil
            valFoldAux _ (valFst st) (valSnd st) Val.nil) =
            enc (wordBitZipFold step us [] (step b1 false init))
          dsimp only [s1]; rw [hstep]; exact ih [] _
      | cons b2 vs =>
          simp only [wordBitZipFold]
          let s1 := stepV (Val.cons (boolToVal b1) (Val.cons (boolToVal b2) (enc init)))
          change (let st := valFoldAux _ (wordToVal us) (Val.cons (wordToVal vs) s1) Val.nil
            valFoldAux _ (valFst st) (valSnd st) Val.nil) =
            enc (wordBitZipFold step us vs (step b1 b2 init))
          dsimp only [s1]; rw [hstep]; exact ih vs _
/-- `ValPolyComp` closure for `valBitZipFold` when each step increases `encSize cur` by at most `cD`. -/
theorem vp_valBitZipFold {stepV : Val → Val} (hstep : ValPolyComp stepV) (cD : Nat)
    (hsz : ∀ b1 b2 cur : Val, encSize (stepV (.cons b1 (.cons b2 cur))) ≤ encSize cur + cD) :
    ValPolyComp (fun a => valBitZipFold stepV (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have h1 : ValPolyComp (fun a => valFoldAux
      (fun p =>
        let b1 := valFst p; let ac := valFst (valSnd p)
        let vRem := valFst ac; let cur := valSnd ac
        .cons (valSnd vRem) (stepV (.cons b1 (.cons (valFst vRem) cur))))
      (valFst a) (.cons (valFst (valSnd a)) (valSnd (valSnd a))) .nil) :=
    vp_fold_add
      (vp_pair (vp_sndOf (vp_fstOf vp_p2))
        (vp_map3 hstep vp_fst (vp_fstOf (vp_fstOf vp_p2)) (vp_sndOf vp_p2)))
      (cD + 4) 1
      (fun h acc ctx => by
        dsimp only [valFst, valSnd]; rw [Nat.pow_one]
        have hs := hsz h (valFst (valFst acc)) (valSnd acc)
        have h1 : encSize (valSnd (valFst acc)) ≤ encSize (valFst acc) := by
          cases valFst acc with | nil => exact Nat.le_refl _ | cons x y => simp [valSnd, encSize]
        have hc := encSize_pos ctx; have hh := encSize_pos h
        have hmul : cD + 4 ≤ (cD + 4) * (encSize h + encSize ctx) :=
          Nat.le_mul_of_pos_right _ (by omega)
        cases acc with
        | nil => simp [valFst, valSnd, encSize] at hs h1 ⊢; omega
        | cons x y => simp [valFst, valSnd, encSize] at hs h1 ⊢; omega)
      vp_fst (vp_pair vp_p2 vp_t2) (vp_const .nil)
  have h2 : ValPolyComp (fun st => valFoldAux
      (fun p => stepV (.cons .nil (.cons (valFst p) (valFst (valSnd p)))))
      (valFst st) (valSnd st) .nil) :=
    vp_fold_add
      (vp_map3 hstep (vp_const .nil) vp_fst vp_p2)
      (cD + 1) 1
      (fun h acc ctx => by
        dsimp only [valFst, valSnd]; rw [Nat.pow_one]
        have hs := hsz .nil h acc; have hc := encSize_pos ctx; have hh := encSize_pos h
        have hmul : cD + 1 ≤ (cD + 1) * (encSize h + encSize ctx) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega)
      vp_fst vp_snd (vp_const .nil)
  exact vp_comp h2 h1

/-! ### Binary `Nat` Arithmetic via `valBitZipFold` (`add`, `sub`, `xor`, `eq`, `lt`, `le`, `max`, `mul`) -/
private def addBitStep (b1 b2 : Bool) (st : Word × Bool) : Word × Bool :=
  let s := xor (xor b1 b2) st.2
  let c := (b1 && b2) || (xor b1 b2 && st.2)
  (s :: st.1, c)
private def valAddBitStep (a : Val) : Val :=
  let b1 := valFst a; let b2 := valFst (valSnd a); let st := valSnd (valSnd a)
  let out := valFst st; let cy := valSnd st
  let x12 := valXorB (.cons b1 b2)
  .cons (.cons (valXorB (.cons x12 cy)) out) (valOr (.cons (valAnd (.cons b1 b2)) (valAnd (.cons x12 cy))))
private theorem vp_valAddBitStep : ValPolyComp valAddBitStep :=
  vp_let (vp_map2 vp_valXorB vp_fst vp_p2)
    (vp_pair
      (vp_pair (vp_map2 vp_valXorB vp_fst (vp_sndOf (vp_sndOf vp_t2))) (vp_fstOf (vp_sndOf vp_t2)))
      (vp_map2 vp_valOr
        (vp_map2 vp_valAnd vp_p2 vp_p3)
        (vp_map2 vp_valAnd vp_fst (vp_sndOf (vp_sndOf vp_t2)))))
/-- Binary addition on canonical `natToVal` pairs `.cons a b`. -/
def valNatAdd (p : Val) : Val :=
  let st := valBitZipFold valAddBitStep (valFst p) (valSnd p) (.cons .nil .nil)
  valStripHeadFalse (match valSnd st with | .nil => valFst st | .cons _ _ => .cons valTrue (valFst st))
private theorem wordToNat_append_rev (out r : Word) :
    SanthanamMA1LowerBound.wordToNat (out.reverse ++ r) =
      SanthanamMA1LowerBound.wordToNat out.reverse +
        2 ^ out.length * SanthanamMA1LowerBound.wordToNat r := by
  have h : ∀ u v : Word, SanthanamMA1LowerBound.wordToNat (u ++ v) =
      SanthanamMA1LowerBound.wordToNat u + 2 ^ u.length * SanthanamMA1LowerBound.wordToNat v := by
    intro u; induction u with
    | nil => intro v; simp [SanthanamMA1LowerBound.wordToNat]
    | cons b us ih =>
        intro v; simp only [List.cons_append, SanthanamMA1LowerBound.wordToNat, ih,
          List.length_cons, Nat.pow_succ, Nat.mul_add]
        rw [Nat.mul_comm (2 ^ us.length) 2, Nat.mul_assoc]; omega
  simpa only [List.length_reverse] using h out.reverse r
private theorem wordBitZipFold_add_spec (u v out : Word) (cy : Bool) :
    let st := wordBitZipFold addBitStep u v (out, cy)
    let full := (if st.2 then true :: st.1 else st.1).reverse
    SanthanamMA1LowerBound.wordToNat full =
      SanthanamMA1LowerBound.wordToNat out.reverse +
        2 ^ out.length * (SanthanamMA1LowerBound.wordToNat u +
          SanthanamMA1LowerBound.wordToNat v + if cy then 1 else 0) := by
  induction u generalizing v out cy with
  | nil =>
      induction v generalizing out cy with
      | nil =>
          simp only [wordBitZipFold, SanthanamMA1LowerBound.wordToNat]
          cases cy with
          | false => simp
          | true =>
              simp only [↓reduceIte, List.reverse_cons, wordToNat_append_rev]
              simp [SanthanamMA1LowerBound.wordToNat]
      | cons b2 vs ihv =>
          simp only [wordBitZipFold, addBitStep]
          have h := ihv (xor (xor false b2) cy :: out) ((false && b2) || (xor false b2 && cy))
          dsimp only at h; rw [h]
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat]
          cases b2 <;> cases cy <;> simp [SanthanamMA1LowerBound.wordToNat] <;> ring
  | cons b1 us ihu =>
      cases v with
      | nil =>
          simp only [wordBitZipFold, addBitStep]
          have h := ihu [] (xor (xor b1 false) cy :: out) ((b1 && false) || (xor b1 false && cy))
          dsimp only at h; rw [h]
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat]
          cases b1 <;> cases cy <;> simp [SanthanamMA1LowerBound.wordToNat] <;> ring
      | cons b2 vs =>
          simp only [wordBitZipFold, addBitStep]
          have h := ihu vs (xor (xor b1 b2) cy :: out) ((b1 && b2) || (xor b1 b2 && cy))
          dsimp only at h; rw [h]
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat]
          cases b1 <;> cases b2 <;> cases cy <;> simp [SanthanamMA1LowerBound.wordToNat] <;> ring
/-- `valNatAdd` computes `a + b` on canonical `natToVal` pairs. -/
theorem valNatAdd_nat (a b : Nat) : valNatAdd (.cons (natToVal a) (natToVal b)) = natToVal (a + b) := by
  have hz := valBitZipFold_word (fun p : Word × Bool => .cons (wordToVal p.1) (boolToVal p.2))
    addBitStep valAddBitStep
    (fun b1 b2 ⟨o, c⟩ => by
      dsimp only [valAddBitStep, addBitStep, valFst, valSnd]
      rw [valXorB_bool, valXorB_bool, valAnd_bool, valAnd_bool, valOr_bool]; rfl)
    (natBits a) (natBits b) ([], false)
  dsimp only [wordToVal, boolToVal] at hz
  dsimp only [valNatAdd, valFst, valSnd, natToVal]
  rw [hz]
  have hs := wordBitZipFold_add_spec (natBits a) (natBits b) [] false
  simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.one_mul,
    SanthanamMA1LowerBound.wordToNat, Nat.zero_add, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, wordToNat_natBits] at hs
  set st := wordBitZipFold addBitStep (natBits a) (natBits b) ([], false)
  cases hst : st.2 with
  | false =>
      simp only [hst, Bool.false_eq_true, ↓reduceIte] at hs
      dsimp only [valFst, valSnd, boolToVal]
      have := valStripHeadFalse_rev_word st.1.reverse
      rw [List.reverse_reverse, hs] at this; exact this
  | true =>
      simp only [hst, ↓reduceIte] at hs
      dsimp only [valFst, valSnd, boolToVal, valTrue]
      have := valStripHeadFalse_rev_word (true :: st.1).reverse
      rw [List.reverse_reverse, hs] at this; exact this
/-- `valNatAdd` is `ValPolyComp`. -/
theorem vp_valNatAdd : ValPolyComp valNatAdd := by
  have hstep_sz : ∀ b1 b2 cur : Val, encSize (valAddBitStep (.cons b1 (.cons b2 cur))) ≤ encSize cur + 10 := by
    intro b1 b2 cur
    have h1 := encSize_valXorB_le (.cons (valXorB (.cons b1 b2)) (valSnd cur))
    have h2 := encSize_valOr_le (.cons (valAnd (.cons b1 b2))
      (valAnd (.cons (valXorB (.cons b1 b2)) (valSnd cur))))
    dsimp only [valAddBitStep, valFst, valSnd]
    cases cur with
    | nil => dsimp only [valFst, valSnd, encSize] at h1 h2 ⊢; omega
    | cons o c => dsimp only [valFst, valSnd, encSize] at h1 h2 ⊢; omega
  exact vp_let (vp_map3 (vp_valBitZipFold vp_valAddBitStep 10 hstep_sz) vp_fst vp_snd (vp_const (.cons .nil .nil)))
    (vp_comp vp_valStripHeadFalse (vp_ite (vp_sndOf vp_fst)
      (vp_pair (vp_const valTrue) (vp_fstOf vp_fst)) (vp_fstOf vp_fst)))
private def subBitStep (b1 b2 : Bool) (st : Word × Bool) : Word × Bool :=
  let d := xor (xor b1 b2) st.2
  let br := (!b1 && (b2 || st.2)) || (b2 && st.2)
  (d :: st.1, br)
private def valSubBitStep (a : Val) : Val :=
  let b1 := valFst a; let b2 := valFst (valSnd a); let st := valSnd (valSnd a)
  let out := valFst st; let br := valSnd st
  .cons (.cons (valXorB (.cons (valXorB (.cons b1 b2)) br)) out)
    (valOr (.cons (valAnd (.cons (valNot b1) (valOr (.cons b2 br)))) (valAnd (.cons b2 br))))
private theorem vp_valSubBitStep : ValPolyComp valSubBitStep :=
  vp_pair
    (vp_pair (vp_map2 vp_valXorB (vp_map2 vp_valXorB vp_fst vp_p2) (vp_sndOf vp_t2)) (vp_fstOf vp_t2))
    (vp_map2 vp_valOr
      (vp_map2 vp_valAnd (vp_comp vp_valNot vp_fst) (vp_map2 vp_valOr vp_p2 (vp_sndOf vp_t2)))
      (vp_map2 vp_valAnd vp_p2 (vp_sndOf vp_t2)))
/-- Truncating subtraction on canonical `natToVal` pairs `.cons a b` (`a - b`). -/
def valNatSub (p : Val) : Val :=
  let st := valBitZipFold valSubBitStep (valFst p) (valSnd p) (.cons .nil .nil)
  match valSnd st with | .nil => valStripHeadFalse (valFst st) | .cons _ _ => .nil
private theorem wordBitZipFold_sub_spec (u v out : Word) (br : Bool) :
    let st := wordBitZipFold subBitStep u v (out, br)
    (st.2 = false ↔ SanthanamMA1LowerBound.wordToNat v + (if br then 1 else 0) ≤
      SanthanamMA1LowerBound.wordToNat u) ∧
    (st.2 = false → SanthanamMA1LowerBound.wordToNat st.1.reverse =
      SanthanamMA1LowerBound.wordToNat out.reverse +
        2 ^ out.length * (SanthanamMA1LowerBound.wordToNat u -
          (SanthanamMA1LowerBound.wordToNat v + if br then 1 else 0))) := by
  induction u generalizing v out br with
  | nil =>
      induction v generalizing out br with
      | nil =>
          simp only [wordBitZipFold, SanthanamMA1LowerBound.wordToNat]
          cases br <;> simp
      | cons b2 vs ihv =>
          simp only [wordBitZipFold, subBitStep]
          have h := ihv (xor (xor false b2) br :: out) ((!false && (b2 || br)) || (b2 && br))
          dsimp only at h
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat] at h ⊢
          rcases h with ⟨hiff, hval⟩
          constructor
          · rw [hiff]; cases b2 <;> cases br <;> simp
          · intro hf; have hle := hiff.mp hf; rw [hval hf]
            cases b2 <;> cases br <;> simp [SanthanamMA1LowerBound.wordToNat] at hle ⊢
  | cons b1 us ihu =>
      cases v with
      | nil =>
          simp only [wordBitZipFold, subBitStep]
          have h := ihu [] (xor (xor b1 false) br :: out) ((!b1 && (false || br)) || (false && br))
          dsimp only at h
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat] at h ⊢
          rcases h with ⟨hiff, hval⟩
          constructor
          · rw [hiff]; cases b1 <;> cases br <;> simp; omega
          · intro hf; have hle := hiff.mp hf; rw [hval hf]
            set P := 2 ^ out.length; set U := SanthanamMA1LowerBound.wordToNat us
            cases b1 <;> cases br <;> simp [SanthanamMA1LowerBound.wordToNat] at hle ⊢
            · ring
            · rw [show 2 * U - 1 = 1 + 2 * (U - 1) by omega]; ring
            · ring
            · ring
      | cons b2 vs =>
          simp only [wordBitZipFold, subBitStep]
          have h := ihu vs (xor (xor b1 b2) br :: out) ((!b1 && (b2 || br)) || (b2 && br))
          dsimp only at h
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat] at h ⊢
          rcases h with ⟨hiff, hval⟩
          constructor
          · rw [hiff]; cases b1 <;> cases b2 <;> cases br <;> simp <;> omega
          · intro hf; have hle := hiff.mp hf; rw [hval hf]
            set P := 2 ^ out.length
            set U := SanthanamMA1LowerBound.wordToNat us
            set V := SanthanamMA1LowerBound.wordToNat vs
            cases b1 <;> cases b2 <;> cases br <;> simp [SanthanamMA1LowerBound.wordToNat] at hle ⊢
            · rw [show 2 * U - 2 * V = 2 * (U - V) by omega]; ring
            · rw [show 2 * U - (2 * V + 1) = 1 + 2 * (U - (V + 1)) by omega]; ring
            · rw [show 2 * U - (1 + 2 * V) = 1 + 2 * (U - (V + 1)) by omega]; ring
            · rw [show 2 * U - (1 + 2 * V + 1) = 2 * (U - (V + 1)) by omega]; ring
            · rw [show 1 + 2 * U - 2 * V = 1 + 2 * (U - V) by omega]; ring
            · rw [show 1 + 2 * U - (2 * V + 1) = 2 * (U - V) by omega]; ring
            · rw [show 1 + 2 * U - (1 + 2 * V) = 2 * (U - V) by omega]; ring
            · rw [show 1 + 2 * U - (1 + 2 * V + 1) = 1 + 2 * (U - (V + 1)) by omega]; ring
/-- `valNatSub` computes truncating subtraction `a - b` on canonical `natToVal` pairs. -/
theorem valNatSub_nat (a b : Nat) : valNatSub (.cons (natToVal a) (natToVal b)) = natToVal (a - b) := by
  have hz := valBitZipFold_word (fun p : Word × Bool => .cons (wordToVal p.1) (boolToVal p.2))
    subBitStep valSubBitStep
    (fun b1 b2 ⟨o, c⟩ => by
      dsimp only [valSubBitStep, subBitStep, valFst, valSnd]
      rw [valXorB_bool, valXorB_bool, valNot_bool, valOr_bool, valAnd_bool, valAnd_bool, valOr_bool]; rfl)
    (natBits a) (natBits b) ([], false)
  dsimp only [wordToVal, boolToVal] at hz
  dsimp only [valNatSub, valFst, valSnd, natToVal]
  rw [hz]
  have hs := wordBitZipFold_sub_spec (natBits a) (natBits b) [] false
  simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.one_mul,
    SanthanamMA1LowerBound.wordToNat, Nat.zero_add, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, wordToNat_natBits] at hs
  set st := wordBitZipFold subBitStep (natBits a) (natBits b) ([], false)
  cases hst : st.2 with
  | false =>
      have hv := hs.2 hst
      dsimp only [valFst, valSnd, boolToVal]
      have := valStripHeadFalse_rev_word st.1.reverse
      rw [List.reverse_reverse, hv] at this; exact this
  | true =>
      have hnot : ¬ b ≤ a := fun hle => by
        have := hs.1.mpr hle; rw [hst] at this; exact Bool.noConfusion this
      have h0 : a - b = 0 := by omega
      rw [h0, natBits_zero]; rfl
/-- `valNatSub` is `ValPolyComp`. -/
theorem vp_valNatSub : ValPolyComp valNatSub := by
  have hstep_sz : ∀ b1 b2 cur : Val, encSize (valSubBitStep (.cons b1 (.cons b2 cur))) ≤ encSize cur + 10 := by
    intro b1 b2 cur
    have h1 := encSize_valXorB_le (.cons (valXorB (.cons b1 b2)) (valSnd cur))
    have h2 := encSize_valOr_le (.cons (valAnd (.cons (valNot b1) (valOr (.cons b2 (valSnd cur)))))
      (valAnd (.cons b2 (valSnd cur))))
    dsimp only [valSubBitStep, valFst, valSnd]
    cases cur with
    | nil => dsimp only [valFst, valSnd, encSize] at h1 h2 ⊢; omega
    | cons o c => dsimp only [valFst, valSnd, encSize] at h1 h2 ⊢; omega
  exact vp_let (vp_map3 (vp_valBitZipFold vp_valSubBitStep 10 hstep_sz) vp_fst vp_snd (vp_const (.cons .nil .nil)))
    (vp_ite (vp_sndOf vp_fst) (vp_const .nil) (vp_comp vp_valStripHeadFalse (vp_fstOf vp_fst)))
private def xorBitStep (b1 b2 : Bool) (out : Word) : Word := xor b1 b2 :: out
private def valXorBitStep (a : Val) : Val :=
  .cons (valXorB (.cons (valFst a) (valFst (valSnd a)))) (valSnd (valSnd a))
/-- Bitwise XOR on canonical `natToVal` pairs `.cons a b`. -/
def valNatXor (p : Val) : Val :=
  valStripHeadFalse (valBitZipFold valXorBitStep (valFst p) (valSnd p) .nil)
private theorem wordBitZipFold_xor_spec (u v out : Word) :
    SanthanamMA1LowerBound.wordToNat (wordBitZipFold xorBitStep u v out).reverse =
      SanthanamMA1LowerBound.wordToNat out.reverse +
        2 ^ out.length * (SanthanamMA1LowerBound.wordToNat u ^^^ SanthanamMA1LowerBound.wordToNat v) := by
  have hbit : ∀ (b1 b2 : Bool) (x y : Nat),
      ((if b1 then 1 else 0) + 2 * x) ^^^ ((if b2 then 1 else 0) + 2 * y) =
        (if xor b1 b2 then 1 else 0) + 2 * (x ^^^ y) := by
    intro b1 b2 x y
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero =>
        simp only [Nat.testBit_xor]
        cases b1 <;> cases b2 <;> simp [Nat.testBit_zero]
    | succ k =>
        rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
        have hd : ∀ (b : Bool) (n : Nat), ((if b then 1 else 0) + 2 * n) / 2 = n := by
          intro b n; cases b with | false => simp | true => simp; omega
        rw [hd, hd, hd, Nat.testBit_xor]
  induction u generalizing v out with
  | nil =>
      induction v generalizing out with
      | nil => simp [wordBitZipFold, SanthanamMA1LowerBound.wordToNat]
      | cons b2 vs ihv =>
          simp only [wordBitZipFold, xorBitStep]
          rw [ihv (xor false b2 :: out)]
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat, Nat.zero_xor]
          cases b2 <;> simp [SanthanamMA1LowerBound.wordToNat] <;> ring
  | cons b1 us ihu =>
      cases v with
      | nil =>
          simp only [wordBitZipFold, xorBitStep]
          rw [ihu [] (xor b1 false :: out)]
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat, Nat.xor_zero]
          cases b1 <;> simp [SanthanamMA1LowerBound.wordToNat] <;> ring
      | cons b2 vs =>
          simp only [wordBitZipFold, xorBitStep]
          rw [ihu vs (xor b1 b2 :: out)]
          simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
            SanthanamMA1LowerBound.wordToNat, hbit]
          cases b1 <;> cases b2 <;> simp [SanthanamMA1LowerBound.wordToNat] <;> ring
/-- `valNatXor` computes `a ^^^ b` on canonical `natToVal` pairs. -/
theorem valNatXor_nat (a b : Nat) : valNatXor (.cons (natToVal a) (natToVal b)) = natToVal (a ^^^ b) := by
  have hz := valBitZipFold_word wordToVal xorBitStep valXorBitStep
    (fun b1 b2 o => by dsimp only [valXorBitStep, xorBitStep, valFst, valSnd]; rw [valXorB_bool]; rfl)
    (natBits a) (natBits b) []
  dsimp only [wordToVal] at hz
  dsimp only [valNatXor, valFst, valSnd, natToVal]
  rw [hz]
  have hs := wordBitZipFold_xor_spec (natBits a) (natBits b) []
  simp only [List.reverse_nil, List.length_nil, Nat.pow_zero, Nat.one_mul,
    SanthanamMA1LowerBound.wordToNat, Nat.zero_add, wordToNat_natBits] at hs
  have hst := valStripHeadFalse_rev_word (wordBitZipFold xorBitStep (natBits a) (natBits b) []).reverse
  rw [List.reverse_reverse, hs] at hst; exact hst
/-- `valNatXor` is `ValPolyComp`. -/
theorem vp_valNatXor : ValPolyComp valNatXor := by
  unfold valNatXor
  exact vp_comp vp_valStripHeadFalse
    (vp_map3 (vp_valBitZipFold (vp_pair (vp_map2 vp_valXorB vp_fst vp_p2) vp_t2) 4
      (fun b1 b2 cur => by
        dsimp only [valFst, valSnd, encSize]
        have := encSize_valXorB_le (.cons b1 b2); omega))
      vp_fst vp_snd (vp_const .nil))
private def eqBitStep (b1 b2 cur : Bool) : Bool := (b1 == b2) && cur
private def valEqBitStep (a : Val) : Val :=
  valAnd (.cons (valEqB (.cons (valFst a) (valFst (valSnd a)))) (valSnd (valSnd a)))
/-- Equality test on canonical `natToVal` pairs `.cons a b`. -/
def valNatEq (p : Val) : Val := valBitZipFold valEqBitStep (valFst p) (valSnd p) valTrue
private theorem wordBitZipFold_eq_spec (u v : Word) (cur : Bool) :
    wordBitZipFold eqBitStep u v cur =
      (decide (SanthanamMA1LowerBound.wordToNat u = SanthanamMA1LowerBound.wordToNat v) && cur) := by
  have hstep : ∀ (b1 b2 cur : Bool) (U V : Nat),
      (decide (U = V) && ((b1 == b2) && cur)) =
        (decide ((if b1 then 1 else 0) + 2 * U = (if b2 then 1 else 0) + 2 * V) && cur) := by
    intro b1 b2 cur U V
    by_cases hUV : U = V
    · subst hUV
      have hne1 : ¬ (1 + 2 * U = 2 * U) := by omega
      have hne2 : ¬ (2 * U = 1 + 2 * U) := by omega
      cases b1 <;> cases b2 <;> cases cur <;> simp [hne1, hne2]
    · have hne1 : ¬ (2 * U = 2 * V) := by omega
      have hne2 : ¬ (1 + 2 * U = 1 + 2 * V) := by omega
      have hne3 : ¬ (1 + 2 * U = 2 * V) := by omega
      have hne4 : ¬ (2 * U = 1 + 2 * V) := by omega
      cases b1 <;> cases b2 <;> cases cur <;> simp [hUV, hne1, hne2, hne3, hne4]
  induction u generalizing v cur with
  | nil =>
      induction v generalizing cur with
      | nil => simp [wordBitZipFold]
      | cons b2 vs ihv =>
          simp only [wordBitZipFold, eqBitStep]; rw [ihv]
          have h := hstep false b2 cur 0 (SanthanamMA1LowerBound.wordToNat vs)
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h
          have h0 : SanthanamMA1LowerBound.wordToNat [] = 0 := rfl
          have h1 : SanthanamMA1LowerBound.wordToNat (b2 :: vs) =
              (if b2 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat vs := rfl
          rw [h0, h1]; exact h
  | cons b1 us ihu =>
      cases v with
      | nil =>
          simp only [wordBitZipFold, eqBitStep]; rw [ihu]
          have h := hstep b1 false cur (SanthanamMA1LowerBound.wordToNat us) 0
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h
          have h0 : SanthanamMA1LowerBound.wordToNat [] = 0 := rfl
          have h1 : SanthanamMA1LowerBound.wordToNat (b1 :: us) =
              (if b1 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us := rfl
          rw [h0, h1]; exact h
      | cons b2 vs =>
          simp only [wordBitZipFold, eqBitStep]; rw [ihu]
          have h1 : SanthanamMA1LowerBound.wordToNat (b1 :: us) =
              (if b1 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us := rfl
          have h2 : SanthanamMA1LowerBound.wordToNat (b2 :: vs) =
              (if b2 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat vs := rfl
          rw [h1, h2]
          exact hstep b1 b2 cur (SanthanamMA1LowerBound.wordToNat us)
            (SanthanamMA1LowerBound.wordToNat vs)
/-- `valNatEq` computes `decide (a = b)` on canonical `natToVal` pairs. -/
theorem valNatEq_nat (a b : Nat) :
    valNatEq (.cons (natToVal a) (natToVal b)) = boolToVal (decide (a = b)) := by
  dsimp only [valNatEq, valFst, valSnd, natToVal, valTrue]
  rw [valBitZipFold_word boolToVal eqBitStep valEqBitStep
    (fun b1 b2 cur => by dsimp only [valEqBitStep, eqBitStep, valFst, valSnd]; rw [valEqB_bool, valAnd_bool])
    (natBits a) (natBits b) true, wordBitZipFold_eq_spec, wordToNat_natBits, wordToNat_natBits,
    Bool.and_true]
/-- `valNatEq` is `ValPolyComp`. -/
theorem vp_valNatEq : ValPolyComp valNatEq :=
  vp_map3 (vp_valBitZipFold (vp_map2 vp_valAnd (vp_map2 vp_valEqB vp_fst vp_p2) vp_t2) 3
    (fun b1 b2 cur => by
      dsimp only [valFst, valSnd]
      have := encSize_valAnd_le (.cons (valEqB (.cons b1 b2)) cur); omega))
    vp_fst vp_snd (vp_const valTrue)

private def ltBitStep (b1 b2 cur : Bool) : Bool := if b1 == b2 then cur else !b1
private def valLtBitStep (a : Val) : Val :=
  let b1 := valFst a; let b2 := valFst (valSnd a); let cur := valSnd (valSnd a)
  match valEqB (.cons b1 b2) with | .nil => valNot b1 | .cons _ _ => cur

/-- Strict less-than comparison on canonical `natToVal` pairs `.cons a b`. -/
def valNatLt (p : Val) : Val := valBitZipFold valLtBitStep (valFst p) (valSnd p) .nil

private theorem wordBitZipFold_lt_spec (u v : Word) (cur : Bool) :
    wordBitZipFold ltBitStep u v cur =
      if SanthanamMA1LowerBound.wordToNat u = SanthanamMA1LowerBound.wordToNat v then cur
      else decide (SanthanamMA1LowerBound.wordToNat u < SanthanamMA1LowerBound.wordToNat v) := by
  have hstep : ∀ (b1 b2 cur : Bool) (U V : Nat),
      (if U = V then (if b1 == b2 then cur else !b1) else decide (U < V)) =
        if (if b1 then 1 else 0) + 2 * U = (if b2 then 1 else 0) + 2 * V then cur
        else decide ((if b1 then 1 else 0) + 2 * U < (if b2 then 1 else 0) + 2 * V) := by
    intro b1 b2 cur U V
    by_cases hUV : U = V
    · subst hUV
      have h1 : ¬ (2 * U = 1 + 2 * U) := by omega
      have h2 : ¬ (1 + 2 * U = 2 * U) := by omega
      have h3 : 2 * U < 1 + 2 * U := by omega
      have h4 : ¬ (1 + 2 * U < 2 * U) := by omega
      cases b1 <;> cases b2 <;> simp [h1, h2, h3, h4]
    · by_cases hlt : U < V
      · have h1 : 2 * U < 2 * V := by omega
        have h2 : 2 * U < 1 + 2 * V := by omega
        have h3 : 1 + 2 * U < 2 * V := by omega
        have h4 : 1 + 2 * U < 1 + 2 * V := by omega
        have hn1 : ¬ (2 * U = 2 * V) := by omega
        have hn2 : ¬ (2 * U = 1 + 2 * V) := by omega
        have hn3 : ¬ (1 + 2 * U = 2 * V) := by omega
        have hn4 : ¬ (1 + 2 * U = 1 + 2 * V) := by omega
        cases b1 <;> cases b2 <;> simp [hUV, hlt, h1, h2, h3, h4, hn1, hn2, hn3, hn4]
      · have h1 : ¬ (2 * U < 2 * V) := by omega
        have h2 : ¬ (2 * U < 1 + 2 * V) := by omega
        have h3 : ¬ (1 + 2 * U < 2 * V) := by omega
        have h4 : ¬ (1 + 2 * U < 1 + 2 * V) := by omega
        have hn1 : ¬ (2 * U = 2 * V) := by omega
        have hn2 : ¬ (2 * U = 1 + 2 * V) := by omega
        have hn3 : ¬ (1 + 2 * U = 2 * V) := by omega
        have hn4 : ¬ (1 + 2 * U = 1 + 2 * V) := by omega
        cases b1 <;> cases b2 <;> simp [hUV, hlt, h1, h2, h3, h4, hn1, hn2, hn3, hn4]
  induction u generalizing v cur with
  | nil =>
      induction v generalizing cur with
      | nil => simp [wordBitZipFold]
      | cons b2 vs ihv =>
          simp only [wordBitZipFold, ltBitStep]; rw [ihv]
          have h := hstep false b2 cur 0 (SanthanamMA1LowerBound.wordToNat vs)
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h
          have h0 : SanthanamMA1LowerBound.wordToNat [] = 0 := rfl
          have h1 : SanthanamMA1LowerBound.wordToNat (b2 :: vs) =
              (if b2 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat vs := rfl
          rw [h0, h1]; exact h
  | cons b1 us ihu =>
      cases v with
      | nil =>
          simp only [wordBitZipFold, ltBitStep]; rw [ihu]
          have h := hstep b1 false cur (SanthanamMA1LowerBound.wordToNat us) 0
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at h
          have h0 : SanthanamMA1LowerBound.wordToNat [] = 0 := rfl
          have h1 : SanthanamMA1LowerBound.wordToNat (b1 :: us) =
              (if b1 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us := rfl
          rw [h0, h1]; exact h
      | cons b2 vs =>
          simp only [wordBitZipFold, ltBitStep]; rw [ihu]
          have h1 : SanthanamMA1LowerBound.wordToNat (b1 :: us) =
              (if b1 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us := rfl
          have h2 : SanthanamMA1LowerBound.wordToNat (b2 :: vs) =
              (if b2 then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat vs := rfl
          rw [h1, h2]
          exact hstep b1 b2 cur (SanthanamMA1LowerBound.wordToNat us)
            (SanthanamMA1LowerBound.wordToNat vs)

/-- `valNatLt` computes `decide (a < b)` on canonical `natToVal` pairs. -/
theorem valNatLt_nat (a b : Nat) :
    valNatLt (.cons (natToVal a) (natToVal b)) = boolToVal (decide (a < b)) := by
  dsimp only [valNatLt, valFst, valSnd, natToVal]
  change valBitZipFold valLtBitStep (wordToVal (natBits a)) (wordToVal (natBits b)) (boolToVal false) = _
  rw [valBitZipFold_word boolToVal ltBitStep valLtBitStep
    (fun b1 b2 cur => by
      dsimp only [valLtBitStep, ltBitStep, valFst, valSnd]
      rw [valEqB_bool, valNot_bool]; cases b1 <;> cases b2 <;> rfl)
    (natBits a) (natBits b) false, wordBitZipFold_lt_spec, wordToNat_natBits, wordToNat_natBits]
  split_ifs with h
  · subst h; simp
  · rfl

/-- `valNatLt` is `ValPolyComp`. -/
theorem vp_valNatLt : ValPolyComp valNatLt :=
  vp_map3 (vp_valBitZipFold (vp_ite (vp_map2 vp_valEqB vp_fst vp_p2) vp_t2 (vp_comp vp_valNot vp_fst)) 3
    (fun b1 b2 cur => by
      dsimp only [valFst, valSnd]
      cases valEqB (.cons b1 b2) with
      | nil => dsimp only; have := encSize_valNot_le b1; omega
      | cons _ _ => dsimp only; omega))
    vp_fst vp_snd (vp_const .nil)

/-- Non-strict comparison `a ≤ b` on canonical `natToVal` pairs. -/
def valNatLe (p : Val) : Val := valNot (valNatLt (.cons (valSnd p) (valFst p)))

/-- `valNatLe` computes `decide (a ≤ b)` on canonical `natToVal` pairs. -/
theorem valNatLe_nat (a b : Nat) :
    valNatLe (.cons (natToVal a) (natToVal b)) = boolToVal (decide (a ≤ b)) := by
  dsimp only [valNatLe, valFst, valSnd]
  rw [valNatLt_nat, valNot_bool]
  by_cases h1 : a ≤ b <;> by_cases h2 : b < a <;> simp [h1, h2] <;> omega

/-- `valNatLe` is `ValPolyComp`. -/
theorem vp_valNatLe : ValPolyComp valNatLe := by
  unfold valNatLe; exact vp_comp vp_valNot (vp_map2 vp_valNatLt vp_snd vp_fst)

/-- Maximum `max a b` on canonical `natToVal` pairs. -/
def valNatMax (p : Val) : Val :=
  match valNatLt p with | .nil => valFst p | .cons _ _ => valSnd p

/-- `valNatMax` computes `max a b` on canonical `natToVal` pairs. -/
theorem valNatMax_nat (a b : Nat) :
    valNatMax (.cons (natToVal a) (natToVal b)) = natToVal (max a b) := by
  dsimp only [valNatMax, valFst, valSnd]; rw [valNatLt_nat]
  by_cases h : a < b
  · simp [h, boolToVal, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [h, boolToVal, Nat.max_eq_left (Nat.le_of_not_lt h)]

/-- `valNatMax` is `ValPolyComp`. -/
theorem vp_valNatMax : ValPolyComp valNatMax := vp_ite vp_valNatLt vp_snd vp_fst

/-- Successor `n + 1` on canonical `natToVal`. -/
def valNatSucc (n : Val) : Val := valNatAdd (.cons n (natToVal 1))

/-- `valNatSucc` computes `n + 1` on `natToVal`. -/
theorem valNatSucc_nat (n : Nat) : valNatSucc (natToVal n) = natToVal (n + 1) := valNatAdd_nat n 1

/-- `valNatSucc` is `ValPolyComp`. -/
theorem vp_valNatSucc : ValPolyComp valNatSucc := vp_map2 vp_valNatAdd vp_id (vp_const (natToVal 1))

/-- Predecessor `n - 1` on canonical `natToVal`. -/
def valNatPred (n : Val) : Val := valNatSub (.cons n (natToVal 1))

/-- `valNatPred` computes `n - 1` on `natToVal`. -/
theorem valNatPred_nat (n : Nat) : valNatPred (natToVal n) = natToVal (n - 1) := valNatSub_nat n 1

/-- `valNatPred` is `ValPolyComp`. -/
theorem vp_valNatPred : ValPolyComp valNatPred := vp_map2 vp_valNatSub vp_id (vp_const (natToVal 1))

/-- Exact list spine length returning canonical binary `natToVal (valSpineLen xs)`. -/
def valListLen (xs : Val) : Val :=
  valFoldAux (fun a => valNatSucc (valFst (valSnd a))) xs .nil .nil

/-- `valListLen` computes `natToVal (valSpineLen xs)` on every `Val`. -/
theorem valListLen_eq (xs : Val) : valListLen xs = natToVal (valSpineLen xs) := by
  have hgen : ∀ (ys : Val) (k : Nat),
      valFoldAux (fun a => valNatSucc (valFst (valSnd a))) ys (natToVal k) .nil =
        natToVal (k + valSpineLen ys) := by
    intro ys; induction ys with
    | nil => intro k; simp [valFoldAux, valSpineLen]
    | cons _ t _ iht =>
        intro k
        change valFoldAux (fun a => valNatSucc (valFst (valSnd a))) t
          (valNatSucc (natToVal k)) .nil = natToVal (k + (1 + valSpineLen t))
        rw [valNatSucc_nat, iht (k + 1)]; congr 1; omega
  have h0 := hgen xs 0
  rw [natToVal_zero, Nat.zero_add] at h0; exact h0

/-- `valListLen` on `listToVal` returns `natToVal xs.length`. -/
theorem valListLen_list {α : Type} (enc : α → Val) (xs : List α) :
    valListLen (listToVal enc xs) = natToVal xs.length := by
  rw [valListLen_eq, valSpineLen_listToVal]

/-- `valListLen` on `wordToVal` returns `natToVal w.length`. -/
theorem valListLen_word (w : Word) : valListLen (wordToVal w) = natToVal w.length := by
  rw [valListLen_eq, valSpineLen_wordToVal]

/-- `valListLen` on `natToVal n` returns `natToVal (bitLen n)`. -/
theorem valListLen_nat (n : Nat) :
    valListLen (natToVal n) = natToVal (SanthanamMA1LowerBound.bitLen n) := by
  rw [natToVal, valListLen_word, natBits_length]

/-- Predicate stating every right-spine entry of `v` is a bit-sized value (`encSize ≤ 3`). -/
def valIsBits : Val → Prop
  | .nil => True
  | .cons h t => encSize h ≤ 3 ∧ valIsBits t

/-- Every bit-spine value has `encSize v ≤ 4 * valSpineLen v + 1`. -/
theorem encSize_of_valIsBits {v : Val} (hv : valIsBits v) : encSize v ≤ 4 * valSpineLen v + 1 := by
  induction v with
  | nil => simp [encSize, valSpineLen]
  | cons h t _ iht =>
      have := iht hv.2; have := hv.1
      simp only [encSize, valSpineLen]; omega

private theorem valIsBits_valStripHeadFalse_and_len (v : Val) (hv : valIsBits v) :
    valIsBits (valStripHeadFalse v) ∧ valSpineLen (valStripHeadFalse v) ≤ valSpineLen v := by
  have hgen : ∀ (u r : Val) (st : Val),
      valIsBits u → valIsBits r →
      let out := valFst (valFoldAux
        (fun a =>
          let h := valFst a; let acc := valFst (valSnd a)
          let rv := valFst acc; let s := valSnd acc
          match s with
          | .nil => match h with | .nil => .cons .nil .nil | .cons _ _ => .cons (.cons h .nil) valTrue
          | .cons _ _ => .cons (.cons h rv) valTrue)
        u (.cons r st) .nil)
      valIsBits out ∧ valSpineLen out ≤ valSpineLen u + valSpineLen r := by
    intro u; induction u with
    | nil => intro r st _ hr; exact ⟨hr, by simp [valFoldAux, valFst, valSpineLen]⟩
    | cons h t _ iht =>
        intro r st hu hr
        cases st with
        | nil =>
            cases h with
            | nil =>
                have := iht .nil .nil hu.2 trivial
                simp only [valFoldAux, valFst, valSnd, valSpineLen] at this ⊢; exact ⟨this.1, by omega⟩
            | cons x y =>
                have := iht (.cons (.cons x y) .nil) valTrue hu.2 ⟨hu.1, trivial⟩
                simp only [valFoldAux, valFst, valSnd, valSpineLen] at this ⊢; exact ⟨this.1, by omega⟩
        | cons _ _ =>
            have := iht (.cons h r) valTrue hu.2 ⟨hu.1, hr⟩
            simp only [valFoldAux, valFst, valSnd, valSpineLen] at this ⊢; exact ⟨this.1, by omega⟩
  simpa only [valStripHeadFalse, valSpineLen, Nat.add_zero] using hgen v .nil .nil hv trivial

/-- Tight spine-length and bit-shape bound for `valNatAdd` (`≤ max len(a) len(b) + 1`). -/
theorem valNatAdd_bits_and_len (a b : Val) :
    valIsBits (valNatAdd (.cons a b)) ∧
    valSpineLen (valNatAdd (.cons a b)) ≤ max (valSpineLen a) (valSpineLen b) + 1 := by
  have htail : ∀ (ys r c : Val), valIsBits r →
      let st := valFoldAux (fun p => valAddBitStep (.cons .nil (.cons (valFst p) (valFst (valSnd p)))))
        ys (.cons r c) .nil
      valIsBits (valFst st) ∧ valSpineLen (valFst st) ≤ valSpineLen ys + valSpineLen r := by
    intro ys; induction ys with
    | nil => intro r c hr; exact ⟨hr, by simp [valFoldAux, valFst, valSpineLen]⟩
    | cons h t _ iht =>
        intro r c hr
        have h1 := iht (.cons (valXorB (.cons (valXorB (.cons .nil h)) c)) r)
          (valOr (.cons (valAnd (.cons .nil h)) (valAnd (.cons (valXorB (.cons .nil h)) c))))
          ⟨encSize_valXorB_le _, hr⟩
        simp only [valFoldAux, valAddBitStep, valFst, valSnd, valSpineLen] at h1 ⊢
        exact ⟨h1.1, by omega⟩
  have hmain : ∀ (xs ys r c : Val), valIsBits r →
      let st := valBitZipFold valAddBitStep xs ys (.cons r c)
      valIsBits (valFst st) ∧ valSpineLen (valFst st) ≤ max (valSpineLen xs) (valSpineLen ys) + valSpineLen r := by
    intro xs; induction xs with
    | nil =>
        intro ys r c hr
        have := htail ys r c hr
        simp only [valBitZipFold, valFoldAux, valFst, valSnd, valSpineLen, Nat.zero_max] at this ⊢
        exact this
    | cons h t _ iht =>
        intro ys r c hr
        have h1 := iht (valSnd ys)
          (.cons (valXorB (.cons (valXorB (.cons h (valFst ys))) c)) r)
          (valOr (.cons (valAnd (.cons h (valFst ys))) (valAnd (.cons (valXorB (.cons h (valFst ys))) c))))
          ⟨encSize_valXorB_le _, hr⟩
        simp only [valBitZipFold, valFoldAux, valAddBitStep, valFst, valSnd, valSpineLen] at h1 ⊢
        cases ys with
        | nil => simp only [valSnd, valSpineLen] at h1 ⊢; exact ⟨h1.1, by omega⟩
        | cons _ _ => simp only [valSnd, valSpineLen] at h1 ⊢; exact ⟨h1.1, by omega⟩
  have hm := hmain a b .nil .nil trivial
  simp only [valSpineLen, Nat.add_zero] at hm
  set st := valBitZipFold valAddBitStep a b (.cons .nil .nil)
  set out := match valSnd st with | .nil => valFst st | .cons _ _ => .cons valTrue (valFst st)
  change valIsBits (valStripHeadFalse out) ∧
    valSpineLen (valStripHeadFalse out) ≤ max (valSpineLen a) (valSpineLen b) + 1
  dsimp only [out]
  cases valSnd st with
  | nil =>
      dsimp only; have hs := valIsBits_valStripHeadFalse_and_len _ hm.1; exact ⟨hs.1, by omega⟩
  | cons _ _ =>
      dsimp only
      have hs := valIsBits_valStripHeadFalse_and_len (.cons valTrue (valFst st)) ⟨by decide, hm.1⟩
      simp only [valSpineLen] at hs; exact ⟨hs.1, by omega⟩

/-- Tight spine-length and bit-shape bound for `valNatXor` (`≤ max len(a) len(b)`). -/
theorem valNatXor_bits_and_len (a b : Val) :
    valIsBits (valNatXor (.cons a b)) ∧
    valSpineLen (valNatXor (.cons a b)) ≤ max (valSpineLen a) (valSpineLen b) := by
  have htail : ∀ (ys r : Val), valIsBits r →
      let out := valFoldAux (fun p => valXorBitStep (.cons .nil (.cons (valFst p) (valFst (valSnd p)))))
        ys r .nil
      valIsBits out ∧ valSpineLen out ≤ valSpineLen ys + valSpineLen r := by
    intro ys; induction ys with
    | nil => intro r hr; exact ⟨hr, by simp [valFoldAux, valSpineLen]⟩
    | cons h t _ iht =>
        intro r hr
        have h1 := iht (.cons (valXorB (.cons .nil h)) r) ⟨encSize_valXorB_le _, hr⟩
        simp only [valFoldAux, valXorBitStep, valFst, valSnd, valSpineLen] at h1 ⊢
        exact ⟨h1.1, by omega⟩
  have hmain : ∀ (xs ys r : Val), valIsBits r →
      let out := valBitZipFold valXorBitStep xs ys r
      valIsBits out ∧ valSpineLen out ≤ max (valSpineLen xs) (valSpineLen ys) + valSpineLen r := by
    intro xs; induction xs with
    | nil =>
        intro ys r hr
        have := htail ys r hr
        simp only [valBitZipFold, valFoldAux, valFst, valSnd, valSpineLen, Nat.zero_max] at this ⊢
        exact this
    | cons h t _ iht =>
        intro ys r hr
        have h1 := iht (valSnd ys) (.cons (valXorB (.cons h (valFst ys))) r) ⟨encSize_valXorB_le _, hr⟩
        simp only [valBitZipFold, valFoldAux, valXorBitStep, valFst, valSnd, valSpineLen] at h1 ⊢
        cases ys with
        | nil => simp only [valSnd, valSpineLen] at h1 ⊢; exact ⟨h1.1, by omega⟩
        | cons _ _ => simp only [valSnd, valSpineLen] at h1 ⊢; exact ⟨h1.1, by omega⟩
  have hm := hmain a b .nil trivial
  simp only [valSpineLen, Nat.add_zero] at hm
  change valIsBits (valStripHeadFalse (valBitZipFold valXorBitStep a b .nil)) ∧
    valSpineLen (valStripHeadFalse (valBitZipFold valXorBitStep a b .nil)) ≤
      max (valSpineLen a) (valSpineLen b)
  have hs := valIsBits_valStripHeadFalse_and_len _ hm.1
  exact ⟨hs.1, by omega⟩

/-- `valListLen` is `ValPolyComp`. -/
theorem vp_valListLen : ValPolyComp valListLen := by
  have hstep : ValPolyComp (fun a => valNatSucc (valFst (valSnd a))) := vp_comp vp_valNatSucc vp_p2
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  have hbd : ∀ (xs acc ctx : Val),
      valFoldBound (fun a => valNatSucc (valFst (valSnd a))) xs acc ctx
        (9 * (encSize (.cons xs (.cons acc ctx))) + 12) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        4 * (valSpineLen ac + 2 * valSpineLen ys + 1) + 1 ≤ M →
        valFoldBound (fun a => valNatSucc (valFst (valSnd a))) ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons _ t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          have h1 := valNatAdd_bits_and_len ac (natToVal 1)
          have hsz1 : encSize (valNatSucc ac) ≤ 4 * (max (valSpineLen ac) 1 + 1) + 1 := by
            have := encSize_of_valIsBits h1.1
            dsimp only [valNatSucc]; omega
          have hsp1 : valSpineLen (valNatSucc ac) ≤ max (valSpineLen ac) 1 + 1 := by
            dsimp only [valNatSucc]; omega
          simp only [valSpineLen] at hM
          exact iht (valNatSucc ac) M (by omega) (by omega)
    refine hgen xs acc (9 * encSize (.cons xs (.cons acc ctx)) + 12)
      (by simp [encSize]; omega) ?_
    have h1 := valSpineLen_le_encSize acc
    have h2 := valSpineLen_le_encSize xs
    simp only [encSize]; omega
  exact vp_fold hstep ⟨21, 1, by decide, fun xs acc ctx => by
    have h1 := hbd xs acc ctx
    have hpos := encSize_pos (.cons xs (.cons acc ctx))
    simp only [Nat.pow_one]
    exact valFoldBound_mono (by omega) h1⟩ vp_id (vp_const .nil) (vp_const .nil)

/-- Drop `valSpineLen u` elements from the front of a right-spine `Val` list. -/
def valDropBy (u xs : Val) : Val :=
  valFoldAux (fun a => valSnd (valFst (valSnd a))) u xs .nil

/-- `valDropBy` computes `List.drop (valSpineLen u)` on `listToVal`. -/
theorem valDropBy_list {α : Type} (enc : α → Val) (u : Val) (xs : List α) :
    valDropBy u (listToVal enc xs) = listToVal enc (xs.drop (valSpineLen u)) := by
  induction u generalizing xs with
  | nil => simp [valDropBy, valFoldAux, valSpineLen]
  | cons _ t _ iht =>
      cases xs with
      | nil => simpa [valDropBy, valFoldAux, valFst, valSnd, valSpineLen, listToVal] using iht []
      | cons x xs =>
          have h := iht xs
          simp only [valDropBy, valFoldAux, valFst, valSnd, valSpineLen, listToVal] at h ⊢
          rw [h, Nat.add_comm 1]; rfl

/-- `valDropBy` computes `List.drop (valSpineLen u)` on `wordToVal`. -/
theorem valDropBy_word (u : Val) (w : Word) :
    valDropBy u (wordToVal w) = wordToVal (w.drop (valSpineLen u)) := by
  simpa only [wordToVal_eq_listToVal] using valDropBy_list boolToVal u w

/-- `valDropBy` never increases `encSize`. -/
theorem encSize_valDropBy_le (u xs : Val) : encSize (valDropBy u xs) ≤ encSize xs := by
  induction u generalizing xs with
  | nil => exact Nat.le_refl _
  | cons _ t _ iht =>
      have h1 : encSize (valSnd xs) ≤ encSize xs := by
        cases xs with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
      exact Nat.le_trans (iht (valSnd xs)) h1

/-- `valDropBy u xs` is `.nil` iff `valSpineLen xs ≤ valSpineLen u`. -/
theorem valDropBy_eq_nil_iff (u xs : Val) :
    valDropBy u xs = .nil ↔ valSpineLen xs ≤ valSpineLen u := by
  induction u generalizing xs with
  | nil => cases xs <;> simp [valDropBy, valFoldAux, valSpineLen]
  | cons _ t _ iht =>
      cases xs with
      | nil =>
          change valDropBy t .nil = .nil ↔ 0 ≤ 1 + valSpineLen t
          exact ⟨fun _ => Nat.zero_le _, fun _ => (iht .nil).mpr (Nat.zero_le _)⟩
      | cons _ xt =>
          change valDropBy t xt = .nil ↔ 1 + valSpineLen xt ≤ 1 + valSpineLen t
          rw [iht xt]; omega

/-- `valDropBy` is `ValPolyComp` on pairs `.cons u xs`. -/
theorem vp_valDropBy : ValPolyComp (fun p => valDropBy (valFst p) (valSnd p)) :=
  vp_fold_add (vp_sndOf vp_p2) 1 1
    (fun h acc ctx => by
      have : encSize (valSnd acc) ≤ encSize acc := by
        cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
      have := encSize_pos h; have := encSize_pos ctx
      change encSize (valSnd acc) ≤ encSize acc + 1 * (encSize h + encSize ctx) ^ 1
      rw [Nat.pow_one, Nat.one_mul]; omega)
    vp_fst vp_snd (vp_const .nil)

private def takeStep (a : Val) : Val :=
  let p := valFst (valSnd a)
  match valSnd p with
  | .nil => p
  | .cons _ _ => .cons (.cons (valFst (valSnd p)) (valFst p)) (valSnd (valSnd p))

/-- Take the first `valSpineLen u` elements of a right-spine `Val` list. -/
def valTakeBy (u xs : Val) : Val :=
  valRev (valFst (valFoldAux takeStep u (.cons .nil xs) .nil))

/-- `valTakeBy` computes `List.take (valSpineLen u)` on `listToVal`. -/
theorem valTakeBy_list {α : Type} (enc : α → Val) (u : Val) (xs : List α) :
    valTakeBy u (listToVal enc xs) = listToVal enc (xs.take (valSpineLen u)) := by
  have hgen : ∀ (v : Val) (revPre ys : List α),
      valFst (valFoldAux takeStep v (.cons (listToVal enc revPre) (listToVal enc ys)) .nil) =
      listToVal enc ((ys.take (valSpineLen v)).reverseAux revPre) := by
    intro v; induction v with
    | nil => intro revPre ys; simp [valFoldAux, valFst, valSpineLen]
    | cons _ t _ iht =>
        intro revPre ys
        cases ys with
        | nil =>
            simpa only [valFoldAux, takeStep, valFst, valSnd, listToVal, valSpineLen, List.take_nil,
              List.reverseAux_nil] using iht revPre []
        | cons y ys =>
            have h := iht (y :: revPre) ys
            change valFst (valFoldAux takeStep t (.cons (listToVal enc (y :: revPre)) (listToVal enc ys)) .nil) = _
            rw [h, valSpineLen, Nat.add_comm 1]; rfl
  have h0 := hgen u [] xs
  dsimp only [listToVal] at h0
  dsimp only [valTakeBy]
  rw [h0, valRev_list]
  change listToVal enc (xs.take (valSpineLen u)).reverse.reverse = _
  rw [List.reverse_reverse]

/-- `valTakeBy` computes `List.take (valSpineLen u)` on `wordToVal`. -/
theorem valTakeBy_word (u : Val) (w : Word) :
    valTakeBy u (wordToVal w) = wordToVal (w.take (valSpineLen u)) := by
  simpa only [wordToVal_eq_listToVal] using valTakeBy_list boolToVal u w

/-- `valTakeBy` preserves `valIsBits` and bounds `valSpineLen` by `valSpineLen u`. -/
theorem valTakeBy_bits_and_len (u xs : Val) (hx : valIsBits xs) :
    valIsBits (valTakeBy u xs) ∧ valSpineLen (valTakeBy u xs) ≤ valSpineLen u := by
  have hrev : ∀ a b : Val, valIsBits a → valIsBits b →
      valIsBits (valRevAppend a b) ∧ valSpineLen (valRevAppend a b) = valSpineLen a + valSpineLen b := by
    intro a; induction a with
    | nil => intro b _ hb; exact ⟨hb, by simp [valRevAppend, valFoldAux, valSpineLen]⟩
    | cons h t _ iht =>
        intro b ha hb
        have h1 := iht (.cons h b) ha.2 ⟨ha.1, hb⟩
        simp only [valRevAppend, valFoldAux, valFst, valSnd, valSpineLen] at h1 ⊢
        exact ⟨h1.1, by omega⟩
  have hgen : ∀ (v rev ys : Val), valIsBits rev → valIsBits ys →
      valIsBits (valFst (valFoldAux takeStep v (.cons rev ys) .nil)) ∧
      valSpineLen (valFst (valFoldAux takeStep v (.cons rev ys) .nil)) ≤ valSpineLen v + valSpineLen rev := by
    intro v; induction v with
    | nil => intro rev ys hr _; exact ⟨hr, by simp [valFoldAux, valFst, valSpineLen]⟩
    | cons _ t _ iht =>
        intro rev ys hr hys
        cases ys with
        | nil =>
            have h1 := iht rev .nil hr trivial
            change valIsBits (valFst (valFoldAux takeStep t (.cons rev .nil) .nil)) ∧
              valSpineLen (valFst (valFoldAux takeStep t (.cons rev .nil) .nil)) ≤ 1 + valSpineLen t + valSpineLen rev
            exact ⟨h1.1, by omega⟩
        | cons y yt =>
            have h1 := iht (.cons y rev) yt ⟨hys.1, hr⟩ hys.2
            change valIsBits (valFst (valFoldAux takeStep t (.cons (.cons y rev) yt) .nil)) ∧
              valSpineLen (valFst (valFoldAux takeStep t (.cons (.cons y rev) yt) .nil)) ≤
                1 + valSpineLen t + valSpineLen rev
            simp only [valSpineLen] at h1; exact ⟨h1.1, by omega⟩
  have hg := hgen u .nil xs trivial hx
  have hr := hrev _ .nil hg.1 trivial
  simp only [valTakeBy, valRev, valSpineLen, Nat.add_zero] at hg hr ⊢
  exact ⟨hr.1, by omega⟩

/-- `valTakeBy` is `ValPolyComp` on pairs `.cons u xs`. -/
theorem vp_valTakeBy : ValPolyComp (fun p => valTakeBy (valFst p) (valSnd p)) := by
  have hst : ValPolyComp takeStep :=
    vp_ite (vp_sndOf vp_p2)
      (vp_pair (vp_pair (vp_fstOf (vp_sndOf vp_p2)) (vp_fstOf vp_p2)) (vp_sndOf (vp_sndOf vp_p2)))
      vp_p2
  exact vp_comp vp_valRev (vp_fstOf (vp_fold_add hst 2 1
    (fun h acc ctx => by
      dsimp only [takeStep, valFst, valSnd]; rw [Nat.pow_one]
      have := encSize_pos h; have := encSize_pos ctx
      cases acc with
      | nil => simp [valFst, valSnd, encSize]
      | cons r s =>
          cases s with
          | nil => simp [valFst, valSnd, encSize]
          | cons _ _ => simp [valFst, valSnd, encSize]; omega)
    vp_fst (vp_pair (vp_const .nil) vp_snd) (vp_const .nil)))

private def repStep (a : Val) : Val := .cons (valSnd (valSnd a)) (valFst (valSnd a))

/-- Replicate `x` `valSpineLen u` times as a right-spine `Val` list. -/
def valReplicateBy (u x : Val) : Val := valFoldAux repStep u .nil x

/-- `valReplicateBy u x` builds `listToVal (fun _ => x) (List.replicate (valSpineLen u) ())`. -/
theorem valReplicateBy_eq (u x : Val) :
    valReplicateBy u x = listToVal (fun _ : Unit => x) (List.replicate (valSpineLen u) ()) := by
  have hgen : ∀ (v acc : Val),
      valFoldAux repStep v acc x =
        valAppend (listToVal (fun _ : Unit => x) (List.replicate (valSpineLen v) ())) acc := by
    intro v; induction v with
    | nil => intro acc; rfl
    | cons _ t _ iht =>
        intro acc
        change valFoldAux repStep t (.cons x acc) x = _
        rw [iht (.cons x acc)]
        have h1 : ∀ n (a : Val), valAppend (listToVal (fun _ : Unit => x) (List.replicate n ())) (.cons x a) =
            valAppend (listToVal (fun _ : Unit => x) (List.replicate (n + 1) ())) a := by
          intro n a
          have heq : List.replicate (n + 1) () = List.replicate n () ++ [()] := by
            induction n with
            | zero => rfl
            | succ n ih =>
                calc List.replicate (n + 2) () = () :: List.replicate (n + 1) () := List.replicate_succ
                  _ = () :: (List.replicate n () ++ [()]) := by rw [ih]
                  _ = List.replicate (n + 1) () ++ [()] := rfl
          dsimp only [valAppend]
          rw [valRev_list, valRev_list, heq, List.reverse_append, List.reverse_singleton,
            List.singleton_append]
          rfl
        rw [h1, valSpineLen, Nat.add_comm 1]
  have h0 := hgen u .nil
  have hnil : ∀ (l : List Unit), valAppend (listToVal (fun _ : Unit => x) l) .nil =
      listToVal (fun _ : Unit => x) l := fun l => by
    have := valAppend_list (fun _ : Unit => x) l []
    simpa only [listToVal, List.append_nil] using this
  rw [valReplicateBy, h0, hnil]

/-- `valReplicateBy u .nil` equals `unaryVal (valSpineLen u)`. -/
theorem valReplicateBy_nil (u : Val) : valReplicateBy u .nil = unaryVal (valSpineLen u) := by
  rw [valReplicateBy_eq]
  induction valSpineLen u with
  | zero => rfl
  | succ n ih => simp [unaryVal, listToVal, List.replicate_succ, ih]

/-- `valReplicateBy u (boolToVal b)` equals `wordToVal (List.replicate (valSpineLen u) b)`. -/
theorem valReplicateBy_bool (u : Val) (b : Bool) :
    valReplicateBy u (boolToVal b) = wordToVal (List.replicate (valSpineLen u) b) := by
  rw [valReplicateBy_eq]
  induction valSpineLen u with
  | zero => rfl
  | succ n ih => simp [wordToVal, listToVal, List.replicate_succ, ih]

/-- `valReplicateBy u .nil` equals `listToVal natToVal (List.replicate (valSpineLen u) 0)`. -/
theorem valReplicateBy_zero (u : Val) :
    valReplicateBy u .nil = listToVal natToVal (List.replicate (valSpineLen u) 0) := by
  rw [valReplicateBy_eq]
  induction valSpineLen u with
  | zero => rfl
  | succ n ih => simp [listToVal, natToVal_zero, List.replicate_succ, ih]

/-- `valReplicateBy` is `ValPolyComp` on pairs `.cons u x`. -/
theorem vp_valReplicateBy : ValPolyComp (fun p => valReplicateBy (valFst p) (valSnd p)) :=
  vp_fold_add (vp_pair vp_t2 vp_p2) 2 1
    (fun h acc ctx => by
      change encSize (.cons ctx acc) ≤ _; dsimp only [encSize]
      rw [Nat.pow_one]; have := encSize_pos h; omega)
    vp_fst (vp_const .nil) vp_snd

private def uProdStep (a : Val) : Val := valAppend (valSnd (valSnd a)) (valFst (valSnd a))

/-- Unary product `valUnaryProd u v` repeating `v` `valSpineLen u` times. -/
def valUnaryProd (u v : Val) : Val := valFoldAux uProdStep u .nil v

/-- `valUnaryProd (unaryVal a) (unaryVal b) = unaryVal (a * b)`. -/
theorem valUnaryProd_unary (a b : Nat) :
    valUnaryProd (unaryVal a) (unaryVal b) = unaryVal (a * b) := by
  have hgen : ∀ m k, valFoldAux uProdStep (unaryVal m) (unaryVal k) (unaryVal b) =
      unaryVal (m * b + k) := by
    intro m; induction m with
    | zero => intro k; simp [unaryVal, valFoldAux]
    | succ m ih =>
        intro k
        change valFoldAux uProdStep (unaryVal m) (valAppend (unaryVal b) (unaryVal k)) (unaryVal b) = _
        rw [valAppend_unary, ih (b + k)]; congr 1; rw [Nat.succ_mul]; omega
  have h0 := hgen a 0
  rw [Nat.add_zero] at h0; exact h0

/-- `valUnaryProd` is `ValPolyComp` on pairs `.cons u v`. -/
theorem vp_valUnaryProd : ValPolyComp (fun p => valUnaryProd (valFst p) (valSnd p)) :=
  vp_fold_add (vp_map2 vp_valAppend vp_t2 vp_p2) 1 1
    (fun h acc ctx => by
      change encSize (valAppend ctx acc) ≤ encSize acc + 1 * (encSize h + encSize ctx) ^ 1
      rw [Nat.pow_one, Nat.one_mul]
      have := encSize_valAppend_le ctx acc; omega)
    vp_fst (vp_const .nil) vp_snd

private def natToWordStep (a : Val) : Val :=
  let p := valFst (valSnd a)
  .cons (.cons (valFst (valSnd p)) (valFst p)) (valSnd (valSnd p))

/-- Fixed-width `natToWord (valSpineLen u) n` from spine `u` and canonical `natToVal n`. -/
def valNatToWordBy (u n : Val) : Val :=
  valRev (valFst (valFoldAux natToWordStep u (.cons .nil n) .nil))

/-- `valNatToWordBy u (natToVal n) = wordToVal (natToWord (valSpineLen u) n)`. -/
theorem valNatToWordBy_nat (u : Val) (n : Nat) :
    valNatToWordBy u (natToVal n) = wordToVal (SanthanamMA1LowerBound.natToWord (valSpineLen u) n) := by
  have hbit : ∀ k : Nat, valFst (natToVal k) = boolToVal (decide (k % 2 = 1)) ∧
      valSnd (natToVal k) = natToVal (k / 2) := by
    intro k; cases k with
    | zero => simp [natToVal_zero, valFst, valSnd, boolToVal]
    | succ m =>
        dsimp only [natToVal]; rw [natBits_pos (Nat.succ_pos m)]; simp [wordToVal, valFst, valSnd]
  have hgen : ∀ (v : Val) (rev : Word) (m : Nat),
      valFst (valFoldAux natToWordStep v (.cons (wordToVal rev) (natToVal m)) .nil) =
      wordToVal ((SanthanamMA1LowerBound.natToWord (valSpineLen v) m).reverseAux rev) := by
    intro v; induction v with
    | nil => intro rev m; simp [valFoldAux, valFst, valSpineLen, SanthanamMA1LowerBound.natToWord]
    | cons _ t _ iht =>
        intro rev m
        rcases hbit m with ⟨hf, hs⟩
        change valFst (valFoldAux natToWordStep t
          (.cons (.cons (valFst (natToVal m)) (wordToVal rev)) (valSnd (natToVal m))) .nil) = _
        rw [hf, hs]
        have h := iht (decide (m % 2 = 1) :: rev) (m / 2)
        dsimp only [wordToVal] at h ⊢
        rw [h, valSpineLen, Nat.add_comm 1]; rfl
  have h0 := hgen u [] n
  dsimp only [wordToVal] at h0
  dsimp only [valNatToWordBy]
  rw [h0, valRev_word]
  change wordToVal (SanthanamMA1LowerBound.natToWord (valSpineLen u) n).reverse.reverse = _
  rw [List.reverse_reverse]

/-- `valNatToWordBy` is `ValPolyComp` on pairs `.cons u n`. -/
theorem vp_valNatToWordBy : ValPolyComp (fun p => valNatToWordBy (valFst p) (valSnd p)) :=
  vp_comp vp_valRev (vp_fstOf (vp_fold_add
    (vp_pair (vp_pair (vp_fstOf (vp_sndOf vp_p2)) (vp_fstOf vp_p2)) (vp_sndOf (vp_sndOf vp_p2)))
    2 1
    (fun h acc ctx => by
      dsimp only [natToWordStep, valFst, valSnd]; rw [Nat.pow_one]
      have := encSize_pos h; have := encSize_pos ctx
      cases acc with
      | nil => simp [valFst, valSnd, encSize]; omega
      | cons r s => cases s <;> simp [valFst, valSnd, encSize] <;> omega)
    vp_fst (vp_pair (vp_const .nil) vp_snd) (vp_const .nil)))

private def getDNStep (a : Val) : Val :=
  let h := valFst a; let ac := valFst (valSnd a); let tIdx := valSnd (valSnd a)
  let cur := valFst ac; let res := valSnd ac
  .cons (valNatSucc cur) (match valNatEq (.cons cur tIdx) with | .nil => res | .cons _ _ => h)

/-- Index lookup `xs.getD i d` by binary `idx = natToVal i` over a right-spine list `xs`. -/
def valListGetDN (xs idx d : Val) : Val :=
  valSnd (valFoldAux getDNStep xs (.cons .nil d) idx)

/-- `valListGetDN` computes `xs.getD i d` on `listToVal` and `natToVal`. -/
theorem valListGetDN_list {α : Type} (enc : α → Val) (xs : List α) (i : Nat) (d : α) :
    valListGetDN (listToVal enc xs) (natToVal i) (enc d) = enc (xs.getD i d) := by
  have hgen : ∀ (ys : List α) (k : Nat) (res : α),
      valSnd (valFoldAux getDNStep (listToVal enc ys) (.cons (natToVal k) (enc res)) (natToVal i)) =
      enc (if k ≤ i ∧ i < k + ys.length then ys.getD (i - k) d else res) := by
    intro ys; induction ys with
    | nil =>
        intro k res; simp only [listToVal, valFoldAux, valSnd, List.length_nil, Nat.add_zero]
        have : ¬ (k ≤ i ∧ i < k) := by omega
        simp [this]
    | cons y ys ih =>
        intro k res
        change valSnd (valFoldAux getDNStep (listToVal enc ys)
          (.cons (valNatSucc (natToVal k))
            (match valNatEq (.cons (natToVal k) (natToVal i)) with | .nil => enc res | .cons _ _ => enc y))
          (natToVal i)) = _
        rw [valNatSucc_nat, valNatEq_nat]
        by_cases hki : k = i
        · subst hki
          simp only [decide_true, boolToVal]
          rw [ih (k + 1) y]
          have h1 : ¬ (k + 1 ≤ k ∧ k < k + 1 + ys.length) := by omega
          have h2 : k ≤ k ∧ k < k + (ys.length + 1) := by omega
          simp [h1, h2]
        · simp only [hki, decide_false, boolToVal]
          rw [ih (k + 1) res]
          congr 1
          by_cases hlo : k + 1 ≤ i ∧ i < k + 1 + ys.length
          · have h2 : k ≤ i ∧ i < k + (y :: ys).length := by simp; omega
            simp only [hlo, h2, ↓reduceIte]
            cases hsub : i - k with
            | zero => omega
            | succ m =>
                have : i - (k + 1) = m := by omega
                rw [this]; rfl
          · have h2 : ¬ (k ≤ i ∧ i < k + (y :: ys).length) := by simp; omega
            simp only [hlo, h2, ↓reduceIte]
  have h0 := hgen xs 0 d
  dsimp only [valListGetDN]
  rw [← natToVal_zero, h0]
  by_cases hi : i < xs.length
  · simp [hi]
  · simp only [Nat.zero_le, Nat.zero_add, hi, and_false, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl

/-- Bit test `n.testBit i` via `valListGetDN` on canonical `natToVal n` and `natToVal i`. -/
theorem valNatTestBit_nat (n i : Nat) :
    valListGetDN (natToVal n) (natToVal i) .nil = boolToVal (n.testBit i) := by
  have hget : ∀ m k, (natBits m).getD k false = m.testBit k := by
    intro m; induction m using Nat.strong_induction_on with
    | h m ih =>
        intro k
        by_cases h0 : m = 0
        · subst h0; simp [natBits_zero]
        · have hp : 0 < m := Nat.pos_of_ne_zero h0
          rw [natBits_pos hp]
          cases k with
          | zero => simp [Nat.testBit_zero]
          | succ k =>
              have hlt : m / 2 < m := Nat.div_lt_self hp (by decide)
              simpa [Nat.testBit_succ] using ih (m / 2) hlt k
  have h := valListGetDN_list boolToVal (natBits n) i false
  rw [← wordToVal_eq_listToVal, hget] at h; exact h

/-- `valListGetDN` is `ValPolyComp` on triples `.cons xs (.cons idx d)`. -/
theorem vp_valListGetDN :
    ValPolyComp (fun a => valListGetDN (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hstep : ValPolyComp getDNStep :=
    vp_pair (vp_comp vp_valNatSucc (vp_fstOf vp_p2))
      (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) vp_t2) vp_fst (vp_sndOf vp_p2))
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound getDNStep xs acc ctx (12 * encSize (.cons xs (.cons acc ctx)) + 16) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        4 * (valSpineLen (valFst ac) + 2 * valSpineLen ys + 1) + 2 + max (encSize (valSnd ac)) (encSize ys) ≤ M →
        valFoldBound getDNStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          have hadd := valNatAdd_bits_and_len (valFst ac) (natToVal 1)
          have hszc : encSize (valNatSucc (valFst ac)) ≤ 4 * (max (valSpineLen (valFst ac)) 1 + 1) + 1 := by
            have := encSize_of_valIsBits hadd.1; dsimp only [valNatSucc]; omega
          have hspc : valSpineLen (valNatSucc (valFst ac)) ≤ max (valSpineLen (valFst ac)) 1 + 1 := by
            dsimp only [valNatSucc]; omega
          set r' := match valNatEq (.cons (valFst ac) ctx) with | .nil => valSnd ac | .cons _ _ => h
          simp only [valSpineLen] at hM
          have hsz1 : encSize (.cons h t) = 1 + encSize h + encSize t := rfl
          have hszr : encSize r' ≤ max (encSize (valSnd ac)) (encSize (.cons h t)) := by
            rw [hsz1]; dsimp only [r']; cases valNatEq (.cons (valFst ac) ctx) <;> dsimp only <;> omega
          have hsz_t : encSize t ≤ encSize (.cons h t) := by simp [encSize]
          have hstep_eq : getDNStep (.cons h (.cons ac ctx)) = .cons (valNatSucc (valFst ac)) r' := rfl
          rw [hstep_eq]
          exact iht (.cons (valNatSucc (valFst ac)) r') M
            (by dsimp only [encSize]; omega)
            (by change 4 * (valSpineLen (valNatSucc (valFst ac)) + 2 * valSpineLen t + 1) + 2 +
                  max (encSize r') (encSize t) ≤ M; omega)
    refine hgen xs acc (12 * encSize (.cons xs (.cons acc ctx)) + 16) (by simp [encSize]; omega) ?_
    have h1 := valSpineLen_le_encSize (valFst acc)
    have h2 := valSpineLen_le_encSize xs
    have h3 : encSize (valFst acc) ≤ encSize acc := by
      cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    have h4 : encSize (valSnd acc) ≤ encSize acc := by
      cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    simp only [encSize]; omega
  exact vp_sndOf (vp_fold hstep ⟨28, 1, by decide, fun xs acc ctx => by
    have hpos := encSize_pos (.cons xs (.cons acc ctx))
    simp only [Nat.pow_one]
    exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
    vp_fst (vp_pair (vp_const .nil) vp_t2) vp_p2)

private def updNStep (a : Val) : Val :=
  let h := valFst a; let ac := valFst (valSnd a); let c := valSnd (valSnd a)
  let cur := valFst ac; let rev := valSnd ac
  .cons (valNatSucc cur) (.cons (match valNatEq (.cons cur (valFst c)) with
    | .nil => h | .cons _ _ => valSnd c) rev)

/-- Functional list update `listUpd xs i v` by binary `idx = natToVal i`. -/
def valListUpdN (xs idx v : Val) : Val :=
  valRev (valSnd (valFoldAux updNStep xs (.cons .nil .nil) (.cons idx v)))

/-- `valListUpdN` computes `SanthanamMA1LowerBound.listUpd xs i v` on `listToVal natToVal`. -/
theorem valListUpdN_list (xs : List Nat) (i v : Nat) :
    valListUpdN (listToVal natToVal xs) (natToVal i) (natToVal v) =
      listToVal natToVal (SanthanamMA1LowerBound.listUpd xs i v) := by
  have hgen : ∀ (ys : List Nat) (k : Nat) (rev : List Nat),
      valSnd (valFoldAux updNStep (listToVal natToVal ys)
        (.cons (natToVal k) (listToVal natToVal rev)) (.cons (natToVal i) (natToVal v))) =
      listToVal natToVal ((if k ≤ i then SanthanamMA1LowerBound.listUpd ys (i - k) v else ys).reverseAux rev) := by
    intro ys; induction ys with
    | nil =>
        intro k rev; simp only [listToVal, valFoldAux, valSnd, SanthanamMA1LowerBound.listUpd]
        by_cases h : k ≤ i <;> simp [h]
    | cons y ys ih =>
        intro k rev
        change valSnd (valFoldAux updNStep (listToVal natToVal ys)
          (.cons (valNatSucc (natToVal k)) (.cons (match valNatEq (.cons (natToVal k) (natToVal i)) with
            | .nil => natToVal y | .cons _ _ => natToVal v) (listToVal natToVal rev)))
          (.cons (natToVal i) (natToVal v))) = _
        rw [valNatSucc_nat, valNatEq_nat]
        by_cases hki : k = i
        · subst hki
          simp only [decide_true, boolToVal]
          have hih := ih (k + 1) (v :: rev); dsimp only [listToVal] at hih; rw [hih]
          have h1 : ¬ (k + 1 ≤ k) := by omega
          simp [h1, SanthanamMA1LowerBound.listUpd]
        · simp only [hki, decide_false, boolToVal]
          have hih := ih (k + 1) (y :: rev); dsimp only [listToVal] at hih; rw [hih]
          by_cases hlt : k ≤ i
          · have hlt2 : k + 1 ≤ i := by omega
            simp only [hlt, hlt2, ↓reduceIte]
            cases hsub : i - k with
            | zero => omega
            | succ m =>
                have : i - (k + 1) = m := by omega
                rw [this]; rfl
          · have hlt2 : ¬ (k + 1 ≤ i) := by omega
            simp [hlt, hlt2]
  have h0 := hgen xs 0 []
  rw [natToVal_zero] at h0; dsimp only [listToVal] at h0
  dsimp only [valListUpdN]
  rw [h0, valRev_list]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  change listToVal natToVal (SanthanamMA1LowerBound.listUpd xs i v).reverse.reverse = _
  rw [List.reverse_reverse]

/-- `valListUpdN` is `ValPolyComp` on triples `.cons xs (.cons idx v)`. -/
theorem vp_valListUpdN :
    ValPolyComp (fun a => valListUpdN (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hstep : ValPolyComp updNStep :=
    vp_pair (vp_comp vp_valNatSucc (vp_fstOf vp_p2))
      (vp_pair (vp_ite (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_fstOf vp_t2)) (vp_sndOf vp_t2) vp_fst)
        (vp_sndOf vp_p2))
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound updNStep xs acc ctx
        (12 * (encSize (.cons xs (.cons acc ctx))) ^ 2 + 16) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        4 * (valSpineLen (valFst ac) + 2 * valSpineLen ys + 1) + 2 +
          encSize (valSnd ac) + encSize ys + valSpineLen ys * (encSize (valSnd ctx) + 1) ≤ M →
        valFoldBound updNStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          have hadd := valNatAdd_bits_and_len (valFst ac) (natToVal 1)
          have hszc : encSize (valNatSucc (valFst ac)) ≤ 4 * (max (valSpineLen (valFst ac)) 1 + 1) + 1 := by
            have := encSize_of_valIsBits hadd.1; dsimp only [valNatSucc]; omega
          have hspc : valSpineLen (valNatSucc (valFst ac)) ≤ max (valSpineLen (valFst ac)) 1 + 1 := by
            dsimp only [valNatSucc]; omega
          set e' := match valNatEq (.cons (valFst ac) (valFst ctx)) with | .nil => h | .cons _ _ => valSnd ctx
          have hsze : encSize e' ≤ encSize h + encSize (valSnd ctx) := by
            dsimp only [e']; cases valNatEq (.cons (valFst ac) (valFst ctx)) <;> dsimp only <;> omega
          simp only [valSpineLen, encSize, Nat.add_mul, Nat.one_mul] at hM
          have hstep_eq : updNStep (.cons h (.cons ac ctx)) =
              .cons (valNatSucc (valFst ac)) (.cons e' (valSnd ac)) := rfl
          rw [hstep_eq]
          exact iht (.cons (valNatSucc (valFst ac)) (.cons e' (valSnd ac))) M
            (by dsimp only [encSize]; omega)
            (by change 4 * (valSpineLen (valNatSucc (valFst ac)) + 2 * valSpineLen t + 1) + 2 +
                  encSize (.cons e' (valSnd ac)) + encSize t + valSpineLen t * (encSize (valSnd ctx) + 1) ≤ M
                dsimp only [encSize]; omega)
    set S := encSize (.cons xs (.cons acc ctx))
    have hlin : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right S (encSize_pos _)
    refine hgen xs acc (12 * S ^ 2 + 16) (by dsimp only [S, encSize] at hlin ⊢; omega) ?_
    have h1 := valSpineLen_le_encSize (valFst acc)
    have h2 := valSpineLen_le_encSize xs
    have h3 : encSize (valFst acc) ≤ encSize acc := by
      cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    have h4 : encSize (valSnd acc) ≤ encSize acc := by
      cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h5 : encSize (valSnd ctx) ≤ encSize ctx := by
      cases ctx with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have hsq : valSpineLen xs * (encSize (valSnd ctx) + 1) ≤ S ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by dsimp only [S, encSize]; omega) (by dsimp only [S, encSize]; omega)
    dsimp only [S, encSize] at hlin hsq ⊢; omega
  exact vp_comp vp_valRev (vp_sndOf (vp_fold hstep ⟨28, 2, by decide, fun xs acc ctx => by
    have hpos : 1 ≤ (encSize (.cons xs (.cons acc ctx))) ^ 2 := Nat.one_le_pow 2 _ (encSize_pos _)
    exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
    vp_fst (vp_const (.cons .nil .nil)) (vp_pair vp_p2 vp_t2)))

/-- Predicate stating every right-spine element of `v` satisfies `encSize h ≤ B`. -/
def valAllBound (B : Nat) : Val → Prop
  | .nil => True
  | .cons h t => encSize h ≤ B ∧ valAllBound B t

/-- Spine length and element-size bound imply `encSize v ≤ (B + 1) * valSpineLen v + 1`. -/
theorem encSize_of_valAllBound {B : Nat} {v : Val} (hv : valAllBound B v) :
    encSize v ≤ (B + 1) * valSpineLen v + 1 := by
  induction v with
  | nil => simp [encSize, valSpineLen]
  | cons h t _ iht =>
      have := iht hv.2; have := hv.1
      simp only [encSize, valSpineLen, Nat.mul_add, Nat.mul_one]; omega

/-- `valRev` preserves `valAllBound B` and `valSpineLen`. -/
theorem valAllBound_valRev {B : Nat} {v : Val} (hv : valAllBound B v) :
    valAllBound B (valRev v) ∧ valSpineLen (valRev v) = valSpineLen v := by
  have hg : ∀ u r : Val, valAllBound B u → valAllBound B r →
      valAllBound B (valRevAppend u r) ∧ valSpineLen (valRevAppend u r) = valSpineLen u + valSpineLen r := by
    intro u; induction u with
    | nil => intro r _ hr; exact ⟨hr, by simp [valRevAppend, valFoldAux, valSpineLen]⟩
    | cons h t _ iht =>
        intro r hu hr
        have := iht (.cons h r) hu.2 ⟨hu.1, hr⟩
        simp only [valRevAppend, valFoldAux, valFst, valSnd, valSpineLen] at this ⊢
        exact ⟨this.1, by omega⟩
  have h0 := hg v .nil hv trivial
  simp only [valRev, valSpineLen, Nat.add_zero] at h0 ⊢; exact h0

/-- `valListUpdN` preserves `valAllBound B` and `valSpineLen` whenever `encSize v ≤ B`. -/
theorem valListUpdN_bound {B : Nat} {xs idx v : Val} (hxs : valAllBound B xs) (hv : encSize v ≤ B) :
    valAllBound B (valListUpdN xs idx v) ∧ valSpineLen (valListUpdN xs idx v) = valSpineLen xs := by
  have hg : ∀ (u c acc : Val), valAllBound B u → valAllBound B acc →
      let res := valSnd (valFoldAux updNStep u (.cons c acc) (.cons idx v))
      valAllBound B res ∧ valSpineLen res = valSpineLen u + valSpineLen acc := by
    intro u; induction u with
    | nil => intro c acc _ ha; exact ⟨ha, by simp [valFoldAux, valSnd, valSpineLen]⟩
    | cons h t _ iht =>
        intro c acc hu ha
        have hch : encSize (match valNatEq (.cons c idx) with | .nil => h | .cons _ _ => v) ≤ B := by
          cases valNatEq (.cons c idx) with | nil => exact hu.1 | cons _ _ => exact hv
        have hstep : valFoldAux updNStep (.cons h t) (.cons c acc) (.cons idx v) =
            valFoldAux updNStep t (.cons (valNatSucc c)
              (.cons (match valNatEq (.cons c idx) with | .nil => h | .cons _ _ => v) acc)) (.cons idx v) := rfl
        rw [hstep]
        have h1 := iht (valNatSucc c)
          (.cons (match valNatEq (.cons c idx) with | .nil => h | .cons _ _ => v) acc) hu.2 ⟨hch, ha⟩
        simp only [valSpineLen] at h1 ⊢; exact ⟨h1.1, by omega⟩
  have h0 := hg xs .nil .nil hxs trivial
  have hrev := valAllBound_valRev h0.1
  dsimp only [valListUpdN]
  simp only [valSpineLen, Nat.add_zero] at h0 hrev ⊢; exact ⟨hrev.1, hrev.2.trans h0.2⟩

private def natMulStep (a : Val) : Val :=
  let b := valFst a; let ac := valFst (valSnd a)
  let acc := valFst ac; let sh := valSnd ac
  .cons (match b with | .nil => acc | .cons _ _ => valNatAdd (.cons acc sh))
    (valNatConsBit (.cons .nil sh))

/-- Binary multiplication on canonical `natToVal` pairs `.cons a b`. -/
def valNatMul (p : Val) : Val :=
  valFst (valFoldAux natMulStep (valFst p) (.cons .nil (valSnd p)) .nil)

/-- `valNatMul` computes `a * b` on canonical `natToVal` pairs. -/
theorem valNatMul_nat (a b : Nat) : valNatMul (.cons (natToVal a) (natToVal b)) = natToVal (a * b) := by
  have hgen : ∀ (u : Word) (acc sh : Nat),
      valFst (valFoldAux natMulStep (wordToVal u) (.cons (natToVal acc) (natToVal sh)) .nil) =
      natToVal (acc + SanthanamMA1LowerBound.wordToNat u * sh) := by
    intro u; induction u with
    | nil => intro acc sh; simp [wordToVal, valFoldAux, valFst, SanthanamMA1LowerBound.wordToNat]
    | cons bit us ih =>
        intro acc sh
        have hsh : valNatConsBit (.cons .nil (natToVal sh)) = natToVal (2 * sh) := by
          simpa [boolToVal] using valNatConsBit_nat false sh
        cases bit with
        | false =>
            change valFst (valFoldAux natMulStep (wordToVal us)
              (.cons (natToVal acc) (valNatConsBit (.cons .nil (natToVal sh)))) .nil) = _
            rw [hsh, ih acc (2 * sh)]; congr 1; simp [SanthanamMA1LowerBound.wordToNat]; ring
        | true =>
            change valFst (valFoldAux natMulStep (wordToVal us)
              (.cons (valNatAdd (.cons (natToVal acc) (natToVal sh)))
                (valNatConsBit (.cons .nil (natToVal sh)))) .nil) = _
            rw [valNatAdd_nat, hsh, ih (acc + sh) (2 * sh)]
            congr 1; simp [SanthanamMA1LowerBound.wordToNat]; ring
  have h0 := hgen (natBits a) 0 b
  rw [natToVal_zero, wordToNat_natBits, Nat.zero_add] at h0
  exact h0

/-- `valNatMul` is `ValPolyComp`. -/
theorem vp_valNatMul : ValPolyComp valNatMul := by
  have hstep : ValPolyComp natMulStep :=
    vp_pair (vp_ite vp_fst (vp_map2 vp_valNatAdd (vp_fstOf vp_p2) (vp_sndOf vp_p2)) (vp_fstOf vp_p2))
      (vp_map2 vp_valNatConsBit (vp_const .nil) (vp_sndOf vp_p2))
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound natMulStep xs acc ctx (16 * encSize (.cons xs (.cons acc ctx)) + 16) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        max (encSize (valFst ac))
          (4 * (max (valSpineLen (valFst ac)) (valSpineLen (valSnd ac)) + valSpineLen ys) + 1) +
          (encSize (valSnd ac) + 2 * valSpineLen ys) + 1 ≤ M →
        valFoldBound natMulStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          set a' := match h with | .nil => valFst ac | .cons _ _ => valNatAdd (.cons (valFst ac) (valSnd ac))
          set s' := valNatConsBit (.cons .nil (valSnd ac))
          have hs'_sz : encSize s' ≤ encSize (valSnd ac) + 2 := by
            dsimp only [s', valNatConsBit]; cases valSnd ac with
            | nil => simp [valFst, valSnd, encSize]
            | cons _ _ => simp [valFst, valSnd, encSize]; omega
          have hs'_sp : valSpineLen s' ≤ valSpineLen (valSnd ac) + 1 := by
            dsimp only [s', valNatConsBit]; cases valSnd ac with
            | nil => simp [valFst, valSnd, valSpineLen]
            | cons _ _ => simp [valFst, valSnd, valSpineLen]; omega
          have ha' : encSize a' ≤ max (encSize (valFst ac))
                (4 * (max (valSpineLen (valFst ac)) (valSpineLen (valSnd ac)) + 1) + 1) ∧
              valSpineLen a' ≤ max (valSpineLen (valFst ac)) (valSpineLen (valSnd ac)) + 1 := by
            dsimp only [a']; cases h with
            | nil => dsimp only; exact ⟨Nat.le_max_left _ _, by omega⟩
            | cons _ _ =>
                dsimp only
                have ha := valNatAdd_bits_and_len (valFst ac) (valSnd ac)
                have := encSize_of_valIsBits ha.1
                exact ⟨Nat.le_trans (by omega) (Nat.le_max_right _ _), ha.2⟩
          simp only [valSpineLen] at hM
          have hstep_eq : natMulStep (.cons h (.cons ac ctx)) = .cons a' s' := rfl
          rw [hstep_eq]
          exact iht (.cons a' s') M
            (by dsimp only [encSize]; omega) (by dsimp only [valFst, valSnd]; omega)
    refine hgen xs acc (16 * encSize (.cons xs (.cons acc ctx)) + 16) (by simp [encSize]; omega) ?_
    have h1 := valSpineLen_le_encSize (valFst acc)
    have h2 := valSpineLen_le_encSize (valSnd acc)
    have h3 := valSpineLen_le_encSize xs
    have h4 : encSize (valFst acc) + encSize (valSnd acc) ≤ encSize acc + 1 := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    simp only [encSize]; omega
  exact vp_fstOf (vp_fold hstep ⟨32, 1, by decide, fun xs acc ctx => by
    have hpos := encSize_pos (.cons xs (.cons acc ctx))
    simp only [Nat.pow_one]
    exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
    vp_fst (vp_pair (vp_const .nil) vp_snd) (vp_const .nil))

private def wordEqStep (a : Val) : Val :=
  let b1 := valFst a; let ac := valFst (valSnd a)
  let ok := valFst ac; let vr := valSnd ac
  match vr with
  | .nil => .cons .nil .nil
  | .cons _ _ => .cons (valAnd (.cons ok (valEqB (.cons b1 (valFst vr))))) (valSnd vr)

/-- Exact word equality on pairs `.cons (wordToVal u) (wordToVal v)`. -/
def valWordEq (p : Val) : Val :=
  let st := valFoldAux wordEqStep (valFst p) (.cons valTrue (valSnd p)) .nil
  valAnd (.cons (valFst st) (valNot (valSnd st)))

/-- `valWordEq` computes `decide (u = v)` on `wordToVal` pairs. -/
theorem valWordEq_word (u v : Word) :
    valWordEq (.cons (wordToVal u) (wordToVal v)) = boolToVal (decide (u = v)) := by
  have hgen : ∀ (xs ys : Word) (ok : Bool),
      let st := valFoldAux wordEqStep (wordToVal xs) (.cons (boolToVal ok) (wordToVal ys)) .nil
      valAnd (.cons (valFst st) (valNot (valSnd st))) = boolToVal (ok && decide (xs = ys)) := by
    intro xs; induction xs with
    | nil =>
        intro ys ok; cases ys with
        | nil =>
            change valAnd (.cons (boolToVal ok) (valNot (boolToVal false))) = _
            rw [valNot_bool, valAnd_bool]; simp
        | cons b ys =>
            change valAnd (.cons (boolToVal ok) (valNot (.cons (boolToVal b) (wordToVal ys)))) = _
            have : valNot (.cons (boolToVal b) (wordToVal ys)) = boolToVal false := rfl
            rw [this, valAnd_bool]; simp
    | cons x xs ih =>
        intro ys ok; cases ys with
        | nil =>
            have h0 := ih [] false
            simp only [wordToVal, boolToVal, Bool.false_and] at h0
            have hst : valFoldAux wordEqStep (wordToVal (x :: xs)) (.cons (boolToVal ok) (wordToVal [])) .nil =
                valFoldAux wordEqStep (wordToVal xs) (.cons .nil .nil) .nil := rfl
            dsimp only; rw [hst]
            simpa only [List.cons_ne_nil, decide_false, Bool.and_false, boolToVal] using h0
        | cons y ys =>
            let ok' := valAnd (.cons (boolToVal ok) (valEqB (.cons (boolToVal x) (boolToVal y))))
            have hst : valFoldAux wordEqStep (wordToVal (x :: xs)) (.cons (boolToVal ok) (wordToVal (y :: ys))) .nil =
                valFoldAux wordEqStep (wordToVal xs) (.cons ok' (wordToVal ys)) .nil := rfl
            dsimp only; rw [hst]
            have hok : ok' = boolToVal (ok && (x == y)) := by dsimp only [ok']; rw [valEqB_bool, valAnd_bool]
            rw [hok, ih ys (ok && (x == y))]
            congr 1; by_cases h : xs = ys <;> cases ok <;> cases x <;> cases y <;> simp [h]
  simpa only [valWordEq, valFst, valSnd, valTrue, Bool.true_and] using hgen u v true

/-- `valWordEq` is `ValPolyComp`. -/
theorem vp_valWordEq : ValPolyComp valWordEq := by
  have hst : ValPolyComp wordEqStep :=
    vp_ite (vp_sndOf vp_p2)
      (vp_pair (vp_map2 vp_valAnd (vp_fstOf vp_p2) (vp_map2 vp_valEqB vp_fst (vp_fstOf (vp_sndOf vp_p2))))
        (vp_sndOf (vp_sndOf vp_p2)))
      (vp_const (.cons .nil .nil))
  exact vp_let (vp_fold_add hst 6 1
    (fun h acc ctx => by
      dsimp only [wordEqStep, valFst, valSnd]; rw [Nat.pow_one]
      have := encSize_pos h; have := encSize_pos ctx
      cases acc with
      | nil => simp [valFst, valSnd, encSize]; omega
      | cons o vr =>
          cases vr with
          | nil => simp [valFst, valSnd, encSize]; omega
          | cons b2 vt =>
              have := encSize_valAnd_le (.cons o (valEqB (.cons h b2)))
              simp [valFst, valSnd, encSize]; omega)
    vp_fst (vp_pair (vp_const valTrue) vp_snd) (vp_const .nil))
    (vp_map2 vp_valAnd (vp_fstOf vp_fst) (vp_comp vp_valNot (vp_sndOf vp_fst)))

private def parseUnaryStep (a : Val) : Val :=
  let h := valFst a; let ac := valFst (valSnd a)
  let done := valFst ac; let p := valSnd ac
  match done with
  | .nil =>
      match h with
      | .nil => .cons valTrue p
      | .cons _ _ => .cons .nil (.cons (.cons .nil (valFst p)) (valSnd p))
  | .cons _ _ => .cons valTrue (.cons (valFst p) (.cons h (valSnd p)))

/-- Parse a unary prefix `1^k 0 ++ rest` into `optToVal` of `(unaryVal k, wordToVal rest)`. -/
def valParseUnary (xs : Val) : Val :=
  let st := valFoldAux parseUnaryStep xs (.cons .nil (.cons .nil .nil)) .nil
  match valFst st with
  | .nil => .nil
  | .cons _ _ => .cons .nil (.cons (valFst (valSnd st)) (valRev (valSnd (valSnd st))))

/-- `valParseUnary` implements `SATCertificate.parseUnary` (returning unary count `unaryVal k`). -/
theorem valParseUnary_word (w : Word) :
    valParseUnary (wordToVal w) =
      optToVal (fun p : Nat × Word => .cons (unaryVal p.1) (wordToVal p.2))
        (SATCertificate.parseUnary w) := by
  have hgen : ∀ (v : Word) (done : Bool) (k : Nat) (revR : Word), (done = false → revR = []) →
      let st := valFoldAux parseUnaryStep (wordToVal v)
        (.cons (boolToVal done) (.cons (unaryVal k) (wordToVal revR))) .nil
      (match valFst st with
        | .nil => .nil
        | .cons _ _ => .cons .nil (.cons (valFst (valSnd st)) (valRev (valSnd (valSnd st))))) =
      if done then .cons .nil (.cons (unaryVal k) (wordToVal (v.reverseAux revR).reverse))
      else optToVal (fun p : Nat × Word => .cons (unaryVal (k + p.1)) (wordToVal p.2))
        (SATCertificate.parseUnary v) := by
    intro v; induction v with
    | nil =>
        intro done k revR _
        cases done with
        | false => rfl
        | true =>
            simp only [wordToVal, valFoldAux, valFst, valSnd, boolToVal, ↓reduceIte,
              valRev_word, List.reverseAux_nil]
    | cons b vs ih =>
        intro done k revR hd0
        cases done with
        | true =>
            simpa only [wordToVal, valFoldAux, parseUnaryStep, valFst, valSnd, boolToVal, valTrue,
              ↓reduceIte, List.reverseAux_cons] using ih true k (b :: revR) (fun h => Bool.noConfusion h)
        | false =>
            have hr0 : revR = [] := hd0 rfl; subst hr0
            cases b with
            | false =>
                have h := ih true k [] (fun h => Bool.noConfusion h)
                rw [show (vs.reverseAux []).reverse = vs from List.reverse_reverse vs] at h
                simp only [↓reduceIte, wordToVal, boolToVal] at h
                change _ = Val.cons Val.nil (Val.cons (unaryVal (k + 0)) (wordToVal vs))
                rw [Nat.add_zero]
                have hstep : valFoldAux parseUnaryStep (wordToVal (false :: vs))
                    (.cons (boolToVal false) (.cons (unaryVal k) (wordToVal []))) .nil =
                    valFoldAux parseUnaryStep (wordToVal vs)
                    (.cons (.cons .nil .nil) (.cons (unaryVal k) .nil)) .nil := rfl
                rw [hstep]; exact h
            | true =>
                have h := ih false (k + 1) [] (fun _ => rfl)
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                change _ = optToVal (fun p : Nat × Word => .cons (unaryVal (k + p.1)) (wordToVal p.2))
                  (Option.map (fun p => (p.1 + 1, p.2)) (SATCertificate.parseUnary vs))
                have hstep : valFoldAux parseUnaryStep (wordToVal (true :: vs))
                    (.cons (boolToVal false) (.cons (unaryVal k) (wordToVal []))) .nil =
                    valFoldAux parseUnaryStep (wordToVal vs)
                    (.cons (boolToVal false) (.cons (unaryVal (k + 1)) (wordToVal []))) .nil := rfl
                rw [hstep, h]
                cases SATCertificate.parseUnary vs with
                | none => rfl
                | some p => simp only [Option.map, optToVal]; congr 3; omega
  have h0 := hgen w false 0 [] (fun _ => rfl)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, boolToVal, unaryVal, wordToVal] at h0
  exact h0

/-- `OracleCircuit.parseUnary` equals `SATCertificate.parseUnary`. -/
theorem oracleParseUnary_eq_satParseUnary (w : Word) :
    OracleCircuit.parseUnary w = SATCertificate.parseUnary w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      cases b with
      | false => rfl
      | true => simp [OracleCircuit.parseUnary, SATCertificate.parseUnary, ih]

/-- Size bound for `valParseUnary`: on arbitrary `Val`, unary count `≤ valSpineLen xs` and
remainder size `≤ encSize xs`. -/
theorem valParseUnary_size (xs : Val) :
    match valParseUnary xs with
    | .nil => True
    | .cons _ p => valSpineLen (valFst p) ≤ valSpineLen xs ∧ encSize (valSnd p) ≤ encSize xs := by
  have hg : ∀ (u d k r : Val),
      let st := valFoldAux parseUnaryStep u (.cons d (.cons k r)) .nil
      valSpineLen (valFst (valSnd st)) ≤ valSpineLen u + valSpineLen k ∧
      encSize (valSnd (valSnd st)) +
        (match valFst st with | .nil => 0 | .cons _ _ => match d with | .nil => 1 | .cons _ _ => 0) ≤
        encSize u + encSize r := by
    intro u; induction u with
    | nil =>
        intro d k r
        cases d <;> simp [valFoldAux, valFst, valSnd, valSpineLen, encSize]
    | cons h t _ iht =>
        intro d k r; cases d with
        | nil =>
            cases h with
            | nil =>
                have hstep : valFoldAux parseUnaryStep (.cons .nil t) (.cons .nil (.cons k r)) .nil =
                    valFoldAux parseUnaryStep t (.cons valTrue (.cons k r)) .nil := rfl
                have h1 := iht valTrue k r
                rw [hstep]
                simp only [valSpineLen, encSize] at h1 ⊢
                cases valFst (valFoldAux parseUnaryStep t (.cons valTrue (.cons k r)) .nil) <;>
                  (dsimp only at h1 ⊢; omega)
            | cons ha hb =>
                have hstep : valFoldAux parseUnaryStep (.cons (.cons ha hb) t) (.cons .nil (.cons k r)) .nil =
                    valFoldAux parseUnaryStep t (.cons .nil (.cons (.cons .nil k) r)) .nil := rfl
                have h1 := iht .nil (.cons .nil k) r
                rw [hstep]
                simp only [valSpineLen, encSize] at h1 ⊢; omega
        | cons da db =>
            have hstep : valFoldAux parseUnaryStep (.cons h t) (.cons (.cons da db) (.cons k r)) .nil =
                valFoldAux parseUnaryStep t (.cons valTrue (.cons k (.cons h r))) .nil := rfl
            have h1 := iht valTrue k (.cons h r)
            rw [hstep]
            simp only [valSpineLen, encSize] at h1 ⊢
            cases valFst (valFoldAux parseUnaryStep t (.cons valTrue (.cons k (.cons h r))) .nil) <;>
              (dsimp only at h1 ⊢; omega)
  have h0 := hg xs .nil .nil .nil
  simp only [valSpineLen, encSize, Nat.add_zero] at h0
  dsimp only [valParseUnary]
  cases hf : valFst (valFoldAux parseUnaryStep xs (.cons .nil (.cons .nil .nil)) .nil) with
  | nil => trivial
  | cons _ _ =>
      rw [hf] at h0; dsimp only at h0
      have h1 : encSize (valRev (valSnd (valSnd (valFoldAux parseUnaryStep xs (.cons .nil (.cons .nil .nil)) .nil)))) =
          encSize (valSnd (valSnd (valFoldAux parseUnaryStep xs (.cons .nil (.cons .nil .nil)) .nil))) :=
        encSize_valRev _
      change valSpineLen (valFst (valSnd (valFoldAux parseUnaryStep xs (.cons .nil (.cons .nil .nil)) .nil))) ≤ _ ∧
        encSize (valRev (valSnd (valSnd (valFoldAux parseUnaryStep xs (.cons .nil (.cons .nil .nil)) .nil)))) ≤ _
      rw [h1]; omega

/-- `valParseUnary` is `ValPolyComp`. -/
theorem vp_valParseUnary : ValPolyComp valParseUnary := by
  have hst : ValPolyComp parseUnaryStep :=
    vp_ite (vp_fstOf vp_p2)
      (vp_pair (vp_const valTrue) (vp_pair (vp_fstOf (vp_sndOf vp_p2)) (vp_pair vp_fst (vp_sndOf (vp_sndOf vp_p2)))))
      (vp_ite vp_fst
        (vp_pair (vp_const .nil)
          (vp_pair (vp_pair (vp_const .nil) (vp_fstOf (vp_sndOf vp_p2))) (vp_sndOf (vp_sndOf vp_p2))))
        (vp_pair (vp_const valTrue) (vp_sndOf vp_p2)))
  exact vp_let (vp_fold_add hst 6 1
    (fun h acc ctx => by
      dsimp only [parseUnaryStep, valFst, valSnd]; rw [Nat.pow_one]
      have := encSize_pos h; have := encSize_pos ctx
      cases acc with
      | nil => cases h <;> simp [valFst, valSnd, valTrue, boolToVal, encSize] <;> omega
      | cons d p =>
          cases d with
          | nil => cases h <;> cases p <;> simp [valFst, valSnd, valTrue, boolToVal, encSize] <;> omega
          | cons _ _ => cases p <;> simp [valFst, valSnd, valTrue, boolToVal, encSize] <;> omega)
    vp_id (vp_const (.cons .nil (.cons .nil .nil))) (vp_const .nil))
    (vp_ite (vp_fstOf vp_fst)
      (vp_pair (vp_const .nil) (vp_pair (vp_fstOf (vp_sndOf vp_fst)) (vp_comp vp_valRev (vp_sndOf (vp_sndOf vp_fst)))))
      (vp_const .nil))

/-- Self-delimiting `frameWord w = 1^|w| 0 ++ w` on `wordToVal w`. -/
def valFrameWord (w : Val) : Val := valAppend (valReplicateBy w valTrue) (.cons .nil w)

/-- `valFrameWord (wordToVal w) = wordToVal (frameWord w)`. -/
theorem valFrameWord_word (w : Word) :
    valFrameWord (wordToVal w) = wordToVal (SanthanamMA1LowerBound.frameWord w) := by
  dsimp only [valFrameWord, valTrue, SanthanamMA1LowerBound.frameWord, SATCertificate.unary]
  rw [valReplicateBy_bool, valSpineLen_wordToVal]
  change valAppend (wordToVal (List.replicate w.length true)) (wordToVal (false :: w)) = _
  rw [valAppend_word, List.append_assoc]; rfl

/-- `valFrameWord` is `ValPolyComp`. -/
theorem vp_valFrameWord : ValPolyComp valFrameWord := by
  unfold valFrameWord
  exact vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy vp_id (vp_const valTrue)) (vp_pair (vp_const .nil) vp_id)

/-- Self-delimiting `unframeWord` decoder returning `optToVal` of `(payload, rest)`. -/
def valUnframeWord (xs : Val) : Val :=
  match valParseUnary xs with
  | .nil => .nil
  | .cons _ p =>
      let uK := valFst p; let rest := valSnd p
      match valNatLe (.cons (valListLen uK) (valListLen rest)) with
      | .nil => .nil
      | .cons _ _ => .cons .nil (.cons (valTakeBy uK rest) (valDropBy uK rest))

/-- `valUnframeWord` computes `SanthanamMA1LowerBound.unframeWord` on `wordToVal`. -/
theorem valUnframeWord_word (xs : Word) :
    valUnframeWord (wordToVal xs) =
      optToVal (fun p : Word × Word => .cons (wordToVal p.1) (wordToVal p.2))
        (SanthanamMA1LowerBound.unframeWord xs) := by
  dsimp only [valUnframeWord, SanthanamMA1LowerBound.unframeWord]
  rw [valParseUnary_word]
  cases SATCertificate.parseUnary xs with
  | none => rfl
  | some p =>
      rcases p with ⟨k, rest⟩
      dsimp only [optToVal, valFst, valSnd]
      rw [valListLen_eq, valSpineLen_unaryVal, valListLen_word, valNatLe_nat]
      by_cases h : k ≤ rest.length
      · simp only [h, decide_true, boolToVal, ↓reduceIte, valTakeBy_word, valDropBy_word, valSpineLen_unaryVal]
      · simp [h, boolToVal]

/-- `valUnframeWord` decodes `bmPairWord x w` directly to `some (x, w)`. -/
theorem valUnframeWord_bmPair (x w : Word) :
    valUnframeWord (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord x w)) =
      .cons .nil (.cons (wordToVal x) (wordToVal w)) := by
  have heq : NearMaxCircuitAndLinearBounds.bmPairWord x w =
      SanthanamMA1LowerBound.frameWord x ++ w := by
    simp [NearMaxCircuitAndLinearBounds.bmPairWord, SanthanamMA1LowerBound.frameWord,
      OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
  rw [heq, valUnframeWord_word, SanthanamMA1LowerBound.unframeWord_frameWord]; rfl

/-- `valUnframeWord` is `ValPolyComp`. -/
theorem vp_valUnframeWord : ValPolyComp valUnframeWord :=
  vp_opt_bind vp_valParseUnary
    (vp_ite (vp_map2 vp_valNatLe (vp_comp vp_valListLen (vp_fstOf vp_fst)) (vp_comp vp_valListLen (vp_sndOf vp_fst)))
      (vp_pair (vp_const .nil)
        (vp_pair (vp_map2 vp_valTakeBy (vp_fstOf vp_fst) (vp_sndOf vp_fst))
          (vp_map2 vp_valDropBy (vp_fstOf vp_fst) (vp_sndOf vp_fst))))
      (vp_const .nil))

/-- Fixed-width field decoder `takeNatField (valSpineLen wU) xs`. -/
def valTakeNatFieldBy (wU xs : Val) : Val :=
  match valNatLe (.cons (valListLen wU) (valListLen xs)) with
  | .nil => .nil
  | .cons _ _ => .cons .nil (.cons (valWordToNat (valTakeBy wU xs)) (valDropBy wU xs))

/-- `valTakeNatFieldBy` computes `SanthanamMA1LowerBound.takeNatField (valSpineLen wU) xs`. -/
theorem valTakeNatFieldBy_word (wU : Val) (xs : Word) :
    valTakeNatFieldBy wU (wordToVal xs) =
      optToVal (fun p : Nat × Word => .cons (natToVal p.1) (wordToVal p.2))
        (SanthanamMA1LowerBound.takeNatField (valSpineLen wU) xs) := by
  dsimp only [valTakeNatFieldBy, SanthanamMA1LowerBound.takeNatField]
  rw [valListLen_eq, valListLen_word, valNatLe_nat]
  by_cases h : valSpineLen wU ≤ xs.length
  · simp only [h, decide_true, boolToVal, ↓reduceIte, valTakeBy_word, valWordToNat_word, valDropBy_word, optToVal]
  · simp [h, boolToVal, optToVal]

/-- `valTakeNatFieldBy` is `ValPolyComp` on pairs `.cons wU xs`. -/
theorem vp_valTakeNatFieldBy : ValPolyComp (fun p => valTakeNatFieldBy (valFst p) (valSnd p)) :=
  vp_ite (vp_map2 vp_valNatLe (vp_comp vp_valListLen vp_fst) (vp_comp vp_valListLen vp_snd))
    (vp_pair (vp_const .nil)
      (vp_pair (vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy vp_fst vp_snd))
        (vp_map2 vp_valDropBy vp_fst vp_snd)))
    (vp_const .nil)

private def encNatVecStep (a : Val) : Val :=
  valAppend (valNatToWordBy (valSnd (valSnd a)) (valFst a)) (valFst (valSnd a))

/-- Fixed-width vector encoder `encodeNatVec (valSpineLen wU) xs`. -/
def valEncodeNatVecBy (wU xs : Val) : Val :=
  valFoldAux encNatVecStep (valRev xs) .nil wU

/-- `valEncodeNatVecBy` computes `SanthanamMA1LowerBound.encodeNatVec (valSpineLen wU) xs`. -/
theorem valEncodeNatVecBy_list (wU : Val) (xs : List Nat) :
    valEncodeNatVecBy wU (listToVal natToVal xs) =
      wordToVal (SanthanamMA1LowerBound.encodeNatVec (valSpineLen wU) xs) := by
  have hgen : ∀ (ys : List Nat) (acc : Word),
      valFoldAux encNatVecStep (listToVal natToVal ys.reverse) (wordToVal acc) wU =
      wordToVal (SanthanamMA1LowerBound.encodeNatVec (valSpineLen wU) ys ++ acc) := by
    intro ys; induction ys using List.reverseRecOn with
    | nil => intro acc; simp [listToVal, valFoldAux, SanthanamMA1LowerBound.encodeNatVec]
    | append_singleton ys y ih =>
        intro acc
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        change valFoldAux encNatVecStep (listToVal natToVal ys.reverse)
          (valAppend (valNatToWordBy wU (natToVal y)) (wordToVal acc)) wU = _
        rw [valNatToWordBy_nat, valAppend_word, ih]
        simp [SanthanamMA1LowerBound.encodeNatVec, List.append_assoc]
  have h0 := hgen xs []
  dsimp only [wordToVal] at h0
  dsimp only [valEncodeNatVecBy]
  rw [valRev_list, h0, List.append_nil]

/-- `valEncodeNatVecBy` is `ValPolyComp` on pairs `.cons wU xs`. -/
theorem vp_valEncodeNatVecBy : ValPolyComp (fun p => valEncodeNatVecBy (valFst p) (valSnd p)) := by
  have hst : ValPolyComp encNatVecStep := vp_map2 vp_valAppend (vp_map2 vp_valNatToWordBy vp_t2 vp_fst) vp_p2
  exact vp_fold_add hst 8 2
    (fun h acc ctx => by
      dsimp only [encNatVecStep, valFst, valSnd]
      have hnw : ∀ v n : Val, encSize (valNatToWordBy v n) ≤ 4 * valSpineLen v + 2 * encSize n + 4 := by
        intro v n
        have hg : ∀ (u r s : Val),
            encSize (valFst (valFoldAux natToWordStep u (.cons r s) .nil)) ≤
              encSize r + encSize s + 2 * valSpineLen u := by
          intro u; induction u with
          | nil => intro r s; simp [valFoldAux, valFst, valSpineLen]
          | cons _ t _ iht =>
              intro r s
              have h1 := iht (.cons (valFst s) r) (valSnd s)
              have hs : encSize (valFst s) + encSize (valSnd s) ≤ encSize s + 1 := by
                cases s with
                | nil => simp [valFst, valSnd, encSize]
                | cons _ _ => simp [valFst, valSnd, encSize]; omega
              change encSize (valFst (valFoldAux natToWordStep t (.cons (.cons (valFst s) r) (valSnd s)) .nil)) ≤ _
              simp only [valSpineLen, encSize] at h1 ⊢; omega
        have h1 := hg v .nil n
        dsimp only [valNatToWordBy]; rw [encSize_valRev]
        have := valSpineLen_le_encSize v; dsimp only [encSize] at h1; omega
      have h1 := encSize_valAppend_le (valNatToWordBy ctx h) acc
      have h2 := hnw ctx h
      have h3 := valSpineLen_le_encSize ctx
      have hpos := encSize_pos ctx
      have hsq : encSize h + encSize ctx ≤ (encSize h + encSize ctx) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega)
    (vp_comp vp_valRev vp_snd) (vp_const .nil) vp_fst

private def decNatVecStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let w := valSnd (valSnd a)
  match ac with
  | .nil => .nil
  | .cons _ p =>
      match valTakeNatFieldBy w (valSnd p) with
      | .nil => .nil
      | .cons _ q => .cons .nil (.cons (.cons (valFst q) (valFst p)) (valSnd q))

/-- Fixed-width vector decoder `decodeNatVec (valSpineLen cntU) (valSpineLen wU) xs`. -/
def valDecodeNatVecBy (cntU wU xs : Val) : Val :=
  match valFoldAux decNatVecStep cntU (.cons .nil (.cons .nil xs)) wU with
  | .nil => .nil
  | .cons _ p => .cons .nil (.cons (valRev (valFst p)) (valSnd p))

/-- `valDecodeNatVecBy` computes `SanthanamMA1LowerBound.decodeNatVec (valSpineLen cntU) (valSpineLen wU) xs`. -/
theorem valDecodeNatVecBy_word (cntU wU : Val) (xs : Word) :
    valDecodeNatVecBy cntU wU (wordToVal xs) =
      optToVal (fun p : List Nat × Word => .cons (listToVal natToVal p.1) (wordToVal p.2))
        (SanthanamMA1LowerBound.decodeNatVec (valSpineLen cntU) (valSpineLen wU) xs) := by
  have hnil : ∀ u : Val, valFoldAux decNatVecStep u .nil wU = .nil := by
    intro u; induction u with | nil => rfl | cons _ t _ iht => exact iht
  have hgen : ∀ (u : Val) (rev : List Nat) (rem : Word),
      (match valFoldAux decNatVecStep u
        (.cons .nil (.cons (listToVal natToVal rev) (wordToVal rem))) wU with
      | Val.nil => Val.nil
      | Val.cons _ p => Val.cons Val.nil (Val.cons (valRev (valFst p)) (valSnd p))) =
      match SanthanamMA1LowerBound.decodeNatVec (valSpineLen u) (valSpineLen wU) rem with
      | none => Val.nil
      | some (ys, tail) =>
          Val.cons Val.nil (Val.cons (listToVal natToVal (ys.reverseAux rev).reverse) (wordToVal tail)) := by
    intro u; induction u with
    | nil =>
        intro rev rem
        simp only [valFoldAux, valSpineLen, SanthanamMA1LowerBound.decodeNatVec, valFst, valSnd,
          valRev_list, List.reverseAux_nil]
    | cons h t _ iht =>
        intro rev rem
        simp only [valSpineLen, Nat.add_comm 1, SanthanamMA1LowerBound.decodeNatVec]
        let nextSt := match valTakeNatFieldBy wU (wordToVal rem) with
          | Val.nil => Val.nil
          | Val.cons _ q => Val.cons Val.nil (Val.cons (Val.cons (valFst q) (listToVal natToVal rev)) (valSnd q))
        have hstep : valFoldAux decNatVecStep (.cons h t)
            (.cons .nil (.cons (listToVal natToVal rev) (wordToVal rem))) wU =
            valFoldAux decNatVecStep t nextSt wU := rfl
        rw [hstep]; dsimp only [nextSt]; rw [valTakeNatFieldBy_word]
        cases SanthanamMA1LowerBound.takeNatField (valSpineLen wU) rem with
        | none => dsimp only [optToVal]; rw [hnil]
        | some q =>
            rcases q with ⟨x, rest⟩
            dsimp only [optToVal]
            change (match valFoldAux decNatVecStep t
              (Val.cons Val.nil (Val.cons (Val.cons (natToVal x) (listToVal natToVal rev)) (wordToVal rest))) wU with
              | Val.nil => Val.nil | Val.cons _ p => Val.cons Val.nil (Val.cons (valRev (valFst p)) (valSnd p))) = _
            have h := iht (x :: rev) rest
            dsimp only [listToVal] at h; rw [h]
            cases SanthanamMA1LowerBound.decodeNatVec (valSpineLen t) (valSpineLen wU) rest with
            | none => rfl | some r => rfl
  have h0 := hgen cntU [] xs
  dsimp only [listToVal] at h0
  dsimp only [valDecodeNatVecBy]; rw [h0]
  cases SanthanamMA1LowerBound.decodeNatVec (valSpineLen cntU) (valSpineLen wU) xs with
  | none => rfl
  | some p =>
      dsimp only [optToVal]
      change Val.cons Val.nil (Val.cons (listToVal natToVal p.1.reverse.reverse) _) = _
      rw [List.reverse_reverse]

/-- `valDecodeNatVecBy` is `ValPolyComp` on triples `.cons cntU (.cons wU xs)`. -/
theorem vp_valDecodeNatVecBy :
    ValPolyComp (fun a => valDecodeNatVecBy (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hstep : ValPolyComp decNatVecStep :=
    valPolyComp_congr (fun _ => rfl)
      (vp_opt_bind vp_p2
        (vp_opt_bind (vp_map2 vp_valTakeNatFieldBy vp_t3 (vp_sndOf vp_fst))
          (vp_pair (vp_const .nil)
            (vp_pair (vp_pair (vp_fstOf vp_fst) (vp_fstOf vp_p2)) (vp_sndOf vp_fst)))))
  have hsz : ∀ h ac ct : Val,
      encSize (decNatVecStep (.cons h (.cons ac ct))) ≤ encSize ac + 16 * (encSize h + encSize ct) ^ 1 := by
    intro h ac ct
    have hpos_h := encSize_pos h; have hpos_c := encSize_pos ct
    cases ac with
    | nil => simp [decNatVecStep, valFst, valSnd, encSize]
    | cons _ p =>
        change encSize (match valTakeNatFieldBy ct (valSnd p) with
          | .nil => .nil | .cons _ q => .cons .nil (.cons (.cons (valFst q) (valFst p)) (valSnd q))) ≤ _
        rw [Nat.pow_one]; dsimp only [valTakeNatFieldBy]
        cases valNatLe (.cons (valListLen ct) (valListLen (valSnd p))) with
        | nil => dsimp only [encSize]; omega
        | cons _ _ =>
            have hst : ∀ v : Val, encSize (valStripHeadFalse v) ≤ encSize v + 3 := by
              intro v
              have hg : ∀ u r s : Val,
                  encSize (valFst (valFoldAux
                    (fun a =>
                      let h := valFst a; let ac := valFst (valSnd a)
                      match valSnd ac with
                      | .nil => match h with | .nil => .cons .nil .nil | .cons _ _ => .cons (.cons h .nil) valTrue
                      | .cons _ _ => .cons (.cons h (valFst ac)) valTrue)
                    u (.cons r s) .nil)) ≤ encSize u + encSize r + 2 := by
                intro u; induction u with
                | nil => intro r s; simp [valFoldAux, valFst, encSize]; omega
                | cons x t _ iht =>
                    intro r s; cases s with
                    | nil =>
                        cases x with
                        | nil =>
                            have h1 := iht .nil .nil
                            dsimp only [valFoldAux, valFst, valSnd, encSize] at h1 ⊢; omega
                        | cons x1 x2 =>
                            have h1 := iht (.cons (.cons x1 x2) .nil) valTrue
                            dsimp only [valFoldAux, valFst, valSnd, encSize] at h1 ⊢
                            have := encSize_pos r; omega
                    | cons _ _ =>
                        have h1 := iht (.cons x r) valTrue
                        dsimp only [valFoldAux, valFst, valSnd, encSize] at h1 ⊢; omega
              have := hg v .nil .nil; dsimp only [valStripHeadFalse, encSize] at this ⊢; omega
            have htake : encSize (valWordToNat (valTakeBy ct (valSnd p))) ≤
                encSize (valTakeBy ct (valSnd p)) + 3 := by
              have h1 := hst (valRev (valTakeBy ct (valSnd p))); rw [encSize_valRev] at h1; exact h1
            have htk_drop : encSize (valTakeBy ct (valSnd p)) + encSize (valDropBy ct (valSnd p)) ≤
                encSize (valSnd p) + 4 := by
              have hg : ∀ u r s : Val,
                  encSize (valFst (valFoldAux takeStep u (.cons r s) .nil)) + encSize (valDropBy u s) ≤
                    encSize r + encSize s + 2 := by
                intro u; induction u with
                | nil => intro r s; simp [valFoldAux, valDropBy, valFst, encSize]
                | cons _ t _ iht =>
                    intro r s; cases s with
                    | nil =>
                        have h1 := iht r .nil
                        change encSize (valFst (valFoldAux takeStep t (.cons r .nil) .nil)) +
                          encSize (valDropBy t .nil) ≤ _
                        omega
                    | cons x xt =>
                        have h1 := iht (.cons x r) xt
                        change encSize (valFst (valFoldAux takeStep t (.cons (.cons x r) xt) .nil)) +
                          encSize (valDropBy t xt) ≤ _
                        simp only [encSize] at h1 ⊢; omega
              have h1 := hg ct .nil (valSnd p)
              dsimp only [valTakeBy]; rw [encSize_valRev]; dsimp only [encSize] at h1; omega
            have hp : encSize (valFst p) + encSize (valSnd p) ≤ encSize p + 1 := by
              cases p with
              | nil => simp [valFst, valSnd, encSize]
              | cons _ _ => simp [valFst, valSnd, encSize]; omega
            change encSize (.cons .nil (.cons (.cons (valWordToNat (valTakeBy ct (valSnd p))) (valFst p))
              (valDropBy ct (valSnd p)))) ≤ _
            simp only [encSize]; omega
  exact valPolyComp_congr (fun _ => rfl)
    (vp_opt_bind (vp_fold_add hstep 16 1 hsz vp_fst (vp_pair (vp_const .nil) (vp_pair (vp_const .nil) vp_t2)) vp_p2)
      (vp_pair (vp_const .nil) (vp_pair (vp_comp vp_valRev (vp_fstOf vp_fst)) (vp_sndOf vp_fst))))

end ValPrimitives

/-! ## Section 2: `GF(2^q)` Arithmetic (`f2Mul`, `f2Mod`, Serret Field Selection, `evalGFPoly`) -/

section GF2Arithmetic

private def f2MulStep (a : Val) : Val :=
  let b := valFst a; let ac := valFst (valSnd a)
  let acc := valFst ac; let sh := valSnd ac
  .cons (match b with | .nil => acc | .cons _ _ => valNatXor (.cons acc sh))
    (valNatConsBit (.cons .nil sh))

/-- Carryless polynomial multiplication in `F_2[X]` on canonical `natToVal` pairs `.cons a b`. -/
def valF2Mul (p : Val) : Val :=
  valFst (valFoldAux f2MulStep (valFst p) (.cons .nil (valSnd p)) .nil)

/-- `valF2Mul` computes `SanthanamMA1LowerBound.f2Mul a b` on canonical `natToVal` pairs. -/
theorem valF2Mul_nat (a b : Nat) :
    valF2Mul (.cons (natToVal a) (natToVal b)) = natToVal (SanthanamMA1LowerBound.f2Mul a b) := by
  have hgen : ∀ (u : Word) (acc sh : Nat),
      valFst (valFoldAux f2MulStep (wordToVal u) (.cons (natToVal acc) (natToVal sh)) .nil) =
      natToVal (acc ^^^ SanthanamMA1LowerBound.f2Mul (SanthanamMA1LowerBound.wordToNat u) sh) := by
    intro u; induction u with
    | nil => intro acc sh; simp [wordToVal, valFoldAux, valFst, SanthanamMA1LowerBound.wordToNat]
    | cons bit us ih =>
        intro acc sh
        have hsh : valNatConsBit (.cons .nil (natToVal sh)) = natToVal (2 * sh) := by
          simpa [boolToVal] using valNatConsBit_nat false sh
        have hmul2 : ∀ n : Nat, SanthanamMA1LowerBound.f2Mul n (2 * sh) =
            (SanthanamMA1LowerBound.f2Mul n sh) <<< 1 := by
          intro n
          rw [SanthanamMA1LowerBound.f2Mul_comm,
            show 2 * sh = sh <<< 1 from by simp [Nat.shiftLeft_eq]; omega,
            SanthanamMA1LowerBound.f2Mul_shiftLeft, SanthanamMA1LowerBound.f2Mul_comm]
        have hstep_f2 : SanthanamMA1LowerBound.f2Mul
            ((if bit then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us) sh =
            (if bit then sh else 0) ^^^
              ((SanthanamMA1LowerBound.f2Mul (SanthanamMA1LowerBound.wordToNat us) sh) <<< 1) := by
          by_cases hpos : 0 < (if bit then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us
          · rw [SanthanamMA1LowerBound.f2Mul_succ _ _ hpos]
            have hdiv : ((if bit then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us) / 2 =
                SanthanamMA1LowerBound.wordToNat us := by cases bit with | false => simp | true => simp; omega
            have hmod : (((if bit then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us) % 2 = 1) ↔
                bit = true := by cases bit <;> simp
            rw [hdiv]; cases bit <;> simp [hmod]
          · have h0 : (if bit then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us = 0 := by omega
            cases bit with
            | false =>
                have hu0 : SanthanamMA1LowerBound.wordToNat us = 0 := by simp at h0; omega
                simp [h0, hu0]
            | true => simp at h0
        cases bit with
        | false =>
            change valFst (valFoldAux f2MulStep (wordToVal us)
              (.cons (natToVal acc) (valNatConsBit (.cons .nil (natToVal sh)))) .nil) = _
            rw [hsh, ih acc (2 * sh), hmul2]
            congr 1
            rw [show SanthanamMA1LowerBound.wordToNat (false :: us) =
                (if false then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us from rfl, hstep_f2]
            simp
        | true =>
            change valFst (valFoldAux f2MulStep (wordToVal us)
              (.cons (valNatXor (.cons (natToVal acc) (natToVal sh)))
                (valNatConsBit (.cons .nil (natToVal sh)))) .nil) = _
            rw [valNatXor_nat, hsh, ih (acc ^^^ sh) (2 * sh), hmul2]
            congr 1
            rw [show SanthanamMA1LowerBound.wordToNat (true :: us) =
                (if true then 1 else 0) + 2 * SanthanamMA1LowerBound.wordToNat us from rfl, hstep_f2]
            simp [Nat.xor_assoc]
  have h0 := hgen (natBits a) 0 b
  rw [natToVal_zero, wordToNat_natBits, Nat.zero_xor] at h0
  exact h0

/-- `valF2Mul` is `ValPolyComp`. -/
theorem vp_valF2Mul : ValPolyComp valF2Mul := by
  have hstep : ValPolyComp f2MulStep :=
    vp_pair (vp_ite vp_fst (vp_map2 vp_valNatXor (vp_fstOf vp_p2) (vp_sndOf vp_p2)) (vp_fstOf vp_p2))
      (vp_map2 vp_valNatConsBit (vp_const .nil) (vp_sndOf vp_p2))
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound f2MulStep xs acc ctx (16 * encSize (.cons xs (.cons acc ctx)) + 16) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        max (encSize (valFst ac))
          (4 * (max (valSpineLen (valFst ac)) (valSpineLen (valSnd ac)) + valSpineLen ys) + 1) +
          (encSize (valSnd ac) + 2 * valSpineLen ys) + 1 ≤ M →
        valFoldBound f2MulStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          set a' := match h with | .nil => valFst ac | .cons _ _ => valNatXor (.cons (valFst ac) (valSnd ac))
          set s' := valNatConsBit (.cons .nil (valSnd ac))
          have hs'_sz : encSize s' ≤ encSize (valSnd ac) + 2 := by
            dsimp only [s', valNatConsBit]; cases valSnd ac with
            | nil => simp [valFst, valSnd, encSize]
            | cons _ _ => simp [valFst, valSnd, encSize]; omega
          have hs'_sp : valSpineLen s' ≤ valSpineLen (valSnd ac) + 1 := by
            dsimp only [s', valNatConsBit]; cases valSnd ac with
            | nil => simp [valFst, valSnd, valSpineLen]
            | cons _ _ => simp [valFst, valSnd, valSpineLen]; omega
          have ha' : encSize a' ≤ max (encSize (valFst ac))
                (4 * (max (valSpineLen (valFst ac)) (valSpineLen (valSnd ac)) + 1) + 1) ∧
              valSpineLen a' ≤ max (valSpineLen (valFst ac)) (valSpineLen (valSnd ac)) + 1 := by
            dsimp only [a']; cases h with
            | nil => dsimp only; exact ⟨Nat.le_max_left _ _, by omega⟩
            | cons _ _ =>
                dsimp only
                have hx := valNatXor_bits_and_len (valFst ac) (valSnd ac)
                have := encSize_of_valIsBits hx.1
                exact ⟨Nat.le_trans (by omega) (Nat.le_max_right _ _), by omega⟩
          simp only [valSpineLen] at hM
          have hstep_eq : f2MulStep (.cons h (.cons ac ctx)) = .cons a' s' := rfl
          rw [hstep_eq]
          exact iht (.cons a' s') M
            (by dsimp only [encSize]; omega) (by dsimp only [valFst, valSnd]; omega)
    refine hgen xs acc (16 * encSize (.cons xs (.cons acc ctx)) + 16) (by simp [encSize]; omega) ?_
    have h1 := valSpineLen_le_encSize (valFst acc)
    have h2 := valSpineLen_le_encSize (valSnd acc)
    have h3 := valSpineLen_le_encSize xs
    have h4 : encSize (valFst acc) + encSize (valSnd acc) ≤ encSize acc + 1 := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    simp only [encSize]; omega
  exact vp_fstOf (vp_fold hstep ⟨32, 1, by decide, fun xs acc ctx => by
    have hpos := encSize_pos (.cons xs (.cons acc ctx))
    simp only [Nat.pow_one]
    exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
    vp_fst (vp_pair (vp_const .nil) vp_snd) (vp_const .nil))

private def f2ModStep (q : Val) : Val :=
  let b := valFst q; let ac := valFst (valSnd q); let c := valSnd (valSnd q)
  let r1 := valNatConsBit (.cons b ac)
  match valNatEq (.cons (valListLen r1) (valSnd c)) with
  | .nil => r1 | .cons _ _ => valNatXor (.cons r1 (valFst c))

/-- Euclidean remainder `f2Mod a m` in `F_2[X]` on pairs `.cons a m` (`0 < m`),
capped at `valSpineLen m` bits via `valTakeBy` for uniform worst-case size bounds. -/
def valF2Mod (p : Val) : Val :=
  let a := valFst p; let m := valSnd p
  valTakeBy m (valFoldAux f2ModStep (valRev a) .nil (.cons m (valListLen m)))

/-- `valF2Mod` computes `SanthanamMA1LowerBound.f2Mod a m` for every positive modulus `0 < m`. -/
theorem valF2Mod_nat {a m : Nat} (hm : 0 < m) :
    valF2Mod (.cons (natToVal a) (natToVal m)) = natToVal (SanthanamMA1LowerBound.f2Mod a m) := by
  have hstep : ∀ (b : Bool) (r : Nat), SanthanamMA1LowerBound.bitLen r < SanthanamMA1LowerBound.bitLen m →
      let r1 := (if b then 1 else 0) + 2 * r
      let r' := if SanthanamMA1LowerBound.bitLen r1 = SanthanamMA1LowerBound.bitLen m then r1 ^^^ m else r1
      SanthanamMA1LowerBound.bitLen r' < SanthanamMA1LowerBound.bitLen m ∧
      SanthanamMA1LowerBound.f2Mod r' m = SanthanamMA1LowerBound.f2Mod r1 m := by
    intro b r hr
    set r1 := (if b then 1 else 0) + 2 * r
    have hbl1 : SanthanamMA1LowerBound.bitLen r1 ≤ SanthanamMA1LowerBound.bitLen m := by
      by_cases h0 : r1 = 0
      · simp [h0, SanthanamMA1LowerBound.bitLen_zero]
      · have hp : 0 < r1 := Nat.pos_of_ne_zero h0
        have hdiv : r1 / 2 = r := by dsimp only [r1]; cases b with | false => simp | true => simp; omega
        rw [SanthanamMA1LowerBound.bitLen_div_two hp, hdiv]; omega
    by_cases heq : SanthanamMA1LowerBound.bitLen r1 = SanthanamMA1LowerBound.bitLen m
    · have hp : 0 < r1 := SanthanamMA1LowerBound.bitLen_pos_iff.mp
        (by have := SanthanamMA1LowerBound.bitLen_pos_iff.mpr hm; omega)
      have hlt := SanthanamMA1LowerBound.bitLen_xor_cancel hp heq
      have hmod : SanthanamMA1LowerBound.f2Mod (r1 ^^^ m) m = SanthanamMA1LowerBound.f2Mod r1 m := by
        rw [SanthanamMA1LowerBound.f2Mod_xor _ _ _ hm]
        have hmm : SanthanamMA1LowerBound.f2Mod m m = 0 :=
          (SanthanamMA1LowerBound.f2DivMod_unique hm (q := 1) (r := 0)
            (by rw [SanthanamMA1LowerBound.f2Mul_one_left, Nat.xor_zero])
            (by simp [SanthanamMA1LowerBound.bitLen_pos_iff.mpr hm])).2
        rw [hmm, Nat.xor_zero]
      simp only [heq, ↓reduceIte]; exact ⟨heq ▸ hlt, hmod⟩
    · simp only [heq, ↓reduceIte]; exact ⟨by omega, trivial⟩
  have hgen : ∀ (w : Word) (r : Nat), SanthanamMA1LowerBound.bitLen r < SanthanamMA1LowerBound.bitLen m →
      ∃ rOut, valFoldAux f2ModStep (wordToVal w) (natToVal r)
        (.cons (natToVal m) (natToVal (SanthanamMA1LowerBound.bitLen m))) = natToVal rOut ∧
      SanthanamMA1LowerBound.bitLen rOut < SanthanamMA1LowerBound.bitLen m ∧
      SanthanamMA1LowerBound.f2Mod rOut m =
        SanthanamMA1LowerBound.f2Mod (SanthanamMA1LowerBound.wordToNat w.reverse + 2 ^ w.length * r) m := by
    intro w; induction w with
    | nil => intro r hr; exact ⟨r, rfl, hr, by simp [SanthanamMA1LowerBound.wordToNat]⟩
    | cons b ws ih =>
        intro r hr
        rcases hstep b r hr with ⟨hbl', hmod'⟩
        set r1 := (if b then 1 else 0) + 2 * r
        set r' := if SanthanamMA1LowerBound.bitLen r1 = SanthanamMA1LowerBound.bitLen m then r1 ^^^ m else r1
        rcases ih r' hbl' with ⟨rOut, hfold, hblOut, hmodOut⟩
        refine ⟨rOut, ?_, hblOut, ?_⟩
        · change valFoldAux f2ModStep (wordToVal ws)
            (let v1 := valNatConsBit (.cons (boolToVal b) (natToVal r))
             match valNatEq (.cons (valListLen v1) (natToVal (SanthanamMA1LowerBound.bitLen m))) with
             | .nil => v1 | .cons _ _ => valNatXor (.cons v1 (natToVal m)))
            (.cons (natToVal m) (natToVal (SanthanamMA1LowerBound.bitLen m))) = natToVal rOut
          rw [valNatConsBit_nat]; dsimp only; rw [valListLen_nat, valNatEq_nat]
          by_cases heq : SanthanamMA1LowerBound.bitLen r1 = SanthanamMA1LowerBound.bitLen m
          · have hr' : r' = r1 ^^^ m := by simp only [r', heq, ↓reduceIte]
            rw [hr'] at hfold
            rw [decide_eq_true heq]; dsimp only [boolToVal]; rw [valNatXor_nat]; exact hfold
          · have hr' : r' = r1 := by simp only [r', heq, ↓reduceIte]
            rw [hr'] at hfold
            rw [decide_eq_false heq]; dsimp only [boolToVal]; exact hfold
        · rw [hmodOut]
          have hrev : SanthanamMA1LowerBound.wordToNat (b :: ws).reverse + 2 ^ (b :: ws).length * r =
              SanthanamMA1LowerBound.wordToNat ws.reverse + 2 ^ ws.length * r1 := by
            simp only [List.reverse_cons, List.length_cons, wordToNat_append_rev, Nat.pow_succ,
              SanthanamMA1LowerBound.wordToNat, r1]
            cases b <;> simp <;> ring
          rw [hrev]
          have hadd_xor : ∀ u k x : Nat, u < 2 ^ k → u + 2 ^ k * x = u ^^^ (x <<< k) := by
            intro u k x hu
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
            by_cases hj : j < k
            · have hge : ¬ (j ≥ k) := by omega
              simp only [hge, decide_false, Bool.false_and, Bool.xor_false]
              have hdiv : (u + 2 ^ k * x) % 2 ^ k = u := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
              have hm1 := Nat.testBit_mod_two_pow (u + 2 ^ k * x) k j
              rw [hdiv] at hm1
              simp only [hj, decide_true, Bool.true_and] at hm1
              exact hm1.symm
            · have hge : j ≥ k := by omega
              have huf : u.testBit j = false := SanthanamMA1LowerBound.testBit_lt_two_pow hu hge
              simp only [huf, Bool.false_xor, hge, decide_true, Bool.true_and]
              have hd : (u + 2 ^ k * x) / 2 ^ k = x := by
                rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hu, Nat.zero_add]
              rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                show 2 ^ j = 2 ^ k * 2 ^ (j - k) from by rw [← Nat.pow_add, Nat.add_sub_of_le hge],
                ← Nat.div_div_eq_div_mul, hd]
          have hlt := SanthanamMA1LowerBound.wordToNat_lt ws.reverse
          rw [List.length_reverse] at hlt
          rw [hadd_xor _ _ r' hlt, hadd_xor _ _ r1 hlt,
            SanthanamMA1LowerBound.f2Mod_xor _ _ _ hm, SanthanamMA1LowerBound.f2Mod_xor _ _ _ hm]
          congr 1
          have hsh : ∀ x : Nat, x <<< ws.length = SanthanamMA1LowerBound.f2Mul x (1 <<< ws.length) := by
            intro x; rw [SanthanamMA1LowerBound.f2Mul_comm, SanthanamMA1LowerBound.f2Mul_shiftLeft,
              SanthanamMA1LowerBound.f2Mul_one_left]
          rw [hsh r', hsh r1, SanthanamMA1LowerBound.f2Mod_f2Mul_left r' _ _ hm,
            SanthanamMA1LowerBound.f2Mod_f2Mul_left r1 _ _ hm, hmod']
  have h0 := hgen (natBits a).reverse 0 (by simp [SanthanamMA1LowerBound.bitLen_pos_iff.mpr hm])
  rcases h0 with ⟨rOut, hfold, hblOut, hmodOut⟩
  simp only [List.reverse_reverse, wordToNat_natBits, Nat.mul_zero, Nat.add_zero] at hmodOut
  have hrOut : rOut = SanthanamMA1LowerBound.f2Mod a m := by
    rw [← SanthanamMA1LowerBound.f2Mod_eq_self hblOut, hmodOut]
  subst hrOut
  dsimp only [valF2Mod, valFst, valSnd]
  rw [show valRev (natToVal a) = wordToVal (natBits a).reverse from valRev_word (natBits a),
    valListLen_nat]
  rw [natToVal_zero] at hfold
  rw [hfold]
  dsimp only [natToVal]
  rw [valTakeBy_word, valSpineLen_wordToVal, natBits_length,
    List.take_of_length_le (by rw [natBits_length]; omega)]

/-- Worst-case bit-shape and spine-length bound for `valF2Mod` on arbitrary `Val` inputs. -/
theorem valF2Mod_bits_and_len (a m : Val) :
    valIsBits (valF2Mod (.cons a m)) ∧ valSpineLen (valF2Mod (.cons a m)) ≤ valSpineLen m := by
  have hstep_bits : ∀ (b ac c : Val), valIsBits ac → valIsBits (f2ModStep (.cons b (.cons ac c))) := by
    intro b ac c hac
    have hr1 : valIsBits (valNatConsBit (.cons b ac)) := by
      dsimp only [valNatConsBit, valFst, valSnd]
      cases b with
      | nil => cases ac <;> [exact trivial; exact ⟨by decide, hac⟩]
      | cons _ _ => exact ⟨by decide, hac⟩
    change valIsBits (match valNatEq (.cons (valListLen (valNatConsBit (.cons b ac))) (valSnd c)) with
      | .nil => valNatConsBit (.cons b ac)
      | .cons _ _ => valNatXor (.cons (valNatConsBit (.cons b ac)) (valFst c)))
    cases valNatEq (.cons (valListLen (valNatConsBit (.cons b ac))) (valSnd c)) with
    | nil => exact hr1
    | cons _ _ => exact (valNatXor_bits_and_len _ _).1
  have hfold_bits : ∀ u ac c : Val, valIsBits ac → valIsBits (valFoldAux f2ModStep u ac c) := by
    intro u; induction u with
    | nil => intro ac _ hac; exact hac
    | cons h t _ iht => intro ac c hac; exact iht _ c (hstep_bits h ac c hac)
  exact valTakeBy_bits_and_len m _ (hfold_bits _ .nil _ trivial)

/-- `valF2Mod` is `ValPolyComp`. -/
theorem vp_valF2Mod : ValPolyComp valF2Mod := by
  have hstep : ValPolyComp f2ModStep :=
    vp_let (vp_map2 vp_valNatConsBit vp_fst vp_p2)
      (vp_ite (vp_map2 vp_valNatEq (vp_comp vp_valListLen vp_fst) (vp_sndOf (vp_sndOf vp_t2)))
        (vp_map2 vp_valNatXor vp_fst (vp_fstOf (vp_sndOf vp_t2))) vp_fst)
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound f2ModStep xs acc ctx (16 * encSize (.cons xs (.cons acc ctx)) + 16) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        max (encSize ac) (4 * (max (valSpineLen ac) (valSpineLen (valFst ctx)) + valSpineLen ys) + 1) +
          4 * valSpineLen ys + 4 ≤ M →
        valFoldBound f2ModStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          set r1 := valNatConsBit (.cons h ac)
          have hr1_sz : encSize r1 ≤ encSize ac + 4 := by
            dsimp only [r1, valNatConsBit, valFst, valSnd]
            cases h with
            | nil => cases ac with | nil => simp [encSize] | cons _ _ => simp [encSize]; omega
            | cons _ _ => simp [valTrue, boolToVal, encSize]; omega
          have hr1_sp : valSpineLen r1 ≤ valSpineLen ac + 1 := by
            dsimp only [r1, valNatConsBit, valFst, valSnd]
            cases h with
            | nil => cases ac with | nil => simp [valSpineLen] | cons _ _ => simp [valSpineLen]; omega
            | cons _ _ => simp [valSpineLen]; omega
          set r' := match valNatEq (.cons (valListLen r1) (valSnd ctx)) with
            | .nil => r1 | .cons _ _ => valNatXor (.cons r1 (valFst ctx))
          simp only [valSpineLen] at hM
          dsimp only [f2ModStep, valFst, valSnd]
          have hnext : encSize r' ≤ M ∧
              max (encSize r') (4 * (max (valSpineLen r') (valSpineLen (valFst ctx)) + valSpineLen t) + 1) +
                4 * valSpineLen t + 4 ≤ M := by
            dsimp only [r']
            cases valNatEq (.cons (valListLen r1) (valSnd ctx)) with
            | nil => dsimp only; omega
            | cons _ _ =>
                dsimp only
                have hx := valNatXor_bits_and_len r1 (valFst ctx)
                have := encSize_of_valIsBits hx.1; have := hx.2; omega
          exact iht r' M hnext.1 hnext.2
    refine hgen xs acc (16 * encSize (.cons xs (.cons acc ctx)) + 16) (by simp [encSize]; omega) ?_
    have h1 := valSpineLen_le_encSize acc
    have h2 := valSpineLen_le_encSize (valFst ctx)
    have h3 := valSpineLen_le_encSize xs
    have h4 : encSize (valFst ctx) ≤ encSize ctx := by
      cases ctx with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    simp only [encSize]; omega
  exact vp_map2 vp_valTakeBy vp_snd
    (vp_fold hstep ⟨32, 1, by decide, fun xs acc ctx => by
      have hpos := encSize_pos (.cons xs (.cons acc ctx))
      simp only [Nat.pow_one]
      exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
      (vp_comp vp_valRev vp_fst) (vp_const .nil) (vp_pair vp_snd (vp_comp vp_valListLen vp_snd)))

private def serretStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let ctx := valSnd (valSnd a)
  let done := valFst ac; let p := valSnd ac
  let e := valFst p; let u3 := valSnd p
  match done with
  | .cons _ _ => ac
  | .nil =>
      let uClean := valReplicateBy u3 .nil
      let u2 := valAppend uClean uClean
      match valDropBy u2 ctx with
      | .nil => .cons valTrue (.cons e uClean)
      | .cons _ _ => .cons .nil (.cons (valNatSucc e) (valAppend uClean u2))

/-- Compute `(.cons (natToVal e) (unaryVal (3 ^ e)))` for `e = serretExpFor B` in time poly in `bitLen B`. -/
def valSerretInfo (B : Val) : Val :=
  valSnd (valFoldAux serretStep B (.cons .nil (.cons .nil (unaryVal 1))) (valNatPred B))

/-- `valSerretInfo (natToVal B)` returns `.cons (natToVal (serretExpFor B)) (unaryVal (3 ^ serretExpFor B))`. -/
theorem valSerretInfo_nat (B : Nat) :
    valSerretInfo (natToVal B) =
      .cons (natToVal (SanthanamMA1LowerBound.serretExpFor B))
        (unaryVal (3 ^ SanthanamMA1LowerBound.serretExpFor B)) := by
  have hcond : ∀ k : Nat, SanthanamMA1LowerBound.bitLen (B - 1) ≤ k ↔ B ≤ 2 ^ k := by
    intro k; constructor
    · intro h
      by_cases h0 : B = 0
      · subst h0; exact Nat.zero_le _
      · have hlt := Nat.lt_of_lt_of_le (SanthanamMA1LowerBound.lt_two_pow_bitLen (B - 1))
          (Nat.pow_le_pow_right (by decide) h)
        omega
    · intro h
      by_cases h0 : B = 0
      · subst h0; simp [SanthanamMA1LowerBound.bitLen_zero]
      · exact SanthanamMA1LowerBound.bitLen_le_of_lt_pow (by omega)
  have haux_stable : ∀ (e f₁ f₂ : Nat), B ≤ 2 ^ SanthanamMA1LowerBound.serretDeg (e + f₁) →
      f₁ ≤ f₂ → SanthanamMA1LowerBound.serretExpAux B e f₁ = SanthanamMA1LowerBound.serretExpAux B e f₂ := by
    intro e f₁; induction f₁ generalizing e with
    | zero =>
        intro f₂ hle _; cases f₂ with
        | zero => rfl
        | succ f₂ => simp only [SanthanamMA1LowerBound.serretExpAux, Nat.add_zero] at hle ⊢; simp [hle]
    | succ f₁ ih =>
        intro f₂ hle hle2; cases f₂ with
        | zero => omega
        | succ f₂ =>
            simp only [SanthanamMA1LowerBound.serretExpAux]
            split_ifs with hB
            · rfl
            · exact ih (e + 1) f₂ (by simpa [Nat.add_assoc, Nat.add_comm 1] using hle) (by omega)
  have hdeg_ge : ∀ n : Nat, n ≤ SanthanamMA1LowerBound.serretDeg n := by
    intro n; induction n with
    | zero => simp [SanthanamMA1LowerBound.serretDeg]
    | succ n ih =>
        have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
        simp only [SanthanamMA1LowerBound.serretDeg, Nat.pow_succ] at ih ⊢; omega
  have hstep_drop : ∀ e : Nat,
      valDropBy (valAppend (unaryVal (3 ^ e)) (unaryVal (3 ^ e))) (natToVal (B - 1)) = .nil ↔
      B ≤ 2 ^ SanthanamMA1LowerBound.serretDeg e := by
    intro e
    rw [valAppend_unary, valDropBy_eq_nil_iff, valSpineLen_unaryVal, natToVal,
      valSpineLen_wordToVal, natBits_length, ← Nat.two_mul]
    exact hcond (SanthanamMA1LowerBound.serretDeg e)
  have hgen : ∀ (u : Val) (done : Bool) (e : Nat),
      valSnd (valFoldAux serretStep u
        (.cons (boolToVal done) (.cons (natToVal e) (unaryVal (3 ^ e)))) (natToVal (B - 1))) =
      let e' := if done then e else SanthanamMA1LowerBound.serretExpAux B e (valSpineLen u)
      .cons (natToVal e') (unaryVal (3 ^ e')) := by
    intro u; induction u with
    | nil =>
        intro done e; cases done <;> simp [valFoldAux, valSnd, valSpineLen, SanthanamMA1LowerBound.serretExpAux]
    | cons _ t _ iht =>
        intro done e; cases done with
        | true =>
            simpa only [valFoldAux, serretStep, valFst, valSnd, boolToVal, ↓reduceIte] using iht true e
        | false =>
            simp only [valSpineLen, Nat.add_comm 1, SanthanamMA1LowerBound.serretExpAux]
            change valSnd (valFoldAux serretStep t
              (let uClean := valReplicateBy (unaryVal (3 ^ e)) .nil
               let u2 := valAppend uClean uClean
               match valDropBy u2 (natToVal (B - 1)) with
               | .nil => .cons valTrue (.cons (natToVal e) uClean)
               | .cons _ _ => .cons .nil (.cons (valNatSucc (natToVal e)) (valAppend uClean u2)))
              (natToVal (B - 1))) = _
            rw [valReplicateBy_nil, valSpineLen_unaryVal]
            cases hd : valDropBy (valAppend (unaryVal (3 ^ e)) (unaryVal (3 ^ e))) (natToVal (B - 1)) with
            | nil =>
                have hle := (hstep_drop e).mp hd
                dsimp only; rw [hd]; simp only [hle, Bool.false_eq_true, ↓reduceIte]
                have h := iht true e; simp only [↓reduceIte] at h; exact h
            | cons _ _ =>
                have hnot : ¬ B ≤ 2 ^ SanthanamMA1LowerBound.serretDeg e := fun hle => by
                  have := (hstep_drop e).mpr hle; rw [hd] at this; cases this
                dsimp only; rw [hd]; simp only [hnot, Bool.false_eq_true, ↓reduceIte, valNatSucc_nat, valAppend_unary]
                have h3 : 3 ^ e + (3 ^ e + 3 ^ e) = 3 ^ (e + 1) := by rw [Nat.pow_succ]; omega
                rw [h3]
                have h := iht false (e + 1); simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
  have h0 := hgen (natToVal B) false 0
  simp only [Bool.false_eq_true, ↓reduceIte, boolToVal, natToVal_zero, Nat.pow_zero] at h0
  dsimp only [valSerretInfo]; rw [valNatPred_nat, h0]
  have hbl_le : ∀ n : Nat, SanthanamMA1LowerBound.bitLen n ≤ n := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
        cases n with
        | zero => simp [SanthanamMA1LowerBound.bitLen_zero]
        | succ m =>
            rw [SanthanamMA1LowerBound.bitLen_div_two (Nat.succ_pos m)]
            by_cases hm0 : m = 0
            · subst hm0; simp [SanthanamMA1LowerBound.bitLen_zero]
            · exact Nat.succ_le_succ (Nat.le_trans
                (ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))) (by omega))
  have hB_le : B ≤ 2 ^ SanthanamMA1LowerBound.serretDeg (0 + SanthanamMA1LowerBound.bitLen B) := by
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_of_lt (SanthanamMA1LowerBound.lt_two_pow_bitLen B))
      (Nat.pow_le_pow_right (by decide) (hdeg_ge _))
  have heq : SanthanamMA1LowerBound.serretExpAux B 0 (valSpineLen (natToVal B)) =
      SanthanamMA1LowerBound.serretExpFor B := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]
    exact haux_stable 0 (SanthanamMA1LowerBound.bitLen B) B hB_le (hbl_le B)
  rw [heq]

/-- `valSerretInfo` is `ValPolyComp`. -/
theorem vp_valSerretInfo : ValPolyComp valSerretInfo := by
  have hstep : ValPolyComp serretStep :=
    valPolyComp_congr (fun a => by
      have hf : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
      have hs : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
      simp only [serretStep, hf, hs]; cases valFst (valFst (valSnd a)) <;> rfl)
    (vp_ite (vp_fstOf vp_p2) vp_p2
      (vp_let (vp_map2 vp_valReplicateBy (vp_sndOf (vp_sndOf vp_p2)) (vp_const .nil))
        (vp_let (vp_map2 vp_valAppend vp_fst vp_fst)
          (vp_ite (vp_map2 vp_valDropBy vp_fst (vp_sndOf (vp_sndOf vp_t2)))
            (vp_pair (vp_const .nil)
              (vp_pair (vp_comp vp_valNatSucc (vp_fstOf (vp_sndOf (vp_fstOf (vp_sndOf vp_t2)))))
                (vp_map2 vp_valAppend vp_p2 vp_fst)))
            (vp_pair (vp_const valTrue)
              (vp_pair (vp_fstOf (vp_sndOf (vp_fstOf (vp_sndOf vp_t2)))) vp_p2))))))
  have hlen1 : valSpineLen (natToVal 1) = 1 := by
    dsimp only [natToVal]; rw [valSpineLen_wordToVal, natBits_length,
      SanthanamMA1LowerBound.bitLen_div_two (by decide)]
    simp [SanthanamMA1LowerBound.bitLen]
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound serretStep xs acc ctx (24 * encSize (.cons xs (.cons acc ctx)) + 32) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat),
        encSize ac ≤ M →
        max (encSize (valFst (valSnd ac)))
          (4 * (valSpineLen (valFst (valSnd ac)) + 2 * valSpineLen ys + 1) + 1) +
          max (2 * valSpineLen (valSnd (valSnd ac))) (3 * valSpineLen ctx) + 16 ≤ M →
        valFoldBound serretStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht =>
          intro ac M hac hM
          refine ⟨hac, ?_⟩
          cases hd : valFst ac with
          | cons _ _ =>
              have hnext : serretStep (.cons h (.cons ac ctx)) = ac := by
                change (match valFst ac with | .cons _ _ => ac | .nil => _) = ac; rw [hd]
              rw [hnext]; simp only [valSpineLen] at hM; exact iht ac M hac (by omega)
          | nil =>
              set e := valFst (valSnd ac); set u3 := valSnd (valSnd ac)
              set uClean := valReplicateBy u3 .nil; set u2 := valAppend uClean uClean
              have huc : uClean = unaryVal (valSpineLen u3) := valReplicateBy_nil u3
              have hu2 : u2 = unaryVal (2 * valSpineLen u3) := by
                dsimp only [u2]; rw [huc, valAppend_unary]; congr 1; omega
              simp only [valSpineLen] at hM
              cases hdrop : valDropBy u2 ctx with
              | nil =>
                  have heq : serretStep (.cons h (.cons ac ctx)) = .cons valTrue (.cons e uClean) := by
                    change (match valFst ac with
                      | .cons _ _ => ac
                      | .nil => (match valDropBy u2 ctx with
                          | .nil => .cons valTrue (.cons e uClean) | .cons _ _ => _)) = _
                    rw [hd, hdrop]
                  rw [heq]
                  have hszu : encSize uClean = 2 * valSpineLen u3 + 1 := by rw [huc, encSize_unaryVal]
                  have hspu : valSpineLen uClean = valSpineLen u3 := by rw [huc, valSpineLen_unaryVal]
                  have htr : encSize valTrue = 3 := rfl
                  exact iht (.cons valTrue (.cons e uClean)) M
                    (by dsimp only [encSize]; omega) (by dsimp only [valFst, valSnd]; omega)
              | cons _ _ =>
                  have heq : serretStep (.cons h (.cons ac ctx)) =
                      .cons .nil (.cons (valNatSucc e) (valAppend uClean u2)) := by
                    change (match valFst ac with
                      | .cons _ _ => ac
                      | .nil => (match valDropBy u2 ctx with
                          | .nil => _ | .cons _ _ => .cons .nil (.cons (valNatSucc e) (valAppend uClean u2)))) = _
                    rw [hd, hdrop]
                  rw [heq]
                  have hlt : 2 * valSpineLen u3 < valSpineLen ctx := by
                    by_contra hge
                    have hle : valSpineLen ctx ≤ valSpineLen u2 := by rw [hu2, valSpineLen_unaryVal]; omega
                    have := (valDropBy_eq_nil_iff u2 ctx).mpr hle; rw [hdrop] at this; cases this
                  have hu3_next : valAppend uClean u2 = unaryVal (3 * valSpineLen u3) := by
                    rw [huc, hu2, valAppend_unary]; congr 1; omega
                  have hszu : encSize (valAppend uClean u2) = 6 * valSpineLen u3 + 1 := by
                    rw [hu3_next, encSize_unaryVal]; omega
                  have hspu : valSpineLen (valAppend uClean u2) = 3 * valSpineLen u3 := by
                    rw [hu3_next, valSpineLen_unaryVal]
                  have ha := valNatAdd_bits_and_len e (natToVal 1)
                  have hsze : encSize (valNatSucc e) ≤ 4 * (max (valSpineLen e) 1 + 1) + 1 := by
                    have := encSize_of_valIsBits ha.1; dsimp only [valNatSucc]; omega
                  have hspe : valSpineLen (valNatSucc e) ≤ max (valSpineLen e) 1 + 1 := by
                    dsimp only [valNatSucc]; omega
                  exact iht (.cons .nil (.cons (valNatSucc e) (valAppend uClean u2))) M
                    (by dsimp only [encSize]; omega) (by dsimp only [valFst, valSnd]; omega)
    refine hgen xs acc (24 * encSize (.cons xs (.cons acc ctx)) + 32) (by simp [encSize]; omega) ?_
    have h1 := valSpineLen_le_encSize (valFst (valSnd acc))
    have h2 := valSpineLen_le_encSize (valSnd (valSnd acc))
    have h3 := valSpineLen_le_encSize xs; have h4 := valSpineLen_le_encSize ctx
    have h5 : encSize (valFst (valSnd acc)) ≤ encSize acc ∧
        encSize (valSnd (valSnd acc)) ≤ encSize acc := by
      cases acc with
      | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons _ p =>
          cases p with
          | nil => simp [valFst, valSnd, encSize]
          | cons _ _ => simp [valFst, valSnd, encSize]; omega
    simp only [encSize]; omega
  exact vp_sndOf (vp_fold hstep ⟨56, 1, by decide, fun xs acc ctx => by
    have hpos := encSize_pos (.cons xs (.cons acc ctx))
    simp only [Nat.pow_one]; exact valFoldBound_mono (by omega) (hbd xs acc ctx)⟩
    vp_id (vp_const (.cons .nil (.cons .nil (unaryVal 1)))) vp_valNatPred)

/-- Construct `natToVal (serretPoly e)` directly from `u3 = unaryVal (3 ^ e)` in `O(3^e)` time. -/
def valSerretPolyFromU3 (u3 : Val) : Val :=
  let t := valSnd u3
  .cons valTrue (valAppend t (.cons valTrue (valAppend t (.cons valTrue .nil))))

/-- `valSerretPolyFromU3 (unaryVal (3 ^ e)) = natToVal (serretPoly e)`. -/
theorem valSerretPolyFromU3_eq (e : Nat) :
    valSerretPolyFromU3 (unaryVal (3 ^ e)) = natToVal (SanthanamMA1LowerBound.serretPoly e) := by
  have hpos : 1 ≤ 3 ^ e := Nat.one_le_pow e 3 (by decide)
  set k := 3 ^ e - 1; have hk : k + 1 = 3 ^ e := Nat.sub_add_cancel hpos
  have hun : ∀ n, unaryVal n = wordToVal (List.replicate n false) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => simp [unaryVal, wordToVal, boolToVal, List.replicate_succ, ih]
  have hsnd : valSnd (unaryVal (3 ^ e)) = wordToVal (List.replicate k false) := by
    rw [← hk, unaryVal, valSnd, hun]
  let w : Word := true :: (List.replicate k false ++ (true :: (List.replicate k false ++ [true])))
  have hval : valSerretPolyFromU3 (unaryVal (3 ^ e)) = wordToVal w := by
    dsimp only [valSerretPolyFromU3]; rw [hsnd]
    change Val.cons (boolToVal true) (valAppend (wordToVal (List.replicate k false))
      (Val.cons (boolToVal true) (valAppend (wordToVal (List.replicate k false)) (wordToVal [true])))) = _
    rw [valAppend_word]
    change Val.cons (boolToVal true) (valAppend (wordToVal (List.replicate k false))
      (wordToVal (true :: (List.replicate k false ++ [true])))) = _
    rw [valAppend_word]; rfl
  have hwn : SanthanamMA1LowerBound.wordToNat w = SanthanamMA1LowerBound.serretPoly e := by
    have hrep : ∀ n u, SanthanamMA1LowerBound.wordToNat (List.replicate n false ++ u) =
        2 ^ n * SanthanamMA1LowerBound.wordToNat u := by
      intro n; induction n with
      | zero => intro u; simp
      | succ n ih => intro u; simp [List.replicate_succ, SanthanamMA1LowerBound.wordToNat, ih, Nat.pow_succ]; ring
    dsimp only [w, SanthanamMA1LowerBound.wordToNat]
    rw [hrep, SanthanamMA1LowerBound.wordToNat, hrep]
    simp only [SanthanamMA1LowerBound.wordToNat, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    have h1 : 1 + 2 * (2 ^ k * (1 + 2 * (2 ^ k * 1))) = 2 ^ (2 * 3 ^ e) + 2 ^ (3 ^ e) + 1 := by
      have hp1 : 2 * 2 ^ k = 2 ^ (3 ^ e) := by rw [← hk, Nat.pow_succ]; ring
      have hp2 : 2 ^ (2 * 3 ^ e) = 2 ^ (3 ^ e) * 2 ^ (3 ^ e) := by rw [Nat.two_mul, Nat.pow_add]
      rw [hp2, ← hp1]; ring
    rw [h1]
    have hxor : SanthanamMA1LowerBound.serretPoly e = 2 ^ (2 * 3 ^ e) + 2 ^ (3 ^ e) + 1 := by
      dsimp only [SanthanamMA1LowerBound.serretPoly]
      have hge : 2 ≤ 2 ^ (3 ^ e) := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos; omega
      have hlt2 : 2 ^ (3 ^ e) + 1 < 2 ^ (2 * 3 ^ e) := by
        rw [Nat.two_mul, Nat.pow_add]; nlinarith
      apply Nat.eq_of_testBit_eq; intro j
      have hsum : ∀ x a b : Nat, a < 2 ^ b → (2 ^ b + a).testBit x = (decide (x = b) || a.testBit x) := by
        intro x a b ha
        by_cases hxb : x < b
        · have hmod : (2 ^ b + a) % 2 ^ b = a := by
            rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
          have hm1 := Nat.testBit_mod_two_pow (2 ^ b + a) b x
          rw [hmod] at hm1
          simp only [hxb, decide_true, Bool.true_and] at hm1
          simp only [show x ≠ b by omega, decide_false, Bool.false_or]; exact hm1.symm
        · have hge' : b ≤ x := by omega
          have haf : a.testBit x = false := SanthanamMA1LowerBound.testBit_lt_two_pow ha hge'
          have hdiv : (2 ^ b + a) / 2 ^ b = 1 := by
            rw [Nat.add_comm, Nat.add_div_right _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt ha]
          simp only [haf, Bool.or_false]
          rw [Nat.testBit_eq_decide_div_mod_eq,
            show 2 ^ x = 2 ^ b * 2 ^ (x - b) from by rw [← Nat.pow_add, Nat.add_sub_of_le hge'],
            ← Nat.div_div_eq_div_mul, hdiv]
          by_cases hxe : x = b
          · subst hxe; simp
          · have hp : 2 ≤ 2 ^ (x - b) := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ x - b); omega
            simp [hxe, Nat.div_eq_of_lt (by omega : 1 < 2 ^ (x - b))]
      have h1bit : ∀ m, (1 : Nat).testBit m = decide (m = 0) := by
        intro m; cases m <;> simp [Nat.testBit_zero, Nat.testBit_succ]
      have hsh1 : ∀ n m : Nat, (1 <<< n).testBit m = decide (m = n) := by
        intro n m; rw [Nat.testBit_shiftLeft, h1bit]
        by_cases h1 : m = n
        · subst h1; simp
        · by_cases h2 : m ≥ n
          · simp [h1, h2]; omega
          · simp [h1, h2]
      rw [Nat.add_assoc, hsum j (2 ^ (3 ^ e) + 1) (2 * 3 ^ e) hlt2, hsum j 1 (3 ^ e) (by omega),
        Nat.testBit_xor, Nat.testBit_xor, hsh1, hsh1, h1bit]
      clear h1 hlt2 hrep hval hsnd hun hk
      set p := 3 ^ e; have hp1 : 1 ≤ p := hpos
      by_cases h0 : j = 0
      · simp [h0, show 0 ≠ p by omega, show 0 ≠ 2 * p by omega]
      · by_cases h1e : j = p
        · simp [h0, h1e, show p ≠ 2 * p by omega]; omega
        · by_cases h2e : j = 2 * p
          · simp [h0, h1e, h2e]; omega
          · simp [h0, h1e, h2e]
    rw [hxor]
  have hw_can : w = natBits (SanthanamMA1LowerBound.serretPoly e) := by
    have hrev := stripHeadFalseWord_rev_eq_natBits w; rw [hwn] at hrev
    have hhead : w.reverse = true :: (List.replicate k false ++ (true :: (List.replicate k false ++ [true]))) := by
      dsimp only [w]; simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    have hst : stripHeadFalseWord w.reverse = w.reverse := by rw [hhead]; rfl
    rw [hst, List.reverse_reverse] at hrev; exact hrev
  rw [hval, hw_can]; rfl

/-- `valSerretPolyFromU3` is `ValPolyComp`. -/
theorem vp_valSerretPolyFromU3 : ValPolyComp valSerretPolyFromU3 :=
  vp_let vp_snd
    (vp_pair (vp_const valTrue)
      (vp_map2 vp_valAppend vp_fst
        (vp_pair (vp_const valTrue)
          (vp_map2 vp_valAppend vp_fst (vp_const (.cons valTrue .nil))))))

/-- Modular `GF(2^q)` multiplication `gfMul e a b` parameterized by `m = natToVal (serretPoly e)`. -/
def valGFMulM (m a b : Val) : Val := valF2Mod (.cons (valF2Mul (.cons a b)) m)

/-- `valGFMulM` computes `gfMul e a b` given `m = natToVal (serretPoly e)`. -/
theorem valGFMulM_nat (e a b : Nat) :
    valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal a) (natToVal b) =
      natToVal (SanthanamMA1LowerBound.gfMul e a b) := by
  dsimp only [valGFMulM, SanthanamMA1LowerBound.gfMul]
  rw [valF2Mul_nat, valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e)]

/-- `valGFMulM` is `ValPolyComp` on triples `.cons m (.cons a b)`. -/
theorem vp_valGFMulM : ValPolyComp (fun q => valGFMulM (valFst q) (valFst (valSnd q)) (valSnd (valSnd q))) :=
  vp_map2 vp_valF2Mod (vp_map2 vp_valF2Mul vp_p2 vp_t2) vp_fst

/-- Univariate Horner evaluation `evalGFPoly e cs x` parameterized by `m = natToVal (serretPoly e)`. -/
def valEvalGFPolyM (m cs x : Val) : Val :=
  valFoldAux
    (fun a =>
      let c := valFst a; let acc := valFst (valSnd a); let ctx := valSnd (valSnd a)
      let mm := valFst ctx; let xx := valSnd ctx
      valNatXor (.cons (valF2Mod (.cons c mm)) (valGFMulM mm xx acc)))
    (valRev cs) .nil (.cons m x)

/-- `valEvalGFPolyM` computes `SanthanamMA1LowerBound.evalGFPoly e cs x` given `m = natToVal (serretPoly e)`. -/
theorem valEvalGFPolyM_nat (e : Nat) (cs : List Nat) (x : Nat) :
    valEvalGFPolyM (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal cs) (natToVal x) =
      natToVal (SanthanamMA1LowerBound.evalGFPoly e cs x) := by
  have happ : ∀ (step : Val → Val) (xs ys : List Nat) (acc ctx : Val),
      valFoldAux step (listToVal natToVal (xs ++ ys)) acc ctx =
        valFoldAux step (listToVal natToVal ys) (valFoldAux step (listToVal natToVal xs) acc ctx) ctx := by
    intro step xs; induction xs with
    | nil => intro ys acc ctx; rfl
    | cons a as ih => intro ys acc ctx; exact ih ys _ ctx
  dsimp only [valEvalGFPolyM]
  rw [valRev_list]
  induction cs with
  | nil => simp [listToVal, valFoldAux, SanthanamMA1LowerBound.evalGFPoly]
  | cons c cs ih =>
      rw [List.reverse_cons, happ, ih]
      simp only [listToVal, valFoldAux, valFst, valSnd, valGFMulM_nat,
        valF2Mod_nat (SanthanamMA1LowerBound.serretPoly_pos e), valNatXor_nat]
      rfl

/-- `valEvalGFPolyM` is `ValPolyComp` on triples `.cons m (.cons cs x)`. -/
theorem vp_valEvalGFPolyM :
    ValPolyComp (fun q => valEvalGFPolyM (valFst q) (valFst (valSnd q)) (valSnd (valSnd q))) := by
  let step : Val → Val := fun a =>
    let c := valFst a; let acc := valFst (valSnd a); let ctx := valSnd (valSnd a)
    let mm := valFst ctx; let xx := valSnd ctx
    valNatXor (.cons (valF2Mod (.cons c mm)) (valGFMulM mm xx acc))
  have hstep : ValPolyComp step :=
    vp_map2 vp_valNatXor
      (vp_map2 vp_valF2Mod vp_fst (vp_fstOf vp_t2))
      (vp_map3 vp_valGFMulM (vp_fstOf vp_t2) (vp_sndOf vp_t2) vp_p2)
  have hstep_sz : ∀ h ac ct : Val, encSize (step (.cons h (.cons ac ct))) ≤ 4 * encSize ct + 1 := by
    intro h ac ct
    have h1 := valF2Mod_bits_and_len h (valFst ct)
    have h2 := valF2Mod_bits_and_len (valF2Mul (.cons (valSnd ct) ac)) (valFst ct)
    have hx := valNatXor_bits_and_len (valF2Mod (.cons h (valFst ct)))
      (valF2Mod (.cons (valF2Mul (.cons (valSnd ct) ac)) (valFst ct)))
    have hsz := encSize_of_valIsBits hx.1; have hsp := valSpineLen_le_encSize (valFst ct)
    have hfc : encSize (valFst ct) ≤ encSize ct := by
      cases ct with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    change encSize (valNatXor (.cons (valF2Mod (.cons h (valFst ct)))
      (valF2Mod (.cons (valF2Mul (.cons (valSnd ct) ac)) (valFst ct))))) ≤ 4 * encSize ct + 1; omega
  have hbd : ∀ xs acc ctx : Val, valFoldBound step xs acc ctx (5 * encSize (.cons xs (.cons acc ctx))) := by
    intro xs acc ctx
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M → 4 * encSize ctx + 1 ≤ M →
        valFoldBound step ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M hac _; exact hac
      | cons h t _ iht => intro ac M hac hM; exact ⟨hac, iht _ M (Nat.le_trans (hstep_sz h ac ctx) hM) hM⟩
    exact hgen xs acc _ (by simp [encSize]; omega) (by simp [encSize]; omega)
  exact vp_fold hstep ⟨5, 1, by decide, fun xs acc ctx => by simp only [Nat.pow_one]; exact hbd xs acc ctx⟩
    (vp_comp vp_valRev vp_p2) (vp_const .nil) (vp_pair vp_fst vp_t2)

end GF2Arithmetic

end PNP.UniformEPrMANearMaxShamir
