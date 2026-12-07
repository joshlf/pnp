import PNP.KRWBlockCompositionCore
import PNP.UniversalRelationKRWLowerBound
import PNP.SecondOrderBoundedArithWitnessing
import PNP.HeytingFPBinaryBridge
import PNP.ConstructiveKarpLipton

/-!
# Multiplexor Reduction, Explicit Iterated Target in `P`, and `KRW → P ⊄ NC¹`

This module formalizes the universal inner-function (multiplexor) reduction and the
conditional separation `KRWConjecture → P ⊄ NC¹` (Karchmer–Raz–Wigderson 1995,
*Comput. Complex.* 5(3–4):191–204; Edmonds–Impagliazzo–Rudich–Sgall 2001,
*Comput. Complex.* 10(3):210–246):

1. **Universal Multiplexor & `NC¹` Upper Bound:** `muxFn s` evaluates a `(2 ^ s)`-bit
   truth table on an `s`-bit selector (`2 ^ s + s` input bits total). A balanced recursive
   selector tree computes `muxFn s` in depth `≤ 2 * s` and leaf size `≤ 4 ^ s`, placing
   `muxLanguage` inside `InNC1`.
2. **Universal Inner-Function Reduction:** Embedding any inner function `g : Assignment s → Bool`
   as a fixed truth-table prefix reduces both `DeMorganFormula` computation and non-monotone
   Karchmer–Wigderson communication for `blockComp f g` to `blockComp f (muxFn s)` with zero
   depth or leaf-count overhead (`deMorgan_comp_mux_reduction`, `kw_comp_mux_reduction`).
3. **Explicit Iterated Tree-Evaluation Language in `InBM_P`:** `krwIteratedTarget` unpacks
   `(s, k, T, x)` encoded via `pairWord` and evaluates `iterTreeComp (tableToFn s T) k`
   bottom-up in `CorePolyTimeFn` via bounded bit-folds, proving `InBM_P krwIteratedTarget`.
4. **Conditional `P ⊄ NC¹` and Super-Polynomial Formula Size:** Iterating `KRWConjecture`
   on an `s`-bit Shannon-hard function `g` (`s = 2 ^ t`, `k = t`) forces De Morgan depth
   `Ω(t · s) = ω(log N)` against input length `N = O(2 ^ s)`, contradicting `InNC1` and
   yielding super-polynomial De Morgan formula leaf size via Spira balancing.
-/

namespace PNP.MultiplexorAndKRWToPNotInNC1

open PNP.FiniteSearch (Assignment)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1 InBM_P bmPolyTimeFn_singleton_iff_inBM_P core_rev)
open PNP.ConstructiveKarpLipton (Word wordsOfLen mem_wordsOfLen_iff wordAssignment)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord fstWord_pairWord sndWord_pairWord
  fstWord_length_le sndWord_length_le pairWord_length)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit core_consBit_of
  core_tailW core_tailW_of core_fst core_fst_of core_snd core_snd_of core_comp
  core_pair core_append core_ite core_iteBool core_headBit core_isNil_of
  core_unaryLenMul core_loopBits_bounded corePolyTimeFn_iff_bmPolyTimeFn)
open PNP.KRWBlockCompositionCore
open PNP.UniversalRelationKRWLowerBound

private theorem inBM_P_iff_corePolyTimeFn (L : Word → Bool) :
    InBM_P L ↔ CorePolyTimeFn (fun x => [L x]) :=
  (bmPolyTimeFn_singleton_iff_inBM_P L).symm.trans (corePolyTimeFn_iff_bmPolyTimeFn _).symm

private theorem core_toUnary {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length true) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun _ => by simp

private theorem core_headBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> rfl

private theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> rfl

private theorem core_drop {wFn kFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).drop (kFn u).length) := by
  rcases hw with ⟨ww⟩
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded hk ⟨ww⟩ hstep
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hle => by
      refine ⟨Nat.le_trans hle (ww.len_le u), ?_⟩
      dsimp only [step]
      cases acc with
      | nil => exact Nat.zero_le _
      | cons _ tl => simp only [List.tail_cons]; simp only [List.length_cons] at hle; omega)
  have hfold : ∀ (ks w u : Word), ks.foldl (fun a b => step b a u) w = w.drop ks.length := by
    intro ks
    induction ks with
    | nil => intros; rfl
    | cons _ ks ih =>
        intro w u
        rw [List.foldl_cons, ih _ u, List.length_cons]
        cases w with
        | nil => simp [step]
        | cons _ tl => simp [step]
  exact hloop.of_eq fun u => hfold (kFn u) (wFn u) u

private theorem core_take {wFn kFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (wFn u).take (kFn u).length) := by
  rcases hw with ⟨ww⟩
  rcases hk with ⟨wk⟩
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remK := fstWord (fstWord acc)
    let remW := sndWord (fstWord acc)
    let out := sndWord acc
    if remK.isEmpty || remW.isEmpty then acc
    else pairWord (pairWord remK.tail remW.tail) (remW.headD false :: out)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremK := core_fst_of (core_fst_of hacc)
  have hremW := core_snd_of (core_fst_of hacc)
  have hout := core_snd_of hacc
  have hstop : CorePolyTimeFn (fun p => [(fstWord (fstWord (fstWord (sndWord p)))).isEmpty ||
      (sndWord (fstWord (fstWord (sndWord p)))).isEmpty]) :=
    core_orBool (core_isNil_of hremK) (core_isNil_of hremW)
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hstop hacc
      (core_pair (core_pair (core_tailW_of hremK) (core_tailW_of hremW))
        (core_iteBool (core_headBool hremW) (core_consBit_of hout true)
          (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (fstWord (sndWord p))) with
      | nil => rfl
      | cons _ _ =>
          cases sndWord (fstWord (fstWord (sndWord p))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  let D := max ww.deg wk.deg
  let C := 4 * ww.coeff + 5 * wk.coeff + 8
  have hloop := core_loopBits_bounded ⟨wk⟩
    (core_pair (core_pair ⟨wk⟩ ⟨ww⟩) (core_const [])) hstep
    (fun u acc => ∃ remK remW out, acc = pairWord (pairWord remK remW) out ∧
      remK.length ≤ (kFn u).length ∧ remW.length + out.length = (wFn u).length)
    C D
    (fun u => ⟨kFn u, wFn u, [], rfl, Nat.le_refl _, Nat.add_zero _⟩)
    (fun u _ acc ⟨remK, remW, out, heq, hkl, hsum⟩ => by
      subst heq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have hw_le : (wFn u).length ≤ ww.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (ww.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_left _ _)))
      have hk_le : (kFn u).length ≤ wk.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wk.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (Nat.le_max_right _ _)))
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      refine ⟨by
        rw [pairWord_length, pairWord_length]
        dsimp only [C]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        omega, ?_⟩
      cases remK with
      | nil => exact ⟨[], remW, out, by simp [step], hkl, hsum⟩
      | cons _ rks =>
          cases remW with
          | nil => exact ⟨_ :: rks, [], out, by simp [step], hkl, hsum⟩
          | cons b rws =>
              exact ⟨rks, rws, b :: out, by simp [step],
                by simp only [List.length_cons] at hkl; omega,
                by simp only [List.length_cons] at hsum ⊢; omega⟩)
  have hfold : ∀ (ks remK remW out u : Word), remK.length = ks.length →
      sndWord (ks.foldl (fun a b => step b a u) (pairWord (pairWord remK remW) out)) =
        (remW.take ks.length).reverse ++ out := by
    intro ks
    induction ks with
    | nil => intros; simp
    | cons b₀ ks ih =>
        intro remK remW out u hlen
        cases remK with
        | nil => simp at hlen
        | cons c rks =>
            rw [List.foldl_cons]
            cases remW with
            | nil =>
                have hst : step b₀ (pairWord (pairWord (c :: rks) []) out) u =
                    pairWord (pairWord (c :: rks) []) out := by simp [step]
                rw [hst]
                have hconst : ∀ (ls : Word),
                    ls.foldl (fun a b => step b a u) (pairWord (pairWord (c :: rks) []) out) =
                      pairWord (pairWord (c :: rks) []) out := by
                  intro ls; induction ls with
                  | nil => rfl
                  | cons b₁ ls ihs =>
                      rw [List.foldl_cons]
                      have h1 : step b₁ (pairWord (pairWord (c :: rks) []) out) u =
                          pairWord (pairWord (c :: rks) []) out := by simp [step]
                      rw [h1]; exact ihs
                rw [hconst ks]
                simp
            | cons d rws =>
                have hst : step b₀ (pairWord (pairWord (c :: rks) (d :: rws)) out) u =
                    pairWord (pairWord rks rws) (d :: out) := by simp [step]
                rw [hst, ih rks rws (d :: out) u (Nat.succ.inj hlen)]
                simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]
  exact (core_comp core_rev (core_snd_of hloop)).of_eq fun u => by
    have hf := hfold (kFn u) (kFn u) (wFn u) [] u rfl
    rw [hf, List.append_nil, List.reverse_reverse]

private theorem list_drop_replicate_true : ∀ (a b : Nat),
    (List.replicate a true).drop b = List.replicate (a - b) true
  | _, 0 => by simp
  | 0, _ + 1 => by simp
  | _ + 1, _ + 1 => by simp

private theorem core_lenLe {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length ≤ (g u).length)]) :=
  (core_isNil_of (core_drop (core_toUnary hf) (core_toUnary hg))).of_eq fun u => by
    rw [List.length_replicate, list_drop_replicate_true]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.replicate_eq_nil_iff, decide_eq_true_iff]
    omega

private theorem core_lenEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length = (g u).length)]) :=
  (core_andBool (core_lenLe hf hg) (core_lenLe hg hf)).of_eq fun u => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_iff]
    omega

/-! ## Section 1: Universal Multiplexor (`muxFn`), `NC¹` Bound, & `KW` Reduction -/

/-- Step function for big-endian (MSB-first) binary-to-natural accumulation on a `List Bool`. -/
def msbStep (acc : Nat) (b : Bool) : Nat :=
  2 * acc + if b then 1 else 0

/-- Interpret a Boolean list MSB-first as a natural number. -/
def msbFold (bs : List Bool) : Nat :=
  bs.foldl msbStep 0

/-- General `foldl msbStep init bs` splits cleanly into `init * 2 ^ bs.length + msbFold bs`. -/
theorem foldl_msbStep_eq (bs : List Bool) :
    ∀ init : Nat, bs.foldl msbStep init = init * 2 ^ bs.length + msbFold bs := by
  induction bs with
  | nil =>
      intro init
      simp [msbFold]
  | cons b bs ih =>
      intro init
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (msbStep init b)]
      have h0 : msbFold (b :: bs) = (msbStep 0 b) * 2 ^ bs.length + msbFold bs := by
        rw [msbFold, List.foldl_cons, ih (msbStep 0 b)]
      rw [h0]
      dsimp only [msbStep]
      rw [Nat.pow_succ]
      ring

/-- Splitting `msbFold` at a leading bit `b :: bs`. -/
theorem msbFold_cons (b : Bool) (bs : List Bool) :
    msbFold (b :: bs) = (if b then 2 ^ bs.length else 0) + msbFold bs := by
  rw [msbFold, List.foldl_cons, foldl_msbStep_eq]
  dsimp only [msbStep]
  cases b <;> simp

/-- `msbFold bs` is strictly smaller than `2 ^ bs.length`. -/
theorem msbFold_lt_two_pow (bs : List Bool) : msbFold bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      rw [msbFold_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Splitting `msbFold` across concatenation `(xs ++ ys)`. -/
theorem msbFold_append (xs ys : List Bool) :
    msbFold (xs ++ ys) = msbFold xs * 2 ^ ys.length + msbFold ys := by
  rw [msbFold, List.foldl_append, foldl_msbStep_eq]
  rfl

/-- Interpret an `s`-bit assignment `x : Assignment s` MSB-first as a natural number `< 2 ^ s`. -/
def assignMsbNat {s : Nat} (x : Assignment s) : Nat :=
  msbFold (List.ofFn x)

/-- `assignMsbNat x` is strictly below `2 ^ s`. -/
theorem assignMsbNat_lt {s : Nat} (x : Assignment s) : assignMsbNat x < 2 ^ s := by
  have hlen : (List.ofFn x).length = s := List.length_ofFn
  have hlt := msbFold_lt_two_pow (List.ofFn x)
  rwa [hlen] at hlt

/-- Splitting `assignMsbNat` at the most significant bit `x 0` for `s + 1` variables. -/
theorem assignMsbNat_succ {s : Nat} (x : Assignment (s + 1)) :
    assignMsbNat x =
      (if x 0 then 2 ^ s else 0) + assignMsbNat (fun i : Fin s => x i.succ) := by
  dsimp only [assignMsbNat]
  rw [List.ofFn_succ, msbFold_cons, List.length_ofFn]

/-- Reconstruct an `s`-bit assignment MSB-first from a natural number `m` (`< 2 ^ s`). -/
def natToMsbAssign : (s : Nat) → Nat → Assignment s
  | 0, _ => fun i => Fin.elim0 i
  | s + 1, m =>
      fun i => Fin.cases (decide (m / 2 ^ s % 2 = 1)) (fun j => natToMsbAssign s (m % 2 ^ s) j) i

/-- Round-trip: `assignMsbNat (natToMsbAssign s m) = m` for every `m < 2 ^ s`. -/
theorem assignMsbNat_natToMsbAssign :
    ∀ (s m : Nat), m < 2 ^ s → assignMsbNat (natToMsbAssign s m) = m
  | 0, m, hm => by
      have hm0 : m = 0 := by simpa using hm
      subst hm0
      rfl
  | s + 1, m, hm => by
      rw [assignMsbNat_succ]
      have hsub :
          (fun i : Fin s => natToMsbAssign (s + 1) m i.succ) = natToMsbAssign s (m % 2 ^ s) := by
        funext i
        rfl
      rw [hsub]
      have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have ih := assignMsbNat_natToMsbAssign s (m % 2 ^ s) (Nat.mod_lt m hpow)
      rw [ih]
      have h0 : natToMsbAssign (s + 1) m 0 = decide (m / 2 ^ s % 2 = 1) := rfl
      rw [h0]
      have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
      have hdiv_lt : m / 2 ^ s < 2 := by
        rw [Nat.div_lt_iff_lt_mul hpow]
        omega
      have hdm := Nat.div_add_mod m (2 ^ s)
      cases hq : m / 2 ^ s with
      | zero =>
          simp [hq] at hdm ⊢
          omega
      | succ k =>
          have hk0 : k = 0 := by
            have : k + 1 < 2 := by rw [← hq]; exact hdiv_lt
            omega
          subst hk0
          simp [hq] at hdm ⊢
          omega

/-- Inverse round-trip: `natToMsbAssign s (assignMsbNat x) = x` for every `x : Assignment s`. -/
theorem natToMsbAssign_assignMsbNat :
    ∀ {s : Nat} (x : Assignment s), natToMsbAssign s (assignMsbNat x) = x
  | 0, x => by
      funext i
      exact Fin.elim0 i
  | s + 1, x => by
      funext i
      let tail : Assignment s := fun j => x j.succ
      have hval : assignMsbNat x = (if x 0 then 2 ^ s else 0) + assignMsbNat tail :=
        assignMsbNat_succ x
      have htail_lt : assignMsbNat tail < 2 ^ s := assignMsbNat_lt tail
      have hpow : 0 < 2 ^ s := Nat.pow_pos (by decide)
      have hdiv : assignMsbNat x / 2 ^ s = if x 0 then 1 else 0 := by
        rw [hval]
        cases hx0 : x 0 with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact Nat.div_eq_of_lt htail_lt
        | true =>
            simp only [↓reduceIte]
            rw [Nat.add_comm, Nat.add_div_right _ hpow, Nat.div_eq_of_lt htail_lt]
      have hmod : assignMsbNat x % 2 ^ s = assignMsbNat tail := by
        rw [hval]
        cases hx0 : x 0 with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            exact Nat.mod_eq_of_lt htail_lt
        | true =>
            simp only [↓reduceIte]
            rw [Nat.add_mod_left]
            exact Nat.mod_eq_of_lt htail_lt
      refine Fin.cases ?_ (fun j => ?_) i
      · change decide (assignMsbNat x / 2 ^ s % 2 = 1) = x 0
        rw [hdiv]
        cases x 0 <;> decide
      · change natToMsbAssign s (assignMsbNat x % 2 ^ s) j = x j.succ
        rw [hmod]
        exact congrFun (natToMsbAssign_assignMsbNat tail) j

/-- Data-bit coordinate in `Assignment (2 ^ s + s)` corresponding to table entry `k : Fin (2 ^ s)`. -/
def muxDataCoord (s : Nat) (k : Fin (2 ^ s)) : Fin (2 ^ s + s) :=
  ⟨k.1, by omega⟩

/-- Selector-bit coordinate in `Assignment (2 ^ s + s)` corresponding to address bit `i : Fin s`. -/
def muxSelCoord (s : Nat) (i : Fin s) : Fin (2 ^ s + s) :=
  ⟨2 ^ s + i.1, by omega⟩

/-- The `(2 ^ s)`-way universal Boolean multiplexor `muxFn s : Assignment (2 ^ s + s) → Bool`:
takes a `(2 ^ s)`-bit truth table followed by an `s`-bit address `x`, returning the `x`-th entry. -/
def muxFn (s : Nat) (z : Assignment (2 ^ s + s)) : Bool :=
  let sel : Assignment s := fun i => z (muxSelCoord s i)
  z ⟨assignMsbNat sel, by have h := assignMsbNat_lt sel; omega⟩

/-- Recursive balanced selector tree computing `muxFn s` over any remaining suffix of `r ≤ s`
address bits starting at truth-table offset `off` with `off + 2 ^ r ≤ 2 ^ s`. -/
def muxFormulaAux (s : Nat) : (r : Nat) → (hr : r ≤ s) → (off : Nat) →
    (hoff : off + 2 ^ r ≤ 2 ^ s) → DeMorganFormula (2 ^ s + s)
  | 0, _, off, hoff => .atom ⟨off, by omega⟩ true
  | r + 1, hr, off, hoff =>
      let v : Fin (2 ^ s + s) := muxSelCoord s ⟨s - (r + 1), by omega⟩
      have hoff0 : off + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ r ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hoff1 : (off + 2 ^ r) + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        omega
      let lo := muxFormulaAux s r (by omega) off hoff0
      let hi := muxFormulaAux s r (by omega) (off + 2 ^ r) hoff1
      (DeMorganFormula.and (.atom v true) hi).or (.and (.atom v false) lo)

/-- Canonical De Morgan formula computing the universal multiplexor `muxFn s`. -/
def muxFormula (s : Nat) : DeMorganFormula (2 ^ s + s) :=
  muxFormulaAux s s le_rfl 0 (by simp)

/-- Depth bound: `(muxFormulaAux s r hr off hoff).depth ≤ 2 * r`. -/
theorem muxFormulaAux_depth_le (s : Nat) :
    ∀ (r : Nat) (hr : r ≤ s) (off : Nat) (hoff : off + 2 ^ r ≤ 2 ^ s),
      (muxFormulaAux s r hr off hoff).depth ≤ 2 * r
  | 0, _, _, _ => le_rfl
  | r + 1, hr, off, hoff => by
      dsimp only [muxFormulaAux, DeMorganFormula.depth]
      have hoff0 : off + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ r ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hoff1 : (off + 2 ^ r) + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        omega
      have hlo := muxFormulaAux_depth_le s r (by omega) off hoff0
      have hhi := muxFormulaAux_depth_le s r (by omega) (off + 2 ^ r) hoff1
      omega

/-- `muxFormula s` has De Morgan formula depth at most `2 * s`. -/
theorem muxFormula_depth_le (s : Nat) : (muxFormula s).depth ≤ 2 * s :=
  muxFormulaAux_depth_le s s le_rfl 0 (by simp)

/-- Leaf-size bound: `(muxFormulaAux s r hr off hoff).leafSize ≤ 4 ^ r`. -/
theorem muxFormulaAux_leafSize_le (s : Nat) :
    ∀ (r : Nat) (hr : r ≤ s) (off : Nat) (hoff : off + 2 ^ r ≤ 2 ^ s),
      (muxFormulaAux s r hr off hoff).leafSize ≤ 4 ^ r
  | 0, _, _, _ => by simp [muxFormulaAux, DeMorganFormula.leafSize]
  | r + 1, hr, off, hoff => by
      dsimp only [muxFormulaAux, DeMorganFormula.leafSize]
      have hoff0 : off + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ r ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hoff1 : (off + 2 ^ r) + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        omega
      have hlo := muxFormulaAux_leafSize_le s r (by omega) off hoff0
      have hhi := muxFormulaAux_leafSize_le s r (by omega) (off + 2 ^ r) hoff1
      have hpow : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      have h4pos : 1 ≤ 4 ^ r := Nat.pow_pos (by decide)
      omega

/-- `muxFormula s` has De Morgan leaf size at most `4 ^ s`. -/
theorem muxFormula_leafSize_le (s : Nat) : (muxFormula s).leafSize ≤ 4 ^ s :=
  muxFormulaAux_leafSize_le s s le_rfl 0 (by simp)

/-- Correctness invariant for `muxFormulaAux`: starting at offset `off`, evaluating on `z` reads
entry `off + assignMsbNat (selSuffix)` of `z`. -/
theorem muxFormulaAux_eval (s : Nat) :
    ∀ (r : Nat) (hr : r ≤ s) (off : Nat) (hoff : off + 2 ^ r ≤ 2 ^ s)
      (z : Assignment (2 ^ s + s)),
      (muxFormulaAux s r hr off hoff).eval z =
        z ⟨off + assignMsbNat (fun j : Fin r => z (muxSelCoord s ⟨s - r + j.1, by omega⟩)), by
          have hlt := assignMsbNat_lt
            (fun j : Fin r => z (muxSelCoord s ⟨s - r + j.1, by omega⟩))
          omega⟩
  | 0, _, off, hoff, z => by
      simp only [muxFormulaAux, DeMorganFormula.eval, beq_true]
      rfl
  | r + 1, hr, off, hoff, z => by
      dsimp only [muxFormulaAux, DeMorganFormula.eval]
      have hoff0 : off + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ r ≤ 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
        omega
      have hoff1 : (off + 2 ^ r) + 2 ^ r ≤ 2 ^ s := by
        have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
        omega
      let selSub : Assignment (r + 1) :=
        fun j => z (muxSelCoord s ⟨s - (r + 1) + j.1, by omega⟩)
      have hsub : assignMsbNat selSub =
          (if selSub 0 then 2 ^ r else 0) + assignMsbNat (fun j : Fin r => selSub j.succ) :=
        assignMsbNat_succ selSub
      have htail : (fun j : Fin r => selSub j.succ) =
          (fun j : Fin r => z (muxSelCoord s ⟨s - r + j.1, by omega⟩)) := by
        funext j
        dsimp only [selSub, muxSelCoord]
        congr 1
        apply Fin.ext
        dsimp only [Fin.succ, Fin.val_mk]
        omega
      have hsel0 : selSub 0 = z (muxSelCoord s ⟨s - (r + 1), by omega⟩) := by
        dsimp only [selSub, muxSelCoord]
        congr 2
      have hih0 := muxFormulaAux_eval s r (by omega) off hoff0 z
      have hih1 := muxFormulaAux_eval s r (by omega) (off + 2 ^ r) hoff1 z
      rw [hih0, hih1]
      have hboolF : ∀ a b : Bool, (false == true && a || false == false && b) = b :=
        fun _ b => by cases b <;> rfl
      have hboolT : ∀ a b : Bool, (true == true && a || true == false && b) = a :=
        fun a b => by cases a <;> cases b <;> rfl
      cases hbit : z (muxSelCoord s ⟨s - (r + 1), by omega⟩)
      · rw [hboolF]
        congr 1
        apply Fin.ext
        dsimp only [Fin.val_mk]
        rw [hsub, htail, hsel0, hbit]
        simp
      · rw [hboolT]
        congr 1
        apply Fin.ext
        dsimp only [Fin.val_mk]
        rw [hsub, htail, hsel0, hbit]
        simp [Nat.add_assoc]

/-- `muxFormula s` computes `muxFn s` on every `(2 ^ s + s)`-bit assignment. -/
theorem muxFormula_eval (s : Nat) (z : Assignment (2 ^ s + s)) :
    (muxFormula s).eval z = muxFn s z := by
  dsimp only [muxFormula]
  rw [muxFormulaAux_eval s s le_rfl 0 (by simp) z]
  dsimp only [muxFn]
  have hzero : ∀ j : Fin s, (⟨s - s + j.1, by omega⟩ : Fin s) = j := fun j =>
    Fin.ext (by simp)
  have heq : (fun j : Fin s => z (muxSelCoord s ⟨s - s + j.1, by omega⟩)) =
      (fun j : Fin s => z (muxSelCoord s j)) := by
    funext j
    rw [hzero j]
  simp only [Nat.zero_add, heq]

/-- De Morgan depth upper bound on the universal multiplexor: `D(muxFn s) ≤ 2 * s`. -/
theorem muxFn_depth_le (s : Nat) : minDeMorganDepth (muxFn s) ≤ 2 * s :=
  Nat.le_trans (minDeMorganDepth_le_depth (muxFn s) (muxFormula_eval s)) (muxFormula_depth_le s)

/-- De Morgan leaf-size upper bound on the universal multiplexor: `L(muxFn s) ≤ 4 ^ s`. -/
theorem muxFn_leafSize_le (s : Nat) : minDeMorganLeafSize (muxFn s) ≤ 4 ^ s :=
  Nat.le_trans (minDeMorganLeafSize_le_leafSize (muxFn s) (muxFormula_eval s))
    (muxFormula_leafSize_le s)

/-- Find the unique exponent `s ≤ n` satisfying `2 ^ s + s = n`, if it exists. -/
def findMuxDim (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? fun s => decide (2 ^ s + s = n)

/-- Soundness of `findMuxDim`: if `findMuxDim n = some s`, then `2 ^ s + s = n`. -/
theorem findMuxDim_sound {n s : Nat} (h : findMuxDim n = some s) : 2 ^ s + s = n := by
  dsimp only [findMuxDim] at h
  have hspec := List.find?_some h
  simpa using hspec

/-- Completeness of `findMuxDim`: if `2 ^ s + s = n`, then `findMuxDim n = some s`. -/
theorem findMuxDim_eq_some (s : Nat) : findMuxDim (2 ^ s + s) = some s := by
  dsimp only [findMuxDim]
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have hmem : s ∈ List.range (2 ^ s + s + 1) := List.mem_range.mpr (by omega)
  rcases hfind : (List.range (2 ^ s + s + 1)).find? (fun k => decide (2 ^ k + k = 2 ^ s + s)) with
    _ | s'
  · have hf := List.find?_eq_none.mp hfind s hmem
    simp at hf
  · have hsat : 2 ^ s' + s' = 2 ^ s + s := by simpa using List.find?_some hfind
    have hinj : s' = s := by
      rcases Nat.lt_trichotomy s' s with hlt | heq | hgt
      · have hlt2 : 2 ^ s' < 2 ^ s := Nat.pow_lt_pow_right (by decide) hlt
        omega
      · exact heq
      · have hlt2 : 2 ^ s < 2 ^ s' := Nat.pow_lt_pow_right (by decide) hgt
        omega
    rw [hinj]

/-- Language of the universal multiplexor across all input lengths: accepts `w` iff
`w.length = 2 ^ s + s` and `muxFn s (wordAssignment w) = true`. -/
def muxLanguage (w : Word) : Bool :=
  match findMuxDim w.length with
  | none => false
  | some s => muxFn s (wordAssignment w)

/-- Embed an `m`-variable formula into `n` variables by sending out-of-range indices to `false`. -/
def embedVar (n m : Nat) (i : Fin m) : DeMorganFormula n :=
  if h : i.1 < n then .atom ⟨i.1, h⟩ true else .const false

/-- Explicit formula family computing `muxLanguage` at every word length `n`. -/
def muxLanguageFormula (n : Nat) : DeMorganFormula n :=
  match findMuxDim n with
  | none => .const false
  | some s => (muxFormula s).substVars (embedVar n (2 ^ s + s))

/-- Every `muxLanguageFormula n` has leaf size bounded by `(n + 2) ^ 2`. -/
theorem muxLanguageFormula_leafSize_le (n : Nat) :
    (muxLanguageFormula n).leafSize ≤ 1 * (n + 2) ^ 2 := by
  dsimp only [muxLanguageFormula]
  cases h : findMuxDim n with
  | none =>
      simp only [DeMorganFormula.leafSize, Nat.one_mul]
      have hpos : 1 ≤ n + 2 := by omega
      exact Nat.one_le_pow 2 (n + 2) hpos
  | some s =>
      have heq := findMuxDim_sound h
      have hsub := DeMorganFormula.leafSize_substVars_le
        (embedVar n (2 ^ s + s)) 1 le_rfl
        (fun i => by dsimp only [embedVar]; split_ifs <;> rfl) (muxFormula s)
      have hleaf : (muxFormula s).leafSize ≤ 4 ^ s := muxFormula_leafSize_le s
      have h42 : 4 ^ s = (2 ^ s) ^ 2 := by
        rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm 2 s, Nat.pow_mul]
      have hn : 2 ^ s ≤ n + 2 := by omega
      have hsq : (2 ^ s) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hn 2
      dsimp only
      calc
        ((muxFormula s).substVars (embedVar n (2 ^ s + s))).leafSize
            ≤ (muxFormula s).leafSize * 1 := hsub
        _ = (muxFormula s).leafSize := Nat.mul_one _
        _ ≤ 4 ^ s := hleaf
        _ = (2 ^ s) ^ 2 := h42
        _ ≤ (n + 2) ^ 2 := hsq
        _ = 1 * (n + 2) ^ 2 := (Nat.one_mul _).symm

/-- Every `muxLanguageFormula n` evaluates `muxLanguage` on all words of length `n`. -/
theorem muxLanguageFormula_eval (n : Nat) (x : Word) (hx : x.length = n) :
    (muxLanguageFormula n).eval (wordAssignment x) = muxLanguage x := by
  dsimp only [muxLanguageFormula, muxLanguage]
  rw [hx]
  cases h : findMuxDim n with
  | none => rfl
  | some s =>
      have heq := findMuxDim_sound h
      rw [DeMorganFormula.eval_substVars]
      have heqZ : (fun i : Fin (2 ^ s + s) =>
          (embedVar n (2 ^ s + s) i).eval (wordAssignment x)) =
          wordAssignment (m := 2 ^ s + s) x := by
        funext i
        have hi : i.1 < n := by omega
        dsimp only [embedVar]
        split_ifs
        simp only [DeMorganFormula.eval, beq_true]
      rw [heqZ, muxFormula_eval]

/-- The universal multiplexor family `muxLanguage` lies in `InNC1` (via Spira balancing). -/
theorem muxLanguage_inNC1 : InNC1 muxLanguage :=
  polyLeafSizeFn_implies_inNC1 muxLanguageFormula muxLanguageFormula_leafSize_le muxLanguageFormula_eval

/-- Pack a fixed inner truth table `g : Assignment s → Bool` together with an `s`-bit block `u`
into a `(2 ^ s + s)`-bit input to `muxFn s`. -/
def packMuxBlock {s : Nat} (g : Assignment s → Bool) (u : Assignment s) : Assignment (2 ^ s + s) :=
  fun pos =>
    if h : pos.1 < 2 ^ s then
      g (natToMsbAssign s pos.1)
    else
      u ⟨pos.1 - 2 ^ s, by omega⟩

/-- Evaluating `muxFn s` on `packMuxBlock g u` recovers `g u` identically. -/
@[simp] theorem muxFn_packMuxBlock {s : Nat} (g : Assignment s → Bool) (u : Assignment s) :
    muxFn s (packMuxBlock g u) = g u := by
  dsimp only [muxFn]
  have hsel : (fun i : Fin s => packMuxBlock g u (muxSelCoord s i)) = u := by
    funext i
    dsimp only [packMuxBlock, muxSelCoord]
    split_ifs with hlt
    · exfalso; omega
    · congr 1
      exact Fin.ext (by simp)
  have hlt : assignMsbNat u < 2 ^ s := assignMsbNat_lt u
  have hlt2 : assignMsbNat u < 2 ^ s + s := by omega
  have hcongr : packMuxBlock g u ⟨assignMsbNat (fun i : Fin s => packMuxBlock g u (muxSelCoord s i)),
      by have h := assignMsbNat_lt (fun i : Fin s => packMuxBlock g u (muxSelCoord s i)); omega⟩ =
      packMuxBlock g u ⟨assignMsbNat u, hlt2⟩ := by
    congr 1
    apply Fin.ext
    dsimp only [Fin.val_mk]
    rw [hsel]
  rw [hcongr]
  dsimp only [packMuxBlock]
  split_ifs
  exact congrArg g (natToMsbAssign_assignMsbNat u)

/-- Lift `packMuxBlock g` across all `m` outer blocks of `x : Assignment (m * s)`. -/
def packMuxInput {m s : Nat} (g : Assignment s → Bool) (x : Assignment (m * s)) :
    Assignment (m * (2 ^ s + s)) :=
  blockJoin (by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega)
    (fun i : Fin m => packMuxBlock g (blockSlice x i))

/-- `blockComp f (muxFn s)` evaluated on `packMuxInput g x` equals `blockComp f g x`. -/
@[simp] theorem blockComp_muxFn_packMuxInput {m s : Nat}
    (f : Assignment m → Bool) (g : Assignment s → Bool) (x : Assignment (m * s)) :
    blockComp f (muxFn s) (packMuxInput g x) = blockComp f g x := by
  dsimp only [blockComp]
  congr 1
  funext i
  dsimp only [packMuxInput, blockSlice]
  have hpos : 0 < 2 ^ s + s := by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
  have hsub : (fun j : Fin (2 ^ s + s) =>
      blockJoin hpos (fun i' => packMuxBlock g (blockSlice x i')) (blockCoord i j)) =
      packMuxBlock g (blockSlice x i) := by
    funext j
    dsimp only [blockJoin]
    have hbi : blockIdx hpos (blockCoord i j) = i := by
      apply Fin.ext
      dsimp only [blockIdx, blockCoord]
      rw [Nat.mul_comm i.1 (2 ^ s + s), Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hbo : blockOff hpos (blockCoord i j) = j := by
      apply Fin.ext
      dsimp only [blockOff, blockCoord]
      rw [Nat.mul_comm i.1 (2 ^ s + s), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    rw [hbi, hbo]
  change muxFn s (fun j : Fin (2 ^ s + s) =>
      blockJoin hpos (fun i' => packMuxBlock g (blockSlice x i')) (blockCoord i j)) =
    g (blockSlice x i)
  rw [hsub, muxFn_packMuxBlock]

/-- Universal inner-function reduction for De Morgan formulas: substituting the truth table of `g`
specializes any formula for `blockComp f (muxFn s)` to `blockComp f g` without increasing depth or
leaf size. -/
theorem deMorgan_comp_mux_reduction {m s : Nat}
    (f : Assignment m → Bool) (g : Assignment s → Bool) :
    minDeMorganDepth (blockComp f g) ≤ minDeMorganDepth (blockComp f (muxFn s)) ∧
    minDeMorganLeafSize (blockComp f g) ≤ minDeMorganLeafSize (blockComp f (muxFn s)) := by
  have hposM : 0 < 2 ^ s + s := by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
  let subst : Fin (m * (2 ^ s + s)) → DeMorganFormula (m * s) := fun e =>
    let off := blockOff hposM e
    if h : off.1 < 2 ^ s then
      .const (g (natToMsbAssign s off.1))
    else
      if hs : 0 < s then
        .atom (blockCoord (blockIdx hposM e) ⟨off.1 - 2 ^ s, by omega⟩) true
      else
        .const false
  have hevalSubst : ∀ (φ : DeMorganFormula (m * (2 ^ s + s))) (x : Assignment (m * s)),
      (φ.substVars subst).eval x = φ.eval (packMuxInput g x) := by
    intro φ x
    rw [DeMorganFormula.eval_substVars]
    congr 1
    funext e
    dsimp only [subst, packMuxInput, blockJoin, packMuxBlock]
    split_ifs with hoff hs
    · rfl
    · simp only [DeMorganFormula.eval, beq_true]
      rfl
    · omega
  constructor
  · obtain ⟨φ, hφd, hφev⟩ := minDeMorganDepth_achievable (blockComp f (muxFn s))
    have hev : ∀ x, (φ.substVars subst).eval x = blockComp f g x := fun x => by
      rw [hevalSubst, hφev, blockComp_muxFn_packMuxInput]
    exact Nat.le_trans (minDeMorganDepth_le_depth (blockComp f g) hev)
      (Nat.le_trans (φ.depth_substVars_le subst 0 (fun _ => by
        dsimp only [subst]; split_ifs <;> rfl)) (by omega))
  · obtain ⟨φ, hφs, hφev⟩ := minDeMorganLeafSize_achievable (blockComp f (muxFn s))
    have hev : ∀ x, (φ.substVars subst).eval x = blockComp f g x := fun x => by
      rw [hevalSubst, hφev, blockComp_muxFn_packMuxInput]
    exact Nat.le_trans (minDeMorganLeafSize_le_leafSize (blockComp f g) hev)
      (Nat.le_trans (φ.leafSize_substVars_le subst 1 le_rfl (fun _ => by
        dsimp only [subst]; split_ifs <;> rfl)) (by omega))

/-- Direct Karchmer–Wigderson protocol specialization (`KW(f ⋄ g) ≤ KW(f ⋄ MUX)`): any protocol
solving `kwRel (blockComp f (muxFn s))` restricts via `packMuxInput g` and output projection to a
protocol solving `kwRel (blockComp f g)` with `≤ depth` and `≤ leafCount`. -/
theorem kw_comp_mux_reduction {m s : Nat} (hm : 0 < m) (hs : 0 < s)
    (f : Assignment m → Bool) (g : Assignment s → Bool)
    (π : CommProtocol (Assignment (m * (2 ^ s + s))) (Assignment (m * (2 ^ s + s)))
      (Fin (m * (2 ^ s + s))))
    (hsol : SolvesKW π (blockComp f (muxFn s))) :
    ∃ π' : CommProtocol (Assignment (m * s)) (Assignment (m * s)) (Fin (m * s)),
      π'.depth ≤ π.depth ∧ π'.leafCount ≤ π.leafCount ∧ SolvesKW π' (blockComp f g) := by
  have hposM : 0 < 2 ^ s + s := by have : 0 < 2 ^ s := Nat.pow_pos (by decide); omega
  let outMap : Fin (m * (2 ^ s + s)) → Fin (m * s) := fun e =>
    let off := blockOff hposM e
    if h : off.1 < 2 ^ s then
      ⟨0, Nat.mul_pos hm hs⟩
    else
      blockCoord (blockIdx hposM e) ⟨off.1 - 2 ^ s, by omega⟩
  let π' := (π.pullback (packMuxInput g) (packMuxInput g)).mapOut outMap
  refine ⟨π', ?_, ?_, ?_⟩
  · simp only [π', CommProtocol.depth_mapOut, CommProtocol.depth_pullback, le_rfl]
  · simp only [π', CommProtocol.leafCount_mapOut, CommProtocol.leafCount_pullback, le_rfl]
  · intro x y hx hy
    have hx' : blockComp f (muxFn s) (packMuxInput g x) = true := by
      simpa [blockComp_muxFn_packMuxInput] using hx
    have hy' : (!blockComp f (muxFn s) (packMuxInput g y)) = true := by
      simp [blockComp_muxFn_packMuxInput, hy]
    have hdiff := hsol (packMuxInput g x) (packMuxInput g y) hx' hy'
    set e := π.run (packMuxInput g x) (packMuxInput g y)
    have hrun : π'.run x y = outMap e := by
      simp [π', CommProtocol.run_mapOut, CommProtocol.run_pullback, e]
    rw [hrun]
    dsimp only [outMap]
    split_ifs with hlt
    · exfalso
      apply hdiff
      dsimp only [packMuxInput, blockJoin, packMuxBlock]
      simp only [hlt, ↓reduceDIte]
    · dsimp only [packMuxInput, blockJoin, packMuxBlock] at hdiff
      simp only [hlt, ↓reduceDIte] at hdiff
      simpa [blockSlice] using hdiff

/-- Every finite family `G : Fin r → Assignment s → Bool` simultaneously embeds into `muxFn s`
under composition with any outer function `f : Assignment m → Bool`. -/
theorem kw_family_mux_reduction {r m s : Nat} (f : Assignment m → Bool)
    (G : Fin r → Assignment s → Bool) (j : Fin r) :
    minDeMorganDepth (blockComp f (G j)) ≤ minDeMorganDepth (blockComp f (muxFn s)) :=
  (deMorgan_comp_mux_reduction f (G j)).1

/-! ## Section 2: Explicit Poly-Time Iterated Tree-Evaluation Language in `InBM_P` -/

/-- Exact length formula for `pairWord a b = unary a.length ++ a ++ b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, SATCertificate.unary_length]
  omega

/-- Local `lookup_eq_headD_drop` helper relating `OracleCircuit.lookup w i` to `(w.drop i).headD false`. -/
theorem word_lookup_eq_headD_drop (w : Word) :
    ∀ i : Nat, OracleCircuit.lookup w i = (w.drop i).headD false
  | 0 => by cases w <;> rfl
  | i + 1 => by
      cases w with
      | nil => rfl
      | cons b bs => exact word_lookup_eq_headD_drop bs i

/-- Recursive MSB-first truth table of an `s`-bit function `g : Assignment s → Bool`. -/
def truthTableWord : {s : Nat} → (Assignment s → Bool) → Word
  | 0, g => [g (fun i => Fin.elim0 i)]
  | s + 1, g =>
      truthTableWord (fun x : Assignment s => g (Fin.cases false x)) ++
      truthTableWord (fun x : Assignment s => g (Fin.cases true x))

/-- Length of `truthTableWord g` is `2 ^ s`. -/
@[simp] theorem truthTableWord_length :
    ∀ {s : Nat} (g : Assignment s → Bool), (truthTableWord g).length = 2 ^ s
  | 0, _ => rfl
  | s + 1, g => by
      simp only [truthTableWord, List.length_append, truthTableWord_length, Nat.pow_succ]
      omega

/-- Canonical `pairWord`-packed input `(s, k, T, x)` for the iterated tree-evaluation language. -/
def encodeKRWInput (s k : Nat) (T x : Word) : Word :=
  pairWord (List.replicate s true) (pairWord (List.replicate k true) (pairWord T x))

/-- Fixed prefix of `encodeKRWInput s k T x` preceding the leaf word `x`. -/
def encodeKRWPrefix (s k : Nat) (T : Word) : Word :=
  SATCertificate.unary s ++ List.replicate s true ++
    SATCertificate.unary k ++ List.replicate k true ++
    SATCertificate.unary T.length ++ T

/-- `encodeKRWInput s k T x` splits cleanly as `encodeKRWPrefix s k T ++ x`. -/
theorem encodeKRWInput_eq_prefix_append (s k : Nat) (T x : Word) :
    encodeKRWInput s k T x = encodeKRWPrefix s k T ++ x := by
  simp [encodeKRWInput, encodeKRWPrefix, pairWord, List.append_assoc]

/-- Exact bit-length of `encodeKRWInput s k T x`. -/
theorem encodeKRWInput_length (s k : Nat) (T x : Word) :
    (encodeKRWInput s k T x).length = 2 * s + 2 * k + 2 * T.length + x.length + 3 := by
  simp only [encodeKRWInput, pairWord_length, List.length_replicate]
  omega

/-- Extract `sU` (whose length encodes `s`) from `u`. -/
def krwSU (u : Word) : Word := fstWord u

/-- Extract `kU` (whose length encodes `k`) from `u`. -/
def krwKU (u : Word) : Word := fstWord (sndWord u)

/-- Extract the truth-table word `T` from `u`. -/
def krwTW (u : Word) : Word := fstWord (sndWord (sndWord u))

/-- Extract the leaf assignment word `x` from `u`. -/
def krwXW (u : Word) : Word := sndWord (sndWord (sndWord u))

/-- `krwSU` lies in `CorePolyTimeFn`. -/
theorem core_krwSU : CorePolyTimeFn krwSU := core_fst

/-- `krwKU` lies in `CorePolyTimeFn`. -/
theorem core_krwKU : CorePolyTimeFn krwKU := core_fst_of core_snd

/-- `krwTW` lies in `CorePolyTimeFn`. -/
theorem core_krwTW : CorePolyTimeFn krwTW := core_fst_of (core_snd_of core_snd)

/-- `krwXW` lies in `CorePolyTimeFn`. -/
theorem core_krwXW : CorePolyTimeFn krwXW := core_snd_of (core_snd_of core_snd)

/-- On `encodeKRWInput s k T x`, all four extractors recover their components identically. -/
@[simp] theorem krw_extract_encode (s k : Nat) (T x : Word) :
    krwSU (encodeKRWInput s k T x) = List.replicate s true ∧
    krwKU (encodeKRWInput s k T x) = List.replicate k true ∧
    krwTW (encodeKRWInput s k T x) = T ∧
    krwXW (encodeKRWInput s k T x) = x := by
  simp [encodeKRWInput, krwSU, krwKU, krwTW, krwXW]

/-- Bounded parity-toggle step computing half the length of `xs`. -/
def halfLenStep (_ : Bool) (acc xs : Word) : Word :=
  if decide (acc.length ≤ xs.length + 1) = true then
    if List.headD acc false = true then false :: true :: acc.tail
    else true :: acc.tail
  else acc

/-- Produce a unary list of length `xs.length / 2` in `CorePolyTimeFn`. -/
def halfLen (xs : Word) : Word :=
  (xs.foldl (fun a b => halfLenStep b a xs) [false]).tail

/-- Exact invariant for `halfLenStep` over `k ≤ xs.length` iterations. -/
theorem foldl_halfLenStep_eq (xs : Word) :
    ∀ (ys : Word) (n : Nat), n + ys.length ≤ xs.length →
      (ys.foldl (fun a b => halfLenStep b a xs)
        ((decide (n % 2 = 1)) :: List.replicate (n / 2) true)) =
        (decide ((n + ys.length) % 2 = 1)) :: List.replicate ((n + ys.length) / 2) true := by
  intro ys
  induction ys with
  | nil =>
      intro n _
      simp
  | cons b ys ih =>
      intro n hn
      simp only [List.foldl_cons, halfLenStep]
      have hlen : ((decide (n % 2 = 1)) :: List.replicate (n / 2) true).length ≤ xs.length + 1 := by
        simp only [List.length_cons, List.length_replicate]
        simp only [List.length_cons] at hn
        omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hlen))]
      simp only [List.headD_cons, List.tail_cons]
      have hadd : n + (b :: ys).length = (n + 1) + ys.length := by
        simp only [List.length_cons]
        omega
      have hn' : (n + 1) + ys.length ≤ xs.length := by
        simp only [List.length_cons] at hn
        omega
      rw [hadd]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · have h1m : (n + 1) % 2 = 1 := by omega
        have hdiv : (n + 1) / 2 = n / 2 := by omega
        have hc : decide (n % 2 = 1) = false := by simp [h0]
        rw [hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (n + 1) hn'
        rw [h1m, hdiv] at hrec
        exact hrec
      · have h0m : (n + 1) % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
        have hc : decide (n % 2 = 1) = true := by simp [h1]
        rw [hc]
        simp only [↓reduceIte]
        have hrep : true :: List.replicate (n / 2) true = List.replicate ((n + 1) / 2) true := by
          rw [hdiv, List.replicate_succ]
        rw [hrep]
        have hrec := ih (n + 1) hn'
        rw [h0m] at hrec
        exact hrec

/-- `(halfLen xs).length = xs.length / 2` for every word `xs`. -/
@[simp] theorem halfLen_length (xs : Word) : (halfLen xs).length = xs.length / 2 := by
  dsimp only [halfLen]
  have h := foldl_halfLenStep_eq xs xs 0 (by simp)
  simpa using congrArg (fun l => l.tail.length) h

/-- `halfLen` lies in `CorePolyTimeFn`. -/
theorem core_halfLen : CorePolyTimeFn halfLen := by
  have hstep : CorePolyTimeFn fun p =>
      halfLenStep (List.headD (fstWord p) false) (fstWord (sndWord p)) (sndWord (sndWord p)) := by
    have hacc : CorePolyTimeFn fun p => fstWord (sndWord p) := core_fst_of core_snd
    have hxs : CorePolyTimeFn fun p => sndWord (sndWord p) := core_snd_of core_snd
    have hxs1 : CorePolyTimeFn fun p => true :: sndWord (sndWord p) := core_consBit_of hxs true
    have hcond : CorePolyTimeFn fun p =>
        [decide ((fstWord (sndWord p)).length ≤ (true :: sndWord (sndWord p)).length)] :=
      core_lenLe hacc hxs1
    have hhd : CorePolyTimeFn fun p => [(fstWord (sndWord p)).headD false] := core_headBool hacc
    have htl : CorePolyTimeFn fun p => (fstWord (sndWord p)).tail := core_tailW_of hacc
    have hbody := core_iteBool hhd
      (core_consBit_of (core_consBit_of htl true) false)
      (core_consBit_of htl true)
    have hite := core_iteBool hcond hbody hacc
    have heqfn : (fun p => if decide (List.length (fstWord (sndWord p)) ≤
        (true :: sndWord (sndWord p)).length) = true then
        if List.headD (fstWord (sndWord p)) false = true then false :: true :: (fstWord (sndWord p)).tail
        else true :: (fstWord (sndWord p)).tail
      else fstWord (sndWord p)) =
      (fun p => halfLenStep (List.headD (fstWord p) false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
      funext p
      dsimp only [halfLenStep]
      simp only [List.length_cons]
    rwa [← heqfn]
  have hfold : CorePolyTimeFn fun xs => xs.foldl (fun a b => halfLenStep b a xs) [false] := by
    refine core_loopBits_bounded core_id (core_const [false]) hstep
      (fun xs acc => acc.length ≤ xs.length + 2) 2 1
      (fun xs => by simp)
      (fun xs _ acc hle => ?_)
    refine ⟨by simp only [Nat.pow_one]; omega, ?_⟩
    dsimp only [halfLenStep]
    split_ifs with h1 h2
    · have h1' : acc.length ≤ xs.length + 1 := by simpa using h1
      cases acc with
      | nil => simp
      | cons _ _ => simp at h1' ⊢; omega
    · have h1' : acc.length ≤ xs.length + 1 := by simpa using h1
      cases acc with
      | nil => simp
      | cons _ _ => simp at h1' ⊢; omega
    · exact hle
  exact core_tailW_of hfold

/-- One halving step of binary-search lookup into truth table `cur` along bit `b`. -/
def evalTTStep (b : Bool) (cur _p : Word) : Word :=
  if b = true then cur.drop (halfLen cur).length else cur.take (halfLen cur).length

/-- Evaluate truth-table word `T` on selector bitstring `chunk` by halving. -/
def evalTTList (T chunk : Word) : Word :=
  chunk.foldl (fun a b => evalTTStep b a []) T

/-- On `truthTableWord g` and `List.ofFn x`, `evalTTList` returns `[g x]`. -/
theorem evalTTList_truthTableWord :
    ∀ {s : Nat} (g : Assignment s → Bool) (x : Assignment s),
      evalTTList (truthTableWord g) (List.ofFn x) = [g x]
  | 0, g, x => by
      have h0 : List.ofFn x = [] := by apply List.eq_nil_of_length_eq_zero; simp
      simp only [evalTTList, h0, List.foldl_nil, truthTableWord]
      congr 2
      funext i
      exact Fin.elim0 i
  | s + 1, g, x => by
      rw [evalTTList, List.ofFn_succ, List.foldl_cons]
      have hlen : (halfLen (truthTableWord g)).length = 2 ^ s := by
        rw [halfLen_length, truthTableWord_length, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      have hstep : evalTTStep (x 0) (truthTableWord g) [] =
          truthTableWord (fun y : Assignment s => g (Fin.cases (x 0) y)) := by
        dsimp only [evalTTStep]
        rw [hlen]
        dsimp only [truthTableWord]
        have hlenF : (truthTableWord (fun y : Assignment s => g (Fin.cases false y))).length = 2 ^ s :=
          truthTableWord_length _
        cases hx0 : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← hlenF, List.take_left]
        · simp only [↓reduceIte]
          rw [← hlenF, List.drop_left]
      change (List.ofFn (fun i : Fin s => x i.succ)).foldl (fun a b => evalTTStep b a [])
        (evalTTStep (x 0) (truthTableWord g) []) = [g x]
      rw [hstep]
      have ih := evalTTList_truthTableWord (fun y : Assignment s => g (Fin.cases (x 0) y))
        (fun i : Fin s => x i.succ)
      have heq : (fun i : Fin s => g (Fin.cases (x 0) (fun j => x j.succ))) = (fun _ => g x) := by
        funext _
        congr 1
        funext j
        exact Fin.cases (by rfl) (fun _ => rfl) j
      have hgx : g (Fin.cases (x 0) fun i => x i.succ) = g x := by
        congr 1
        funext j
        exact Fin.cases rfl (fun _ => rfl) j
      simpa [evalTTList, hgx] using ih

/-- Paired version of `evalTTList` in `CorePolyTimeFn`. -/
theorem core_evalTTPair : CorePolyTimeFn (fun p => evalTTList (fstWord p) (sndWord p)) := by
  have hstep : CorePolyTimeFn fun q =>
      evalTTStep (List.headD (fstWord q) false) (fstWord (sndWord q)) (sndWord (sndWord q)) := by
    have hb : CorePolyTimeFn fun q => [List.headD (fstWord q) false] := core_headBool core_fst
    have hcur : CorePolyTimeFn fun q => fstWord (sndWord q) := core_fst_of core_snd
    have hhalf : CorePolyTimeFn fun q => halfLen (fstWord (sndWord q)) :=
      core_comp core_halfLen hcur
    exact core_iteBool hb (core_drop hcur hhalf) (core_take hcur hhalf)
  have hfold : CorePolyTimeFn fun p => (sndWord p).foldl (fun a b => evalTTStep b a p) (fstWord p) := by
    refine core_loopBits_bounded core_snd core_fst hstep
      (fun p cur => cur.length ≤ p.length) 1 1
      (fun p => fstWord_length_le p)
      (fun p b cur hle => ?_)
    refine ⟨by simp only [Nat.one_mul, Nat.pow_one]; omega, ?_⟩
    dsimp only [evalTTStep]
    split_ifs <;> simp <;> omega
  exact hfold

/-- One step of splitting `acc` into `(krwSU u).length`-bit chunks and evaluating `krwTW u` on each. -/
def evalLayerStep (b : Bool) (st q : Word) : Word :=
  let u := fstWord q
  let buf := fstWord st
  let out := sndWord st
  let buf' := buf ++ [b]
  if decide ((buf' ++ out).length ≤ u.length) = true then
    if decide (buf'.length = (krwSU u).length) = true then
      pairWord [] (out ++ [(evalTTList (krwTW u) buf').headD false])
    else
      pairWord buf' out
  else st

/-- Apply one layer of chunked evaluation of `(krwTW u)` across `acc` (`(krwSU u).length` bits/chunk). -/
def evalLayer (u acc : Word) : Word :=
  sndWord (acc.foldl (fun st b => evalLayerStep b st (pairWord u acc)) (pairWord [] []))

/-- Simplification of `evalLayerStep` when a full chunk completes inside the `u.length` budget. -/
theorem evalLayerStep_emit (u acc buf out : Word) (b : Bool)
    (hfit : (buf ++ [b] ++ out).length ≤ u.length)
    (hfull : (buf ++ [b]).length = (krwSU u).length) :
    evalLayerStep b (pairWord buf out) (pairWord u acc) =
      pairWord [] (out ++ [(evalTTList (krwTW u) (buf ++ [b])).headD false]) := by
  dsimp only [evalLayerStep]
  rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h1 : decide ((buf ++ [b] ++ out).length ≤ u.length) = true := by
    simpa [List.length_append] using hfit
  have h2 : decide ((buf ++ [b]).length = (krwSU u).length) = true := by
    simpa [List.length_append] using hfull
  rw [h1, h2]
  rfl

/-- Simplification of `evalLayerStep` while accumulating an incomplete chunk inside `u.length`. -/
theorem evalLayerStep_accum (u acc buf out : Word) (b : Bool)
    (hfit : (buf ++ [b] ++ out).length ≤ u.length)
    (hlt : (buf ++ [b]).length ≠ (krwSU u).length) :
    evalLayerStep b (pairWord buf out) (pairWord u acc) =
      pairWord (buf ++ [b]) out := by
  dsimp only [evalLayerStep]
  rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  have h1 : decide ((buf ++ [b] ++ out).length ≤ u.length) = true := by
    simpa [List.length_append] using hfit
  have h2 : decide ((buf ++ [b]).length = (krwSU u).length) = false := by
    simpa [List.length_append] using hlt
  rw [h1, h2]
  rfl

/-- Chunking invariant over one full chunk `w` of length `s` (`0 < s`), provided total length fits `u`. -/
theorem evalLayerStep_chunk (u acc : Word) {s : Nat} (hs : 0 < s) (hsu : (krwSU u).length = s)
    (w out : Word) (hw : w.length = s) (hfit : w.length + out.length ≤ u.length) :
    w.foldl (fun st b => evalLayerStep b st (pairWord u acc)) (pairWord [] out) =
      pairWord [] (out ++ [(evalTTList (krwTW u) w).headD false]) := by
  have hsplit : ∀ (p : Word) (rest : Word), p.length + rest.length = s → 0 < rest.length →
      p.length + rest.length + out.length ≤ u.length →
      rest.foldl (fun st b => evalLayerStep b st (pairWord u acc)) (pairWord p out) =
        pairWord [] (out ++ [(evalTTList (krwTW u) (p ++ rest)).headD false]) := by
    intro p rest
    induction rest generalizing p with
    | nil =>
        intro _ hpos _
        simp at hpos
    | cons b bs ih =>
        intro hsum _ hfitR
        simp only [List.foldl_cons]
        have hlen1 : (p ++ [b] ++ out).length ≤ u.length := by
          simp only [List.length_append, List.length_singleton]
          simp only [List.length_cons] at hfitR
          omega
        cases bs with
        | nil =>
            have hfull : (p ++ [b]).length = (krwSU u).length := by
              rw [hsu]
              simp only [List.length_append, List.length_singleton]
              simp only [List.length_cons] at hsum
              omega
            rw [evalLayerStep_emit u acc p out b hlen1 hfull]
            simp
        | cons b' bs' =>
            have hlt : (p ++ [b]).length ≠ (krwSU u).length := by
              rw [hsu]
              simp only [List.length_append, List.length_singleton]
              simp only [List.length_cons] at hsum
              omega
            rw [evalLayerStep_accum u acc p out b hlen1 hlt]
            have hsum' : (p ++ [b]).length + (b' :: bs').length = s := by
              simp only [List.length_append, List.length_singleton]
              change p.length + 1 + (bs'.length + 1) = s
              change p.length + (bs'.length + 1 + 1) = s at hsum
              omega
            have hfit' : (p ++ [b]).length + (b' :: bs').length + out.length ≤ u.length := by
              simp only [List.length_append, List.length_singleton]
              change p.length + 1 + (bs'.length + 1) + out.length ≤ u.length
              change p.length + (bs'.length + 1 + 1) + out.length ≤ u.length at hfitR
              omega
            have hres := ih (p ++ [b]) hsum' (by simp) hfit'
            simpa [List.append_assoc] using hres
  have hwpos : 0 < w.length := by omega
  have h0 := hsplit [] w (by simpa using hw) hwpos (by simpa [hw] using hfit)
  simpa using h0

/-- Folding `evalLayerStep` over a list of `s`-bit chunks yields the chunk-wise mapped output. -/
theorem evalLayerStep_chunks (u acc : Word) {s : Nat} (hs : 0 < s) (hsu : (krwSU u).length = s) :
    ∀ (chunks : List Word) (out : Word),
      (∀ w ∈ chunks, w.length = s) →
      (chunks.flatten).length + out.length ≤ u.length →
      (chunks.flatten).foldl (fun st b => evalLayerStep b st (pairWord u acc)) (pairWord [] out) =
        pairWord [] (out ++ chunks.map (fun w => (evalTTList (krwTW u) w).headD false))
  | [], out, _, _ => by simp
  | w :: ws, out, hws, hfit => by
      have hw : w.length = s := hws w (by simp)
      have hws' : ∀ v ∈ ws, v.length = s := fun v hv => hws v (by simp [hv])
      simp only [List.flatten_cons, List.foldl_append]
      have hfit1 : w.length + out.length ≤ u.length := by
        simp only [List.flatten_cons, List.length_append] at hfit
        omega
      rw [evalLayerStep_chunk u acc hs hsu w out hw hfit1]
      have hfit2 : ws.flatten.length + (out ++ [(evalTTList (krwTW u) w).headD false]).length ≤ u.length := by
        simp only [List.flatten_cons, List.length_append, List.length_singleton] at hfit ⊢
        omega
      rw [evalLayerStep_chunks u acc hs hsu ws _ hws' hfit2]
      simp [List.append_assoc]

/-- Direct chunk-mapping specification of `evalLayer`: on a flattened list of `s`-bit chunks fitting
inside `u.length`, `evalLayer u chunks.flatten` returns the root bit of each chunk under `krwTW u`. -/
theorem evalLayer_chunks (u : Word) {s : Nat} (hs : 0 < s) (hsu : (krwSU u).length = s)
    (chunks : List Word) (hws : ∀ w ∈ chunks, w.length = s)
    (hfit : chunks.flatten.length ≤ u.length) :
    evalLayer u chunks.flatten =
      chunks.map (fun w => (evalTTList (krwTW u) w).headD false) := by
  dsimp only [evalLayer]
  rw [evalLayerStep_chunks u chunks.flatten hs hsu chunks [] hws (by simpa using hfit)]
  simp

/-- `core_evalLayerPair` places `evalLayer` inside `CorePolyTimeFn`. -/
theorem core_evalLayerPair :
    CorePolyTimeFn (fun q => evalLayer (fstWord q) (sndWord q)) := by
  have hfold : CorePolyTimeFn fun q =>
      (sndWord q).foldl (fun st b => evalLayerStep b st (pairWord (fstWord q) (sndWord q))) (pairWord [] []) := by
    have hstep' : CorePolyTimeFn fun p =>
        evalLayerStep (List.headD (fstWord p) false) (fstWord (sndWord p))
          (pairWord (fstWord (sndWord (sndWord p))) (sndWord (sndWord (sndWord p)))) := by
      have hbit : CorePolyTimeFn fun p => [List.headD (fstWord p) false] := core_headBool core_fst
      have hst : CorePolyTimeFn fun p => fstWord (sndWord p) := core_fst_of core_snd
      have hu : CorePolyTimeFn fun p => fstWord (sndWord (sndWord p)) := core_fst_of (core_snd_of core_snd)
      have hbuf : CorePolyTimeFn fun p => fstWord (fstWord (sndWord p)) := core_fst_of hst
      have hout : CorePolyTimeFn fun p => sndWord (fstWord (sndWord p)) := core_snd_of hst
      have hbuf' := core_append hbuf hbit
      have hsu := core_comp core_krwSU hu
      have htw := core_comp core_krwTW hu
      have hevalTTPair : CorePolyTimeFn fun p =>
          evalTTList (krwTW (fstWord (sndWord (sndWord p))))
            (fstWord (fstWord (sndWord p)) ++ [List.headD (fstWord p) false]) := by
        simpa [fstWord_pairWord, sndWord_pairWord] using
          core_comp core_evalTTPair (core_pair htw hbuf')
      have hevalTT := core_headBool hevalTTPair
      have hcomb := core_iteBool (core_lenLe (core_append hbuf' hout) hu)
        (core_iteBool (core_lenEq hbuf' hsu) (core_pair (core_const []) (core_append hout hevalTT))
          (core_pair hbuf' hout))
        hst
      have heqfn : (fun p =>
          if decide (List.length (fstWord (fstWord (sndWord p)) ++ [List.headD (fstWord p) false] ++
              sndWord (fstWord (sndWord p))) ≤ List.length (fstWord (sndWord (sndWord p)))) = true then
            if decide (List.length (fstWord (fstWord (sndWord p)) ++ [List.headD (fstWord p) false]) =
                List.length (krwSU (fstWord (sndWord (sndWord p))))) = true then
              pairWord [] (sndWord (fstWord (sndWord p)) ++
                [List.headD (evalTTList (krwTW (fstWord (sndWord (sndWord p))))
                  (fstWord (fstWord (sndWord p)) ++ [List.headD (fstWord p) false])) false])
            else
              pairWord (fstWord (fstWord (sndWord p)) ++ [List.headD (fstWord p) false])
                (sndWord (fstWord (sndWord p)))
          else fstWord (sndWord p)) =
          (fun p => evalLayerStep (List.headD (fstWord p) false) (fstWord (sndWord p))
            (pairWord (fstWord (sndWord (sndWord p))) (sndWord (sndWord (sndWord p))))) := by
        funext p
        dsimp only [evalLayerStep]
        rw [fstWord_pairWord]
      rwa [← heqfn]
    refine core_loopBits_bounded core_snd (core_const (pairWord [] [])) hstep'
      (fun q st => (fstWord st).length + (sndWord st).length ≤ (fstWord q).length ∧
        st.length ≤ 2 * (fstWord q).length + 1)
      3 1
      (fun q => by simp)
      (fun q b st ⟨hsum, hlen⟩ => ?_)
    have hfu : (fstWord q).length ≤ q.length := fstWord_length_le q
    refine ⟨by simp only [Nat.pow_one]; omega, ?_⟩
    dsimp only [evalLayerStep]
    rw [fstWord_pairWord]
    split_ifs with h1 h2
    · have h1' : (fstWord st ++ [b] ++ sndWord st).length ≤ (fstWord q).length := by simpa using h1
      simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length, List.length_nil,
        List.length_append, List.length_singleton]
      simp only [List.length_append, List.length_singleton] at h1'
      omega
    · have h1' : (fstWord st ++ [b] ++ sndWord st).length ≤ (fstWord q).length := by simpa using h1
      simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length,
        List.length_append, List.length_singleton]
      simp only [List.length_append, List.length_singleton] at h1'
      omega
    · exact ⟨hsum, hlen⟩
  exact core_snd_of hfold

/-- `(evalLayer u acc).length ≤ u.length` unconditionally for all words `u, acc`. -/
theorem evalLayer_length_le (u acc : Word) : (evalLayer u acc).length ≤ u.length := by
  have hinv : ∀ (xs : Word) (st : Word),
      (fstWord st).length + (sndWord st).length ≤ u.length →
      (fstWord (xs.foldl (fun s b => evalLayerStep b s (pairWord u acc)) st)).length +
        (sndWord (xs.foldl (fun s b => evalLayerStep b s (pairWord u acc)) st)).length ≤ u.length := by
    intro xs
    induction xs with
    | nil =>
        intro st h
        exact h
    | cons b xs ih =>
        intro st h
        apply ih
        dsimp only [evalLayerStep]
        rw [fstWord_pairWord]
        split_ifs with h1 h2
        · have h1' : (fstWord st ++ [b] ++ sndWord st).length ≤ u.length := by simpa using h1
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, List.length_append,
            List.length_singleton, Nat.zero_add]
          simp only [List.length_append, List.length_singleton] at h1'
          omega
        · have h1' : (fstWord st ++ [b] ++ sndWord st).length ≤ u.length := by simpa using h1
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_append, List.length_singleton]
          simp only [List.length_append, List.length_singleton] at h1'
          omega
        · exact h
  have h0 := hinv acc (pairWord [] []) (by simp)
  dsimp only [evalLayer]
  omega

/-- Bottom-up iterated tree-evaluation language: runs `k` bottom-up layers of `evalLayer` over
`x = krwXW u` and reads the resulting root bit. -/
def krwEvalTree (u : Word) : Word :=
  (krwKU u).foldl (fun acc _ => evalLayer u acc) (krwXW u)

/-- Explicit polynomial-time decision predicate for iterated tree evaluation. -/
def krwIteratedTarget (u : Word) : Bool :=
  (krwEvalTree u).headD false

/-- `krwIteratedTarget` belongs to `InBM_P` via `inBM_P_iff_corePolyTimeFn`. -/
theorem krwIteratedTarget_in_BM_P : InBM_P krwIteratedTarget := by
  rw [inBM_P_iff_corePolyTimeFn]
  have hstep : CorePolyTimeFn fun p => evalLayer (sndWord (sndWord p)) (fstWord (sndWord p)) := by
    simpa [fstWord_pairWord, sndWord_pairWord] using
      core_comp core_evalLayerPair (core_pair (core_snd_of core_snd) (core_fst_of core_snd))
  have hfold : CorePolyTimeFn krwEvalTree := by
    refine core_loopBits_bounded core_krwKU core_krwXW hstep
      (fun u acc => acc.length ≤ u.length) 1 1
      (fun u => Nat.le_trans (sndWord_length_le _) (Nat.le_trans (sndWord_length_le _) (sndWord_length_le _)))
      (fun u _ acc hle => ⟨by simp only [Nat.one_mul, Nat.pow_one]; omega, evalLayer_length_le u acc⟩)
  exact core_headBool hfold

/-- Rewriting an arbitrary index equality inside `List.getElem`. -/
theorem list_getElem_eq_idx {α : Type} {xs : List α} {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst h
  rfl

/-- Total bit length of flattened `List.ofFn` blocks of fixed arity `s`. -/
theorem len_map_ofFn_flatten {s : Nat} (L : List (Assignment s)) :
    (L.map List.ofFn).flatten.length = L.length * s := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_ofFn,
        List.length_cons, Nat.succ_mul]
      omega

/-- Element-wise indexing into `flatten` of lists of fixed length `s` (`0 < s`). -/
theorem getElem_map_ofFn_flatten {s : Nat} (hs : 0 < s) (L : List (Assignment s)) :
    ∀ (k : Nat) (hk : k < L.length * s),
      (L.map List.ofFn).flatten[k]'(by rw [len_map_ofFn_flatten]; exact hk) =
        (L[k / s]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
          ⟨k % s, Nat.mod_lt k hs⟩ := by
  induction L with
  | nil =>
      intro k hk
      simp at hk
  | cons a as ih =>
      intro k hk
      simp only [List.map_cons, List.flatten_cons]
      by_cases hklt : k < s
      · rw [List.getElem_append_left (by simpa [List.length_ofFn] using hklt)]
        have hd0 : k / s = 0 := Nat.div_eq_of_lt hklt
        have hm0 : k % s = k := Nat.mod_eq_of_lt hklt
        rw [List.getElem_ofFn]
        rw [list_getElem_eq_idx hd0 _ (by simp)]
        simp only [hm0, List.getElem_cons_zero]
      · have hkge : (List.ofFn a).length ≤ k := by simpa [List.length_ofFn] using Nat.le_of_not_lt hklt
        rw [List.getElem_append_right hkge]
        have hk' : k - s < as.length * s := by
          simp only [List.length_cons, Nat.succ_mul] at hk
          omega
        have hsk : k = (k - s) + s := (Nat.sub_add_cancel (Nat.le_of_not_lt hklt)).symm
        have hdiv : k / s = (k - s) / s + 1 := by
          conv_lhs => rw [hsk, Nat.add_div_right _ hs]
        have hmod : k % s = (k - s) % s := by
          conv_lhs => rw [hsk, Nat.add_mod_right]
        simp only [List.length_ofFn]
        rw [ih (k - s) hk']
        have hdivlt : (k - s) / s + 1 < (a :: as).length := by
          simp only [List.length_cons]
          exact Nat.succ_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hk'))
        rw [list_getElem_eq_idx hdiv _ hdivlt]
        simp only [hmod, List.getElem_cons_succ]

/-- Splitting `List.ofFn x` (`x : Assignment (m * s)`) into `m` contiguous `s`-bit block lists. -/
theorem list_ofFn_mul_eq_flatten {m s : Nat} (x : Assignment (m * s)) :
    List.ofFn x = ((List.finRange m).map fun i => List.ofFn (blockSlice x i)).flatten := by
  have hlenR : ((List.finRange m).map fun i => List.ofFn (blockSlice x i)).flatten.length = m * s := by
    have hsum : ∀ (L : List (Fin m)),
        (L.map (fun i => (List.ofFn (blockSlice x i)).length)).sum = L.length * s := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_ofFn, List.length_cons, Nat.succ_mul]
          simp only [List.length_ofFn] at ih
          rw [ih]
          omega
    rw [List.length_flatten, List.map_map]
    have h := hsum (List.finRange m)
    simp only [List.length_finRange] at h
    exact h
  apply List.ext_getElem
  · rw [List.length_ofFn, hlenR]
  · intro idx h1 h2
    have hidx : idx < m * s := by simpa [List.length_ofFn] using h1
    by_cases hs : s = 0
    · subst hs
      simp at hidx
    · have hspos : 0 < s := Nat.pos_of_ne_zero hs
      have helem := getElem_map_ofFn_flatten hspos ((List.finRange m).map (blockSlice x))
        idx (by simp [hidx])
      have hmap : ((List.finRange m).map fun i => List.ofFn (blockSlice x i)).flatten =
          (((List.finRange m).map (blockSlice x)).map List.ofFn).flatten := by
        simp [List.map_map, Function.comp_def]
      rw [List.getElem_ofFn]
      simp only [hmap] at h2 ⊢
      rw [helem]
      simp only [List.getElem_map, List.getElem_finRange, blockSlice, blockCoord]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast]
      have hdm := Nat.div_add_mod idx s
      rw [Nat.mul_comm] at hdm
      exact hdm.symm

/-- Re-associate `treePow s (k + 1) = treePow s k * s` cleanly via `Equiv`-free index arithmetic:
for any `k` and `x : Assignment (treePow s (k + 1))`, evaluating one `s`-bit chunk layer computes
`iterTreeComp g k` on the shrunk assignment! -/
theorem evalLayer_iterTreeComp {s : Nat} (hs : 0 < s) (g : Assignment s → Bool)
    (u : Word) (hsu : (krwSU u).length = s) (htw : krwTW u = truthTableWord g) :
    ∀ (k : Nat) (x : Assignment (treePow s (k + 1))),
      (List.ofFn x).length ≤ u.length →
      ∃ x' : Assignment (treePow s k),
        evalLayer u (List.ofFn x) = List.ofFn x' ∧
        iterTreeComp g k x' = iterTreeComp g (k + 1) x := by
  intro k
  induction k with
  | zero =>
      intro x hfit
      dsimp only [iterTreeComp, blockComp]
      let x1 : Assignment (1 * s) := fun e => x ⟨e.1, by simp only [treePow, Nat.mul_one]; omega⟩
      have hx1 : List.ofFn x = List.ofFn x1 := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn]
          dsimp only [treePow]
          omega
        · intro idx h1 h2
          simp [x1]
      have hfl := list_ofFn_mul_eq_flatten x1
      have hlen1 : (((List.finRange 1).map fun i => List.ofFn (blockSlice x1 i)).flatten).length ≤ u.length := by
        rwa [← hfl, ← hx1]
      have hchunk : ∀ w ∈ (List.finRange 1).map (fun i => List.ofFn (blockSlice x1 i)), w.length = s := by
        intro w hw; rcases List.mem_map.mp hw with ⟨_, _, rfl⟩; exact List.length_ofFn
      have hlayer : evalLayer u (List.ofFn x) =
          [g (fun i : Fin s => x ⟨i.1, by simp only [treePow, Nat.mul_one]; exact i.isLt⟩)] := by
        rw [hx1, hfl, evalLayer_chunks u hs hsu _ hchunk hlen1, List.map_map,
          List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
        dsimp only [Function.comp_def]
        rw [htw, evalTTList_truthTableWord]
        simp only [List.headD_cons]
        congr 2
        funext j
        simp [blockSlice, blockCoord, x1]
      let x' : Assignment (treePow s 0) := fun _ =>
        g (fun i : Fin s => x ⟨i.1, by simp only [treePow, Nat.mul_one]; exact i.isLt⟩)
      refine ⟨x', ?_, ?_⟩
      · rw [hlayer]
        apply List.ext_getElem
        · rw [List.length_singleton, List.length_ofFn]
          rfl
        · intro idx hi1 hi2
          have hi0 : idx = 0 := by simp at hi1; exact hi1
          subst hi0
          rfl
      · dsimp only [iterTreeComp, x', blockSlice, blockCoord]
        congr 1
        funext i
        congr 1
        apply Fin.ext
        simp [treePow]
  | succ k ih =>
      intro x hfit
      -- Factor treePow s (k + 2) = treePow s (k + 1) * s
      have hmul : treePow s (k + 2) = treePow s (k + 1) * s := by
        simp only [treePow_eq_pow, Nat.pow_succ]
      let xm : Assignment (treePow s (k + 1) * s) :=
        fun e => x ⟨e.1, by rw [hmul]; exact e.isLt⟩
      have hxm : List.ofFn x = List.ofFn xm := by
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_ofFn, hmul]
        · intro i h1 h2
          simp [xm]
      have hfl := list_ofFn_mul_eq_flatten xm
      have hchunk : ∀ w ∈ (List.finRange (treePow s (k + 1))).map (fun i => List.ofFn (blockSlice xm i)),
          w.length = s := by
        intro w hw; rcases List.mem_map.mp hw with ⟨_, _, rfl⟩; exact List.length_ofFn
      have hlen1 : (((List.finRange (treePow s (k + 1))).map fun i => List.ofFn (blockSlice xm i)).flatten).length ≤
          u.length := by
        rwa [← hfl, ← hxm]
      let x' : Assignment (treePow s (k + 1)) :=
        fun c => g (blockSlice xm c)
      have heqMap : evalLayer u (List.ofFn x) = List.ofFn x' := by
        rw [hxm, hfl, evalLayer_chunks u hs hsu _ hchunk hlen1, List.map_map]
        apply List.ext_getElem
        · simp [List.length_ofFn]
        · intro idx hi1 hi2
          have hidx : idx < treePow s (k + 1) := by simpa using hi1
          simp only [Function.comp_def, List.getElem_map, List.getElem_finRange,
            List.getElem_ofFn, htw, evalTTList_truthTableWord, List.headD_cons, x']
          congr 2
      refine ⟨x', heqMap, ?_⟩
      -- Now show iterTreeComp g (k + 1) x' = iterTreeComp g (k + 2) x
      -- Both unfold to g (fun i : Fin s => iterTreeComp g k (blockSlice ... i))!
      change blockComp g (iterTreeComp g k) x' = blockComp g (iterTreeComp g (k + 1)) x
      dsimp only [blockComp]
      congr 1
      funext i
      -- For fixed outer child i : Fin s, blockSlice x i : Assignment (treePow s (k + 1))
      -- and we need iterTreeComp g k (blockSlice x' i) = iterTreeComp g (k + 1) (blockSlice x i)!
      have hsub_len : (List.ofFn (blockSlice x i)).length ≤ u.length := by
        rw [List.length_ofFn]
        have h1 : treePow s (k + 1) ≤ treePow s (k + 2) := by
          simp only [treePow_eq_pow, Nat.pow_succ]
          exact Nat.le_mul_of_pos_right _ hs
        have hxlen : (List.ofFn x).length = treePow s (k + 2) := List.length_ofFn
        omega
      obtain ⟨y', hy'eq, hy'comp⟩ := ih (blockSlice x i) hsub_len
      -- Show y' = blockSlice x' i!
      have hy'_eq_bs : y' = blockSlice x' i := by
        have hlen_y : (List.ofFn y').length = treePow s k := List.length_ofFn
        -- Compare evalLayer u (List.ofFn (blockSlice x i)) = List.ofFn y' with List.ofFn (blockSlice x' i)!
        have hbs_xm : List.ofFn (blockSlice x i) =
            ((List.finRange (treePow s k)).map fun j =>
              List.ofFn (blockSlice xm ⟨i.1 * treePow s k + j.1, by
                have hk : treePow s (k + 1) = s * treePow s k := rfl
                have hlt : i.1 * treePow s k + j.1 < s * treePow s k := by
                  have := Nat.add_lt_add_left j.isLt (i.1 * treePow s k)
                  have hmul2 : i.1 * treePow s k + treePow s k = (i.1 + 1) * treePow s k := by
                    rw [Nat.add_mul, Nat.one_mul]
                  have hle2 : (i.1 + 1) * treePow s k ≤ s * treePow s k :=
                    Nat.mul_le_mul_right _ i.isLt
                  omega
                omega⟩)).flatten := by
          let subM : Assignment (treePow s k * s) := fun e =>
            blockSlice x i ⟨e.1, by have he := e.isLt; simp only [treePow_eq_pow, Nat.pow_succ] at he ⊢; exact he⟩
          have hsubM : List.ofFn (blockSlice x i) = List.ofFn subM := by
            apply List.ext_getElem <;> simp [subM, treePow_eq_pow, Nat.pow_succ]
          rw [hsubM, list_ofFn_mul_eq_flatten subM]
          congr 2
          funext j
          congr 1
          funext r
          simp only [blockSlice, blockCoord, subM, xm]
          congr 1
          apply Fin.ext
          dsimp only [Fin.val_mk]
          have hpow1 : treePow s (k + 1) = s * treePow s k := rfl
          rw [hpow1]
          ring
        have hchunks_sub : ∀ w ∈ (List.finRange (treePow s k)).map (fun j =>
            List.ofFn (blockSlice xm ⟨i.1 * treePow s k + j.1, by
              have hpow1 : treePow s (k + 1) = s * treePow s k := rfl
              have h1 := Nat.add_lt_add_left j.isLt (i.1 * treePow s k)
              have h2 : i.1 * treePow s k + treePow s k = (i.1 + 1) * treePow s k := by
                rw [Nat.add_mul, Nat.one_mul]
              have h3 : (i.1 + 1) * treePow s k ≤ s * treePow s k := Nat.mul_le_mul_right _ i.isLt
              omega⟩)), w.length = s := by
          intro w hw; rcases List.mem_map.mp hw with ⟨_, _, rfl⟩; exact List.length_ofFn
        have hsub_fit : (List.ofFn (blockSlice x i)).length ≤ u.length := hsub_len
        have hchunks_fit : (((List.finRange (treePow s k)).map fun j =>
            List.ofFn (blockSlice xm ⟨i.1 * treePow s k + j.1, by
              have hpow1 : treePow s (k + 1) = s * treePow s k := rfl
              have h1 := Nat.add_lt_add_left j.isLt (i.1 * treePow s k)
              have h2 : i.1 * treePow s k + treePow s k = (i.1 + 1) * treePow s k := by
                rw [Nat.add_mul, Nat.one_mul]
              have h3 : (i.1 + 1) * treePow s k ≤ s * treePow s k := Nat.mul_le_mul_right _ i.isLt
              omega⟩)).flatten).length ≤ u.length := by
          rw [← hbs_xm]
          exact hsub_fit
        have hl_y : List.ofFn y' = List.ofFn (blockSlice x' i) := by
          rw [← hy'eq, hbs_xm, evalLayer_chunks u hs hsu _ hchunks_sub hchunks_fit, List.map_map]
          apply List.ext_getElem
          · simp [List.length_ofFn]
          · intro j hj1 hj2
            simp only [Function.comp_def, List.getElem_map, List.getElem_finRange,
              List.getElem_ofFn, htw, evalTTList_truthTableWord, List.headD_cons, Fin.val_cast,
              blockSlice, blockCoord, x']
            congr 2
        funext j
        have hget := congrArg (fun l => l[j.1]?) hl_y
        simp only [List.getElem?_ofFn] at hget
        split_ifs at hget with hlt
        · exact Option.some.inj hget
        · exfalso
          exact hlt (by simpa [treePow_eq_pow] using j.isLt)
      rw [← hy'_eq_bs, hy'comp]

/-- Correctness of `krwIteratedTarget` on `encodeKRWInput s k (truthTableWord g) (List.ofFn x)`:
for all `0 < s`, `g : Assignment s → Bool`, `k : Nat`, and `x : Assignment (treePow s k)`,
`krwIteratedTarget` evaluates `iterTreeComp g k x` identically. -/
theorem krwIteratedTarget_encode {s : Nat} (hs : 0 < s) (g : Assignment s → Bool) :
    ∀ (k : Nat) (x : Assignment (treePow s k)),
      krwIteratedTarget (encodeKRWInput s k (truthTableWord g) (List.ofFn x)) =
        iterTreeComp g k x := by
  intro k
  have hgen : ∀ (k : Nat) (x : Assignment (treePow s k)) (u : Word),
      (krwSU u).length = s → krwTW u = truthTableWord g →
      (List.ofFn x).length ≤ u.length →
      (List.replicate k true).foldl (fun acc _ => evalLayer u acc) (List.ofFn x) =
        [iterTreeComp g k x] := by
    intro k
    induction k with
    | zero =>
        intro x u _ _ _
        simp only [List.replicate_zero, List.foldl_nil, iterTreeComp]
        apply List.ext_getElem
        · rw [List.length_ofFn, List.length_singleton, treePow]
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; exact hi2
          subst hi0
          rfl
    | succ k ih =>
        intro x u hsu htw hlen
        rw [List.replicate_succ, List.foldl_cons]
        obtain ⟨x', hx'eq, hx'comp⟩ := evalLayer_iterTreeComp hs g u hsu htw k x hlen
        have hx'len : (List.ofFn x').length ≤ u.length := by
          rw [← hx'eq]
          exact evalLayer_length_le u (List.ofFn x)
        rw [hx'eq, ih x' u hsu htw hx'len, hx'comp]
  intro x
  let u := encodeKRWInput s k (truthTableWord g) (List.ofFn x)
  have hsu : (krwSU u).length = s := by
    simp [u, krwSU, encodeKRWInput]
  have htw : krwTW u = truthTableWord g := by
    simp [u, krwTW, encodeKRWInput]
  have hxw : krwXW u = List.ofFn x := by
    simp [u, krwXW, encodeKRWInput]
  have hku : krwKU u = List.replicate k true := by
    simp [u, krwKU, encodeKRWInput]
  have hlen : (List.ofFn x).length ≤ u.length := by
    simp [u, encodeKRWInput_length]
    omega
  dsimp only [krwIteratedTarget, krwEvalTree]
  change ((krwKU u).foldl (fun acc _ => evalLayer u acc) (krwXW u)).headD false = iterTreeComp g k x
  rw [hku, hxw, hgen k x u hsu htw hlen]
  rfl

/-! ## Section 3: Conditional `KRWConjecture → P ⊄ NC¹` & Super-Poly Formula Size -/

/-- **Karchmer–Raz–Wigderson (1995) Composition Conjecture (`KRWConjecture`):**
There exists a universal additive constant `C : Nat` such that for all `0 < m`, `0 < k`, and
non-constant Boolean functions `f : Assignment m → Bool` and `g : Assignment k → Bool`,
`minDeMorganDepth f + minDeMorganDepth g ≤ minDeMorganDepth (blockComp f g) + C`. -/
def KRWConjecture : Prop :=
  ∃ C : Nat, ∀ {m k : Nat}, 0 < m → 0 < k →
    ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
      NonConstant f → NonConstant g →
        minDeMorganDepth f + minDeMorganDepth g ≤ minDeMorganDepth (blockComp f g) + C

/-- Iterating `KRWConjecture` (witness `C`) `k` times yields
`k * minDeMorganDepth g ≤ minDeMorganDepth (iterTreeComp g k) + k * C`. -/
theorem krw_iterated_depth_lower_bound {C s : Nat} (hs : 0 < s)
    (hKRW : ∀ {m k : Nat}, 0 < m → 0 < k →
      ∀ (f : Assignment m → Bool) (g : Assignment k → Bool),
        NonConstant f → NonConstant g →
          minDeMorganDepth f + minDeMorganDepth g ≤ minDeMorganDepth (blockComp f g) + C)
    (g : Assignment s → Bool) (hg : NonConstant g) :
    ∀ k : Nat, k * minDeMorganDepth g ≤ minDeMorganDepth (iterTreeComp g k) + k * C
  | 0 => by simp
  | k + 1 => by
      have ih := krw_iterated_depth_lower_bound hs hKRW g hg k
      have hkpos : 0 < treePow s k := by rw [treePow_eq_pow]; exact Nat.pow_pos hs
      have hstep := hKRW hs hkpos g (iterTreeComp g k) hg (NonConstant.iterTreeComp hs hg k)
      change (k + 1) * minDeMorganDepth g ≤
        minDeMorganDepth (blockComp g (iterTreeComp g k)) + (k + 1) * C
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- Any `g : Assignment s → Bool` with `1 < minDeMorganLeafSize g` is `NonConstant`. -/
theorem nonConstant_of_one_lt_leafSize {s : Nat} {g : Assignment s → Bool}
    (hlt : 1 < minDeMorganLeafSize g) : NonConstant g := by
  by_cases hT : ∃ x, g x = true
  · by_cases hF : ∃ y, g y = false
    · rcases hT with ⟨x, hx⟩
      rcases hF with ⟨y, hy⟩
      exact ⟨x, y, hx, hy⟩
    · exfalso
      have hall : ∀ x, (DeMorganFormula.const true : DeMorganFormula s).eval x = g x := fun x => by
        cases hgx : g x with
        | true => rfl
        | false => exact False.elim (hF ⟨x, hgx⟩)
      have hle := minDeMorganLeafSize_le_leafSize g hall
      simp [DeMorganFormula.leafSize] at hle
      omega
  · exfalso
    have hall : ∀ x, (DeMorganFormula.const false : DeMorganFormula s).eval x = g x := fun x => by
      cases hgx : g x with
      | false => rfl
      | true => exact False.elim (hT ⟨x, hgx⟩)
    have hle := minDeMorganLeafSize_le_leafSize g hall
    simp [DeMorganFormula.leafSize] at hle
    omega

/-- Helper arithmetic bound: `Nat.clog 2 (s + 1) + 5 < 2 ^ (s / 2)` for all `s ≥ 10`. -/
theorem clog_add_five_lt_two_pow_half :
    ∀ s : Nat, 10 ≤ s → Nat.clog 2 (s + 1) + 5 < 2 ^ (s / 2) := by
  intro s hs
  have h1 : s + 1 ≤ 2 ^ (s / 2 - 1) := by
    have hpow : ∀ n : Nat, 5 ≤ n → 2 * n + 2 ≤ 2 ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
          rcases show n = 4 ∨ 5 ≤ n by omega with rfl | hn5
          · decide
          · have ih' := ih hn5
            have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            omega
    have h5 : 5 ≤ s / 2 := by omega
    have := hpow (s / 2) h5
    omega
  have hclog : Nat.clog 2 (s + 1) ≤ s / 2 - 1 := Nat.clog_le_of_le_pow h1
  have hpow2 : ∀ n : Nat, 5 ≤ n → n + 5 < 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        rcases show n = 4 ∨ 5 ≤ n by omega with rfl | hn5
        · decide
        · have := ih hn5
          rw [Nat.pow_succ]
          omega
  have h5 : 5 ≤ s / 2 := by omega
  have hlt := hpow2 (s / 2) h5
  omega

/-- Helper arithmetic bound: `t * t ≤ 2 ^ t` for all `t ≥ 4`. -/
theorem sq_le_two_pow : ∀ t : Nat, 4 ≤ t → t * t ≤ 2 ^ t
  | 0, ht => by omega
  | t + 1, ht => by
      rcases Nat.eq_or_lt_of_le (by omega : 4 ≤ t + 1) with heq | _
      · have h4 : t + 1 = 4 := heq.symm
        rw [h4]
        decide
      · have h4 : 4 ≤ t := by omega
        have ih := sq_le_two_pow t h4
        have hlin : 2 * t + 1 ≤ t * t := by nlinarith
        rw [Nat.pow_succ]
        nlinarith

/-- Helper arithmetic bound: `8 * C < 2 ^ t` whenever `C + 4 ≤ t`. -/
theorem eight_mul_lt_two_pow : ∀ C t : Nat, C + 4 ≤ t → 8 * C < 2 ^ t := by
  intro C t ht
  have h1 : C + 1 ≤ 2 ^ (C + 1) := Nat.le_of_lt (@Nat.lt_two_pow_self (C + 1))
  have h2 : 8 * C < 2 ^ (C + 4) := by
    rw [show C + 4 = (C + 1) + 3 by omega, Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide]
    omega
  exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) ht)

/-- Prefix restriction of any `DeMorganFormula` computing `krwIteratedTarget` at slice length
`pref.length + treePow s k` to a `DeMorganFormula (treePow s k)` computing `iterTreeComp g k`. -/
theorem krw_formula_restrict {s k : Nat} (hspos : 0 < s) (g : Assignment s → Bool)
    (φ : DeMorganFormula ((encodeKRWPrefix s k (truthTableWord g)).length + treePow s k))
    (hφ : ∀ w : Word, w.length = (encodeKRWPrefix s k (truthTableWord g)).length + treePow s k →
      φ.eval (wordAssignment w) = krwIteratedTarget w) :
    minDeMorganDepth (iterTreeComp g k) ≤ φ.depth := by
  let pref := encodeKRWPrefix s k (truthTableWord g)
  let σ : Fin (pref.length + treePow s k) → DeMorganFormula (treePow s k) := fun i =>
    if h : i.1 < pref.length then
      .const (pref[i.1]'h)
    else
      .atom ⟨i.1 - pref.length, by have hi := i.isLt; omega⟩ true
  have hsubDepth : (φ.substVars σ).depth ≤ φ.depth := by
    have hd := φ.depth_substVars_le σ 0 (fun i => by dsimp only [σ]; split_ifs <;> rfl)
    omega
  have hsubEval : ∀ x : Assignment (treePow s k),
      (φ.substVars σ).eval x = iterTreeComp g k x := by
    intro x
    let w : Word := encodeKRWInput s k (truthTableWord g) (List.ofFn x)
    have hw_eq : w = pref ++ List.ofFn x :=
      encodeKRWInput_eq_prefix_append s k (truthTableWord g) (List.ofFn x)
    have hw_len : w.length = pref.length + treePow s k := by
      rw [hw_eq, List.length_append, List.length_ofFn]
    have hassign : wordAssignment w = fun i : Fin (pref.length + treePow s k) => (σ i).eval x := by
      funext i
      have hiLt := i.isLt
      dsimp only [wordAssignment, σ]
      rw [word_lookup_eq_headD_drop, hw_eq]
      split_ifs with hi
      · rw [List.drop_append_of_le_length (Nat.le_of_lt hi)]
        cases hdrop : pref.drop i.1 with
        | nil =>
            have h0 : (pref.drop i.1).length = 0 := by rw [hdrop]; rfl
            rw [List.length_drop] at h0
            omega
        | cons b bs =>
            have hget : pref[i.1]'hi = b := by
              have hcons := List.drop_eq_getElem_cons hi
              rw [hdrop] at hcons
              exact (List.cons.inj hcons).1.symm
            simp [DeMorganFormula.eval, hget]
      · have hge : pref.length ≤ i.1 := Nat.le_of_not_lt hi
        rw [List.drop_append]
        rw [List.drop_eq_nil_of_le hge, List.nil_append]
        let lx := List.ofFn x
        have hidx_lt : i.1 - pref.length < lx.length := by
          change i.1 - pref.length < (List.ofFn x).length
          rw [List.length_ofFn]
          omega
        cases hdrop : lx.drop (i.1 - pref.length) with
        | nil =>
            have h0 : (lx.drop (i.1 - pref.length)).length = 0 := by rw [hdrop]; rfl
            rw [List.length_drop] at h0
            omega
        | cons b bs =>
            have hget : lx[i.1 - pref.length]'hidx_lt = b := by
              have hcons := List.drop_eq_getElem_cons hidx_lt
              rw [hdrop] at hcons
              exact (List.cons.inj hcons).1.symm
            have hval : x ⟨i.1 - pref.length, by omega⟩ = b := by
              simpa [lx, List.getElem_ofFn] using hget
            simp [DeMorganFormula.eval, hval]
    have hev : (φ.substVars σ).eval x = φ.eval (wordAssignment w) := by
      rw [DeMorganFormula.eval_substVars, ← hassign]
    rw [hev, hφ w hw_len]
    exact krwIteratedTarget_encode hspos g k x
  exact Nat.le_trans (minDeMorganDepth_le_depth (iterTreeComp g k) hsubEval) hsubDepth

/-- Pure natural-number arithmetic contradiction separating `t * (s / 2 + 1)` from `c * (s + 3) + d + t * C`. -/
theorem krw_depth_arith_contradiction {c d C t s depth : Nat}
    (ht : 4 * c + C + d + 10 ≤ t) (hs : 2 ≤ s) (heven : s = 2 * (s / 2)) (hth : t ≤ s / 2)
    (hlb : t * (s / 2 + 1) ≤ depth + t * C) (hub : depth ≤ c * (s + 3) + d) : False := by
  have h1 : 1 ≤ s / 2 := by omega
  have hC : t * C ≤ (s / 2) * C := Nat.mul_le_mul_right C hth
  have hmain : t * (s / 2 + 1) ≤ c * (2 * (s / 2) + 3) + d + (s / 2) * C := by
    rw [← heven]
    omega
  nlinarith

/-- Length of `encodeKRWPrefix s k (truthTableWord g) + treePow s k`. -/
theorem krw_slice_length (s k : Nat) (g : Assignment s → Bool) :
    (encodeKRWPrefix s k (truthTableWord g)).length + treePow s k =
      2 * s + 2 * k + 2 * 2 ^ s + treePow s k + 3 := by
  have heq := encodeKRWInput_length s k (truthTableWord g) (List.replicate (treePow s k) false)
  rw [encodeKRWInput_eq_prefix_append, List.length_append, List.length_replicate,
    truthTableWord_length] at heq
  exact heq

/-- Under `KRWConjecture`, `krwIteratedTarget` violates any `c * Nat.log2 (n + 2) + d` De Morgan
formula depth bound at an explicit slice length `N(t)`. -/
theorem krw_conjecture_implies_superlog_depth (hKRW : KRWConjecture) :
    ∀ c d : Nat, ∃ (n : Nat),
      ∀ φ : DeMorganFormula n,
        (∀ x : Word, x.length = n → φ.eval (wordAssignment x) = krwIteratedTarget x) →
        c * Nat.log2 (n + 2) + d < φ.depth := by
  rcases hKRW with ⟨C, hKRWC⟩
  intro c d
  let t : Nat := max 5 (4 * c + C + d + 10)
  let s : Nat := 2 ^ t
  have ht5 : 5 ≤ t := le_max_left _ _
  have hs32 : 32 ≤ s := by
    have hpow : 2 ^ 5 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht5
    simpa [s] using hpow
  have hspos : 0 < s := by omega
  have hclog : Nat.clog 2 (s + 1) + 5 < 2 ^ (s / 2) := clog_add_five_lt_two_pow_half s (by omega)
  let S : Nat := 2 ^ (s / 2)
  have heven : s = 2 * (s / 2) := by
    have h2 : s = 2 * 2 ^ (t - 1) := by
      dsimp only [s]
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    omega
  have hcap : S * (Nat.clog 2 (s + 1) + 5) < 2 ^ s := by
    have hhalf : s / 2 + s / 2 = s := by omega
    have hpow : 2 ^ (s / 2) * 2 ^ (s / 2) = 2 ^ s := by
      rw [← Nat.pow_add, hhalf]
    calc
      S * (Nat.clog 2 (s + 1) + 5) < S * 2 ^ (s / 2) :=
        Nat.mul_lt_mul_of_pos_left hclog (Nat.pow_pos (by decide))
      _ = 2 ^ s := hpow
  obtain ⟨g, hgHard⟩ := exists_hard_deMorgan_leafSize s S hcap
  have h1S : 1 ≤ S := Nat.pow_pos (by decide)
  have hgNC : NonConstant g := nonConstant_of_one_lt_leafSize (by omega)
  have hpowDepth : minDeMorganLeafSize g ≤ 2 ^ minDeMorganDepth g :=
    minDeMorganLeafSize_le_two_pow_depth g
  have hdg : s / 2 < minDeMorganDepth g := by
    by_contra hle
    have hle' : minDeMorganDepth g ≤ s / 2 := Nat.le_of_not_lt hle
    have h2 : 2 ^ minDeMorganDepth g ≤ 2 ^ (s / 2) := Nat.pow_le_pow_right (by decide) hle'
    dsimp only [S] at hgHard
    omega
  have hiter := krw_iterated_depth_lower_bound hspos hKRWC g hgNC t
  let N : Nat := (encodeKRWPrefix s t (truthTableWord g)).length + treePow s t
  refine ⟨N, fun φ hφ => ?_⟩
  have hsubD : minDeMorganDepth (iterTreeComp g t) ≤ φ.depth :=
    krw_formula_restrict hspos g φ hφ
  have h2n : ∀ n : Nat, 2 ≤ n → 2 * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
        rcases show n = 1 ∨ 2 ≤ n by omega with rfl | hn2
        · decide
        · have := ih hn2; rw [Nat.pow_succ]; omega
  have hsq : t * t ≤ 2 ^ t := sq_le_two_pow t (by omega)
  have htpow : 2 * t ≤ s := h2n t (by omega)
  have h2s : 2 * s ≤ 2 ^ s := h2n s (by omega)
  have htreePow_le : treePow s t ≤ 2 ^ s := by
    rw [treePow_eq_pow]
    dsimp only [s]
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hsq
  have hN_len : N = 2 * s + 2 * t + 2 * 2 ^ s + treePow s t + 3 :=
    krw_slice_length s t g
  have hN_lt : N + 2 < 2 ^ (s + 4) := by
    have h8 : 2 ^ (s + 4) = 16 * 2 ^ s := by
      rw [Nat.pow_add, show (2 ^ 4 : Nat) = 16 by decide, Nat.mul_comm]
    omega
  have hlog_lt : Nat.log2 (N + 2) < s + 4 :=
    (Nat.log2_lt (by omega)).mpr hN_lt
  by_contra hle
  have hle' : φ.depth ≤ c * Nat.log2 (N + 2) + d := Nat.le_of_not_lt hle
  have hlog_le : Nat.log2 (N + 2) ≤ s + 3 := by omega
  have hphi_le : φ.depth ≤ c * (s + 3) + d := by
    have hmul : c * Nat.log2 (N + 2) ≤ c * (s + 3) := Nat.mul_le_mul_left c hlog_le
    omega
  have hth : t ≤ s / 2 := by omega
  have hlhs : t * (s / 2 + 1) ≤ t * minDeMorganDepth g := Nat.mul_le_mul_left t hdg
  have hlb : t * (s / 2 + 1) ≤ φ.depth + t * C := by omega
  exact krw_depth_arith_contradiction (le_max_right _ _) (by omega) heven hth hlb hphi_le

/-- Under `KRWConjecture`, the explicit polynomial-time language `krwIteratedTarget` does not belong
to `InNC1`. -/
theorem krw_conjecture_implies_target_not_inNC1 (hKRW : KRWConjecture) :
    ¬ InNC1 krwIteratedTarget := by
  intro hNC1
  obtain ⟨c, d, hbound⟩ := inNC1_implies_deMorgan_log_depth hNC1
  obtain ⟨n, hsuper⟩ := krw_conjecture_implies_superlog_depth hKRW c d
  obtain ⟨φ, hφd, hφev⟩ := hbound n
  have hlt := hsuper φ hφev
  omega

/-- Conditional separation `KRWConjecture → P ⊄ NC¹`: if `KRWConjecture` holds, then there exists
an explicit polynomial-time language (`krwIteratedTarget`) in `InBM_P` outside `InNC1`. -/
theorem krw_conjecture_implies_P_not_subseteq_NC1 (hKRW : KRWConjecture) :
    ∃ L : Word → Bool, InBM_P L ∧ ¬ InNC1 L :=
  ⟨krwIteratedTarget, krwIteratedTarget_in_BM_P, krw_conjecture_implies_target_not_inNC1 hKRW⟩

/-- Spira super-polynomial formula-size corollary: under `KRWConjecture`, no polynomial-leaf-size
`DeMorganFormula` family computes `krwIteratedTarget`. -/
theorem krw_conjecture_implies_superpoly_formula_size (hKRW : KRWConjecture) :
    ∀ (A k : Nat) (Φ : ∀ n : Nat, DeMorganFormula n),
      (∀ n : Nat, ∀ x : Word, x.length = n → (Φ n).eval (wordAssignment x) = krwIteratedTarget x) →
      ∃ n : Nat, A * (n + 2) ^ k < (Φ n).leafSize := by
  intro A k Φ hev
  by_contra hnot
  have hsz : ∀ n : Nat, (Φ n).leafSize ≤ A * (n + 2) ^ k := fun n => by
    by_contra hlt
    exact hnot ⟨n, Nat.lt_of_not_le hlt⟩
  exact krw_conjecture_implies_target_not_inNC1 hKRW (polyLeafSizeFn_implies_inNC1 Φ hsz hev)

end PNP.MultiplexorAndKRWToPNotInNC1
