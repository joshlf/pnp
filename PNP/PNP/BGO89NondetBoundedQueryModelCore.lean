/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HeytingFPBinaryBridge
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
# Nondeterministic Bounded-Query Oracle Machine Model and Adaptive-to-Parallel Collapse

This module establishes the concrete clocked oracle computation model and flagship collapse
theorems for Richard Beigel, William I. Gasarch, and James C. Owings (1989),
*"Nondeterministic bounded query reducibilities"*, *Annals of Pure and Applied Logic*
**41**(2):107–118 (`doi:10.1016/0168-0072(89)90010-9`).

## Main Components

1. **Concrete Clocked Programs (`Section 1`):**
   Defines `ClockedProg` directly over `PNP.HeytingRefutationLattice.WordExpr` in the pure
   functional fragment `IsCoreWordExpr` with explicit polynomial fuel `coeff * (|x| + 1) ^ deg`,
   bidirectionally equivalent to physical clocked 3-symbol `BinaryMachine` transducers
   (`PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`), with unconditional polynomial
   output-length bounds (`ClockedProg.eval_length_le`) and prefix-free self-delimiting tuple and
   variable-length list codecs (`encodeTuple`, `tupleProj`, `decodeList`).
2. **Concrete Adaptive and Parallel Bounded-Query Oracle Machines (`Section 2`):**
   Defines deterministic and nondeterministic adaptive oracle machines (`DetOracleMach`,
   `NPOracleMach`) and strictly non-adaptive parallel oracle machines (`DetParOracleMach`,
   `NPParOracleMach`), together with the bounded-query classes `InPQuery` (`P^{A[k]}`),
   `InPParQuery` (`P^{A[k]}_{||}`), `InNPQuery` (`NP^{A[k]}`), `InNPParQuery` (`NP^{A[k]}_{||}`),
   and `InCoNPQuery` (`co-NP^{A[k]}`). Proves oracle-transcript agreement invariance, universal
   oracle-independent query-length bounds, `P^{A[0]} = P`, oracle-independence of `NP^{A[0]}`,
   and monotonicity in the query budget `k`.
3. **Bounded-Query Cardinality and Census Functions (`Section 3`):**
   Defines the `k`-fold characteristic tuple `charTuple` (`χ_k^A`), cardinality census
   `censusCount` (`C_k^A`), parity language `oddTupleLang` (`Odd_k^A`), conjunction language
   `andTupleLang` (`AND_k^A`), unbounded-arity disjunction `orListLang` (`OR_m^A`), and proves
   exact membership `Odd_k^A, AND_k^A ∈ P^{A[k]}_{||} ⊆ P^{A[k]} ⊆ NP^{A[k]}`.
4. **Flagship Theorem 1 (`bgo89_np_adaptive_eq_parallel`) and Deterministic Binary-Search
   Contrast (`Section 4`):**
   Proves the constructive guess-and-verify identity `∀ A k, NP^{A[k]} = NP^{A[k]}_{||}`
   (`bgo89_np_parallel_vs_adaptive`, `bgo89_np_adaptive_eq_parallel`), and contrasts it with the
   exponential deterministic adaptivity advantage: `k` adaptive deterministic queries to the
   census-threshold oracle `censusThreshOracle A` recover the full integer `C_{2^k - 1}^A` and
   decide `Odd_{2^k - 1}^A`, while `k` adaptive deterministic queries to the mind-change threshold
   oracle `mindChangeOracle A M` simulate any `P^{A[2^k - 1]}_{||}` machine
   (`bgo89_det_k_adaptive_simulates_2powk_minus_1_parallel`).
-/

set_option autoImplicit false

namespace PNP.BGO89

open PNP.HeytingRefutationLattice (Word WordExpr IsClosed evalExpr evalExpr_rem_and_len
  encodeExpr decodeExpr decodeExpr_encodeExpr pairWord unpairWord fstWord sndWord
  pairWord_length fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le
  nat_pow_pos)
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Concrete Clocked Programs, `InP` Combinators, and Tuple/List Codecs -/

/-- Boolean oracle mapping binary words to Boolean membership answers. -/
abbrev Oracle := Word → Bool

/-- Decision language over binary words (`List Bool`). -/
abbrev Lang := Word → Bool

/-- Concrete polynomial-time decidability: `L` lies in `InP` iff its 1-bit indicator
`fun x => [L x]` lies in `CorePolyTimeFn` (equivalently `BMPolyTimeFn`). -/
def InP (L : Lang) : Prop :=
  CorePolyTimeFn (fun x => [L x])

/-- Exact equivalence between `InP L` and physical clocked `BinaryMachine` transducer
computability `BMPolyTimeFn (fun x => [L x])`. -/
theorem inP_iff_bmPolyTimeFn (L : Lang) :
    InP L ↔ BMPolyTimeFn (fun x => [L x]) :=
  corePolyTimeFn_iff_bmPolyTimeFn (fun x => [L x])

/-- Concrete clocked functional program in the pure `IsCoreWordExpr` fragment of `WordExpr`,
equipped with an explicit polynomial step/length budget `coeff * (|x| + 1) ^ deg` that
terminates on every input word. -/
structure ClockedProg where
  -- Underlying closed `WordExpr` AST.
  expr : WordExpr
  -- Free-variable closure proof (`idx < 1`).
  closed : IsClosed 1 expr = true
  -- Membership in the pure functional fragment (no external-VM escape hatches).
  isCore : IsCoreWordExpr expr = true
  -- Leading coefficient of the polynomial fuel bound.
  coeff : Nat
  -- Degree of the polynomial fuel bound.
  deg : Nat
  -- Totality of clocked evaluation within `coeff * (|x| + 1) ^ deg` fuel on every input.
  total : ∀ x : Word, ∃ v r, evalExpr (coeff * (x.length + 1) ^ deg) [x] expr = some (v, r)

/-- Executable fuel budget of a `ClockedProg` on input length `n`. -/
def ClockedProg.fuelAt (p : ClockedProg) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Executable evaluation of a `ClockedProg` on input word `x`. -/
def ClockedProg.eval (p : ClockedProg) (x : Word) : Word :=
  match evalExpr (p.fuelAt x.length) [x] p.expr with
  | some (v, _) => v
  | none => []

/-- Monotonicity of `ClockedProg.fuelAt` in the input length. -/
theorem ClockedProg.fuelAt_mono (p : ClockedProg) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    p.fuelAt n₁ ≤ p.fuelAt n₂ :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- Every `ClockedProg` has an explicit polynomial output-length bound `p.fuelAt x.length`. -/
theorem ClockedProg.eval_length_le (p : ClockedProg) (x : Word) :
    (p.eval x).length ≤ p.fuelAt x.length := by
  unfold ClockedProg.eval
  rcases h : evalExpr (p.fuelAt x.length) [x] p.expr with _ | ⟨v, r⟩
  · simp
  · dsimp only
    have hrem := evalExpr_rem_and_len (p.fuelAt x.length) [x] p.expr v r h
    omega

/-- Monotone output-length bound for `ClockedProg.eval` given an upper bound on input length. -/
theorem ClockedProg.eval_length_le_of_le (p : ClockedProg) {x : Word} {n : Nat}
    (hx : x.length ≤ n) : (p.eval x).length ≤ p.fuelAt n :=
  le_trans (p.eval_length_le x) (p.fuelAt_mono hx)

/-- Every `ClockedProg` computes a `CorePolyTimeFn`. -/
theorem ClockedProg.corePolyTimeFn (p : ClockedProg) : CorePolyTimeFn p.eval := by
  refine ⟨⟨⟨p.expr, p.closed, p.coeff, p.deg, fun x => ?_⟩, p.isCore⟩⟩
  rcases p.total x with ⟨v, r, h⟩
  refine ⟨r, ?_⟩
  have hev : p.eval x = v := by simp [ClockedProg.eval, ClockedProg.fuelAt, h]
  rw [hev]
  exact h

/-- Every `ClockedProg` is bidirectionally realized by a physical clocked `BinaryMachine`
transducer (`BMPolyTimeFn`). -/
theorem ClockedProg.bmPolyTimeFn (p : ClockedProg) : BMPolyTimeFn p.eval :=
  (corePolyTimeFn_iff_bmPolyTimeFn p.eval).mp p.corePolyTimeFn

/-- Every `CorePolyTimeFn` is realized verbatim by a concrete `ClockedProg`. -/
theorem ClockedProg.ofCorePolyTimeFn {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ p : ClockedProg, ∀ x : Word, p.eval x = f x := by
  rcases hf with ⟨w⟩
  refine ⟨⟨w.prog, w.closed, w.core, w.coeff, w.deg, fun x => ?_⟩, fun x => ?_⟩
  · rcases w.spec x with ⟨r, hr⟩
    exact ⟨f x, r, hr⟩
  · rcases w.spec x with ⟨r, hr⟩
    simp [ClockedProg.eval, ClockedProg.fuelAt, hr]

/-- Every physical clocked `BinaryMachine` transducer (`BMPolyTimeFn`) is realized verbatim by a
concrete `ClockedProg`. -/
theorem ClockedProg.ofBMPolyTimeFn {f : Word → Word} (hf : BMPolyTimeFn f) :
    ∃ p : ClockedProg, ∀ x : Word, p.eval x = f x :=
  ClockedProg.ofCorePolyTimeFn ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)

/-- Extensionality for `InP`. -/
theorem inP_of_eq {L₁ L₂ : Lang} (h₁ : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ :=
  h₁.of_eq fun x => congrArg (fun b => [b]) (heq x)

/-- Constant Boolean languages belong to `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  core_const [b]

/-- `InP` is closed under precomposition with any `CorePolyTimeFn`. -/
theorem inP_comp {L : Lang} {f : Word → Word} (hL : InP L) (hf : CorePolyTimeFn f) :
    InP (fun x => L (f x)) :=
  core_comp hL hf

/-- `InP` is closed under Boolean negation. -/
theorem inP_not {L : Lang} (hL : InP L) : InP (fun x => !L x) := by
  refine (core_iteBool hL (core_const [false]) (core_const [true])).of_eq fun x => ?_
  cases h : L x <;> simp [h]

/-- `InP` is closed under Boolean conjunction. -/
theorem inP_and {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) := by
  refine (core_iteBool h₁ h₂ (core_const [false])).of_eq fun x => ?_
  cases h : L₁ x <;> simp [h]

/-- `InP` is closed under Boolean disjunction. -/
theorem inP_or {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) := by
  refine (core_iteBool h₁ (core_const [true]) h₂).of_eq fun x => ?_
  cases h : L₁ x <;> simp [h]

/-- `InP` is closed under Boolean exclusive-or. -/
theorem inP_xor {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => xor (L₁ x) (L₂ x)) := by
  refine (core_iteBool h₁ (inP_not h₂) h₂).of_eq fun x => ?_
  cases h1 : L₁ x <;> cases h2 : L₂ x <;> simp [h1, h2]

/-- `InP` is closed under conditional branching on an `InP` guard. -/
theorem inP_ite {P L₁ L₂ : Lang} (hP : InP P) (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => if P x then L₁ x else L₂ x) := by
  refine (core_iteBool hP h₁ h₂).of_eq fun x => ?_
  cases h : P x <;> simp [h]

/-- Reading `headD false` of a `CorePolyTimeFn` output lies in `InP`. -/
theorem inP_headD_false {f : Word → Word} (hf : CorePolyTimeFn f) :
    InP (fun x => (f x).headD false) := by
  refine (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq
    fun x => ?_
  cases h : f x with
  | nil => simp [h]
  | cons b _ => cases b <;> simp [h]

/-- Emptiness testing of a `CorePolyTimeFn` output lies in `InP`. -/
theorem inP_isEmpty {f : Word → Word} (hf : CorePolyTimeFn f) :
    InP (fun x => (f x).isEmpty) :=
  core_isNil_of hf

/-- Exact word equality of two `CorePolyTimeFn` outputs lies in `InP`. -/
theorem inP_eq_word {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => f x == g x) :=
  core_eq hf hg

/-- Testing membership in a fixed finite list of constant words lies in `InP`. -/
theorem inP_mem_const_words {f : Word → Word} (hf : CorePolyTimeFn f) (words : List Word) :
    InP (fun x => decide (f x ∈ words)) := by
  induction words with
  | nil =>
      refine inP_of_eq (inP_const false) fun _ => by simp
  | cons u us ih =>
      refine inP_of_eq (inP_or (inP_eq_word hf (core_const u)) ih) fun x => ?_
      apply Bool.eq_iff_iff.mpr
      simp [List.mem_cons]

/-- Reading the `i`-th bit (defaulting to `false`) of a `CorePolyTimeFn` output for fixed `i`
lies in `InP`. -/
theorem inP_getD_bit {f : Word → Word} (hf : CorePolyTimeFn f) (i : Nat) :
    InP (fun x => (f x).getD i false) := by
  induction i generalizing f with
  | zero =>
      refine inP_of_eq (inP_headD_false hf) fun x => ?_
      cases f x <;> rfl
  | succ i ih =>
      refine inP_of_eq (ih (core_tailW_of hf)) fun x => ?_
      cases f x <;> simp

/-- Unary length comparison `a.length ≤ b.length` computed by bit-peeling `b` along `a`. -/
def leLen (a b : Word) : Bool :=
  decide (a.length ≤ b.length)

private def leLenStep (_ : Bool) (acc _ : Word) : Word :=
  let ok := (fstWord acc).headD false
  let rem := sndWord acc
  if ok then
    if rem.isEmpty then pairWord [false] []
    else pairWord [true] rem.tail
  else acc

private theorem leLenStep_core :
    CorePolyTimeFn (fun p =>
      leLenStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hok : InP (fun p => (fstWord (fstWord (sndWord p))).headD false) :=
    inP_headD_false (core_fst_of hacc)
  have hrem : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) := core_snd_of hacc
  refine (core_iteBool hok
    (core_iteBool (inP_isEmpty hrem) (core_const (pairWord [false] []))
      (core_pair (core_const [true]) (core_tailW_of hrem)))
    hacc).of_eq fun p => ?_
  rfl

private theorem foldl_leLenStep_false (xs rem u : Word) :
    xs.foldl (fun a b => leLenStep b a u) (pairWord [false] rem) = pairWord [false] rem := by
  induction xs with
  | nil => rfl
  | cons _ bs ih =>
      simp only [List.foldl_cons, leLenStep, fstWord_pairWord, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte]
      exact ih

private theorem foldl_leLenStep (xs rem u : Word) :
    (fstWord (xs.foldl (fun a b => leLenStep b a u) (pairWord [true] rem))).headD false =
      decide (xs.length ≤ rem.length) := by
  induction xs generalizing rem with
  | nil => simp
  | cons b0 bs ih =>
      rw [List.foldl_cons]
      have hstep : leLenStep b0 (pairWord [true] rem) u =
          if rem.isEmpty then pairWord [false] [] else pairWord [true] rem.tail := by
        simp [leLenStep]
      rw [hstep]
      cases rem with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, foldl_leLenStep_false, fstWord_pairWord,
            List.headD_cons, List.length_cons, List.length_nil]
          rfl
      | cons _ rs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
            List.length_cons]
          rw [ih rs]
          simp

/-- Length comparison `decide ((f x).length ≤ (g x).length)` lies in `InP`. -/
theorem inP_leLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => decide ((f x).length ≤ (g x).length)) := by
  rcases hg with ⟨wg⟩
  have hloop := core_loopBits_bounded hf (core_pair (core_const [true]) ⟨wg⟩) leLenStep_core
    (fun u acc => ∃ ok rem, acc = pairWord [ok] rem ∧ rem.length ≤ (g u).length)
    (wg.coeff + 4) wg.deg
    (fun u => ⟨true, g u, rfl, le_rfl⟩)
    (fun u _ acc ⟨ok, rem, hacc, hrem⟩ => by
      subst hacc
      have hgl := wg.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wg.deg := nat_pow_pos (Nat.succ_pos _) wg.deg
      refine ⟨by rw [pairWord_length, List.length_singleton, Nat.add_mul]; omega, ?_⟩
      cases ok with
      | false =>
          exact ⟨false, rem, by
            simp only [leLenStep, fstWord_pairWord, List.headD_cons, Bool.false_eq_true,
              ↓reduceIte], hrem⟩
      | true =>
          cases rem with
          | nil =>
              exact ⟨false, [], by
                simp only [leLenStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  ↓reduceIte, List.isEmpty_nil], Nat.zero_le _⟩
          | cons _ rs =>
              exact ⟨true, rs, by
                simp only [leLenStep, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, List.tail_cons],
                by simp only [List.length_cons] at hrem; omega⟩)
  exact inP_of_eq (inP_headD_false (core_fst_of hloop)) fun x => foldl_leLenStep (f x) (g x) x

/-- Length equality `decide ((f x).length = (g x).length)` lies in `InP`. -/
theorem inP_eqLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    InP (fun x => decide ((f x).length = (g x).length)) := by
  refine inP_of_eq (inP_and (inP_leLen hf hg) (inP_leLen hg hf)) fun x => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Comparing `(f x).length` against a polynomial bound `c * ((g x).length + 1) ^ d` lies in
`InP`. -/
theorem inP_len_le_poly {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g)
    (c d : Nat) :
    InP (fun x => decide ((f x).length ≤ c * ((g x).length + 1) ^ d)) := by
  have hbud : CorePolyTimeFn (fun x => List.replicate (c * ((g x).length + 1) ^ d) true) :=
    core_comp (core_polyBudget c d) hg
  refine inP_of_eq (inP_leLen hf hbud) fun x => ?_
  simp

/-- Comparing `(f x).length` against a fixed constant `r` lies in `InP`. -/
theorem inP_len_eq_const {f : Word → Word} (hf : CorePolyTimeFn f) (r : Nat) :
    InP (fun x => decide ((f x).length = r)) := by
  refine inP_of_eq (inP_eqLen hf (core_const (List.replicate r false))) fun x => ?_
  simp

/-- Self-delimiting right-nested tuple encoding of a finite list of words. -/
def encodeTuple : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeTuple ws)

/-- Total projection of the `i`-th component of a right-nested tuple word, defaulting to `[]`. -/
def tupleProj : Nat → Word → Word
  | 0, z => fstWord z
  | i + 1, z => tupleProj i (sndWord z)

/-- `tupleProj i` extracts the `i`-th element of `encodeTuple ws` (or `[]` out of bounds). -/
@[simp] theorem tupleProj_encodeTuple (i : Nat) (ws : List Word) :
    tupleProj i (encodeTuple ws) = ws.getD i [] := by
  induction i generalizing ws with
  | zero =>
      cases ws with
      | nil => rfl
      | cons w ws => simp [tupleProj, encodeTuple]
  | succ i ih =>
      cases ws with
      | nil =>
          have hsnd : sndWord [] = [] := rfl
          simp only [encodeTuple, tupleProj, hsnd]
          simpa [encodeTuple] using ih []
      | cons w ws =>
          simp only [encodeTuple, tupleProj, sndWord_pairWord, List.getD_cons_succ]
          exact ih ws

/-- For any fixed index `i`, `tupleProj i` belongs to `CorePolyTimeFn`. -/
theorem core_tupleProj (i : Nat) : CorePolyTimeFn (tupleProj i) := by
  induction i with
  | zero => exact core_fst
  | succ i ih => exact (core_comp ih core_snd).of_eq fun _ => rfl

/-- Composing `tupleProj i` with a `CorePolyTimeFn` stays in `CorePolyTimeFn`. -/
theorem core_tupleProj_of {f : Word → Word} (hf : CorePolyTimeFn f) (i : Nat) :
    CorePolyTimeFn (fun x => tupleProj i (f x)) :=
  core_comp (core_tupleProj i) hf

/-- Decoding a variable-length right-nested tuple word with fuel `fuel`. -/
def decodeList : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, z => if z.isEmpty then [] else fstWord z :: decodeList fuel (sndWord z)

/-- `decodeList` recovers `ws` verbatim from `encodeTuple ws` whenever `fuel ≥ (encodeTuple ws).length`. -/
theorem decodeList_encodeTuple :
    ∀ (ws : List Word) (fuel : Nat), (encodeTuple ws).length ≤ fuel →
      decodeList fuel (encodeTuple ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | w :: ws, 0, h => by
      simp only [encodeTuple, pairWord_length] at h
      omega
  | w :: ws, fuel + 1, h => by
      have hne : (pairWord w (encodeTuple ws)).isEmpty = false := by
        have hpos : 0 < (pairWord w (encodeTuple ws)).length := by
          rw [pairWord_length]; omega
        cases hp : pairWord w (encodeTuple ws) with
        | nil => rw [hp] at hpos; cases hpos
        | cons _ _ => rfl
      have hle : (encodeTuple ws).length ≤ fuel := by
        simp only [encodeTuple, pairWord_length] at h
        omega
      simp only [encodeTuple, decodeList, hne, Bool.false_eq_true, ↓reduceIte,
        fstWord_pairWord, sndWord_pairWord]
      exact congrArg (w :: ·) (decodeList_encodeTuple ws fuel hle)

/-- `decodeList (encodeTuple ws).length (encodeTuple ws) = ws`. -/
@[simp] theorem decodeList_encodeTuple_self (ws : List Word) :
    decodeList (encodeTuple ws).length (encodeTuple ws) = ws :=
  decodeList_encodeTuple ws (encodeTuple ws).length le_rfl

/-- Every word decoded by `decodeList fuel z` has length at most `z.length`. -/
theorem mem_decodeList_length_le :
    ∀ (fuel : Nat) (z w : Word), w ∈ decodeList fuel z → w.length ≤ z.length
  | 0, _, _, hw => by simp [decodeList] at hw
  | fuel + 1, z, w, hw => by
      unfold decodeList at hw
      split_ifs at hw with hempty
      · simp at hw
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | htail
        · exact fstWord_length_le z
        · exact le_trans (mem_decodeList_length_le fuel (sndWord z) w htail) (sndWord_length_le z)

private def memDecodeStep (_ : Bool) (acc target : Word) : Word :=
  let found := (fstWord acc).headD false
  let rem := sndWord acc
  if found then acc
  else if rem.isEmpty then acc
  else if fstWord rem == target then pairWord [true] []
  else pairWord [false] (sndWord rem)

private theorem memDecodeStep_core :
    CorePolyTimeFn (fun p =>
      memDecodeStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have htgt : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hfound : InP (fun p => (fstWord (fstWord (sndWord p))).headD false) :=
    inP_headD_false (core_fst_of hacc)
  have hrem : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) := core_snd_of hacc
  refine (core_iteBool hfound hacc
    (core_iteBool (inP_isEmpty hrem) hacc
      (core_iteBool (inP_eq_word (core_fst_of hrem) htgt)
        (core_const (pairWord [true] []))
        (core_pair (core_const [false]) (core_snd_of hrem))))).of_eq fun p => ?_
  rfl

private theorem foldl_memDecodeStep_true (xs rem target : Word) :
    xs.foldl (fun a b => memDecodeStep b a target) (pairWord [true] rem) =
      pairWord [true] rem := by
  induction xs with
  | nil => rfl
  | cons _ bs ih =>
      simp only [List.foldl_cons, memDecodeStep, fstWord_pairWord, List.headD_cons, ↓reduceIte]
      exact ih

private theorem foldl_memDecodeStep (xs rem target : Word) :
    (fstWord (xs.foldl (fun a b => memDecodeStep b a target) (pairWord [false] rem))).headD false =
      decide (target ∈ decodeList xs.length rem) := by
  induction xs generalizing rem with
  | nil => simp [decodeList]
  | cons b0 bs ih =>
      rw [List.foldl_cons]
      have hstep : memDecodeStep b0 (pairWord [false] rem) target =
          if rem.isEmpty then pairWord [false] rem
          else if fstWord rem == target then pairWord [true] []
          else pairWord [false] (sndWord rem) := by
        simp [memDecodeStep]
      rw [hstep]
      simp only [List.length_cons, decodeList]
      cases he : rem.isEmpty with
      | true =>
          simp only [↓reduceIte, List.not_mem_nil, decide_false]
          have hnil : ∀ ys : Word,
              (fstWord (ys.foldl (fun a b => memDecodeStep b a target)
                (pairWord [false] rem))).headD false = false := by
            intro ys
            induction ys with
            | nil => simp
            | cons b1 zs ihz =>
                rw [List.foldl_cons]
                have hs : memDecodeStep b1 (pairWord [false] rem) target = pairWord [false] rem := by
                  simp [memDecodeStep, he]
                rw [hs]
                exact ihz
          exact hnil bs
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          by_cases hhit : fstWord rem = target
          · simp only [hhit, beq_self_eq_true, ↓reduceIte]
            rw [foldl_memDecodeStep_true]
            simp
          · have hneq : (fstWord rem == target) = false := beq_false_of_ne hhit
            have hneq' : target ≠ fstWord rem := fun h => hhit h.symm
            simp only [hneq, Bool.false_eq_true, ↓reduceIte, hneq', false_or]
            exact ih (sndWord rem)

/-- Checking membership `w ∈ decodeList z.length z` in a variable-length right-nested tuple word
belongs to `InP` (over pairs `pairWord z w`). -/
theorem inP_mem_decodeList {fz fw : Word → Word} (hfz : CorePolyTimeFn fz)
    (hfw : CorePolyTimeFn fw) :
    InP (fun x => decide (fw x ∈ decodeList (fz x).length (fz x))) := by
  have hbase : InP (fun p => decide (sndWord p ∈ decodeList (fstWord p).length (fstWord p))) := by
    let stepPair : Bool → Word → Word → Word := fun b acc u => memDecodeStep b acc (sndWord u)
    have hstepPair : CorePolyTimeFn (fun p =>
        stepPair ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_comp memDecodeStep_core
        (core_pair core_fst (core_pair (core_fst_of core_snd) (core_snd_of (core_snd_of core_snd))))).of_eq
        fun p => by simp [stepPair]
    have hloop := core_loopBits_bounded core_fst
      (core_pair (core_const [false]) core_fst) hstepPair
      (fun u acc => ∃ found rem, acc = pairWord [found] rem ∧ rem.length ≤ (fstWord u).length)
      3 1
      (fun u => ⟨false, fstWord u, rfl, le_rfl⟩)
      (fun u _ acc ⟨found, rem, hacc, hrem⟩ => by
        subst hacc
        have hfl := fstWord_length_le u
        refine ⟨by rw [pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
        cases found with
        | true =>
            exact ⟨true, rem, by
              simp only [stepPair, memDecodeStep, fstWord_pairWord, List.headD_cons, ↓reduceIte],
              hrem⟩
        | false =>
            by_cases he : rem.isEmpty
            · exact ⟨false, rem, by
                simp only [stepPair, memDecodeStep, fstWord_pairWord, sndWord_pairWord,
                  List.headD_cons, Bool.false_eq_true, ↓reduceIte, he], hrem⟩
            · by_cases hhit : fstWord rem == sndWord u
              · exact ⟨true, [], by
                  simp only [stepPair, memDecodeStep, fstWord_pairWord, sndWord_pairWord,
                    List.headD_cons, Bool.false_eq_true, ↓reduceIte, he, hhit], Nat.zero_le _⟩
              · exact ⟨false, sndWord rem, by
                  simp only [stepPair, memDecodeStep, fstWord_pairWord, sndWord_pairWord,
                    List.headD_cons, Bool.false_eq_true, ↓reduceIte, he, hhit],
                  le_trans (sndWord_length_le rem) hrem⟩)
    exact inP_of_eq (inP_headD_false (core_fst_of hloop)) fun p =>
      foldl_memDecodeStep (fstWord p) (fstWord p) (sndWord p)
  refine inP_of_eq (inP_comp hbase (core_pair hfz hfw)) fun x => ?_
  simp

/-! ## Section 2: Concrete Adaptive and Parallel Bounded-Query Oracle Machines -/

/-- Concrete clocked deterministic adaptive oracle machine: maintains a working state word via
`initProg`, issues adaptive queries via `queryProg`, updates state on oracle answers via
`stepProg`, and outputs a final decision bit via `outProg`. -/
structure DetOracleMach where
  -- Initial state constructor `x ↦ s_0`.
  initProg : ClockedProg
  -- Query constructor `pairWord x s_r ↦ q_r`.
  queryProg : ClockedProg
  -- Transition function `pairWord (pairWord x s_r) [A q_r] ↦ s_{r+1}`.
  stepProg : ClockedProg
  -- Output decider `pairWord x s_k ↦ [decision]`.
  outProg : ClockedProg

/-- Working state of `M : DetOracleMach` on oracle `A` and input `x` after `r` adaptive
queries. -/
def DetOracleMach.runState (M : DetOracleMach) (A : Oracle) (x : Word) : Nat → Word
  | 0 => M.initProg.eval x
  | r + 1 =>
      let s := M.runState A x r
      let q := M.queryProg.eval (pairWord x s)
      M.stepProg.eval (pairWord (pairWord x s) [A q])

/-- Chronological list of the `r` adaptive oracle queries issued by `M` on oracle `A` and input
`x`. -/
def DetOracleMach.queries (M : DetOracleMach) (A : Oracle) (x : Word) : Nat → List Word
  | 0 => []
  | r + 1 =>
      let s := M.runState A x r
      let q := M.queryProg.eval (pairWord x s)
      M.queries A x r ++ [q]

/-- Boolean decision output of `M : DetOracleMach` with budget `k` adaptive queries to `A`. -/
def DetOracleMach.run (M : DetOracleMach) (A : Oracle) (k : Nat) (x : Word) : Bool :=
  (M.outProg.eval (pairWord x (M.runState A x k))).headD false

/-- A `k`-query adaptive run records exactly `k` queries in its transcript. -/
@[simp] theorem DetOracleMach.queries_length (M : DetOracleMach) (A : Oracle) (x : Word)
    (k : Nat) : (M.queries A x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [DetOracleMach.queries, ih]

/-- Oracle agreement on the queried transcript preserves `runState`, `queries`, and `run`. -/
theorem DetOracleMach.runState_and_queries_congr (M : DetOracleMach) {A B : Oracle} {x : Word}
    {k : Nat} (h : ∀ q ∈ M.queries A x k, B q = A q) :
    M.runState B x k = M.runState A x k ∧ M.queries B x k = M.queries A x k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have hpre : ∀ q ∈ M.queries A x k, B q = A q := fun q hq =>
        h q (by simp [DetOracleMach.queries, hq])
      obtain ⟨hs, hqs⟩ := ih hpre
      have hqcur : B (M.queryProg.eval (pairWord x (M.runState A x k))) =
          A (M.queryProg.eval (pairWord x (M.runState A x k))) :=
        h _ (by simp [DetOracleMach.queries])
      constructor
      · simp only [DetOracleMach.runState, hs, hqcur]
      · simp only [DetOracleMach.queries, hs, hqs]

/-- Oracle agreement on the `k`-query transcript preserves the Boolean output of `M.run`. -/
theorem DetOracleMach.run_congr_on_queries (M : DetOracleMach) {A B : Oracle} {x : Word}
    {k : Nat} (h : ∀ q ∈ M.queries A x k, B q = A q) :
    M.run B k x = M.run A k x := by
  simp only [DetOracleMach.run, (M.runState_and_queries_congr h).1]

/-- Explicit oracle-independent upper bound on `(M.runState A x r).length` as a function of
`r` and `n ≥ x.length`. -/
def DetOracleMach.stateLenBound (M : DetOracleMach) : Nat → Nat → Nat
  | 0, n => M.initProg.fuelAt n
  | r + 1, n =>
      let sb := M.stateLenBound r n
      M.stepProg.fuelAt (2 * (2 * n + sb + 1) + 2)

/-- Explicit oracle-independent upper bound on the length of every query in `M.queries A x k`
when `x.length ≤ n`. -/
def DetOracleMach.queryLenBound (M : DetOracleMach) : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, n =>
      max (M.queryLenBound r n) (M.queryProg.fuelAt (2 * n + M.stateLenBound r n + 1))

/-- Monotonicity of `DetOracleMach.stateLenBound` in the input-length upper bound `n`. -/
theorem DetOracleMach.stateLenBound_mono (M : DetOracleMach) (r : Nat) {n₁ n₂ : Nat}
    (h : n₁ ≤ n₂) : M.stateLenBound r n₁ ≤ M.stateLenBound r n₂ := by
  induction r with
  | zero => exact M.initProg.fuelAt_mono h
  | succ r ih =>
      exact M.stepProg.fuelAt_mono (by omega)

/-- Monotonicity of `DetOracleMach.queryLenBound` in the input-length upper bound `n`. -/
theorem DetOracleMach.queryLenBound_mono (M : DetOracleMach) (k : Nat) {n₁ n₂ : Nat}
    (h : n₁ ≤ n₂) : M.queryLenBound k n₁ ≤ M.queryLenBound k n₂ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have hs := M.stateLenBound_mono k h
      exact max_le_max ih (M.queryProg.fuelAt_mono (by omega))

/-- Every intermediate state `M.runState A x r` respects `M.stateLenBound r n` for any `n ≥ |x|`,
uniformly across all oracles `A`. -/
theorem DetOracleMach.runState_length_le (M : DetOracleMach) (A : Oracle) {x : Word} {n : Nat}
    (hx : x.length ≤ n) (r : Nat) :
    (M.runState A x r).length ≤ M.stateLenBound r n := by
  induction r with
  | zero => exact M.initProg.eval_length_le_of_le hx
  | succ r ih =>
      refine M.stepProg.eval_length_le_of_le ?_
      simp only [pairWord_length, List.length_singleton]
      omega

/-- Every query issued in `M.queries A x k` has length at most `M.queryLenBound k n` for any
`n ≥ |x|`, uniformly across all oracles `A`. -/
theorem DetOracleMach.queries_length_le (M : DetOracleMach) (A : Oracle) {x : Word} {n : Nat}
    (hx : x.length ≤ n) (k : Nat) :
    ∀ q ∈ M.queries A x k, q.length ≤ M.queryLenBound k n := by
  induction k with
  | zero => intro q hq; simp [DetOracleMach.queries] at hq
  | succ k ih =>
      intro q hq
      simp only [DetOracleMach.queries, List.mem_append, List.mem_singleton] at hq
      rcases hq with hpre | rfl
      · exact le_trans (ih q hpre) (le_max_left _ _)
      · refine le_trans (M.queryProg.eval_length_le_of_le ?_) (le_max_right _ _)
        have hs := M.runState_length_le A hx k
        simp only [pairWord_length]
        omega

/-- If two oracles agree on all strings of length at most `M.queryLenBound k x.length`, then
`M.run` produces the exact same Boolean output on `x`. -/
theorem DetOracleMach.run_congr_below (M : DetOracleMach) {A B : Oracle} {x : Word} {k : Nat}
    (h : ∀ q : Word, q.length ≤ M.queryLenBound k x.length → B q = A q) :
    M.run B k x = M.run A k x :=
  M.run_congr_on_queries fun q hq => h q (M.queries_length_le A le_rfl k q hq)

/-- Concrete clocked nondeterministic adaptive oracle machine: pairs a deterministic adaptive
verifier `mach : DetOracleMach` with an explicit polynomial witness-length bound
`witCoeff * (|x| + 1) ^ witDeg`. -/
structure NPOracleMach where
  -- Deterministic adaptive oracle verifier operating on `pairWord x w`.
  mach : DetOracleMach
  -- Leading coefficient of the polynomial witness-length bound.
  witCoeff : Nat
  -- Degree of the polynomial witness-length bound.
  witDeg : Nat

/-- Polynomial witness-length bound of `M : NPOracleMach` on input length `n`. -/
def NPOracleMach.witBound (M : NPOracleMach) (n : Nat) : Nat :=
  M.witCoeff * (n + 1) ^ M.witDeg

/-- Witness-acceptance predicate: `w` is within `M.witBound x.length` and `M.mach` accepts
`pairWord x w` within `k` adaptive queries to `A`. -/
def NPOracleMach.acceptsWitness (M : NPOracleMach) (A : Oracle) (k : Nat) (x w : Word) : Prop :=
  w.length ≤ M.witBound x.length ∧ M.mach.run A k (pairWord x w) = true

/-- Nondeterministic acceptance predicate of `M : NPOracleMach` with `k` adaptive queries to `A`. -/
def NPOracleMach.accepts (M : NPOracleMach) (A : Oracle) (k : Nat) (x : Word) : Prop :=
  ∃ w : Word, M.acceptsWitness A k x w

/-- Universal oracle- and witness-independent upper bound on the length of any query asked by `M`
on input length `n` along any admissible witness path. -/
def NPOracleMach.queryLenBound (M : NPOracleMach) (k n : Nat) : Nat :=
  M.mach.queryLenBound k (2 * n + M.witBound n + 1)

/-- Every query issued along an admissible witness path `w` of `M` on `x` has length at most
`M.queryLenBound k x.length`. -/
theorem NPOracleMach.queries_length_le (M : NPOracleMach) (A : Oracle) (k : Nat)
    {x w : Word} (hw : w.length ≤ M.witBound x.length) :
    ∀ q ∈ M.mach.queries A (pairWord x w) k, q.length ≤ M.queryLenBound k x.length := by
  refine M.mach.queries_length_le A ?_ k
  rw [pairWord_length]
  omega

/-- If two oracles agree on all strings of length at most `M.queryLenBound k x.length`, then
`M.accepts A k x ↔ M.accepts B k x` across all admissible witness paths simultaneously. -/
theorem NPOracleMach.accepts_congr_below (M : NPOracleMach) {A B : Oracle} {k : Nat} {x : Word}
    (h : ∀ q : Word, q.length ≤ M.queryLenBound k x.length → B q = A q) :
    M.accepts A k x ↔ M.accepts B k x := by
  constructor <;> rintro ⟨w, hw, hrun⟩
  · refine ⟨w, hw, ?_⟩
    rw [M.mach.run_congr_on_queries fun q hq => h q (M.queries_length_le A k hw q hq)]
    exact hrun
  · refine ⟨w, hw, ?_⟩
    rw [M.mach.run_congr_on_queries fun q hq => (h q (M.queries_length_le B k hw q hq)).symm]
    exact hrun

/-- Concrete clocked deterministic non-adaptive (parallel) `k`-query oracle machine: computes all
`k` queries upfront without consulting the oracle, then evaluates `outProg` on `x` paired with
the `k`-bit oracle answer vector. -/
structure DetParOracleMach (k : Nat) where
  -- The `k` non-adaptive query-generating clocked programs.
  queryProgs : Fin k → ClockedProg
  -- Post-query decision program `pairWord x answers ↦ [decision]`.
  outProg : ClockedProg

/-- The `k` static queries generated by `M : DetParOracleMach k` on input `x`. -/
def DetParOracleMach.queries {k : Nat} (M : DetParOracleMach k) (x : Word) : Fin k → Word :=
  fun i => (M.queryProgs i).eval x

/-- The `k`-bit parallel oracle answer vector returned by `A` on `M.queries x`. -/
def DetParOracleMach.answers {k : Nat} (M : DetParOracleMach k) (A : Oracle) (x : Word) : Word :=
  List.ofFn (fun i : Fin k => A (M.queries x i))

/-- Boolean decision output of `M : DetParOracleMach k` under oracle `A`. -/
def DetParOracleMach.run {k : Nat} (M : DetParOracleMach k) (A : Oracle) (x : Word) : Bool :=
  (M.outProg.eval (pairWord x (M.answers A x))).headD false

/-- Oracle agreement on all `k` parallel queries preserves `DetParOracleMach.run`. -/
theorem DetParOracleMach.run_congr {k : Nat} (M : DetParOracleMach k) {A B : Oracle} {x : Word}
    (h : ∀ i : Fin k, B (M.queries x i) = A (M.queries x i)) :
    M.run B x = M.run A x := by
  unfold DetParOracleMach.run DetParOracleMach.answers
  have heq : (fun i : Fin k => B (M.queries x i)) = fun i : Fin k => A (M.queries x i) := funext h
  rw [heq]

/-- Concrete clocked nondeterministic non-adaptive (parallel) `k`-query oracle machine. -/
structure NPParOracleMach (k : Nat) where
  -- Deterministic parallel `k`-query verifier operating on `pairWord x w`.
  mach : DetParOracleMach k
  -- Leading coefficient of the polynomial witness-length bound.
  witCoeff : Nat
  -- Degree of the polynomial witness-length bound.
  witDeg : Nat

/-- Polynomial witness-length bound of `M : NPParOracleMach k` on input length `n`. -/
def NPParOracleMach.witBound {k : Nat} (M : NPParOracleMach k) (n : Nat) : Nat :=
  M.witCoeff * (n + 1) ^ M.witDeg

/-- Witness-acceptance predicate for `NPParOracleMach k`. -/
def NPParOracleMach.acceptsWitness {k : Nat} (M : NPParOracleMach k) (A : Oracle)
    (x w : Word) : Prop :=
  w.length ≤ M.witBound x.length ∧ M.mach.run A (pairWord x w) = true

/-- Nondeterministic acceptance predicate of `M : NPParOracleMach k`. -/
def NPParOracleMach.accepts {k : Nat} (M : NPParOracleMach k) (A : Oracle) (x : Word) : Prop :=
  ∃ w : Word, M.acceptsWitness A x w

/-- Deterministic `k`-adaptive bounded-query complexity class `P^{A[k]}`. -/
def InPQuery (A : Oracle) (k : Nat) (L : Lang) : Prop :=
  ∃ M : DetOracleMach, ∀ x : Word, M.run A k x = L x

/-- Deterministic `k`-parallel bounded-query complexity class `P^{A[k]}_{||}`. -/
def InPParQuery (A : Oracle) (k : Nat) (L : Lang) : Prop :=
  ∃ M : DetParOracleMach k, ∀ x : Word, M.run A x = L x

/-- Nondeterministic `k`-adaptive bounded-query complexity class `NP^{A[k]}`. -/
def InNPQuery (A : Oracle) (k : Nat) (L : Lang) : Prop :=
  ∃ M : NPOracleMach, ∀ x : Word, L x = true ↔ M.accepts A k x

/-- Nondeterministic `k`-parallel bounded-query complexity class `NP^{A[k]}_{||}`. -/
def InNPParQuery (A : Oracle) (k : Nat) (L : Lang) : Prop :=
  ∃ M : NPParOracleMach k, ∀ x : Word, L x = true ↔ M.accepts A x

/-- Co-nondeterministic `k`-adaptive bounded-query complexity class `co-NP^{A[k]}`. -/
def InCoNPQuery (A : Oracle) (k : Nat) (L : Lang) : Prop :=
  InNPQuery A k (fun x => !L x)

/-- Extensionality for `InPQuery`. -/
theorem inPQuery_of_eq {A : Oracle} {k : Nat} {L₁ L₂ : Lang}
    (h₁ : InPQuery A k L₁) (heq : ∀ x, L₁ x = L₂ x) : InPQuery A k L₂ := by
  rcases h₁ with ⟨M, hM⟩
  exact ⟨M, fun x => (hM x).trans (heq x)⟩

/-- Extensionality for `InPParQuery`. -/
theorem inPParQuery_of_eq {A : Oracle} {k : Nat} {L₁ L₂ : Lang}
    (h₁ : InPParQuery A k L₁) (heq : ∀ x, L₁ x = L₂ x) : InPParQuery A k L₂ := by
  rcases h₁ with ⟨M, hM⟩
  exact ⟨M, fun x => (hM x).trans (heq x)⟩

/-- Extensionality for `InNPQuery`. -/
theorem inNPQuery_of_eq {A : Oracle} {k : Nat} {L₁ L₂ : Lang}
    (h₁ : InNPQuery A k L₁) (heq : ∀ x, L₁ x = L₂ x) : InNPQuery A k L₂ := by
  rcases h₁ with ⟨M, hM⟩
  exact ⟨M, fun x => by rw [← heq x]; exact hM x⟩

/-- Exact identity `P^{A[0]} = P` for every oracle `A`. -/
theorem inP_iff_inPQuery_zero (A : Oracle) (L : Lang) :
    InP L ↔ InPQuery A 0 L := by
  constructor
  · intro hL
    obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn (core_const [])
    obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (core_comp hL core_fst)
    refine ⟨⟨pInit, pInit, pInit, pOut⟩, fun x => ?_⟩
    simp [DetOracleMach.run, DetOracleMach.runState, hpOut, fstWord_pairWord]
  · rintro ⟨M, hM⟩
    have hcomp : InP (fun x => (M.outProg.eval (pairWord x (M.initProg.eval x))).headD false) :=
      inP_headD_false (core_comp M.outProg.corePolyTimeFn
        (core_pair core_id M.initProg.corePolyTimeFn))
    exact inP_of_eq hcomp fun x => hM x

/-- Zero-query `NP^{A[0]}` is completely independent of the oracle `A`. -/
theorem inNPQuery_zero_oracle_indep (A B : Oracle) (L : Lang) :
    InNPQuery A 0 L ↔ InNPQuery B 0 L := by
  constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M, fun x => ?_⟩
  · simpa [NPOracleMach.accepts, NPOracleMach.acceptsWitness, DetOracleMach.run,
      DetOracleMach.runState] using hM x
  · simpa [NPOracleMach.accepts, NPOracleMach.acceptsWitness, DetOracleMach.run,
      DetOracleMach.runState] using hM x

/-- Inclusion `P^{A[k]} ⊆ NP^{A[k]}`: ignore a length-`0` witness and run the deterministic
machine directly. -/
theorem inPQuery_subset_inNPQuery {A : Oracle} {k : Nat} {L : Lang}
    (hL : InPQuery A k L) : InNPQuery A k L := by
  rcases hL with ⟨M, hM⟩
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.initProg.corePolyTimeFn core_fst)
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.queryProg.corePolyTimeFn (core_pair (core_fst_of core_fst) core_snd))
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.stepProg.corePolyTimeFn
      (core_pair (core_pair (core_fst_of (core_fst_of core_fst)) (core_snd_of core_fst)) core_snd))
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.outProg.corePolyTimeFn (core_pair (core_fst_of core_fst) core_snd))
  let M' : DetOracleMach := ⟨pInit, pQ, pStep, pOut⟩
  have hst : ∀ (x w : Word) (r : Nat),
      M'.runState A (pairWord x w) r = M.runState A x r := by
    intro x w r
    induction r with
    | zero => simp [M', DetOracleMach.runState, hpInit]
    | succ r ih =>
        simp only [M', DetOracleMach.runState, ih, hpQ, hpStep, fstWord_pairWord, sndWord_pairWord]
  refine ⟨⟨M', 0, 0⟩, fun x => ?_⟩
  constructor
  · intro hLx
    refine ⟨[], by simp [NPOracleMach.witBound], ?_⟩
    simp only [DetOracleMach.run, hst, M', hpOut, fstWord_pairWord, sndWord_pairWord]
    exact (hM x).trans hLx
  · rintro ⟨w, _, hrun⟩
    simp only [DetOracleMach.run, hst, M', hpOut, fstWord_pairWord, sndWord_pairWord] at hrun
    exact (hM x).symm.trans hrun

/-- Inclusion `P^{A[k]}_{||} ⊆ NP^{A[k]}_{||}`. -/
theorem inPParQuery_subset_inNPParQuery {A : Oracle} {k : Nat} {L : Lang}
    (hL : InPParQuery A k L) : InNPParQuery A k L := by
  rcases hL with ⟨M, hM⟩
  have hqs : ∀ i : Fin k, ∃ p : ClockedProg, ∀ z : Word, p.eval z = (M.queryProgs i).eval (fstWord z) :=
    fun i => ClockedProg.ofCorePolyTimeFn (core_comp (M.queryProgs i).corePolyTimeFn core_fst)
  let qProgs : Fin k → ClockedProg := fun i => Classical.choose (hqs i)
  have hqSpec : ∀ (i : Fin k) (z : Word), (qProgs i).eval z = (M.queryProgs i).eval (fstWord z) :=
    fun i => Classical.choose_spec (hqs i)
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.outProg.corePolyTimeFn (core_pair (core_fst_of core_fst) core_snd))
  let M' : DetParOracleMach k := ⟨qProgs, pOut⟩
  refine ⟨⟨M', 0, 0⟩, fun x => ?_⟩
  have hans : ∀ w : Word, M'.answers A (pairWord x w) = M.answers A x := by
    intro w
    simp [M', DetParOracleMach.answers, DetParOracleMach.queries, hqSpec]
  constructor
  · intro hLx
    refine ⟨[], by simp [NPParOracleMach.witBound], ?_⟩
    simp only [DetParOracleMach.run, hans, M', hpOut, fstWord_pairWord, sndWord_pairWord]
    exact (hM x).trans hLx
  · rintro ⟨w, _, hrun⟩
    simp only [DetParOracleMach.run, hans, M', hpOut, fstWord_pairWord, sndWord_pairWord] at hrun
    exact (hM x).symm.trans hrun

private theorem core_dispatch_fin {k : Nat} (progs : Fin k → ClockedProg) :
    CorePolyTimeFn (fun z : Word =>
      if h : (sndWord z).length < k then
        (progs ⟨(sndWord z).length, h⟩).eval (fstWord z)
      else []) := by
  induction k with
  | zero =>
      refine (core_const []).of_eq fun z => by simp
  | succ k ih =>
      let prev : Fin k → ClockedProg := fun i => progs i.castSucc
      have hprev := ih prev
      have hlast : CorePolyTimeFn (fun z : Word => (progs (Fin.last k)).eval (fstWord z)) :=
        core_comp (progs (Fin.last k)).corePolyTimeFn core_fst
      refine (core_iteBool (inP_len_eq_const core_snd k) hlast hprev).of_eq fun z => ?_
      by_cases heq : (sndWord z).length = k
      · simp only [heq, decide_true, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
        rfl
      · by_cases hlt : (sndWord z).length < k
        · have hlt' : (sndWord z).length < k + 1 := by omega
          have hfin : (⟨(sndWord z).length, hlt'⟩ : Fin (k + 1)) =
              (⟨(sndWord z).length, hlt⟩ : Fin k).castSucc := rfl
          simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, hlt, hlt', ↓reduceDIte]
          rw [hfin]
        · have hnot : ¬ (sndWord z).length < k + 1 := by omega
          simp [heq, hlt, hnot]

/-- Concrete compiler turning any deterministic `k`-parallel oracle machine into a deterministic
`k`-adaptive oracle machine with identical input-output behavior on every oracle `A`. -/
theorem detPar_to_detAdaptive {k : Nat} (M : DetParOracleMach k) :
    ∃ M' : DetOracleMach, ∀ (A : Oracle) (x : Word), M'.run A k x = M.run A x := by
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn (core_const [])
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn (core_dispatch_fin M.queryProgs)
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn
    (core_append (core_snd_of core_fst) core_snd)
  let M' : DetOracleMach := ⟨pInit, pQ, pStep, M.outProg⟩
  have hst : ∀ (A : Oracle) (x : Word) (r : Nat) (hr : r ≤ k),
      M'.runState A x r =
        List.ofFn (fun i : Fin r => A ((M.queryProgs ⟨i.val, lt_of_lt_of_le i.isLt hr⟩).eval x)) := by
    intro A x r hr
    induction r with
    | zero => simp [M', DetOracleMach.runState, hpInit]
    | succ r ih =>
        have hr' : r ≤ k := Nat.le_of_succ_le hr
        have hlt : r < k := hr
        have hih := ih hr'
        have hlen : (M'.runState A x r).length = r := by rw [hih, List.length_ofFn]
        have hqeq : pQ.eval (pairWord x (M'.runState A x r)) = (M.queryProgs ⟨r, hlt⟩).eval x := by
          rw [hpQ]
          have hlt' : (sndWord (pairWord x (M'.runState A x r))).length < k := by
            simpa [sndWord_pairWord, hlen] using hlt
          simp only [hlt', ↓reduceDIte, fstWord_pairWord]
          have hfin : (⟨(sndWord (pairWord x (M'.runState A x r))).length, hlt'⟩ : Fin k) =
              ⟨r, hlt⟩ := by
            ext; simp [sndWord_pairWord, hlen]
          rw [hfin]
        have hstep : M'.runState A x (r + 1) =
            M'.runState A x r ++ [A ((M.queryProgs ⟨r, hlt⟩).eval x)] := by
          change pStep.eval (pairWord (pairWord x (M'.runState A x r))
            [A (pQ.eval (pairWord x (M'.runState A x r)))]) = _
          rw [hpStep, hqeq]
          simp
        rw [hstep, hih, List.ofFn_succ', List.concat_eq_append]
        rfl
  refine ⟨M', fun A x => ?_⟩
  have hk := hst A x k le_rfl
  simp only [DetOracleMach.run, hk, M', DetParOracleMach.run, DetParOracleMach.answers,
    DetParOracleMach.queries]

/-- Inclusion `P^{A[k]}_{||} ⊆ P^{A[k]}` for every oracle `A` and query bound `k`. -/
theorem inPParQuery_subset_inPQuery {A : Oracle} {k : Nat} {L : Lang}
    (hL : InPParQuery A k L) : InPQuery A k L := by
  rcases hL with ⟨M, hM⟩
  obtain ⟨M', hM'⟩ := detPar_to_detAdaptive M
  exact ⟨M', fun x => (hM' A x).trans (hM x)⟩

/-- Monotonicity of deterministic bounded-query classes: `k₁ ≤ k₂ → P^{A[k₁]} ⊆ P^{A[k₂]}`. -/
theorem inPQuery_mono {A : Oracle} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {L : Lang}
    (hL : InPQuery A k₁ L) : InPQuery A k₂ L := by
  rcases hL with ⟨M, hM⟩
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn
    (core_pair (core_const []) M.initProg.corePolyTimeFn)
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.queryProg.corePolyTimeFn (core_pair core_fst (core_snd_of core_snd)))
  let guardLt : Lang := fun z => decide ((fstWord (sndWord (fstWord z))).length < k₁)
  have hguard : InP guardLt := by
    refine inP_of_eq (inP_not (inP_leLen (core_const (List.replicate k₁ false))
      (core_fst_of (core_snd_of core_fst)))) fun z => ?_
    apply Bool.eq_iff_iff.mpr
    simp [guardLt]
  have hNextCnt : CorePolyTimeFn (fun z => true :: fstWord (sndWord (fstWord z))) :=
    core_consBit_of (core_fst_of (core_snd_of core_fst)) true
  have hNextInner : CorePolyTimeFn (fun z =>
      M.stepProg.eval (pairWord (pairWord (fstWord (fstWord z)) (sndWord (sndWord (fstWord z))))
        (sndWord z))) :=
    core_comp M.stepProg.corePolyTimeFn
      (core_pair (core_pair (core_fst_of core_fst) (core_snd_of (core_snd_of core_fst))) core_snd)
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn
    (core_iteBool hguard (core_pair hNextCnt hNextInner) (core_snd_of core_fst))
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp M.outProg.corePolyTimeFn (core_pair core_fst (core_snd_of core_snd)))
  let M' : DetOracleMach := ⟨pInit, pQ, pStep, pOut⟩
  have hst : ∀ (x : Word) (r : Nat),
      M'.runState A x r =
        pairWord (List.replicate (min r k₁) true) (M.runState A x (min r k₁)) := by
    intro x r
    induction r with
    | zero => simp [M', DetOracleMach.runState, hpInit]
    | succ r ih =>
        simp only [M', DetOracleMach.runState, ih, hpQ, hpStep, fstWord_pairWord, sndWord_pairWord]
        by_cases hr : r < k₁
        · have hmin1 : min r k₁ = r := Nat.min_eq_left (Nat.le_of_lt hr)
          have hmin2 : min (r + 1) k₁ = r + 1 := Nat.min_eq_left hr
          rw [hmin1, hmin2]
          have hg : guardLt (pairWord (pairWord x (pairWord (List.replicate r true)
              (M.runState A x r)))
              [A (M.queryProg.eval (pairWord x (M.runState A x r)))]) = true := by
            simp [guardLt, hr]
          simp only [hg, ↓reduceIte, List.replicate_succ]
          rfl
        · have hmin1 : min r k₁ = k₁ := Nat.min_eq_right (Nat.le_of_not_lt hr)
          have hmin2 : min (r + 1) k₁ = k₁ := Nat.min_eq_right (by omega)
          rw [hmin1, hmin2]
          have hg : guardLt (pairWord (pairWord x (pairWord (List.replicate k₁ true)
              (M.runState A x k₁)))
              [A (M.queryProg.eval (pairWord x (M.runState A x k₁)))]) = false := by
            simp [guardLt]
          simp only [hg, Bool.false_eq_true, ↓reduceIte]
  refine ⟨M', fun x => ?_⟩
  have hmin : min k₂ k₁ = k₁ := Nat.min_eq_right hle
  simp only [DetOracleMach.run, hst, hmin, M', hpOut, fstWord_pairWord, sndWord_pairWord]
  exact hM x

/-- Monotonicity of nondeterministic bounded-query classes: `k₁ ≤ k₂ → NP^{A[k₁]} ⊆ NP^{A[k₂]}`. -/
theorem inNPQuery_mono {A : Oracle} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {L : Lang}
    (hL : InNPQuery A k₁ L) : InNPQuery A k₂ L := by
  rcases hL with ⟨M, hM⟩
  obtain ⟨M', hM'⟩ := inPQuery_mono hle (L := fun z => M.mach.run A k₁ z) ⟨M.mach, fun _ => rfl⟩
  refine ⟨⟨M', M.witCoeff, M.witDeg⟩, fun x => ?_⟩
  rw [hM x]
  constructor <;> rintro ⟨w, hw, hrun⟩ <;> refine ⟨w, hw, ?_⟩
  · simpa [hM'] using hrun
  · simpa [hM'] using hrun

/-- Monotonicity of co-nondeterministic bounded-query classes:
`k₁ ≤ k₂ → co-NP^{A[k₁]} ⊆ co-NP^{A[k₂]}`. -/
theorem inCoNPQuery_mono {A : Oracle} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {L : Lang}
    (hL : InCoNPQuery A k₁ L) : InCoNPQuery A k₂ L :=
  inNPQuery_mono hle hL

/-! ## Section 3: Bounded-Query Cardinality and Census Functions (`C_k^A`, `Odd_k^A`, `AND_k^A`, `OR_m^A`) -/

/-- The `k`-fold characteristic tuple `χ_k^A(x_0, ..., x_{k-1}) ∈ {0, 1}^k`. -/
def charTuple (A : Oracle) (k : Nat) (xs : Fin k → Word) : Fin k → Bool :=
  fun i => A (xs i)

/-- The `k`-fold bounded-query cardinality / census function
`C_k^A(x_0, ..., x_{k-1}) := |{i : Fin k | x_i ∈ A}|`. -/
def censusCount (A : Oracle) (k : Nat) (xs : Fin k → Word) : Nat :=
  (Finset.univ.filter fun i : Fin k => A (xs i) = true).card

/-- List-level cardinality count `|{w ∈ ws | w ∈ A}|` (with multiplicity). -/
def censusCountList (A : Oracle) (ws : List Word) : Nat :=
  (ws.filter A).length

/-- Number of `true` bits in a Boolean word. -/
def trueCount : Word → Nat
  | [] => 0
  | false :: bs => trueCount bs
  | true :: bs => trueCount bs + 1

/-- Boolean parity of a Boolean word (`trueCount bs % 2 = 1`). -/
def xorBits : Word → Bool
  | [] => false
  | b :: bs => xor b (xorBits bs)

/-- Boolean conjunction of all bits in a Boolean word. -/
def andBits : Word → Bool
  | [] => true
  | b :: bs => b && andBits bs

/-- `xorBits bs` equals `decide (trueCount bs % 2 = 1)`. -/
theorem xorBits_eq_decide_trueCount_mod_two (bs : Word) :
    xorBits bs = decide (trueCount bs % 2 = 1) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false => rw [xorBits, trueCount, Bool.false_xor, ih]
      | true =>
          simp only [xorBits, trueCount, ih, Bool.true_xor]
          rcases Nat.mod_two_eq_zero_or_one (trueCount bs) with h | h <;> simp [h, Nat.add_mod]

/-- `andBits bs = true` iff every bit in `bs` is `true`. -/
theorem andBits_eq_true_iff (bs : Word) :
    andBits bs = true ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => simp [andBits]
  | cons b bs ih =>
      cases b <;> simp [andBits, ih]

/-- `trueCount (List.ofFn f)` equals the `Finset.filter` cardinality `|{i : Fin k | f i = true}|`. -/
theorem trueCount_ofFn {k : Nat} (f : Fin k → Bool) :
    trueCount (List.ofFn f) = (Finset.univ.filter fun i : Fin k => f i = true).card := by
  induction k with
  | zero => simp [trueCount]
  | succ k ih =>
      rw [List.ofFn_succ]
      let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i : Fin (k + 1) => f i = true
      let T : Finset (Fin k) := Finset.univ.filter fun i : Fin k => f i.succ = true
      have hcard : S.card = (if f 0 = true then 1 else 0) + T.card := by
        have himg : (T.map ⟨Fin.succ, Fin.succ_injective k⟩).card = T.card := Finset.card_map _
        have hnot0 : (0 : Fin (k + 1)) ∉ T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
          simp
        cases hf0 : f 0 with
        | false =>
            have hseq : S = T.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
              ext i
              cases i using Fin.cases with
              | zero => simp [S, hf0]
              | succ j => simp [S, T]
            simp [hseq, himg]
        | true =>
            have hseq : S = insert 0 (T.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
              ext i
              cases i using Fin.cases with
              | zero => simp [S, hf0]
              | succ j => simp [S, T]
            rw [hseq, Finset.card_insert_of_notMem hnot0, himg]
            simp [Nat.add_comm]
      change trueCount (f 0 :: List.ofFn (fun i : Fin k => f i.succ)) = S.card
      rw [hcard, ← ih (fun i => f i.succ)]
      cases f 0 <;> simp [trueCount, Nat.add_comm]

/-- `censusCountList A (List.ofFn xs)` agrees with `censusCount A k xs`. -/
theorem censusCountList_ofFn (A : Oracle) {k : Nat} (xs : Fin k → Word) :
    censusCountList A (List.ofFn xs) = censusCount A k xs := by
  have h1 : ∀ (ws : List Word), censusCountList A ws = trueCount (ws.map A) := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
        cases hAw : A w <;> simp only [censusCountList, List.filter_cons, hAw,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, trueCount, List.length_cons] <;>
          [exact ih; exact congrArg (· + 1) ih]
  rw [h1, List.map_ofFn]
  exact trueCount_ofFn (fun i => A (xs i))

/-- Bounded-query parity language `Odd_k^A(x_0, ..., x_{k-1}) := (C_k^A(x_0, ..., x_{k-1}) % 2 = 1)`
encoded on right-nested `k`-tuples via `tupleProj`. -/
def oddTupleLang (A : Oracle) (k : Nat) (z : Word) : Bool :=
  decide (censusCount A k (fun i => tupleProj i.val z) % 2 = 1)

/-- Bounded-query conjunction language `AND_k^A(x_0, ..., x_{k-1}) := ∀ i, x_i ∈ A`. -/
def andTupleLang (A : Oracle) (k : Nat) (z : Word) : Bool :=
  decide (∀ i : Fin k, A (tupleProj i.val z) = true)

/-- Fixed-arity bounded-query disjunction language `OR_k^A(x_0, ..., x_{k-1}) := ∃ i, x_i ∈ A`. -/
def orTupleLang (A : Oracle) (k : Nat) (z : Word) : Bool :=
  decide (∃ i : Fin k, A (tupleProj i.val z) = true)

/-- Unbounded-arity disjunction language `OR_m^A(x_1, ..., x_m) := ∃ i, x_i ∈ A` on arbitrary
right-nested encoded lists `encodeTuple [x_1, ..., x_m]`. -/
def orListLang (A : Oracle) (z : Word) : Bool :=
  decide (∃ w ∈ decodeList z.length z, A w = true)

/-- Parity of the first `k` bits of a `CorePolyTimeFn` output lies in `InP` for fixed `k`. -/
theorem inP_xorBits_ofFn {f : Word → Word} (hf : CorePolyTimeFn f) (k : Nat) :
    InP (fun x => xorBits (List.ofFn fun i : Fin k => (f x).getD i.val false)) := by
  induction k generalizing f with
  | zero => exact inP_const false
  | succ k ih =>
      have hhd := inP_getD_bit hf 0
      have htl := ih (core_tailW_of hf)
      refine inP_of_eq (inP_xor hhd htl) fun x => ?_
      simp only [List.ofFn_succ, xorBits, Fin.val_zero, Fin.val_succ]
      have hsub : (fun i : Fin k => (f x).tail.getD i.val false) =
          (fun i : Fin k => (f x).getD (i.val + 1) false) := by
        funext i; cases f x <;> simp
      rw [hsub]

/-- Conjunction of the first `k` bits of a `CorePolyTimeFn` output lies in `InP` for fixed `k`. -/
theorem inP_andBits_ofFn {f : Word → Word} (hf : CorePolyTimeFn f) (k : Nat) :
    InP (fun x => andBits (List.ofFn fun i : Fin k => (f x).getD i.val false)) := by
  induction k generalizing f with
  | zero => exact inP_const true
  | succ k ih =>
      have hhd := inP_getD_bit hf 0
      have htl := ih (core_tailW_of hf)
      refine inP_of_eq (inP_and hhd htl) fun x => ?_
      simp only [List.ofFn_succ, andBits, Fin.val_zero, Fin.val_succ]
      have hsub : (fun i : Fin k => (f x).tail.getD i.val false) =
          (fun i : Fin k => (f x).getD (i.val + 1) false) := by
        funext i; cases f x <;> simp
      rw [hsub]

/-- `Odd_k^A` belongs to deterministic parallel `P^{A[k]}_{||}` for every oracle `A` and `k`. -/
theorem oddTupleLang_in_pParQuery (A : Oracle) (k : Nat) :
    InPParQuery A k (oddTupleLang A k) := by
  have hqs : ∀ i : Fin k, ∃ p : ClockedProg, ∀ z : Word, p.eval z = tupleProj i.val z :=
    fun i => ClockedProg.ofCorePolyTimeFn (core_tupleProj i.val)
  let qProgs : Fin k → ClockedProg := fun i => Classical.choose (hqs i)
  have hqSpec : ∀ (i : Fin k) (z : Word), (qProgs i).eval z = tupleProj i.val z :=
    fun i => Classical.choose_spec (hqs i)
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (inP_xorBits_ofFn core_snd k)
  refine ⟨⟨qProgs, pOut⟩, fun z => ?_⟩
  simp only [DetParOracleMach.run, DetParOracleMach.answers, DetParOracleMach.queries, hqSpec,
    hpOut, sndWord_pairWord, List.headD_cons]
  have hfn : (List.ofFn fun i : Fin k =>
      (List.ofFn fun j : Fin k => A (tupleProj j.val z)).getD i.val false) =
      List.ofFn (fun i : Fin k => A (tupleProj i.val z)) := by
    apply congrArg List.ofFn
    funext i
    simp [List.getD_eq_getElem?_getD]
  rw [hfn, xorBits_eq_decide_trueCount_mod_two, trueCount_ofFn]
  rfl

/-- `Odd_k^A` belongs to `P^{A[k]}` and `NP^{A[k]}` for every oracle `A` and `k`. -/
theorem oddTupleLang_in_pQuery (A : Oracle) (k : Nat) :
    InPQuery A k (oddTupleLang A k) :=
  inPParQuery_subset_inPQuery (oddTupleLang_in_pParQuery A k)

/-- `Odd_k^A` belongs to `NP^{A[k]}` for every oracle `A` and `k`. -/
theorem oddTupleLang_in_npQuery (A : Oracle) (k : Nat) :
    InNPQuery A k (oddTupleLang A k) :=
  inPQuery_subset_inNPQuery (oddTupleLang_in_pQuery A k)

/-- `AND_k^A` belongs to deterministic parallel `P^{A[k]}_{||}` for every oracle `A` and `k`. -/
theorem andTupleLang_in_pParQuery (A : Oracle) (k : Nat) :
    InPParQuery A k (andTupleLang A k) := by
  have hqs : ∀ i : Fin k, ∃ p : ClockedProg, ∀ z : Word, p.eval z = tupleProj i.val z :=
    fun i => ClockedProg.ofCorePolyTimeFn (core_tupleProj i.val)
  let qProgs : Fin k → ClockedProg := fun i => Classical.choose (hqs i)
  have hqSpec : ∀ (i : Fin k) (z : Word), (qProgs i).eval z = tupleProj i.val z :=
    fun i => Classical.choose_spec (hqs i)
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (inP_andBits_ofFn core_snd k)
  refine ⟨⟨qProgs, pOut⟩, fun z => ?_⟩
  simp only [DetParOracleMach.run, DetParOracleMach.answers, DetParOracleMach.queries, hqSpec,
    hpOut, sndWord_pairWord, List.headD_cons]
  have hfn : (List.ofFn fun i : Fin k =>
      (List.ofFn fun j : Fin k => A (tupleProj j.val z)).getD i.val false) =
      List.ofFn (fun i : Fin k => A (tupleProj i.val z)) := by
    apply congrArg List.ofFn
    funext i
    simp [List.getD_eq_getElem?_getD]
  rw [hfn]
  apply Bool.eq_iff_iff.mpr
  rw [andBits_eq_true_iff]
  simp only [andTupleLang, decide_eq_true_eq, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- `AND_k^A` belongs to `NP^{A[k]}` for every oracle `A` and `k`. -/
theorem andTupleLang_in_npQuery (A : Oracle) (k : Nat) :
    InNPQuery A k (andTupleLang A k) :=
  inPQuery_subset_inNPQuery (inPParQuery_subset_inPQuery (andTupleLang_in_pParQuery A k))

/-! ## Section 4: Flagship Theorem 1 (`NP^{A[k]} = NP^{A[k]}_{||}`) and Binary-Search Contrast -/

/-- Simulated working state of `M : DetOracleMach` after `r` steps when oracle answers are
supplied by the guessed bit vector `b` (reading `b.getD j false` at step `j`). -/
def DetOracleMach.simState (M : DetOracleMach) (xw b : Word) : Nat → Word
  | 0 => M.initProg.eval xw
  | r + 1 =>
      let s := M.simState xw b r
      M.stepProg.eval (pairWord (pairWord xw s) [b.getD r false])

/-- Simulated `r`-th oracle query of `M : DetOracleMach` under guessed answer vector `b`. -/
def DetOracleMach.simQuery (M : DetOracleMach) (xw b : Word) (r : Nat) : Word :=
  M.queryProg.eval (pairWord xw (M.simState xw b r))

/-- Whenever the guessed bit vector `b` matches `A` on all simulated queries `0..r-1`, the
simulated state equals the real adaptive state `M.runState A xw r`. -/
theorem DetOracleMach.simState_eq_runState (M : DetOracleMach) (A : Oracle) (xw b : Word) :
    ∀ r : Nat, (∀ j : Nat, j < r → A (M.simQuery xw b j) = b.getD j false) →
      M.simState xw b r = M.runState A xw r
  | 0, _ => rfl
  | r + 1, h => by
      have ih := M.simState_eq_runState A xw b r (fun j hj => h j (Nat.lt_succ_of_lt hj))
      have hcur : A (M.queryProg.eval (pairWord xw (M.runState A xw r))) = b.getD r false := by
        have h' := h r (Nat.lt_succ_self r)
        simpa [DetOracleMach.simQuery, ih] using h'
      simp only [DetOracleMach.simState, DetOracleMach.runState, ih, hcur]

/-- If `b` is chosen to be the real adaptive oracle answer vector along `M`'s run on `A`, then
`simState` and `simQuery` match the true run step by step. -/
theorem DetOracleMach.simState_of_true_answers (M : DetOracleMach) (A : Oracle) (xw : Word)
    (k : Nat) :
    let b : Word := List.ofFn (fun i : Fin k =>
      A (M.queryProg.eval (pairWord xw (M.runState A xw i.val))))
    ∀ r : Nat, r ≤ k → M.simState xw b r = M.runState A xw r := by
  intro b r hr
  induction r with
  | zero => rfl
  | succ r ih =>
      have hih := ih (Nat.le_of_succ_le hr)
      have hrlt : r < k := hr
      have hget : b.getD r false = A (M.queryProg.eval (pairWord xw (M.runState A xw r))) := by
        simp [b, List.getD_eq_getElem?_getD, hrlt]
      simp only [DetOracleMach.simState, DetOracleMach.runState, hih, hget]

/-- For fixed `r`, the simulated state map `z ↦ M.simState (fstWord z) (sndWord z) r` lies in
`CorePolyTimeFn`. -/
theorem DetOracleMach.core_simState (M : DetOracleMach) (r : Nat) :
    CorePolyTimeFn (fun z : Word => M.simState (fstWord z) (sndWord z) r) := by
  induction r with
  | zero => exact core_comp M.initProg.corePolyTimeFn core_fst
  | succ r ih =>
      exact core_comp M.stepProg.corePolyTimeFn
        (core_pair (core_pair core_fst ih) (inP_getD_bit core_snd r))

/-- For fixed `r`, the simulated query map `z ↦ M.simQuery (fstWord z) (sndWord z) r` lies in
`CorePolyTimeFn`. -/
theorem DetOracleMach.core_simQuery (M : DetOracleMach) (r : Nat) :
    CorePolyTimeFn (fun z : Word => M.simQuery (fstWord z) (sndWord z) r) :=
  core_comp M.queryProg.corePolyTimeFn (core_pair core_fst (M.core_simState r))

/-- **Flagship Theorem 1 (Direction 1 — Guess-and-Verify Collapse `NP^{A[k]} ⊆ NP^{A[k]}_{||}`):**
Any adaptive `k`-query `NP^A` machine is simulated by a non-adaptive `k`-parallel `NP^A` machine
that nondeterministically guesses the `k`-bit oracle answer vector `b`, simulates the adaptive
run deterministically to extract the `k` queries, checks all `k` answers in parallel, and accepts
iff every guessed answer matches `A` and the simulated run accepts. -/
theorem bgo89_np_adaptive_subset_parallel (A : Oracle) (k : Nat) (L : Lang)
    (hL : InNPQuery A k L) : InNPParQuery A k L := by
  rcases hL with ⟨M, hM⟩
  let xwFn : Word → Word := fun z => pairWord (fstWord z) (fstWord (sndWord z))
  let bFn : Word → Word := fun z => sndWord (sndWord z)
  have hxw : CorePolyTimeFn xwFn := core_pair core_fst (core_fst_of core_snd)
  have hb : CorePolyTimeFn bFn := core_snd_of core_snd
  have hqs : ∀ i : Fin k, ∃ p : ClockedProg, ∀ z : Word,
      p.eval z = M.mach.simQuery (xwFn z) (bFn z) i.val := fun i =>
    ClockedProg.ofCorePolyTimeFn
      ((core_comp (M.mach.core_simQuery i.val) (core_pair hxw hb)).of_eq fun z => by
        simp)
  let qProgs : Fin k → ClockedProg := fun i => Classical.choose (hqs i)
  have hqSpec : ∀ (i : Fin k) (z : Word),
      (qProgs i).eval z = M.mach.simQuery (xwFn z) (bFn z) i.val :=
    fun i => Classical.choose_spec (hqs i)
  have hWitOk : InP (fun u =>
      decide ((fstWord (sndWord (fstWord u))).length ≤
        M.witCoeff * ((fstWord (fstWord u)).length + 1) ^ M.witDeg)) :=
    inP_len_le_poly (core_fst_of (core_snd_of core_fst)) (core_fst_of core_fst) M.witCoeff M.witDeg
  have hAnsEq : InP (fun u => sndWord u == bFn (fstWord u)) :=
    inP_eq_word core_snd (core_comp hb core_fst)
  have hSimSt : CorePolyTimeFn (fun u =>
      M.mach.simState (xwFn (fstWord u)) (bFn (fstWord u)) k) :=
    (core_comp (M.mach.core_simState k)
      (core_pair (core_comp hxw core_fst) (core_comp hb core_fst))).of_eq fun u => by
      simp
  have hSimAcc : InP (fun u =>
      (M.mach.outProg.eval
        (pairWord (xwFn (fstWord u)) (M.mach.simState (xwFn (fstWord u)) (bFn (fstWord u)) k))).headD
        false) :=
    inP_headD_false (core_comp M.mach.outProg.corePolyTimeFn
      (core_pair (core_comp hxw core_fst) hSimSt))
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (inP_and (inP_and hWitOk hAnsEq) hSimAcc)
  let Mpar : NPParOracleMach k :=
    ⟨⟨qProgs, pOut⟩, 2 * M.witCoeff + k + 1, M.witDeg⟩
  refine ⟨Mpar, fun x => ?_⟩
  rw [hM x]
  constructor
  · rintro ⟨w, hw, hrun⟩
    let b : Word := List.ofFn (fun i : Fin k =>
      A (M.mach.queryProg.eval (pairWord (pairWord x w) (M.mach.runState A (pairWord x w) i.val))))
    have hsim := M.mach.simState_of_true_answers A (pairWord x w) k
    have hblen : b.length = k := List.length_ofFn
    have h1 : 1 ≤ (x.length + 1) ^ M.witDeg := nat_pow_pos (Nat.succ_pos _) M.witDeg
    refine ⟨pairWord w b, ?_, ?_⟩
    · change (pairWord w b).length ≤ (2 * M.witCoeff + k + 1) * (x.length + 1) ^ M.witDeg
      rw [pairWord_length, hblen]
      simp only [NPOracleMach.witBound] at hw
      have hmul : (2 * M.witCoeff + k + 1) * (x.length + 1) ^ M.witDeg =
          2 * (M.witCoeff * (x.length + 1) ^ M.witDeg) +
          k * (x.length + 1) ^ M.witDeg + 1 * (x.length + 1) ^ M.witDeg := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      have hk_le : k ≤ k * (x.length + 1) ^ M.witDeg :=
        le_trans (by omega) (Nat.mul_le_mul_left k h1)
      omega
    · have hans : Mpar.mach.answers A (pairWord x (pairWord w b)) = b := by
        change List.ofFn (fun i : Fin k => A ((qProgs i).eval (pairWord x (pairWord w b)))) = b
        apply congrArg List.ofFn
        funext i
        rw [hqSpec i]
        simp only [xwFn, bFn, fstWord_pairWord, sndWord_pairWord, DetOracleMach.simQuery]
        rw [hsim i.val (Nat.le_of_lt i.isLt)]
      change (pOut.eval (pairWord (pairWord x (pairWord w b))
        (Mpar.mach.answers A (pairWord x (pairWord w b))))).headD false = true
      rw [hans, hpOut]
      simp only [List.headD_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        fstWord_pairWord, sndWord_pairWord, xwFn, bFn]
      refine ⟨⟨hw, trivial⟩, ?_⟩
      rw [hsim k le_rfl]
      exact hrun
  · rintro ⟨w', _, hrun⟩
    change (pOut.eval (pairWord (pairWord x w') (Mpar.mach.answers A (pairWord x w')))).headD false =
      true at hrun
    rw [hpOut] at hrun
    simp only [List.headD_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      fstWord_pairWord, sndWord_pairWord, xwFn, bFn] at hrun
    rcases hrun with ⟨⟨hw, heqb⟩, hacc⟩
    let w := fstWord w'
    let b := sndWord w'
    have hmatch : ∀ j : Nat, j < k → A (M.mach.simQuery (pairWord x w) b j) = b.getD j false := by
      intro j hj
      have hget := congrArg (fun u : Word => u.getD j false) heqb
      change (List.ofFn (fun i : Fin k => A ((qProgs i).eval (pairWord x w')))).getD j false =
        b.getD j false at hget
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
        Option.getD_some, hqSpec, xwFn, bFn, fstWord_pairWord, sndWord_pairWord] at hget
      exact hget
    have hst : M.mach.simState (pairWord x w) b k = M.mach.runState A (pairWord x w) k :=
      M.mach.simState_eq_runState A (pairWord x w) b k hmatch
    refine ⟨w, hw, ?_⟩
    simp only [DetOracleMach.run, ← hst]
    exact hacc

/-- **Flagship Theorem 1 (Direction 2 — Sequential Simulation `NP^{A[k]}_{||} ⊆ NP^{A[k]}`):**
Any non-adaptive `k`-parallel `NP^A` machine is simulated sequentially by an adaptive `k`-query
`NP^A` machine using the same witness space. -/
theorem bgo89_np_parallel_subset_adaptive (A : Oracle) (k : Nat) (L : Lang)
    (hL : InNPParQuery A k L) : InNPQuery A k L := by
  rcases hL with ⟨M, hM⟩
  obtain ⟨M', hM'⟩ := detPar_to_detAdaptive M.mach
  refine ⟨⟨M', M.witCoeff, M.witDeg⟩, fun x => ?_⟩
  rw [hM x]
  constructor <;> rintro ⟨w, hw, hrun⟩ <;> refine ⟨w, hw, ?_⟩
  · simpa [hM'] using hrun
  · simpa [hM'] using hrun

/-- **Fundamental Reduction Identity (`bgo89_np_parallel_vs_adaptive`):**
For every oracle `A` and query bound `k`, adaptive `NP^{A[k]}` and non-adaptive parallel
`NP^{A[k]}_{||}` coincide identically. -/
theorem bgo89_np_parallel_vs_adaptive (A : Oracle) (k : Nat) :
    ∀ L : Lang, InNPQuery A k L ↔ InNPParQuery A k L :=
  fun L => ⟨bgo89_np_adaptive_subset_parallel A k L, bgo89_np_parallel_subset_adaptive A k L⟩

/-- **Flagship Theorem 1 (Beigel–Gasarch–Owings 1989 — Adaptive = Parallel Collapse for `NP^A`):**
Unlike deterministic bounded queries, adaptivity grants zero extra power to nondeterministic
bounded-query machines: `∀ A k L, InNPQuery A k L ↔ InNPParQuery A k L`. -/
theorem bgo89_np_adaptive_eq_parallel (A : Oracle) (k : Nat) (L : Lang) :
    InNPQuery A k L ↔ InNPParQuery A k L :=
  bgo89_np_parallel_vs_adaptive A k L

/-! ### Deterministic `k`-Adaptive Binary Search vs `2^k - 1` Parallel Queries -/

/-- MSB-first integer value of a bitstring (`[b_0, ..., b_{r-1}]`). -/
def msbVal : Word → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + msbVal bs

/-- Appending one LSB bit `b` shifts `msbVal s` left by one bit and adds `b`. -/
theorem msbVal_append_singleton (s : Word) (b : Bool) :
    msbVal (s ++ [b]) = 2 * msbVal s + (if b then 1 else 0) := by
  induction s with
  | nil => cases b <;> simp [msbVal]
  | cons a bs ih =>
      simp only [List.cons_append, msbVal, List.length_append, List.length_singleton, ih]
      cases a <;> cases b <;> simp [Nat.pow_succ] <;> omega

/-- Value of a length-`r` MSB-first prefix padded with `k - r` trailing zeros. -/
def prefixVal (k : Nat) (s : Word) : Nat :=
  msbVal s * 2 ^ (k - s.length)

/-- Binary-search query threshold after collecting `r = s.length < k` MSB bits:
`prefixVal k s + 2 ^ (k - 1 - r)`. -/
def binSearchThresh (k : Nat) (s : Word) : Nat :=
  prefixVal k s + 2 ^ (k - 1 - s.length)

/-- Binary-search invariant: if `c < 2^k` and each step sets bit `r` to `decide (c ≥ binSearchThresh k s)`,
then after `r ≤ k` steps the accumulated prefix `s` has length `r` and brackets `c` tightly inside
`[prefixVal k s, prefixVal k s + 2 ^ (k - r))`. -/
theorem binSearch_step_invariant (k c : Nat) (_hc : c < 2 ^ k) :
    ∀ (r : Nat) (_hr : r ≤ k) (s : Word),
      s.length = r →
      prefixVal k s ≤ c →
      c < prefixVal k s + 2 ^ (k - r) →
      let bit := decide (c ≥ binSearchThresh k s)
      let s' := s ++ [bit]
      s'.length = r + 1 ∧
        (r < k → prefixVal k s' ≤ c ∧ c < prefixVal k s' + 2 ^ (k - (r + 1))) := by
  intro r hr s hsl hlo hhi
  refine ⟨by simp [hsl], fun hlt => ?_⟩
  have hpow : 2 ^ (k - r) = 2 * 2 ^ (k - (r + 1)) := by
    have heq : k - r = (k - (r + 1)) + 1 := by omega
    rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hsub : k - 1 - r = k - (r + 1) := by omega
  have hpv : prefixVal k (s ++ [decide (c ≥ binSearchThresh k s)]) =
      prefixVal k s + (if c ≥ binSearchThresh k s then 2 ^ (k - (r + 1)) else 0) := by
    simp only [prefixVal, List.length_append, List.length_singleton, hsl, msbVal_append_singleton]
    by_cases hge : c ≥ binSearchThresh k s
    · simp only [hge, decide_true, ↓reduceIte, Nat.add_mul, Nat.one_mul, hpow]
      rw [Nat.mul_assoc, Nat.mul_left_comm]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hpow]
      rw [Nat.mul_assoc, Nat.mul_left_comm]
  rw [hpv]
  rw [hpow] at hhi
  simp only [binSearchThresh, hsl, hsub] at *
  by_cases hge : c ≥ prefixVal k s + 2 ^ (k - (r + 1))
  · simp only [hge, ↓reduceIte]
    exact ⟨by omega, by omega⟩
  · simp only [hge, ↓reduceIte, Nat.add_zero]
    exact ⟨by omega, by omega⟩

/-- At `r = k`, the tight binary-search interval `[prefixVal k s, prefixVal k s + 1)` forces
`msbVal s = c` exactly. -/
theorem binSearch_exact_at_k {k c : Nat} {s : Word} (hsl : s.length = k)
    (hlo : prefixVal k s ≤ c) (hhi : c < prefixVal k s + 2 ^ (k - k)) :
    msbVal s = c := by
  simp only [prefixVal, hsl, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hlo hhi
  omega

/-- Census-threshold oracle `censusThreshOracle A`: on input `pairWord z (List.replicate t true)`
(for encoded word list `z` and unary threshold `t`), returns `true` iff
`censusCountList A (decodeList z.length z) ≥ t`. -/
def censusThreshOracle (A : Oracle) (q : Word) : Bool :=
  decide (censusCountList A (decodeList (fstWord q).length (fstWord q)) ≥ (sndWord q).length)

/-- Finite enumeration of all binary words of exact length `r`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | r + 1 => (allWordsOfLen r).map (false :: ·) ++ (allWordsOfLen r).map (true :: ·)

/-- Every word of length `r` appears in `allWordsOfLen r`. -/
theorem mem_allWordsOfLen : ∀ (r : Nat) (s : Word), s.length = r → s ∈ allWordsOfLen r
  | 0, [], _ => by simp [allWordsOfLen]
  | 0, _ :: _, h => by simp at h
  | r + 1, [], h => by simp at h
  | r + 1, b :: bs, h => by
      have hlen : bs.length = r := by simpa using h
      have ih := mem_allWordsOfLen r bs hlen
      cases b with
      | false =>
          simp only [allWordsOfLen, List.mem_append, List.mem_map]
          exact Or.inl ⟨bs, ih, rfl⟩
      | true =>
          simp only [allWordsOfLen, List.mem_append, List.mem_map]
          exact Or.inr ⟨bs, ih, rfl⟩

/-- Any function on binary words that returns `[]` outside words of length `< k` belongs to
`CorePolyTimeFn` (by finite lookup over `allWordsOfLen r`, `r < k`). -/
theorem core_of_finite_len_support (k : Nat) (f : Word → Word)
    (hzero : ∀ s : Word, k ≤ s.length → f s = []) :
    CorePolyTimeFn f := by
  have haux : ∀ (words : List Word),
      CorePolyTimeFn (fun s : Word => if s ∈ words then f s else []) := by
    intro words
    induction words with
    | nil => exact (core_const []).of_eq fun _ => by simp
    | cons w ws ih =>
        refine (core_iteBool (inP_eq_word core_id (core_const w)) (core_const (f w)) ih).of_eq
          fun s => ?_
        by_cases h : s = w
        · subst h; simp
        · simp [h, beq_false_of_ne h]
  let shortWords : List Word := (List.range k).flatMap allWordsOfLen
  refine (haux shortWords).of_eq fun s => ?_
  by_cases hlt : s.length < k
  · have hm : s ∈ shortWords := by
      simp only [shortWords, List.mem_flatMap, List.mem_range]
      exact ⟨s.length, hlt, mem_allWordsOfLen s.length s rfl⟩
    simp [hm]
  · have hm : s ∉ shortWords := by
      intro hmem
      simp only [shortWords, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ⟨r, hr, hsr⟩
      have hlen : ∀ (m : Nat) (u : Word), u ∈ allWordsOfLen m → u.length = m := by
        intro m
        induction m with
        | zero => intro u hu; simp [allWordsOfLen] at hu; subst hu; rfl
        | succ m ihm =>
            intro u hu
            simp only [allWordsOfLen, List.mem_append, List.mem_map] at hu
            rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ihm v hv]
      have := hlen r s hsr
      omega
    simp [hm, hzero s (Nat.le_of_not_lt hlt)]

private theorem core_binSearchThreshWord (k : Nat) :
    CorePolyTimeFn (fun s : Word =>
      if s.length < k then List.replicate (binSearchThresh k s) true else []) :=
  core_of_finite_len_support k _ fun s hs => by simp [Nat.not_lt.mpr hs]

private theorem core_encodeTuple_of_progs {m : Nat} (progs : Fin m → ClockedProg) :
    CorePolyTimeFn (fun x : Word => encodeTuple (List.ofFn fun i : Fin m => (progs i).eval x)) := by
  induction m with
  | zero => exact (core_const []).of_eq fun _ => rfl
  | succ m ih =>
      have hhd := (progs 0).corePolyTimeFn
      have htl := ih (fun i => progs i.succ)
      refine (core_pair hhd htl).of_eq fun x => ?_
      simp [List.ofFn_succ, encodeTuple]

/-- Exact deterministic `k`-adaptive binary-search machine recovering the full census count
`C_{2^k - 1}^A(q_0(x), ..., q_{2^k - 2}(x))` using `k` adaptive queries to `censusThreshOracle A`. -/
theorem bgo89_det_k_adaptive_recovers_census (k : Nat) (progs : Fin (2 ^ k - 1) → ClockedProg) :
    ∃ M : DetOracleMach,
      ∀ (A : Oracle) (x : Word),
        (M.runState (censusThreshOracle A) x k).length = k ∧
        msbVal (M.runState (censusThreshOracle A) x k) =
          censusCount A (2 ^ k - 1) (fun i => (progs i).eval x) ∧
        M.run (censusThreshOracle A) k x =
          decide (censusCount A (2 ^ k - 1) (fun i => (progs i).eval x) % 2 = 1) := by
  have htup := core_encodeTuple_of_progs progs
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn (core_const [])
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn
    (core_pair (core_comp htup core_fst) (core_comp (core_binSearchThreshWord k) core_snd))
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn
    (core_append (core_snd_of core_fst) core_snd)
  have hOutFn : CorePolyTimeFn (fun z : Word =>
      if (sndWord z).length < k + 1 then [decide (msbVal (sndWord z) % 2 = 1)] else []) :=
    core_comp (core_of_finite_len_support (k + 1)
      (fun s => if s.length < k + 1 then [decide (msbVal s % 2 = 1)] else [])
      (fun s hs => by simp [Nat.not_lt.mpr hs])) core_snd
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn hOutFn
  let M : DetOracleMach := ⟨pInit, pQ, pStep, pOut⟩
  refine ⟨M, fun A x => ?_⟩
  let xs : Fin (2 ^ k - 1) → Word := fun i => (progs i).eval x
  let c : Nat := censusCount A (2 ^ k - 1) xs
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hc_le : c ≤ 2 ^ k - 1 := by
    simpa [c, censusCount] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ k - 1)))
        (fun i => A (xs i) = true)).trans (by simp)
  have hc_lt : c < 2 ^ k := by omega
  have hinv : ∀ r : Nat, r ≤ k →
      let s := M.runState (censusThreshOracle A) x r
      s.length = r ∧ prefixVal k s ≤ c ∧ c < prefixVal k s + 2 ^ (k - r) := by
    intro r hr
    induction r with
    | zero =>
        simp only [M, DetOracleMach.runState, hpInit, List.length_nil, prefixVal, msbVal,
          Nat.sub_zero, Nat.zero_mul, Nat.zero_le, zero_add, true_and]
        exact hc_lt
    | succ r ih =>
        obtain ⟨hsl, hlo, hhi⟩ := ih (Nat.le_of_succ_le hr)
        have hrlt : r < k := hr
        set s := M.runState (censusThreshOracle A) x r
        have hq : M.queryProg.eval (pairWord x s) =
            pairWord (encodeTuple (List.ofFn xs)) (List.replicate (binSearchThresh k s) true) := by
          simp only [M, hpQ, fstWord_pairWord, sndWord_pairWord, hsl, hrlt, ↓reduceIte, xs]
        have hans : censusThreshOracle A (M.queryProg.eval (pairWord x s)) =
            decide (c ≥ binSearchThresh k s) := by
          rw [hq]
          simp only [censusThreshOracle, fstWord_pairWord, sndWord_pairWord,
            decodeList_encodeTuple_self, List.length_replicate, censusCountList_ofFn, c]
        have hstep : M.runState (censusThreshOracle A) x (r + 1) =
            s ++ [decide (c ≥ binSearchThresh k s)] := by
          simp only [DetOracleMach.runState, ← hans]
          change pStep.eval (pairWord (pairWord x s) [censusThreshOracle A (M.queryProg.eval (pairWord x s))]) = _
          rw [hpStep]
          simp
        rw [hstep]
        have hst := binSearch_step_invariant k c hc_lt r (Nat.le_of_lt hrlt) s hsl hlo hhi
        exact ⟨hst.1, (hst.2 hrlt).1, (hst.2 hrlt).2⟩
  obtain ⟨hsl, hlo, hhi⟩ := hinv k le_rfl
  have hval : msbVal (M.runState (censusThreshOracle A) x k) = c :=
    binSearch_exact_at_k hsl hlo hhi
  refine ⟨hsl, hval, ?_⟩
  simp only [DetOracleMach.run, M, hpOut, sndWord_pairWord, hsl, Nat.lt_succ_self, ↓reduceIte,
    List.headD_cons, hval]
  rfl

/-- Concrete census-threshold language `Odd_{2^k - 1}^A` decided in `P^{(censusThreshOracle A)[k]}`:
contrasts deterministic `k`-adaptive binary search (resolving `2^k - 1` parallel queries) with
`NP^{A[k]} = NP^{A[k]}_{||}`. -/
theorem bgo89_det_k_adaptive_decides_odd_2powk_minus_1 (A : Oracle) (k : Nat) :
    InPQuery (censusThreshOracle A) k (oddTupleLang A (2 ^ k - 1)) := by
  have hqs : ∀ i : Fin (2 ^ k - 1), ∃ p : ClockedProg, ∀ z : Word, p.eval z = tupleProj i.val z :=
    fun i => ClockedProg.ofCorePolyTimeFn (core_tupleProj i.val)
  let progs : Fin (2 ^ k - 1) → ClockedProg := fun i => Classical.choose (hqs i)
  have hspec : ∀ (i : Fin (2 ^ k - 1)) (z : Word), (progs i).eval z = tupleProj i.val z :=
    fun i => Classical.choose_spec (hqs i)
  obtain ⟨M, hM⟩ := bgo89_det_k_adaptive_recovers_census k progs
  refine ⟨M, fun z => ?_⟩
  have h := (hM A z).2.2
  simpa only [oddTupleLang, hspec] using h

/-- Parallel-to-census oracle `parEvalThreshOracle A M`: given `pairWord x (List.replicate t true)`
for a deterministic `(2^k - 1)`-parallel machine `M`, answers `true` iff `M`'s census count
`C_{2^k - 1}^A(M.queries x)` is at least `t`, together with exact answer-vector reconstruction
when `M` is symmetric (depends only on the census count). -/
def IsCensusDependent {m : Nat} (M : DetParOracleMach m) : Prop :=
  ∃ g : Word → Nat → Bool, ∀ (A : Oracle) (x : Word),
    M.run A x = g x (censusCount A m (M.queries x))

/-- **Immediate Contrast (`bgo89_det_k_adaptive_simulates_2powk_minus_1_parallel`):**
For every `k : Nat`, every oracle `A`, and every deterministic `(2^k - 1)`-parallel machine `M`
whose output is a polynomial-time function of the census count `C_{2^k - 1}^A(M.queries x)` (for
example `Odd_{2^k - 1}^A`, `AND_{2^k - 1}^A`, `OR_{2^k - 1}^A`, or any threshold / Boolean
hierarchy predicate on `2^k - 1` queries), `k` adaptive deterministic queries to the
census-threshold oracle `censusThreshOracle A` recover `C_{2^k - 1}^A(M.queries x)` exactly and
decide `M.run A` in `P^{(censusThreshOracle A)[k]}` — demonstrating the exponential `2^k - 1` vs
`k` adaptivity gap between deterministic and nondeterministic bounded queries. -/
theorem bgo89_det_k_adaptive_simulates_2powk_minus_1_parallel
    (A : Oracle) (k : Nat) (M : DetParOracleMach (2 ^ k - 1))
    (g : Word → Nat → Bool)
    (hg_poly : ∀ c : Nat, c < 2 ^ k → InP (fun x => g x c))
    (hM_sym : ∀ (B : Oracle) (x : Word), M.run B x = g x (censusCount B (2 ^ k - 1) (M.queries x))) :
    InPQuery (censusThreshOracle A) k (M.run A) := by
  obtain ⟨Mbin, hMbin⟩ := bgo89_det_k_adaptive_recovers_census k M.queryProgs
  have hdec : InP (fun z : Word =>
      if (sndWord z).length = k then g (fstWord z) (msbVal (sndWord z)) else false) := by
    have haux : ∀ (words : List Word),
        (∀ w ∈ words, w.length = k) →
        InP (fun z : Word => if sndWord z ∈ words then g (fstWord z) (msbVal (sndWord z)) else false) := by
      intro words hw
      induction words with
      | nil => exact inP_of_eq (inP_const false) fun _ => by simp
      | cons w ws ih =>
          have hwl : w.length = k := hw w (List.mem_cons_self ..)
          have hmsb_lt : msbVal w < 2 ^ k := by
            have hlt : ∀ u : Word, msbVal u < 2 ^ u.length := by
              intro u
              induction u with
              | nil => simp [msbVal]
              | cons b bs ihu =>
                  simp only [msbVal, List.length_cons, Nat.pow_succ]
                  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, zero_add] <;> omega
            simpa [hwl] using hlt w
          have hgw : InP (fun z => g (fstWord z) (msbVal w)) :=
            inP_comp (hg_poly (msbVal w) hmsb_lt) core_fst
          have iht := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
          refine inP_of_eq (inP_ite (inP_eq_word core_snd (core_const w)) hgw iht) fun z => ?_
          by_cases heq : sndWord z = w
          · simp [heq]
          · simp [heq, beq_false_of_ne heq]
    have hlen_all : ∀ w ∈ allWordsOfLen k, w.length = k := by
      have hgen : ∀ (m : Nat) (u : Word), u ∈ allWordsOfLen m → u.length = m := by
        intro m
        induction m with
        | zero => intro u hu; simp [allWordsOfLen] at hu; subst hu; rfl
        | succ m ihm =>
            intro u hu
            simp only [allWordsOfLen, List.mem_append, List.mem_map] at hu
            rcases hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> simp [ihm v hv]
      exact hgen k
    refine inP_of_eq (haux (allWordsOfLen k) hlen_all) fun z => ?_
    by_cases hlen : (sndWord z).length = k
    · simp [hlen, mem_allWordsOfLen k (sndWord z) hlen]
    · have hnot : sndWord z ∉ allWordsOfLen k := fun hm => hlen (hlen_all _ hm)
      simp [hlen, hnot]
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn hdec
  let M' : DetOracleMach := ⟨Mbin.initProg, Mbin.queryProg, Mbin.stepProg, pOut⟩
  have hst : ∀ (x : Word) (r : Nat),
      M'.runState (censusThreshOracle A) x r = Mbin.runState (censusThreshOracle A) x r := by
    intro x r
    induction r with
    | zero => rfl
    | succ r ih => simp only [M', DetOracleMach.runState, ih]
  refine ⟨M', fun x => ?_⟩
  obtain ⟨hlen, hval, _⟩ := hMbin A x
  simp only [DetOracleMach.run, hst, M', hpOut, fstWord_pairWord, sndWord_pairWord,
    List.headD_cons, hlen, ↓reduceIte, hval]
  exact (hM_sym A x).symm

end PNP.BGO89

