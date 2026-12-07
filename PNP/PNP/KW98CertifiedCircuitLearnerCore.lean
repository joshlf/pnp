/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.KW98SelfReducibleLearnerAndCollapseCore

/-!
# Concrete 3-CNF, Self-Reducibility Certification, and the `ZPP^{NP}` Circuit Learner

This module develops the self-reducibility certification and exact circuit-learning engine
underlying the `PH = ZPP^{NP}` collapse theorem of Johannes Köbler and Osamu Watanabe (1998),
*"New Collapse Consequences of `NP` Having Small Circuits"*, *SIAM Journal on Computing*
**27**(3):632–646 (`doi:10.1137/s0097539795296206`; preliminary version *22nd ICALP '95*,
LNCS 944, pp. 196–207, `doi:10.1007/3-540-60084-1_74`).

## Contents

1. **Concrete Fixed-Width 3-CNF and Constructive Tseitin Cook–Levin (`sat_in_ppoly_iff_np_in_ppoly`):**
   A concrete fixed-width 3-CNF language `satLang` with polynomial-time verifier (`satLang_inNP`)
   and a constructive Tseitin circuit-to-3-CNF compilation showing that `satLang ∈ P/poly` iff
   every language in `NP` lies in `P/poly`.
2. **Self-Reducible Specifications (`SelfRedSpec`) and Zero-Error Certification:**
   A concrete `PolyProg`-implementable self-reducibility interface with strong-induction
   equivalence `SelfRedSpec.consistent_iff_eq_lang`, instantiated for both `satLang`
   (`satSelfRedSpec`, `selfRedConsistent_iff_eq_sat`) and arbitrary `NP` prefix-extension
   languages (`prefixSelfRedSpec`, `prefixSelfRedConsistent_iff_eq_prefixLang`).
3. **Fixed-Width Circuit Encoding and Universal `PolyProg` Evaluator:**
   Fixed-width bitstring encoding of well-formed fan-in-2 circuits (`encodeCircuit`,
   `decodeCircuit`) and a polynomial-time universal circuit evaluator `evalCircuitProg`.
-/

namespace PNP.KW98

/-! ## Section 1: Concrete Fixed-Width 3-CNF and Constructive Tseitin Cook–Levin

At scale `K`, a 3-CNF formula has `K` variable slots and `K` clauses of 3 extended literals each.
Each extended literal occupies `K + 2` bits: `(t0, t1, idx)` where `t0 = false` denotes constant
`t1`, and `t0 = true` denotes `xor t1 (effAssign[bitsToNat idx])`, with `effAssign[v] = assign[v]
&& active[v]`. The formula is prefixed by its `K`-bit `active` variable mask and padded to length
`cnfWordLen K = K + cnfPadBound.eval K`, so `findSplit cnfPadBound (cnfWordLen K) = some K`. -/

/-- `List.getD` helper when index is strictly in bounds. -/
private theorem kw98c_getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `List.getD` helper when index is out of bounds. -/
private theorem kw98c_getD_ge {α : Type} (l : List α) (d : α) {i : Nat} (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- `slicePad w 0 w.length = w`. -/
private theorem kw98c_slicePad_self (w : Word) : slicePad w 0 w.length = w := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < w.length := by simpa using hi
    simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
    exact kw98c_getD_lt w false hi'

/-- Converts a `Word` to a `BinVec m` by padding out-of-bounds indices with `false`. -/
def wordToBinVec (m : Nat) (w : Word) : BinVec m :=
  fun i => w.getD i.1 false

/-- `List.ofFn (wordToBinVec m w) = slicePad w 0 m`. -/
theorem list_ofFn_wordToBinVec (m : Nat) (w : Word) :
    List.ofFn (wordToBinVec m w) = slicePad w 0 m := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [wordToBinVec, slicePad]

/-- When `w.length = m`, `List.ofFn (wordToBinVec m w) = w`. -/
theorem list_ofFn_wordToBinVec_eq {m : Nat} {w : Word} (hw : w.length = m) :
    List.ofFn (wordToBinVec m w) = w := by
  rw [list_ofFn_wordToBinVec, ← hw]
  exact kw98c_slicePad_self w

/-- Quadratic padding bound for 3-CNF words so `findSplit cnfPadBound (cnfWordLen K) = some K`. -/
def cnfPadBound : PolyBound := { coeff := 8, deg := 2 }

/-- Bit-width of a single extended literal at scale `K`: 2 tag bits plus `K`-bit index. -/
def cnfLitWidth (K : Nat) : Nat := K + 2

/-- Bit-width of a single 3-literal clause at scale `K`. -/
def cnfClauseWidth (K : Nat) : Nat := 3 * cnfLitWidth K

/-- Total encoded length of a 3-CNF word at scale `K`: `K + cnfPadBound.eval K`. -/
def cnfWordLen (K : Nat) : Nat := K + cnfPadBound.eval K

/-- `PolyExpr` for `cnfLitWidth K`. -/
def cnfLitWidthExpr : PolyExpr := .add .varN (.const 2)

/-- `PolyExpr` for `cnfClauseWidth K`. -/
def cnfClauseWidthExpr : PolyExpr := .mul (.const 3) cnfLitWidthExpr

/-- `PolyExpr` for `K * cnfClauseWidth K` (the clause payload bit-length). -/
def cnfClausesLenExpr : PolyExpr := .mul .varN cnfClauseWidthExpr

/-- `PolyExpr` for `cnfWordLen K`. -/
def cnfWordLenExpr : PolyExpr := .add .varN cnfPadBound.toPolyExpr

/-- `cnfWordLenExpr.eval K = cnfWordLen K`. -/
@[simp] theorem cnfWordLenExpr_eval (K : Nat) : cnfWordLenExpr.eval K = cnfWordLen K := by
  simp [cnfWordLenExpr, cnfWordLen, PolyExpr.eval, PolyBound.eval_toPolyExpr]

/-- Payload `2 * K + K * cnfClauseWidth K` fits inside `cnfWordLen K`. -/
theorem cnfPayload_le_cnfWordLen (K : Nat) :
    2 * K + K * cnfClauseWidth K ≤ cnfWordLen K := by
  simp only [cnfWordLen, cnfPadBound, PolyBound.eval, cnfClauseWidth, cnfLitWidth]
  have h : K + K * (3 * (K + 2)) ≤ 8 * (K + 1) ^ 2 := by nlinarith
  omega

/-- Evaluates a single extended literal bit-slice `lit` of width `K + 2` under `effAssign`. -/
def evalExtLitBits (K : Nat) (effAssign lit : Word) : Bool :=
  let t0 := lit.getD 0 false
  let t1 := lit.getD 1 false
  let v := bitsToNat (slicePad lit 2 K)
  if t0 then xor t1 (effAssign.getD v false) else t1

/-- Evaluates a 3-literal clause bit-slice `cl` of width `3 * (K + 2)` under `effAssign`. -/
def evalClauseBits (K : Nat) (effAssign cl : Word) : Bool :=
  evalExtLitBits K effAssign (slicePad cl 0 (cnfLitWidth K)) ||
  evalExtLitBits K effAssign (slicePad cl (cnfLitWidth K) (cnfLitWidth K)) ||
  evalExtLitBits K effAssign (slicePad cl (2 * cnfLitWidth K) (cnfLitWidth K))

/-- Evaluates a stream of `rem` clauses stored consecutively in `clStream` under `effAssign`. -/
def evalClauseStream (K : Nat) (effAssign : Word) : Nat → Word → Bool
  | 0, _ => true
  | rem + 1, stream =>
    evalClauseBits K effAssign (slicePad stream 0 (cnfClauseWidth K)) &&
      evalClauseStream K effAssign rem (slicePad stream (cnfClauseWidth K) (K * cnfClauseWidth K))

/-- Combines `assign`, `active`, and `forced` bitvectors: free variables (`active[v] = true`) take
`assign[v]` while fixed variables (`active[v] = false`) take `forced[v]`. -/
def effectiveAssign (K : Nat) (active forced assign : Word) : Word :=
  binOpPad (· || ·) (binOpPad (· && ·) (slicePad assign 0 K) active)
    (binOpPad (· && ·) forced (active.map (! ·)))

/-- Evaluates the 3-CNF word `w` at scale `K` under Boolean assignment `assign`, using the leading
`K`-bit `active` mask and next `K`-bit `forced` assignment header of `w`. -/
def evalCNF3Bit (K : Nat) (w assign : Word) : Bool :=
  let active := slicePad w 0 K
  let forced := slicePad w K K
  let eff := effectiveAssign K active forced assign
  evalClauseStream K eff K (slicePad w (2 * K) (K * cnfClauseWidth K))

/-- `evalClauseStream` checks every clause `0 .. rem - 1` when `rem ≤ K`. -/
theorem evalClauseStream_eq_all (K : Nat) (eff stream : Word) (rem : Nat) (hRem : rem ≤ K) :
    evalClauseStream K eff rem (slicePad stream 0 (K * cnfClauseWidth K)) = true ↔
      ∀ c, c < rem →
        evalClauseBits K eff (slicePad stream (c * cnfClauseWidth K) (cnfClauseWidth K)) = true := by
  have hEqStream : ∀ (r' : Nat) (s₁ s₂ : Word),
      (∀ j, j < r' * cnfClauseWidth K → s₁.getD j false = s₂.getD j false) →
      evalClauseStream K eff r' s₁ = evalClauseStream K eff r' s₂ := by
    intro r'
    induction r' with
    | zero => intro _ _ _; rfl
    | succ r' ihr =>
      intro s₁ s₂ hEq
      simp only [evalClauseStream]
      have hHead : slicePad s₁ 0 (cnfClauseWidth K) = slicePad s₂ 0 (cnfClauseWidth K) := by
        apply List.ext_getElem
        · simp
        · intro j hj _
          have hj' : j < cnfClauseWidth K := by simpa using hj
          simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
          exact hEq j (lt_of_lt_of_le hj' (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      have hTail : evalClauseStream K eff r' (slicePad s₁ (cnfClauseWidth K) (K * cnfClauseWidth K)) =
          evalClauseStream K eff r' (slicePad s₂ (cnfClauseWidth K) (K * cnfClauseWidth K)) := by
        apply ihr
        intro j hj
        by_cases hjK : j < K * cnfClauseWidth K
        · rw [kw98c_getD_lt _ _ (by simp [hjK]), kw98c_getD_lt _ _ (by simp [hjK])]
          simp only [slicePad, List.getElem_map, List.getElem_range]
          exact hEq (cnfClauseWidth K + j) (by
            have hmul : (r' + 1) * cnfClauseWidth K = cnfClauseWidth K + r' * cnfClauseWidth K := by ring
            omega)
        · rw [kw98c_getD_ge _ _ (by simp; omega), kw98c_getD_ge _ _ (by simp; omega)]
      rw [hHead, hTail]
  have hGen : ∀ (r off : Nat), off + r * cnfClauseWidth K ≤ K * cnfClauseWidth K →
      (evalClauseStream K eff r (slicePad stream off (K * cnfClauseWidth K)) = true ↔
        ∀ c, c < r →
          evalClauseBits K eff (slicePad stream (off + c * cnfClauseWidth K) (cnfClauseWidth K)) = true) := by
    intro r
    induction r with
    | zero => intro off _; simp [evalClauseStream]
    | succ r ih =>
      intro off hoff
      have hW : cnfClauseWidth K ≤ K * cnfClauseWidth K := by
        have hK : 1 ≤ K := by
          by_contra hlt; have h0 : K = 0 := by omega
          subst h0; simp [cnfClauseWidth, cnfLitWidth] at hoff
        calc cnfClauseWidth K = 1 * cnfClauseWidth K := (Nat.one_mul _).symm
          _ ≤ K * cnfClauseWidth K := Nat.mul_le_mul_right _ hK
      have hSlice0 : slicePad (slicePad stream off (K * cnfClauseWidth K)) 0 (cnfClauseWidth K) =
          slicePad stream off (cnfClauseWidth K) := by
        apply List.ext_getElem
        · simp
        · intro i h1 _
          have hi : i < cnfClauseWidth K := by simpa using h1
          have hiK : i < K * cnfClauseWidth K := lt_of_lt_of_le hi hW
          simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
          rw [kw98c_getD_lt _ _ (by simp [hiK])]
          simp only [List.getElem_map, List.getElem_range]
      have hShift : evalClauseStream K eff r
            (slicePad (slicePad stream off (K * cnfClauseWidth K))
              (cnfClauseWidth K) (K * cnfClauseWidth K)) =
          evalClauseStream K eff r (slicePad stream (off + cnfClauseWidth K) (K * cnfClauseWidth K)) := by
        apply hEqStream
        intro j hj
        have hmul : (r + 1) * cnfClauseWidth K = cnfClauseWidth K + r * cnfClauseWidth K := by ring
        have hjLen : j < K * cnfClauseWidth K := by omega
        have hjl : cnfClauseWidth K + j < K * cnfClauseWidth K := by omega
        rw [kw98c_getD_lt _ _ (by simp [hjLen]), kw98c_getD_lt _ _ (by simp [hjLen])]
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by simp [hjl])]
        simp only [List.getElem_map, List.getElem_range, Nat.add_assoc]
      have hmul : (r + 1) * cnfClauseWidth K = cnfClauseWidth K + r * cnfClauseWidth K := by ring
      simp only [evalClauseStream, hSlice0, Bool.and_eq_true]
      rw [hShift, ih (off + cnfClauseWidth K) (by omega)]
      constructor
      · rintro ⟨h0, hrest⟩ c hc
        cases c with
        | zero => simpa using h0
        | succ c =>
          have := hrest c (by omega)
          have hadd : off + cnfClauseWidth K + c * cnfClauseWidth K =
              off + (c + 1) * cnfClauseWidth K := by ring
          rwa [hadd] at this
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ r), fun c hc => ?_⟩
        have hadd : off + cnfClauseWidth K + c * cnfClauseWidth K =
            off + (c + 1) * cnfClauseWidth K := by ring
        rw [hadd]
        exact hall (c + 1) (by omega)
  simpa using hGen rem 0 (by simpa using Nat.mul_le_mul_right (cnfClauseWidth K) hRem)

/-- Concrete fixed-width 3-CNF satisfiability language `satLang`. -/
def satLang : Lang := fun x =>
  match findSplit cnfPadBound x.length with
  | none => false
  | some K => decide (∃ a : BinVec K, evalCNF3Bit K x (List.ofFn a) = true)

/-- Helper `PolyProg` computing `a || b` via De Morgan `¬(¬a ∧ ¬b)`. -/
def progBitOr (p q : PolyProg) : PolyProg :=
  .bitNot (.bitAnd (.bitNot p) (.bitNot q))

/-- Exact evaluation of `progBitOr` on equal-length bitvectors. -/
theorem progBitOr_eval_vec (p q : PolyProg) (n : Nat) (xs : Word)
    (hlen : (p.eval n xs).length = (q.eval n xs).length) :
    (progBitOr p q).eval n xs = binOpPad (· || ·) (p.eval n xs) (q.eval n xs) := by
  simp only [progBitOr, PolyProg.eval]
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hiP : i < (p.eval n xs).length := by simpa using hi
    have hiQ : i < (q.eval n xs).length := by omega
    simp only [binOpPad, List.getElem_map, List.getElem_range]
    rw [kw98c_getD_lt _ _ (by simp [hiP]), kw98c_getD_lt _ _ (by simp [hiQ]),
      kw98c_getD_lt _ _ hiP, kw98c_getD_lt _ _ hiQ]
    simp only [List.getElem_map, Bool.not_and, Bool.not_not]

/-- Exact evaluation of `progBitOr` on single-bit outputs. -/
theorem progBitOr_eval_bit (p q : PolyProg) (n : Nat) (xs : Word) {a b : Bool}
    (hp : p.eval n xs = [a]) (hq : q.eval n xs = [b]) :
    (progBitOr p q).eval n xs = [a || b] := by
  simp [progBitOr, PolyProg.eval, hp, hq, binOpPad]

/-- Helper `PolyProg` evaluating one extended literal at offset `off` (length `K + 2`) inside its
input, given `effAssign` of length `K` at offset `effOff`. -/
def evalExtLitProg (effOff litOff : PolyExpr) : PolyProg :=
  let t0 := PolyProg.slice litOff (.const 1)
  let t1 := PolyProg.slice (.add litOff (.const 1)) (.const 1)
  let vBits := PolyProg.slice (.add litOff (.const 2)) .varN
  let eff := PolyProg.slice effOff .varN
  let varVal := PolyProg.dynLookup eff vBits
  .mux t0 (.reduceXor (.concat t1 varVal)) t1

/-- Exact evaluation of `evalExtLitProg`. -/
theorem evalExtLitProg_eval (effOff litOff : PolyExpr) (K : Nat) (xs : Word) :
    (evalExtLitProg effOff litOff).eval K xs =
      [evalExtLitBits K (slicePad xs (effOff.eval K) K)
        (slicePad xs (litOff.eval K) (cnfLitWidth K))] := by
  have h0 : (slicePad xs (litOff.eval K) 1).headD false = xs.getD (litOff.eval K) false := by
    simp [slicePad]
  have h1 : slicePad xs (litOff.eval K + 1) 1 = [xs.getD (litOff.eval K + 1) false] := by
    simp [slicePad]
  have hl0 : (slicePad xs (litOff.eval K) (K + 2)).getD 0 false = xs.getD (litOff.eval K) false := by
    rw [kw98c_getD_lt _ _ (by simp)]; simp [slicePad]
  have hl1 : (slicePad xs (litOff.eval K) (K + 2)).getD 1 false =
      xs.getD (litOff.eval K + 1) false := by
    rw [kw98c_getD_lt _ _ (by simp)]; simp [slicePad]
  have hidx : slicePad (slicePad xs (litOff.eval K) (K + 2)) 2 K =
      slicePad xs (litOff.eval K + 2) K := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, Nat.add_assoc]
  simp only [evalExtLitProg, PolyProg.eval, PolyExpr.eval, evalExtLitBits, cnfLitWidth,
    h0, h1, hl0, hl1, hidx]
  cases xs.getD (litOff.eval K) false
  · simp [slicePad]
  · simp

/-- Helper `PolyProg` evaluating a 3-literal clause at `clOff` given `effAssign` at `effOff`. -/
def evalClauseProg (effOff clOff : PolyExpr) : PolyProg :=
  let l0 := evalExtLitProg effOff clOff
  let l1 := evalExtLitProg effOff (.add clOff cnfLitWidthExpr)
  let l2 := evalExtLitProg effOff (.add clOff (.mul (.const 2) cnfLitWidthExpr))
  progBitOr (progBitOr l0 l1) l2

/-- Exact evaluation of `evalClauseProg`. -/
theorem evalClauseProg_eval (effOff clOff : PolyExpr) (K : Nat) (xs : Word) :
    (evalClauseProg effOff clOff).eval K xs =
      [evalClauseBits K (slicePad xs (effOff.eval K) K)
        (slicePad xs (clOff.eval K) (cnfClauseWidth K))] := by
  simp only [evalClauseProg, evalClauseBits]
  rw [progBitOr_eval_bit _ _ K xs
    (progBitOr_eval_bit _ _ K xs (evalExtLitProg_eval ..) (evalExtLitProg_eval ..))
    (evalExtLitProg_eval ..)]
  have hSub : ∀ j, j < 3 →
      slicePad (slicePad xs (clOff.eval K) (cnfClauseWidth K)) (j * cnfLitWidth K) (cnfLitWidth K) =
      slicePad xs (clOff.eval K + j * cnfLitWidth K) (cnfLitWidth K) := by
    intro j hj
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < cnfLitWidth K := by simpa using hi
      have hlt : j * cnfLitWidth K + i < cnfClauseWidth K := by
        simp only [cnfClauseWidth, cnfLitWidth] at hi' ⊢; nlinarith
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp [hlt])]
      simp only [List.getElem_map, List.getElem_range, Nat.add_assoc]
  have h0 : slicePad (slicePad xs (clOff.eval K) (cnfClauseWidth K)) 0 (cnfLitWidth K) =
      slicePad xs (clOff.eval K) (cnfLitWidth K) := by simpa using hSub 0 (by omega)
  have h1 : slicePad (slicePad xs (clOff.eval K) (cnfClauseWidth K)) (cnfLitWidth K) (cnfLitWidth K) =
      slicePad xs (clOff.eval K + cnfLitWidth K) (cnfLitWidth K) := by simpa using hSub 1 (by omega)
  have h2 := hSub 2 (by omega)
  rw [h0, h1, h2]
  simp only [PolyExpr.eval, cnfLitWidthExpr, cnfLitWidth]

/-- `PolyProg` evaluating `evalCNF3Bit K word assign` on input `word (cnfWordLen K) ++ assign (≥ K)`
at scale `K`. -/
def evalCNF3Prog : PolyProg :=
  let active := PolyProg.slice (.const 0) .varN
  let forced := PolyProg.slice .varN .varN
  let assign := PolyProg.slice cnfWordLenExpr .varN
  let eff := progBitOr (PolyProg.bitAnd assign active) (PolyProg.bitAnd forced (.bitNot active))
  let clauses := PolyProg.slice (.mul (.const 2) .varN) cnfClausesLenExpr
  let packed := PolyProg.concat eff clauses
  let inLen := PolyExpr.add .varN cnfClausesLenExpr
  let stAccOff := inLen
  let stStreamOff := PolyExpr.add inLen (.const 1)
  let initSt := PolyProg.concat (.constBits [true]) (.slice .varN cnfClausesLenExpr)
  let clVal := evalClauseProg (.const 0) stStreamOff
  let nextAcc := PolyProg.bitAnd (.slice stAccOff (.const 1)) clVal
  let nextStream := PolyProg.slice (.add stStreamOff cnfClauseWidthExpr) cnfClausesLenExpr
  let stepSt := PolyProg.concat nextAcc nextStream
  .comp packed (.comp (.forRange .varN (.const 0) initSt stepSt) (.slice (.const 0) (.const 1)))

/-- Exact evaluation of `evalCNF3Prog` on `word ++ assign` when `word.length = cnfWordLen K`. -/
theorem evalCNF3Prog_eval (K : Nat) (word assign : Word) (hw : word.length = cnfWordLen K) :
    evalCNF3Prog.eval K (word ++ assign) = [evalCNF3Bit K word assign] := by
  have hPay := cnfPayload_le_cnfWordLen K
  have hActive : slicePad (word ++ assign) 0 K = slicePad word 0 K := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [kw98c_getD_lt _ _ (by simp [hw]; omega), List.getElem_append_left (by omega),
        kw98c_getD_lt _ _ (by omega)]
  have hForced : slicePad (word ++ assign) K K = slicePad word K K := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp [hw]; omega), List.getElem_append_left (by omega),
        kw98c_getD_lt _ _ (by omega)]
  have hAssign : slicePad (word ++ assign) (cnfWordLen K) K = slicePad assign 0 K := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      by_cases hia : i < assign.length
      · rw [kw98c_getD_lt _ _ (by simp [hw]; omega), List.getElem_append_right (by omega),
          kw98c_getD_lt _ _ hia]
        simp [hw]
      · rw [kw98c_getD_ge _ _ (by simp [hw]; omega), kw98c_getD_ge _ _ (by omega)]
  have hClauses : slicePad (word ++ assign) (2 * K) (K * cnfClauseWidth K) =
      slicePad word (2 * K) (K * cnfClauseWidth K) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < K * cnfClauseWidth K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp [hw]; omega),
        List.getElem_append_left (by omega : 2 * K + i < word.length),
        kw98c_getD_lt _ _ (by omega : 2 * K + i < word.length)]
  let eff := effectiveAssign K (slicePad word 0 K) (slicePad word K K) assign
  let cls := slicePad word (2 * K) (K * cnfClauseWidth K)
  have hEffLen : eff.length = K := by simp [eff, effectiveAssign]
  have hClsLen : cls.length = K * cnfClauseWidth K := by simp [cls]
  let inVals := eff ++ cls
  have hInLen : inVals.length = K + K * cnfClauseWidth K := by simp [inVals, hEffLen, hClsLen]
  have hEffProg : (progBitOr
      (PolyProg.bitAnd (PolyProg.slice cnfWordLenExpr .varN) (PolyProg.slice (.const 0) .varN))
      (PolyProg.bitAnd (PolyProg.slice .varN .varN) (.bitNot (PolyProg.slice (.const 0) .varN)))).eval K
      (word ++ assign) = eff := by
    rw [progBitOr_eval_vec _ _ K (word ++ assign) (by simp [PolyProg.eval])]
    simp only [PolyProg.eval, PolyExpr.eval, cnfWordLenExpr_eval, hActive, hForced, hAssign,
      eff, effectiveAssign]
  have hInit : [true] ++ slicePad inVals K (K * cnfClauseWidth K) = true :: cls := by
    have hsp : slicePad inVals K (K * cnfClauseWidth K) = cls := by
      apply List.ext_getElem
      · simp [hClsLen]
      · intro i hi _
        have hi' : i < K * cnfClauseWidth K := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by simp [inVals, hEffLen, hClsLen]; omega),
          List.getElem_append_right (by rw [hEffLen]; omega)]
        simp [hEffLen]
    rw [hsp]; rfl
  let stepFn := (PolyProg.concat
    (PolyProg.bitAnd (PolyProg.slice (PolyExpr.add .varN cnfClausesLenExpr) (.const 1))
      (evalClauseProg (.const 0) (PolyExpr.add (PolyExpr.add .varN cnfClausesLenExpr) (.const 1))))
    (PolyProg.slice
      (PolyExpr.add (PolyExpr.add (PolyExpr.add .varN cnfClausesLenExpr) (.const 1)) cnfClauseWidthExpr)
      cnfClausesLenExpr)).eval K
  have hLoop : ∀ (rem idx : Nat) (acc : Bool) (stream : Word),
      stream.length = K * cnfClauseWidth K →
      (forRangeAux stepFn inVals 0 (1 + K * cnfClauseWidth K) rem idx (acc :: stream)).getD 0 false =
        (acc && evalClauseStream K eff rem stream) := by
    intro rem
    induction rem with
    | zero => intro idx acc stream _; simp [forRangeAux, evalClauseStream]
    | succ rem ih =>
      intro idx acc stream hSL
      have hNat0 : natToBits 0 idx = [] := rfl
      simp only [forRangeAux, hNat0, List.append_nil]
      have hStepVal : stepFn (inVals ++ (acc :: stream)) =
          (acc && evalClauseBits K eff (slicePad stream 0 (cnfClauseWidth K))) ::
            slicePad stream (cnfClauseWidth K) (K * cnfClauseWidth K) := by
        simp only [stepFn, PolyProg.eval, PolyExpr.eval, cnfClausesLenExpr, cnfClauseWidthExpr,
          cnfLitWidthExpr, cnfClauseWidth, cnfLitWidth]
        have hAccS : slicePad (inVals ++ acc :: stream) (K + K * (3 * (K + 2))) 1 = [acc] := by
          apply List.ext_getElem
          · simp
          · intro j hj _
            have hj0 : j = 0 := by simpa using hj
            subst hj0
            simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero]
            rw [kw98c_getD_lt _ _ (by simp [hInLen, cnfClauseWidth, cnfLitWidth]),
              List.getElem_append_right (by rw [hInLen]; simp [cnfClauseWidth, cnfLitWidth])]
            simp [hInLen, cnfClauseWidth, cnfLitWidth]
        have hEffS : slicePad (inVals ++ acc :: stream) 0 K = eff := by
          apply List.ext_getElem
          · simp [hEffLen]
          · intro j hj _
            have hj' : j < K := by simpa using hj
            simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
            rw [kw98c_getD_lt _ _ (by simp [inVals, hEffLen, hClsLen]; omega),
              List.getElem_append_left (by simp [inVals, hEffLen]; omega),
              List.getElem_append_left (by omega)]
        have hClS : slicePad (inVals ++ acc :: stream) (K + K * (3 * (K + 2)) + 1)
            (cnfClauseWidth K) = slicePad stream 0 (cnfClauseWidth K) := by
          apply List.ext_getElem
          · simp
          · intro j hj _
            have hj' : j < cnfClauseWidth K := by simpa using hj
            simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
            by_cases hjs : j < stream.length
            · rw [kw98c_getD_lt _ _ (by simp [hInLen, cnfClauseWidth, cnfLitWidth]; omega),
                List.getElem_append_right (by rw [hInLen]; simp [cnfClauseWidth, cnfLitWidth]; omega),
                kw98c_getD_lt _ _ hjs]
              have hsub : K + K * (3 * (K + 2)) + 1 + j - inVals.length = j + 1 := by
                rw [hInLen]; simp [cnfClauseWidth, cnfLitWidth]; omega
              simp [hsub]
            · rw [kw98c_getD_ge _ _ (by simp [hInLen, cnfClauseWidth, cnfLitWidth]; omega),
                kw98c_getD_ge _ _ (by omega)]
        have hTailS : slicePad (inVals ++ acc :: stream)
            (K + K * (3 * (K + 2)) + 1 + 3 * (K + 2)) (K * (3 * (K + 2))) =
            slicePad stream (cnfClauseWidth K) (K * cnfClauseWidth K) := by
          apply List.ext_getElem
          · simp [cnfClauseWidth, cnfLitWidth]
          · intro j hj _
            have hj' : j < K * (3 * (K + 2)) := by simpa using hj
            simp only [slicePad, List.getElem_map, List.getElem_range, cnfClauseWidth, cnfLitWidth]
            by_cases hjs : 3 * (K + 2) + j < stream.length
            · rw [kw98c_getD_lt _ _ (by simp [hInLen, cnfClauseWidth, cnfLitWidth]; omega),
                List.getElem_append_right (by rw [hInLen]; simp [cnfClauseWidth, cnfLitWidth]; omega),
                kw98c_getD_lt _ _ hjs]
              have hsub : K + K * (3 * (K + 2)) + 1 + 3 * (K + 2) + j - inVals.length =
                  (3 * (K + 2) + j) + 1 := by
                rw [hInLen]; simp [cnfClauseWidth, cnfLitWidth]; omega
              simp [hsub]
            · rw [kw98c_getD_ge _ _ (by simp [hInLen, cnfClauseWidth, cnfLitWidth]; omega),
                kw98c_getD_ge _ _ (by omega)]
        rw [hAccS, evalClauseProg_eval]
        simp only [PolyExpr.eval]
        rw [hEffS, hClS, hTailS]
        simp only [binOpPad, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
          List.getD_cons_zero, List.cons_append, List.nil_append]
        rfl
      rw [hStepVal]
      have hPad : slicePad
          ((acc && evalClauseBits K eff (slicePad stream 0 (cnfClauseWidth K))) ::
            slicePad stream (cnfClauseWidth K) (K * cnfClauseWidth K))
          0 (1 + K * cnfClauseWidth K) =
          (acc && evalClauseBits K eff (slicePad stream 0 (cnfClauseWidth K))) ::
            slicePad stream (cnfClauseWidth K) (K * cnfClauseWidth K) := by
        simpa [Nat.add_comm] using kw98c_slicePad_self
          ((acc && evalClauseBits K eff (slicePad stream 0 (cnfClauseWidth K))) ::
            slicePad stream (cnfClauseWidth K) (K * cnfClauseWidth K))
      rw [hPad, ih (idx + 1) _ _ (by simp), evalClauseStream, Bool.and_assoc]
  simp only [evalCNF3Prog, PolyProg.eval]
  rw [hEffProg]
  simp only [PolyExpr.eval, cnfClausesLenExpr, cnfClauseWidthExpr, cnfLitWidthExpr]
  rw [show K * (3 * (K + 2)) = K * cnfClauseWidth K from rfl, hClauses]
  change slicePad (forRangeAux stepFn inVals 0 ([true] ++ slicePad inVals K (K * cnfClauseWidth K)).length
      K 0 ([true] ++ slicePad inVals K (K * cnfClauseWidth K))) 0 1 = [evalCNF3Bit K word assign]
  rw [hInit]
  have hLenSt : (true :: cls).length = 1 + K * cnfClauseWidth K := by simp [hClsLen]; omega
  rw [hLenSt]
  simp only [slicePad, List.range_one, List.map_cons, List.map_nil, Nat.zero_add, List.cons.injEq,
    and_true]
  simpa [evalCNF3Bit, eff, cls] using hLoop K 0 true cls hClsLen

/-- `satLang` belongs to `InNP` via `PolyProg.onSplit` and `evalCNF3Prog`. -/
theorem satLang_inNP : InNP satLang := by
  refine ⟨.onSplit cnfPadBound [PolyBound.lin] evalCNF3Prog, PolyBound.lin, fun x => ?_⟩
  simp only [satLang, PolyProg.acceptsAt, PolyProg.eval]
  cases hsp : findSplit cnfPadBound x.length with
  | none =>
    simp
  | some K =>
    have hxLen : x.length = cnfWordLen K := by
      have h1 := (findSplit_eq_some_iff cnfPadBound x.length K).mp hsp
      simp [cnfWordLen, h1]
    have hKLe : K ≤ x.length := by rw [hxLen]; simp [cnfWordLen]
    have hKLtLin : K ≤ PolyBound.lin.eval x.length := by
      simp [PolyBound.lin, PolyBound.eval]; omega
    have hRun : ∀ y : BinVec (PolyBound.lin.eval x.length),
        (evalCNF3Prog.eval K (slicePad (x ++ List.ofFn y) 0 x.length ++
          unpackSplitBlocks K x.length [PolyBound.lin] x.length (x ++ List.ofFn y))).headD false =
        evalCNF3Bit K x (List.ofFn (fun i : Fin K => y ⟨i.1, lt_of_lt_of_le i.2 hKLtLin⟩)) := by
      intro y
      have hHead : slicePad (x ++ List.ofFn y) 0 x.length = x := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < x.length := by simpa using hi
          simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
          rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left hi']
      have hTail : unpackSplitBlocks K x.length [PolyBound.lin] x.length (x ++ List.ofFn y) =
          slicePad (List.ofFn y) 0 (PolyBound.lin.eval K) := by
        simp only [unpackSplitBlocks, List.append_nil]
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < PolyBound.lin.eval K := by simpa using hi
          have hiy : i < (List.ofFn y).length := by
            simp only [List.length_ofFn]
            exact lt_of_lt_of_le hi' (PolyBound.eval_mono PolyBound.lin hKLe)
          simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
          rw [kw98c_getD_lt _ _ (by simp only [List.length_append, List.length_ofFn] at hiy ⊢; omega),
            List.getElem_append_right (by omega), kw98c_getD_lt _ _ hiy]
          simp
      rw [hHead, hTail, evalCNF3Prog_eval K x _ hxLen]
      simp only [List.headD_cons, evalCNF3Bit]
      have hAssignEq : slicePad (slicePad (List.ofFn y) 0 (PolyBound.lin.eval K)) 0 K =
          slicePad (List.ofFn (fun i : Fin K => y ⟨i.1, lt_of_lt_of_le i.2 hKLtLin⟩)) 0 K := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < K := by simpa using hi
          have hiLin : i < PolyBound.lin.eval K := by simp [PolyBound.lin, PolyBound.eval]; omega
          have hiy : i < (List.ofFn y).length := by
            simp only [List.length_ofFn]
            exact lt_of_lt_of_le hiLin (PolyBound.eval_mono PolyBound.lin hKLe)
          simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
          rw [kw98c_getD_lt _ false (by simp only [List.length_map, List.length_range]; exact hiLin),
            kw98c_getD_lt (List.ofFn _) false (by simp only [List.length_ofFn]; exact hi')]
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          rw [kw98c_getD_lt (List.ofFn y) false hiy, List.getElem_ofFn]
      simp only [effectiveAssign, hAssignEq]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨fun i => if h : i.1 < K then a ⟨i.1, h⟩ else false, ?_⟩
      rw [hRun]; simpa using ha
    · rintro ⟨y, hy⟩
      rw [hRun y] at hy
      exact ⟨fun i => y ⟨i.1, lt_of_lt_of_le i.2 hKLtLin⟩, hy⟩

/-! ### Constructive Tseitin Compilation (`sat_in_ppoly_iff_np_in_ppoly`) -/

/-- Extended literal descriptor `(isVar, polarity, varIdx)`. -/
abbrev ExtLitDesc := Bool × Bool × Nat

/-- 3-literal clause descriptor. -/
abbrev Clause3Desc := ExtLitDesc × ExtLitDesc × ExtLitDesc

/-- Constant `false` extended literal descriptor. -/
def litFalse : ExtLitDesc := (false, false, 0)

/-- Constant `true` extended literal descriptor. -/
def litTrue : ExtLitDesc := (false, true, 0)

/-- Positive variable literal `x_v`. -/
def litPos (v : Nat) : ExtLitDesc := (true, false, v)

/-- Negated variable literal `¬x_v`. -/
def litNeg (v : Nat) : ExtLitDesc := (true, true, v)

/-- Encodes a single extended literal `(t0, t1, v)` at scale `K`. -/
def encodeExtLit (K : Nat) (t0 t1 : Bool) (v : Nat) : Word :=
  t0 :: t1 :: natToBits K v

/-- Length of `encodeExtLit K t0 t1 v` is `cnfLitWidth K`. -/
@[simp] theorem encodeExtLit_length (K : Nat) (t0 t1 : Bool) (v : Nat) :
    (encodeExtLit K t0 t1 v).length = cnfLitWidth K := by
  simp [encodeExtLit, cnfLitWidth]

/-- Evaluation of `encodeExtLit K t0 t1 v` when `v < 2 ^ K`. -/
theorem evalExtLitBits_encode (K : Nat) (eff : Word) (t0 t1 : Bool) (v : Nat) (hv : v < 2 ^ K) :
    evalExtLitBits K eff (encodeExtLit K t0 t1 v) =
      if t0 then xor t1 (eff.getD v false) else t1 := by
  simp only [evalExtLitBits, encodeExtLit, List.getD_cons_zero, List.getD_cons_succ]
  have hsp : slicePad (t0 :: t1 :: natToBits K v) 2 K = natToBits K v := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp; omega)]
      simp [Nat.add_comm]
  rw [hsp, bitsToNat_natToBits hv]

/-- Encodes a 3-literal clause at scale `K`. -/
def encodeClause (K : Nat) (cl : Clause3Desc) : Word :=
  encodeExtLit K cl.1.1 cl.1.2.1 cl.1.2.2 ++
  encodeExtLit K cl.2.1.1 cl.2.1.2.1 cl.2.1.2.2 ++
  encodeExtLit K cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2

/-- Length of `encodeClause K cl` is `cnfClauseWidth K`. -/
@[simp] theorem encodeClause_length (K : Nat) (cl : Clause3Desc) :
    (encodeClause K cl).length = cnfClauseWidth K := by
  simp [encodeClause, cnfClauseWidth]; omega

/-- Evaluation of `encodeClause` when all three variable indices are `< 2 ^ K`. -/
theorem evalClauseBits_encode (K : Nat) (eff : Word) (cl : Clause3Desc)
    (h0 : cl.1.2.2 < 2 ^ K) (h1 : cl.2.1.2.2 < 2 ^ K) (h2 : cl.2.2.2.2 < 2 ^ K) :
    evalClauseBits K eff (encodeClause K cl) =
      ((if cl.1.1 then xor cl.1.2.1 (eff.getD cl.1.2.2 false) else cl.1.2.1) ||
       (if cl.2.1.1 then xor cl.2.1.2.1 (eff.getD cl.2.1.2.2 false) else cl.2.1.2.1) ||
       (if cl.2.2.1 then xor cl.2.2.2.1 (eff.getD cl.2.2.2.2 false) else cl.2.2.2.1)) := by
  simp only [evalClauseBits, encodeClause]
  have hs0 : slicePad (encodeExtLit K cl.1.1 cl.1.2.1 cl.1.2.2 ++
      encodeExtLit K cl.2.1.1 cl.2.1.2.1 cl.2.1.2.2 ++
      encodeExtLit K cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2) 0 (cnfLitWidth K) =
      encodeExtLit K cl.1.1 cl.1.2.1 cl.1.2.2 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < cnfLitWidth K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp; omega)]
  have hs1 : slicePad (encodeExtLit K cl.1.1 cl.1.2.1 cl.1.2.2 ++
      encodeExtLit K cl.2.1.1 cl.2.1.2.1 cl.2.1.2.2 ++
      encodeExtLit K cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2) (cnfLitWidth K) (cnfLitWidth K) =
      encodeExtLit K cl.2.1.1 cl.2.1.2.1 cl.2.1.2.2 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < cnfLitWidth K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp)]
      simp
  have hs2 : slicePad (encodeExtLit K cl.1.1 cl.1.2.1 cl.1.2.2 ++
      encodeExtLit K cl.2.1.1 cl.2.1.2.1 cl.2.1.2.2 ++
      encodeExtLit K cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2) (2 * cnfLitWidth K) (cnfLitWidth K) =
      encodeExtLit K cl.2.2.1 cl.2.2.2.1 cl.2.2.2.2 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < cnfLitWidth K := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      have hsub : 2 * cnfLitWidth K + i - (cnfLitWidth K + cnfLitWidth K) = i := by omega
      simp [hsub]
  rw [hs0, hs1, hs2, evalExtLitBits_encode _ _ _ _ _ h0, evalExtLitBits_encode _ _ _ _ _ h1,
    evalExtLitBits_encode _ _ _ _ _ h2]

/-- The 3 Tseitin clauses constraining gate `g` at output variable `inBits + idx`. -/
def tseitinGateClauses {inBits : Nat} (idx : Nat) (g : Gate inBits) : List Clause3Desc :=
  let v := inBits + idx
  match g with
  | .const b =>
    [((true, !b, v), litFalse, litFalse), (litTrue, litFalse, litFalse), (litTrue, litFalse, litFalse)]
  | .input i =>
    [(litPos v, litNeg i.1, litFalse), (litNeg v, litPos i.1, litFalse), (litTrue, litFalse, litFalse)]
  | .not a =>
    [(litPos v, litPos (inBits + a), litFalse), (litNeg v, litNeg (inBits + a), litFalse),
     (litTrue, litFalse, litFalse)]
  | .and a b =>
    [(litNeg v, litPos (inBits + a), litFalse), (litNeg v, litPos (inBits + b), litFalse),
     (litPos v, litNeg (inBits + a), litNeg (inBits + b))]
  | .or a b =>
    [(litPos v, litNeg (inBits + a), litFalse), (litPos v, litNeg (inBits + b), litFalse),
     (litNeg v, litPos (inBits + a), litPos (inBits + b))]

/-- `tseitinGateClauses idx g` always emits exactly 3 clauses. -/
@[simp] theorem tseitinGateClauses_length {inBits : Nat} (idx : Nat) (g : Gate inBits) :
    (tseitinGateClauses idx g).length = 3 := by
  cases g <;> rfl

/-- Scale `K` used for the Tseitin 3-CNF encoding of a circuit `c : Circuit (n + w)`. -/
def tseitinScale {n w : Nat} (c : Circuit (n + w)) : Nat :=
  n + w + 3 * c.size + 2

/-- Clause list (of exact length `tseitinScale c`) for the Tseitin encoding of `c` with leading `n`
input bits pinned to `x : BinVec n`. -/
def tseitinClauseList {n w : Nat} (c : Circuit (n + w)) (x : BinVec n) : List Clause3Desc :=
  let pinClauses := (List.finRange n).map fun i => ((true, !(x i), i.1), litFalse, litFalse)
  let gateClauses := ((List.range c.gates.length).zip c.gates).flatMap fun p =>
    tseitinGateClauses p.1 p.2
  let outClause := match c.outputs with
    | [] => (litFalse, litFalse, litFalse)
    | o :: _ => (litPos (n + w + o), litFalse, litFalse)
  let core := pinClauses ++ gateClauses ++ [outClause]
  core ++ List.replicate (tseitinScale c - core.length) (litTrue, litFalse, litFalse)

/-- Length of `flatMap (fun p => tseitinGateClauses p.1 p.2)` is `3 * l.length`. -/
private theorem flatMap_tseitinGateClauses_length {inBits : Nat} (l : List (Nat × Gate inBits)) :
    (l.flatMap fun p => tseitinGateClauses p.1 p.2).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih]; omega

/-- Length of `tseitinClauseList c x` is `tseitinScale c`. -/
theorem tseitinClauseList_length {n w : Nat} (c : Circuit (n + w)) (x : BinVec n) :
    (tseitinClauseList c x).length = tseitinScale c := by
  simp only [tseitinClauseList, List.length_append, List.length_replicate, List.length_map,
    List.length_finRange, flatMap_tseitinGateClauses_length, List.length_zip, List.length_range,
    Nat.min_self, List.length_singleton, tseitinScale, Circuit.size]
  omega

/-- Encodes `tseitinClauseList c x` into a fixed-width `cnfWordLen (tseitinScale c)`-bit word. -/
def tseitinWord {n w : Nat} (c : Circuit (n + w)) (x : BinVec n) : Word :=
  let K := tseitinScale c
  let active := List.replicate K true
  let forced := List.replicate K false
  let body := (tseitinClauseList c x).flatMap (encodeClause K)
  slicePad (active ++ forced ++ body) 0 (cnfWordLen K)

/-- Exact length of `tseitinWord c x`. -/
@[simp] theorem tseitinWord_length {n w : Nat} (c : Circuit (n + w)) (x : BinVec n) :
    (tseitinWord c x).length = cnfWordLen (tseitinScale c) := by
  simp [tseitinWord]

/-- Auxiliary lemma: `flatMap` of equal-width blocks aligns at `c * W`. -/
private theorem slicePad_flatMap_fixed {α : Type} (W : Nat) (f : α → Word)
    (hf : ∀ a, (f a).length = W) (l : List α) (c : Nat) (hc : c < l.length) :
    slicePad (l.flatMap f) (c * W) W = f (l[c]'hc) := by
  have hfl : ∀ ls : List α, (ls.flatMap f).length = ls.length * W := by
    intro ls; induction ls with | nil => simp | cons x xs ihx => simp [hf x, ihx]; ring
  induction l generalizing c with
  | nil => cases hc
  | cons a l ih =>
    cases c with
    | zero =>
      apply List.ext_getElem
      · simp [hf a]
      · intro i hi _
        have hi' : i < W := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add,
          List.flatMap_cons, List.getElem_cons_zero]
        rw [kw98c_getD_lt _ _ (by simp [hf a]; omega), List.getElem_append_left (by rw [hf a]; exact hi')]
    | succ c =>
      have hc' : c < l.length := by simpa using hc
      have hPrev := ih c hc'
      simp only [List.getElem_cons_succ]
      rw [← hPrev]
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < W := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, List.flatMap_cons]
        have hlt : c * W + i < (l.flatMap f).length := by
          rw [hfl l]
          have h1 : (c + 1) * W ≤ l.length * W := Nat.mul_le_mul_right W hc'
          have h2 : (c + 1) * W = c * W + W := by ring
          omega
        have hMulC : (c + 1) * W = W + c * W := by ring
        have hltFull : (c + 1) * W + i < (f a ++ l.flatMap f).length := by
          rw [List.length_append, hf a]; omega
        rw [kw98c_getD_lt _ _ hltFull,
          List.getElem_append_right (by rw [hf a]; omega),
          kw98c_getD_lt _ _ hlt]
        have hsub : (c + 1) * W + i - (f a).length = c * W + i := by rw [hf a]; omega
        simp [hsub]

/-- Every gate in a well-formed circuit is bounded by its index. -/
private theorem gate_bounded_of_wf {inBits : Nat} {gs : List (Gate inBits)}
    (hwf : GatesWellFormed 0 gs) (idx : Nat) (hidx : idx < gs.length) :
    (gs[idx]'hidx).Bounded idx := by
  have hAux : ∀ (off : Nat) (l : List (Gate inBits)) (j : Nat) (hj : j < l.length),
      GatesWellFormed off l → (l[j]'hj).Bounded (off + j) := by
    intro off l; induction l generalizing off with
    | nil => intro _ hj; cases hj
    | cons hd tl ih =>
      intro j hj hwfG
      cases j with
      | zero => simpa using hwfG.1
      | succ j =>
        have := ih (off + 1) j (by simpa using hj) hwfG.2
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  simpa using hAux 0 gs idx hidx hwf

/-- Every variable index referenced in `tseitinClauseList c x` is strictly below `tseitinScale c`. -/
private theorem tseitinClauseList_bounds {n w : Nat} (c : Circuit (n + w)) (hwf : c.WellFormed)
    (x : BinVec n) :
    ∀ cl ∈ tseitinClauseList c x,
      cl.1.2.2 < tseitinScale c ∧ cl.2.1.2.2 < tseitinScale c ∧ cl.2.2.2.2 < tseitinScale c := by
  intro cl hcl
  have hKpos : 0 < tseitinScale c := by simp [tseitinScale]
  simp only [tseitinClauseList, List.mem_append, List.mem_map, List.mem_finRange,
    List.mem_flatMap, List.mem_singleton, List.mem_replicate] at hcl
  rcases hcl with (((⟨i, _, rfl⟩ | ⟨⟨idx, g⟩, hmem, hclg⟩) | hOut) | ⟨_, rfl⟩)
  · exact ⟨by simp [tseitinScale]; omega, hKpos, hKpos⟩
  · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_zip, List.length_range, Nat.min_self] at hk
    simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hget
    rcases hget with ⟨rfl, rfl⟩
    have hgb := gate_bounded_of_wf hwf.1 k hk
    cases hg : c.gates[k]'hk with
    | const b =>
      simp only [hg, tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hclg
      rcases hclg with rfl | rfl | rfl <;>
        exact ⟨by simp [tseitinScale, Circuit.size, litTrue]; try omega, hKpos, hKpos⟩
    | input i =>
      simp only [hg, tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hclg
      rcases hclg with rfl | rfl | rfl <;>
        exact ⟨by simp [tseitinScale, Circuit.size, litPos, litNeg, litTrue]; try omega,
               by simp [tseitinScale, Circuit.size, litPos, litNeg, litFalse]; try omega, hKpos⟩
    | not a =>
      simp only [hg, Gate.Bounded] at hgb
      simp only [hg, tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hclg
      rcases hclg with rfl | rfl | rfl <;>
        exact ⟨by simp [tseitinScale, Circuit.size, litPos, litNeg, litTrue]; try omega,
               by simp [tseitinScale, Circuit.size, litPos, litNeg, litFalse]; try omega, hKpos⟩
    | and a b | or a b =>
      simp only [hg, Gate.Bounded] at hgb
      simp only [hg, tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hclg
      rcases hclg with rfl | rfl | rfl <;>
        exact ⟨by simp [tseitinScale, Circuit.size, litPos, litNeg]; try omega,
               by simp [tseitinScale, Circuit.size, litPos, litNeg]; try omega,
               by simp [tseitinScale, Circuit.size, litPos, litNeg, litFalse]; try omega⟩
  · cases hoc : c.outputs with
    | nil => simp [hoc] at hOut; subst hOut; exact ⟨hKpos, hKpos, hKpos⟩
    | cons o _ =>
      simp [hoc] at hOut; subst hOut
      have ho : o < c.gates.length := hwf.2 o (by simp [hoc])
      exact ⟨by simp [tseitinScale, Circuit.size, litPos]; omega, hKpos, hKpos⟩
  · exact ⟨hKpos, hKpos, hKpos⟩

/-- `evalCNF3Bit` on `tseitinWord c x` holds iff every clause in `tseitinClauseList c x` holds. -/
private theorem tseitinWord_eval_iff {n w : Nat} (c : Circuit (n + w)) (x : BinVec n)
    (a : BinVec (tseitinScale c)) :
    evalCNF3Bit (tseitinScale c) (tseitinWord c x) (List.ofFn a) = true ↔
      ∀ cl ∈ tseitinClauseList c x,
        evalClauseBits (tseitinScale c) (List.ofFn a) (encodeClause (tseitinScale c) cl) = true := by
  have hBodyLen : ((tseitinClauseList c x).flatMap (encodeClause (tseitinScale c))).length =
      tseitinScale c * cnfClauseWidth (tseitinScale c) := by
    have hfl : ∀ ls : List Clause3Desc,
        (ls.flatMap (encodeClause (tseitinScale c))).length =
          ls.length * cnfClauseWidth (tseitinScale c) := by
      intro ls; induction ls with | nil => simp | cons _ _ ih => simp [ih]; ring
    rw [hfl, tseitinClauseList_length]
  have hActive : slicePad (tseitinWord c x) 0 (tseitinScale c) = List.replicate (tseitinScale c) true := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < tseitinScale c := by simpa using hi
      have hPay := cnfPayload_le_cnfWordLen (tseitinScale c)
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add, List.getElem_replicate,
        tseitinWord]
      rw [kw98c_getD_lt _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (by simp [hi'])]
      simp
  have hEff : effectiveAssign (tseitinScale c) (slicePad (tseitinWord c x) 0 (tseitinScale c))
      (slicePad (tseitinWord c x) (tseitinScale c) (tseitinScale c)) (List.ofFn a) = List.ofFn a := by
    rw [hActive]
    apply List.ext_getElem
    · simp [effectiveAssign]
    · intro i hi _
      have hi' : i < tseitinScale c := by simpa [effectiveAssign] using hi
      simp only [effectiveAssign, binOpPad, List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ false (by simp [hi']), kw98c_getD_lt _ false (by simp [hi'])]
      simp only [List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt (slicePad (List.ofFn a) 0 (tseitinScale c)) false (by simp [hi']),
        kw98c_getD_lt (List.replicate (tseitinScale c) true) false (by simp [hi']),
        kw98c_getD_lt ((List.replicate (tseitinScale c) true).map (! ·)) false (by simp [hi'])]
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add,
        List.getElem_replicate, Bool.and_true, Bool.not_true, Bool.and_false, Bool.or_false]
      rw [kw98c_getD_lt (List.ofFn a) false (by simp [hi'])]
  have hStream : slicePad (tseitinWord c x) (2 * tseitinScale c)
      (tseitinScale c * cnfClauseWidth (tseitinScale c)) =
      slicePad ((tseitinClauseList c x).flatMap (encodeClause (tseitinScale c)))
        0 (tseitinScale c * cnfClauseWidth (tseitinScale c)) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < tseitinScale c * cnfClauseWidth (tseitinScale c) := by simpa using hi
      have hPay := cnfPayload_le_cnfWordLen (tseitinScale c)
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add, tseitinWord]
      rw [kw98c_getD_lt _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [kw98c_getD_lt _ _ (by simp [hBodyLen]; omega),
        List.getElem_append_right (by simp; omega), kw98c_getD_lt _ _ (by rw [hBodyLen]; exact hi')]
      have hsub : 2 * tseitinScale c + i - (tseitinScale c + tseitinScale c) = i := by omega
      simp [hsub]
  simp only [evalCNF3Bit]
  rw [hEff, hStream, evalClauseStream_eq_all (tseitinScale c) (List.ofFn a) _ (tseitinScale c) (le_refl _)]
  constructor
  · intro h cl hcl
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcl
    have hidxK : idx < tseitinScale c := by rwa [tseitinClauseList_length] at hidx
    have h1 := h idx hidxK
    rwa [slicePad_flatMap_fixed (cnfClauseWidth (tseitinScale c)) (encodeClause (tseitinScale c))
      (encodeClause_length (tseitinScale c)) (tseitinClauseList c x) idx hidx] at h1
  · intro h idx hidx
    have hidxL : idx < (tseitinClauseList c x).length := by rw [tseitinClauseList_length]; exact hidx
    rw [slicePad_flatMap_fixed (cnfClauseWidth (tseitinScale c)) (encodeClause (tseitinScale c))
      (encodeClause_length (tseitinScale c)) (tseitinClauseList c x) idx hidxL]
    exact h _ (List.getElem_mem hidxL)

/-- Local gate-clause equivalence: `a[inBits + idx]` satisfies `tseitinGateClauses idx g` iff it
equals `g.eval` on the assigned inputs and prior gate values. -/
private theorem tseitinGateClauses_sat_iff {inBits K idx : Nat} (g : Gate inBits)
    (hgb : g.Bounded idx) (hBound : inBits + idx < K) (a : BinVec K)
    (x : BinVec inBits) (hx : ∀ i : Fin inBits, a ⟨i.1, by omega⟩ = x i)
    (prior : List Bool) (hPrior : ∀ r (hr : r < idx), prior.getD r false = a ⟨inBits + r, by omega⟩) :
    (∀ cl ∈ tseitinGateClauses idx g, evalClauseBits K (List.ofFn a) (encodeClause K cl) = true) ↔
      a ⟨inBits + idx, hBound⟩ = g.eval x prior := by
  have hKlt : ∀ v, v < K → v < 2 ^ K := fun v hv => lt_trans hv Nat.lt_two_pow_self
  have hKpos : 0 < K := by omega
  have hGet : ∀ v (hv : v < K), (List.ofFn a).getD v false = a ⟨v, hv⟩ := fun v hv => by
    rw [kw98c_getD_lt _ _ (by simp [hv]), List.getElem_ofFn]
  cases g with
  | const b =>
    simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Gate.eval]
    rw [evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hKpos) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hKpos) (hKlt _ hKpos) (hKlt _ hKpos)]
    simp only [litFalse, litTrue, ↓reduceIte, hGet _ hBound]
    cases b <;> cases a ⟨inBits + idx, hBound⟩ <;> simp
  | input i =>
    have hiK : i.1 < K := by omega
    simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Gate.eval, ← hx i]
    rw [evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hiK) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hiK) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hKpos) (hKlt _ hKpos) (hKlt _ hKpos)]
    simp only [litPos, litNeg, litFalse, litTrue, ↓reduceIte,
      Bool.false_xor, Bool.true_xor, hGet _ hBound, hGet _ hiK]
    cases a ⟨inBits + idx, hBound⟩ <;> cases a ⟨i.1, hiK⟩ <;> simp
  | not r =>
    simp only [Gate.Bounded] at hgb
    have hrK : inBits + r < K := by omega
    simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Gate.eval, hPrior r hgb]
    rw [evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hrK) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hrK) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hKpos) (hKlt _ hKpos) (hKlt _ hKpos)]
    simp only [litPos, litNeg, litFalse, litTrue, ↓reduceIte,
      Bool.false_xor, Bool.true_xor, hGet _ hBound, hGet _ hrK]
    cases a ⟨inBits + idx, hBound⟩ <;> cases a ⟨inBits + r, hrK⟩ <;> simp
  | and r₁ r₂ =>
    simp only [Gate.Bounded] at hgb
    have hr1K : inBits + r₁ < K := by omega
    have hr2K : inBits + r₂ < K := by omega
    simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Gate.eval, hPrior r₁ hgb.1, hPrior r₂ hgb.2]
    rw [evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hr1K) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hr2K) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hr1K) (hKlt _ hr2K)]
    simp only [litPos, litNeg, litFalse, ↓reduceIte, Bool.false_xor, Bool.true_xor,
      hGet _ hBound, hGet _ hr1K, hGet _ hr2K]
    cases a ⟨inBits + idx, hBound⟩ <;> cases a ⟨inBits + r₁, hr1K⟩ <;>
      cases a ⟨inBits + r₂, hr2K⟩ <;> simp
  | or r₁ r₂ =>
    simp only [Gate.Bounded] at hgb
    have hr1K : inBits + r₁ < K := by omega
    have hr2K : inBits + r₂ < K := by omega
    simp only [tseitinGateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Gate.eval, hPrior r₁ hgb.1, hPrior r₂ hgb.2]
    rw [evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hr1K) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hr2K) (hKlt _ hKpos),
      evalClauseBits_encode K _ _ (hKlt _ hBound) (hKlt _ hr1K) (hKlt _ hr2K)]
    simp only [litPos, litNeg, litFalse, ↓reduceIte, Bool.false_xor, Bool.true_xor,
      hGet _ hBound, hGet _ hr1K, hGet _ hr2K]
    cases a ⟨inBits + idx, hBound⟩ <;> cases a ⟨inBits + r₁, hr1K⟩ <;>
      cases a ⟨inBits + r₂, hr2K⟩ <;> simp

/-- Evaluating gate `idx` in `c.gates` agrees with evaluating it on `c.gates.take idx`. -/
private theorem evalGatesAux_getD_eq_gate_eval {inBits : Nat} (z : BinVec inBits)
    (gs : List (Gate inBits)) (idx : Nat) (hidx : idx < gs.length) :
    (evalGatesAux z [] gs).getD idx false =
      (gs[idx]'hidx).eval z (evalGatesAux z [] (gs.take idx)) := by
  let g := gs[idx]'hidx
  have hSplit : gs = gs.take idx ++ [g] ++ gs.drop (idx + 1) := by
    have h1 := List.take_append_drop idx gs
    have h2 : gs.drop idx = g :: gs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have hTakeLen : (gs.take idx).length = idx := by simp [Nat.min_eq_left (le_of_lt hidx)]
  change (evalGatesAux z [] gs).getD idx false = g.eval z (evalGatesAux z [] (gs.take idx))
  conv_lhs => rw [hSplit]
  rw [evalGatesAux_append_getD_lt z (gs.take idx ++ [g]) (gs.drop (idx + 1)) (by simp [hTakeLen])]
  have hEnd := evalGatesAux_snoc_last z (gs.take idx) g
  simpa [hTakeLen] using hEnd

/-- Prefix wires `< idx` agree between `gs.take idx` and `gs`. -/
private theorem evalGatesAux_take_getD {inBits : Nat} (z : BinVec inBits)
    (gs : List (Gate inBits)) (idx r : Nat) (hr : r < idx) (hidx : idx < gs.length) :
    (evalGatesAux z [] (gs.take idx)).getD r false = (evalGatesAux z [] gs).getD r false := by
  have hTakeLen : (gs.take idx).length = idx := by simp [Nat.min_eq_left (le_of_lt hidx)]
  have hSplit : gs = gs.take idx ++ gs.drop idx := (List.take_append_drop idx gs).symm
  conv_rhs => rw [hSplit]
  rw [evalGatesAux_append_getD_lt z (gs.take idx) (gs.drop idx) (by omega)]

/-- **Constructive Tseitin Equivalence (`tseitinWord_sat_iff`):**
For any well-formed circuit `c : Circuit (n + w)` and fixed prefix `x : BinVec n`,
`satLang (tseitinWord c x) = true` iff there exists a witness `y : BinVec w` with
`c.eval (concatBinVec x y) = true`. -/
theorem tseitinWord_sat_iff {n w : Nat} (c : Circuit (n + w)) (hwf : c.WellFormed) (x : BinVec n) :
    satLang (tseitinWord c x) = true ↔ ∃ y : BinVec w, c.eval (concatBinVec x y) = true := by
  set K := tseitinScale c
  have hSplit : findSplit cnfPadBound (tseitinWord c x).length = some K := by
    rw [tseitinWord_length]; exact findSplit_add_eval cnfPadBound K
  simp only [satLang, hSplit, decide_eq_true_eq]
  have hKlt : ∀ v, v < K → v < 2 ^ K := fun v hv => lt_trans hv Nat.lt_two_pow_self
  have hKpos : 0 < K := by simp [K, tseitinScale]
  constructor
  · rintro ⟨a, ha⟩
    have hCl := (tseitinWord_eval_iff c x a).mp ha
    let y : BinVec w := fun j => a ⟨n + j.1, by simp [K, tseitinScale]; omega⟩
    refine ⟨y, ?_⟩
    have hPin : ∀ i : Fin n, a ⟨i.1, by simp [K, tseitinScale]; omega⟩ = x i := by
      intro i
      have hmem : ((true, !(x i), i.1), litFalse, litFalse) ∈ tseitinClauseList c x := by
        simp only [tseitinClauseList, List.mem_append, List.mem_map, List.mem_finRange]
        left; left; left; exact ⟨i, trivial, rfl⟩
      have hEv := hCl _ hmem
      have hiK : i.1 < K := by simp [K, tseitinScale]; omega
      rw [evalClauseBits_encode K _ _ (hKlt _ hiK) (hKlt _ hKpos) (hKlt _ hKpos)] at hEv
      simp only [litFalse, ↓reduceIte] at hEv
      rw [kw98c_getD_lt (List.ofFn a) false (by simp [hiK]), List.getElem_ofFn] at hEv
      cases hxi : x i <;> cases hai : a ⟨i.1, hiK⟩ <;> simp_all
    have hIn : ∀ j : Fin (n + w), a ⟨j.1, by simp [K, tseitinScale]; omega⟩ = concatBinVec x y j := by
      intro j; simp only [concatBinVec]
      by_cases hj : j.1 < n
      · simp only [hj, ↓reduceDIte]; exact hPin ⟨j.1, hj⟩
      · simp only [hj, ↓reduceDIte, y]
        have hEq : j.1 = n + (j.1 - n) := by omega
        congr 1; exact Fin.ext hEq
    have hGate : ∀ idx (hidx : idx < c.gates.length),
        a ⟨n + w + idx, by simp [K, tseitinScale, Circuit.size]; omega⟩ =
          (evalGatesAux (concatBinVec x y) [] c.gates).getD idx false := by
      intro idx
      induction idx using Nat.strongRecOn with
      | _ idx ih =>
        intro hidx
        rw [evalGatesAux_getD_eq_gate_eval (concatBinVec x y) c.gates idx hidx]
        have hGCl : ∀ cl ∈ tseitinGateClauses idx (c.gates[idx]'hidx),
            evalClauseBits K (List.ofFn a) (encodeClause K cl) = true := fun cl hcl => by
          apply hCl
          simp only [tseitinClauseList, List.mem_append, List.mem_flatMap]
          left; left; right
          refine ⟨(idx, c.gates[idx]'hidx), ?_, hcl⟩
          apply List.mem_iff_getElem.mpr
          exact ⟨idx, by simp [hidx], by simp⟩
        exact (tseitinGateClauses_sat_iff (c.gates[idx]'hidx) (gate_bounded_of_wf hwf.1 idx hidx)
          (by simp [K, tseitinScale, Circuit.size]; omega) a (concatBinVec x y) hIn
          (evalGatesAux (concatBinVec x y) [] (c.gates.take idx))
          (fun r hr => by rw [evalGatesAux_take_getD _ _ idx r hr hidx, ih r hr (lt_trans hr hidx)])).mp hGCl
    cases hoc : c.outputs with
    | nil =>
      have hm : (litFalse, litFalse, litFalse) ∈ tseitinClauseList c x := by
        simp only [tseitinClauseList, hoc, List.mem_append, List.mem_singleton]; left; right; trivial
      have hEv := hCl _ hm
      rw [evalClauseBits_encode K _ _ (hKlt _ hKpos) (hKlt _ hKpos) (hKlt _ hKpos)] at hEv
      simp [litFalse] at hEv
    | cons o _ =>
      have hm : (litPos (n + w + o), litFalse, litFalse) ∈ tseitinClauseList c x := by
        simp only [tseitinClauseList, hoc, List.mem_append, List.mem_singleton]; left; right; trivial
      have hEv := hCl _ hm
      have ho : o < c.gates.length := hwf.2 o (by simp [hoc])
      have hoK : n + w + o < K := by simp [K, tseitinScale, Circuit.size]; omega
      rw [evalClauseBits_encode K _ _ (hKlt _ hoK) (hKlt _ hKpos) (hKlt _ hKpos)] at hEv
      simp only [litPos, litFalse, ↓reduceIte, Bool.false_xor] at hEv
      rw [kw98c_getD_lt (List.ofFn a) false (by simp [hoK]), List.getElem_ofFn, hGate o ho] at hEv
      simpa [Circuit.eval, Circuit.evalVec, Circuit.evalWires, hoc] using hEv
  · rintro ⟨y, hy⟩
    let wires := evalGatesAux (concatBinVec x y) [] c.gates
    let a : BinVec K := fun i =>
      if h1 : i.1 < n + w then concatBinVec x y ⟨i.1, h1⟩
      else wires.getD (i.1 - (n + w)) false
    refine ⟨a, (tseitinWord_eval_iff c x a).mpr fun cl hcl => ?_⟩
    simp only [tseitinClauseList, List.mem_append, List.mem_map, List.mem_finRange,
      List.mem_flatMap, List.mem_singleton, List.mem_replicate] at hcl
    rcases hcl with (((⟨i, _, rfl⟩ | ⟨⟨idx, g⟩, hmem, hclg⟩) | hOut) | ⟨_, rfl⟩)
    · have hiK : i.1 < K := by simp [K, tseitinScale]; omega
      rw [evalClauseBits_encode K _ _ (hKlt _ hiK) (hKlt _ hKpos) (hKlt _ hKpos)]
      simp only [litFalse, ↓reduceIte]
      rw [kw98c_getD_lt (List.ofFn a) false (by simp [hiK]), List.getElem_ofFn]
      have ha : a ⟨i.1, hiK⟩ = x i := by
        simp only [a, show i.1 < n + w by omega, ↓reduceDIte, concatBinVec, i.2]
      rw [ha]; cases x i <;> rfl
    · obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_zip, List.length_range, Nat.min_self] at hk
      simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      have hkK : n + w + k < K := by simp [K, tseitinScale, Circuit.size]; omega
      have hSatG := (tseitinGateClauses_sat_iff (c.gates[k]'hk) (gate_bounded_of_wf hwf.1 k hk)
        hkK a (concatBinVec x y) (fun j => by simp [a, j.2])
        (evalGatesAux (concatBinVec x y) [] (c.gates.take k))
        (fun r hr => by rw [evalGatesAux_take_getD _ _ k r hr hk]; simp [a, wires])).mpr (by
          rw [← evalGatesAux_getD_eq_gate_eval (concatBinVec x y) c.gates k hk]; simp [a, wires])
      exact hSatG cl hclg
    · cases hoc : c.outputs with
      | nil => simp [Circuit.eval, Circuit.evalVec, hoc] at hy
      | cons o _ =>
        simp [hoc] at hOut; subst hOut
        have ho : o < c.gates.length := hwf.2 o (by simp [hoc])
        have hoK : n + w + o < K := by simp [K, tseitinScale, Circuit.size]; omega
        rw [evalClauseBits_encode K _ _ (hKlt _ hoK) (hKlt _ hKpos) (hKlt _ hKpos)]
        simp only [litPos, litFalse, ↓reduceIte, Bool.false_xor]
        rw [kw98c_getD_lt (List.ofFn a) false (by simp [hoK]), List.getElem_ofFn]
        have haO : a ⟨n + w + o, hoK⟩ = wires.getD o false := by simp [a]
        rw [haO]
        simpa [Circuit.eval, Circuit.evalVec, Circuit.evalWires, hoc, wires] using hy
    · rw [evalClauseBits_encode K _ _ (hKlt _ hKpos) (hKlt _ hKpos) (hKlt _ hKpos)]
      simp [litTrue]

/-- Fan-in-2 multi-output reduction circuit mapping `x : BinVec n` to `tseitinWord c x`, using
only `2 * n + 2` gates (since only the `n` pinning-clause polarity bits depend on `x`). -/
def tseitinReductionCircuit {n w : Nat} (c : Circuit (n + w)) : Circuit n :=
  let K := tseitinScale c
  let baseWord := tseitinWord c (fun _ => false)
  let (gs0, inWs) := emitInputWires n
  let (gs1, notWs) := emitNotVec gs0 inWs
  let (gs2, fWire) := addGate gs1 (.const false)
  let (gs3, tWire) := addGate gs2 (.const true)
  let outs := (List.range (cnfWordLen K)).map fun pos =>
    let rel := pos - 2 * K
    let idx := rel / cnfClauseWidth K
    if 2 * K ≤ pos ∧ idx < n ∧ rel % cnfClauseWidth K = 1 then
      notWs.getD idx fWire
    else if baseWord.getD pos false then tWire else fWire
  ⟨gs3, outs⟩

/-- Bit-level characterization of `tseitinWord c y` vs `tseitinWord c (fun _ => false)`. -/
private theorem tseitinWord_getD_eq {n w : Nat} (c : Circuit (n + w)) (y : BinVec n)
    (pos : Nat) (hpos : pos < cnfWordLen (tseitinScale c)) :
    let K := tseitinScale c
    let rel := pos - 2 * K
    let idx := rel / cnfClauseWidth K
    (tseitinWord c y).getD pos false =
      if h : 2 * K ≤ pos ∧ idx < n ∧ rel % cnfClauseWidth K = 1 then !(y ⟨idx, h.2.1⟩)
      else (tseitinWord c (fun _ => false)).getD pos false := by
  have hBodyL : ∀ z : BinVec n,
      ((tseitinClauseList c z).flatMap (encodeClause (tseitinScale c))).length =
        tseitinScale c * cnfClauseWidth (tseitinScale c) := by
    intro z
    have hfl : ∀ ls : List Clause3Desc,
        (ls.flatMap (encodeClause (tseitinScale c))).length =
          ls.length * cnfClauseWidth (tseitinScale c) := by
      intro ls; induction ls with | nil => simp | cons _ _ ih => simp [ih]; ring
    rw [hfl, tseitinClauseList_length]
  have hAt : ∀ z : BinVec n, (tseitinWord c z).getD pos false =
      (List.replicate (tseitinScale c) true ++ List.replicate (tseitinScale c) false ++
        (tseitinClauseList c z).flatMap (encodeClause (tseitinScale c))).getD pos false := by
    intro z
    rw [kw98c_getD_lt _ _ (by simp [hpos])]
    simp [tseitinWord, slicePad]
  dsimp only
  rw [hAt y, hAt (fun _ => false)]
  by_cases hltK : pos < 2 * tseitinScale c
  · have hNot : ¬ (2 * tseitinScale c ≤ pos ∧
        (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < n ∧
        (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = 1) := by omega
    simp only [hNot, ↓reduceDIte]
    have hposH : pos < (List.replicate (tseitinScale c) true ++ List.replicate (tseitinScale c) false).length := by
      simp; omega
    rw [kw98c_getD_lt _ _ (by simp only [List.length_append, List.length_replicate]; omega),
      kw98c_getD_lt _ _ (by simp only [List.length_append, List.length_replicate]; omega),
      List.getElem_append_left hposH, List.getElem_append_left hposH]
  · by_cases hltP : pos < 2 * tseitinScale c + tseitinScale c * cnfClauseWidth (tseitinScale c)
    · set rel := pos - 2 * tseitinScale c
      set idx := rel / cnfClauseWidth (tseitinScale c)
      set rem := rel % cnfClauseWidth (tseitinScale c)
      have hWpos : 0 < cnfClauseWidth (tseitinScale c) := by simp [cnfClauseWidth, cnfLitWidth]
      have hRelEq : rel = idx * cnfClauseWidth (tseitinScale c) + rem := by
        have := Nat.div_add_mod rel (cnfClauseWidth (tseitinScale c))
        rw [Nat.mul_comm] at this; exact this.symm
      have hRemLt : rem < cnfClauseWidth (tseitinScale c) := Nat.mod_lt rel hWpos
      have hIdxLt : idx < tseitinScale c := by
        have : rel < tseitinScale c * cnfClauseWidth (tseitinScale c) := by omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hGetCl : ∀ z : BinVec n,
          (List.replicate (tseitinScale c) true ++ List.replicate (tseitinScale c) false ++
            (tseitinClauseList c z).flatMap (encodeClause (tseitinScale c))).getD pos false =
            (encodeClause (tseitinScale c)
              ((tseitinClauseList c z)[idx]'(by rw [tseitinClauseList_length]; exact hIdxLt))).getD
              rem false := by
        intro z
        rw [kw98c_getD_lt _ _ (by simp [hBodyL z]; omega), List.getElem_append_right (by simp; omega)]
        have hEqSp := slicePad_flatMap_fixed (cnfClauseWidth (tseitinScale c))
          (encodeClause (tseitinScale c)) (encodeClause_length (tseitinScale c))
          (tseitinClauseList c z) idx (by rw [tseitinClauseList_length]; exact hIdxLt)
        have hAtRem := congrArg (fun l => l.getD rem false) hEqSp
        simp only [slicePad] at hAtRem
        rw [kw98c_getD_lt _ _ (by simp [hRemLt])] at hAtRem
        simp only [List.getElem_map, List.getElem_range] at hAtRem
        rw [← hAtRem, ← hRelEq, kw98c_getD_lt _ _ (by rw [hBodyL z]; omega)]
        have hsub : pos - (tseitinScale c + tseitinScale c) = rel := by omega
        simp [hsub]
      rw [hGetCl y, hGetCl (fun _ => false)]
      by_cases hidx : idx < n
      · have hPinAt : ∀ z : BinVec n,
            (tseitinClauseList c z)[idx]'(by rw [tseitinClauseList_length]; exact hIdxLt) =
              ((true, !(z ⟨idx, hidx⟩), idx), litFalse, litFalse) := by
          intro z; simp only [tseitinClauseList]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp [hidx])]
          simp
        rw [hPinAt y, hPinAt (fun _ => false)]
        by_cases hRem1 : rem = 1
        · have hCond : 2 * tseitinScale c ≤ pos ∧ idx < n ∧ rem = 1 := ⟨by omega, hidx, hRem1⟩
          simp [hCond, encodeClause, encodeExtLit]
        · have hNot : ¬ (2 * tseitinScale c ≤ pos ∧ idx < n ∧ rem = 1) := by omega
          simp only [hNot, ↓reduceDIte]
          have hEqR : ∀ b₁ b₂ : Bool,
              (encodeClause (tseitinScale c) ((true, b₁, idx), litFalse, litFalse)).getD rem false =
              (encodeClause (tseitinScale c) ((true, b₂, idx), litFalse, litFalse)).getD rem false := by
            intro b₁ b₂
            cases hrem : rem with
            | zero => simp [encodeClause, encodeExtLit]
            | succ r =>
              cases r with
              | zero => exact absurd hrem hRem1
              | succ r => simp [encodeClause, encodeExtLit]
          exact hEqR (!(y ⟨idx, hidx⟩)) (!false)
      · have hNot : ¬ (2 * tseitinScale c ≤ pos ∧ idx < n ∧ rem = 1) := by omega
        simp only [hNot, ↓reduceDIte]
        have hSame : (tseitinClauseList c y)[idx]'(by rw [tseitinClauseList_length]; exact hIdxLt) =
            (tseitinClauseList c (fun _ => false))[idx]'(by rw [tseitinClauseList_length]; exact hIdxLt) := by
          let pinY := (List.finRange n).map fun i => ((true, !(y i), i.1), litFalse, litFalse)
          let pin0 := (List.finRange n).map fun i => ((true, !false, i.1), litFalse, litFalse)
          let tail := (((List.range c.gates.length).zip c.gates).flatMap
                fun p : Nat × Gate (n + w) => tseitinGateClauses p.1 p.2) ++
              [match c.outputs with
                | [] => (litFalse, litFalse, litFalse)
                | o :: _ => (litPos (n + w + o), litFalse, litFalse)] ++
              List.replicate (tseitinScale c - (n + 3 * c.gates.length + 1)) (litTrue, litFalse, litFalse)
          have hEqY : tseitinClauseList c y = pinY ++ tail := by
            simp only [tseitinClauseList, pinY, tail, List.append_assoc]
            congr 1; congr 1; congr 1; congr 1; congr 1
            simp only [List.length_append, List.length_map, List.length_finRange,
              flatMap_tseitinGateClauses_length, List.length_zip, List.length_range, Nat.min_self,
              List.length_singleton]
            omega
          have hEq0 : tseitinClauseList c (fun _ => false) = pin0 ++ tail := by
            simp only [tseitinClauseList, pin0, tail, List.append_assoc]
            congr 1; congr 1; congr 1; congr 1; congr 1
            simp only [List.length_append, List.length_map, List.length_finRange,
              flatMap_tseitinGateClauses_length, List.length_zip, List.length_range, Nat.min_self,
              List.length_singleton]
            omega
          have hLenY : pinY.length = n := by simp [pinY]
          have hLen0 : pin0.length = n := by simp [pin0]
          have hGetEq : ∀ (p : List Clause3Desc) (hp : p.length = n), (p ++ tail)[idx]'(by
              have hlt : idx < (pinY ++ tail).length := by rw [← hEqY, tseitinClauseList_length]; exact hIdxLt
              simp only [List.length_append, hLenY] at hlt
              simp only [List.length_append, hp]; omega) = tail[idx - n]'(by
              have hlt : idx < (pinY ++ tail).length := by rw [← hEqY, tseitinClauseList_length]; exact hIdxLt
              simp only [List.length_append, hLenY] at hlt; omega) := fun p hp => by
            rw [List.getElem_append_right (by omega)]; simp [hp]
          have h1 : (tseitinClauseList c y)[idx]'(by rw [tseitinClauseList_length]; exact hIdxLt) =
              tail[idx - n]'(by
                have hlt : idx < (pinY ++ tail).length := by rw [← hEqY, tseitinClauseList_length]; exact hIdxLt
                simp [hLenY] at hlt; omega) := by
            simp only [hEqY]; exact hGetEq pinY hLenY
          have h2 : (tseitinClauseList c (fun _ => false))[idx]'(by rw [tseitinClauseList_length]; exact hIdxLt) =
              tail[idx - n]'(by
                have hlt : idx < (pinY ++ tail).length := by rw [← hEqY, tseitinClauseList_length]; exact hIdxLt
                simp [hLenY] at hlt; omega) := by
            simp only [hEq0]; exact hGetEq pin0 hLen0
          rw [h1, h2]
        rw [hSame]
    · have hNot : ¬ (2 * tseitinScale c ≤ pos ∧
          (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < n ∧
          (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = 1) := by
        rintro ⟨_, hIdxN, _⟩
        have h1 : (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < tseitinScale c := by
          have : n ≤ tseitinScale c := by simp [tseitinScale]; omega
          omega
        have h2 : cnfClauseWidth (tseitinScale c) *
            ((pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c)) +
            (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = pos - 2 * tseitinScale c :=
          Nat.div_add_mod (pos - 2 * tseitinScale c) (cnfClauseWidth (tseitinScale c))
        have h2' : ((pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c)) *
            cnfClauseWidth (tseitinScale c) +
            (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = pos - 2 * tseitinScale c := by
          rwa [Nat.mul_comm] at h2
        have h3 : (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) <
            cnfClauseWidth (tseitinScale c) :=
          Nat.mod_lt _ (by simp [cnfClauseWidth, cnfLitWidth])
        have h4 : ((pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) + 1) *
            cnfClauseWidth (tseitinScale c) ≤ tseitinScale c * cnfClauseWidth (tseitinScale c) :=
          Nat.mul_le_mul_right _ h1
        have h5 : ((pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) + 1) *
            cnfClauseWidth (tseitinScale c) =
            (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) * cnfClauseWidth (tseitinScale c) +
            cnfClauseWidth (tseitinScale c) := by ring
        omega
      simp only [hNot, ↓reduceDIte]
      rw [kw98c_getD_ge _ _ (by simp [hBodyL y]; omega),
        kw98c_getD_ge _ _ (by simp [hBodyL (fun _ => false)]; omega)]

/-- Exact well-formedness, linear size `2 * n + 2`, and output equality of
`tseitinReductionCircuit`. -/
theorem tseitinReductionCircuit_spec {n w : Nat} (c : Circuit (n + w)) :
    (tseitinReductionCircuit c).WellFormed ∧
    (tseitinReductionCircuit c).size = 2 * n + 2 ∧
    ∀ x : BinVec n, (tseitinReductionCircuit c).evalVec x = tseitinWord c x := by
  let baseWord := tseitinWord c (fun _ => false)
  obtain ⟨hwf0, hlen0, hb0, hag0⟩ := emitInputWires_spec n
  set r0 := emitInputWires n
  obtain ⟨⟨e1, he1⟩, hwf1, hlen1, hag1⟩ := emitNotVec_spec r0.1 r0.2 hwf0 hb0
  set r1 := emitNotVec r0.1 r0.2
  have hSelf1 := hag1 (fun _ => false) _ (hag0 (fun _ => false))
  let gs2 : List (Gate n) := r1.1 ++ [Gate.const false]
  let gs3 : List (Gate n) := gs2 ++ [Gate.const true]
  let fWire := r1.1.length
  let tWire := gs2.length
  have hwf2 : GatesWellFormed 0 gs2 := gatesWellFormed_snoc hwf1 trivial
  have hwf3 : GatesWellFormed 0 gs3 := gatesWellFormed_snoc hwf2 trivial
  have hr1Len : r1.1.length = 2 * n := by
    have : r0.2.length = n := by simp [r0, emitInputWires]
    omega
  refine ⟨⟨hwf3, fun o ho => ?_⟩, ?_, fun x => ?_⟩
  · simp only [tseitinReductionCircuit, addGate, List.mem_map, List.mem_range] at ho
    obtain ⟨pos, _, rfl⟩ := ho
    change (if 2 * tseitinScale c ≤ pos ∧
        (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < n ∧
        (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = 1 then
      r1.2.getD ((pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c)) fWire
      else if baseWord.getD pos false then tWire else fWire) < gs3.length
    split_ifs with h1 _
    · have hidx : (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < r1.2.length := by
        rw [hSelf1.1]; simp [h1.2.1]
      rw [kw98c_getD_lt _ _ hidx]
      exact Nat.lt_of_lt_of_le (hSelf1.2.1 _ (List.getElem_mem hidx)) (by simp [gs3, gs2])
    · simp [gs3, gs2, tWire]
    · simp [gs3, gs2, fWire]
  · simp only [tseitinReductionCircuit, addGate, Circuit.size]
    change gs3.length = 2 * n + 2
    simp [gs3, gs2, hr1Len]
  · have hNotAg := hag1 x (List.ofFn x) (hag0 x)
    have hfv : (evalGatesAux x [] gs3).getD fWire false = false := by
      rw [evalGatesAux_append_getD_lt x gs2 [Gate.const true] (by simp [gs2, fWire]),
        evalGatesAux_snoc_last]; rfl
    have htv : (evalGatesAux x [] gs3).getD tWire false = true := by
      rw [evalGatesAux_snoc_last]; rfl
    apply List.ext_getElem
    · simp [tseitinReductionCircuit, addGate, Circuit.evalVec, Circuit.evalWires]
    · intro pos h1 h2
      have hpos : pos < cnfWordLen (tseitinScale c) := by simpa [tseitinWord] using h2
      have hChar := tseitinWord_getD_eq c x pos hpos
      dsimp only at hChar
      rw [kw98c_getD_lt _ _ h2] at hChar
      simp only [tseitinReductionCircuit, addGate, Circuit.evalVec, Circuit.evalWires,
        List.getElem_map, List.getElem_range]
      change (evalGatesAux x [] gs3).getD
        (if 2 * tseitinScale c ≤ pos ∧
            (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < n ∧
            (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = 1 then
          r1.2.getD ((pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c)) fWire
         else if baseWord.getD pos false then tWire else fWire) false = (tseitinWord c x)[pos]'h2
      rw [hChar]
      by_cases hCond : 2 * tseitinScale c ≤ pos ∧
          (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < n ∧
          (pos - 2 * tseitinScale c) % cnfClauseWidth (tseitinScale c) = 1
      · simp only [hCond, and_self, ↓reduceIte, ↓reduceDIte]
        have hIdxR1 : (pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c) < r1.2.length := by
          rw [hNotAg.1]; simp [hCond.2.1]
        rw [kw98c_getD_lt _ _ hIdxR1]
        have hwLt : r1.2[(pos - 2 * tseitinScale c) / cnfClauseWidth (tseitinScale c)]'hIdxR1 < r1.1.length :=
          hNotAg.2.1 _ (List.getElem_mem hIdxR1)
        rw [show gs3 = r1.1 ++ [Gate.const false, Gate.const true] by simp [gs3, gs2, List.append_assoc],
          evalGatesAux_append_getD_lt x r1.1 _ hwLt, hNotAg.2.2 _ hIdxR1,
          kw98c_getD_lt ((List.ofFn x).map (! ·)) false (by simp [hCond.2.1])]
        simp
      · simp only [hCond, ↓reduceIte, ↓reduceDIte]
        cases hB : baseWord.getD pos false
        · simpa [baseWord, hB] using hfv
        · simpa [baseWord, hB] using htv

/-- **Constructive Cook–Levin `P/poly` Completeness (`sat_in_ppoly_implies_np_in_ppoly`):**
If `satLang` has polynomial-size Boolean circuits, then every language in `NP` has polynomial-size
Boolean circuits. -/
theorem sat_in_ppoly_implies_np_in_ppoly (hSat : InPPoly satLang) :
    ∀ L : Lang, InNP L → InPPoly L := by
  rcases hSat with ⟨Ssat, hSsat⟩
  intro L hL
  rcases hL with ⟨V, w, hV⟩
  let inLenE : PolyExpr := .add .varN w.toPolyExpr
  let circSizeE : PolyExpr := .add (.add inLenE (V.circSizeExpr .varN inLenE)) (.const 1)
  let KExpr : PolyExpr := .add (.add inLenE (.mul (.const 3) circSizeE)) (.const 2)
  let NExpr : PolyExpr := .add KExpr (cnfPadBound.toPolyExpr.subst KExpr)
  let totalExpr : PolyExpr :=
    .add (.add (.mul (.const 2) .varN) (.const 3)) (Ssat.toPolyExpr.subst NExpr)
  refine ⟨totalExpr.toPolyBound, fun n => ?_⟩
  let cV : Circuit (n + w.eval n) := polyProgToCircuit V n (n + w.eval n)
  have hSpecV := polyProgToCircuit_spec V .varN inLenE n (n + w.eval n)
    (by simp [inLenE, PolyExpr.eval])
  let K := tseitinScale cV
  have hKLe : K ≤ KExpr.eval n := by
    have hSz : cV.size ≤ n + w.eval n + (V.circSizeExpr .varN inLenE).eval n + 1 := by
      simpa [cV, PolyExpr.eval] using hSpecV.2.1
    have hInE : inLenE.eval n = n + w.eval n := by
      simp [inLenE, PolyExpr.eval, PolyBound.eval_toPolyExpr]
    simp only [K, tseitinScale, KExpr, circSizeE, PolyExpr.eval, hInE]
    omega
  have hNLe : cnfWordLen K ≤ NExpr.eval n := by
    simp only [cnfWordLen, NExpr, PolyExpr.eval, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
    exact Nat.add_le_add hKLe (cnfPadBound.eval_mono hKLe)
  obtain ⟨cSat, hwfSat, hszSat, hevSat⟩ := hSsat (cnfWordLen K)
  let cRed := tseitinReductionCircuit cV
  obtain ⟨hwfRed, hszRed, hevRed⟩ := tseitinReductionCircuit_spec cV
  let cFinal : Circuit n := cRed.compose cSat
  obtain ⟨hwfF, hszF, _⟩ := Circuit.compose_spec cRed cSat hwfRed hwfSat
  refine ⟨cFinal, hwfF, ?_, fun x => ?_⟩
  · have hSatLe : Ssat.eval (cnfWordLen K) ≤ Ssat.eval (NExpr.eval n) := Ssat.eval_mono hNLe
    have hTot : totalExpr.eval n ≤ totalExpr.toPolyBound.eval n := totalExpr.eval_le_toPolyBound n
    have hTotEq : totalExpr.eval n = 2 * n + 3 + Ssat.eval (NExpr.eval n) := by
      simp [totalExpr, PolyExpr.eval, PolyExpr.eval_subst, PolyBound.eval_toPolyExpr]
    have hCF : cFinal.size = 2 * n + 2 + 1 + cSat.size := by
      change (cRed.compose cSat).size = _
      rw [hszF, hszRed]
    omega
  · rw [Circuit.compose_eval cRed cSat hwfRed hwfSat x, hevSat]
    have hOfFn : List.ofFn (fun i : Fin (cnfWordLen K) => (cRed.evalVec x).getD i.1 false) =
        tseitinWord cV x := by
      rw [hevRed x]
      exact list_ofFn_wordToBinVec_eq (tseitinWord_length cV x)
    rw [hOfFn]
    have hEq := tseitinWord_sat_iff cV hSpecV.1 x
    have hLiff : L (List.ofFn x) = true ↔ ∃ y : BinVec (w.eval n), cV.eval (concatBinVec x y) = true := by
      have hVx := hV (List.ofFn x)
      rw [hVx]
      have hLenX : (List.ofFn x).length = n := List.length_ofFn
      constructor
      · rintro ⟨y, hy⟩
        let y' : BinVec (w.eval n) := fun i => y (Fin.cast (congrArg w.eval hLenX).symm i)
        refine ⟨y', ?_⟩
        have hList : List.ofFn y' = List.ofFn y := by
          apply List.ext_getElem
          · simp [y', hLenX]
          · intro i h1 _; simp [y']
        rw [show cV.eval (concatBinVec x y') = V.acceptsAt n (List.ofFn (concatBinVec x y')) from
            hSpecV.2.2 (concatBinVec x y'), list_ofFn_concatBinVec, hList]
        simpa [hLenX] using hy
      · rintro ⟨y', hy'⟩
        let y : BinVec (w.eval (List.ofFn x).length) := fun i => y' (Fin.cast (congrArg w.eval hLenX) i)
        refine ⟨y, ?_⟩
        have hList : List.ofFn y = List.ofFn y' := by
          apply List.ext_getElem
          · simp [y, hLenX]
          · intro i h1 _; simp [y]
        rw [show cV.eval (concatBinVec x y') = V.acceptsAt n (List.ofFn (concatBinVec x y')) from
            hSpecV.2.2 (concatBinVec x y'), list_ofFn_concatBinVec] at hy'
        rw [hList, hLenX]
        exact hy'
    exact Bool.eq_iff_iff.mpr (hEq.trans hLiff.symm)

/-- **`NP ⊆ P/poly ↔ SAT ∈ P/poly` (`sat_in_ppoly_iff_np_in_ppoly`):**
`satLang` is `P/poly`-complete for `NP`. -/
theorem sat_in_ppoly_iff_np_in_ppoly :
    InPPoly satLang ↔ ∀ L : Lang, InNP L → InPPoly L :=
  ⟨sat_in_ppoly_implies_np_in_ppoly, fun h => h satLang satLang_inNP⟩

/-! ## Section 2: Self-Reducible Specifications (`SelfRedSpec`) and Zero-Error Certification

We package polynomial-time downward self-reducibility into `SelfRedSpec`, prove that
`SelfRedSpec.Consistent` characterizes exact agreement with `spec.lang` via strong induction on
`spec.rank`, and instantiate `SelfRedSpec` for both `satLang` (`satSelfRedSpec`) and arbitrary
`NP` prefix-extension languages (`prefixSelfRedSpec`). -/

/-- Concrete polynomial-time downward self-reducibility specification at scale `n`. -/
structure SelfRedSpec where
  -- Underlying language.
  lang : Lang
  -- Word bit-length at scale `n`.
  inLen : PolyExpr
  -- Base-case recognizer `PolyProg` on `inLen`-bit words.
  isBaseProg : PolyProg
  -- Base-case evaluator `PolyProg` on `inLen`-bit words.
  baseEvalProg : PolyProg
  -- Left self-reduction child map on `inLen`-bit words.
  child0Prog : PolyProg
  -- Right self-reduction child map on `inLen`-bit words.
  child1Prog : PolyProg
  -- Strictly decreasing well-founded rank on `inLen`-bit words.
  rank : Nat → Word → Nat
  -- Membership of `lang` in `NP`.
  lang_inNP : InNP lang
  -- `child0Prog` preserves word length `inLen.eval n`.
  child0_length : ∀ n x, x.length = inLen.eval n → (child0Prog.eval n x).length = inLen.eval n
  -- `child1Prog` preserves word length `inLen.eval n`.
  child1_length : ∀ n x, x.length = inLen.eval n → (child1Prog.eval n x).length = inLen.eval n
  -- Base-case correctness.
  base_spec : ∀ n x, x.length = inLen.eval n → isBaseProg.acceptsAt n x = true →
    baseEvalProg.acceptsAt n x = lang x
  -- Inductive disjunction law and strict rank decrease.
  step_spec : ∀ n x, x.length = inLen.eval n → isBaseProg.acceptsAt n x = false →
    lang x = (lang (child0Prog.eval n x) || lang (child1Prog.eval n x)) ∧
    rank n (child0Prog.eval n x) < rank n x ∧
    rank n (child1Prog.eval n x) < rank n x

/-- Local self-reducibility consistency predicate at scale `n` for a Boolean function `f`. -/
def SelfRedSpec.Consistent (spec : SelfRedSpec) (n : Nat)
    (f : BinVec (spec.inLen.eval n) → Bool) : Prop :=
  ∀ x : BinVec (spec.inLen.eval n),
    if spec.isBaseProg.acceptsAt n (List.ofFn x) = true then
      f x = spec.baseEvalProg.acceptsAt n (List.ofFn x)
    else
      f x = (f (wordToBinVec _ (spec.child0Prog.eval n (List.ofFn x))) ||
             f (wordToBinVec _ (spec.child1Prog.eval n (List.ofFn x))))

/-- **Zero-Error Self-Reducibility Certification (`SelfRedSpec.consistent_iff_eq_lang`):**
A Boolean function `f` on `(spec.inLen.eval n)`-bit words is locally self-reducible consistent iff
it agrees identically with `spec.lang` on every `(spec.inLen.eval n)`-bit word. -/
theorem SelfRedSpec.consistent_iff_eq_lang (spec : SelfRedSpec) (n : Nat)
    (f : BinVec (spec.inLen.eval n) → Bool) :
    spec.Consistent n f ↔ ∀ x : BinVec (spec.inLen.eval n), f x = spec.lang (List.ofFn x) := by
  constructor
  · intro hCons
    have hStrong : ∀ r : Nat, ∀ x : BinVec (spec.inLen.eval n),
        spec.rank n (List.ofFn x) = r → f x = spec.lang (List.ofFn x) := by
      intro r
      induction r using Nat.strongRecOn with
      | _ r ih =>
        intro x hrx
        have hxLen : (List.ofFn x).length = spec.inLen.eval n := List.length_ofFn
        have hxCons := hCons x
        cases hBase : spec.isBaseProg.acceptsAt n (List.ofFn x)
        · simp only [hBase, Bool.false_eq_true, ↓reduceIte] at hxCons
          obtain ⟨hOr, hlt0, hlt1⟩ := spec.step_spec n (List.ofFn x) hxLen hBase
          let c0 : BinVec (spec.inLen.eval n) := wordToBinVec _ (spec.child0Prog.eval n (List.ofFn x))
          let c1 : BinVec (spec.inLen.eval n) := wordToBinVec _ (spec.child1Prog.eval n (List.ofFn x))
          have hc0 : List.ofFn c0 = spec.child0Prog.eval n (List.ofFn x) :=
            list_ofFn_wordToBinVec_eq (spec.child0_length n _ hxLen)
          have hc1 : List.ofFn c1 = spec.child1Prog.eval n (List.ofFn x) :=
            list_ofFn_wordToBinVec_eq (spec.child1_length n _ hxLen)
          have hf0 : f c0 = spec.lang (List.ofFn c0) :=
            ih (spec.rank n (List.ofFn c0)) (by rw [hc0, ← hrx]; exact hlt0) c0 rfl
          have hf1 : f c1 = spec.lang (List.ofFn c1) :=
            ih (spec.rank n (List.ofFn c1)) (by rw [hc1, ← hrx]; exact hlt1) c1 rfl
          rw [hxCons, hf0, hf1, hc0, hc1, ← hOr]
        · simp only [hBase, ↓reduceIte] at hxCons
          rw [hxCons, spec.base_spec n (List.ofFn x) hxLen hBase]
    exact fun x => hStrong (spec.rank n (List.ofFn x)) x rfl
  · intro hEq x
    have hxLen : (List.ofFn x).length = spec.inLen.eval n := List.length_ofFn
    cases hBase : spec.isBaseProg.acceptsAt n (List.ofFn x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hOr, _, _⟩ := spec.step_spec n (List.ofFn x) hxLen hBase
      rw [hEq x, hEq, hEq,
        list_ofFn_wordToBinVec_eq (spec.child0_length n _ hxLen),
        list_ofFn_wordToBinVec_eq (spec.child1_length n _ hxLen), hOr]
    · simp only [↓reduceIte]
      rw [hEq x, spec.base_spec n (List.ofFn x) hxLen hBase]

/-- Pure one-hot mask marking the first `true` bit of `v` (all `false` if none exists). -/
def firstTrueMask (v : Word) : Word :=
  (List.range v.length).map fun j =>
    v.getD j false && (List.range j).all (fun i => !(v.getD i false))

/-- `firstTrueMask v` preserves length. -/
@[simp] theorem firstTrueMask_length (v : Word) : (firstTrueMask v).length = v.length := by
  simp [firstTrueMask]

/-- `PolyProg` computing `firstTrueMask` on an input of length `lenE.eval n`. -/
def firstTrueMaskProg (lenE : PolyExpr) : PolyProg :=
  let initP : PolyProg :=
    .concat (.constBits [false])
      (.concat (.slice (.const 0) lenE)
        (.comp (.constBits []) (.slice (.const 0) lenE)))
  let found := PolyProg.slice lenE (.const 1)
  let rem := PolyProg.slice (.add lenE (.const 1)) lenE
  let cur := PolyProg.slice (.add lenE (.const 1)) (.const 1)
  let mask := PolyProg.slice (.add (.add lenE (.const 1)) lenE) lenE
  let hit := PolyProg.bitAnd (.bitNot found) cur
  let nextFound := PolyProg.bitOr found cur
  let nextRem := PolyProg.comp rem (.slice (.const 1) lenE)
  let nextMask := PolyProg.comp (.concat mask hit) (.slice (.const 1) lenE)
  let stepP : PolyProg := .concat nextFound (.concat nextRem nextMask)
  .comp (.forRange lenE (.const 0) initP stepP)
    (.slice (.add (.const 1) lenE) lenE)

/-- `firstTrueMaskProg lenE` evaluates identically to `firstTrueMask` on length-`lenE` words. -/
theorem firstTrueMaskProg_eval (lenE : PolyExpr) (n : Nat) (v : Word)
    (hv : v.length = lenE.eval n) :
    (firstTrueMaskProg lenE).eval n v = firstTrueMask v := by
  set L := lenE.eval n
  let foundAt (t : Nat) : Bool := !((List.range t).all fun i => !(v.getD i false))
  let bitAt (j : Nat) : Bool := v.getD j false && (List.range j).all (fun i => !(v.getD i false))
  let maskAt (t : Nat) : Word :=
    List.replicate (L - t) false ++ (List.range t).map bitAt
  let stateAt (t : Nat) : Word := [foundAt t] ++ slicePad v t L ++ maskAt t
  have hMaskLen : ∀ t ≤ L, (maskAt t).length = L := by
    intro t ht; simp [maskAt]; omega
  have hStLen : ∀ t ≤ L, (stateAt t).length = 1 + L + L := by
    intro t ht; simp [stateAt, hMaskLen t ht]; omega
  let stepP : PolyProg :=
    .concat (PolyProg.bitOr (.slice lenE (.const 1)) (.slice (.add lenE (.const 1)) (.const 1)))
      (.concat (.comp (.slice (.add lenE (.const 1)) lenE) (.slice (.const 1) lenE))
        (.comp (.concat (.slice (.add (.add lenE (.const 1)) lenE) lenE)
            (.bitAnd (.bitNot (.slice lenE (.const 1))) (.slice (.add lenE (.const 1)) (.const 1))))
          (.slice (.const 1) lenE)))
  have hStep : ∀ t < L,
      slicePad (stepP.eval n (v ++ stateAt t)) 0 (1 + L + L) = stateAt (t + 1) := by
    intro t ht
    have hML : (maskAt t).length = L := hMaskLen t (by omega)
    have hF : slicePad (v ++ stateAt t) L 1 = [foundAt t] := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero]
        rw [kw98c_getD_lt _ _ (by simp [stateAt, hv, hML]),
          List.getElem_append_right (by omega)]
        simp [stateAt, hv]
    have hR : slicePad (v ++ stateAt t) (L + 1) L = slicePad v t L := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < L := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by simp [stateAt, hv, hML]; omega),
          List.getElem_append_right (by omega)]
        have hsub : L + 1 + i - v.length = i + 1 := by omega
        simp only [stateAt, hsub, List.cons_append, List.nil_append]
        rw [List.getElem_cons_succ, List.getElem_append_left (by simp [hi'])]
        simp [slicePad]
    have hC : slicePad (v ++ stateAt t) (L + 1) 1 = [v.getD t false] := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        have hAt0 := congrArg (fun l => l.getD 0 false) hR
        rw [kw98c_getD_lt _ _ (by simp; omega), kw98c_getD_lt _ _ (by simp; omega)] at hAt0
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.add_zero] at hAt0 ⊢
        exact hAt0
    have hM : slicePad (v ++ stateAt t) (L + 1 + L) L = maskAt t := by
      apply List.ext_getElem
      · simp [hML]
      · intro i hi _
        have hi' : i < L := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by simp [stateAt, hv, hML]; omega),
          List.getElem_append_right (by omega)]
        have hsub : L + 1 + L + i - v.length = (L + i) + 1 := by omega
        simp only [stateAt, hsub, List.cons_append, List.nil_append]
        rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
        simp only [slicePad_length]
        have hsub2 : L + i - L = i := by omega
        simp [hsub2]
    have hNF : (foundAt t || v.getD t false) = foundAt (t + 1) := by
      simp only [foundAt, List.range_succ, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true]
      cases (List.range t).all (fun i => !v.getD i false) <;> cases v.getD t false <;> rfl
    have hHit : (!foundAt t && v.getD t false) = bitAt t := by
      simp only [foundAt, bitAt, Bool.not_not, Bool.and_comm]
    have hNR : slicePad (slicePad v t L) 1 L = slicePad v (t + 1) L := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < L := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        by_cases h1 : 1 + i < L
        · rw [kw98c_getD_lt _ _ (by simp [h1])]
          simp only [List.getElem_map, List.getElem_range]
          congr 1; omega
        · rw [kw98c_getD_ge _ _ (by simp; omega), kw98c_getD_ge _ _ (by omega)]
    have hNM : slicePad (maskAt t ++ [bitAt t]) 1 L = maskAt (t + 1) := by
      have hSub : L - t = (L - (t + 1)) + 1 := by omega
      have hCons : maskAt t ++ [bitAt t] =
          false :: (List.replicate (L - (t + 1)) false ++ (List.range (t + 1)).map bitAt) := by
        simp only [maskAt, hSub, List.replicate_succ, List.cons_append, List.append_assoc,
          List.range_succ, List.map_append, List.map_singleton]
      rw [hCons]
      apply List.ext_getElem
      · simp [maskAt]; omega
      · intro i hi _
        have hi' : i < L := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by simp; omega)]
        simp [maskAt, Nat.add_comm]
    have hEval : stepP.eval n (v ++ stateAt t) = stateAt (t + 1) := by
      simp only [stepP, PolyProg.eval, PolyProg.bitOr, PolyExpr.eval]
      rw [show lenE.eval n = L from rfl, hF, hR, hC, hM, hNR]
      have hB1 : (binOpPad (· && ·) ([!foundAt t]) ([!(v.getD t false)])).map (! ·) =
          [foundAt (t + 1)] := by
        simp only [binOpPad, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
          List.getD_cons_zero, Bool.not_and, Bool.not_not, hNF]
      have hB2 : binOpPad (· && ·) ([!foundAt t]) ([v.getD t false]) = [bitAt t] := by
        simp only [binOpPad, List.length_singleton, List.range_one, List.map_cons, List.map_nil,
          List.getD_cons_zero, hHit]
      simp only [List.map_cons, List.map_nil, hB1, hB2, hNM, stateAt, List.append_assoc]
    rw [hEval, ← hStLen (t + 1) (by omega), kw98c_slicePad_self]
  have hLoop : ∀ rem t, t + rem ≤ L →
      forRangeAux (stepP.eval n) v 0 (1 + L + L) rem t (stateAt t) = stateAt (t + rem) := by
    intro rem
    induction rem with
    | zero => intro t _; rfl
    | succ rem ih =>
      intro t htr
      simp only [forRangeAux, natToBits, List.append_nil]
      rw [hStep t (by omega), ih (t + 1) (by omega)]
      congr 1; omega
  have hInit : ([false] ++ slicePad v 0 L ++ slicePad [] 0 L) = stateAt 0 := by
    have hZ : slicePad [] 0 L = List.replicate L false := by
      apply List.ext_getElem <;> simp [slicePad]
    simp [stateAt, foundAt, maskAt, hZ]
  simp only [firstTrueMaskProg, PolyProg.eval, PolyExpr.eval]
  change slicePad (forRangeAux (stepP.eval n) v 0
      (([false] ++ (slicePad v 0 L ++ slicePad [] 0 L)).length) L 0
      ([false] ++ (slicePad v 0 L ++ slicePad [] 0 L))) (1 + L) L = firstTrueMask v
  rw [← List.append_assoc, hInit, hStLen 0 (Nat.zero_le L), hLoop L 0 (by omega)]
  simp only [Nat.zero_add, stateAt, maskAt, Nat.sub_self, List.replicate_zero, List.nil_append]
  have hSliceM : slicePad ([foundAt L] ++ slicePad v L L ++ (List.range L).map bitAt) (1 + L) L =
      (List.range L).map bitAt := by
    apply List.ext_getElem; · simp
    intro i hi _; have hi' : i < L := by simpa using hi
    simp only [slicePad, List.getElem_map, List.getElem_range]
    rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_singleton, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range]
    congr 1; omega
  rw [hSliceM]
  simp [firstTrueMask, bitAt, hv, L]

/-- Helper lemma: clearing the unique `true` bit of `firstTrueMask v` decrements `v.count true`
by exactly `1` whenever `v` contains at least one `true` bit. -/
private theorem count_true_clear_firstTrueMask (v : Word) (hHas : v.any id = true) :
    ∃ i0 < v.length,
      (∀ j < v.length, (firstTrueMask v).getD j false = decide (j = i0)) ∧
      v.getD i0 false = true ∧
      (binOpPad (· && ·) v ((firstTrueMask v).map (! ·))).count true < v.count true := by
  have hEx : ∃ i, i < v.length ∧ v.getD i false = true := by
    rw [List.any_eq_true] at hHas
    obtain ⟨b, hbMem, hb⟩ := hHas
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbMem
    exact ⟨i, hi, by rw [kw98c_getD_lt _ _ hi]; exact hb⟩
  classical
  let i0 := Nat.find hEx
  have hi0 : i0 < v.length ∧ v.getD i0 false = true := Nat.find_spec hEx
  have hMin : ∀ j < i0, v.getD j false = false := by
    intro j hj
    have hnot := Nat.find_min hEx hj
    cases h : v.getD j false
    · rfl
    · exact absurd ⟨lt_trans hj hi0.1, h⟩ hnot
  refine ⟨i0, hi0.1, ?_, hi0.2, ?_⟩
  · intro j hj
    rw [kw98c_getD_lt _ _ (by simp [hj])]
    simp only [firstTrueMask, List.getElem_map, List.getElem_range]
    by_cases hjeq : j = i0
    · subst hjeq
      have hAllT : (List.range i0).all (fun i => !v.getD i false) = true := by
        rw [List.all_eq_true]
        intro i hi; simp only [List.mem_range] at hi; rw [hMin i hi]; rfl
      rw [hi0.2, hAllT]; simp
    · rw [decide_eq_false hjeq]
      by_cases hjlt : j < i0
      · rw [hMin j hjlt]; rfl
      · have hlt : i0 < j := by omega
        have hall : (List.range j).all (fun i => !v.getD i false) = false := by
          rw [List.all_eq_false]
          exact ⟨i0, List.mem_range.mpr hlt, by rw [hi0.2]; simp⟩
        rw [hall, Bool.and_false]
  · set w := binOpPad (· && ·) v ((firstTrueMask v).map (! ·))
    have hwLen : w.length = v.length := by simp [w, binOpPad]
    have hCountEq : ∀ l : Word, l.count true =
        (Finset.univ.filter fun idx : Fin l.length => l[idx.1] = true).card := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.count_cons, ih]
        have hPart : (Finset.univ.filter fun idx : Fin (a :: as).length => (a :: as)[idx.1] = true) =
            (if a = true then {⟨0, Nat.succ_pos _⟩} else ∅) ∪
            (Finset.univ.filter fun idx : Fin as.length => as[idx.1] = true).map
              ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext ⟨k, hk⟩
          cases k with
          | zero => cases a <;> simp
          | succ k =>
            have hk' : k < as.length := Nat.lt_of_succ_lt_succ hk
            cases a
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk,
                Fin.ext_iff, Fin.val_succ, List.getElem_cons_succ]
              constructor
              · intro h; exact ⟨⟨k, hk'⟩, h, rfl⟩
              · rintro ⟨⟨j, hj⟩, h, hjeq⟩
                have : j = k := Nat.succ.inj hjeq
                subst this; exact h
            · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_union, Finset.mem_singleton, Finset.mem_map,
                Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_succ, List.getElem_cons_succ]
              constructor
              · intro h; right; exact ⟨⟨k, hk'⟩, h, rfl⟩
              · rintro (h0 | ⟨⟨j, hj⟩, h, hjeq⟩)
                · omega
                · have : j = k := Nat.succ.inj hjeq
                  subst this; exact h
        rw [hPart, Finset.card_union_of_disjoint]
        · cases a <;> simp [Nat.add_comm]
        · cases a <;> simp [Finset.disjoint_left]
    rw [hCountEq w, hCountEq v]
    let fMap : Fin w.length → Fin v.length := Fin.cast hwLen
    have hInj : Function.Injective fMap := fun a b h => Fin.ext (by simpa [fMap] using congrArg Fin.val h)
    have hWget : ∀ (k : Fin w.length),
        w[k.1] = (v[k.1]'(hwLen ▸ k.2) && !((firstTrueMask v)[k.1]'(by simp [← hwLen, k.2]))) := by
      intro k
      have hkV : k.1 < v.length := hwLen ▸ k.2
      rw [show w[k.1] = (binOpPad (· && ·) v ((firstTrueMask v).map (! ·)))[k.1]'k.2 from rfl,
        binOpPad_getElem, kw98c_getD_lt v false hkV,
        kw98c_getD_lt ((firstTrueMask v).map (! ·)) false (by simp [hkV]), List.getElem_map]
    have hSub : (Finset.univ.filter fun idx : Fin w.length => w[idx.1] = true).map ⟨fMap, hInj⟩ ⊂
        (Finset.univ.filter fun idx : Fin v.length => v[idx.1] = true) := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro idx hidx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hidx ⊢
        obtain ⟨k, hk, rfl⟩ := hidx
        rw [hWget k] at hk
        cases hv0 : v[k.1]'(hwLen ▸ k.2)
        · simp [hv0] at hk
        · simpa [fMap] using hv0
      · intro hEq
        have hi0Mem : (⟨i0, hi0.1⟩ : Fin v.length) ∈
            Finset.univ.filter (fun idx : Fin v.length => v[idx.1] = true) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := hi0.2; rwa [kw98c_getD_lt _ _ hi0.1] at this
        rw [← hEq] at hi0Mem
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hi0Mem
        obtain ⟨k, hk, hkEq⟩ := hi0Mem
        have hki0 : k.1 = i0 := congrArg Fin.val hkEq
        have hM0 : (firstTrueMask v)[i0]'(by simp [hi0.1]) = true := by
          simp only [firstTrueMask, List.getElem_map, List.getElem_range]
          rw [hi0.2, Bool.true_and, List.all_eq_true]
          intro j hj; simp only [List.mem_range] at hj; rw [hMin j hj]; rfl
        rw [hWget k] at hk
        simp [hki0, hM0] at hk
    have hLt := Finset.card_lt_card hSub
    simpa [Finset.card_map] using hLt

/-- Exact tail length `cnfWordLen K - 2 * K = 8 * K^2 + 15 * K + 8` as a `PolyExpr`. -/
def cnfTailLenExpr : PolyExpr :=
  .add (.add (.mul (.const 8) (.mul .varN .varN)) (.mul (.const 15) .varN)) (.const 8)

/-- `2 * K + cnfTailLenExpr.eval K = cnfWordLen K`. -/
theorem two_mul_add_cnfTailLen (K : Nat) :
    2 * K + cnfTailLenExpr.eval K = cnfWordLen K := by
  simp only [cnfTailLenExpr, cnfWordLen, cnfPadBound, PolyExpr.eval, PolyBound.eval]
  ring

/-- `PolyProg` computing the `b`-child of a 3-CNF word by clearing the first active variable and
pinning its forced bit to `b`. -/
def satChildProg (b : Bool) : PolyProg :=
  let m := PolyProg.comp (.slice (.const 0) .varN) (firstTrueMaskProg .varN)
  let newActive := PolyProg.bitAnd (.slice (.const 0) .varN) (.bitNot m)
  let newForced :=
    if b then PolyProg.bitOr (.slice .varN .varN) m
    else PolyProg.bitAnd (.slice .varN .varN) (.bitNot m)
  let tail := PolyProg.slice (.mul (.const 2) .varN) cnfTailLenExpr
  .concat newActive (.concat newForced tail)

/-- Concrete `SelfRedSpec` for `satLang` at scale `K`. -/
def satSelfRedSpec : SelfRedSpec where
  lang := satLang
  inLen := cnfWordLenExpr
  isBaseProg := .bitNot (.reduceOr (.slice (.const 0) .varN))
  baseEvalProg := evalCNF3Prog
  child0Prog := satChildProg false
  child1Prog := satChildProg true
  rank := fun K w => (slicePad w 0 K).count true
  lang_inNP := satLang_inNP
  child0_length := fun K w _ => by
    simp only [satChildProg, PolyProg.eval, List.length_append, binOpPad,
      List.length_map, List.length_range, slicePad_length, Bool.false_eq_true, ↓reduceIte,
      cnfWordLenExpr_eval]
    have hT := two_mul_add_cnfTailLen K
    simp only [PolyExpr.eval] at *
    omega
  child1_length := fun K w _ => by
    simp only [satChildProg, PolyProg.eval, PolyProg.bitOr, List.length_append,
      binOpPad, List.length_map, List.length_range, slicePad_length, ↓reduceIte,
      cnfWordLenExpr_eval]
    have hT := two_mul_add_cnfTailLen K
    simp only [PolyExpr.eval] at *
    omega
  base_spec := fun K w hw hBase => by
    have hwLen : w.length = cnfWordLen K := by simpa [cnfWordLenExpr_eval] using hw
    have hAllFalse : ∀ j < K, (slicePad w 0 K).getD j false = false := by
      intro j hj
      simp only [PolyProg.acceptsAt, PolyProg.eval, PolyProg.reduceOr, PolyExpr.eval,
        List.map_cons, List.map_nil, List.headD_cons, Bool.not_not, List.all_eq_true,
        List.mem_map] at hBase
      have hMem : (slicePad w 0 K)[j]'(by simp [hj]) ∈ slicePad w 0 K := List.getElem_mem _
      have hb := hBase (!((slicePad w 0 K)[j]'(by simp [hj]))) ⟨_, hMem, rfl⟩
      rw [kw98c_getD_lt _ _ (by simp [hj])]
      cases h : (slicePad w 0 K)[j]'(by simp [hj]) <;> simp [h] at hb ⊢
    have hEffIndep : ∀ a : Word, effectiveAssign K (slicePad w 0 K) (slicePad w K K) a =
        slicePad w K K := by
      intro a
      apply List.ext_getElem
      · simp [effectiveAssign]
      · intro i hi _
        have hi' : i < K := by simpa [effectiveAssign] using hi
        simp only [effectiveAssign]
        rw [binOpPad_getElem, kw98c_getD_lt _ false (by simp [binOpPad, hi']),
          kw98c_getD_lt _ false (by simp [binOpPad, hi']),
          binOpPad_getElem, binOpPad_getElem,
          kw98c_getD_lt ((slicePad w 0 K).map (! ·)) false (by simp [hi']), List.getElem_map,
          ← kw98c_getD_lt (slicePad w 0 K) false (by simp [hi']), hAllFalse i hi',
          kw98c_getD_lt (slicePad w K K) false (by simp [hi'])]
        simp
    have hEvalW : evalCNF3Prog.acceptsAt K w = evalCNF3Bit K w [] := by
      have h := evalCNF3Prog_eval K w [] hwLen
      simp only [List.append_nil] at h
      simp [PolyProg.acceptsAt, h]
    have hFind : findSplit cnfPadBound (cnfWordLen K) = some K :=
      (findSplit_eq_some_iff cnfPadBound (cnfWordLen K) K).mpr rfl
    rw [hEvalW]
    simp only [satLang, hwLen, hFind]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, evalCNF3Bit, hEffIndep]
    constructor
    · intro h; exact ⟨fun _ => false, h⟩
    · rintro ⟨_, h⟩; exact h
  step_spec := fun K w hw hNotBase => by
    have hwLen : w.length = cnfWordLen K := by simpa [cnfWordLenExpr_eval] using hw
    have hHas : (slicePad w 0 K).any id = true := by
      simp only [PolyProg.acceptsAt, PolyProg.eval, PolyProg.reduceOr, PolyExpr.eval,
        List.map_cons, List.map_nil, List.headD_cons, Bool.not_not, List.all_eq_false,
        List.mem_map] at hNotBase
      obtain ⟨b, ⟨a, haMem, rfl⟩, hb⟩ := hNotBase
      rw [List.any_eq_true]
      refine ⟨a, haMem, ?_⟩
      cases a <;> simp at hb ⊢
    obtain ⟨i0, hi0K, hmChar, hi0Act, hRankLt⟩ :=
      count_true_clear_firstTrueMask (slicePad w 0 K) hHas
    have hi0Lt : i0 < K := by simpa using hi0K
    set active := slicePad w 0 K
    set forced := slicePad w K K
    set m := firstTrueMask active
    have hmLen : m.length = K := by simp [m, active]
    have hChildParts : ∀ b : Bool,
        let cb := (satChildProg b).eval K w
        cb.length = cnfWordLen K ∧
        slicePad cb 0 K = binOpPad (· && ·) active (m.map (! ·)) ∧
        slicePad cb K K = (if b then binOpPad (· || ·) forced m else binOpPad (· && ·) forced (m.map (! ·))) ∧
        slicePad cb (2 * K) (K * cnfClauseWidth K) = slicePad w (2 * K) (K * cnfClauseWidth K) := by
      intro b
      set na := binOpPad (· && ·) active (m.map (! ·))
      set nf := if b then binOpPad (· || ·) forced m else binOpPad (· && ·) forced (m.map (! ·))
      set tl := slicePad w (2 * K) (cnfTailLenExpr.eval K)
      have hnaL : na.length = K := by simp [na, binOpPad, active]
      have hnfL : nf.length = K := by cases b <;> simp [nf, binOpPad, forced]
      have htlL : tl.length = cnfTailLenExpr.eval K := slicePad_length ..
      have hcbEq : (satChildProg b).eval K w = na ++ (nf ++ tl) := by
        have hM : (firstTrueMaskProg .varN).eval K (slicePad w 0 K) = m :=
          firstTrueMaskProg_eval .varN K (slicePad w 0 K) (slicePad_length ..)
        cases b
        · simp only [satChildProg, Bool.false_eq_true, ↓reduceIte, PolyProg.eval, PolyExpr.eval, hM,
            na, nf, tl, active, forced, m]
        · simp only [satChildProg, ↓reduceIte, PolyProg.eval, PolyProg.bitOr, PolyExpr.eval, hM,
            na, nf, tl, active, forced, m]
          congr 1; congr 1
          apply List.ext_getElem
          · simp [binOpPad]
          · intro i hi _
            have hi' : i < K := by simp [binOpPad] at hi; omega
            rw [List.getElem_map, binOpPad_getElem, binOpPad_getElem,
              kw98c_getD_lt _ false (by simp [hi']), kw98c_getD_lt _ false (by simp [hi']),
              List.getElem_map, List.getElem_map,
              ← kw98c_getD_lt (slicePad w K K) false (by simp [hi']),
              ← kw98c_getD_lt (firstTrueMask (slicePad w 0 K)) false (by simp [hi'])]
            cases (slicePad w K K).getD i false <;>
              cases (firstTrueMask (slicePad w 0 K)).getD i false <;> rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcbEq]; simp only [List.length_append, hnaL, hnfL, htlL]
        have hT := two_mul_add_cnfTailLen K; omega
      · rw [hcbEq, ← hnaL, slicePad_append_left]
      · rw [hcbEq, ← List.append_assoc]
        apply List.ext_getElem
        · simp [hnfL]
        · intro i hi _
          have hi' : i < K := by simpa using hi
          simp only [slicePad, List.getElem_map, List.getElem_range]
          rw [kw98c_getD_lt _ _ (by simp [hnaL, hnfL]; omega),
            List.getElem_append_left (by simp [hnaL, hnfL]; omega),
            List.getElem_append_right (by omega)]
          simp [hnaL]
      · rw [hcbEq, ← List.append_assoc]
        have hClLe : K * cnfClauseWidth K ≤ cnfTailLenExpr.eval K := by
          simp only [cnfClauseWidth, cnfLitWidth, cnfTailLenExpr, PolyExpr.eval]
          nlinarith
        apply List.ext_getElem
        · simp
        · intro i hi _
          have hi' : i < K * cnfClauseWidth K := by simpa using hi
          simp only [slicePad, List.getElem_map, List.getElem_range]
          rw [kw98c_getD_lt _ _ (by simp [hnaL, hnfL, htlL]; omega),
            List.getElem_append_right (by simp [hnaL, hnfL]; omega)]
          have hsub : 2 * K + i - (na ++ nf).length = i := by simp [hnaL, hnfL]; omega
          simp only [hsub, tl, slicePad, List.getElem_map, List.getElem_range]
    obtain ⟨hL0, hA0, hF0, hC0⟩ := hChildParts false
    obtain ⟨hL1, hA1, hF1, hC1⟩ := hChildParts true
    have hEffChild : ∀ (b : Bool) (a : BinVec K),
        effectiveAssign K (slicePad ((satChildProg b).eval K w) 0 K)
            (slicePad ((satChildProg b).eval K w) K K) (List.ofFn a) =
          effectiveAssign K active forced
            (List.ofFn fun v : Fin K => if v.1 = i0 then b else a v) := by
      intro b a
      obtain ⟨_, hAb, hFb, _⟩ := hChildParts b
      rw [hAb, hFb]
      apply List.ext_getElem
      · simp [effectiveAssign]
      · intro j hj _
        have hj' : j < K := by simpa [effectiveAssign] using hj
        have hGetEff : ∀ (act frc asn : Word), act.length = K → frc.length = K → asn.length = K →
            (effectiveAssign K act frc asn)[j]'(by simp [effectiveAssign, hj']) =
              ((asn.getD j false && act.getD j false) ||
               (frc.getD j false && !(act.getD j false))) := by
          intro act frc asn haL hfL hsL
          simp only [effectiveAssign]
          rw [binOpPad_getElem, kw98c_getD_lt _ false (by simp [binOpPad, hj']),
            kw98c_getD_lt _ false (by simp [binOpPad, hfL, hj']),
            binOpPad_getElem, binOpPad_getElem,
            kw98c_getD_lt (slicePad asn 0 K) false (by simp [hj']),
            kw98c_getD_lt (act.map (! ·)) false (by simp [haL, hj']), List.getElem_map,
            ← kw98c_getD_lt act false (by simp [haL, hj'])]
          simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
        have hnaL : (binOpPad (· && ·) active (m.map (! ·))).length = K := by simp [binOpPad, active]
        have hnfL : (if b then binOpPad (· || ·) forced m else binOpPad (· && ·) forced (m.map (! ·))).length = K := by
          cases b <;> simp [binOpPad, forced]
        rw [hGetEff _ _ _ hnaL hnfL (by simp), hGetEff _ _ _ (by simp [active]) (by simp [forced]) (by simp)]
        have hmAt : m.getD j false = decide (j = i0) := hmChar j (by simpa [active] using hj')
        have hNaAt : (binOpPad (· && ·) active (m.map (! ·))).getD j false =
            (active.getD j false && !(decide (j = i0))) := by
          rw [kw98c_getD_lt _ false (by omega), binOpPad_getElem,
            kw98c_getD_lt (m.map (! ·)) false (by simp [hmLen, hj']), List.getElem_map,
            ← kw98c_getD_lt m false (by omega), hmAt]
        have hNfAt : (if b then binOpPad (· || ·) forced m
            else binOpPad (· && ·) forced (m.map (! ·))).getD j false =
            if j = i0 then b else forced.getD j false := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [kw98c_getD_lt _ false (by simp [binOpPad, forced, hj']), binOpPad_getElem,
              kw98c_getD_lt (m.map (! ·)) false (by simp [hmLen, hj']), List.getElem_map,
              ← kw98c_getD_lt m false (by omega), hmAt]
            by_cases hjeq : j = i0 <;> simp [hjeq]
          · simp only [↓reduceIte]
            rw [kw98c_getD_lt _ false (by simp [binOpPad, forced, hj']), binOpPad_getElem, hmAt]
            by_cases hjeq : j = i0 <;> simp [hjeq]
        have hAsn1 : (List.ofFn a).getD j false = a ⟨j, hj'⟩ := by
          rw [kw98c_getD_lt _ false (by simp [hj']), List.getElem_ofFn]
        have hAsn2 : (List.ofFn fun v : Fin K => if v.1 = i0 then b else a v).getD j false =
            if j = i0 then b else a ⟨j, hj'⟩ := by
          rw [kw98c_getD_lt _ false (by simp [hj']), List.getElem_ofFn]
        rw [hNaAt, hNfAt, hAsn1, hAsn2]
        by_cases hjeq : j = i0
        · subst hjeq; rw [hi0Act]; simp
        · simp [hjeq]
    have hFind : findSplit cnfPadBound (cnfWordLen K) = some K :=
      (findSplit_eq_some_iff cnfPadBound (cnfWordLen K) K).mpr rfl
    refine ⟨?_, by simpa [hA0] using hRankLt, by simpa [hA1] using hRankLt⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, satLang, hwLen, hL0, hL1, hFind, decide_eq_true_eq]
    simp only [evalCNF3Bit]
    constructor
    · rintro ⟨a, ha⟩
      cases hb : a ⟨i0, hi0Lt⟩
      · left
        refine ⟨a, ?_⟩
        rw [hC0, hEffChild false a]
        have hEqA : (fun v : Fin K => if v.1 = i0 then false else a v) = a := by
          funext v; by_cases hv : v.1 = i0
          · have : v = ⟨i0, hi0Lt⟩ := Fin.ext hv; subst this; simp [hb]
          · simp [hv]
        rw [hEqA]; exact ha
      · right
        refine ⟨a, ?_⟩
        rw [hC1, hEffChild true a]
        have hEqA : (fun v : Fin K => if v.1 = i0 then true else a v) = a := by
          funext v; by_cases hv : v.1 = i0
          · have : v = ⟨i0, hi0Lt⟩ := Fin.ext hv; subst this; simp [hb]
          · simp [hv]
        rw [hEqA]; exact ha
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · rw [hC0, hEffChild false a] at ha
        exact ⟨fun v => if v.1 = i0 then false else a v, ha⟩
      · rw [hC1, hEffChild true a] at ha
        exact ⟨fun v => if v.1 = i0 then true else a v, ha⟩

/-- **Zero-Error `SAT` Self-Reducibility Certification (`selfRedConsistent_iff_eq_sat`):**
Local self-reducibility consistency for `satSelfRedSpec` is equivalent to exact agreement with
`satLang` on all `(satSelfRedSpec.inLen.eval K)`-bit formulas. -/
theorem selfRedConsistent_iff_eq_sat (K : Nat) (f : BinVec (satSelfRedSpec.inLen.eval K) → Bool) :
    satSelfRedSpec.Consistent K f ↔
      ∀ x : BinVec (satSelfRedSpec.inLen.eval K), f x = satLang (List.ofFn x) :=
  satSelfRedSpec.consistent_iff_eq_lang K f

/-! ### Self-Reducible `NP` Prefix-Extension Language (`prefixSelfRedSpec`) -/

/-- Padding bound for `prefixLang V w₁ w₂` so `findSplit (prefixPadBound w₁ w₂)` recovers `n`. -/
def prefixPadBound (w₁ w₂ : PolyBound) : PolyBound :=
  { coeff := w₁.coeff + 2 * w₂.coeff + 1, deg := max w₁.deg w₂.deg }

/-- Total encoded word length of a `prefixLang V w₁ w₂` instance at scale `n`. -/
def prefixWordLen (w₁ w₂ : PolyBound) (n : Nat) : Nat :=
  n + (prefixPadBound w₁ w₂).eval n

/-- `PolyExpr` for `prefixWordLen w₁ w₂ n`. -/
def prefixWordLenExpr (w₁ w₂ : PolyBound) : PolyExpr :=
  .add .varN (prefixPadBound w₁ w₂).toPolyExpr

/-- `prefixWordLenExpr w₁ w₂` evaluates to `prefixWordLen w₁ w₂ n`. -/
@[simp] theorem prefixWordLenExpr_eval (w₁ w₂ : PolyBound) (n : Nat) :
    (prefixWordLenExpr w₁ w₂).eval n = prefixWordLen w₁ w₂ n := by
  simp [prefixWordLenExpr, prefixWordLen, PolyExpr.eval]

/-- `findSplit (prefixPadBound w₁ w₂) (prefixWordLen w₁ w₂ n) = some n`. -/
@[simp] theorem findSplit_prefixWordLen (w₁ w₂ : PolyBound) (n : Nat) :
    findSplit (prefixPadBound w₁ w₂) (prefixWordLen w₁ w₂ n) = some n :=
  (findSplit_eq_some_iff (prefixPadBound w₁ w₂) (prefixWordLen w₁ w₂ n) n).mpr rfl

/-- `w₁.eval n + 2 * w₂.eval n ≤ (prefixPadBound w₁ w₂).eval n`. -/
theorem prefixPadBound_ge (w₁ w₂ : PolyBound) (n : Nat) :
    w₁.eval n + 2 * w₂.eval n ≤ (prefixPadBound w₁ w₂).eval n := by
  simp only [prefixPadBound, PolyBound.eval]
  have h1 : (n + 1) ^ w₁.deg ≤ (n + 1) ^ max w₁.deg w₂.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ w₂.deg ≤ (n + 1) ^ max w₁.deg w₂.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  have h3 := Nat.mul_le_mul_left w₁.coeff h1
  have h4 := Nat.mul_le_mul_left (2 * w₂.coeff) h2
  have h5 : (w₁.coeff + 2 * w₂.coeff) * (n + 1) ^ max w₁.deg w₂.deg ≤
      (w₁.coeff + 2 * w₂.coeff + 1) * (n + 1) ^ max w₁.deg w₂.deg :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  calc w₁.coeff * (n + 1) ^ w₁.deg + 2 * (w₂.coeff * (n + 1) ^ w₂.deg)
      = w₁.coeff * (n + 1) ^ w₁.deg + (2 * w₂.coeff) * (n + 1) ^ w₂.deg := by ring
    _ ≤ w₁.coeff * (n + 1) ^ max w₁.deg w₂.deg + (2 * w₂.coeff) * (n + 1) ^ max w₁.deg w₂.deg :=
        Nat.add_le_add h3 h4
    _ = (w₁.coeff + 2 * w₂.coeff) * (n + 1) ^ max w₁.deg w₂.deg := by ring
    _ ≤ (w₁.coeff + 2 * w₂.coeff + 1) * (n + 1) ^ max w₁.deg w₂.deg := h5

/-- Self-reducible `NP` prefix-extension language for a `Σ_2^P` matrix `V`:
given `x (n) ++ y₁ (w₁(n)) ++ pMask (w₂(n)) ++ pVals (w₂(n)) ++ pad`, asks whether there exists
`y₂ : BinVec (w₂(n))` agreeing with `pVals` wherever `pMask = true` such that `V(x, y₁, y₂) = false`. -/
def prefixLang (V : PolyProg) (w₁ w₂ : PolyBound) : Lang := fun w =>
  match findSplit (prefixPadBound w₁ w₂) w.length with
  | none => false
  | some n =>
    let x := slicePad w 0 n
    let y₁ := slicePad w n (w₁.eval n)
    let pMask := slicePad w (n + w₁.eval n) (w₂.eval n)
    let pVals := slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n)
    decide (∃ y₂ : BinVec (w₂.eval n),
      (∀ j : Fin (w₂.eval n), pMask.getD j.1 false = true → y₂ j = pVals.getD j.1 false) ∧
      V.acceptsAt n (x ++ y₁ ++ List.ofFn y₂) = false)

/-- `prefixLang V w₁ w₂` lies in `InNP` via `PolyProg.onSplit`. -/
theorem prefixLang_inNP (V : PolyProg) (w₁ w₂ : PolyBound) :
    InNP (prefixLang V w₁ w₂) := by
  let wLenE := prefixWordLenExpr w₁ w₂
  let xE := PolyProg.slice (.const 0) .varN
  let y1E := PolyProg.slice .varN w₁.toPolyExpr
  let pMaskE := PolyProg.slice (.add .varN w₁.toPolyExpr) w₂.toPolyExpr
  let pValsE := PolyProg.slice (.add (.add .varN w₁.toPolyExpr) w₂.toPolyExpr) w₂.toPolyExpr
  let y2E := PolyProg.slice wLenE w₂.toPolyExpr
  let agreeP := PolyProg.bitNot (.reduceOr (.bitAnd pMaskE (PolyProg.bitXor y2E pValsE)))
  let rejP := PolyProg.comp (.concat (.concat xE y1E) y2E) (negateHeadProg V)
  let verifP := PolyProg.bitAnd agreeP rejP
  refine ⟨.onSplit (prefixPadBound w₁ w₂) [w₂] verifP, w₂, fun w => ?_⟩
  simp only [prefixLang]
  cases hsp : findSplit (prefixPadBound w₁ w₂) w.length with
  | none =>
    simp [PolyProg.acceptsAt, PolyProg.eval, hsp]
  | some n =>
    dsimp only
    rw [decide_eq_true_eq]
    simp only [PolyProg.acceptsAt, PolyProg.eval, hsp, List.headD_cons]
    have hwLen : w.length = prefixWordLen w₁ w₂ n := by
      have h1 := (findSplit_eq_some_iff (prefixPadBound w₁ w₂) w.length n).mp hsp
      simp [prefixWordLen, h1]
    have hnLe : n ≤ w.length := by rw [hwLen]; simp [prefixWordLen]
    have hw2Le : w₂.eval n ≤ w₂.eval w.length := w₂.eval_mono hnLe
    have hPadGe : n + w₁.eval n + 2 * w₂.eval n ≤ w.length := by
      rw [hwLen, prefixWordLen]; have := prefixPadBound_ge w₁ w₂ n; omega
    have hEvalY : ∀ y : BinVec (w₂.eval w.length),
        (verifP.eval n (slicePad (w ++ List.ofFn y) 0 w.length ++
          unpackSplitBlocks n w.length [w₂] w.length (w ++ List.ofFn y))).headD false = true ↔
          (∀ j : Fin (w₂.eval n),
            (slicePad w (n + w₁.eval n) (w₂.eval n)).getD j.1 false = true →
            y ⟨j.1, lt_of_lt_of_le j.2 hw2Le⟩ =
              (slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n)).getD j.1 false) ∧
          V.acceptsAt n (slicePad w 0 n ++ slicePad w n (w₁.eval n) ++
            List.ofFn (fun j : Fin (w₂.eval n) => y ⟨j.1, lt_of_lt_of_le j.2 hw2Le⟩)) = false := by
      intro y
      let yTrunc : BinVec (w₂.eval n) := fun j => y ⟨j.1, lt_of_lt_of_le j.2 hw2Le⟩
      have hHead : slicePad (w ++ List.ofFn y) 0 w.length = w := slicePad_append_left ..
      have hTail : unpackSplitBlocks n w.length [w₂] w.length (w ++ List.ofFn y) = List.ofFn yTrunc := by
        simp only [unpackSplitBlocks, List.append_nil]
        apply List.ext_getElem
        · simp [yTrunc]
        · intro i hi _
          have hi' : i < w₂.eval n := by simpa using hi
          have hiy : i < (List.ofFn y).length := by simp; exact lt_of_lt_of_le hi' hw2Le
          simp only [slicePad, List.getElem_map, List.getElem_range, List.getElem_ofFn, yTrunc]
          rw [kw98c_getD_lt _ _ (by simp only [List.length_append, List.length_ofFn] at hiy ⊢; omega),
            List.getElem_append_right (by omega)]
          simp
      rw [hHead, hTail]
      set buf := w ++ List.ofFn yTrunc
      have hSx : slicePad buf 0 n = slicePad w 0 n := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add, buf]
        rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
          kw98c_getD_lt _ _ (by omega)]
      have hSy1 : slicePad buf n (w₁.eval n) = slicePad w n (w₁.eval n) := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < w₁.eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, buf]
        rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
          kw98c_getD_lt _ _ (by omega)]
      have hSm : slicePad buf (n + w₁.eval n) (w₂.eval n) = slicePad w (n + w₁.eval n) (w₂.eval n) := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < w₂.eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, buf]
        rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
          kw98c_getD_lt _ _ (by omega)]
      have hSv : slicePad buf (n + w₁.eval n + w₂.eval n) (w₂.eval n) =
          slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n) := by
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < w₂.eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, buf]
        rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
          kw98c_getD_lt _ _ (by omega)]
      have hSy2 : slicePad buf (prefixWordLen w₁ w₂ n) (w₂.eval n) = List.ofFn yTrunc := by
        have h1 := slicePad_append_right w (List.ofFn yTrunc)
        simpa [buf, hwLen] using h1
      have hRejHead : (rejP.eval n buf).headD false =
          !(V.acceptsAt n (slicePad w 0 n ++ slicePad w n (w₁.eval n) ++ List.ofFn yTrunc)) := by
        have h := negateHeadProg_acceptsAt V n (slicePad w 0 n ++ slicePad w n (w₁.eval n) ++ List.ofFn yTrunc)
        simpa [rejP, xE, y1E, y2E, wLenE, PolyProg.acceptsAt, PolyProg.eval, PolyExpr.eval,
          PolyBound.eval_toPolyExpr, prefixWordLenExpr_eval, hSx, hSy1, hSy2] using h
      set pm := slicePad w (n + w₁.eval n) (w₂.eval n)
      set pv := slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n)
      have hAgreeEval :
          (agreeP.eval n buf).headD false = true ↔
          ∀ j : Fin (w₂.eval n), pm.getD j.1 false = true → yTrunc j = pv.getD j.1 false := by
        simp only [agreeP, pMaskE, pValsE, y2E, wLenE, PolyProg.eval, PolyProg.reduceOr,
          PolyProg.bitXor, PolyProg.bitOr, PolyExpr.eval, PolyBound.eval_toPolyExpr,
          prefixWordLenExpr_eval, hSm, hSv, hSy2, List.map_cons, List.map_nil, List.headD_cons,
          Bool.not_not, List.all_eq_true, List.mem_map]
        set badVec := binOpPad (· && ·) pm
          (binOpPad (· && ·)
            ((binOpPad (· && ·) ((List.ofFn yTrunc).map (! ·)) (pv.map (! ·))).map (! ·))
            ((binOpPad (· && ·) (List.ofFn yTrunc) pv).map (! ·)))
        have hBadLen : badVec.length = w₂.eval n := by simp [badVec, binOpPad, pm]
        have hBadAt : ∀ j : Fin (w₂.eval n),
            badVec[j.1]'(by omega) = (pm.getD j.1 false && (yTrunc j != pv.getD j.1 false)) := by
          intro j
          simp only [badVec]
          rw [binOpPad_getElem,
            kw98c_getD_lt (binOpPad (· && ·) _ _) false (by simp [binOpPad, j.2]),
            binOpPad_getElem,
            kw98c_getD_lt ((binOpPad (· && ·) ((List.ofFn yTrunc).map (! ·)) (pv.map (! ·))).map (! ·))
              false (by simp [binOpPad, j.2]),
            kw98c_getD_lt ((binOpPad (· && ·) (List.ofFn yTrunc) pv).map (! ·))
              false (by simp [binOpPad, j.2]),
            List.getElem_map, List.getElem_map,
            binOpPad_getElem, binOpPad_getElem,
            kw98c_getD_lt ((List.ofFn yTrunc).map (! ·)) false (by simp [j.2]),
            kw98c_getD_lt (pv.map (! ·)) false (by simp [pv, j.2]),
            List.getElem_map, List.getElem_map, List.getElem_ofFn,
            kw98c_getD_lt (List.ofFn yTrunc) false (by simp [j.2]), List.getElem_ofFn,
            ← kw98c_getD_lt pv false (by simp [pv, j.2])]
          cases pm.getD j.1 false <;> cases yTrunc j <;> cases pv.getD j.1 false <;> rfl
        constructor
        · intro hAll j hj
          have hb := hAll (!(badVec[j.1]'(by omega))) ⟨badVec[j.1]'(by omega), List.getElem_mem _, rfl⟩
          rw [hBadAt j, hj] at hb
          cases hy0 : yTrunc j <;> cases hp0 : pv.getD j.1 false <;>
            rw [hy0, hp0] at hb <;> simp at hb ⊢
        · intro hJ x' ⟨b, hbMem, hbEq⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbMem
          have hbj := hBadAt ⟨j, by omega⟩
          have hF : badVec[j]'hj = false := by
            rw [hbj]
            cases hpm : pm.getD j false
            · rfl
            · rw [hJ ⟨j, by omega⟩ hpm]; simp
          rw [← hbEq, hF]; rfl
      have hVerifHead : (verifP.eval n buf).headD false =
          ((agreeP.eval n buf).headD false &&
           !(V.acceptsAt n (slicePad w 0 n ++ slicePad w n (w₁.eval n) ++ List.ofFn yTrunc))) := by
        have hAgLen : (agreeP.eval n buf).length = 1 := by
          simp [agreeP, PolyProg.eval, PolyProg.reduceOr]
        simp only [verifP, PolyProg.eval]
        have hVL : (binOpPad (· && ·) (agreeP.eval n buf) (rejP.eval n buf)).length = 1 := by
          simp [binOpPad, hAgLen]
        have hHd : ∀ (l : Word) (hl : l.length = 1), l.headD false = l[0]'(by omega) := by
          intro l hl; cases l with | nil => simp at hl | cons _ _ => rfl
        rw [hHd _ hVL, binOpPad_getElem, ← hRejHead]
        have hG0 : ∀ l : Word, l.getD 0 false = l.headD false := fun l => by cases l <;> rfl
        rw [hG0, hG0]
      rw [hVerifHead, Bool.and_eq_true, hAgreeEval, Bool.not_eq_true']
    constructor
    · rintro ⟨y₂, hyMask, hyRej⟩
      let yFull : BinVec (w₂.eval w.length) := fun j => if h : j.1 < w₂.eval n then y₂ ⟨j.1, h⟩ else false
      refine ⟨yFull, ?_⟩
      rw [hEvalY yFull]
      refine ⟨fun j hj => by simpa [yFull, j.2] using hyMask j hj, ?_⟩
      have hEqL : (List.ofFn fun j : Fin (w₂.eval n) => yFull ⟨j.1, lt_of_lt_of_le j.2 hw2Le⟩) =
          List.ofFn y₂ := by
        apply List.ext_getElem <;> simp [yFull]
      rw [hEqL]
      simpa [PolyProg.acceptsAt] using hyRej
    · rintro ⟨y, hy⟩
      rw [hEvalY y] at hy
      exact ⟨fun j => y ⟨j.1, lt_of_lt_of_le j.2 hw2Le⟩, hy⟩

/-- `PolyProg` computing the `b`-child of a `prefixLang V w₁ w₂` word by setting the first `false`
bit of `pMask` to `true` and pinning the corresponding bit of `pVals` to `b`. -/
def prefixChildProg (w₁ w₂ : PolyBound) (b : Bool) : PolyProg :=
  let xE := PolyProg.slice (.const 0) .varN
  let y1E := PolyProg.slice .varN w₁.toPolyExpr
  let pMaskE := PolyProg.slice (.add .varN w₁.toPolyExpr) w₂.toPolyExpr
  let pValsE := PolyProg.slice (.add (.add .varN w₁.toPolyExpr) w₂.toPolyExpr) w₂.toPolyExpr
  let m := PolyProg.comp (.bitNot pMaskE) (firstTrueMaskProg w₂.toPolyExpr)
  let newMask := PolyProg.bitOr pMaskE m
  let newVals :=
    if b then PolyProg.bitOr pValsE m
    else PolyProg.bitAnd pValsE (.bitNot m)
  .comp (.concat (.concat xE y1E) (.concat newMask newVals))
    (.slice (.const 0) (prefixWordLenExpr w₁ w₂))

/-- Concrete `SelfRedSpec` for `prefixLang V w₁ w₂`. -/
def prefixSelfRedSpec (V : PolyProg) (w₁ w₂ : PolyBound) : SelfRedSpec where
  lang := prefixLang V w₁ w₂
  inLen := prefixWordLenExpr w₁ w₂
  isBaseProg := .reduceAnd (.slice (.add .varN w₁.toPolyExpr) w₂.toPolyExpr)
  baseEvalProg := .comp
    (.concat (.concat (.slice (.const 0) .varN) (.slice .varN w₁.toPolyExpr))
      (.slice (.add (.add .varN w₁.toPolyExpr) w₂.toPolyExpr) w₂.toPolyExpr)) (negateHeadProg V)
  child0Prog := prefixChildProg w₁ w₂ false
  child1Prog := prefixChildProg w₁ w₂ true
  rank := fun n w => (slicePad w (n + w₁.eval n) (w₂.eval n)).count false
  lang_inNP := prefixLang_inNP V w₁ w₂
  child0_length := fun n w _ => by
    simp [prefixChildProg, PolyProg.eval, prefixWordLenExpr_eval]
  child1_length := fun n w _ => by
    simp [prefixChildProg, PolyProg.eval, prefixWordLenExpr_eval]
  base_spec := fun n w hw hBase => by
    have hwLen : w.length = prefixWordLen w₁ w₂ n := by simpa [prefixWordLenExpr_eval] using hw
    have hAllT : ∀ j < w₂.eval n, (slicePad w (n + w₁.eval n) (w₂.eval n)).getD j false = true := by
      intro j hj
      simp only [PolyProg.acceptsAt, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr,
        List.headD_cons, List.all_eq_true] at hBase
      rw [kw98c_getD_lt _ _ (by simp [hj])]
      exact hBase _ (List.getElem_mem _)
    have hBaseEval : (PolyProg.comp
        (.concat (.concat (.slice (.const 0) .varN) (.slice .varN w₁.toPolyExpr))
          (.slice (.add (.add .varN w₁.toPolyExpr) w₂.toPolyExpr) w₂.toPolyExpr)) (negateHeadProg V)).acceptsAt n w =
        !(V.acceptsAt n (slicePad w 0 n ++ slicePad w n (w₁.eval n) ++
          slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n))) := by
      have h := negateHeadProg_acceptsAt V n (slicePad w 0 n ++ slicePad w n (w₁.eval n) ++
        slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n))
      simpa [PolyProg.acceptsAt, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr] using h
    rw [hBaseEval]
    simp only [prefixLang, hwLen, findSplit_prefixWordLen]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · intro hRej
      refine ⟨wordToBinVec (w₂.eval n) (slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n)),
        fun _ _ => rfl, ?_⟩
      rwa [list_ofFn_wordToBinVec_eq (slicePad_length ..)]
    · rintro ⟨y₂, hyMask, hyRej⟩
      have hEq : List.ofFn y₂ = slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n) := by
        apply List.ext_getElem
        · simp
        · intro j hj _
          have hj' : j < w₂.eval n := by simpa using hj
          simp only [List.getElem_ofFn]
          have h := hyMask ⟨j, hj'⟩ (hAllT j hj')
          rwa [kw98c_getD_lt _ _ (by simp [hj'])] at h
      rwa [← hEq]
  step_spec := fun n w hw hNotBase => by
    have hwLen : w.length = prefixWordLen w₁ w₂ n := by simpa [prefixWordLenExpr_eval] using hw
    set x := slicePad w 0 n
    set y₁ := slicePad w n (w₁.eval n)
    set pm := slicePad w (n + w₁.eval n) (w₂.eval n)
    set pv := slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n)
    have hHasF : (pm.map (! ·)).any id = true := by
      simp only [PolyProg.acceptsAt, PolyProg.eval, PolyExpr.eval, PolyBound.eval_toPolyExpr,
        List.headD_cons, List.all_eq_false] at hNotBase
      obtain ⟨b, hbMem, hb⟩ := hNotBase
      rw [List.any_eq_true]
      refine ⟨!b, List.mem_map.mpr ⟨b, hbMem, rfl⟩, ?_⟩
      cases b <;> simp at hb ⊢
    obtain ⟨j0, hj0M, hmChar, hj0Not, hRankLtN⟩ :=
      count_true_clear_firstTrueMask (pm.map (! ·)) hHasF
    have hj0Lt : j0 < w₂.eval n := by simpa [pm] using hj0M
    have hj0Pm : pm.getD j0 false = false := by
      rw [kw98c_getD_lt _ _ (by simp [pm, hj0Lt])] at hj0Not ⊢
      simp only [List.getElem_map] at hj0Not
      cases h : pm[j0]'(by simp [pm, hj0Lt]) <;> simp [h] at hj0Not ⊢
    set m := firstTrueMask (pm.map (! ·))
    have hmLen : m.length = w₂.eval n := by simp [m, pm]
    have hPadGe : n + w₁.eval n + 2 * w₂.eval n ≤ prefixWordLen w₁ w₂ n := by
      simp only [prefixWordLen]; have := prefixPadBound_ge w₁ w₂ n; omega
    have hChildParts : ∀ b : Bool,
        let cb := (prefixChildProg w₁ w₂ b).eval n w
        cb.length = prefixWordLen w₁ w₂ n ∧
        slicePad cb 0 n = x ∧
        slicePad cb n (w₁.eval n) = y₁ ∧
        slicePad cb (n + w₁.eval n) (w₂.eval n) = binOpPad (· || ·) pm m ∧
        slicePad cb (n + w₁.eval n + w₂.eval n) (w₂.eval n) =
          (if b then binOpPad (· || ·) pv m else binOpPad (· && ·) pv (m.map (! ·))) := by
      intro b
      set nm := binOpPad (· || ·) pm m
      set nv := if b then binOpPad (· || ·) pv m else binOpPad (· && ·) pv (m.map (! ·))
      have hnmL : nm.length = w₂.eval n := by simp [nm, binOpPad, pm]
      have hnvL : nv.length = w₂.eval n := by cases b <;> simp [nv, binOpPad, pv]
      have hcbEq : (prefixChildProg w₁ w₂ b).eval n w =
          slicePad ((x ++ y₁) ++ (nm ++ nv)) 0 (prefixWordLen w₁ w₂ n) := by
        have hM : (firstTrueMaskProg w₂.toPolyExpr).eval n
            ((slicePad w (n + w₁.eval n) (w₂.eval n)).map (! ·)) = m := by
          simpa [m, pm] using firstTrueMaskProg_eval w₂.toPolyExpr n (pm.map (! ·)) (by simp [pm])
        have hOrEq : ∀ u : Word, u.length = w₂.eval n →
            (binOpPad (· && ·) (u.map (! ·)) (m.map (! ·))).map (! ·) = binOpPad (· || ·) u m := by
          intro u hu
          apply List.ext_getElem
          · simp [binOpPad, hu]
          · intro i hi _
            have hi' : i < w₂.eval n := by simp [binOpPad, hu] at hi; omega
            rw [List.getElem_map, binOpPad_getElem, binOpPad_getElem,
              kw98c_getD_lt (u.map (! ·)) false (by simp [hu, hi']),
              kw98c_getD_lt (m.map (! ·)) false (by simp [hmLen, hi']),
              List.getElem_map, List.getElem_map,
              ← kw98c_getD_lt u false (by omega), ← kw98c_getD_lt m false (by omega)]
            cases u.getD i false <;> cases m.getD i false <;> rfl
        have hNmEq := hOrEq pm (slicePad_length ..)
        cases b
        · simp only [prefixChildProg, Bool.false_eq_true, ↓reduceIte, PolyProg.eval, PolyProg.bitOr,
            PolyExpr.eval, PolyBound.eval_toPolyExpr, prefixWordLenExpr_eval, hM]
          rw [show slicePad w (n + w₁.eval n) (w₂.eval n) = pm from rfl, hNmEq]
          rfl
        · have hNvEq := hOrEq pv (slicePad_length ..)
          simp only [prefixChildProg, ↓reduceIte, PolyProg.eval, PolyProg.bitOr,
            PolyExpr.eval, PolyBound.eval_toPolyExpr, prefixWordLenExpr_eval, hM]
          rw [show slicePad w (n + w₁.eval n) (w₂.eval n) = pm from rfl,
            show slicePad w (n + w₁.eval n + w₂.eval n) (w₂.eval n) = pv from rfl, hNmEq, hNvEq]
          rfl
      have hPreLen : ((x ++ y₁) ++ (nm ++ nv)).length = n + w₁.eval n + 2 * w₂.eval n := by
        simp [x, y₁, hnmL, hnvL]; omega
      have hSliceSub : ∀ start len, start + len ≤ n + w₁.eval n + 2 * w₂.eval n →
          slicePad (slicePad ((x ++ y₁) ++ (nm ++ nv)) 0 (prefixWordLen w₁ w₂ n)) start len =
          slicePad ((x ++ y₁) ++ (nm ++ nv)) start len := by
        intro start len hst
        apply List.ext_getElem; · simp
        intro i hi _; have hi' : i < len := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
        rw [kw98c_getD_lt _ _ (by simp; omega)]
        simp [List.getElem_map, List.getElem_range]
      refine ⟨by rw [hcbEq]; simp, ?_, ?_, ?_, ?_⟩
      · rw [hcbEq, hSliceSub 0 n (by omega), List.append_assoc]
        have hLx : x.length = n := slicePad_length ..
        rw [← hLx, slicePad_append_left]
      · rw [hcbEq, hSliceSub n (w₁.eval n) (by omega)]
        apply List.ext_getElem; · simp [y₁]
        intro i hi _; have hi' : i < w₁.eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by rw [hPreLen]; omega),
          List.getElem_append_left (by simp [x, y₁]; omega),
          List.getElem_append_right (by simp [x])]
        simp [x, y₁]
      · rw [hcbEq, hSliceSub (n + w₁.eval n) (w₂.eval n) (by omega)]
        apply List.ext_getElem; · simp [hnmL]
        intro i hi _; have hi' : i < w₂.eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by rw [hPreLen]; omega),
          List.getElem_append_right (by simp [x, y₁])]
        have hsub : n + w₁.eval n + i - (x ++ y₁).length = i := by simp [x, y₁]
        simp only [hsub]
        rw [List.getElem_append_left (by omega)]
      · rw [hcbEq, hSliceSub (n + w₁.eval n + w₂.eval n) (w₂.eval n) (by omega)]
        apply List.ext_getElem; · simp [hnvL]
        intro i hi _; have hi' : i < w₂.eval n := by simpa using hi
        simp only [slicePad, List.getElem_map, List.getElem_range]
        rw [kw98c_getD_lt _ _ (by rw [hPreLen]; omega),
          List.getElem_append_right (by simp [x, y₁]; omega)]
        have hsub : n + w₁.eval n + w₂.eval n + i - (x ++ y₁).length = w₂.eval n + i := by
          simp [x, y₁]; omega
        simp only [hsub]
        rw [List.getElem_append_right (by omega)]
        have hsub2 : w₂.eval n + i - nm.length = i := by omega
        simp [hsub2]
    have hCountNot : ∀ l : Word, l.count false = (l.map (! ·)).count true := by
      intro l
      induction l with
      | nil => rfl
      | cons a as ih => cases a <;> simp [ih]
    have hNotNm : (binOpPad (· || ·) pm m).map (! ·) =
        binOpPad (· && ·) (pm.map (! ·)) (m.map (! ·)) := by
      apply List.ext_getElem
      · simp [binOpPad, pm]
      · intro i hi _
        have hi' : i < w₂.eval n := by simp [binOpPad, pm] at hi; omega
        rw [List.getElem_map, binOpPad_getElem, binOpPad_getElem,
          kw98c_getD_lt (pm.map (! ·)) false (by simp [pm, hi']),
          kw98c_getD_lt (m.map (! ·)) false (by simp [hmLen, hi']),
          List.getElem_map, List.getElem_map,
          ← kw98c_getD_lt pm false (by simp [pm, hi']), ← kw98c_getD_lt m false (by omega)]
        cases pm.getD i false <;> cases m.getD i false <;> rfl
    have hRankDec : (binOpPad (· || ·) pm m).count false < pm.count false := by
      rw [hCountNot, hCountNot, hNotNm]; exact hRankLtN
    obtain ⟨hL0, hX0, hY0, hM0, hV0⟩ := hChildParts false
    obtain ⟨hL1, hX1, hY1, hM1, hV1⟩ := hChildParts true
    have hChildAgree : ∀ (b : Bool) (y₂ : BinVec (w₂.eval n)),
        (∀ j : Fin (w₂.eval n),
          (binOpPad (· || ·) pm m).getD j.1 false = true →
          y₂ j = (if b then binOpPad (· || ·) pv m else binOpPad (· && ·) pv (m.map (! ·))).getD j.1 false) ↔
        ((∀ j : Fin (w₂.eval n), pm.getD j.1 false = true → y₂ j = pv.getD j.1 false) ∧
         y₂ ⟨j0, hj0Lt⟩ = b) := by
      intro b y₂
      have hmGet : ∀ j : Fin (w₂.eval n), m.getD j.1 false = decide (j.1 = j0) :=
        fun j => hmChar j.1 (by simp [pm, j.2])
      have hNmGet : ∀ j : Fin (w₂.eval n),
          (binOpPad (· || ·) pm m).getD j.1 false = (pm.getD j.1 false || decide (j.1 = j0)) := by
        intro j
        rw [kw98c_getD_lt _ _ (by simp [binOpPad, pm, j.2]), binOpPad_getElem, hmGet j]
      have hNvGet : ∀ j : Fin (w₂.eval n),
          (if b then binOpPad (· || ·) pv m else binOpPad (· && ·) pv (m.map (! ·))).getD j.1 false =
            if j.1 = j0 then b else pv.getD j.1 false := by
        intro j
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [kw98c_getD_lt _ _ (by simp [binOpPad, pv, j.2]), binOpPad_getElem,
            kw98c_getD_lt (m.map (! ·)) false (by simp [hmLen, j.2]), List.getElem_map,
            ← kw98c_getD_lt m false (by omega), hmGet j]
          by_cases hj : j.1 = j0 <;> simp [hj]
        · simp only [↓reduceIte]
          rw [kw98c_getD_lt _ _ (by simp [binOpPad, pv, j.2]), binOpPad_getElem, hmGet j]
          by_cases hj : j.1 = j0 <;> simp [hj]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, ?_⟩
        · have hjne : j.1 ≠ j0 := by intro heq; rw [heq, hj0Pm] at hj; cases hj
          have h1 := h j (by rw [hNmGet j, hj]; rfl)
          rwa [hNvGet j, ite_eq_right_iff.mpr (fun hc => absurd hc hjne)] at h1
        · have h1 := h ⟨j0, hj0Lt⟩ (by rw [hNmGet ⟨j0, hj0Lt⟩]; simp)
          rw [hNvGet ⟨j0, hj0Lt⟩] at h1
          simpa using h1
      · rintro ⟨hPm, hJ0⟩ j hj
        rw [hNmGet j, Bool.or_eq_true] at hj
        rw [hNvGet j]
        by_cases hjeq : j.1 = j0
        · simp only [hjeq, ↓reduceIte]
          have : j = ⟨j0, hj0Lt⟩ := Fin.ext hjeq
          rwa [this]
        · simp only [hjeq, ↓reduceIte]
          rcases hj with h1 | h2
          · exact hPm j h1
          · simp [hjeq] at h2
    refine ⟨?_, by rw [hM0]; exact hRankDec, by rw [hM1]; exact hRankDec⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, prefixLang, hwLen, hL0, hL1, findSplit_prefixWordLen,
      decide_eq_true_eq, hX0, hY0, hM0, hV0, hX1, hY1, hM1, hV1]
    constructor
    · rintro ⟨y₂, hyM, hyR⟩
      cases hb : y₂ ⟨j0, hj0Lt⟩
      · left; exact ⟨y₂, (hChildAgree false y₂).mpr ⟨hyM, hb⟩, hyR⟩
      · right; exact ⟨y₂, (hChildAgree true y₂).mpr ⟨hyM, hb⟩, hyR⟩
    · rintro (⟨y₂, hyM, hyR⟩ | ⟨y₂, hyM, hyR⟩)
      · exact ⟨y₂, ((hChildAgree false y₂).mp hyM).1, hyR⟩
      · exact ⟨y₂, ((hChildAgree true y₂).mp hyM).1, hyR⟩

/-- **Zero-Error Prefix Self-Reducibility Certification (`prefixSelfRedConsistent_iff_eq_prefixLang`):**
Local self-reducibility consistency for `prefixSelfRedSpec V w₁ w₂` is equivalent to exact
agreement with `prefixLang V w₁ w₂`. -/
theorem prefixSelfRedConsistent_iff_eq_prefixLang (V : PolyProg) (w₁ w₂ : PolyBound) (n : Nat)
    (f : BinVec ((prefixSelfRedSpec V w₁ w₂).inLen.eval n) → Bool) :
    (prefixSelfRedSpec V w₁ w₂).Consistent n f ↔
      ∀ x : BinVec ((prefixSelfRedSpec V w₁ w₂).inLen.eval n),
        f x = prefixLang V w₁ w₂ (List.ofFn x) :=
  (prefixSelfRedSpec V w₁ w₂).consistent_iff_eq_lang n f

/-! ## Section 3: Fixed-Width Circuit Encoding and Universal `PolyProg` Evaluator

We encode any well-formed fan-in-2 `Circuit N` of size `≤ S` into a fixed-width bitstring of
length `circuitCodeLen N S = S * (3 + 2 * (N + S)) + (N + S)`, provide a total decoder
`decodeCircuit N S` yielding a well-formed `Circuit N` for every bitstring, and build an exact
polynomial-time `PolyProg` evaluator for single circuits (`evalCircuitProg`). -/

/-- One-hot length-`len` Boolean vector with `true` solely at position `k`. -/
def oneHotVec (k len : Nat) : Word :=
  (List.range len).map fun i => decide (i = k)

/-- `oneHotVec k len` always has length `len`. -/
@[simp] theorem oneHotVec_length (k len : Nat) : (oneHotVec k len).length = len := by
  simp [oneHotVec]

/-- Bit-width of a single encoded gate in a size-`S` circuit over `N` inputs. -/
def gateCodeLen (N S : Nat) : Nat := 3 + 2 * (N + S)

/-- Total bit-width of an encoded size-`S` circuit over `N` inputs. -/
def circuitCodeLen (N S : Nat) : Nat := S * gateCodeLen N S + (N + S)

/-- `PolyExpr` for `gateCodeLen N S`. -/
def gateCodeLenExpr (NE SE : PolyExpr) : PolyExpr :=
  .add (.const 3) (.mul (.const 2) (.add NE SE))

/-- `PolyExpr` for `circuitCodeLen N S`. -/
def circuitCodeLenExpr (NE SE : PolyExpr) : PolyExpr :=
  .add (.mul SE (gateCodeLenExpr NE SE)) (.add NE SE)

/-- `circuitCodeLenExpr` evaluates to `circuitCodeLen`. -/
@[simp] theorem circuitCodeLenExpr_eval (NE SE : PolyExpr) (n : Nat) :
    (circuitCodeLenExpr NE SE).eval n = circuitCodeLen (NE.eval n) (SE.eval n) := by
  simp [circuitCodeLenExpr, gateCodeLenExpr, circuitCodeLen, gateCodeLen, PolyExpr.eval]

/-- Encodes a single `Gate N` into `gateCodeLen N S` bits. -/
def encodeGate (N S : Nat) : Gate N → Word
  | .const false => [false, false, false] ++ natToBits (N + S) 0 ++ natToBits (N + S) 0
  | .const true => [false, false, true] ++ natToBits (N + S) 0 ++ natToBits (N + S) 0
  | .input i => [false, true, false] ++ natToBits (N + S) i.1 ++ natToBits (N + S) 0
  | .not a => [false, true, true] ++ natToBits (N + S) a ++ natToBits (N + S) 0
  | .and a b => [true, false, false] ++ natToBits (N + S) a ++ natToBits (N + S) b
  | .or a b => [true, false, true] ++ natToBits (N + S) a ++ natToBits (N + S) b

/-- `encodeGate N S g` has exact length `gateCodeLen N S`. -/
@[simp] theorem encodeGate_length (N S : Nat) (g : Gate N) :
    (encodeGate N S g).length = gateCodeLen N S := by
  cases g with
  | const b => cases b <;> simp [encodeGate, gateCodeLen] <;> omega
  | input _ | not _ | and _ _ | or _ _ => simp [encodeGate, gateCodeLen]; omega

/-- Encodes a `Circuit N` of size `≤ S` into a `BinVec (circuitCodeLen N S)`. -/
def encodeCircuit (N S : Nat) (c : Circuit N) : BinVec (circuitCodeLen N S) :=
  let padded := (c.gates ++ List.replicate (S - c.gates.length) (Gate.const false)).take S
  let outIdx := match c.outputs with | [] => S | o :: _ => o
  wordToBinVec (circuitCodeLen N S) (padded.flatMap (encodeGate N S) ++ natToBits (N + S) outIdx)

/-- Evaluates one encoded gate `gcode` given input `x` and current wire values `wires`. -/
def evalGateCode (N S : Nat) (x wires gcode : Word) : Bool :=
  let t0 := gcode.getD 0 false
  let t1 := gcode.getD 1 false
  let t2 := gcode.getD 2 false
  let a := bitsToNat (slicePad gcode 3 (N + S))
  let b := bitsToNat (slicePad gcode (3 + (N + S)) (N + S))
  let va := wires.getD a false
  let vb := wires.getD b false
  let vin := x.getD a false
  if t0 then
    if t1 then false else if t2 then (va || vb) else (va && vb)
  else
    if t1 then (if t2 then !va else vin) else t2

/-- Pure specification of sequential gate evaluation on a fixed-width circuit word `z`. -/
def evalCircuitWires (N S : Nat) (x z : Word) : Nat → Word
  | 0 => List.replicate S false
  | k + 1 =>
    let wires := evalCircuitWires N S x z k
    let gVal := evalGateCode N S x wires (slicePad z (k * gateCodeLen N S) (gateCodeLen N S))
    binOpPad (· || ·) wires (if gVal then oneHotVec k S else List.replicate S false)

/-- `evalCircuitWires N S x z k` always has length `S`. -/
@[simp] theorem evalCircuitWires_length (N S : Nat) (x z : Word) :
    ∀ k, (evalCircuitWires N S x z k).length = S
  | 0 => by simp [evalCircuitWires]
  | k + 1 => by simp [evalCircuitWires, binOpPad, evalCircuitWires_length N S x z k]

/-- Unwritten wire slots `j ≥ k` remain `false` in `evalCircuitWires N S x z k`. -/
theorem evalCircuitWires_getD_ge (N S : Nat) (x z : Word) :
    ∀ k j, k ≤ j → (evalCircuitWires N S x z k).getD j false = false
  | 0, j, _ => by
    by_cases hj : j < S
    · rw [evalCircuitWires, kw98c_getD_lt _ _ (by simp [hj])]; simp
    · rw [evalCircuitWires, kw98c_getD_ge _ _ (by simp; omega)]
  | k + 1, j, hkj => by
    by_cases hj : j < S
    · simp only [evalCircuitWires]
      rw [kw98c_getD_lt _ _ (by simp [binOpPad, evalCircuitWires_length, hj]), binOpPad_getElem,
        evalCircuitWires_getD_ge N S x z k j (by omega), Bool.false_or]
      cases evalGateCode N S x (evalCircuitWires N S x z k)
          (slicePad z (k * gateCodeLen N S) (gateCodeLen N S))
      · rw [kw98c_getD_lt _ _ (by simp [hj])]; simp
      · rw [kw98c_getD_lt _ _ (by simp [hj])]; simp [oneHotVec, show j ≠ k by omega]
    · rw [kw98c_getD_ge _ _ (by simp [evalCircuitWires_length]; omega)]

/-- Wire slot `j < k` is preserved once written in `evalCircuitWires N S x z`. -/
theorem evalCircuitWires_getD_lt (N S : Nat) (x z : Word) (k j : Nat) (hjk : j < k) :
    (evalCircuitWires N S x z (k + 1)).getD j false = (evalCircuitWires N S x z k).getD j false := by
  by_cases hj : j < S
  · simp only [evalCircuitWires]
    rw [kw98c_getD_lt _ _ (by simp [binOpPad, evalCircuitWires_length, hj]), binOpPad_getElem]
    cases evalGateCode N S x (evalCircuitWires N S x z k)
        (slicePad z (k * gateCodeLen N S) (gateCodeLen N S))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [kw98c_getD_lt (List.replicate S false) false (by simp [hj])]
      simp only [List.getElem_replicate, Bool.or_false]
    · simp only [↓reduceIte]
      rw [kw98c_getD_lt (oneHotVec k S) false (by simp [hj])]
      simp only [oneHotVec, List.getElem_map, List.getElem_range, show j ≠ k by omega,
        decide_false, Bool.or_false]
  · rw [kw98c_getD_ge _ _ (by simp [evalCircuitWires_length]; omega),
      kw98c_getD_ge _ _ (by simp [evalCircuitWires_length]; omega)]

/-- Wire slot `k < S` receives the exact gate output at step `k + 1`. -/
theorem evalCircuitWires_getD_eq (N S : Nat) (x z : Word) {k : Nat} (hk : k < S) :
    (evalCircuitWires N S x z (k + 1)).getD k false =
      evalGateCode N S x (evalCircuitWires N S x z k)
        (slicePad z (k * gateCodeLen N S) (gateCodeLen N S)) := by
  simp only [evalCircuitWires]
  rw [kw98c_getD_lt _ _ (by simp [binOpPad, evalCircuitWires_length, hk]), binOpPad_getElem,
    evalCircuitWires_getD_ge N S x z k k le_rfl, Bool.false_or]
  cases evalGateCode N S x (evalCircuitWires N S x z k)
      (slicePad z (k * gateCodeLen N S) (gateCodeLen N S))
  · rw [kw98c_getD_lt _ _ (by simp [hk])]; simp
  · rw [kw98c_getD_lt _ _ (by simp [hk])]; simp [oneHotVec]

/-- Total Boolean evaluation of a circuit code word `z` on input word `x`. -/
def evalCircuitWord (N S : Nat) (z x : Word) : Bool :=
  let wires := evalCircuitWires N S x z S
  let outIdx := bitsToNat (slicePad z (S * gateCodeLen N S) (N + S))
  wires.getD outIdx false

/-- Total Boolean function `BinVec N → Bool` denoted by any bitstring `z : BinVec (circuitCodeLen N S)`. -/
def decodeCircuitEval (N S : Nat) (z : BinVec (circuitCodeLen N S)) (x : BinVec N) : Bool :=
  evalCircuitWord N S (List.ofFn z) (List.ofFn x)

/-- Decodes gate `k` from a `gateCodeLen N S`-bit slice into a bounded `Gate N`. -/
def decodeGate (N S k : Nat) (gcode : Word) : Gate N :=
  let t0 := gcode.getD 0 false
  let t1 := gcode.getD 1 false
  let t2 := gcode.getD 2 false
  let a := bitsToNat (slicePad gcode 3 (N + S))
  let b := bitsToNat (slicePad gcode (3 + (N + S)) (N + S))
  if t0 then
    if t1 then .const false
    else if t2 then
      if a < k ∧ b < k then .or a b
      else if a < k then .or a a
      else if b < k then .or b b
      else .const false
    else
      if a < k ∧ b < k then .and a b else .const false
  else
    if t1 then
      if t2 then (if a < k then .not a else .const true)
      else (if h : a < N then .input ⟨a, h⟩ else .const false)
    else .const t2

/-- Every decoded gate at index `k` is bounded by `k`. -/
theorem decodeGate_bounded (N S k : Nat) (gcode : Word) :
    (decodeGate N S k gcode).Bounded k := by
  simp only [decodeGate]
  split_ifs <;> simp [Gate.Bounded] <;> omega

/-- Decodes any bitstring `z : BinVec (circuitCodeLen N S)` into a well-formed `Circuit N` of size
`S + 1`. -/
def decodeCircuit (N S : Nat) (z : BinVec (circuitCodeLen N S)) : Circuit N :=
  let zw := List.ofFn z
  let gs := (List.range S).map fun k =>
    decodeGate N S k (slicePad zw (k * gateCodeLen N S) (gateCodeLen N S))
  let outIdx := bitsToNat (slicePad zw (S * gateCodeLen N S) (N + S))
  ⟨gs ++ [.const false], [if outIdx < S then outIdx else S]⟩

/-- Every decoded circuit is well-formed and has size `S + 1`. -/
theorem decodeCircuit_wf (N S : Nat) (z : BinVec (circuitCodeLen N S)) :
    (decodeCircuit N S z).WellFormed ∧ (decodeCircuit N S z).size = S + 1 := by
  let zw := List.ofFn z
  let gFun := fun k => decodeGate N S k (slicePad zw (k * gateCodeLen N S) (gateCodeLen N S))
  have hPrefixWf : ∀ m, GatesWellFormed 0 ((List.range m).map gFun) := by
    intro m
    induction m with
    | zero => simp [GatesWellFormed]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      exact gatesWellFormed_snoc ih (by simp [decodeGate_bounded, gFun])
  have hWf : GatesWellFormed 0 ((List.range S).map gFun ++ [.const false]) :=
    gatesWellFormed_snoc (hPrefixWf S) (by simp [Gate.Bounded])
  refine ⟨⟨hWf, fun o ho => ?_⟩, by simp [decodeCircuit, Circuit.size]⟩
  simp only [decodeCircuit, List.mem_singleton] at ho
  subst ho
  simp only [decodeCircuit, List.length_append, List.length_map, List.length_range,
    List.length_singleton]
  split_ifs <;> omega

/-- `decodeCircuit N S z` evaluates identically to `decodeCircuitEval N S z` on every input `x`. -/
theorem decodeCircuit_eval (N S : Nat) (z : BinVec (circuitCodeLen N S)) (x : BinVec N) :
    (decodeCircuit N S z).eval x = decodeCircuitEval N S z x := by
  let zw := List.ofFn z
  let gFun := fun k => decodeGate N S k (slicePad zw (k * gateCodeLen N S) (gateCodeLen N S))
  have hPrefix : ∀ k ≤ S, ∀ j < k,
      (evalGatesAux x [] ((List.range k).map gFun)).getD j false =
        (evalCircuitWires N S (List.ofFn x) zw k).getD j false := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hkS j hj
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hLenK : ((List.range k).map gFun).length = k := by simp
      by_cases hjk : j < k
      · rw [evalGatesAux_append_getD_lt x _ _ (by rw [hLenK]; exact hjk),
          evalCircuitWires_getD_lt N S (List.ofFn x) zw k j hjk]
        exact ih (by omega) j hjk
      · have hjeq : j = k := by omega
        subst j
        have hLast := evalGatesAux_snoc_last x ((List.range k).map gFun) (gFun k)
        rw [hLenK] at hLast
        rw [hLast, evalCircuitWires_getD_eq N S (List.ofFn x) zw (by omega)]
        set prevE := evalGatesAux x [] ((List.range k).map gFun)
        set prevW := evalCircuitWires N S (List.ofFn x) zw k
        have hAgree : ∀ i < k, prevE.getD i false = prevW.getD i false :=
          fun i hi => ih (by omega) i hi
        have hGe0 : ∀ i, k ≤ i → prevW.getD i false = false :=
          fun i hi => evalCircuitWires_getD_ge N S (List.ofFn x) zw k i hi
        set gc := slicePad zw (k * gateCodeLen N S) (gateCodeLen N S)
        set a := bitsToNat (slicePad gc 3 (N + S))
        set b := bitsToNat (slicePad gc (3 + (N + S)) (N + S))
        change Gate.eval x prevE (decodeGate N S k gc) = evalGateCode N S (List.ofFn x) prevW gc
        simp only [decodeGate, evalGateCode]
        change Gate.eval x prevE
            (if gc.getD 0 false then
              if gc.getD 1 false then .const false
              else if gc.getD 2 false then
                if a < k ∧ b < k then .or a b
                else if a < k then .or a a
                else if b < k then .or b b
                else .const false
              else
                if a < k ∧ b < k then .and a b else .const false
            else
              if gc.getD 1 false then
                if gc.getD 2 false then (if a < k then .not a else .const true)
                else (if h : a < N then .input ⟨a, h⟩ else .const false)
              else .const (gc.getD 2 false)) =
          if gc.getD 0 false then
            if gc.getD 1 false then false
            else if gc.getD 2 false then (prevW.getD a false || prevW.getD b false)
            else (prevW.getD a false && prevW.getD b false)
          else
            if gc.getD 1 false then
              if gc.getD 2 false then !prevW.getD a false else (List.ofFn x).getD a false
            else gc.getD 2 false
        cases h0 : gc.getD 0 false <;> cases h1 : gc.getD 1 false <;> cases h2 : gc.getD 2 false
        · rfl
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases haN : a < N
          · simp only [haN, ↓reduceDIte, Gate.eval]
            rw [kw98c_getD_lt (List.ofFn x) false (by simp [haN]), List.getElem_ofFn]
          · simp only [haN, ↓reduceDIte, Gate.eval]
            rw [kw98c_getD_ge (List.ofFn x) false (by simp; omega)]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hak : a < k
          · rw [ite_eq_left_iff.mpr (fun h => absurd hak h)]
            simp only [Gate.eval, hAgree a hak]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hak)]
            simp only [Gate.eval]; rw [hGe0 a (by omega)]; rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hab : a < k ∧ b < k
          · rw [ite_eq_left_iff.mpr (fun h => absurd hab h)]
            simp only [Gate.eval, hAgree a hab.1, hAgree b hab.2]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
            simp only [Gate.eval]
            by_cases hak : a < k
            · have hbk : k ≤ b := by omega
              rw [hGe0 b hbk, Bool.and_false]
            · rw [hGe0 a (by omega), Bool.false_and]
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hab : a < k ∧ b < k
          · rw [ite_eq_left_iff.mpr (fun h => absurd hab h)]
            simp only [Gate.eval, hAgree a hab.1, hAgree b hab.2]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
            by_cases hak : a < k
            · have hbk : k ≤ b := by omega
              rw [ite_eq_left_iff.mpr (fun h => absurd hak h)]
              simp only [Gate.eval]
              rw [hAgree a hak, hGe0 b hbk, Bool.or_false, Bool.or_self]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hak)]
              by_cases hbk : b < k
              · rw [ite_eq_left_iff.mpr (fun h => absurd hbk h)]
                simp only [Gate.eval]
                rw [hAgree b hbk, hGe0 a (by omega), Bool.false_or, Bool.or_self]
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hbk)]
                simp only [Gate.eval]
                rw [hGe0 a (by omega), hGe0 b (by omega)]; rfl
        · rfl
        · rfl
  simp only [decodeCircuit, decodeCircuitEval, evalCircuitWord, Circuit.eval, Circuit.evalVec,
    Circuit.evalWires, List.map_cons, List.map_nil, List.headD_cons]
  set outIdx := bitsToNat (slicePad zw (S * gateCodeLen N S) (N + S))
  by_cases ho : outIdx < S
  · simp only [ho, ↓reduceIte]
    rw [evalGatesAux_append_getD_lt x ((List.range S).map gFun) [.const false] (by simp [ho])]
    exact hPrefix S le_rfl outIdx ho
  · simp only [ho, ↓reduceIte]
    have hLast := evalGatesAux_snoc_last x ((List.range S).map gFun) (.const false)
    simp only [List.length_map, List.length_range, Gate.eval] at hLast
    rw [hLast, kw98c_getD_ge _ _ (by simp [evalCircuitWires_length]; omega)]

/-- **Encoding Correctness (`encodeCircuit_eval`):**
Every well-formed `Circuit N` of size `≤ S` encodes to a bitstring in `BinVec (circuitCodeLen N S)`
whose decoded evaluation agrees identically with `c.eval`. -/
theorem encodeCircuit_eval (N S : Nat) (c : Circuit N) (hwf : c.WellFormed) (hsz : c.size ≤ S)
    (x : BinVec N) :
    decodeCircuitEval N S (encodeCircuit N S c) x = c.eval x := by
  let padded := (c.gates ++ List.replicate (S - c.gates.length) (Gate.const false)).take S
  let outIdx := match c.outputs with | [] => S | o :: _ => o
  let raw := padded.flatMap (encodeGate N S) ++ natToBits (N + S) outIdx
  have hPadLen : padded.length = S := by
    simp only [padded, List.length_take, List.length_append, List.length_replicate]
    have : c.gates.length ≤ S := hsz; omega
  have hFlatLen : (padded.flatMap (encodeGate N S)).length = S * gateCodeLen N S := by
    rw [List.length_flatMap]
    have hEq : padded.map (fun g => (encodeGate N S g).length) =
        List.replicate S (gateCodeLen N S) := by
      apply List.ext_getElem
      · simp [hPadLen]
      · intro i _ _; simp
    rw [hEq, List.sum_replicate]; simp
  have hRawLen : raw.length = circuitCodeLen N S := by
    simp only [raw, List.length_append, hFlatLen, natToBits_length, circuitCodeLen]
  have hOfFn : List.ofFn (encodeCircuit N S c) = raw :=
    list_ofFn_wordToBinVec_eq hRawLen
  have hSliceGate : ∀ k (hk : k < S),
      slicePad raw (k * gateCodeLen N S) (gateCodeLen N S) =
        encodeGate N S (padded[k]'(by rw [hPadLen]; exact hk)) := by
    intro k hk
    have h1 := slicePad_flatMap_fixed (gateCodeLen N S) (encodeGate N S) (encodeGate_length N S)
      padded k (by rw [hPadLen]; exact hk)
    have hEqSp : slicePad raw (k * gateCodeLen N S) (gateCodeLen N S) =
        slicePad (padded.flatMap (encodeGate N S)) (k * gateCodeLen N S) (gateCodeLen N S) := by
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < gateCodeLen N S := by simpa using hi
      have hlt : k * gateCodeLen N S + i < (padded.flatMap (encodeGate N S)).length := by
        rw [hFlatLen]
        have h1 : (k + 1) * gateCodeLen N S ≤ S * gateCodeLen N S :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (k + 1) * gateCodeLen N S = k * gateCodeLen N S + gateCodeLen N S := by ring
        omega
      simp only [slicePad, List.getElem_map, List.getElem_range, raw]
      rw [kw98c_getD_lt _ _ (by rw [List.length_append]; omega), List.getElem_append_left hlt,
        kw98c_getD_lt _ _ hlt]
    rw [hEqSp, h1]
  have hWires : ∀ k ≤ c.gates.length, ∀ j < k,
      (evalCircuitWires N S (List.ofFn x) raw k).getD j false =
        (evalGatesAux x [] (c.gates.take k)).getD j false := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      have hGLe : c.gates.length ≤ S := hsz
      have hkS : k < S := by omega
      have hTake : c.gates.take (k + 1) = c.gates.take k ++ [c.gates[k]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      rw [hTake]
      have hLenTk : (c.gates.take k).length = k := by simp; omega
      by_cases hjk : j < k
      · rw [evalCircuitWires_getD_lt N S (List.ofFn x) raw k j hjk,
          evalGatesAux_append_getD_lt x _ _ (by rw [hLenTk]; exact hjk)]
        exact ih (by omega) j hjk
      · have hjeq : j = k := by omega
        subst j
        have hLast := evalGatesAux_snoc_last x (c.gates.take k) (c.gates[k]'(by omega))
        rw [hLenTk] at hLast
        rw [hLast, evalCircuitWires_getD_eq N S (List.ofFn x) raw hkS, hSliceGate k hkS]
        have hPadAt : padded[k]'(by rw [hPadLen]; exact hkS) = c.gates[k]'(by omega) := by
          simp only [padded, List.getElem_take]
          rw [List.getElem_append_left (by omega)]
        rw [hPadAt]
        have hBnd : (c.gates[k]'(by omega)).Bounded k := by
          have hGen : ∀ (gs : List (Gate N)) (off idx : Nat) (hidx : idx < gs.length),
              GatesWellFormed off gs → (gs[idx]'hidx).Bounded (off + idx) := by
            intro gs
            induction gs with
            | nil => intro _ _ h; simp at h
            | cons g gs' ihg =>
              intro off idx hidx ⟨hg, hgs⟩
              cases idx with
              | zero => simpa using hg
              | succ idx' =>
                simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
                  ihg (off + 1) idx' (by simpa using hidx) hgs
          simpa using hGen c.gates 0 k (by omega) hwf.1
        have hAgree : ∀ i < k,
            (evalCircuitWires N S (List.ofFn x) raw k).getD i false =
              (evalGatesAux x [] (c.gates.take k)).getD i false :=
          fun i hi => ih (by omega) i hi
        have hNatLt : ∀ m, m < N + S → bitsToNat (natToBits (N + S) m) = m :=
          fun m hm => bitsToNat_natToBits (lt_trans hm Nat.lt_two_pow_self)
        have hSpA : ∀ b0 b1 b2 u v,
            slicePad ([b0, b1, b2] ++ natToBits (N + S) u ++ natToBits (N + S) v) 3 (N + S) =
              natToBits (N + S) u := by
          intro b0 b1 b2 u v
          rw [List.append_assoc]
          have h1 : ([b0, b1, b2] : Word).length = 3 := rfl
          have h2 : (natToBits (N + S) u).length = N + S := natToBits_length ..
          apply List.ext_getElem; · simp
          intro i hi _; have hi' : i < N + S := by simpa using hi
          simp only [slicePad, List.getElem_map, List.getElem_range]
          rw [kw98c_getD_lt _ _ (by simp [h2]; omega),
            List.getElem_append_right (by simp [h1]),
            List.getElem_append_left (by simp [h2, hi'])]
          simp
        have hSpB : ∀ b0 b1 b2 u v,
            slicePad ([b0, b1, b2] ++ natToBits (N + S) u ++ natToBits (N + S) v) (3 + (N + S)) (N + S) =
              natToBits (N + S) v := by
          intro b0 b1 b2 u v
          have h := slicePad_append_right ([b0, b1, b2] ++ natToBits (N + S) u) (natToBits (N + S) v)
          have hL1 : ([b0, b1, b2] ++ natToBits (N + S) u).length = 3 + (N + S) := by simp; omega
          rw [hL1, natToBits_length] at h
          exact h
        cases hg : c.gates[k]'(by omega) with
        | const b => cases b <;> simp [encodeGate, evalGateCode, Gate.eval]
        | input i =>
          simp only [encodeGate, evalGateCode, Gate.eval, hSpA, hNatLt i.1 (by omega)]
          simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem?_eq_getElem (by simp [i.2]), Option.getD_some, List.getElem_ofFn]
        | not a =>
          rw [hg] at hBnd
          simp only [Gate.Bounded] at hBnd
          simp only [encodeGate, evalGateCode, Gate.eval, hSpA, hNatLt a (by omega)]
          rw [hAgree a hBnd]
          simp [List.getD_eq_getElem?_getD]
        | and a b =>
          rw [hg] at hBnd
          simp only [Gate.Bounded] at hBnd
          simp only [encodeGate, evalGateCode, Gate.eval, hSpA, hSpB, hNatLt a (by omega),
            hNatLt b (by omega)]
          rw [hAgree a hBnd.1, hAgree b hBnd.2]
          simp [List.getD_eq_getElem?_getD]
        | or a b =>
          rw [hg] at hBnd
          simp only [Gate.Bounded] at hBnd
          simp only [encodeGate, evalGateCode, Gate.eval, hSpA, hSpB, hNatLt a (by omega),
            hNatLt b (by omega)]
          rw [hAgree a hBnd.1, hAgree b hBnd.2]
          simp [List.getD_eq_getElem?_getD]
  have hPreserve : ∀ d k j, j < k →
      (evalCircuitWires N S (List.ofFn x) raw (k + d)).getD j false =
        (evalCircuitWires N S (List.ofFn x) raw k).getD j false := by
    intro d
    induction d with
    | zero => intro _ _ _; rfl
    | succ d ih =>
      intro k j hjk
      rw [show k + (d + 1) = (k + d) + 1 by omega,
        evalCircuitWires_getD_lt N S (List.ofFn x) raw (k + d) j (by omega), ih k j hjk]
  have hOutBits : slicePad raw (S * gateCodeLen N S) (N + S) = natToBits (N + S) outIdx := by
    have h := slicePad_append_right (padded.flatMap (encodeGate N S)) (natToBits (N + S) outIdx)
    simpa [raw, hFlatLen] using h
  simp only [decodeCircuitEval, evalCircuitWord, hOfFn, hOutBits, Circuit.eval, Circuit.evalVec,
    Circuit.evalWires]
  cases ho : c.outputs with
  | nil =>
    have hOutEq : outIdx = S := by simp [outIdx, ho]
    rw [hOutEq, bitsToNat_natToBits (lt_of_le_of_lt (Nat.le_add_left S N) Nat.lt_two_pow_self)]
    rw [kw98c_getD_ge _ _ (by simp [evalCircuitWires_length])]
    rfl
  | cons o os =>
    have hOutEq : outIdx = o := by simp [outIdx, ho]
    have hoLt : o < c.gates.length := hwf.2 o (by simp [ho])
    have hGL : c.gates.length ≤ S := hsz
    have hoS : o < S := lt_of_lt_of_le hoLt hGL
    rw [hOutEq, bitsToNat_natToBits (lt_trans hoS (lt_of_le_of_lt (Nat.le_add_left S N) Nat.lt_two_pow_self))]
    have hP := hPreserve (S - c.gates.length) c.gates.length o hoLt
    rw [show c.gates.length + (S - c.gates.length) = S by omega] at hP
    rw [hP, hWires c.gates.length le_rfl o hoLt, List.take_length]
    simp

/-- `PolyProg` evaluating an encoded circuit `z` (length `circuitCodeLen NE SE`) on input `x`
(length `NE`), given input `z ++ x`. -/
def evalCircuitProg (NE SE : PolyExpr) : PolyProg :=
  let wIdx := PolyExpr.add NE SE
  let gLen := gateCodeLenExpr NE SE
  let streamLen := PolyExpr.mul SE gLen
  let codeLen := circuitCodeLenExpr NE SE
  let initP : PolyProg :=
    .concat (.comp (.constBits []) (.slice (.const 0) SE))
      (.concat (.comp (.constBits [true]) (.slice (.const 0) SE))
        (.slice (.const 0) streamLen))
  -- Inside step: `z (codeLen) ++ x (NE) ++ wires (SE) ++ ptr (SE) ++ stream (streamLen)`.
  let offX := codeLen
  let offW := PolyExpr.add codeLen NE
  let offPtr := PolyExpr.add offW SE
  let offStr := PolyExpr.add offPtr SE
  let xE := PolyProg.slice offX NE
  let wE := PolyProg.slice offW SE
  let ptrE := PolyProg.slice offPtr SE
  let strE := PolyProg.slice offStr streamLen
  let t0 := PolyProg.slice offStr (.const 1)
  let t1 := PolyProg.slice (.add offStr (.const 1)) (.const 1)
  let t2 := PolyProg.slice (.add offStr (.const 2)) (.const 1)
  let aIdx := PolyProg.slice (.add offStr (.const 3)) wIdx
  let bIdx := PolyProg.slice (.add (.add offStr (.const 3)) wIdx) wIdx
  let va := PolyProg.dynLookup wE aIdx
  let vb := PolyProg.dynLookup wE bIdx
  let vin := PolyProg.dynLookup xE aIdx
  let gVal := PolyProg.mux t0
    (.mux t1 (.constBits [false]) (.mux t2 (PolyProg.bitOr va vb) (.bitAnd va vb)))
    (.mux t1 (.mux t2 (.bitNot va) vin) t2)
  let zeroS := PolyProg.comp (.constBits []) (.slice (.const 0) SE)
  let nextW := PolyProg.bitOr wE (.mux gVal ptrE zeroS)
  let nextPtr := PolyProg.comp (.concat (.constBits [false]) ptrE) (.slice (.const 0) SE)
  let nextStr := PolyProg.comp strE (.slice gLen streamLen)
  let stepP : PolyProg := .concat nextW (.concat nextPtr nextStr)
  let finalW := PolyProg.comp (.forRange SE (.const 0) initP stepP) (.slice (.const 0) SE)
  let outIdx := PolyProg.slice streamLen wIdx
  .dynLookup finalW outIdx

/-- `evalCircuitProg NE SE` evaluates identically to `[evalCircuitWord N S z x]` on `z ++ x`. -/
theorem evalCircuitProg_eval (NE SE : PolyExpr) (n : Nat) (z x : Word)
    (hz : z.length = circuitCodeLen (NE.eval n) (SE.eval n)) (hx : x.length = NE.eval n) :
    (evalCircuitProg NE SE).eval n (z ++ x) = [evalCircuitWord (NE.eval n) (SE.eval n) z x] := by
  set N := NE.eval n
  set S := SE.eval n
  set gLen := gateCodeLen N S
  set sLen := S * gLen
  set cLen := circuitCodeLen N S
  set zStr := slicePad z 0 sLen
  let stAt (k : Nat) : Word :=
    evalCircuitWires N S x z k ++ oneHotVec k S ++ slicePad zStr (k * gLen) sLen
  have hStLen : ∀ k, (stAt k).length = S + S + sLen := by
    intro k; simp [stAt, evalCircuitWires_length, oneHotVec_length]; omega
  let wIdx := PolyExpr.add NE SE
  let gLenE := gateCodeLenExpr NE SE
  let streamLenE := PolyExpr.mul SE gLenE
  let codeLenE := circuitCodeLenExpr NE SE
  let offW := PolyExpr.add codeLenE NE
  let offPtr := PolyExpr.add offW SE
  let offStr := PolyExpr.add offPtr SE
  let xE := PolyProg.slice codeLenE NE
  let wE := PolyProg.slice offW SE
  let ptrE := PolyProg.slice offPtr SE
  let strE := PolyProg.slice offStr streamLenE
  let t0 := PolyProg.slice offStr (.const 1)
  let t1 := PolyProg.slice (.add offStr (.const 1)) (.const 1)
  let t2 := PolyProg.slice (.add offStr (.const 2)) (.const 1)
  let aIdx := PolyProg.slice (.add offStr (.const 3)) wIdx
  let bIdx := PolyProg.slice (.add (.add offStr (.const 3)) wIdx) wIdx
  let va := PolyProg.dynLookup wE aIdx
  let vb := PolyProg.dynLookup wE bIdx
  let vin := PolyProg.dynLookup xE aIdx
  let gValP := PolyProg.mux t0
    (.mux t1 (.constBits [false]) (.mux t2 (PolyProg.bitOr va vb) (.bitAnd va vb)))
    (.mux t1 (.mux t2 (.bitNot va) vin) t2)
  let zeroS := PolyProg.comp (.constBits []) (.slice (.const 0) SE)
  let stepP : PolyProg :=
    .concat (PolyProg.bitOr wE (.mux gValP ptrE zeroS))
      (.concat (.comp (.concat (.constBits [false]) ptrE) (.slice (.const 0) SE))
        (.comp strE (.slice gLenE streamLenE)))
  have hStep : ∀ k < S, slicePad (stepP.eval n ((z ++ x) ++ stAt k)) 0 (S + S + sLen) = stAt (k + 1) := by
    intro k hk
    set buf := (z ++ x) ++ stAt k
    have hWlen : (evalCircuitWires N S x z k).length = S := evalCircuitWires_length ..
    have hPlen : (oneHotVec k S).length = S := oneHotVec_length ..
    have hBlen : buf.length = cLen + N + S + S + sLen := by
      simp [buf, hz, hx, hStLen]; omega
    have hSx : slicePad buf cLen N = x := by
      apply List.ext_getElem; · simp [hx]
      intro i hi _; have hi' : i < N := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98c_getD_lt _ _ (by simp [hz, hx]; omega),
        List.getElem_append_left (by simp [hz, hx]; omega),
        List.getElem_append_right (by omega)]
      simp [hz]
    have hSw : slicePad buf (cLen + N) S = evalCircuitWires N S x z k := by
      apply List.ext_getElem; · simp [hWlen]
      intro i hi _; have hi' : i < S := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98c_getD_lt _ _ (by simp [hz, hx, hStLen]; omega),
        List.getElem_append_right (by simp [hz, hx])]
      have hsub : cLen + N + i - (z ++ x).length = i := by simp [hz, hx]
      simp only [hsub, stAt, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
    have hSp : slicePad buf (cLen + N + S) S = oneHotVec k S := by
      apply List.ext_getElem; · simp [hPlen]
      intro i hi _; have hi' : i < S := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98c_getD_lt _ _ (by simp [hz, hx, hStLen]; omega),
        List.getElem_append_right (by simp [hz, hx]; omega)]
      have hsub : cLen + N + S + i - (z ++ x).length = S + i := by simp [hz, hx]; omega
      simp only [hsub, stAt, List.append_assoc]
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hWlen, hPlen]; omega)]
      simp [hWlen]
    have hSs : slicePad buf (cLen + N + S + S) sLen = slicePad zStr (k * gLen) sLen := by
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < sLen := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range, buf]
      rw [kw98c_getD_lt _ _ (by simp [hz, hx, hStLen]; omega),
        List.getElem_append_right (by simp [hz, hx]; omega)]
      have hsub : cLen + N + S + S + i - (z ++ x).length = S + S + i := by simp [hz, hx]; omega
      simp only [hsub, stAt]
      rw [List.getElem_append_right (by simp [hWlen, hPlen])]
      simp [hWlen, hPlen, slicePad]
    have hSubStr : ∀ off len, off + len ≤ gLen →
        slicePad buf (cLen + N + S + S + off) len =
          slicePad (slicePad z (k * gLen) gLen) off len := by
      intro off len hol
      have hgLe : gLen ≤ sLen := by
        calc gLen = 1 * gLen := (Nat.one_mul _).symm
          _ ≤ S * gLen := Nat.mul_le_mul_right _ (by omega)
      have hEndLe : k * gLen + gLen ≤ sLen := by
        have h1 : (k + 1) * gLen ≤ S * gLen := Nat.mul_le_mul_right _ (by omega)
        have h2 : (k + 1) * gLen = k * gLen + gLen := by ring
        omega
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < len := by simpa using hi
      have hAt := congrArg (fun l => l.getD (off + i) false) hSs
      rw [kw98c_getD_lt _ _ (by simp; omega), kw98c_getD_lt _ _ (by simp; omega)] at hAt
      simp only [slicePad, List.getElem_map, List.getElem_range] at hAt ⊢
      rw [kw98c_getD_lt (List.map (fun j => z.getD (k * gLen + j) false) (List.range gLen)) false
        (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [show cLen + N + S + S + off + i = cLen + N + S + S + (off + i) by omega, hAt]
      rw [show zStr = slicePad z 0 sLen from rfl,
        kw98c_getD_lt (slicePad z 0 sLen) false (by simp; omega)]
      simp only [slicePad, List.getElem_map, List.getElem_range, Nat.zero_add]
    have hGval : gValP.eval n buf =
        [evalGateCode N S x (evalCircuitWires N S x z k) (slicePad z (k * gLen) gLen)] := by
      set gc := slicePad z (k * gLen) gLen
      have ht0 : t0.eval n buf = [gc.getD 0 false] := by
        have h := hSubStr 0 1 (by simp [gLen, gateCodeLen]; omega)
        simpa [t0, offStr, offPtr, offW, codeLenE, PolyProg.eval, PolyExpr.eval, gc, slicePad] using h
      have ht1 : t1.eval n buf = [gc.getD 1 false] := by
        have h := hSubStr 1 1 (by simp [gLen, gateCodeLen]; omega)
        simpa [t1, offStr, offPtr, offW, codeLenE, PolyProg.eval, PolyExpr.eval, gc, slicePad] using h
      have ht2 : t2.eval n buf = [gc.getD 2 false] := by
        have h := hSubStr 2 1 (by simp [gLen, gateCodeLen])
        simpa [t2, offStr, offPtr, offW, codeLenE, PolyProg.eval, PolyExpr.eval, gc, slicePad] using h
      have haI : aIdx.eval n buf = slicePad gc 3 (N + S) := by
        have h := hSubStr 3 (N + S) (by simp [gLen, gateCodeLen]; omega)
        simpa [aIdx, offStr, offPtr, offW, codeLenE, wIdx, PolyProg.eval, PolyExpr.eval, gc] using h
      have hbI : bIdx.eval n buf = slicePad gc (3 + (N + S)) (N + S) := by
        have h := hSubStr (3 + (N + S)) (N + S) (by simp [gLen, gateCodeLen]; omega)
        simpa [bIdx, offStr, offPtr, offW, codeLenE, wIdx, PolyProg.eval, PolyExpr.eval, gc,
          Nat.add_assoc] using h
      have hVa : va.eval n buf =
          [(evalCircuitWires N S x z k).getD (bitsToNat (slicePad gc 3 (N + S))) false] := by
        simp only [va, PolyProg.eval, haI]
        have h1 : wE.eval n buf = evalCircuitWires N S x z k := by
          simpa [wE, offW, codeLenE, PolyProg.eval, PolyExpr.eval] using hSw
        rw [h1]
      have hVb : vb.eval n buf =
          [(evalCircuitWires N S x z k).getD (bitsToNat (slicePad gc (3 + (N + S)) (N + S))) false] := by
        simp only [vb, PolyProg.eval, hbI]
        have h1 : wE.eval n buf = evalCircuitWires N S x z k := by
          simpa [wE, offW, codeLenE, PolyProg.eval, PolyExpr.eval] using hSw
        rw [h1]
      have hVin : vin.eval n buf = [x.getD (bitsToNat (slicePad gc 3 (N + S))) false] := by
        simp only [vin, PolyProg.eval, haI]
        have h1 : xE.eval n buf = x := by
          simpa [xE, codeLenE, PolyProg.eval, PolyExpr.eval] using hSx
        rw [h1]
      simp only [gValP, evalGateCode, PolyProg.eval, PolyProg.bitOr, ht0, ht1, ht2, hVa, hVb, hVin,
        List.headD_cons]
      cases gc.getD 0 false <;> cases gc.getD 1 false <;> cases gc.getD 2 false <;>
        cases (evalCircuitWires N S x z k).getD (bitsToNat (slicePad gc 3 (N + S))) false <;>
        cases (evalCircuitWires N S x z k).getD (bitsToNat (slicePad gc (3 + (N + S)) (N + S))) false <;>
        cases x.getD (bitsToNat (slicePad gc 3 (N + S))) false <;>
        rfl
    have hNextPtr : slicePad (false :: oneHotVec k S) 0 S = oneHotVec (k + 1) S := by
      apply List.ext_getElem; · simp [oneHotVec_length]
      intro i hi _; have hi' : i < S := by simpa using hi
      simp only [slicePad, oneHotVec, List.getElem_map, List.getElem_range, Nat.zero_add]
      cases i with
      | zero => simp
      | succ i =>
        rw [kw98c_getD_lt _ _ (by simp; omega)]
        simp
    have hNextStr : slicePad (slicePad zStr (k * gLen) sLen) gLen sLen =
        slicePad zStr ((k + 1) * gLen) sLen := by
      apply List.ext_getElem; · simp
      intro i hi _; have hi' : i < sLen := by simpa using hi
      simp only [slicePad, List.getElem_map, List.getElem_range]
      by_cases h1 : gLen + i < sLen
      · rw [kw98c_getD_lt _ _ (by simp [h1])]
        simp only [List.getElem_map, List.getElem_range]
        congr 1; ring
      · rw [kw98c_getD_ge _ _ (by simp; omega), kw98c_getD_ge _ _ (by
          simp only [zStr, slicePad_length]
          have : gLen ≤ (k + 1) * gLen := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          omega)]
    have hZeroS : slicePad [] 0 S = List.replicate S false := by
      apply List.ext_getElem; · simp
      intro i _ _; simp [slicePad]
    have hNextW : (PolyProg.bitOr wE (.mux gValP ptrE zeroS)).eval n buf =
        evalCircuitWires N S x z (k + 1) := by
      have h1 : wE.eval n buf = evalCircuitWires N S x z k := by
        simpa [wE, offW, codeLenE, PolyProg.eval, PolyExpr.eval] using hSw
      have h2 : ptrE.eval n buf = oneHotVec k S := by
        simpa [ptrE, offPtr, offW, codeLenE, PolyProg.eval, PolyExpr.eval] using hSp
      have h3 : zeroS.eval n buf = List.replicate S false := by
        simpa [zeroS, PolyProg.eval, PolyExpr.eval] using hZeroS
      simp only [PolyProg.eval, PolyProg.bitOr, h1, h2, h3, hGval, List.headD_cons, evalCircuitWires]
      have hSpZ : slicePad (List.replicate S false) 0 (oneHotVec k S).length = List.replicate S false := by
        have h := kw98c_slicePad_self (List.replicate S false)
        simpa [oneHotVec_length] using h
      rw [hSpZ]
      set rhs := if evalGateCode N S x (evalCircuitWires N S x z k) (slicePad z (k * gLen) gLen)
        then oneHotVec k S else List.replicate S false
      have hrL : rhs.length = S := by
        by_cases hg : evalGateCode N S x (evalCircuitWires N S x z k) (slicePad z (k * gLen) gLen) <;>
          simp [rhs, hg, oneHotVec_length]
      apply List.ext_getElem
      · simp [binOpPad, evalCircuitWires_length]
      · intro i hi _
        have hi' : i < S := by simp [binOpPad, evalCircuitWires_length] at hi; omega
        rw [List.getElem_map, binOpPad_getElem, binOpPad_getElem,
          kw98c_getD_lt _ false (by simp [evalCircuitWires_length, hi']),
          kw98c_getD_lt _ false (by simp [hrL, hi']),
          List.getElem_map, List.getElem_map,
          ← kw98c_getD_lt (evalCircuitWires N S x z k) false (by simp [evalCircuitWires_length, hi']),
          ← kw98c_getD_lt rhs false (by omega)]
        cases (evalCircuitWires N S x z k).getD i false <;> cases rhs.getD i false <;> rfl
    have hEval : stepP.eval n buf = stAt (k + 1) := by
      have hP : ptrE.eval n buf = oneHotVec k S := by
        simpa [ptrE, offPtr, offW, codeLenE, PolyProg.eval, PolyExpr.eval] using hSp
      have hS : strE.eval n buf = slicePad zStr (k * gLen) sLen := by
        simpa [strE, offStr, offPtr, offW, codeLenE, streamLenE, gLenE, gateCodeLenExpr,
          PolyProg.eval, PolyExpr.eval, gLen, sLen, gateCodeLen] using hSs
      simp only [stepP, PolyProg.eval, hNextW, hP, hS, PolyExpr.eval, gLenE, streamLenE,
        gateCodeLenExpr]
      rw [show 3 + 2 * (N + S) = gLen from rfl, show S * gLen = sLen from rfl,
        List.cons_append, List.nil_append, hNextPtr, hNextStr]
      simp [stAt, List.append_assoc]
    rw [hEval, ← hStLen (k + 1), kw98c_slicePad_self]
  have hLoop : ∀ rem k, k + rem ≤ S →
      forRangeAux (stepP.eval n) (z ++ x) 0 (S + S + sLen) rem k (stAt k) = stAt (k + rem) := by
    intro rem
    induction rem with
    | zero => intro k _; rfl
    | succ rem ih =>
      intro k hkr
      simp only [forRangeAux, natToBits, List.append_nil]
      rw [hStep k (by omega), ih (k + 1) (by omega)]
      congr 1; omega
  have hInit : slicePad [] 0 S ++ (slicePad [true] 0 S ++ slicePad (z ++ x) 0 sLen) = stAt 0 := by
    have hZ : slicePad [] 0 S = List.replicate S false := by
      apply List.ext_getElem; · simp
      intro i _ _; simp [slicePad]
    have hO : slicePad [true] 0 S = oneHotVec 0 S := by
      apply List.ext_getElem; · simp [oneHotVec_length]
      intro i hi _; have hi' : i < S := by simpa using hi
      simp only [slicePad, oneHotVec, List.getElem_map, List.getElem_range, Nat.zero_add]
      cases i <;> simp
    have hS0 : slicePad (z ++ x) 0 sLen = slicePad zStr 0 sLen := by
      have hsLe : sLen ≤ z.length := by rw [hz]; simp [cLen, circuitCodeLen, sLen, gLen]
      have hSelf : slicePad zStr 0 sLen = zStr := by
        have h := kw98c_slicePad_self zStr
        simpa [zStr] using h
      rw [hSelf]
      apply List.ext_getElem; · simp [zStr]
      intro i hi _; have hi' : i < sLen := by simpa using hi
      simp only [slicePad, zStr, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left (by omega),
        kw98c_getD_lt _ _ (by omega)]
    simp only [stAt, evalCircuitWires, Nat.zero_mul, List.append_assoc, hZ, hO, hS0]
  have hOutIdx : slicePad (z ++ x) sLen (N + S) = slicePad z sLen (N + S) := by
    apply List.ext_getElem; · simp
    intro i hi _; have hi' : i < N + S := by simpa using hi
    simp only [slicePad, List.getElem_map, List.getElem_range]
    have hlt : sLen + i < z.length := by rw [hz]; simp [cLen, circuitCodeLen, sLen, gLen]; omega
    rw [kw98c_getD_lt _ _ (by simp; omega), List.getElem_append_left hlt, kw98c_getD_lt _ _ hlt]
  have hWfinal : slicePad (stAt S) 0 S = evalCircuitWires N S x z S := by
    have h := slicePad_append_left (evalCircuitWires N S x z S)
      (oneHotVec S S ++ slicePad zStr (S * gLen) sLen)
    simpa [stAt, List.append_assoc, evalCircuitWires_length] using h
  simp only [evalCircuitProg, evalCircuitWord, PolyProg.eval, PolyExpr.eval, gateCodeLenExpr,
    circuitCodeLenExpr]
  change [(slicePad (forRangeAux (stepP.eval n) (z ++ x) 0
      (slicePad [] 0 S ++ (slicePad [true] 0 S ++ slicePad (z ++ x) 0 sLen)).length S 0
      (slicePad [] 0 S ++ (slicePad [true] 0 S ++ slicePad (z ++ x) 0 sLen))) 0 S).getD
    (bitsToNat (slicePad (z ++ x) sLen (N + S))) false] = _
  rw [hInit, hStLen 0, hLoop S 0 (by omega), Nat.zero_add, hWfinal, hOutIdx]

end PNP.KW98
