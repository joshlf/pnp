/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BST93LogspaceOracleAndLLCollapseCore

/-!
# Exponential-Time Completeness Separations (BST 1993)

This module proves the two flagship `EXP` completeness separations from Harry Buhrman, Edith
Spaan, and Leen Torenvliet, *"The Relative Power of Logspace and Polynomial Time Reductions"*,
*Computational Complexity* **3**(3):231–244 (1993), `doi:10.1007/bf01271369` (companion conference
paper: *"Bounded reductions"*, *STACS '91*, LNCS 480, pp. 410–421, `doi:10.1007/bfb0020816`):

1. **Compositional Fuel Combinators & Universal Linear-Exponential Language (Sections 1–2):**
   A reusable `ComputesWithin` combinator API for `BSTProg`, asymptotic growth lemmas, the
   universal linear-exponential language `univE`, its membership `univE ∈ InEXP`, and its
   `≤_m^L`-completeness for `InEXP` via an explicit query-free logspace register transducer.
2. **Adaptive Polynomial-Time vs. Ladner–Lynch Logspace Completeness in `EXP` (Section 3):**
   Using a quasipolynomial path-hiding construction (`secretPath`, `B_tree`, `A_diag`), constructs
   an explicit language `B_tree ∈ InEXP` that is `≤_T^p`-complete for `InEXP` yet fails to be
   `≤_{tt}^p`-complete—and therefore, by `bst93_ll_logspace_turing_subset_poly_tt`, fails to be
   `≤_T^{LL-L}`-, `≤_{tt}^L`-, or `≤_m^L`-complete for `InEXP`
   (`bst93_exp_poly_turing_complete_not_ll_logspace_complete`).
3. **Ruzzo–Simon–Tompa vs. Logspace Many-One Completeness in `EXP` (Section 4):**
   Proves `≤_T^{RST-L} ⊆ ≤_T^{LL-L}` via explicit modulus-preserving simulation (`rstToLLMachine`),
   shows that `RedTuringRSTL L univE → InP L` because `O(log n)`-length queries collapse linear
   exponentials to polynomials, establishes `∃ D, InEXP D ∧ ¬ InP D` by direct diagonalization,
   and concludes that `univE` is `≤_m^L`-complete for `InEXP` yet not `≤_T^{RST-L}`-complete
   (`bst93_rst_logspace_strict_lt_manyOne_logspace`).
-/

set_option autoImplicit false

namespace PNP.BST93

open PNP.OracleCircuit (Word unary)
open PNP.OracleComplexityClasses (pairWord unpairWord pairWord_length unpairWord_pairWord
  unpairWord_sound pairWord_injective)
open PNP.ConstructiveKarpLipton (emptyOracle)

/-! ## Section 1: Compositional `BSTProg` Fuel Combinators and Asymptotic Growth Lemmas -/

/-- `ComputesWithin O P x y B` holds iff `P` halts on input `x` under oracle `O` within fuel `B`
and outputs word `y`. -/
def ComputesWithin (O : Word → Bool) (P : BSTProg) (x y : Word) (B : Nat) : Prop :=
  ∃ u : Nat, evalProg O P B x = some (y, u)

/-- Fuel monotonicity for `ComputesWithin`. -/
theorem ComputesWithin.mono {O : Word → Bool} {P : BSTProg} {x y : Word} {B₁ B₂ : Nat}
    (h : ComputesWithin O P x y B₁) (hle : B₁ ≤ B₂) : ComputesWithin O P x y B₂ :=
  let ⟨u, hu⟩ := h; ⟨u, evalProg_mono hu hle⟩

/-- Constant-word combinator rule. -/
theorem ComputesWithin.const (O : Word → Bool) (w x : Word) {B : Nat} (hB : w.length + 1 ≤ B) :
    ComputesWithin O (.const w) x w B := by
  cases B with
  | zero => omega
  | succ f => exact ⟨w.length + 1, by simp only [evalProg_succ, hB, ↓reduceIte]⟩

/-- Oracle-query combinator rule. -/
theorem ComputesWithin.query (O : Word → Bool) (x : Word) {B : Nat} (hB : 1 ≤ B) :
    ComputesWithin O .query x (boolToWord (O x)) B := by
  cases B with
  | zero => omega
  | succ f => exact ⟨1, by simp only [evalProg_succ]⟩

/-- Unary-primitive combinator rule. -/
theorem ComputesWithin.unOp (O : Word → Bool) (op : UnPrim) (x : Word) {B : Nat}
    (hB : (evalUnPrim op x).length + 1 ≤ B) :
    ComputesWithin O (.unOp op) x (evalUnPrim op x) B := by
  cases B with
  | zero => omega
  | succ f =>
    exact ⟨(evalUnPrim op x).length + 1, by simp only [evalProg_succ, hB, ↓reduceIte]⟩

/-- Binary-primitive combinator rule. -/
theorem ComputesWithin.binOp {O : Word → Bool} {op : BinPrim} {P₁ P₂ : BSTProg}
    {x y₁ y₂ : Word} {B₁ B₂ B : Nat}
    (h₁ : ComputesWithin O P₁ x y₁ B₁) (h₂ : ComputesWithin O P₂ x y₂ B₂)
    (hB : B₁ + B₂ + (evalBinPrim op y₁ y₂).length + 2 ≤ B) :
    ComputesWithin O (.binOp op P₁ P₂) x (evalBinPrim op y₁ y₂) B := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  have hle₁ := evalProg_used_le hu₁
  have hle₂ := evalProg_used_le hu₂
  cases B with
  | zero => omega
  | succ f =>
    have h1' := evalProg_mono hu₁ (show B₁ ≤ f by omega)
    have h2' := evalProg_mono hu₂ (show B₂ ≤ f - u₁ by omega)
    refine ⟨u₁ + u₂ + (evalBinPrim op y₁ y₂).length + 1, ?_⟩
    simp only [evalProg_succ, h1', show u₁ ≤ f by omega, ↓reduceIte, h2',
      show u₁ + u₂ + (evalBinPrim op y₁ y₂).length + 1 ≤ f + 1 by omega]

/-- Sequential-composition combinator rule. -/
theorem ComputesWithin.comp {O : Word → Bool} {P₁ P₂ : BSTProg} {x y₁ y₂ : Word}
    {B₁ B₂ B : Nat}
    (h₁ : ComputesWithin O P₁ x y₁ B₁) (h₂ : ComputesWithin O P₂ y₁ y₂ B₂)
    (hB : B₁ + B₂ + 1 ≤ B) :
    ComputesWithin O (.comp P₂ P₁) x y₂ B := by
  obtain ⟨u₁, hu₁⟩ := h₁
  obtain ⟨u₂, hu₂⟩ := h₂
  have hle₁ := evalProg_used_le hu₁
  cases B with
  | zero => omega
  | succ f =>
    have h1' := evalProg_mono hu₁ (show B₁ ≤ f by omega)
    have h2' := evalProg_mono hu₂ (show B₂ ≤ f - u₁ by omega)
    exact ⟨u₁ + u₂ + 1, by simp only [evalProg_succ, h1', show u₁ ≤ f by omega, ↓reduceIte, h2']⟩

/-- Conditional-branch combinator rule. -/
theorem ComputesWithin.cond {O : Word → Bool} {Pt P₁ P₂ : BSTProg} {x yt y : Word}
    {Bt B₁ B : Nat}
    (ht : ComputesWithin O Pt x yt Bt)
    (hb : ComputesWithin O (if wordToBool yt then P₁ else P₂) x y B₁)
    (hB : Bt + B₁ + 1 ≤ B) :
    ComputesWithin O (.cond Pt P₁ P₂) x y B := by
  obtain ⟨ut, hut⟩ := ht
  obtain ⟨u₁, hu₁⟩ := hb
  have hlet := evalProg_used_le hut
  cases B with
  | zero => omega
  | succ f =>
    have ht' := evalProg_mono hut (show Bt ≤ f by omega)
    have hb' := evalProg_mono hu₁ (show B₁ ≤ f - ut by omega)
    exact ⟨ut + u₁ + 1, by simp only [evalProg_succ, ht', show ut ≤ f by omega, ↓reduceIte, hb']⟩

/-- Bounded-loop combinator rule for `BSTProg.foldRange`. -/
theorem ComputesWithin.foldRange {O : Word → Bool} {Pc Pi Ps : BSTProg} {x yc y0 : Word}
    {Bc B0 Bstep Lacc B : Nat} (acc : Nat → Word)
    (hc : ComputesWithin O Pc x yc Bc)
    (hi : ComputesWithin O Pi x y0 B0)
    (hacc0 : acc 0 = y0)
    (hstep : ∀ i < bitsToNat yc,
      ComputesWithin O Ps (pairWord (pairWord x (natBits i)) (acc i)) (acc (i + 1)) Bstep ∧
      (acc (i + 1)).length ≤ Lacc)
    (hB : Bc + B0 + bitsToNat yc * (Bstep + Lacc + 1) + 2 ≤ B) :
    ComputesWithin O (.foldRange Pc Pi Ps) x (acc (bitsToNat yc)) B := by
  obtain ⟨uc, huc⟩ := hc
  obtain ⟨u0, hu0⟩ := hi
  have hlec := evalProg_used_le huc
  have hle0 := evalProg_used_le hu0
  cases B with
  | zero => omega
  | succ f =>
    have hc' := evalProg_mono huc (show Bc ≤ f by omega)
    have hi' := evalProg_mono hu0 (show B0 ≤ f - uc by omega)
    have hloop : ∀ k idx rem (hrem : rem ≤ f),
        idx + k = bitsToNat yc →
        k * (Bstep + Lacc + 1) ≤ rem →
        ∃ uL, evalFoldAux x Ps f (fun f' _ Q inp => evalProg O Q f' inp) k idx (acc idx) rem hrem =
          some (acc (idx + k), uL) := by
      intro k
      induction k with
      | zero => intro idx rem _ _ _; exact ⟨0, rfl⟩
      | succ k ih =>
        intro idx rem hrem hsum hge
        have hidx_lt : idx < bitsToNat yc := by omega
        obtain ⟨⟨us, hus⟩, hlen⟩ := hstep idx hidx_lt
        have hus_le := evalProg_used_le hus
        have hstep_le : Bstep + Lacc + 1 ≤ rem :=
          le_trans (by rw [Nat.one_mul]) (le_trans (Nat.mul_le_mul_right _ (Nat.succ_pos k)) hge)
        have hus' := evalProg_mono hus (show Bstep ≤ rem by omega)
        have hcost_le : us + (acc (idx + 1)).length + 1 ≤ rem := by omega
        have hrem2 : k * (Bstep + Lacc + 1) ≤ rem - (us + (acc (idx + 1)).length + 1) := by
          rw [Nat.succ_mul] at hge; omega
        obtain ⟨uR, huR⟩ := ih (idx + 1) (rem - (us + (acc (idx + 1)).length + 1)) (by omega)
          (by omega) hrem2
        refine ⟨(us + (acc (idx + 1)).length + 1) + uR, ?_⟩
        simp only [evalFoldAux, hus', hcost_le, ↓reduceDIte, huR]
        have hidx_eq : idx + 1 + k = idx + (k + 1) := by omega
        rw [hidx_eq]
    have hrem0 : bitsToNat yc * (Bstep + Lacc + 1) ≤ f - (uc + u0) := by omega
    obtain ⟨uL, huL⟩ := hloop (bitsToNat yc) 0 (f - (uc + u0)) (by omega) (by omega) hrem0
    rw [Nat.zero_add] at huL
    refine ⟨uc + u0 + uL + 1, ?_⟩
    simp only [evalProg_succ, hc', show uc ≤ f by omega, ↓reduceIte, hi',
      show uc + u0 ≤ f by omega, ← hacc0, huL]

/-- List-mapping combinator rule for `BSTProg.mapWordList`. -/
theorem ComputesWithin.mapWordList {O : Word → Bool} {Pm : BSTProg} {ctx raw : Word}
    {ansF : Word → Word} {Bq B : Nat}
    (hm : ∀ q ∈ decodeWordList raw, ComputesWithin O Pm (pairWord ctx q) (ansF q) Bq)
    (hB : (decodeWordList raw).length * (Bq + 1) + 2 ≤ B) :
    ComputesWithin O (.mapWordList Pm) (pairWord ctx raw)
      ((decodeWordList raw).map (fun q => wordToBool (ansF q))) B := by
  cases B with
  | zero => omega
  | succ f =>
    have haux : ∀ (qs : List Word) (rem : Nat) (hrem : rem ≤ f),
        (∀ q ∈ qs, ComputesWithin O Pm (pairWord ctx q) (ansF q) Bq) →
        qs.length * (Bq + 1) ≤ rem →
        ∃ uL, evalMapAux ctx Pm f (fun f' _ Q inp => evalProg O Q f' inp) qs rem hrem =
          some (qs.map (fun q => wordToBool (ansF q)), uL) := by
      intro qs
      induction qs with
      | nil => intro _ _ _ _; exact ⟨0, rfl⟩
      | cons q qs ih =>
        intro rem hrem hmq hge
        obtain ⟨u1, hu1⟩ := hmq q (List.mem_cons_self ..)
        have hu1_le := evalProg_used_le hu1
        have hstep_le : Bq + 1 ≤ rem := by
          simp only [List.length_cons, Nat.succ_mul] at hge; omega
        have hu1' := evalProg_mono hu1 (show Bq ≤ rem by omega)
        have hrem2 : qs.length * (Bq + 1) ≤ rem - (u1 + 1) := by
          simp only [List.length_cons, Nat.succ_mul] at hge; omega
        obtain ⟨uR, huR⟩ := ih (rem - (u1 + 1)) (by omega)
          (fun w hw => hmq w (List.mem_cons_of_mem _ hw)) hrem2
        refine ⟨(u1 + 1) + uR, ?_⟩
        simp only [evalMapAux, hu1', show u1 + 1 ≤ rem by omega, ↓reduceDIte, huR, List.map_cons]
    obtain ⟨uL, huL⟩ := haux (decodeWordList raw) f (le_refl f) hm (by omega)
    exact ⟨uL + 1, by simp only [evalProg_succ, unpairWord_pairWord, huL]⟩

/-- Universal pure-simulation combinator rule for `BSTProg.evalUnivPure`. -/
theorem ComputesWithin.evalUnivPure (O : Word → Bool) (codeW budW inp : Word) {B : Nat}
    (hB : bitsToNat budW + 1 ≤ B) :
    ComputesWithin O .evalUnivPure (pairWord codeW (pairWord budW inp))
      (((evalProg emptyOracle (decodeProg (bitsToNat codeW)) (bitsToNat budW) inp).map
        Prod.fst).getD []) B := by
  cases B with
  | zero => omega
  | succ f =>
    refine ⟨bitsToNat budW + 1, ?_⟩
    simp only [evalProg_succ, unpairWord_pairWord, show bitsToNat budW ≤ f by omega, ↓reduceIte]
    cases evalProg emptyOracle (decodeProg (bitsToNat codeW)) (bitsToNat budW) inp <;> rfl

/-- RST oracle-simulation combinator rule for `BSTProg.runRSTWith`. -/
theorem ComputesWithin.runRSTWith {O O_sim : Word → Bool} {M : RSTOracleMachine} {Po : BSTProg}
    {x : Word} {ans : Bool} {Bq B : Nat}
    (hM : runRST O_sim M x = some ans)
    (hPo : ∀ q : Word, q.length ≤ rstQueryBound M.qC M.qB x.length →
      ComputesWithin O Po q (boolToWord (O_sim q)) Bq)
    (hB : cfgCount M.base x.length + 1 + cfgCount M.base x.length * (Bq + 1) + 2 ≤ B) :
    ComputesWithin O (.runRSTWith M Po) x (boolToWord ans) B := by
  cases B with
  | zero => omega
  | succ f =>
    have hmacro : rstEvalMacro O_sim M x = ans := rstEvalMacro_eq_of_runRST O_sim M x hM
    have haux : ∀ k c rem (hrem : rem ≤ f),
        k * (Bq + 1) ≤ rem →
        ∃ uL, evalRSTLoopAux M x Po f (fun f' _ Q inp => evalProg O Q f' inp) k c rem hrem =
          some (boolToWord (rstEvalMacroAux O_sim M x k c), uL) := by
      intro k
      induction k with
      | zero => intro _ _ _ _; exact ⟨0, rfl⟩
      | succ k ih =>
        intro c rem hrem hge
        simp only [evalRSTLoopAux, rstEvalMacroAux]
        cases ht : traceFromRST M x c with
        | halt b => exact ⟨0, rfl⟩
        | loop => exact ⟨0, rfl⟩
        | query q cY cN =>
          have hqlen := (traceFromRST_query_len_le M x c ht).2
          obtain ⟨u1, hu1⟩ := hPo q hqlen
          have hu1_le := evalProg_used_le hu1
          have hmul : k * (Bq + 1) + (Bq + 1) ≤ rem := by rwa [← Nat.succ_mul]
          have hu1' := evalProg_mono hu1 (show Bq ≤ rem by omega)
          obtain ⟨uR, huR⟩ := ih (if O_sim q then cY else cN) (rem - (u1 + 1)) (by omega)
            (by omega)
          refine ⟨(u1 + 1) + uR, ?_⟩
          simp only [hu1', show u1 + 1 ≤ rem by omega, ↓reduceDIte, wordToBool_boolToWord, huR]
    have hbase : cfgCount M.base x.length + 1 ≤ f + 1 := by omega
    obtain ⟨uL, huL⟩ := haux (cfgCount M.base x.length)
      (encodeCfg M.base x.length (initCfg M.base x.length))
      (f + 1 - (cfgCount M.base x.length + 1)) (by omega) (by omega)
    refine ⟨cfgCount M.base x.length + 1 + uL, ?_⟩
    simp only [evalProg_succ, hbase, ↓reduceIte, huL]
    change some (boolToWord (rstEvalMacro O_sim M x), _) = _
    rw [hmacro]

/-- Helper combinator: `wordToBool` of a word via `binOp .getBit P (.const [])`. -/
def progToBool (P : BSTProg) : BSTProg :=
  .binOp .getBit P (.const [])

/-- `progToBool P` evaluates `boolToWord (wordToBool y)` from `y`. -/
theorem ComputesWithin.toBool {O : Word → Bool} {P : BSTProg} {x y : Word} {Bp B : Nat}
    (hP : ComputesWithin O P x y Bp) (hB : Bp + 4 ≤ B) :
    ComputesWithin O (progToBool P) x (boolToWord (wordToBool y)) B := by
  have hget : evalBinPrim .getBit y [] = boolToWord (wordToBool y) := by
    cases y with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  have hlen : (evalBinPrim .getBit y []).length ≤ 1 := by
    rw [hget]; exact boolToWord_length_le _
  have hbin := ComputesWithin.binOp (op := .getBit) (B := B) hP
    (ComputesWithin.const O [] x (B := 1) (by simp)) (by omega)
  simpa [progToBool, hget] using hbin

/-- Helper combinator: Boolean conjunction of two `BSTProg` predicates. -/
def progAnd (P₁ P₂ : BSTProg) : BSTProg :=
  .cond P₁ (progToBool P₂) (.const [])

/-- `progAnd P₁ P₂` computes `boolToWord (wordToBool y₁ && wordToBool y₂)`. -/
theorem ComputesWithin.and {O : Word → Bool} {P₁ P₂ : BSTProg} {x y₁ y₂ : Word} {B₁ B₂ B : Nat}
    (h₁ : ComputesWithin O P₁ x y₁ B₁) (h₂ : ComputesWithin O P₂ x y₂ B₂)
    (hB : B₁ + B₂ + 5 ≤ B) :
    ComputesWithin O (progAnd P₁ P₂) x (boolToWord (wordToBool y₁ && wordToBool y₂)) B := by
  apply ComputesWithin.cond h₁ (B₁ := B₂ + 4) _ (by omega)
  cases hb : wordToBool y₁
  · simpa [boolToWord] using ComputesWithin.const O [] x (B := B₂ + 4) (by simp)
  · simpa using ComputesWithin.toBool h₂ (B := B₂ + 4) (by omega)

/-- Exact-cost constant combinator. -/
theorem ComputesWithin.const' (O : Word → Bool) (w x : Word) :
    ComputesWithin O (.const w) x w (w.length + 1) := ComputesWithin.const O w x (le_refl _)

/-- Exact-cost identity combinator. -/
theorem ComputesWithin.id' (O : Word → Bool) (x : Word) :
    ComputesWithin O (.unOp .id) x x (x.length + 1) := ComputesWithin.unOp O .id x (le_refl _)

/-- Exact-cost first-projection combinator on `pairWord a b`. -/
theorem ComputesWithin.unpairFst' (O : Word → Bool) (a b : Word) :
    ComputesWithin O (.unOp .unpairFst) (pairWord a b) a (a.length + 1) := by
  simpa [evalUnPrim] using ComputesWithin.unOp O .unpairFst (pairWord a b) (B := a.length + 1) (by simp [evalUnPrim])

/-- Exact-cost second-projection combinator on `pairWord a b`. -/
theorem ComputesWithin.unpairSnd' (O : Word → Bool) (a b : Word) :
    ComputesWithin O (.unOp .unpairSnd) (pairWord a b) b (b.length + 1) := by
  simpa [evalUnPrim] using ComputesWithin.unOp O .unpairSnd (pairWord a b) (B := b.length + 1) (by simp [evalUnPrim])

/-- Exact-cost pair-test combinator (`fuel = 2`). -/
theorem ComputesWithin.isPair' (O : Word → Bool) (x : Word) :
    ComputesWithin O (.unOp .isPair) x (boolToWord (unpairWord x).isSome) 2 :=
  ComputesWithin.unOp O .isPair x (by simp only [evalUnPrim]; have := boolToWord_length_le (unpairWord x).isSome; omega)

/-- Exact-cost all-`true` test combinator (`fuel = 2`). -/
theorem ComputesWithin.isAllTrue' (O : Word → Bool) (x : Word) :
    ComputesWithin O (.unOp .isAllTrue) x (boolToWord (x.all (· = true))) 2 :=
  ComputesWithin.unOp O .isAllTrue x (by
    simp only [evalUnPrim]; have := boolToWord_length_le (x.all (· = true)); omega)

/-- Exact-cost Boolean negation combinator (`fuel = 2`). -/
theorem ComputesWithin.notBool' (O : Word → Bool) (x : Word) :
    ComputesWithin O (.unOp .notBool) x (boolToWord (!wordToBool x)) 2 :=
  ComputesWithin.unOp O .notBool x (by simp only [evalUnPrim]; have := boolToWord_length_le (!wordToBool x); omega)

/-- Exact-cost length-in-binary combinator (`fuel = x.length + 1`). -/
theorem ComputesWithin.lenBits' (O : Word → Bool) (x : Word) :
    ComputesWithin O (.unOp .lenBits) x (natBits x.length) (x.length + 1) :=
  ComputesWithin.unOp O .lenBits x (by simp only [evalUnPrim]; have := natBits_length_le x.length; omega)

/-- Exact-cost unary-ones combinator (`fuel = n + 1`). -/
theorem ComputesWithin.onesOfNat' (O : Word → Bool) (n : Nat) :
    ComputesWithin O (.unOp .onesOfNat) (natBits n) (List.replicate n true) (n + 1) := by
  simpa [evalUnPrim] using ComputesWithin.unOp O .onesOfNat (natBits n) (B := n + 1) (by simp [evalUnPrim])

/-- Binary word-equality combinator. -/
theorem ComputesWithin.eqWord' {O : Word → Bool} {P₁ P₂ : BSTProg} {x y₁ y₂ : Word}
    {B₁ B₂ B : Nat} (h₁ : ComputesWithin O P₁ x y₁ B₁) (h₂ : ComputesWithin O P₂ x y₂ B₂)
    (hB : B₁ + B₂ + 3 ≤ B) : ComputesWithin O (.binOp .eqWord P₁ P₂) x (boolToWord (decide (y₁ = y₂))) B :=
  ComputesWithin.binOp (op := .eqWord) h₁ h₂ (by
    simp only [evalBinPrim]; have := boolToWord_length_le (decide (y₁ = y₂)); omega)

/-- Binary prefix-test combinator. -/
theorem ComputesWithin.isPrefix' {O : Word → Bool} {P₁ P₂ : BSTProg} {x y₁ y₂ : Word}
    {B₁ B₂ B : Nat} (h₁ : ComputesWithin O P₁ x y₁ B₁) (h₂ : ComputesWithin O P₂ x y₂ B₂)
    (hB : B₁ + B₂ + 3 ≤ B) : ComputesWithin O (.binOp .isPrefix P₁ P₂) x (boolToWord (decide (y₁ <+: y₂))) B :=
  ComputesWithin.binOp (op := .isPrefix) h₁ h₂ (by
    simp only [evalBinPrim]; have := boolToWord_length_le (decide (y₁ <+: y₂)); omega)

/-- Binary integer-comparison combinator. -/
theorem ComputesWithin.natLt' {O : Word → Bool} {P₁ P₂ : BSTProg} {x : Word} {n₁ n₂ B₁ B₂ B : Nat}
    (h₁ : ComputesWithin O P₁ x (natBits n₁) B₁) (h₂ : ComputesWithin O P₂ x (natBits n₂) B₂)
    (hB : B₁ + B₂ + 3 ≤ B) : ComputesWithin O (.binOp .natLt P₁ P₂) x (boolToWord (decide (n₁ < n₂))) B := by
  simpa [evalBinPrim] using ComputesWithin.binOp (op := .natLt) h₁ h₂ (B := B) (by
    simp only [evalBinPrim, bitsToNat_natBits]; have := boolToWord_length_le (decide (n₁ < n₂)); omega)

/-- Binary prefix-free pairing combinator. -/
theorem ComputesWithin.pair' {O : Word → Bool} {P₁ P₂ : BSTProg} {x y₁ y₂ : Word}
    {B₁ B₂ B : Nat} (h₁ : ComputesWithin O P₁ x y₁ B₁) (h₂ : ComputesWithin O P₂ x y₂ B₂)
    (hB : B₁ + B₂ + 2 * y₁.length + y₂.length + 3 ≤ B) :
    ComputesWithin O (.binOp .pair P₁ P₂) x (pairWord y₁ y₂) B :=
  ComputesWithin.binOp (op := .pair) h₁ h₂ (by simp only [evalBinPrim, pairWord_length]; omega)

private theorem natBits_pow2_len (n : Nat) : (natBits (2 ^ n)).length = n + 1 := by
  rw [natBits_length]; simp [natBitsLen, Nat.log_pow (by omega : 1 < 2)]

/-- Power-of-two combinator `.binOp (.natOp .pow2) P (.const [])`. -/
theorem ComputesWithin.pow2' {O : Word → Bool} {P : BSTProg} {x : Word} {n B₁ B : Nat}
    (h₁ : ComputesWithin O P x (natBits n) B₁) (hB : B₁ + n + 4 ≤ B) :
    ComputesWithin O (.binOp (.natOp .pow2) P (.const [])) x (natBits (2 ^ n)) B := by
  have hl := natBits_pow2_len n
  simpa [evalBinPrim, evalRegOp] using
    ComputesWithin.binOp (op := .natOp .pow2) h₁ (ComputesWithin.const' O [] x) (B := B) (by
      simp only [evalBinPrim, evalRegOp, bitsToNat_natBits, List.length_nil, hl]; omega)

/-- Oracle-independence lift for query-free `BSTProg`s. -/
theorem ComputesWithin.ofPure {P : BSTProg} {x y : Word} {B : Nat}
    (h : ComputesWithin emptyOracle P x y B) (hsq : P.stripQueries = P) (O : Word → Bool) :
    ComputesWithin O P x y B :=
  let ⟨u, hu⟩ := h; ⟨u, by rw [← hsq, evalProg_stripQueries]; exact hu⟩

/-- Elementary growth bound: `n ^ 2 ≤ 2 ^ n` for all `n ≥ 4`. -/
theorem sq_le_two_pow {n : Nat} (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have ihk := ih hk
      have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by
        rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, pow_two]; omega
      have hlin : 2 * k + 1 ≤ k ^ 2 := by
        rw [pow_two]; exact le_trans (by omega) (Nat.mul_le_mul_left k hk)
      rw [hsq, pow_succ 2 k]; omega
    · have : k = 3 := by omega
      subst this; exact Nat.le_refl _

/-- Direct elementary growth lemma: for every `C : Nat`, `C * n ≤ 2 ^ n` for all `n ≥ 2 * C + 4`. -/
theorem linear_le_two_pow (C : Nat) : ∀ n ≥ 2 * C + 4, C * n ≤ 2 ^ n := by
  intro n hn
  have hCn : C * n ≤ n ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right n (by omega)
  exact le_trans hCn (sq_le_two_pow (by omega))

private theorem nat_pow2_double (k : Nat) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
  rw [pow_succ]; omega

private theorem lin_add_le_pow2_shift {A B s : Nat} (n : Nat) (hAB : A + B ≤ 2 ^ s) :
    A * n + B ≤ 2 ^ (n + s) := by
  have hn : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hA : A * n + B ≤ A * 2 ^ n + B * 2 ^ n :=
    Nat.add_le_add (Nat.mul_le_mul_left A hn) (Nat.le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left B h1))
  rw [← Nat.add_mul] at hA
  have hm : (A + B) * 2 ^ n ≤ 2 ^ (n + s) := by
    rw [Nat.add_comm n s, pow_add]; exact Nat.mul_le_mul_right _ hAB
  exact le_trans hA hm

private theorem polyBound_le_mul_pow (c d n : Nat) :
    polyBound c d n ≤ (2 * c + 2) * (n + 1) ^ d := by
  unfold polyBound
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have h2 : c * (n + 1) ^ d + c ≤ (c + c) * (n + 1) ^ d := by
    rw [Nat.add_mul]; exact Nat.add_le_add_left (le_trans (by rw [Nat.mul_one]) (Nat.mul_le_mul_left c h1)) _
  exact le_trans h2 (Nat.mul_le_mul_right _ (by omega))

/-- For every `d : Nat`, `(n + 1) ^ d ≤ 2 ^ n` for all sufficiently large `n`. -/
theorem exists_succ_pow_le_two_pow (d : Nat) : ∃ N : Nat, ∀ n ≥ N, (n + 1) ^ d ≤ 2 ^ n := by
  induction d with
  | zero => exact ⟨0, fun n _ => by simp [Nat.one_le_two_pow]⟩
  | succ d ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨max (4 * N + 32) (4 * d + 32), fun n hn => ?_⟩
    set q := n / 2
    have hqd : (q + 1) ^ d ≤ 2 ^ q := hN q (by omega)
    have hmul1 : (n + 1) ^ d ≤ 2 ^ d * (q + 1) ^ d := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) d
    have h2d : 2 ^ d * (n + 1) ≤ 2 ^ q := by
      have hsq' : (q - d) ^ 2 ≤ 2 ^ (q - d) := sq_le_two_pow (by omega)
      have hlin' : 3 * q ≤ (q - d) ^ 2 := by
        rw [pow_two]; exact le_trans (by omega : 3 * q ≤ 6 * (q - d)) (Nat.mul_le_mul_right _ (by omega))
      have h2q : n + 1 ≤ 2 ^ (q - d) := le_trans (by omega : n + 1 ≤ 3 * q) (le_trans hlin' hsq')
      have hd_le : d ≤ q := by omega
      have hdq : 2 ^ d * 2 ^ (q - d) = 2 ^ q := by rw [← pow_add, Nat.add_sub_cancel' hd_le]
      exact le_trans (Nat.mul_le_mul_left _ h2q) (le_of_eq hdq)
    rw [pow_succ]
    have hstep1 : (n + 1) ^ d * (n + 1) ≤ (q + 1) ^ d * (2 ^ d * (n + 1)) := by
      have h0 := Nat.mul_le_mul_right (n + 1) hmul1
      rwa [Nat.mul_assoc, Nat.mul_left_comm (2 ^ d) ((q + 1) ^ d) (n + 1)] at h0
    have hstep2 := le_trans hstep1 (Nat.mul_le_mul hqd h2d)
    exact le_trans hstep2 (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))

/-- For every polynomial `polyBound c d`, `polyBound c d n ≤ 2 ^ n` for all sufficiently large `n`. -/
theorem exists_polyBound_le_two_pow (c d : Nat) :
    ∃ N : Nat, ∀ n ≥ N, polyBound c d n ≤ 2 ^ n := by
  obtain ⟨N, hN⟩ := exists_succ_pow_le_two_pow (d + 2)
  refine ⟨max N (2 * c + 4), fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 : 2 * c + 2 ≤ (n + 1) * (n + 1) := by
    have ha : 2 * c + 2 ≤ n + 1 := by omega
    exact le_trans ha (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have hle : polyBound c d n ≤ (n + 1) ^ (d + 2) := by
    rw [pow_add, pow_two, Nat.mul_comm ((n + 1) ^ d)]
    exact le_trans (polyBound_le_mul_pow c d n) (Nat.mul_le_mul_right _ h2)
  exact le_trans hle h1

/-- Quadratic-logarithm dominance: for every `C : Nat`, `C * (Nat.log 2 (n + 1) + 1) ^ 2 ≤ n`
for all sufficiently large `n`. -/
theorem exists_quad_log_le_self (C : Nat) :
    ∃ N : Nat, ∀ n ≥ N, C * (Nat.log 2 (n + 1) + 1) ^ 2 ≤ n := by
  obtain ⟨K, hK⟩ := exists_succ_pow_le_two_pow 3
  refine ⟨2 ^ (max K (2 * C + 8)), fun n hn => ?_⟩
  set k := Nat.log 2 (n + 1)
  have hk_ge : max K (2 * C + 8) ≤ k :=
    (Nat.le_log_iff_pow_le (by omega) (Nat.succ_ne_zero n)).mpr (by omega)
  have hpow_le : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hcub : (k + 1) ^ 3 ≤ 2 ^ k := hK k (le_trans (le_max_left _ _) hk_ge)
  have hmul : C * (k + 1) ^ 2 + 1 ≤ (k + 1) ^ 3 := by
    have h1 : C * (k + 1) ^ 2 + 1 ≤ (C + 1) * (k + 1) ^ 2 := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)) _
    have h2 : (C + 1) * (k + 1) ^ 2 ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [← pow_succ'] at h2; exact le_trans h1 h2
  omega

/-- Pigeonhole principle on duplicate-free lists: if `cs.Nodup` and `fs.length < cs.length`, then
some element of `cs` does not belong to `fs`. -/
theorem exists_not_mem_of_nodup_lt {α : Type} [DecidableEq α] {cs fs : List α}
    (hnd : cs.Nodup) (hlt : fs.length < cs.length) : ∃ c ∈ cs, c ∉ fs := by
  by_contra hall
  push Not at hall
  have hsub : cs.toFinset ⊆ fs.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (hall a (List.mem_toFinset.mp ha))
  have hcard1 : cs.toFinset.card = cs.length := List.toFinset_card_of_nodup hnd
  have hcard2 : fs.toFinset.card ≤ fs.length := List.toFinset_card_le fs
  have hcard_le : cs.toFinset.card ≤ fs.toFinset.card := Finset.card_le_card hsub
  omega

/-! ## Section 2: Universal Linear-Exponential Language `univE` and `≤_m^L`-Completeness for `EXP` -/

/-- Universal linear-exponential language `univE`: on a well-formed input
`pairWord codeW (pairWord pad inp)`, evaluates `decodeProg (bitsToNat codeW)` under `emptyOracle`
for `2 ^ pad.length` steps and accepts iff the resulting output word begins with `true`. -/
def univE (w : Word) : Bool :=
  match unpairWord w with
  | none => false
  | some (codeW, rest) =>
    match unpairWord rest with
    | none => false
    | some (pad, inp) =>
      match evalProg emptyOracle (decodeProg (bitsToNat codeW)) (2 ^ pad.length) inp with
      | none => false
      | some (out, _) => wordToBool out

/-- Concrete `BSTProg` deciding `univE` in `2 ^ pad.length + O(|w|)` fuel. -/
def univEProg : BSTProg :=
  let pRest := BSTProg.unOp .unpairSnd
  let pBud := BSTProg.binOp (.natOp .pow2) (.comp (.unOp .lenBits) (.comp (.unOp .unpairFst) pRest))
    (.const [])
  let pArg := BSTProg.binOp .pair (.unOp .unpairFst)
    (.binOp .pair pBud (.comp (.unOp .unpairSnd) pRest))
  .cond (.unOp .isPair)
    (.cond (.comp (.unOp .isPair) pRest) (progToBool (.comp .evalUnivPure pArg)) (.const []))
    (.const [])

/-- Explicit linear-exponential fuel certificate for `univEProg`: on every input `w`,
`univEProg` halts and computes `boolToWord (univE w)` within `2 ^ (w.length / 2) + 40 * w.length + 100`
fuel (and in particular within `2 ^ w.length + 40 * w.length + 100`). -/
theorem univEProg_computes (w : Word) :
    ComputesWithin emptyOracle univEProg w (boolToWord (univE w))
      (2 ^ (w.length / 2) + 40 * w.length + 100) := by
  have hisP : ComputesWithin emptyOracle (.unOp .isPair) w
      (boolToWord (unpairWord w).isSome) 2 :=
    ComputesWithin.unOp emptyOracle .isPair w (by
      have := boolToWord_length_le (unpairWord w).isSome; simp [evalUnPrim]; omega)
  apply ComputesWithin.cond hisP (B₁ := 2 ^ (w.length / 2) + 40 * w.length + 96) _ (by omega)
  cases hu1 : unpairWord w with
  | none =>
    simp only [hu1, Option.isSome_none, univE, boolToWord]
    exact ComputesWithin.const emptyOracle [] w (by simp)
  | some p1 =>
    rcases p1 with ⟨codeW, rest⟩
    have hw1 := unpairWord_sound hu1
    have hrest_le : rest.length ≤ w.length := by rw [hw1, pairWord_length]; omega
    have hcode_le : codeW.length ≤ w.length := by rw [hw1, pairWord_length]; omega
    simp only [hu1, Option.isSome_some, wordToBool_boolToWord, ↓reduceIte, univE]
    have hpRest : ComputesWithin emptyOracle (.unOp .unpairSnd) w rest (w.length + 1) := by
      have hev : evalUnPrim .unpairSnd w = rest := by simp [evalUnPrim, hu1]
      rw [← hev]
      exact ComputesWithin.unOp emptyOracle .unpairSnd w (by rw [hev]; omega)
    have hisP2 : ComputesWithin emptyOracle (.comp (.unOp .isPair) (.unOp .unpairSnd)) w
        (boolToWord (unpairWord rest).isSome) (w.length + 4) :=
      ComputesWithin.comp hpRest
        (ComputesWithin.unOp emptyOracle .isPair rest (B := 2) (by
          have := boolToWord_length_le (unpairWord rest).isSome; simp [evalUnPrim]; omega))
        (by omega)
    apply ComputesWithin.cond hisP2 (B₁ := 2 ^ (w.length / 2) + 39 * w.length + 90) _ (by omega)
    cases hu2 : unpairWord rest with
    | none =>
      simp only [Option.isSome_none, boolToWord]
      exact ComputesWithin.const emptyOracle [] w (by simp)
    | some p2 =>
      rcases p2 with ⟨pad, inp⟩
      have hw2 := unpairWord_sound hu2
      have hpad_half : pad.length ≤ w.length / 2 := by
        rw [hw1, hw2, pairWord_length, pairWord_length]; omega
      have hpad_le : pad.length ≤ w.length := by omega
      have hinp_le : inp.length ≤ w.length := by
        rw [hw1, hw2, pairWord_length, pairWord_length]; omega
      simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte]
      have hpCode : ComputesWithin emptyOracle (.unOp .unpairFst) w codeW (w.length + 1) := by
        have hev : evalUnPrim .unpairFst w = codeW := by simp [evalUnPrim, hu1]
        rw [← hev]; exact ComputesWithin.unOp emptyOracle .unpairFst w (by rw [hev]; omega)
      have hpPad : ComputesWithin emptyOracle (.comp (.unOp .unpairFst) (.unOp .unpairSnd)) w
          pad (2 * w.length + 3) := by
        have h1 : ComputesWithin emptyOracle (.unOp .unpairFst) rest pad (w.length + 1) := by
          have hev : evalUnPrim .unpairFst rest = pad := by simp [evalUnPrim, hu2]
          rw [← hev]; exact ComputesWithin.unOp emptyOracle .unpairFst rest (by rw [hev]; omega)
        exact ComputesWithin.comp hpRest h1 (by omega)
      have hpLen : ComputesWithin emptyOracle
          (.comp (.unOp .lenBits) (.comp (.unOp .unpairFst) (.unOp .unpairSnd))) w
          (natBits pad.length) (3 * w.length + 5) := by
        have h1 : ComputesWithin emptyOracle (.unOp .lenBits) pad (natBits pad.length) (w.length + 1) :=
          ComputesWithin.unOp emptyOracle .lenBits pad (by
            simp only [evalUnPrim]; have := natBits_length_le pad.length; omega)
        exact ComputesWithin.comp hpPad h1 (by omega)
      have hbud_len : (natBits (2 ^ pad.length)).length = pad.length + 1 := by
        rw [natBits_length]; simp [natBitsLen, Nat.log_pow (by omega : 1 < 2)]
      have hpBud : ComputesWithin emptyOracle
          (.binOp (.natOp .pow2)
            (.comp (.unOp .lenBits) (.comp (.unOp .unpairFst) (.unOp .unpairSnd))) (.const []))
          w (natBits (2 ^ pad.length)) (4 * w.length + 10) := by
        have hev : evalBinPrim (.natOp .pow2) (natBits pad.length) [] = natBits (2 ^ pad.length) := by
          simp [evalBinPrim, evalRegOp]
        rw [← hev]
        exact ComputesWithin.binOp hpLen (ComputesWithin.const emptyOracle [] w (B := 1) (by simp))
          (by rw [hev, hbud_len]; omega)
      have hpInp : ComputesWithin emptyOracle (.comp (.unOp .unpairSnd) (.unOp .unpairSnd)) w
          inp (2 * w.length + 3) := by
        have h1 : ComputesWithin emptyOracle (.unOp .unpairSnd) rest inp (w.length + 1) := by
          have hev : evalUnPrim .unpairSnd rest = inp := by simp [evalUnPrim, hu2]
          rw [← hev]; exact ComputesWithin.unOp emptyOracle .unpairSnd rest (by rw [hev]; omega)
        exact ComputesWithin.comp hpRest h1 (by omega)
      have hpPair2 : ComputesWithin emptyOracle
          (.binOp .pair
            (.binOp (.natOp .pow2)
              (.comp (.unOp .lenBits) (.comp (.unOp .unpairFst) (.unOp .unpairSnd))) (.const []))
            (.comp (.unOp .unpairSnd) (.unOp .unpairSnd)))
          w (pairWord (natBits (2 ^ pad.length)) inp) (10 * w.length + 20) := by
        have hlen : (pairWord (natBits (2 ^ pad.length)) inp).length =
            2 * (pad.length + 1) + inp.length + 1 := by rw [pairWord_length, hbud_len]
        exact ComputesWithin.binOp hpBud hpInp (by simp only [evalBinPrim]; omega)
      have hpArg : ComputesWithin emptyOracle
          (.binOp .pair (.unOp .unpairFst)
            (.binOp .pair
              (.binOp (.natOp .pow2)
                (.comp (.unOp .lenBits) (.comp (.unOp .unpairFst) (.unOp .unpairSnd))) (.const []))
              (.comp (.unOp .unpairSnd) (.unOp .unpairSnd))))
          w (pairWord codeW (pairWord (natBits (2 ^ pad.length)) inp)) (18 * w.length + 30) := by
        have hlen : (pairWord codeW (pairWord (natBits (2 ^ pad.length)) inp)).length ≤
            6 * w.length + 5 := by
          rw [pairWord_length, pairWord_length, hbud_len]; omega
        exact ComputesWithin.binOp hpCode hpPair2 (by simp only [evalBinPrim]; omega)
      have hpow_le : 2 ^ pad.length ≤ 2 ^ (w.length / 2) := Nat.pow_le_pow_right (by omega) hpad_half
      have hpUniv := ComputesWithin.comp hpArg
        (ComputesWithin.evalUnivPure emptyOracle codeW (natBits (2 ^ pad.length)) inp
          (B := 2 ^ (w.length / 2) + 1) (by simp only [bitsToNat_natBits]; omega))
        (B := 2 ^ (w.length / 2) + 18 * w.length + 32) (by omega)
      have hpBool := ComputesWithin.toBool hpUniv
        (B := 2 ^ (w.length / 2) + 18 * w.length + 40) (by omega)
      have hres_eq : wordToBool
          (((evalProg emptyOracle (decodeProg (bitsToNat codeW)) (bitsToNat (natBits (2 ^ pad.length)))
            inp).map Prod.fst).getD []) =
          match evalProg emptyOracle (decodeProg (bitsToNat codeW)) (2 ^ pad.length) inp with
          | none => false
          | some (out, _) => wordToBool out := by
        rw [bitsToNat_natBits]
        cases evalProg emptyOracle (decodeProg (bitsToNat codeW)) (2 ^ pad.length) inp <;> rfl
      rw [hres_eq] at hpBool
      exact hpBool.mono (by omega)

/-- `univE` lies in `InEXP`. -/
theorem univE_inEXP : InEXP univE := by
  refine ⟨univEProg, 16, 1, fun w => ?_⟩
  have h1 := univEProg_computes w
  have hle : 2 ^ (w.length / 2) + 40 * w.length + 100 ≤ 2 ^ polyBound 16 1 w.length := by
    have hpb : w.length + 16 ≤ polyBound 16 1 w.length := by
      unfold polyBound; simp only [pow_one]; omega
    have h2 : 2 ^ (w.length / 2) ≤ 2 ^ (w.length + 12) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 40 * w.length + 100 ≤ 2 ^ (w.length + 12) :=
      lin_add_le_pow2_shift w.length (by decide : 40 + 100 ≤ 2 ^ 12)
    have h4 : 2 ^ (w.length + 12) + 2 ^ (w.length + 12) = 2 ^ (w.length + 13) :=
      nat_pow2_double (w.length + 12)
    have h5 : 2 ^ (w.length + 13) ≤ 2 ^ polyBound 16 1 w.length :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact h1.mono hle

/-- Constant prefix header emitted by `univERedMachine P c d`. -/
def univERedHdr (P : BSTProg) : Word :=
  unary (natBits (encodeProg P)).length ++ natBits (encodeProg P)

/-- Explicit query-free logspace register transducer that maps any input `x` to
`pairWord (natBits (encodeProg P)) (pairWord (List.replicate (polyBound c d x.length) true) x)`. -/
def univERedMachine (P : BSTProg) (c d : Nat) : LogMachine :=
  let hdr := univERedHdr P
  let H := hdr.length
  { Q := H + 25
    hQ := by omega
    R := 6
    hR := by omega
    d := max d 1
    b := d + Nat.log 2 (2 * c + 2) + 6
    init := ⟨0, by omega⟩
    step := fun q =>
      let rLen : Fin 6 := 0
      let rOne : Fin 6 := 1
      let rBase : Fin 6 := 2
      let rT : Fin 6 := 3
      let rI : Fin 6 := 4
      let rTmp : Fin 6 := 5
      if hlt : q.val < H then
        .emitConst ((listGet? hdr q.val).getD false) ⟨q.val + 1, by omega⟩
      else
        match q.val - H with
        | 0 => .loadLen rLen ⟨H + 1, by omega⟩
        | 1 => .loadConst rOne 1 ⟨H + 2, by omega⟩
        | 2 => .binOp .add rBase rLen rOne ⟨H + 3, by omega⟩
        | 3 => .loadConst rT 1 ⟨H + 4, by omega⟩
        | 4 => .loadConst rI d ⟨H + 5, by omega⟩
        | 5 => .branchZero rI ⟨H + 8, by omega⟩ ⟨H + 6, by omega⟩
        | 6 => .binOp .mul rT rT rBase ⟨H + 7, by omega⟩
        | 7 => .binOp .sub rI rI rOne ⟨H + 5, by omega⟩
        | 8 => .loadConst rTmp c ⟨H + 9, by omega⟩
        | 9 => .binOp .mul rT rT rTmp ⟨H + 10, by omega⟩
        | 10 => .binOp .add rT rT rTmp ⟨H + 11, by omega⟩
        | 11 => .branchLt rI rT ⟨H + 12, by omega⟩ ⟨H + 14, by omega⟩
        | 12 => .emitConst true ⟨H + 13, by omega⟩
        | 13 => .binOp .add rI rI rOne ⟨H + 11, by omega⟩
        | 14 => .emitConst false ⟨H + 15, by omega⟩
        | 15 => .loadConst rI 0 ⟨H + 16, by omega⟩
        | 16 => .branchLt rI rT ⟨H + 17, by omega⟩ ⟨H + 19, by omega⟩
        | 17 => .emitConst true ⟨H + 18, by omega⟩
        | 18 => .binOp .add rI rI rOne ⟨H + 16, by omega⟩
        | 19 => .loadConst rI 0 ⟨H + 20, by omega⟩
        | 20 => .branchLt rI rLen ⟨H + 21, by omega⟩ ⟨H + 24, by omega⟩
        | 21 => .readInput rTmp rI ⟨H + 22, by omega⟩
        | 22 => .emitBit rTmp ⟨H + 23, by omega⟩
        | 23 => .binOp .add rI rI rOne ⟨H + 20, by omega⟩
        | _ => .halt rI }

private theorem univERedMachine_isQueryFree (P : BSTProg) (c d : Nat) :
    (univERedMachine P c d).IsQueryFree := by
  intro q r n hs
  unfold univERedMachine at hs; dsimp only at hs
  split at hs
  · cases hs
  · split at hs <;> cases hs

private theorem univERedMachine_cap_bounds (c d n : Nat) :
    let B := regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n
    1 < B ∧ n + 1 < B ∧ d < B ∧ c < B ∧
      (∀ k ≤ d, (n + 1) ^ k < B) ∧ polyBound c d n < B := by
  dsimp only
  have hn_lt : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have hc_lt : 2 * c + 2 < 2 ^ (Nat.log 2 (2 * c + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (2 * c + 2)
  have hB_ge_pow : 2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 6) ≤
      regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    unfold regCap; apply Nat.pow_le_pow_right (by omega)
    have := Nat.mul_le_mul_right (Nat.log 2 (n + 1)) (le_max_left d 1); omega
  have hB_ge_lin : 2 ^ (Nat.log 2 (n + 1) + 6) ≤
      regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    unfold regCap; apply Nat.pow_le_pow_right (by omega)
    have : 1 * Nat.log 2 (n + 1) ≤ max d 1 * Nat.log 2 (n + 1) :=
      Nat.mul_le_mul_right _ (le_max_right d 1)
    omega
  have h1 : 1 < regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    have : 2 ^ 1 ≤ 2 ^ (Nat.log 2 (n + 1) + 6) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hn1 : n + 1 < regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    have : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 ^ (Nat.log 2 (n + 1) + 6) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hd : d < regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    have hlt : d < 2 ^ d := Nat.lt_two_pow_self
    have hle : 2 ^ d ≤ regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
      unfold regCap; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : c < regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    have hle : 2 ^ (Nat.log 2 (2 * c + 2) + 1) ≤
        regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
      unfold regCap; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpowk : ∀ k ≤ d, (n + 1) ^ k < regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    intro k hk
    have h1' : (n + 1) ^ k ≤ 2 ^ ((Nat.log 2 (n + 1) + 1) * k) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) k
    have h3' : (Nat.log 2 (n + 1) + 1) * k ≤ d * Nat.log 2 (n + 1) + d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (Nat.log 2 (n + 1)) k]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hk) hk
    have h4' : 2 ^ ((Nat.log 2 (n + 1) + 1) * k) <
        2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 6) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hpb : polyBound c d n < regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n := by
    have hnd : (n + 1) ^ d ≤ 2 ^ (d * Nat.log 2 (n + 1) + d) := by
      rw [← Nat.mul_add_one, Nat.mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) d
    have hprod : (2 * c + 2) * (n + 1) ^ d <
        2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 1) := by
      have hlt := Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pow_pos (Nat.succ_pos n) : 0 < (n + 1) ^ d)
      have hle := Nat.mul_le_mul_left (2 ^ (Nat.log 2 (2 * c + 2) + 1)) hnd
      rw [← pow_add] at hle
      exact lt_of_lt_of_le hlt (by rwa [show Nat.log 2 (2 * c + 2) + 1 + (d * Nat.log 2 (n + 1) + d) =
        d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 1 by omega] at hle)
    have hmono : 2 ^ (d * Nat.log 2 (n + 1) + d + Nat.log 2 (2 * c + 2) + 1) ≤
        regCap (max d 1) (d + Nat.log 2 (2 * c + 2) + 6) n :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hB_ge_pow
    exact lt_of_le_of_lt (polyBound_le_mul_pow c d n) (lt_of_lt_of_le hprod hmono)
  exact ⟨h1, hn1, hd, hc, hpowk, hpb⟩

private abbrev uState (P : BSTProg) (c d : Nat) (k : Nat) (hk : k < (univERedHdr P).length + 25) :
    Fin (univERedMachine P c d).Q := ⟨k, hk⟩

private theorem univERed_step_lt (P : BSTProg) (c d k : Nat) (hk : k < (univERedHdr P).length) :
    (univERedMachine P c d).step (uState P c d k (by omega)) =
      .emitConst ((listGet? (univERedHdr P) k).getD false) (uState P c d (k + 1) (by omega)) := by
  unfold univERedMachine
  dsimp only
  simp only [hk, ↓reduceDIte]; rfl

private theorem univERed_step_not_lt {H j : Nat} : ¬ (H + j < H) :=
  Nat.not_lt.mpr (Nat.le_add_right H j)

private theorem univERed_phase1 (P : BSTProg) (c d : Nat) (x : Word) :
    ReachesLog none emptyOracle (univERedMachine P c d) x
      (initCfg (univERedMachine P c d) x.length, [])
      ((uState P c d (univERedHdr P).length (by omega),
        (initCfg (univERedMachine P c d) x.length).2), univERedHdr P) := by
  have haux : ∀ m, m ≤ (univERedHdr P).length →
      ReachesLog none emptyOracle (univERedMachine P c d) x
        ((uState P c d ((univERedHdr P).length - m) (by omega),
          (initCfg (univERedMachine P c d) x.length).2),
          (univERedHdr P).take ((univERedHdr P).length - m))
        ((uState P c d (univERedHdr P).length (by omega),
          (initCfg (univERedMachine P c d) x.length).2), univERedHdr P) := by
    intro m
    induction m with
    | zero =>
      intro _
      have htake : (univERedHdr P).take (univERedHdr P).length = univERedHdr P := List.take_length
      simpa [htake] using
        (ReachesLog.refl (qCap := none) (O := emptyOracle) (M := univERedMachine P c d) (x := x)
          ((uState P c d (univERedHdr P).length (by omega),
            (initCfg (univERedMachine P c d) x.length).2), univERedHdr P))
    | succ m ih =>
      intro hm
      have hlt : (univERedHdr P).length - (m + 1) < (univERedHdr P).length := by omega
      have hst := univERed_step_lt P c d ((univERedHdr P).length - (m + 1)) hlt
      have hnxt : uState P c d ((univERedHdr P).length - (m + 1) + 1) (by omega) =
          uState P c d ((univERedHdr P).length - m) (by omega) := by
        apply Fin.ext; dsimp; omega
      have htake : (univERedHdr P).take ((univERedHdr P).length - (m + 1)) ++
          [(listGet? (univERedHdr P) ((univERedHdr P).length - (m + 1))).getD false] =
          (univERedHdr P).take ((univERedHdr P).length - m) := by
        have hget : (listGet? (univERedHdr P) ((univERedHdr P).length - (m + 1))).getD false =
            (univERedHdr P).get ⟨(univERedHdr P).length - (m + 1), hlt⟩ := by
          simp [listGet?, List.getElem?_eq_getElem hlt]
        rw [hget, show (univERedHdr P).length - m = ((univERedHdr P).length - (m + 1)) + 1 by omega,
          List.take_succ_eq_append_getElem hlt]; rfl
      have hstep : stepLog none emptyOracle (univERedMachine P c d) x
          ((uState P c d ((univERedHdr P).length - (m + 1)) (by omega),
            (initCfg (univERedMachine P c d) x.length).2),
            (univERedHdr P).take ((univERedHdr P).length - (m + 1))) =
          .inr ((uState P c d ((univERedHdr P).length - m) (by omega),
            (initCfg (univERedMachine P c d) x.length).2),
            (univERedHdr P).take ((univERedHdr P).length - m)) := by
        unfold stepLog classifyStep
        dsimp only
        rw [hst, hnxt]; simp only [appendBuf, htake]
      exact .step hstep (ih (by omega))
  have hfin := haux (univERedHdr P).length (le_refl _)
  simp only [Nat.sub_self, List.take_zero] at hfin
  exact hfin

private theorem univERed_pow_loop (P : BSTProg) (c d : Nat) (x : Word) :
    let M := univERedMachine P c d
    let H := (univERedHdr P).length
    let B := regCap M.d M.b x.length
    ∀ (rem : Nat) (rf : RegFile 6 B),
      rem ≤ d →
      (rf 0).val = x.length → (rf 1).val = 1 → (rf 2).val = x.length + 1 →
      (rf 3).val = (x.length + 1) ^ (d - rem) → (rf 4).val = rem →
      ∃ rf' : RegFile 6 B,
        ReachesLog none emptyOracle M x
          ((uState P c d (H + 5) (by omega), rf), univERedHdr P)
          ((uState P c d (H + 8) (by omega), rf'), univERedHdr P) ∧
        (rf' 0).val = x.length ∧ (rf' 1).val = 1 ∧
        (rf' 3).val = (x.length + 1) ^ d ∧ (rf' 4).val = 0 := by
  intro M H B rem
  have hBpos : 0 < B := regCap_pos M.d M.b x.length
  obtain ⟨_, _, hd, _, hpowk, _⟩ := univERedMachine_cap_bounds c d x.length
  change d < B at hd
  change ∀ k ≤ d, (x.length + 1) ^ k < B at hpowk
  induction rem with
  | zero =>
    intro rf _ h0 h1 _ h3 h4
    refine ⟨rf, .step ?_ (.refl _), h0, h1, by simpa using h3, h4⟩
    unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
    rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
    simp only [h4, ↓reduceIte, appendBuf]; rfl
  | succ rem ih =>
    intro rf hrem h0 h1 h2 h3 h4
    let rfA : RegFile 6 B := setReg hBpos rf 3 ((x.length + 1) ^ (d - rem))
    let rfB : RegFile 6 B := setReg hBpos rfA 4 rem
    have hexp : (x.length + 1) ^ (d - (rem + 1)) * (x.length + 1) =
        (x.length + 1) ^ (d - rem) := by
      rw [← pow_succ]; congr 1; omega
    have s5 : stepLog none emptyOracle M x
        ((uState P c d (H + 5) (by omega), rf), univERedHdr P) =
        .inr ((uState P c d (H + 6) (by omega), rf), univERedHdr P) := by
      unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
      simp only [h4, Nat.succ_ne_zero, ↓reduceIte, appendBuf]; rfl
    have s6 : stepLog none emptyOracle M x
        ((uState P c d (H + 6) (by omega), rf), univERedHdr P) =
        .inr ((uState P c d (H + 7) (by omega), rfA), univERedHdr P) := by
      unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
      simp only [evalRegOp, h3, h2, hexp, appendBuf]; rfl
    have s7 : stepLog none emptyOracle M x
        ((uState P c d (H + 7) (by omega), rfA), univERedHdr P) =
        .inr ((uState P c d (H + 5) (by omega), rfB), univERedHdr P) := by
      have h4a : (rfA 4).val = rem + 1 := by simp [rfA, setReg, h4]
      have h1a : (rfA 1).val = 1 := by simp [rfA, setReg, h1]
      unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
      simp only [evalRegOp, h4a, h1a, Nat.add_sub_cancel, appendBuf]; rfl
    obtain ⟨rf', hreach, h0', h1', h3', h4'⟩ := ih rfB (by omega)
      (by simp [rfB, rfA, setReg, h0]) (by simp [rfB, rfA, setReg, h1])
      (by simp [rfB, rfA, setReg, h2])
      (by simp [rfB, rfA, setReg, Nat.mod_eq_of_lt (hpowk (d - rem) (by omega))])
      (by simp [rfB, setReg, Nat.mod_eq_of_lt (show rem < B by omega)])
    exact ⟨rf', .step s5 (.step s6 (.step s7 hreach)), h0', h1', h3', h4'⟩

private theorem univERed_emit_trues (P : BSTProg) (c d : Nat) (x : Word)
    (base : Nat) (hbase : base = 11 ∨ base = 16) (buf0 : Word) :
    let M := univERedMachine P c d
    let H := (univERedHdr P).length
    let B := regCap M.d M.b x.length
    ∀ (rf : RegFile 6 B),
      (rf 0).val = x.length → (rf 1).val = 1 → (rf 3).val = polyBound c d x.length →
      (rf 4).val = 0 →
      ∃ rf' : RegFile 6 B,
        ReachesLog none emptyOracle M x
          ((uState P c d (H + base) (by omega), rf), buf0)
          ((uState P c d (H + (base + 3)) (by omega), rf'),
            buf0 ++ List.replicate (polyBound c d x.length) true) ∧
        (rf' 0).val = x.length ∧ (rf' 1).val = 1 ∧ (rf' 3).val = polyBound c d x.length := by
  intro M H B rf h0 h1 h3 h4
  have hBpos : 0 < B := regCap_pos M.d M.b x.length
  obtain ⟨_, _, _, _, _, hpb⟩ := univERedMachine_cap_bounds c d x.length
  change polyBound c d x.length < B at hpb
  set T := polyBound c d x.length
  have haux : ∀ (rem : Nat) (rfC : RegFile 6 B) (bufC : Word),
      rem ≤ T →
      (rfC 0).val = x.length → (rfC 1).val = 1 → (rfC 3).val = T →
      (rfC 4).val = T - rem →
      ∃ rf' : RegFile 6 B,
        ReachesLog none emptyOracle M x
          ((uState P c d (H + base) (by omega), rfC), bufC)
          ((uState P c d (H + (base + 3)) (by omega), rf'), bufC ++ List.replicate rem true) ∧
        (rf' 0).val = x.length ∧ (rf' 1).val = 1 ∧ (rf' 3).val = T := by
    intro rem
    induction rem with
    | zero =>
      intro rfC bufC _ h0c h1c h3c h4c
      refine ⟨rfC, .step ?_ (.refl _), h0c, h1c, h3c⟩
      unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
      rcases hbase with rfl | rfl <;>
        (rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; simp [h3c, h4c, appendBuf]; rfl)
    | succ rem ih =>
      intro rfC bufC hrem h0c h1c h3c h4c
      have hlt : (rfC 4).val < (rfC 3).val := by omega
      let rfN : RegFile 6 B := setReg hBpos rfC 4 (T - rem)
      have sA : stepLog none emptyOracle M x
          ((uState P c d (H + base) (by omega), rfC), bufC) =
          .inr ((uState P c d (H + (base + 1)) (by omega), rfC), bufC) := by
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rcases hbase with rfl | rfl <;>
          (rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; simp [hlt, appendBuf]; rfl)
      have sB : stepLog none emptyOracle M x
          ((uState P c d (H + (base + 1)) (by omega), rfC), bufC) =
          .inr ((uState P c d (H + (base + 2)) (by omega), rfC), bufC ++ [true]) := by
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rcases hbase with rfl | rfl <;>
          (rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; simp [appendBuf]; rfl)
      have sC : stepLog none emptyOracle M x
          ((uState P c d (H + (base + 2)) (by omega), rfC), bufC ++ [true]) =
          .inr ((uState P c d (H + base) (by omega), rfN), bufC ++ [true]) := by
        have hadd : T - (rem + 1) + 1 = T - rem := by omega
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rcases hbase with rfl | rfl <;>
          (rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left];
           simp only [evalRegOp, h4c, h1c, hadd, appendBuf]; rfl)
      obtain ⟨rf', hr', h0', h1', h3'⟩ := ih rfN (bufC ++ [true]) (by omega)
        (by simp [rfN, setReg, h0c]) (by simp [rfN, setReg, h1c]) (by simp [rfN, setReg, h3c])
        (by simp [rfN, setReg, Nat.mod_eq_of_lt (show T - rem < B by omega)])
      have hrep : (bufC ++ [true]) ++ List.replicate rem true =
          bufC ++ List.replicate (rem + 1) true := by
        rw [List.append_assoc, List.replicate_succ]; rfl
      rw [hrep] at hr'
      exact ⟨rf', .step sA (.step sB (.step sC hr')), h0', h1', h3'⟩
  exact haux T rf buf0 (le_refl T) h0 h1 h3 (by simpa using h4)

private theorem univERed_emit_x (P : BSTProg) (c d : Nat) (x : Word) (buf0 : Word) :
    let M := univERedMachine P c d
    let H := (univERedHdr P).length
    let B := regCap M.d M.b x.length
    ∀ (rf : RegFile 6 B),
      (rf 0).val = x.length → (rf 1).val = 1 → (rf 4).val = 0 →
      ∃ rf' : RegFile 6 B,
        ReachesLog none emptyOracle M x
          ((uState P c d (H + 20) (by omega), rf), buf0)
          ((uState P c d (H + 24) (by omega), rf'), buf0 ++ x) := by
  intro M H B rf h0 h1 h4
  have hBpos : 0 < B := regCap_pos M.d M.b x.length
  obtain ⟨h1B, hn1B, _, _, _, _⟩ := univERedMachine_cap_bounds c d x.length
  change 1 < B at h1B
  change x.length + 1 < B at hn1B
  have haux : ∀ (rem : Nat) (rfC : RegFile 6 B) (bufC : Word),
      rem ≤ x.length →
      (rfC 0).val = x.length → (rfC 1).val = 1 → (rfC 4).val = x.length - rem →
      ∃ rf' : RegFile 6 B,
        ReachesLog none emptyOracle M x
          ((uState P c d (H + 20) (by omega), rfC), bufC)
          ((uState P c d (H + 24) (by omega), rf'), bufC ++ x.drop (x.length - rem)) := by
    intro rem
    induction rem with
    | zero =>
      intro rfC bufC _ h0c _ h4c
      refine ⟨rfC, .step ?_ (.refl _)⟩
      have hdrop : x.drop (x.length - 0) = [] := by simp
      rw [hdrop, List.append_nil]
      unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; simp [h0c, h4c, appendBuf]; rfl
    | succ rem ih =>
      intro rfC bufC hrem h0c h1c h4c
      have hidx_lt : x.length - (rem + 1) < x.length := by omega
      have hlt : (rfC 4).val < (rfC 0).val := by omega
      let bitVal := if x[x.length - (rem + 1)] then 1 else 0
      let rfA : RegFile 6 B := setReg hBpos rfC 5 bitVal
      let rfN : RegFile 6 B := setReg hBpos rfA 4 (x.length - rem)
      have s20 : stepLog none emptyOracle M x
          ((uState P c d (H + 20) (by omega), rfC), bufC) =
          .inr ((uState P c d (H + 21) (by omega), rfC), bufC) := by
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; simp [hlt, appendBuf]; rfl
      have s21 : stepLog none emptyOracle M x
          ((uState P c d (H + 21) (by omega), rfC), bufC) =
          .inr ((uState P c d (H + 22) (by omega), rfA), bufC) := by
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
        have hbit : (match listGet? x (rfC 4).val with | some true => 1 | _ => 0) = bitVal := by
          rw [h4c, listGet?, List.getElem?_eq_getElem hidx_lt]
          cases hx : x[x.length - (rem + 1)] <;> simp [bitVal, hx]
        simp only [appendBuf]
        exact congrArg (fun v => Sum.inr ((uState P c d ((univERedHdr P).length + 22) (by omega),
          setReg hBpos rfC 5 v), bufC)) hbit
      have s22 : stepLog none emptyOracle M x
          ((uState P c d (H + 22) (by omega), rfA), bufC) =
          .inr ((uState P c d (H + 23) (by omega), rfA), bufC ++ [x[x.length - (rem + 1)]]) := by
        have h5a : (rfA 5).val = bitVal := by
          simp only [rfA, setReg, ite_true]
          cases hx : x[x.length - (rem + 1)]
          · simp [bitVal, hx]
          · simp [bitVal, hx, Nat.mod_eq_of_lt h1B]
        have hdec : decide ((rfA 5).val ≠ 0) = x[x.length - (rem + 1)] := by
          rw [h5a]; cases hx : x[x.length - (rem + 1)] <;> simp [bitVal, hx]
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; simp [hdec, appendBuf]; rfl
      have s23 : stepLog none emptyOracle M x
          ((uState P c d (H + 23) (by omega), rfA), bufC ++ [x[x.length - (rem + 1)]]) =
          .inr ((uState P c d (H + 20) (by omega), rfN), bufC ++ [x[x.length - (rem + 1)]]) := by
        have h4a : (rfA 4).val = x.length - (rem + 1) := by simp [rfA, setReg, h4c]
        have h1a : (rfA 1).val = 1 := by simp [rfA, setReg, h1c]
        have hadd : x.length - (rem + 1) + 1 = x.length - rem := by omega
        unfold stepLog classifyStep; dsimp only [M, H, univERedMachine]
        rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
        simp only [evalRegOp, h4a, h1a, hadd, appendBuf]; rfl
      obtain ⟨rf', hr'⟩ := ih rfN (bufC ++ [x[x.length - (rem + 1)]]) (by omega)
        (by simp [rfN, rfA, setReg, h0c]) (by simp [rfN, rfA, setReg, h1c])
        (by simp [rfN, setReg, Nat.mod_eq_of_lt (show x.length - rem < B by omega)])
      have hdrop : (bufC ++ [x[x.length - (rem + 1)]]) ++ x.drop (x.length - rem) =
          bufC ++ x.drop (x.length - (rem + 1)) := by
        rw [List.append_assoc, show x.length - rem = (x.length - (rem + 1)) + 1 by omega,
          ← List.cons_getElem_drop_succ (h := hidx_lt)]
        rfl
      rw [hdrop] at hr'
      exact ⟨rf', .step s20 (.step s21 (.step s22 (.step s23 hr')))⟩
  simpa using haux x.length rf buf0 (le_refl x.length) h0 h1 (by simpa using h4)

/-- Exact transducer behavior of `univERedMachine P c d`. -/
theorem univERedMachine_transduces (P : BSTProg) (c d : Nat) (x : Word) :
    runTransducer (univERedMachine P c d) x =
      some (pairWord (natBits (encodeProg P))
        (pairWord (List.replicate (polyBound c d x.length) true) x)) := by
  let M := univERedMachine P c d
  let hdr := univERedHdr P
  let H := (univERedHdr P).length
  let B := regCap M.d M.b x.length
  have hBpos : 0 < B := regCap_pos M.d M.b x.length
  have hqf : M.IsQueryFree := univERedMachine_isQueryFree P c d
  obtain ⟨h1, hn1, hd, hc, _, hpb⟩ := univERedMachine_cap_bounds c d x.length
  change 1 < B at h1
  change x.length + 1 < B at hn1
  change d < B at hd
  change c < B at hc
  change polyBound c d x.length < B at hpb
  have hp1 := univERed_phase1 P c d x
  let rf0 : RegFile 6 B := (initCfg M x.length).2
  let rf1 : RegFile 6 B := setReg hBpos rf0 0 x.length
  let rf2 : RegFile 6 B := setReg hBpos rf1 1 1
  let rf3 : RegFile 6 B := setReg hBpos rf2 2 (x.length + 1)
  let rf4 : RegFile 6 B := setReg hBpos rf3 3 1
  let rf5 : RegFile 6 B := setReg hBpos rf4 4 d
  have hsetup : ReachesLog none emptyOracle M x
      ((uState P c d H (by omega), rf0), hdr) ((uState P c d (H + 5) (by omega), rf5), hdr) := by
    have s0 : stepLog none emptyOracle M x ((uState P c d H (by omega), rf0), hdr) =
        .inr ((uState P c d (H + 1) (by omega), rf1), hdr) := by
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right (Nat.lt_irrefl _), Nat.sub_self]; rfl
    have s1 : stepLog none emptyOracle M x ((uState P c d (H + 1) (by omega), rf1), hdr) =
        .inr ((uState P c d (H + 2) (by omega), rf2), hdr) := by
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
    have s2 : stepLog none emptyOracle M x ((uState P c d (H + 2) (by omega), rf2), hdr) =
        .inr ((uState P c d (H + 3) (by omega), rf3), hdr) := by
      have h0 : (rf2 0).val = x.length := by
        simp [rf2, rf1, setReg, Nat.mod_eq_of_lt (show x.length < B by omega)]
      have h1' : (rf2 1).val = 1 := by simp [rf2, setReg, Nat.mod_eq_of_lt h1]
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
      simp only [evalRegOp, h0, h1', appendBuf]; rfl
    have s3 : stepLog none emptyOracle M x ((uState P c d (H + 3) (by omega), rf3), hdr) =
        .inr ((uState P c d (H + 4) (by omega), rf4), hdr) := by
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
    have s4 : stepLog none emptyOracle M x ((uState P c d (H + 4) (by omega), rf4), hdr) =
        .inr ((uState P c d (H + 5) (by omega), rf5), hdr) := by
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
    exact .step s0 (.step s1 (.step s2 (.step s3 (.step s4 (.refl _)))))
  obtain ⟨rf8, hpow_reach, h8_0, h8_1, h8_3, h8_4⟩ := univERed_pow_loop P c d x d rf5 (le_refl d)
    (by simp [rf5, rf4, rf3, rf2, rf1, setReg, Nat.mod_eq_of_lt (show x.length < B by omega)])
    (by simp [rf5, rf4, rf3, rf2, setReg, Nat.mod_eq_of_lt h1])
    (by simp [rf5, rf4, rf3, setReg, Nat.mod_eq_of_lt hn1])
    (by simp [rf5, rf4, setReg, Nat.mod_eq_of_lt h1])
    (by simp [rf5, setReg, Nat.mod_eq_of_lt hd])
  let rf9 : RegFile 6 B := setReg hBpos rf8 5 c
  let rf10 : RegFile 6 B := setReg hBpos rf9 3 (c * (x.length + 1) ^ d)
  let rf11 : RegFile 6 B := setReg hBpos rf10 3 (polyBound c d x.length)
  have hmul_c : c * (x.length + 1) ^ d < B := by unfold polyBound at hpb; omega
  have hto11 : ReachesLog none emptyOracle M x
      ((uState P c d (H + 8) (by omega), rf8), hdr)
      ((uState P c d (H + 11) (by omega), rf11), hdr) := by
    have s8 : stepLog none emptyOracle M x ((uState P c d (H + 8) (by omega), rf8), hdr) =
        .inr ((uState P c d (H + 9) (by omega), rf9), hdr) := by
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
    have s9 : stepLog none emptyOracle M x ((uState P c d (H + 9) (by omega), rf9), hdr) =
        .inr ((uState P c d (H + 10) (by omega), rf10), hdr) := by
      have h3a : (rf9 3).val = (x.length + 1) ^ d := by simp [rf9, setReg, h8_3]
      have h5a : (rf9 5).val = c := by simp [rf9, setReg, Nat.mod_eq_of_lt hc]
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
      simp only [evalRegOp, h3a, h5a, Nat.mul_comm _ c, appendBuf]; rfl
    have s10 : stepLog none emptyOracle M x ((uState P c d (H + 10) (by omega), rf10), hdr) =
        .inr ((uState P c d (H + 11) (by omega), rf11), hdr) := by
      have h3a : (rf10 3).val = c * (x.length + 1) ^ d := by
        simp [rf10, setReg, Nat.mod_eq_of_lt hmul_c]
      have h5a : (rf10 5).val = c := by simp [rf10, rf9, setReg, Nat.mod_eq_of_lt hc]
      unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
      rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]
      simp only [evalRegOp, h3a, h5a, appendBuf]; rfl
    exact .step s8 (.step s9 (.step s10 (.refl _)))
  obtain ⟨rf14, hreach14, h14_0, h14_1, h14_3⟩ := univERed_emit_trues P c d x 11 (.inl rfl) hdr rf11
    (by simp [rf11, rf10, rf9, setReg, h8_0]) (by simp [rf11, rf10, rf9, setReg, h8_1])
    (by simp [rf11, setReg, Nat.mod_eq_of_lt hpb]) (by simp [rf11, rf10, rf9, setReg, h8_4])
  let buf15 := hdr ++ List.replicate (polyBound c d x.length) true ++ [false]
  let rf16 : RegFile 6 B := setReg hBpos rf14 4 0
  have s14 : stepLog none emptyOracle M x
      ((uState P c d (H + 14) (by omega), rf14), hdr ++ List.replicate (polyBound c d x.length) true) =
      .inr ((uState P c d (H + 15) (by omega), rf14), buf15) := by
    unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
    rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
  have s15 : stepLog none emptyOracle M x ((uState P c d (H + 15) (by omega), rf14), buf15) =
      .inr ((uState P c d (H + 16) (by omega), rf16), buf15) := by
    unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
    rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
  obtain ⟨rf19, hreach19, h19_0, h19_1, _⟩ := univERed_emit_trues P c d x 16 (.inr rfl) buf15 rf16
    (by simp [rf16, setReg, h14_0]) (by simp [rf16, setReg, h14_1])
    (by simp [rf16, setReg, h14_3]) (by simp [rf16, setReg])
  let buf19 := buf15 ++ List.replicate (polyBound c d x.length) true
  let rf20 : RegFile 6 B := setReg hBpos rf19 4 0
  have s19 : stepLog none emptyOracle M x ((uState P c d (H + 19) (by omega), rf19), buf19) =
      .inr ((uState P c d (H + 20) (by omega), rf20), buf19) := by
    unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
    rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
  obtain ⟨rf24, hreach24⟩ := univERed_emit_x P c d x buf19 rf20
    (by simp [rf20, setReg, h19_0]) (by simp [rf20, setReg, h19_1]) (by simp [rf20, setReg])
  have htotal : ReachesLog none emptyOracle M x (initCfg M x.length, [])
      ((uState P c d (H + 24) (by omega), rf24), buf19 ++ x) :=
    reachesLog_trans
      (reachesLog_trans (reachesLog_trans (reachesLog_trans (reachesLog_trans hp1 hsetup) hpow_reach)
        hto11) hreach14)
      (.step s14 (.step s15 (reachesLog_trans hreach19 (.step s19 hreach24))))
  have hhalt : stepLog none emptyOracle M x ((uState P c d (H + 24) (by omega), rf24), buf19 ++ x) =
      .inl (decide ((rf24 4).val ≠ 0)) := by
    unfold stepLog classifyStep; dsimp only [M, H, hdr, univERedMachine]
    rw [dite_eq_right univERed_step_not_lt, Nat.add_sub_cancel_left]; rfl
  have hout : buf19 ++ x =
      pairWord (natBits (encodeProg P)) (pairWord (List.replicate (polyBound c d x.length) true) x) := by
    simp only [buf19, buf15, hdr, univERedHdr, pairWord, unary, List.length_replicate,
      List.append_assoc]
  rw [← hout]
  exact (runDecider_of_reaches_halt hqf x htotal hhalt).2

/-- **Completeness of `univE`:** `univE` is `≤_m^L`-complete for `InEXP`. -/
theorem univE_redManyOneL_complete : IsComplete InEXP RedManyOneL univE := by
  refine ⟨univE_inEXP, fun L hL => ?_⟩
  obtain ⟨P, c, d, hP⟩ := hL
  refine ⟨fun x => pairWord (natBits (encodeProg P))
      (pairWord (List.replicate (polyBound c d x.length) true) x),
    ⟨univERedMachine P c d, univERedMachine_isQueryFree P c d,
      univERedMachine_transduces P c d⟩,
    fun x => ?_⟩
  obtain ⟨u, hu⟩ := hP x
  simp only [univE, unpairWord_pairWord, bitsToNat_natBits, decodeProg_encodeProg,
    List.length_replicate, hu, wordToBool_boolToWord]

/-! ## Section 3: Quasipolynomial Path-Hiding — `≤_T^p`-Complete Yet Not `≤_T^{LL-L}`-Complete in `EXP` -/

/-- Logarithmic scale parameter `k(m) = ⌊log₂(m + 1)⌋` for path-hiding length `m`. -/
def logParam (m : Nat) : Nat := Nat.log 2 (m + 1)

/-- Quasipolynomial path length `ℓ(m) = k(m)² + 3 k(m) + 4`. -/
def pathLen (m : Nat) : Nat := logParam m ^ 2 + 3 * logParam m + 4

/-- Quasipolynomial generator simulation cap `2 ^ (k(m)²)` at target length `m`. -/
def stepCap (m : Nat) : Nat := 2 ^ (logParam m ^ 2)

/-- Uniform time ceiling `2 ^ (4 k(m)² + 12 k(m) + 40)` for computing `secretPath m`. -/
def spTime (m : Nat) : Nat := 2 ^ (4 * logParam m ^ 2 + 12 * logParam m + 40)

/-- Prefix-oracle query tag `0`: encodes length `m` in unary alongside candidate prefix `u`. -/
def tag0 (m : Nat) (u : Word) : Word :=
  pairWord [false] (pairWord (List.replicate m true) u)

/-- Payload-oracle query tag `1`: encodes instance `z` alongside full path witness `w`. -/
def tag1 (z w : Word) : Word :=
  pairWord [true] (pairWord z w)

/-- Tests whether query `q` has the form `tag1 z p` for some `z` of exact length `m`. -/
def isTag1Match (m : Nat) (p q : Word) : Bool :=
  match unpairWord q with
  | some ([true], rest) =>
    match unpairWord rest with
    | some (z, w) => decide (z.length = m) && decide (w = p)
    | none => false
  | _ => false

/-- Extracts the path witness `w` from a `tag1 z w` query with `z.length = m`. -/
def extractTag1 (m : Nat) (q : Word) : Option Word :=
  match unpairWord q with
  | some ([true], rest) =>
    match unpairWord rest with
    | some (z, w) => if z.length = m then some w else none
    | none => none
  | _ => none

/-- Exact equivalence between `isTag1Match m p q = true` and `extractTag1 m q = some p`. -/
theorem isTag1Match_eq_true_iff_extract (m : Nat) (p q : Word) :
    isTag1Match m p q = true ↔ extractTag1 m q = some p := by
  unfold isTag1Match extractTag1
  cases h1 : unpairWord q with
  | none => simp
  | some r1 =>
    rcases r1 with ⟨t, rest⟩
    cases t with
    | nil => simp
    | cons b bs =>
      cases b with
      | false => simp
      | true =>
        cases bs with
        | cons _ _ => simp
        | nil =>
          simp only
          cases h2 : unpairWord rest with
          | none => simp
          | some r2 =>
            rcases r2 with ⟨z, w⟩
            by_cases hz : z.length = m <;> by_cases hw : w = p <;> simp [hz, hw]

/-- Raw query stream produced by the `e`-th candidate generator on `1^j` within fuel `bud`. -/
def genRawFor (e j bud : Nat) : Word :=
  ((evalProg emptyOracle (decodeProg (Nat.unpair e).1) bud (List.replicate j true)).map
    Prod.fst).getD []

/-- Length bound on `genRawFor e j bud`. -/
theorem genRawFor_length_le (e j bud : Nat) : (genRawFor e j bud).length ≤ j + bud := by
  unfold genRawFor
  cases h : evalProg emptyOracle (decodeProg (Nat.unpair e).1) bud (List.replicate j true) with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have ⟨hu, hl⟩ := evalProg_bounds bud h
    simp only [List.length_replicate] at hl; omega

/-- Tests whether candidate path `p` is forbidden by the `ej`-th `(e, j)` generator call at scale `m`. -/
def isForbiddenAt (m : Nat) (p : Word) (ej : Nat) : Bool :=
  (decodeWordList (genRawFor (ej / (m + 1)) (ej % (m + 1)) (stepCap m))).any (isTag1Match m p)

/-- Prefix disjunction of `isForbiddenAt m p` over indices `0 .. k - 1`. -/
def isForbiddenLoop (m : Nat) (p : Word) : Nat → Bool
  | 0 => false
  | k + 1 => isForbiddenLoop m p k || isForbiddenAt m p k

/-- `isForbiddenLoop m p k = true` iff some `ej < k` forbids `p`. -/
theorem isForbiddenLoop_eq_true_iff (m : Nat) (p : Word) :
    ∀ k, isForbiddenLoop m p k = true ↔ ∃ ej < k, isForbiddenAt m p ej = true
  | 0 => by simp [isForbiddenLoop]
  | k + 1 => by
    simp only [isForbiddenLoop, Bool.or_eq_true, isForbiddenLoop_eq_true_iff m p k]
    constructor
    · rintro (⟨ej, hlt, h⟩ | h)
      · exact ⟨ej, Nat.lt_succ_of_lt hlt, h⟩
      · exact ⟨k, Nat.lt_succ_self k, h⟩
    · rintro ⟨ej, hlt, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | rfl
      · exact Or.inl ⟨ej, h', h⟩
      · exact Or.inr h

/-- Complete forbidden-path predicate at length `m`: scans `e < logParam m` and `j ≤ m`. -/
def isForbidden (m : Nat) (p : Word) : Bool :=
  isForbiddenLoop m p (logParam m * (m + 1))

/-- Bounded linear scan returning the first unforbidden `pathLen m`-bit word in `0 .. k - 1`. -/
def findSecretLoop (m : Nat) : Nat → Option Word
  | 0 => none
  | k + 1 =>
    match findSecretLoop m k with
    | some p => some p
    | none =>
      let p := toFixedBits (pathLen m) k
      if isForbidden m p then none else some p

/-- Any word returned by `findSecretLoop m k` has exact length `pathLen m` and is unforbidden. -/
theorem findSecretLoop_sound (m : Nat) :
    ∀ k {p : Word}, findSecretLoop m k = some p →
      p.length = pathLen m ∧ isForbidden m p = false
  | 0, _, h => by simp [findSecretLoop] at h
  | k + 1, p, h => by
    simp only [findSecretLoop] at h
    cases hf : findSecretLoop m k with
    | some q =>
      simp only [hf, Option.some.injEq] at h; subst h
      exact findSecretLoop_sound m k hf
    | none =>
      simp only [hf] at h
      split_ifs at h with hfb
      simp only [Option.some.injEq] at h; subst h
      exact ⟨toFixedBits_length _ _, Bool.eq_false_iff.mpr (by simpa using hfb)⟩

/-- Whenever an unforbidden candidate exists below `k`, `findSecretLoop m k` succeeds. -/
theorem findSecretLoop_isSome_of_exists (m : Nat) :
    ∀ k, (∃ i < k, isForbidden m (toFixedBits (pathLen m) i) = false) →
      (findSecretLoop m k).isSome = true
  | 0, ⟨_, hlt, _⟩ => by omega
  | k + 1, ⟨i, hlt, hi⟩ => by
    simp only [findSecretLoop]
    cases hf : findSecretLoop m k with
    | some _ => rfl
    | none =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h' | rfl
      · have := findSecretLoop_isSome_of_exists m k ⟨i, h', hi⟩
        simp [hf] at this
      · simp [hi]

/-- Explicit list of all path witnesses forbidden at scale `m`. -/
def forbiddenPaths (m : Nat) : List Word :=
  ((List.range (logParam m * (m + 1))).flatMap fun ej =>
    decodeWordList (genRawFor (ej / (m + 1)) (ej % (m + 1)) (stepCap m))).filterMap (extractTag1 m)

/-- Every forbidden path belongs to `forbiddenPaths m`. -/
theorem mem_forbiddenPaths_of_isForbidden {m : Nat} {p : Word} (h : isForbidden m p = true) :
    p ∈ forbiddenPaths m := by
  unfold isForbidden at h
  obtain ⟨ej, hej, hAt⟩ := (isForbiddenLoop_eq_true_iff m p _).mp h
  unfold isForbiddenAt at hAt
  rw [List.any_eq_true] at hAt
  obtain ⟨q, hq, hmatch⟩ := hAt
  rw [forbiddenPaths, List.mem_filterMap]
  refine ⟨q, ?_, (isTag1Match_eq_true_iff_extract m p q).mp hmatch⟩
  rw [List.mem_flatMap]
  exact ⟨ej, List.mem_range.mpr hej, hq⟩

/-- Strict counting bound: fewer than `2 ^ (pathLen m)` paths are forbidden at scale `m`. -/
theorem forbiddenPaths_length_lt (m : Nat) : (forbiddenPaths m).length < 2 ^ pathLen m := by
  set k := logParam m
  have hfm : (forbiddenPaths m).length ≤
      ((List.range (k * (m + 1))).flatMap fun ej =>
        decodeWordList (genRawFor (ej / (m + 1)) (ej % (m + 1)) (stepCap m))).length :=
    List.length_filterMap_le _ _
  have hflat : ((List.range (k * (m + 1))).flatMap fun ej =>
      decodeWordList (genRawFor (ej / (m + 1)) (ej % (m + 1)) (stepCap m))).length ≤
      (k * (m + 1)) * (m + stepCap m) := by
    have hmem : ∀ ej ∈ List.range (k * (m + 1)),
        (decodeWordList (genRawFor (ej / (m + 1)) (ej % (m + 1)) (stepCap m))).length ≤
          m + stepCap m := by
      intro ej _
      have h1 := decodeWordList_length_le (genRawFor (ej / (m + 1)) (ej % (m + 1)) (stepCap m))
      have h2 := genRawFor_length_le (ej / (m + 1)) (ej % (m + 1)) (stepCap m)
      have hmod : ej % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt ej (Nat.succ_pos m))
      omega
    have haux : ∀ (ls : List Nat) (f : Nat → List Word) (M : Nat),
        (∀ a ∈ ls, (f a).length ≤ M) → (ls.flatMap f).length ≤ ls.length * M := by
      intro ls f M hM
      induction ls with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have ha := hM a (List.mem_cons_self ..)
        have has := ih (fun b hb => hM b (List.mem_cons_of_mem _ hb))
        rw [Nat.succ_mul]; omega
    simpa [List.length_range] using haux (List.range (k * (m + 1))) _ (m + stepCap m) hmem
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have hm_lt : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (m + 1)
  have hsum_le : m + stepCap m ≤ 2 ^ (k ^ 2 + k + 2) := by
    have h1 : m ≤ 2 ^ (k ^ 2 + k + 1) :=
      le_trans (by omega : m ≤ 2 ^ (k + 1)) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : stepCap m ≤ 2 ^ (k ^ 2 + k + 1) := by
      unfold stepCap; exact Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
    rw [← nat_pow2_double (k ^ 2 + k + 1)]; omega
  have hprod : (k * (m + 1)) * (m + stepCap m) < 2 ^ pathLen m := by
    have hkm : k * (m + 1) < 2 ^ k * 2 ^ (k + 1) :=
      Nat.mul_lt_mul_of_lt_of_le' hk_lt (Nat.le_of_lt hm_lt) (Nat.succ_pos m)
    have hpos : 0 < m + stepCap m := by
      unfold stepCap; exact Nat.add_pos_right _ (Nat.pow_pos (by omega))
    have h1 : (k * (m + 1)) * (m + stepCap m) < 2 ^ (k ^ 2 + 3 * k + 3) := by
      have hm1 := Nat.mul_lt_mul_of_lt_of_le' hkm hsum_le hpos
      rw [← pow_add, ← pow_add] at hm1
      exact lt_of_lt_of_le hm1 (by rw [show k + (k + 1) + (k ^ 2 + k + 2) = k ^ 2 + 3 * k + 3 by omega])
    have h3 : 2 ^ (k ^ 2 + 3 * k + 3) < 2 ^ pathLen m := by
      unfold pathLen; exact Nat.pow_lt_pow_right (by omega) (by dsimp [k]; omega)
    omega
  omega

/-- Deterministic quasipolynomial hidden path `secretPath m` of length `pathLen m` avoiding all
early candidate truth-table generators. -/
def secretPath (m : Nat) : Word :=
  (findSecretLoop m (2 ^ pathLen m)).getD []

/-- `findSecretLoop m (2 ^ pathLen m)` always succeeds and equals `some (secretPath m)`. -/
theorem findSecretLoop_eq_some_secretPath (m : Nat) :
    findSecretLoop m (2 ^ pathLen m) = some (secretPath m) := by
  let cs := (List.range (2 ^ pathLen m)).map (toFixedBits (pathLen m))
  have hnd : cs.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj heq => ?_) List.nodup_range
    exact toFixedBits_injective (List.mem_range.mp hi) (List.mem_range.mp hj) heq
  have hlt : (forbiddenPaths m).length < cs.length := by
    simpa [cs] using forbiddenPaths_length_lt m
  obtain ⟨c, hc_mem, hc_not⟩ := exists_not_mem_of_nodup_lt hnd hlt
  rw [List.mem_map] at hc_mem
  obtain ⟨i, hi_mem, rfl⟩ := hc_mem
  have hnotf : isForbidden m (toFixedBits (pathLen m) i) = false := by
    cases hf : isForbidden m (toFixedBits (pathLen m) i) with
    | false => rfl
    | true => exact absurd (mem_forbiddenPaths_of_isForbidden hf) hc_not
  have hsome := findSecretLoop_isSome_of_exists m (2 ^ pathLen m) ⟨i, List.mem_range.mp hi_mem, hnotf⟩
  cases h : findSecretLoop m (2 ^ pathLen m) with
  | none => simp [h] at hsome
  | some p => simp [secretPath, h]

/-- `secretPath m` has exact bit-length `pathLen m`. -/
theorem secretPath_length (m : Nat) : (secretPath m).length = pathLen m :=
  (findSecretLoop_sound m (2 ^ pathLen m) (findSecretLoop_eq_some_secretPath m)).1

/-- `secretPath m` is unforbidden at scale `m`. -/
theorem secretPath_not_forbidden (m : Nat) : isForbidden m (secretPath m) = false :=
  (findSecretLoop_sound m (2 ^ pathLen m) (findSecretLoop_eq_some_secretPath m)).2

/-- **Path-Hiding Guarantee:** for every generator index `e < logParam m`, every input length
`j ≤ m`, and every payload `z` of length `m`, the query `tag1 z (secretPath m)` never appears in
`decodeWordList (genRawFor e j (stepCap m))`. -/
theorem secretPath_avoids {m e j : Nat} {z : Word}
    (he : e < logParam m) (hj : j ≤ m) (hz : z.length = m) :
    tag1 z (secretPath m) ∉ decodeWordList (genRawFor e j (stepCap m)) := by
  intro hmem
  have hej_lt : e * (m + 1) + j < logParam m * (m + 1) := by
    have : e * (m + 1) + (m + 1) ≤ logParam m * (m + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ he
    omega
  have hdiv : (e * (m + 1) + j) / (m + 1) = e := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod : (e * (m + 1) + j) % (m + 1) = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hAt : isForbiddenAt m (secretPath m) (e * (m + 1) + j) = true := by
    unfold isForbiddenAt
    rw [hdiv, hmod, List.any_eq_true]
    refine ⟨tag1 z (secretPath m), hmem, ?_⟩
    simp [isTag1Match, tag1, hz]
  have hfb : isForbidden m (secretPath m) = true :=
    (isForbiddenLoop_eq_true_iff m (secretPath m) _).mpr ⟨e * (m + 1) + j, hej_lt, hAt⟩
  rw [secretPath_not_forbidden m] at hfb; cases hfb

/-- `BSTProg` computing `natBits (logParam m)` from `natBits m`. -/
def progLogParam : BSTProg :=
  .binOp (.natOp .log2) (.binOp (.natOp .add) (.unOp .id) (.const [true])) (.const [])

/-- `BSTProg` computing `natBits (pathLen m)` from `natBits m`. -/
def progPathLen : BSTProg :=
  .binOp (.natOp .add)
    (.binOp (.natOp .add)
      (.binOp (.natOp .mul) progLogParam progLogParam)
      (.binOp (.natOp .mul) (.const [true, true]) progLogParam))
    (.const [false, false, true])

/-- `BSTProg` computing `natBits (stepCap m)` from `natBits m`. -/
def progStepCap : BSTProg :=
  .binOp (.natOp .pow2) (.binOp (.natOp .mul) progLogParam progLogParam) (.const [])

/-- `BSTProg` computing `boolToWord (!(isTag1Match m p q))` on `pairWord (pairWord (natBits m) p) q`. -/
def progNotTag1Match : BSTProg :=
  let pCtx := BSTProg.unOp .unpairFst
  let pM := BSTProg.comp (.unOp .unpairFst) pCtx
  let pP := BSTProg.comp (.unOp .unpairSnd) pCtx
  let pQ := BSTProg.unOp .unpairSnd
  let pQ1 := BSTProg.comp (.unOp .unpairFst) pQ
  let pQ2 := BSTProg.comp (.unOp .unpairSnd) pQ
  let pZ := BSTProg.comp (.unOp .unpairFst) pQ2
  let pW := BSTProg.comp (.unOp .unpairSnd) pQ2
  let pIsMatch :=
    progAnd (.comp (.unOp .isPair) pQ)
      (progAnd (.binOp .eqWord pQ1 (.const [true]))
        (progAnd (.comp (.unOp .isPair) pQ2)
          (progAnd (.binOp .eqWord (.comp (.unOp .lenBits) pZ) pM)
            (.binOp .eqWord pW pP))))
  .comp (.unOp .notBool) pIsMatch

/-- `BSTProg` step body for `isForbiddenLoop` on `pairWord (pairWord (pairWord (natBits m) p) (natBits ej)) acc`. -/
def progForbiddenStep : BSTProg :=
  let pOuter := BSTProg.unOp .unpairFst
  let pCtx := BSTProg.comp (.unOp .unpairFst) pOuter
  let pM := BSTProg.comp (.unOp .unpairFst) pCtx
  let pEJ := BSTProg.comp (.unOp .unpairSnd) pOuter
  let pAcc := BSTProg.unOp .unpairSnd
  let pM1 := BSTProg.binOp (.natOp .add) pM (.const [true])
  let pE := BSTProg.binOp (.natOp .div) pEJ pM1
  let pJ := BSTProg.binOp (.natOp .mod) pEJ pM1
  let pCode := BSTProg.comp (.unOp .natUnpairFst) pE
  let pBud := BSTProg.comp progStepCap pM
  let pOnesJ := BSTProg.comp (.unOp .onesOfNat) pJ
  let pRaw := BSTProg.comp .evalUnivPure (.binOp .pair pCode (.binOp .pair pBud pOnesJ))
  let pHits := BSTProg.comp (.mapWordList progNotTag1Match) (.binOp .pair pCtx pRaw)
  let pFound := BSTProg.comp (.unOp .notBool) (.comp (.unOp .isAllTrue) pHits)
  .cond pAcc (.const [true]) pFound

/-- `BSTProg` computing `boolToWord (isForbidden m p)` on `pairWord (natBits m) p`. -/
def progIsForbidden : BSTProg :=
  let pM := BSTProg.unOp .unpairFst
  let pCount := BSTProg.binOp (.natOp .mul) (.comp progLogParam pM)
    (.binOp (.natOp .add) pM (.const [true]))
  .foldRange pCount (.const []) progForbiddenStep

/-- `BSTProg` outer loop body for `findSecretLoop` on `pairWord (pairWord (natBits m) (natBits i)) acc`. -/
def progFindSecretStep : BSTProg :=
  let pOuter := BSTProg.unOp .unpairFst
  let pM := BSTProg.comp (.unOp .unpairFst) pOuter
  let pI := BSTProg.comp (.unOp .unpairSnd) pOuter
  let pAcc := BSTProg.unOp .unpairSnd
  let pCand := BSTProg.binOp .toFixedBits (.comp progPathLen pM) pI
  let pCheck := BSTProg.comp progIsForbidden (.binOp .pair pM pCand)
  .cond (.comp (.unOp .isPair) pAcc) pAcc
    (.cond pCheck (.const []) (.binOp .pair (.const [true]) pCand))

/-- `BSTProg` computing `secretPath m` on input `natBits m`. -/
def secretPathProg : BSTProg :=
  let pCount := BSTProg.binOp (.natOp .pow2) progPathLen (.const [])
  .comp (.unOp .unpairSnd) (.foldRange pCount (.const []) progFindSecretStep)

private theorem progLogParam_computes (m : Nat) :
    ComputesWithin emptyOracle progLogParam (natBits m) (natBits (logParam m))
      (4 * logParam m + 20) := by
  have hm_len : (natBits m).length ≤ logParam m + 1 := by
    rw [natBits_length]; exact natBitsLen_le_log_succ m
  have hm1_len : (natBits (m + 1)).length = logParam m + 1 := by
    rw [natBits_length]; simp [logParam]
  have hk_len : (natBits (logParam m)).length ≤ logParam m := natBits_length_le _
  have h1 := (ComputesWithin.id' emptyOracle (natBits m)).mono
    (show (natBits m).length + 1 ≤ logParam m + 2 by omega)
  have h2 := (ComputesWithin.const' emptyOracle [true] (natBits m)).mono (by simp : [true].length + 1 ≤ 2)
  have hadd : ComputesWithin emptyOracle (.binOp (.natOp .add) (.unOp .id) (.const [true]))
      (natBits m) (natBits (m + 1)) (2 * logParam m + 10) := by
    have hev : evalBinPrim (.natOp .add) (natBits m) [true] = natBits (m + 1) := by
      simp [evalBinPrim, evalRegOp, bitsToNat]
    rw [← hev]; exact ComputesWithin.binOp (op := .natOp .add) h1 h2 (by rw [hev, hm1_len]; omega)
  have hev2 : evalBinPrim (.natOp .log2) (natBits (m + 1)) [] = natBits (logParam m) := by
    simp [evalBinPrim, evalRegOp, logParam]
  rw [← hev2]
  exact ComputesWithin.binOp (op := .natOp .log2) hadd
    ((ComputesWithin.const' emptyOracle [] (natBits m)).mono (by simp : [].length + 1 ≤ 1))
    (by rw [hev2]; omega)

private theorem progPathLen_computes (m : Nat) :
    ComputesWithin emptyOracle progPathLen (natBits m) (natBits (pathLen m))
      (20 * logParam m + 4 * pathLen m + 100) := by
  set k := logParam m
  have hk := progLogParam_computes m
  have hsq_len : (natBits (k * k)).length ≤ k ^ 2 := by
    simpa [pow_two] using natBits_length_le (k * k)
  have h3k_len : (natBits (3 * k)).length ≤ 3 * k := natBits_length_le (3 * k)
  have hpl_len : (natBits (pathLen m)).length ≤ pathLen m := natBits_length_le _
  have hsq : ComputesWithin emptyOracle (.binOp (.natOp .mul) progLogParam progLogParam)
      (natBits m) (natBits (k * k)) (8 * k + k ^ 2 + 45) := by
    have hev : evalBinPrim (.natOp .mul) (natBits k) (natBits k) = natBits (k * k) := by
      simp [evalBinPrim, evalRegOp]
    rw [← hev]; exact ComputesWithin.binOp (op := .natOp .mul) hk hk (by rw [hev]; omega)
  have h3k : ComputesWithin emptyOracle (.binOp (.natOp .mul) (.const [true, true]) progLogParam)
      (natBits m) (natBits (3 * k)) (7 * k + 30) := by
    have hev : evalBinPrim (.natOp .mul) [true, true] (natBits k) = natBits (3 * k) := by
      simp [evalBinPrim, evalRegOp, bitsToNat]
    rw [← hev]
    exact ComputesWithin.binOp (op := .natOp .mul)
      (ComputesWithin.const' emptyOracle [true, true] (natBits m))
      hk (by rw [hev]; simp only [List.length_cons, List.length_nil]; omega)
  have hsum1 : ComputesWithin emptyOracle
      (.binOp (.natOp .add) (.binOp (.natOp .mul) progLogParam progLogParam)
        (.binOp (.natOp .mul) (.const [true, true]) progLogParam))
      (natBits m) (natBits (k * k + 3 * k)) (15 * k + 2 * pathLen m + 80) := by
    have hev : evalBinPrim (.natOp .add) (natBits (k * k)) (natBits (3 * k)) =
        natBits (k * k + 3 * k) := by simp [evalBinPrim, evalRegOp]
    have hpl : pathLen m = k ^ 2 + 3 * k + 4 := rfl
    have hlen : (natBits (k * k + 3 * k)).length ≤ pathLen m := by
      have := natBits_length_le (k * k + 3 * k); have : k * k = k ^ 2 := (pow_two k).symm; omega
    rw [← hev]; exact ComputesWithin.binOp (op := .natOp .add) hsq h3k (by rw [hev]; omega)
  have hev2 : evalBinPrim (.natOp .add) (natBits (k * k + 3 * k)) [false, false, true] =
      natBits (pathLen m) := by
    have hpl : k * k + 3 * k + 4 = pathLen m := by unfold pathLen; rw [pow_two]
    simp [evalBinPrim, evalRegOp, bitsToNat, hpl]
  rw [← hev2]
  exact ComputesWithin.binOp (op := .natOp .add) hsum1
    (ComputesWithin.const' emptyOracle [false, false, true] (natBits m))
    (by rw [hev2]; simp only [List.length_cons, List.length_nil]; omega)

private theorem progStepCap_computes (m : Nat) :
    ComputesWithin emptyOracle progStepCap (natBits m) (natBits (stepCap m))
      (8 * logParam m + 2 * logParam m ^ 2 + 60) := by
  set k := logParam m
  have hk := progLogParam_computes m
  have hsq_len : (natBits (k ^ 2)).length ≤ k ^ 2 := natBits_length_le (k ^ 2)
  have hsq : ComputesWithin emptyOracle (.binOp (.natOp .mul) progLogParam progLogParam)
      (natBits m) (natBits (k ^ 2)) (8 * k + k ^ 2 + 45) := by
    have hev : evalBinPrim (.natOp .mul) (natBits k) (natBits k) = natBits (k ^ 2) := by
      simp [evalBinPrim, evalRegOp, pow_two]
    rw [← hev]; exact ComputesWithin.binOp (op := .natOp .mul) hk hk (by rw [hev]; omega)
  simpa [progStepCap, stepCap] using ComputesWithin.pow2' hsq (B := 8 * k + 2 * k ^ 2 + 60) (by omega)

private theorem progNotTag1Match_computes (m : Nat) (p q : Word) :
    ComputesWithin emptyOracle progNotTag1Match (pairWord (pairWord (natBits m) p) q)
      (boolToWord (!(isTag1Match m p q)))
      (16 * (natBits m).length + 16 * p.length + 24 * q.length + 80) := by
  set ctx := pairWord (natBits m) p
  set x := pairWord ctx q
  let pCtx := BSTProg.unOp .unpairFst
  let pM := BSTProg.comp (.unOp .unpairFst) pCtx
  let pP := BSTProg.comp (.unOp .unpairSnd) pCtx
  let pQ := BSTProg.unOp .unpairSnd
  let pQ1 := BSTProg.comp (.unOp .unpairFst) pQ
  let pQ2 := BSTProg.comp (.unOp .unpairSnd) pQ
  let pZ := BSTProg.comp (.unOp .unpairFst) pQ2
  let pW := BSTProg.comp (.unOp .unpairSnd) pQ2
  have hCtx : ComputesWithin emptyOracle pCtx x ctx (ctx.length + 1) :=
    ComputesWithin.unpairFst' emptyOracle ctx q
  have hM : ComputesWithin emptyOracle pM x (natBits m) (ctx.length + (natBits m).length + 3) :=
    ComputesWithin.comp hCtx (ComputesWithin.unpairFst' emptyOracle (natBits m) p) (by omega)
  have hP : ComputesWithin emptyOracle pP x p (ctx.length + p.length + 3) :=
    ComputesWithin.comp hCtx (ComputesWithin.unpairSnd' emptyOracle (natBits m) p) (by omega)
  have hQ : ComputesWithin emptyOracle pQ x q (q.length + 1) :=
    ComputesWithin.unpairSnd' emptyOracle ctx q
  have hQ_isP := ComputesWithin.comp hQ (ComputesWithin.isPair' emptyOracle q)
    (B := q.length + 4) (by omega)
  set q1 := evalUnPrim .unpairFst q
  set q2 := evalUnPrim .unpairSnd q
  have hq1_le : q1.length ≤ q.length := by
    dsimp [q1, evalUnPrim]; cases h : unpairWord q with
    | none => simp
    | some r => have hs := unpairWord_sound h; rw [hs, pairWord_length]; simp; omega
  have hq2_le : q2.length ≤ q.length := by
    dsimp [q2, evalUnPrim]; cases h : unpairWord q with
    | none => simp
    | some r => have hs := unpairWord_sound h; rw [hs, pairWord_length]; simp; omega
  have hQ1 : ComputesWithin emptyOracle pQ1 x q1 (2 * q.length + 3) :=
    ComputesWithin.comp hQ (ComputesWithin.unOp emptyOracle .unpairFst q (B := q.length + 1)
      (by change q1.length + 1 ≤ q.length + 1; omega)) (by omega)
  have hQ2 : ComputesWithin emptyOracle pQ2 x q2 (2 * q.length + 3) :=
    ComputesWithin.comp hQ (ComputesWithin.unOp emptyOracle .unpairSnd q (B := q.length + 1)
      (by change q2.length + 1 ≤ q.length + 1; omega)) (by omega)
  have hEq1 := ComputesWithin.eqWord' hQ1 (ComputesWithin.const' emptyOracle [true] x)
    (B := 2 * q.length + 8) (by simp)
  have hQ2_isP := ComputesWithin.comp hQ2 (ComputesWithin.isPair' emptyOracle q2)
    (B := 2 * q.length + 6) (by omega)
  set z := evalUnPrim .unpairFst q2
  set w := evalUnPrim .unpairSnd q2
  have hz_le : z.length ≤ q.length := by
    have : z.length ≤ q2.length := by
      dsimp [z, evalUnPrim]; cases h : unpairWord q2 with
      | none => simp
      | some r => have hs := unpairWord_sound h; rw [hs, pairWord_length]; simp; omega
    omega
  have hw_le : w.length ≤ q.length := by
    have : w.length ≤ q2.length := by
      dsimp [w, evalUnPrim]; cases h : unpairWord q2 with
      | none => simp
      | some r => have hs := unpairWord_sound h; rw [hs, pairWord_length]; simp; omega
    omega
  have hZ : ComputesWithin emptyOracle pZ x z (3 * q.length + 5) :=
    ComputesWithin.comp hQ2 (ComputesWithin.unOp emptyOracle .unpairFst q2 (B := q.length + 1)
      (by change z.length + 1 ≤ q.length + 1; omega)) (by omega)
  have hW : ComputesWithin emptyOracle pW x w (3 * q.length + 5) :=
    ComputesWithin.comp hQ2 (ComputesWithin.unOp emptyOracle .unpairSnd q2 (B := q.length + 1)
      (by change w.length + 1 ≤ q.length + 1; omega)) (by omega)
  have hZlen := ComputesWithin.comp hZ
    ((ComputesWithin.lenBits' emptyOracle z).mono (by omega : z.length + 1 ≤ q.length + 1))
    (B := 4 * q.length + 7) (by omega)
  have hEqM := ComputesWithin.eqWord' hZlen hM
    (B := ctx.length + (natBits m).length + 4 * q.length + 14) (by omega)
  have hEqP := ComputesWithin.eqWord' hW hP
    (B := ctx.length + p.length + 3 * q.length + 12) (by omega)
  have hAnd4 := ComputesWithin.and hEqM hEqP
    (B := 2 * ctx.length + (natBits m).length + p.length + 7 * q.length + 32) (by omega)
  have hAnd3 := ComputesWithin.and hQ2_isP hAnd4
    (B := 2 * ctx.length + (natBits m).length + p.length + 9 * q.length + 44) (by omega)
  have hAnd2 := ComputesWithin.and hEq1 hAnd3
    (B := 2 * ctx.length + (natBits m).length + p.length + 11 * q.length + 58) (by omega)
  have hAnd1 := ComputesWithin.and hQ_isP hAnd2
    (B := 2 * ctx.length + (natBits m).length + p.length + 12 * q.length + 68) (by omega)
  have hEqMatch :
      ((unpairWord q).isSome &&
        (decide (q1 = [true]) &&
          ((unpairWord q2).isSome &&
            (decide (natBits z.length = natBits m) && decide (w = p))))) = isTag1Match m p q := by
    unfold isTag1Match
    cases h1 : unpairWord q with
    | none => simp
    | some r1 =>
      rcases r1 with ⟨t, rest⟩
      have hq1_eq : q1 = t := by simp [q1, evalUnPrim, h1]
      have hq2_eq : q2 = rest := by simp [q2, evalUnPrim, h1]
      rw [hq1_eq]
      cases t with
      | nil => simp
      | cons b bs =>
        cases b with
        | false => simp
        | true =>
          cases bs with
          | cons _ _ => simp
          | nil =>
            simp only [Option.isSome_some, decide_true, Bool.true_and, hq2_eq]
            cases h2 : unpairWord rest with
            | none => simp
            | some r2 =>
              rcases r2 with ⟨z0, w0⟩
              have hz_eq : z = z0 := by simp [z, evalUnPrim, hq2_eq, h2]
              have hw_eq : w = w0 := by simp [w, evalUnPrim, hq2_eq, h2]
              have hnb : decide (natBits z0.length = natBits m) = decide (z0.length = m) := by
                by_cases hzm : z0.length = m
                · simp [hzm]
                · have hne : natBits z0.length ≠ natBits m := fun heq => hzm (natBits_injective heq)
                  simp [hzm, hne]
              simp [hz_eq, hw_eq, hnb]
  simp only [wordToBool_boolToWord, hEqMatch] at hAnd1
  have hNot := ComputesWithin.comp hAnd1
    (ComputesWithin.notBool' emptyOracle (boolToWord (isTag1Match m p q)))
    (B := 16 * (natBits m).length + 16 * p.length + 24 * q.length + 80) (by
      have hcl : ctx.length = 2 * (natBits m).length + p.length + 1 := pairWord_length _ _
      omega)
  simpa [progNotTag1Match, wordToBool_boolToWord] using hNot

private theorem all_not_eq_not_any (f : Word → Bool) (ws : List Word) :
    (!((ws.map (fun q => !(f q))).all (· = true))) = ws.any f := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.all_cons, List.any_cons]
    cases hfw : f w
    · simpa [hfw] using ih
    · simp

private theorem pathLen_le_pow2 (m : Nat) : pathLen m ≤ 2 ^ (logParam m + 4) := by
  set k := logParam m
  have hsq : (k + 4) ^ 2 = k * k + 8 * k + 16 := by
    rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h1 : pathLen m ≤ (k + 4) ^ 2 := by unfold pathLen; rw [hsq, pow_two]; dsimp [k]; omega
  exact le_trans h1 (sq_le_two_pow (by omega))

private theorem progIsForbidden_computes (m : Nat) (p : Word) (hp : p.length = pathLen m) :
    ComputesWithin emptyOracle progIsForbidden (pairWord (natBits m) p)
      (boolToWord (isForbidden m p))
      (2 ^ (2 * logParam m ^ 2 + 6 * logParam m + 28)) := by
  set k := logParam m
  set ctx := pairWord (natBits m) p
  have hm_len : (natBits m).length ≤ k + 1 := by
    rw [natBits_length]; exact natBitsLen_le_log_succ m
  have hm_lt : m + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (m + 1)
  have hkm_lt : k * (m + 1) < 2 ^ (2 * k + 1) := by
    have hk2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h1' : k * (m + 1) < 2 ^ k * 2 ^ (k + 1) :=
      Nat.mul_lt_mul_of_lt_of_le' hk2 (Nat.le_of_lt hm_lt) (Nat.succ_pos m)
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega] at h1'
    exact h1'
  have hpl_le : pathLen m ≤ 2 ^ (k + 4) := pathLen_le_pow2 m
  have hctx_len : ctx.length ≤ 2 * k + pathLen m + 3 := by
    rw [pairWord_length, hp]; omega
  have hM : ComputesWithin emptyOracle (.unOp .unpairFst) ctx (natBits m) (k + 2) :=
    (ComputesWithin.unpairFst' emptyOracle (natBits m) p).mono (by omega)
  have hCnt : ComputesWithin emptyOracle
      (.binOp (.natOp .mul) (.comp progLogParam (.unOp .unpairFst))
        (.binOp (.natOp .add) (.unOp .unpairFst) (.const [true])))
      ctx (natBits (k * (m + 1))) (10 * k + 40) := by
    have h1 := ComputesWithin.comp hM (progLogParam_computes m) (B := 5 * k + 24) (by omega)
    have h2 : ComputesWithin emptyOracle (.binOp (.natOp .add) (.unOp .unpairFst) (.const [true]))
        ctx (natBits (m + 1)) (2 * k + 10) := by
      have hev : evalBinPrim (.natOp .add) (natBits m) [true] = natBits (m + 1) := by
        simp [evalBinPrim, evalRegOp, bitsToNat]
      have hl : (natBits (m + 1)).length = k + 1 := by rw [natBits_length]; simp [k, logParam]
      rw [← hev]
      exact ComputesWithin.binOp (op := .natOp .add) hM
        (ComputesWithin.const' emptyOracle [true] ctx)
        (by rw [hev, hl]; simp only [List.length_singleton]; omega)
    have hev : evalBinPrim (.natOp .mul) (natBits k) (natBits (m + 1)) = natBits (k * (m + 1)) := by
      simp [evalBinPrim, evalRegOp]
    have hlen : (natBits (k * (m + 1))).length ≤ 2 * k + 2 := by
      rw [natBits_length]
      have hle := natBitsLen_le_log_succ (k * (m + 1))
      have hlog : Nat.log 2 (k * (m + 1) + 1) ≤ 2 * k + 1 := by
        have := Nat.log_mono_right (b := 2) (show k * (m + 1) + 1 ≤ 2 ^ (2 * k + 1) by omega)
        rwa [Nat.log_pow (by omega : 1 < 2)] at this
      omega
    rw [← hev]; exact ComputesWithin.binOp (op := .natOp .mul) h1 h2 (by rw [hev]; omega)
  have hStep : ∀ ej < k * (m + 1),
      ComputesWithin emptyOracle progForbiddenStep
        (pairWord (pairWord ctx (natBits ej)) (boolToWord (isForbiddenLoop m p ej)))
        (boolToWord (isForbiddenLoop m p (ej + 1)))
        (2 ^ (2 * k ^ 2 + 4 * k + 24)) ∧
      (boolToWord (isForbiddenLoop m p (ej + 1))).length ≤ 1 := by
    intro ej hej
    refine ⟨?_, boolToWord_length_le _⟩
    set accW := boolToWord (isForbiddenLoop m p ej)
    set inp := pairWord (pairWord ctx (natBits ej)) accW
    let pOuter := BSTProg.unOp .unpairFst
    let pCtx := BSTProg.comp (.unOp .unpairFst) pOuter
    let pM := BSTProg.comp (.unOp .unpairFst) pCtx
    let pEJ := BSTProg.comp (.unOp .unpairSnd) pOuter
    let pAcc := BSTProg.unOp .unpairSnd
    let pM1 := BSTProg.binOp (.natOp .add) pM (.const [true])
    let pE := BSTProg.binOp (.natOp .div) pEJ pM1
    let pJ := BSTProg.binOp (.natOp .mod) pEJ pM1
    let pCode := BSTProg.comp (.unOp .natUnpairFst) pE
    let pBud := BSTProg.comp progStepCap pM
    let pOnesJ := BSTProg.comp (.unOp .onesOfNat) pJ
    let pRaw := BSTProg.comp .evalUnivPure (.binOp .pair pCode (.binOp .pair pBud pOnesJ))
    let pHits := BSTProg.comp (.mapWordList progNotTag1Match) (.binOp .pair pCtx pRaw)
    let pFound := BSTProg.comp (.unOp .notBool) (.comp (.unOp .isAllTrue) pHits)
    have hAcc : ComputesWithin emptyOracle pAcc inp accW 2 :=
      (ComputesWithin.unpairSnd' emptyOracle _ accW).mono (by
        have : accW.length ≤ 1 := boolToWord_length_le _; omega)
    have h16_le : 16 ≤ 2 ^ (2 * k ^ 2 + 4 * k + 23) :=
      le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
    apply ComputesWithin.cond hAcc (B₁ := 2 ^ (2 * k ^ 2 + 4 * k + 23)) _ (by
      have hp24 : 2 ^ (2 * k ^ 2 + 4 * k + 24) = 2 ^ (2 * k ^ 2 + 4 * k + 23) * 2 :=
        pow_succ 2 (2 * k ^ 2 + 4 * k + 23)
      omega)
    cases hloop : isForbiddenLoop m p ej with
    | true =>
      simp only [accW, isForbiddenLoop, hloop, Bool.true_or, boolToWord]
      exact (ComputesWithin.const' emptyOracle [true] inp).mono (by simp; omega)
    | false =>
      simp only [accW, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte, isForbiddenLoop,
        hloop, Bool.false_or]
      have hej_len : (natBits ej).length ≤ 2 * k + 2 := by
        rw [natBits_length]
        have hle := natBitsLen_le_log_succ ej
        have hlog : Nat.log 2 (ej + 1) < 2 * k + 1 :=
          (Nat.log_lt_iff_lt_pow (by omega) (Nat.succ_ne_zero _)).mpr (by omega)
        omega
      have hOuter : ComputesWithin emptyOracle pOuter inp (pairWord ctx (natBits ej))
          (2 * ctx.length + 2 * k + 5) :=
        (ComputesWithin.unpairFst' emptyOracle _ accW).mono (by rw [pairWord_length]; omega)
      have hCtx' : ComputesWithin emptyOracle pCtx inp ctx (3 * ctx.length + 2 * k + 8) :=
        ComputesWithin.comp hOuter (ComputesWithin.unpairFst' emptyOracle ctx (natBits ej)) (by omega)
      have hM' : ComputesWithin emptyOracle pM inp (natBits m) (3 * ctx.length + 3 * k + 12) :=
        ComputesWithin.comp hCtx' hM (by omega)
      have hEJ' : ComputesWithin emptyOracle pEJ inp (natBits ej) (2 * ctx.length + 4 * k + 10) :=
        ComputesWithin.comp hOuter
          ((ComputesWithin.unpairSnd' emptyOracle ctx (natBits ej)).mono
            (by omega : (natBits ej).length + 1 ≤ 2 * k + 3)) (by omega)
      have hM1 : ComputesWithin emptyOracle pM1 inp (natBits (m + 1)) (3 * ctx.length + 4 * k + 18) := by
        have hev : evalBinPrim (.natOp .add) (natBits m) [true] = natBits (m + 1) := by
          simp [evalBinPrim, evalRegOp, bitsToNat]
        have hl : (natBits (m + 1)).length = k + 1 := by rw [natBits_length]; simp [k, logParam]
        rw [← hev]
        exact ComputesWithin.binOp (op := .natOp .add) hM'
          (ComputesWithin.const' emptyOracle [true] inp)
          (by rw [hev, hl]; simp only [List.length_singleton]; omega)
      set e := ej / (m + 1)
      set j := ej % (m + 1)
      have he_lt : e < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj_le : j ≤ m := Nat.le_of_lt_succ (Nat.mod_lt ej (Nat.succ_pos m))
      have he_len : (natBits e).length ≤ k := le_trans (natBits_length_le e) (Nat.le_of_lt he_lt)
      have hj_len : (natBits j).length ≤ k + 1 := by
        rw [natBits_length]
        exact le_trans (natBitsLen_le_log_succ j)
          (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)
      have hE : ComputesWithin emptyOracle pE inp (natBits e) (5 * ctx.length + 9 * k + 32) := by
        have hev : evalBinPrim (.natOp .div) (natBits ej) (natBits (m + 1)) = natBits e := by
          simp [evalBinPrim, evalRegOp, e]
        rw [← hev]; exact ComputesWithin.binOp (op := .natOp .div) hEJ' hM1 (by rw [hev]; omega)
      have hJ : ComputesWithin emptyOracle pJ inp (natBits j) (5 * ctx.length + 9 * k + 32) := by
        have hev : evalBinPrim (.natOp .mod) (natBits ej) (natBits (m + 1)) = natBits j := by
          simp [evalBinPrim, evalRegOp, j]
        rw [← hev]; exact ComputesWithin.binOp (op := .natOp .mod) hEJ' hM1 (by rw [hev]; omega)
      have hcode_len : (natBits (Nat.unpair e).1).length ≤ k :=
        le_trans (natBits_length_le _) (le_trans (Nat.unpair_left_le e) (Nat.le_of_lt he_lt))
      have hCode : ComputesWithin emptyOracle pCode inp (natBits (Nat.unpair e).1)
          (5 * ctx.length + 10 * k + 36) := by
        have h1 : ComputesWithin emptyOracle (.unOp .natUnpairFst) (natBits e)
            (natBits (Nat.unpair e).1) (k + 2) := by
          simpa [evalUnPrim] using ComputesWithin.unOp emptyOracle .natUnpairFst (natBits e)
            (B := k + 2) (by simp only [evalUnPrim, bitsToNat_natBits]; omega)
        exact ComputesWithin.comp hE h1 (by omega)
      have hBud : ComputesWithin emptyOracle pBud inp (natBits (stepCap m))
          (3 * ctx.length + 11 * k + 2 * k ^ 2 + 74) :=
        ComputesWithin.comp hM' (progStepCap_computes m) (by dsimp [k]; omega)
      have hOnesJ : ComputesWithin emptyOracle pOnesJ inp (List.replicate j true)
          (5 * ctx.length + 9 * k + m + 36) :=
        ComputesWithin.comp hJ ((ComputesWithin.onesOfNat' emptyOracle j).mono (by omega : j + 1 ≤ m + 1))
          (by omega)
      have hsc_len : (natBits (stepCap m)).length = k ^ 2 + 1 := natBits_pow2_len (logParam m ^ 2)
      have hPair2 := ComputesWithin.pair' hBud hOnesJ
        (B := 8 * ctx.length + 20 * k + 4 * k ^ 2 + 2 * m + 120)
        (by rw [hsc_len, List.length_replicate]; omega)
      have hArg := ComputesWithin.pair' hCode hPair2
        (B := 13 * ctx.length + 32 * k + 6 * k ^ 2 + 3 * m + 170)
        (by rw [pairWord_length (natBits (stepCap m)), hsc_len, List.length_replicate]; omega)
      set raw := genRawFor e j (stepCap m)
      have hraw_len : raw.length ≤ m + stepCap m :=
        le_trans (genRawFor_length_le e j (stepCap m)) (by omega)
      have hRaw : ComputesWithin emptyOracle pRaw inp raw
          (13 * ctx.length + 32 * k + 6 * k ^ 2 + 3 * m + stepCap m + 175) := by
        have hu := ComputesWithin.evalUnivPure emptyOracle (natBits (Nat.unpair e).1)
          (natBits (stepCap m)) (List.replicate j true) (B := stepCap m + 1) (by simp)
        simpa [pRaw, raw, genRawFor] using ComputesWithin.comp hArg hu (by omega)
      have hPairRaw := ComputesWithin.pair' hCtx' hRaw
        (B := 18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m + 190) (by omega)
      set Bq := 16 * (k + 1) + 16 * pathLen m + 24 * (m + stepCap m) + 80
      have hMap : ComputesWithin emptyOracle (.mapWordList progNotTag1Match) (pairWord ctx raw)
          ((decodeWordList raw).map (fun q => !(isTag1Match m p q)))
          ((m + stepCap m) * (Bq + 1) + 2) := by
        have hm := ComputesWithin.mapWordList (O := emptyOracle) (Pm := progNotTag1Match)
          (ctx := ctx) (raw := raw) (ansF := fun q => boolToWord (!(isTag1Match m p q)))
          (Bq := Bq) (B := (m + stepCap m) * (Bq + 1) + 2)
          (fun q hq => by
            have hql : q.length ≤ m + stepCap m := le_trans (mem_decodeWordList_length_le hq) hraw_len
            exact (progNotTag1Match_computes m p q).mono (by omega))
          (by
            have hdl : (decodeWordList raw).length ≤ m + stepCap m :=
              le_trans (decodeWordList_length_le raw) hraw_len
            have := Nat.mul_le_mul_right (Bq + 1) hdl; omega)
        simpa [wordToBool_boolToWord] using hm
      have hHits : ComputesWithin emptyOracle pHits inp
          ((decodeWordList raw).map (fun q => !(isTag1Match m p q)))
          (18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m +
            (m + stepCap m) * (Bq + 1) + 195) :=
        ComputesWithin.comp hPairRaw hMap (by omega)
      have hAll := ComputesWithin.comp hHits (ComputesWithin.isAllTrue' emptyOracle _)
        (B := 18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m +
          (m + stepCap m) * (Bq + 1) + 200) (by omega)
      have hFound : ComputesWithin emptyOracle pFound inp (boolToWord (isForbiddenAt m p ej))
          (18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m +
            (m + stepCap m) * (Bq + 1) + 205) := by
        have h1 := ComputesWithin.comp hAll (ComputesWithin.notBool' emptyOracle _)
          (B := 18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m +
            (m + stepCap m) * (Bq + 1) + 205) (by omega)
        rw [wordToBool_boolToWord, all_not_eq_not_any] at h1
        simpa [pFound, isForbiddenAt, raw, e, j] using h1
      have hbound : 18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m +
          (m + stepCap m) * (Bq + 1) + 205 ≤ 2 ^ (2 * k ^ 2 + 4 * k + 23) := by
        set E := k ^ 2 + k + 4
        have hM1 : m ≤ 2 ^ E :=
          le_trans (by omega : m ≤ 2 ^ (k + 1)) (Nat.pow_le_pow_right (by omega) (by omega))
        have hSC1 : stepCap m ≤ 2 ^ E := by
          unfold stepCap; exact Nat.pow_le_pow_right (by omega) (by dsimp [E, k]; omega)
        have hPL1 : pathLen m ≤ 2 ^ E :=
          le_trans hpl_le (Nat.pow_le_pow_right (by omega) (by omega))
        have hK1 : k ≤ 2 ^ E :=
          le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
        have hK2 : k ^ 2 ≤ 2 ^ E := by unfold pathLen at hPL1; dsimp [k] at hPL1 ⊢; omega
        have h1_le : 1 ≤ 2 ^ E := Nat.one_le_two_pow
        have hprod1 : (m + stepCap m) * (Bq + 1) ≤ (2 * 2 ^ E) * (200 * 2 ^ E) :=
          Nat.mul_le_mul (by omega) (by dsimp [Bq]; omega)
        have hprod2 : (2 * 2 ^ E) * (200 * 2 ^ E) = 400 * 2 ^ (2 * k ^ 2 + 2 * k + 8) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ E) 200 (2 ^ E), ← Nat.mul_assoc, ← pow_add,
            show E + E = 2 * k ^ 2 + 2 * k + 8 by omega]
        have hpre : 18 * ctx.length + 34 * k + 6 * k ^ 2 + 4 * m + 2 * stepCap m + 205 ≤
            400 * 2 ^ (2 * k ^ 2 + 2 * k + 8) := by
          have hm : 400 * 2 ^ E ≤ 400 * 2 ^ (2 * k ^ 2 + 2 * k + 8) :=
            Nat.mul_le_mul_left 400 (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        have h800 : 800 * 2 ^ (2 * k ^ 2 + 2 * k + 8) ≤ 2 ^ (2 * k ^ 2 + 4 * k + 23) := by
          have hmul := Nat.mul_le_mul_right (2 ^ (2 * k ^ 2 + 2 * k + 8)) (by decide : 800 ≤ 2 ^ 10)
          rw [← pow_add] at hmul
          exact le_trans hmul (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      exact hFound.mono hbound
  have hFold := ComputesWithin.foldRange (O := emptyOracle)
    (fun i => boolToWord (isForbiddenLoop m p i))
    hCnt (ComputesWithin.const' emptyOracle [] ctx)
    rfl (by simpa using hStep)
    (B := 2 ^ (2 * k ^ 2 + 6 * k + 28)) (by
      have hst : 2 ^ (2 * k ^ 2 + 4 * k + 24) + 1 + 1 ≤ 2 ^ (2 * k ^ 2 + 4 * k + 25) := by
        have h1 : 2 ≤ 2 ^ (2 * k ^ 2 + 4 * k + 24) :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        have hd : 2 ^ (2 * k ^ 2 + 4 * k + 24) + 2 ^ (2 * k ^ 2 + 4 * k + 24) =
            2 ^ (2 * k ^ 2 + 4 * k + 25) := nat_pow2_double (2 * k ^ 2 + 4 * k + 24)
        omega
      have hprod : k * (m + 1) * (2 ^ (2 * k ^ 2 + 4 * k + 24) + 1 + 1) ≤
          2 ^ (2 * k ^ 2 + 6 * k + 26) := by
        have hm := Nat.mul_le_mul (Nat.le_of_lt hkm_lt) hst
        rw [← pow_add] at hm
        exact le_trans hm (by rw [show 2 * k + 1 + (2 * k ^ 2 + 4 * k + 25) = 2 * k ^ 2 + 6 * k + 26 by omega])
      have hlin : 10 * k + 40 + 1 + 2 ≤ 2 ^ (2 * k ^ 2 + 6 * k + 26) :=
        le_trans (lin_add_le_pow2_shift k (by decide : 10 + 43 ≤ 2 ^ 6))
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hsum : 2 ^ (2 * k ^ 2 + 6 * k + 26) + 2 ^ (2 * k ^ 2 + 6 * k + 26) ≤
          2 ^ (2 * k ^ 2 + 6 * k + 28) := by
        have hd : 2 ^ (2 * k ^ 2 + 6 * k + 26) + 2 ^ (2 * k ^ 2 + 6 * k + 26) =
            2 ^ (2 * k ^ 2 + 6 * k + 27) := nat_pow2_double (2 * k ^ 2 + 6 * k + 26)
        have h2 := Nat.pow_le_pow_right (by omega : 0 < 2)
          (show 2 * k ^ 2 + 6 * k + 27 ≤ 2 * k ^ 2 + 6 * k + 28 by omega)
        omega
      simp only [bitsToNat_natBits, List.length_nil]; omega)
  simpa [progIsForbidden, isForbidden] using hFold

/-- Uniform quasipolynomial fuel certificate for `secretPathProg`: on `natBits m`, computes
`secretPath m` within `spTime m = 2 ^ (4 * k(m)² + 12 * k(m) + 40)` fuel. -/
theorem secretPathProg_computes (m : Nat) :
    ComputesWithin emptyOracle secretPathProg (natBits m) (secretPath m) (spTime m) := by
  set k := logParam m
  have hm_len : (natBits m).length ≤ k + 1 := by
    rw [natBits_length]; exact natBitsLen_le_log_succ m
  have hpl_le : pathLen m ≤ 2 ^ (k + 4) := pathLen_le_pow2 m
  have hCnt := ComputesWithin.pow2' (progPathLen_computes m)
    (B := 20 * k + 5 * pathLen m + 110) (by omega)
  let encOpt : Option Word → Word
    | none => []
    | some p => pairWord [true] p
  have hStep : ∀ i < 2 ^ pathLen m,
      ComputesWithin emptyOracle progFindSecretStep
        (pairWord (pairWord (natBits m) (natBits i)) (encOpt (findSecretLoop m i)))
        (encOpt (findSecretLoop m (i + 1)))
        (2 ^ (2 * k ^ 2 + 6 * k + 30)) ∧
      (encOpt (findSecretLoop m (i + 1))).length ≤ pathLen m + 3 := by
    intro i hi
    have hacc_len : ∀ o : Option Word, (∀ p, o = some p → p.length = pathLen m) →
        (encOpt o).length ≤ pathLen m + 3 := by
      intro o ho; cases o with
      | none => simp [encOpt]
      | some p => simp only [encOpt, pairWord_length, ho p rfl, List.length_singleton]; omega
    refine ⟨?_, hacc_len _ (fun p hp => (findSecretLoop_sound m (i + 1) hp).1)⟩
    set accW := encOpt (findSecretLoop m i)
    set inp := pairWord (pairWord (natBits m) (natBits i)) accW
    let pOuter := BSTProg.unOp .unpairFst
    let pM := BSTProg.comp (.unOp .unpairFst) pOuter
    let pI := BSTProg.comp (.unOp .unpairSnd) pOuter
    let pAcc := BSTProg.unOp .unpairSnd
    let pCand := BSTProg.binOp .toFixedBits (.comp progPathLen pM) pI
    let pCheck := BSTProg.comp progIsForbidden (.binOp .pair pM pCand)
    have hacc_le : accW.length ≤ pathLen m + 3 :=
      hacc_len _ (fun p hp => (findSecretLoop_sound m i hp).1)
    have hAcc : ComputesWithin emptyOracle pAcc inp accW (pathLen m + 4) :=
      (ComputesWithin.unpairSnd' emptyOracle _ accW).mono (by omega)
    have hIsP := ComputesWithin.comp hAcc (ComputesWithin.isPair' emptyOracle accW)
      (B := pathLen m + 7) (by omega)
    have hpl_small28 : pathLen m + 10 ≤ 2 ^ (2 * k ^ 2 + 6 * k + 29) := by
      have a : 2 ^ (k + 4) ≤ 2 ^ (2 * k ^ 2 + 6 * k + 28) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have b : 10 ≤ 2 ^ (2 * k ^ 2 + 6 * k + 28) :=
        le_trans (by decide : 10 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [pow_succ]; omega
    apply ComputesWithin.cond hIsP (B₁ := 2 ^ (2 * k ^ 2 + 6 * k + 29)) _ (by
      have hp30 : 2 ^ (2 * k ^ 2 + 6 * k + 30) = 2 ^ (2 * k ^ 2 + 6 * k + 29) * 2 :=
        pow_succ 2 (2 * k ^ 2 + 6 * k + 29)
      omega)
    cases hloop : findSecretLoop m i with
    | some p =>
      have hu : (unpairWord accW).isSome = true := by simp [accW, hloop, encOpt]
      have hacc_eq : accW = encOpt (some p) := by simp [accW, hloop]
      simp only [hu, wordToBool_boolToWord, ↓reduceIte, findSecretLoop, hloop]
      rw [← hacc_eq]
      exact hAcc.mono (by omega)
    | none =>
      have hu : (unpairWord accW).isSome = false := by
        simp [accW, hloop, encOpt, unpairWord, OracleCircuit.parseUnary]
      simp only [hu, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte, findSecretLoop, hloop]
      have hi_len : (natBits i).length ≤ pathLen m := by
        rw [natBits_length]; unfold natBitsLen; split_ifs with h0
        · omega
        · have := (Nat.log_lt_iff_lt_pow (by omega) h0).mpr hi; omega
      have hOuter : ComputesWithin emptyOracle pOuter inp (pairWord (natBits m) (natBits i))
          (2 * k + pathLen m + 5) :=
        (ComputesWithin.unpairFst' emptyOracle _ accW).mono (by rw [pairWord_length]; omega)
      have hM' : ComputesWithin emptyOracle pM inp (natBits m) (3 * k + pathLen m + 8) :=
        ComputesWithin.comp hOuter
          ((ComputesWithin.unpairFst' emptyOracle (natBits m) (natBits i)).mono (B₂ := k + 2) (by omega)) (by omega)
      have hI' : ComputesWithin emptyOracle pI inp (natBits i) (2 * k + 2 * pathLen m + 8) :=
        ComputesWithin.comp hOuter
          ((ComputesWithin.unpairSnd' emptyOracle (natBits m) (natBits i)).mono
            (B₂ := pathLen m + 1) (by omega)) (by omega)
      have hPL' := ComputesWithin.comp hM' (progPathLen_computes m)
        (B := 23 * k + 5 * pathLen m + 110) (by omega)
      set cand := toFixedBits (pathLen m) i
      have hCand : ComputesWithin emptyOracle pCand inp cand (25 * k + 8 * pathLen m + 125) := by
        have hev : evalBinPrim .toFixedBits (natBits (pathLen m)) (natBits i) = cand := by
          simp [evalBinPrim, cand]
        rw [← hev]
        exact ComputesWithin.binOp (op := .toFixedBits) hPL' hI'
          (by rw [hev, toFixedBits_length]; omega)
      have hPairC := ComputesWithin.pair' hM' hCand (B := 30 * k + 10 * pathLen m + 140)
        (by rw [toFixedBits_length]; omega)
      have hChk : ComputesWithin emptyOracle pCheck inp (boolToWord (isForbidden m cand))
          (30 * k + 10 * pathLen m + 145 + 2 ^ (2 * k ^ 2 + 6 * k + 28)) :=
        ComputesWithin.comp hPairC
          (progIsForbidden_computes m cand (toFixedBits_length _ _)) (by dsimp [k]; omega)
      have hBr : ComputesWithin emptyOracle
          (if wordToBool (boolToWord (isForbidden m cand)) then .const []
            else .binOp .pair (.const [true]) pCand)
          inp (encOpt (if isForbidden m cand then none else some cand))
          (25 * k + 9 * pathLen m + 140) := by
        cases hf : isForbidden m cand with
        | true =>
          simp only [wordToBool_boolToWord, ↓reduceIte, encOpt]
          exact (ComputesWithin.const' emptyOracle [] inp).mono (by simp)
        | false =>
          simp only [wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte, encOpt]
          exact ComputesWithin.pair' (ComputesWithin.const' emptyOracle [true] inp) hCand
            (by rw [List.length_singleton, toFixedBits_length]; omega)
      have hsmall : 55 * k + 19 * pathLen m + 300 ≤ 2 ^ (2 * k ^ 2 + 6 * k + 28) := by
        have hk2 : k ≤ 2 ^ (k + 4) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have h16 : 1 ≤ 2 ^ (k + 4) := Nat.one_le_two_pow
        have h1 : 55 * k + 19 * pathLen m + 300 ≤ 512 * 2 ^ (k + 4) := by omega
        have h2 : 512 * 2 ^ (k + 4) = 2 ^ (k + 13) := by
          rw [show (512 : Nat) = 2 ^ 9 from rfl, ← pow_add]; congr 1; omega
        exact le_trans h1 (by rw [h2]; exact Nat.pow_le_pow_right (by omega) (by omega))
      exact ComputesWithin.cond hChk hBr (B := 2 ^ (2 * k ^ 2 + 6 * k + 29)) (by
        have hp29 : 2 ^ (2 * k ^ 2 + 6 * k + 28) + 2 ^ (2 * k ^ 2 + 6 * k + 28) =
            2 ^ (2 * k ^ 2 + 6 * k + 29) := nat_pow2_double (2 * k ^ 2 + 6 * k + 28)
        omega)
  have hFold := ComputesWithin.foldRange (O := emptyOracle)
    (fun i => encOpt (findSecretLoop m i))
    hCnt (ComputesWithin.const' emptyOracle [] (natBits m))
    rfl (by simpa using hStep)
    (B := 2 ^ (3 * k ^ 2 + 9 * k + 36)) (by
      have hpl_small : pathLen m + 3 + 1 ≤ 2 ^ (2 * k ^ 2 + 6 * k + 30) := by
        have a : 2 ^ (k + 4) ≤ 2 ^ (2 * k ^ 2 + 6 * k + 29) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have b : 4 ≤ 2 ^ (2 * k ^ 2 + 6 * k + 29) :=
          le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have hp30 : 2 ^ (2 * k ^ 2 + 6 * k + 29) + 2 ^ (2 * k ^ 2 + 6 * k + 29) =
            2 ^ (2 * k ^ 2 + 6 * k + 30) := nat_pow2_double (2 * k ^ 2 + 6 * k + 29)
        omega
      have hstep_le : 2 ^ (2 * k ^ 2 + 6 * k + 30) + (pathLen m + 3) + 1 ≤
          2 ^ (2 * k ^ 2 + 6 * k + 31) := by
        have hp31 : 2 ^ (2 * k ^ 2 + 6 * k + 30) + 2 ^ (2 * k ^ 2 + 6 * k + 30) =
            2 ^ (2 * k ^ 2 + 6 * k + 31) := nat_pow2_double (2 * k ^ 2 + 6 * k + 30)
        omega
      have hprod : 2 ^ pathLen m * (2 ^ (2 * k ^ 2 + 6 * k + 30) + (pathLen m + 3) + 1) ≤
          2 ^ (3 * k ^ 2 + 9 * k + 35) := by
        have hm := Nat.mul_le_mul_left (2 ^ pathLen m) hstep_le
        rw [← pow_add] at hm
        exact le_trans hm (by
          unfold pathLen; dsimp [k]
          rw [show k ^ 2 + 3 * k + 4 + (2 * k ^ 2 + 6 * k + 31) = 3 * k ^ 2 + 9 * k + 35 by omega])
      have hpre : 20 * k + 5 * pathLen m + 110 + 1 + 2 ≤ 2 ^ (3 * k ^ 2 + 9 * k + 35) := by
        have hk2 : k ≤ 2 ^ (k + 4) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by omega) (by omega))
        have h16 : 1 ≤ 2 ^ (k + 4) := Nat.one_le_two_pow
        have h1 : 20 * k + 5 * pathLen m + 113 ≤ 256 * 2 ^ (k + 4) := by omega
        have h2 : 256 * 2 ^ (k + 4) = 2 ^ (k + 12) := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← pow_add]; congr 1; omega
        exact le_trans h1 (by rw [h2]; exact Nat.pow_le_pow_right (by omega) (by omega))
      simp only [bitsToNat_natBits, List.length_nil]
      have hp36 : 2 ^ (3 * k ^ 2 + 9 * k + 35) + 2 ^ (3 * k ^ 2 + 9 * k + 35) =
          2 ^ (3 * k ^ 2 + 9 * k + 36) := nat_pow2_double (3 * k ^ 2 + 9 * k + 35)
      omega)
  rw [bitsToNat_natBits, findSecretLoop_eq_some_secretPath m] at hFold
  have hSnd : ComputesWithin emptyOracle (.unOp .unpairSnd) (pairWord [true] (secretPath m))
      (secretPath m) (pathLen m + 1) := by
    simpa [secretPath_length] using ComputesWithin.unpairSnd' emptyOracle [true] (secretPath m)
  exact ComputesWithin.comp hFold hSnd (B := spTime m) (by
    unfold spTime
    have h1 : 2 ^ (3 * k ^ 2 + 9 * k + 36) ≤ 2 ^ (4 * k ^ 2 + 12 * k + 39) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : pathLen m + 2 ≤ 2 ^ (4 * k ^ 2 + 12 * k + 39) := by
      have a : 2 ^ (k + 4) ≤ 2 ^ (4 * k ^ 2 + 12 * k + 38) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have b : 2 ≤ 2 ^ (4 * k ^ 2 + 12 * k + 38) :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      have hp39 : 2 ^ (4 * k ^ 2 + 12 * k + 39) = 2 ^ (4 * k ^ 2 + 12 * k + 38) * 2 := pow_succ 2 _
      omega
    have hp40 : 2 ^ (4 * k ^ 2 + 12 * k + 40) = 2 ^ (4 * k ^ 2 + 12 * k + 39) * 2 := pow_succ 2 _
    dsimp [k] at h1 h2 hp40 ⊢; omega)

/-- Path-hiding `EXP` language `B_tree`: exposes prefixes of `secretPath m` under tag `0` and
gates `univE z` behind the full secret path `secretPath z.length` under tag `1`. -/
def B_tree (x : Word) : Bool :=
  match unpairWord x with
  | some ([false], rest) =>
    match unpairWord rest with
    | some (mW, u) => mW.all (· = true) && decide (u <+: secretPath mW.length)
    | none => false
  | some ([true], rest) =>
    match unpairWord rest with
    | some (z, w) => decide (w = secretPath z.length) && univE z
    | none => false
  | _ => false

/-- Concrete `BSTProg` deciding `B_tree` in exponential time. -/
def B_treeProg : BSTProg :=
  let pTag := BSTProg.unOp .unpairFst
  let pRest := BSTProg.unOp .unpairSnd
  let pA := BSTProg.comp (.unOp .unpairFst) pRest
  let pB := BSTProg.comp (.unOp .unpairSnd) pRest
  let pSP := BSTProg.comp secretPathProg (.comp (.unOp .lenBits) pA)
  let pTag0 := progAnd (.comp (.unOp .isAllTrue) pA) (.binOp .isPrefix pB pSP)
  let pTag1 := progAnd (.binOp .eqWord pB pSP) (.comp univEProg pA)
  .cond (.unOp .isPair)
    (.cond (.comp (.unOp .isPair) pRest)
      (.cond (.binOp .eqWord pTag (.const [false])) pTag0
        (.cond (.binOp .eqWord pTag (.const [true])) pTag1 (.const [])))
      (.const []))
    (.const [])

/-- `B_tree` lies in `InEXP`. -/
theorem B_tree_inEXP : InEXP B_tree := by
  refine ⟨B_treeProg, 60, 2, fun x => ?_⟩
  let pTag := BSTProg.unOp .unpairFst
  let pRest := BSTProg.unOp .unpairSnd
  let pA := BSTProg.comp (.unOp .unpairFst) pRest
  let pB := BSTProg.comp (.unOp .unpairSnd) pRest
  let pSP := BSTProg.comp secretPathProg (.comp (.unOp .lenBits) pA)
  have hpow_big : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 45) ≤ 2 ^ polyBound 60 2 x.length := by
    apply Nat.pow_le_pow_right (by omega)
    have hsq : (x.length + 1) ^ 2 = x.length ^ 2 + 2 * x.length + 1 := by
      rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, pow_two]; omega
    unfold polyBound; rw [hsq]
    have hx := Nat.zero_le (x.length ^ 2)
    omega
  have hB : ComputesWithin emptyOracle B_treeProg x (boolToWord (B_tree x))
      (2 ^ (4 * x.length ^ 2 + 12 * x.length + 45)) := by
    have h44 : 4 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 44) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
    apply ComputesWithin.cond (ComputesWithin.isPair' emptyOracle x)
      (B₁ := 2 ^ (4 * x.length ^ 2 + 12 * x.length + 44)) _ (by
        have hp45 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 45) =
            2 ^ (4 * x.length ^ 2 + 12 * x.length + 44) * 2 := pow_succ 2 _
        omega)
    cases h1 : unpairWord x with
    | none =>
      simp only [Option.isSome_none, B_tree, h1, boolToWord]
      exact (ComputesWithin.const' emptyOracle [] x).mono (by simp; omega)
    | some r1 =>
      rcases r1 with ⟨tag, rest⟩
      have hx1 := unpairWord_sound h1
      have htag_le : tag.length ≤ x.length := by rw [hx1, pairWord_length]; omega
      have hrest_le : rest.length ≤ x.length := by rw [hx1, pairWord_length]; omega
      simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte]
      have hRest : ComputesWithin emptyOracle pRest x rest (x.length + 1) := by
        have h := (ComputesWithin.unpairSnd' emptyOracle tag rest).mono
          (by omega : rest.length + 1 ≤ x.length + 1)
        rwa [← hx1] at h
      have hIsP2 := ComputesWithin.comp hRest (ComputesWithin.isPair' emptyOracle rest)
        (B := x.length + 4) (by omega)
      have hlin_small : 40 * x.length + 200 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 42) :=
        le_trans (lin_add_le_pow2_shift x.length (by decide : 40 + 200 ≤ 2 ^ 8))
          (Nat.pow_le_pow_right (by omega) (by omega))
      apply ComputesWithin.cond hIsP2 (B₁ := 2 ^ (4 * x.length ^ 2 + 12 * x.length + 43)) _ (by
        have h42 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 42) ≤
            2 ^ (4 * x.length ^ 2 + 12 * x.length + 43) := Nat.pow_le_pow_right (by omega) (by omega)
        have hp44 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 44) =
            2 ^ (4 * x.length ^ 2 + 12 * x.length + 43) * 2 := pow_succ 2 _
        omega)
      cases h2 : unpairWord rest with
      | none =>
        have hBt : B_tree x = false := by
          unfold B_tree; rw [h1]
          cases tag with
          | nil => rfl
          | cons b bs => cases b <;> cases bs <;> simp [h2]
        simp only [Option.isSome_none, hBt, boolToWord]
        exact (ComputesWithin.const' emptyOracle [] x).mono (by
          have : 1 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 43) := Nat.one_le_two_pow; simp; omega)
      | some r2 =>
        rcases r2 with ⟨a, b⟩
        have hx2 := unpairWord_sound h2
        have ha_le : a.length ≤ x.length := by rw [hx1, hx2, pairWord_length, pairWord_length]; omega
        have hb_le : b.length ≤ x.length := by rw [hx1, hx2, pairWord_length, pairWord_length]; omega
        simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte]
        have hTag : ComputesWithin emptyOracle pTag x tag (x.length + 1) := by
          have h := (ComputesWithin.unpairFst' emptyOracle tag rest).mono
            (by omega : tag.length + 1 ≤ x.length + 1)
          rwa [← hx1] at h
        have hEqF := ComputesWithin.eqWord' hTag (ComputesWithin.const' emptyOracle [false] x)
          (B := x.length + 6) (by simp)
        have hA : ComputesWithin emptyOracle pA x a (2 * x.length + 3) :=
          ComputesWithin.comp hRest (by
            have h := (ComputesWithin.unpairFst' emptyOracle a b).mono
              (by omega : a.length + 1 ≤ x.length + 1)
            rwa [← hx2] at h) (by omega)
        have hB' : ComputesWithin emptyOracle pB x b (2 * x.length + 3) :=
          ComputesWithin.comp hRest (by
            have h := (ComputesWithin.unpairSnd' emptyOracle a b).mono
              (by omega : b.length + 1 ≤ x.length + 1)
            rwa [← hx2] at h) (by omega)
        have hLenA := ComputesWithin.comp hA
          ((ComputesWithin.lenBits' emptyOracle a).mono (by omega : a.length + 1 ≤ x.length + 1))
          (B := 3 * x.length + 5) (by omega)
        have hsp_le : spTime a.length ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) := by
          unfold spTime
          have hka : logParam a.length ≤ x.length := by
            unfold logParam
            have h1' : Nat.log 2 (a.length + 1) ≤ Nat.log 2 (x.length + 1) :=
              Nat.log_mono_right (by omega)
            have h2' : Nat.log 2 (x.length + 1) < x.length + 1 :=
              Nat.log_lt_self 2 (Nat.succ_ne_zero x.length)
            omega
          have hsq : logParam a.length ^ 2 ≤ x.length ^ 2 := Nat.pow_le_pow_left hka 2
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hSP : ComputesWithin emptyOracle pSP x (secretPath a.length)
            (3 * x.length + 6 + 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40)) :=
          ComputesWithin.comp hLenA ((secretPathProg_computes a.length).mono hsp_le) (by omega)
        apply ComputesWithin.cond hEqF (B₁ := 2 ^ (4 * x.length ^ 2 + 12 * x.length + 42)) _ (by
          have hp43 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 43) =
              2 ^ (4 * x.length ^ 2 + 12 * x.length + 42) * 2 := pow_succ 2 _
          omega)
        by_cases htf : tag = [false]
        · subst htf
          simp only [decide_true, wordToBool_boolToWord, ↓reduceIte, B_tree, h1, h2]
          have hAllT := ComputesWithin.comp hA (ComputesWithin.isAllTrue' emptyOracle a)
            (B := 2 * x.length + 6) (by omega)
          have hPref := ComputesWithin.isPrefix' hB' hSP
            (B := 5 * x.length + 12 + 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40)) (by omega)
          have hRes := ComputesWithin.and hAllT hPref
            (B := 2 ^ (4 * x.length ^ 2 + 12 * x.length + 42)) (by
              have h41 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) +
                  2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) =
                  2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) :=
                nat_pow2_double (4 * x.length ^ 2 + 12 * x.length + 40)
              have h42 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) +
                  2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) =
                  2 ^ (4 * x.length ^ 2 + 12 * x.length + 42) :=
                nat_pow2_double (4 * x.length ^ 2 + 12 * x.length + 41)
              have hs : 7 * x.length + 25 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) :=
                le_trans (lin_add_le_pow2_shift x.length (by decide : 7 + 25 ≤ 2 ^ 8))
                  (Nat.pow_le_pow_right (by omega) (by omega))
              omega)
          simpa [wordToBool_boolToWord] using hRes
        · simp only [decide_eq_false htf, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte]
          have hEqT := ComputesWithin.eqWord' hTag (ComputesWithin.const' emptyOracle [true] x)
            (B := x.length + 6) (by simp)
          apply ComputesWithin.cond hEqT (B₁ := 2 ^ (4 * x.length ^ 2 + 12 * x.length + 41)) _ (by
            have hs : x.length + 7 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) :=
              le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by omega) (by omega))
            have hp42 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 42) =
                2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) * 2 := pow_succ 2 _
            omega)
          by_cases htt : tag = [true]
          · subst htt
            simp only [decide_true, wordToBool_boolToWord, ↓reduceIte, B_tree, h1, h2]
            have hEqSP := ComputesWithin.eqWord' hB' hSP
              (B := 5 * x.length + 12 + 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40)) (by omega)
            have hUE := ComputesWithin.comp hA (univEProg_computes a)
              (B := 2 ^ (a.length / 2) + 42 * x.length + 104) (by omega)
            have hRes := ComputesWithin.and hEqSP hUE
              (B := 2 ^ (4 * x.length ^ 2 + 12 * x.length + 41)) (by
                have h2a : 2 ^ (a.length / 2) ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 39) :=
                  Nat.pow_le_pow_right (by omega) (by omega)
                have hlin : 47 * x.length + 125 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 39) :=
                  le_trans (lin_add_le_pow2_shift x.length (by decide : 47 + 125 ≤ 2 ^ 8))
                    (Nat.pow_le_pow_right (by omega) (by omega))
                have h40 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 39) +
                    2 ^ (4 * x.length ^ 2 + 12 * x.length + 39) =
                    2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) :=
                  nat_pow2_double (4 * x.length ^ 2 + 12 * x.length + 39)
                have h41 : 2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) +
                    2 ^ (4 * x.length ^ 2 + 12 * x.length + 40) =
                    2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) :=
                  nat_pow2_double (4 * x.length ^ 2 + 12 * x.length + 40)
                omega)
            simpa [wordToBool_boolToWord] using hRes
          · simp only [decide_eq_false htt, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte]
            have hBt : B_tree x = false := by
              unfold B_tree; rw [h1]
              cases tag with
              | nil => rfl
              | cons c cs =>
                cases c with
                | false => cases cs with | nil => exact absurd rfl htf | cons _ _ => rfl
                | true => cases cs with | nil => exact absurd rfl htt | cons _ _ => rfl
            rw [hBt]; simp only [boolToWord]
            exact (ComputesWithin.const' emptyOracle [] x).mono (by
              have : 1 ≤ 2 ^ (4 * x.length ^ 2 + 12 * x.length + 41) := Nat.one_le_two_pow
              simp; omega)
  exact hB.mono hpow_big

/-- Adaptive polynomial-time Turing reduction `univE ≤_T^p B_tree`: recovers `secretPath z.length`
bit-by-bit using `pathLen z.length` adaptive `tag0` queries, then queries `tag1 z (secretPath z.length)`. -/
def univEToBTreeProg : BSTProg :=
  let pStep : BSTProg :=
    let pZ := BSTProg.comp (.unOp .unpairFst) (.unOp .unpairFst)
    let pAcc := BSTProg.unOp .unpairSnd
    let pOnes := BSTProg.comp (.unOp .onesOfNat) (.comp (.unOp .lenBits) pZ)
    let pTry := BSTProg.binOp .append pAcc (.const [true])
    let pQ := BSTProg.binOp .pair (.const [false]) (.binOp .pair pOnes pTry)
    .cond (.comp .query pQ) pTry (.binOp .append pAcc (.const [false]))
  let pRecover := BSTProg.foldRange (.comp progPathLen (.unOp .lenBits)) (.const []) pStep
  .comp .query (.binOp .pair (.const [true]) (.binOp .pair (.unOp .id) pRecover))

/-- `univE` is polynomial-time Turing reducible to `B_tree` (`univE ≤_T^p B_tree`). -/
theorem univE_redTuringP_B_tree : RedTuringP univE B_tree := by
  refine ⟨univEToBTreeProg, 3000, 3, fun z => ?_⟩
  let pZ := BSTProg.comp (.unOp .unpairFst) (.unOp .unpairFst)
  let pAcc := BSTProg.unOp .unpairSnd
  let pOnes := BSTProg.comp (.unOp .onesOfNat) (.comp (.unOp .lenBits) pZ)
  let pTry := BSTProg.binOp .append pAcc (.const [true])
  let pQ := BSTProg.binOp .pair (.const [false]) (.binOp .pair pOnes pTry)
  let pStep : BSTProg := .cond (.comp .query pQ) pTry (.binOp .append pAcc (.const [false]))
  let pRecover : BSTProg := .foldRange (.comp progPathLen (.unOp .lenBits)) (.const []) pStep
  set m := z.length
  set L := pathLen m
  set sp := secretPath m
  have hsp_len : sp.length = L := secretPath_length m
  have hk_le : logParam m ≤ m := by
    unfold logParam; exact Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero m))
  have hCnt : ComputesWithin B_tree (.comp progPathLen (.unOp .lenBits)) z (natBits L)
      (21 * m + 4 * L + 105) :=
    ComputesWithin.comp (ComputesWithin.lenBits' B_tree z)
      (ComputesWithin.ofPure (progPathLen_computes m) rfl B_tree) (by omega)
  have hStep : ∀ i < L,
      ComputesWithin B_tree pStep (pairWord (pairWord z (natBits i)) (sp.take i)) (sp.take (i + 1))
        (16 * m + 16 * L + 40) ∧
      (sp.take (i + 1)).length ≤ L := by
    intro i hi
    refine ⟨?_, by simp [List.length_take, hsp_len]⟩
    set acc := sp.take i
    set inp := pairWord (pairWord z (natBits i)) acc
    have hacc_le : acc.length ≤ L := by simp [acc, List.length_take, hsp_len]
    have hi_len : (natBits i).length ≤ L := le_trans (natBits_length_le i) (Nat.le_of_lt hi)
    have hOuter : ComputesWithin B_tree (.unOp .unpairFst) inp (pairWord z (natBits i))
        (2 * m + L + 2) :=
      (ComputesWithin.unpairFst' B_tree _ acc).mono (by rw [pairWord_length]; omega)
    have hZ' : ComputesWithin B_tree pZ inp z (3 * m + L + 4) :=
      ComputesWithin.comp hOuter (ComputesWithin.unpairFst' B_tree z (natBits i)) (by omega)
    have hAcc : ComputesWithin B_tree pAcc inp acc (L + 1) :=
      (ComputesWithin.unpairSnd' B_tree _ acc).mono (by omega)
    have hOnes : ComputesWithin B_tree pOnes inp (List.replicate m true) (5 * m + L + 8) :=
      ComputesWithin.comp
        (ComputesWithin.comp hZ' (ComputesWithin.lenBits' B_tree z) (B := 4 * m + L + 6) (by omega))
        (ComputesWithin.onesOfNat' B_tree m) (by omega)
    have hTry : ComputesWithin B_tree pTry inp (acc ++ [true]) (2 * L + 6) :=
      ComputesWithin.binOp (op := .append) hAcc (ComputesWithin.const' B_tree [true] inp)
        (by simp only [evalBinPrim, List.length_append, List.length_singleton]; omega)
    have hPair1 := ComputesWithin.pair' hOnes hTry (B := 7 * m + 4 * L + 18)
      (by rw [List.length_replicate, List.length_append, List.length_singleton]; omega)
    have hQ : ComputesWithin B_tree pQ inp (tag0 m (acc ++ [true])) (9 * m + 5 * L + 28) :=
      ComputesWithin.pair' (ComputesWithin.const' B_tree [false] inp) hPair1
        (by simp only [List.length_singleton, pairWord_length, List.length_replicate,
          List.length_append]; omega)
    have hQuery := ComputesWithin.comp hQ (ComputesWithin.query B_tree _ (B := 1) (le_refl 1))
      (B := 9 * m + 5 * L + 30) (by omega)
    have hBt0 : B_tree (tag0 m (acc ++ [true])) = sp[i]'(by omega) := by
      have hall : (List.replicate m true).all (· = true) = true := by simp
      simp only [B_tree, tag0, unpairWord_pairWord, hall, List.length_replicate, Bool.true_and]
      have htake : sp.take (i + 1) = acc ++ [sp[i]'(by omega)] :=
        List.take_succ_eq_append_getElem (by omega)
      cases hbit : sp[i]'(by omega) with
      | true =>
        have hpref : acc ++ [true] <+: sp := by
          rw [← hbit, ← htake]; exact List.take_prefix (i + 1) sp
        simp [sp, hpref]
      | false =>
        have hnot : ¬ (acc ++ [true] <+: sp) := by
          rintro ⟨t, ht⟩
          have hget := congrArg (fun l => listGet? l i) ht
          have hacc_len_eq : acc.length = i := by simp [acc, List.length_take, hsp_len]; omega
          have hl : listGet? (acc ++ [true] ++ t) i = some true := by
            rw [listGet?, List.append_assoc, List.getElem?_append_right (by omega), hacc_len_eq,
              Nat.sub_self]
            rfl
          have hr : listGet? sp i = some false := by
            rw [listGet?, List.getElem?_eq_getElem (by omega), hbit]
          rw [hl, hr] at hget; cases hget
        simp [sp, hnot]
    rw [hBt0] at hQuery
    apply ComputesWithin.cond hQuery (B₁ := 2 * L + 6) _ (by omega)
    have htake : sp.take (i + 1) = acc ++ [sp[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    cases hbit : sp[i]'(by omega) with
    | true => simp only [wordToBool_boolToWord, ↓reduceIte, htake, hbit]; exact hTry
    | false =>
      simp only [wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte, htake, hbit]
      exact ComputesWithin.binOp (op := .append) hAcc (ComputesWithin.const' B_tree [false] inp)
        (by simp only [evalBinPrim, List.length_append, List.length_singleton]; omega)
  have hRec : ComputesWithin B_tree pRecover z (sp.take L)
      (21 * m + 4 * L + L * (16 * m + 17 * L + 41) + 110) := by
    have h1 := ComputesWithin.foldRange (O := B_tree) (fun i => sp.take i)
      hCnt (ComputesWithin.const' B_tree [] z) (by simp) (by simpa using hStep)
      (B := 21 * m + 4 * L + L * (16 * m + 17 * L + 41) + 110) (by
        simp only [bitsToNat_natBits, List.length_nil]
        have : 16 * m + 16 * L + 40 + L + 1 = 16 * m + 17 * L + 41 := by omega
        rw [this]; omega)
    simpa [pRecover, bitsToNat_natBits] using h1
  rw [show sp.take L = sp by rw [← hsp_len]; exact List.take_length] at hRec
  have hPairZ := ComputesWithin.pair' (ComputesWithin.id' B_tree z) hRec
    (B := 25 * m + 5 * L + L * (16 * m + 17 * L + 41) + 120) (by rw [hsp_len]; omega)
  have hTag1 := ComputesWithin.pair' (ComputesWithin.const' B_tree [true] z) hPairZ
    (B := 27 * m + 6 * L + L * (16 * m + 17 * L + 41) + 130)
    (by rw [List.length_singleton, pairWord_length, hsp_len]; omega)
  have hFin := ComputesWithin.comp hTag1 (ComputesWithin.query B_tree _ (B := 1) (le_refl 1))
    (B := polyBound 3000 3 m) (by
      have hL_lin : L ≤ 10 * (m + 1) := by
        unfold L pathLen
        have hsq2 : logParam m ^ 2 ≤ 2 * (m + 1) := by
          have hpow : 2 ^ logParam m ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
          by_cases hk : 4 ≤ logParam m
          · have h2k := sq_le_two_pow hk; omega
          · by_cases hk3 : logParam m = 3
            · have h8 : 2 ^ 3 ≤ 2 ^ logParam m := Nat.pow_le_pow_right (by omega) (by omega)
              rw [hk3]; omega
            · by_cases hk2 : logParam m = 2
              · have h4 : 2 ^ 2 ≤ 2 ^ logParam m := Nat.pow_le_pow_right (by omega) (by omega)
                rw [hk2]; omega
              · have h1 : logParam m ≤ 1 := by omega
                have hsq1 : logParam m ^ 2 ≤ 1 := by simpa using Nat.pow_le_pow_left h1 2
                omega
        have hlin : 3 * logParam m + 4 ≤ 7 * (m + 1) := by omega
        omega
      have hL_term : 16 * m + 17 * L + 41 ≤ 227 * (m + 1) := by omega
      have hmul : L * (16 * m + 17 * L + 41) ≤ 2270 * (m + 1) ^ 2 := by
        have h1 := Nat.mul_le_mul hL_lin hL_term
        rwa [Nat.mul_assoc, Nat.mul_left_comm (m + 1) 227 (m + 1), ← pow_two, ← Nat.mul_assoc] at h1
      have hsq_le_cub : (m + 1) ^ 2 ≤ (m + 1) ^ 3 :=
        Nat.pow_le_pow_right (Nat.succ_pos m) (by omega)
      have hlin_le_cub : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by omega) _
      have hone : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (Nat.succ_pos m)
      have hm2 : 2270 * (m + 1) ^ 2 ≤ 2270 * (m + 1) ^ 3 := Nat.mul_le_mul_left 2270 hsq_le_cub
      have h27 : 27 * m + 6 * L + 131 ≤ 730 * (m + 1) ^ 3 := by
        have : 27 * m + 6 * L + 131 ≤ 730 * (m + 1) := by omega
        exact le_trans this (Nat.mul_le_mul_left 730 hlin_le_cub)
      unfold polyBound
      have htot := Nat.add_le_add h27 hm2
      rw [← Nat.add_mul] at htot; omega)
  have hBt1 : B_tree (pairWord [true] (pairWord z sp)) = univE z := by simp [B_tree, sp, m]
  rw [hBt1] at hFin
  exact hFin

/-- Composition of a logspace many-one reduction with a polynomial-time Turing reduction. -/
theorem redManyOneL_comp_redTuringP {A B C : Word → Bool}
    (h1 : RedManyOneL A B) (h2 : RedTuringP B C) : RedTuringP A C := by
  obtain ⟨f, ⟨M, _, hM⟩, hAB⟩ := h1
  obtain ⟨P, cp, dp, hP⟩ := h2
  obtain ⟨cm, dm, hpm⟩ := cfgCount_poly M
  refine ⟨.comp P (.runLog M true),
    cp * (2 * (cm + 2) + 2) ^ dp + cp + cm + 10, max (dp * max dm 1) dm, fun x => ?_⟩
  have hfx := hM x
  have hflen : (f x).length ≤ cfgCount M x.length := runTransducer_len_le M x hfx
  have hcfg : cfgCount M x.length ≤ polyBound cm dm x.length := hpm x.length
  have hrun : ComputesWithin C (.runLog M true) x (f x) (cfgCount M x.length + 1) := by
    refine ⟨cfgCount M x.length + 1, ?_⟩
    simp only [evalProg_succ, le_refl, ↓reduceIte, hfx, Option.map_some]
  have hPx : ComputesWithin C P (f x) (boolToWord (A x)) (polyBound cp dp (f x).length) := by
    rw [hAB x]; exact hP (f x)
  have hstep : polyBound cp dp (f x).length ≤
      polyBound (cp * (2 * (cm + 2) + 2) ^ dp + cp) (dp * max dm 1) x.length := by
    have h1' : (f x).length ≤ polyBound (cm + 2) (max dm 1) x.length :=
      le_trans (le_trans hflen hcfg) (polyBound_mono_params (by omega) (le_max_left dm 1))
    exact le_trans (polyBound_mono h1') (polyBound_comp_le cp dp (cm + 2) (max dm 1) x.length)
  apply ComputesWithin.comp hrun hPx
  have ha := polyBound_mono_params (n := x.length)
    (le_refl (cp * (2 * (cm + 2) + 2) ^ dp + cp)) (le_max_left (dp * max dm 1) dm)
  have hb := polyBound_mono_params (n := x.length) (le_refl cm) (le_max_right (dp * max dm 1) dm)
  have hpow : 1 ≤ (x.length + 1) ^ max (dp * max dm 1) dm := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold polyBound at ha hb hstep ⊢
  set P := (x.length + 1) ^ max (dp * max dm 1) dm
  set A := cp * (2 * (cm + 2) + 2) ^ dp + cp
  have h1' : cp * ((f x).length + 1) ^ dp + cp ≤ A * P + A := le_trans hstep ha
  have h2' : cfgCount M x.length ≤ cm * P + cm := le_trans hcfg hb
  have h3' : 2 ≤ 10 * P := by have := Nat.mul_le_mul_left 10 hpow; omega
  have hdist : (A + cm + 10) * P = A * P + cm * P + 10 * P := by rw [Nat.add_mul, Nat.add_mul]
  rw [hdist]; omega

/-- `B_tree` is `≤_T^p`-complete for `InEXP`. -/
theorem B_tree_redTuringP_complete : IsComplete InEXP RedTuringP B_tree :=
  ⟨B_tree_inEXP, fun L hL =>
    redManyOneL_comp_redTuringP (univE_redManyOneL_complete.2 L hL) univE_redTuringP_B_tree⟩

/-- Time-capped oracle proxy `B_fast n q` used by the tally diagonalizer `A_diag`: runs
`secretPathProg` and `univEProg` via `evalProg` with fuel `2 ^ n` and forces all `tag1 z w` queries
with `z.length ≥ n` to `false`. -/
def B_fast (n : Nat) (q : Word) : Bool :=
  match unpairWord q with
  | some ([false], rest) =>
    match unpairWord rest with
    | some (mW, u) =>
      let p := ((evalProg emptyOracle secretPathProg (2 ^ n) (natBits mW.length)).map
        Prod.fst).getD []
      mW.all (· = true) && decide (u <+: p)
    | none => false
  | some ([true], rest) =>
    match unpairWord rest with
    | some (z, w) =>
      if z.length < n then
        let p := ((evalProg emptyOracle secretPathProg (2 ^ n) (natBits z.length)).map
          Prod.fst).getD []
        let bW := ((evalProg emptyOracle univEProg (2 ^ n) z).map Prod.fst).getD []
        decide (w = p) && wordToBool bW
      else false
    | none => false
  | _ => false

/-- Tally diagonalizer `A_diag`: on `1^n` with `e = (Nat.unpair n).1`, runs candidate truth-table
generator `(Nat.unpair e).1` for `min (stepCap n) (2 ^ n)` steps, answers every query with
`B_fast n`, runs candidate evaluator `(Nat.unpair e).2` for `2 ^ n` steps, and flips its bit. -/
def A_diag (x : Word) : Bool :=
  if x.all (· = true) then
    let n := x.length
    let e := (Nat.unpair n).1
    let budG := if stepCap n < 2 ^ n then stepCap n else 2 ^ n
    let raw := ((evalProg emptyOracle (decodeProg (Nat.unpair e).1) budG x).map Prod.fst).getD []
    let ans := (decodeWordList raw).map (B_fast n)
    let outE := ((evalProg emptyOracle (decodeProg (Nat.unpair e).2) (2 ^ n)
      (pairWord x ans)).map Prod.fst).getD []
    !(wordToBool outE)
  else false

/-- `BSTProg` computing `boolToWord (B_fast n q)` on `pairWord (natBits n) q`. -/
def B_fastProg : BSTProg :=
  let pN := BSTProg.unOp .unpairFst
  let pQ := BSTProg.unOp .unpairSnd
  let pBud := BSTProg.binOp (.natOp .pow2) pN (.const [])
  let pTag := BSTProg.comp (.unOp .unpairFst) pQ
  let pRest := BSTProg.comp (.unOp .unpairSnd) pQ
  let pA := BSTProg.comp (.unOp .unpairFst) pRest
  let pB := BSTProg.comp (.unOp .unpairSnd) pRest
  let pSP := BSTProg.comp .evalUnivPure
    (.binOp .pair (.const (natBits (encodeProg secretPathProg)))
      (.binOp .pair pBud (.comp (.unOp .lenBits) pA)))
  let pUE := BSTProg.comp .evalUnivPure
    (.binOp .pair (.const (natBits (encodeProg univEProg)))
      (.binOp .pair pBud pA))
  let pTag0 := progAnd (.comp (.unOp .isAllTrue) pA) (.binOp .isPrefix pB pSP)
  let pTag1 := .cond (.binOp .natLt (.comp (.unOp .lenBits) pA) pN)
    (progAnd (.binOp .eqWord pB pSP) pUE) (.const [])
  .cond (.comp (.unOp .isPair) pQ)
    (.cond (.comp (.unOp .isPair) pRest)
      (.cond (.binOp .eqWord pTag (.const [false])) pTag0
        (.cond (.binOp .eqWord pTag (.const [true])) pTag1 (.const [])))
      (.const []))
    (.const [])

/-- `BSTProg` deciding `A_diag` in exponential time. -/
def A_diagProg : BSTProg :=
  let pN := BSTProg.unOp .lenBits
  let pE := BSTProg.comp (.unOp .natUnpairFst) pN
  let pCodeG := BSTProg.comp (.unOp .natUnpairFst) pE
  let pCodeE := BSTProg.comp (.unOp .natUnpairSnd) pE
  let pTwoN := BSTProg.binOp (.natOp .pow2) pN (.const [])
  let pSC := BSTProg.comp progStepCap pN
  let pBudG := BSTProg.cond (.binOp .natLt pSC pTwoN) pSC pTwoN
  let pRaw := BSTProg.comp .evalUnivPure (.binOp .pair pCodeG (.binOp .pair pBudG (.unOp .id)))
  let pAns := BSTProg.comp (.mapWordList B_fastProg) (.binOp .pair pN pRaw)
  let pOutE := BSTProg.comp .evalUnivPure
    (.binOp .pair pCodeE (.binOp .pair pTwoN (.binOp .pair (.unOp .id) pAns)))
  .cond (.unOp .isAllTrue) (.comp (.unOp .notBool) pOutE) (.const [])

private theorem B_fastProg_computes (n : Nat) (q : Word) :
    ComputesWithin emptyOracle B_fastProg (pairWord (natBits n) q) (boolToWord (B_fast n q))
      (2 * 2 ^ n + 32 * n + 32 * q.length + 12 * (natBits (encodeProg secretPathProg)).length +
        12 * (natBits (encodeProg univEProg)).length + 200) := by
  let pN := BSTProg.unOp .unpairFst
  let pQ := BSTProg.unOp .unpairSnd
  let pBud := BSTProg.binOp (.natOp .pow2) pN (.const [])
  let pTag := BSTProg.comp (.unOp .unpairFst) pQ
  let pRest := BSTProg.comp (.unOp .unpairSnd) pQ
  let pA := BSTProg.comp (.unOp .unpairFst) pRest
  let pB := BSTProg.comp (.unOp .unpairSnd) pRest
  let pSP := BSTProg.comp .evalUnivPure
    (.binOp .pair (.const (natBits (encodeProg secretPathProg)))
      (.binOp .pair pBud (.comp (.unOp .lenBits) pA)))
  let pUE := BSTProg.comp .evalUnivPure
    (.binOp .pair (.const (natBits (encodeProg univEProg)))
      (.binOp .pair pBud pA))
  set x := pairWord (natBits n) q
  generalize hcSP : (natBits (encodeProg secretPathProg)).length = cSP
  generalize hcUE : (natBits (encodeProg univEProg)).length = cUE
  have hn_len : (natBits n).length ≤ n := natBits_length_le n
  have h2n_len : (natBits (2 ^ n)).length = n + 1 := natBits_pow2_len n
  have hN : ComputesWithin emptyOracle pN x (natBits n) (n + 1) :=
    (ComputesWithin.unpairFst' emptyOracle (natBits n) q).mono (by omega)
  have hQ : ComputesWithin emptyOracle pQ x q (q.length + 1) :=
    ComputesWithin.unpairSnd' emptyOracle (natBits n) q
  have hIsP1 := ComputesWithin.comp hQ (ComputesWithin.isPair' emptyOracle q)
    (B := q.length + 4) (by omega)
  apply ComputesWithin.cond hIsP1
    (B₁ := 2 * 2 ^ n + 32 * n + 30 * q.length + 12 * cSP + 12 * cUE + 190) _ (by omega)
  cases h1 : unpairWord q with
  | none =>
    simp only [Option.isSome_none, B_fast, h1, boolToWord]
    exact (ComputesWithin.const' emptyOracle [] x).mono (by simp)
  | some r1 =>
    rcases r1 with ⟨tag, rest⟩
    have hq1 := unpairWord_sound h1
    have htag_le : tag.length ≤ q.length := by rw [hq1, pairWord_length]; omega
    have hrest_le : rest.length ≤ q.length := by rw [hq1, pairWord_length]; omega
    simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte]
    have hRest : ComputesWithin emptyOracle pRest x rest (2 * q.length + 3) :=
      ComputesWithin.comp hQ (by
        have h := (ComputesWithin.unpairSnd' emptyOracle tag rest).mono
          (by omega : rest.length + 1 ≤ q.length + 1)
        rwa [← hq1] at h) (by omega)
    have hIsP2 := ComputesWithin.comp hRest (ComputesWithin.isPair' emptyOracle rest)
      (B := 2 * q.length + 6) (by omega)
    apply ComputesWithin.cond hIsP2
      (B₁ := 2 * 2 ^ n + 32 * n + 27 * q.length + 12 * cSP + 12 * cUE + 180) _ (by omega)
    cases h2 : unpairWord rest with
    | none =>
      have hBf : B_fast n q = false := by
        unfold B_fast; rw [h1]
        cases tag with | nil => rfl | cons b bs => cases b <;> cases bs <;> simp [h2]
      simp only [Option.isSome_none, hBf, boolToWord]
      exact (ComputesWithin.const' emptyOracle [] x).mono (by simp)
    | some r2 =>
      rcases r2 with ⟨a, b⟩
      have hq2 := unpairWord_sound h2
      have ha_le : a.length ≤ q.length := by rw [hq1, hq2, pairWord_length, pairWord_length]; omega
      have hb_le : b.length ≤ q.length := by rw [hq1, hq2, pairWord_length, pairWord_length]; omega
      simp only [Option.isSome_some, wordToBool_boolToWord, ↓reduceIte]
      have hTag : ComputesWithin emptyOracle pTag x tag (2 * q.length + 3) :=
        ComputesWithin.comp hQ (by
          have h := (ComputesWithin.unpairFst' emptyOracle tag rest).mono
            (by omega : tag.length + 1 ≤ q.length + 1)
          rwa [← hq1] at h) (by omega)
      have hBud : ComputesWithin emptyOracle pBud x (natBits (2 ^ n)) (2 * n + 6) :=
        ComputesWithin.pow2' hN (by omega)
      have hA : ComputesWithin emptyOracle pA x a (3 * q.length + 5) :=
        ComputesWithin.comp hRest (by
          have h := (ComputesWithin.unpairFst' emptyOracle a b).mono
            (by omega : a.length + 1 ≤ q.length + 1)
          rwa [← hq2] at h) (by omega)
      have hB' : ComputesWithin emptyOracle pB x b (3 * q.length + 5) :=
        ComputesWithin.comp hRest (by
          have h := (ComputesWithin.unpairSnd' emptyOracle a b).mono
            (by omega : b.length + 1 ≤ q.length + 1)
          rwa [← hq2] at h) (by omega)
      have hLenA := ComputesWithin.comp hA
        ((ComputesWithin.lenBits' emptyOracle a).mono (by omega : a.length + 1 ≤ q.length + 1))
        (B := 4 * q.length + 7) (by omega)
      have hSP : ComputesWithin emptyOracle pSP x
          (((evalProg emptyOracle secretPathProg (2 ^ n) (natBits a.length)).map Prod.fst).getD [])
          (2 ^ n + 6 * n + 6 * q.length + 4 * cSP + 34) := by
        have hal : (natBits a.length).length ≤ q.length := le_trans (natBits_length_le _) ha_le
        have hP2 := ComputesWithin.pair' hBud hLenA (B := 4 * n + 5 * q.length + 20)
          (by rw [h2n_len]; omega)
        have hArg := ComputesWithin.pair'
          (ComputesWithin.const' emptyOracle (natBits (encodeProg secretPathProg)) x) hP2
          (B := 6 * n + 6 * q.length + 4 * cSP + 30) (by rw [pairWord_length, h2n_len, hcSP]; omega)
        have hu := ComputesWithin.evalUnivPure emptyOracle (natBits (encodeProg secretPathProg))
          (natBits (2 ^ n)) (natBits a.length) (B := 2 ^ n + 1) (by simp)
        have hres := ComputesWithin.comp hArg hu
          (B := 2 ^ n + 6 * n + 6 * q.length + 4 * cSP + 34) (by omega)
        rw [bitsToNat_natBits, bitsToNat_natBits, decodeProg_encodeProg] at hres
        exact hres
      have hEqF := ComputesWithin.eqWord' hTag (ComputesWithin.const' emptyOracle [false] x)
        (B := 2 * q.length + 8) (by simp)
      apply ComputesWithin.cond hEqF
        (B₁ := 2 * 2 ^ n + 32 * n + 24 * q.length + 12 * cSP + 12 * cUE + 165) _ (by omega)
      by_cases htf : tag = [false]
      · subst htf
        simp only [decide_true, wordToBool_boolToWord, ↓reduceIte, B_fast, h1, h2]
        have hAllT := ComputesWithin.comp hA (ComputesWithin.isAllTrue' emptyOracle a)
          (B := 3 * q.length + 8) (by omega)
        have hPref := ComputesWithin.isPrefix' hB' hSP
          (B := 2 ^ n + 6 * n + 9 * q.length + 4 * cSP + 44) (by omega)
        simpa [wordToBool_boolToWord] using ComputesWithin.and hAllT hPref
          (B := 2 * 2 ^ n + 32 * n + 24 * q.length + 12 * cSP + 12 * cUE + 165) (by omega)
      · simp only [decide_eq_false htf, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte]
        have hEqT := ComputesWithin.eqWord' hTag (ComputesWithin.const' emptyOracle [true] x)
          (B := 2 * q.length + 8) (by simp)
        apply ComputesWithin.cond hEqT
          (B₁ := 2 * 2 ^ n + 32 * n + 21 * q.length + 12 * cSP + 12 * cUE + 150) _ (by omega)
        by_cases htt : tag = [true]
        · subst htt
          simp only [decide_true, wordToBool_boolToWord, ↓reduceIte, B_fast, h1, h2]
          have hLt := ComputesWithin.natLt' hLenA hN (B := n + 4 * q.length + 12) (by omega)
          apply ComputesWithin.cond hLt
            (B₁ := 2 * 2 ^ n + 30 * n + 16 * q.length + 12 * cSP + 12 * cUE + 130) _ (by omega)
          by_cases hlt : a.length < n
          · simp only [hlt, decide_true, wordToBool_boolToWord, ↓reduceIte]
            have hUE : ComputesWithin emptyOracle pUE x
                (((evalProg emptyOracle univEProg (2 ^ n) a).map Prod.fst).getD [])
                (2 ^ n + 6 * n + 5 * q.length + 4 * cUE + 34) := by
              have hP2 := ComputesWithin.pair' hBud hA (B := 4 * n + 4 * q.length + 20)
                (by rw [h2n_len]; omega)
              have hArg := ComputesWithin.pair'
                (ComputesWithin.const' emptyOracle (natBits (encodeProg univEProg)) x) hP2
                (B := 6 * n + 5 * q.length + 4 * cUE + 30) (by rw [pairWord_length, h2n_len, hcUE]; omega)
              have hu := ComputesWithin.evalUnivPure emptyOracle (natBits (encodeProg univEProg))
                (natBits (2 ^ n)) a (B := 2 ^ n + 1) (by simp)
              have hres := ComputesWithin.comp hArg hu
                (B := 2 ^ n + 6 * n + 5 * q.length + 4 * cUE + 34) (by omega)
              rw [bitsToNat_natBits, bitsToNat_natBits, decodeProg_encodeProg] at hres
              exact hres
            have hEqSP := ComputesWithin.eqWord' hB' hSP
              (B := 2 ^ n + 6 * n + 9 * q.length + 4 * cSP + 44) (by omega)
            simpa [wordToBool_boolToWord] using ComputesWithin.and hEqSP hUE
              (B := 2 * 2 ^ n + 30 * n + 16 * q.length + 12 * cSP + 12 * cUE + 130) (by omega)
          · simp only [hlt, decide_false, ↓reduceIte, boolToWord]
            exact (ComputesWithin.const' emptyOracle [] x).mono (by simp)
        · simp only [decide_eq_false htt, wordToBool_boolToWord, Bool.false_eq_true, ↓reduceIte]
          have hBf : B_fast n q = false := by
            unfold B_fast; rw [h1]
            cases tag with
            | nil => rfl
            | cons c cs =>
              cases c with
              | false => cases cs with | nil => exact absurd rfl htf | cons _ _ => rfl
              | true => cases cs with | nil => exact absurd rfl htt | cons _ _ => rfl
          rw [hBf]; simp only [boolToWord]
          exact (ComputesWithin.const' emptyOracle [] x).mono (by simp)

private theorem aDiag_cond_arith (n K : Nat) (hK : 1 ≤ K) :
    2 + 2 ^ (2 * n + 18) * K + 1 ≤ 2 ^ (2 * n + 20) * K := by
  have h4 : 2 ^ (2 * n + 20) = 4 * 2 ^ (2 * n + 18) := by
    rw [show 2 * n + 20 = (2 * n + 18) + 2 by omega, pow_add,
      show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
  have h1 : 1 ≤ 2 ^ (2 * n + 18) * K := Nat.mul_le_mul Nat.one_le_two_pow hK
  rw [h4, Nat.mul_assoc]; omega

/-- `A_diag` lies in `InEXP`. -/
theorem A_diag_inEXP : InEXP A_diag := by
  obtain ⟨cSP, hcSP⟩ : ∃ cSP, (natBits (encodeProg secretPathProg)).length = cSP := ⟨_, rfl⟩
  obtain ⟨cUE, hcUE⟩ : ∃ cUE, (natBits (encodeProg univEProg)).length = cUE := ⟨_, rfl⟩
  refine ⟨A_diagProg, 12 * cSP + 12 * cUE + 80, 2, fun x => ?_⟩
  let pN := BSTProg.unOp .lenBits
  let pE := BSTProg.comp (.unOp .natUnpairFst) pN
  let pCodeG := BSTProg.comp (.unOp .natUnpairFst) pE
  let pCodeE := BSTProg.comp (.unOp .natUnpairSnd) pE
  let pTwoN := BSTProg.binOp (.natOp .pow2) pN (.const [])
  let pSC := BSTProg.comp progStepCap pN
  let pBudG := BSTProg.cond (.binOp .natLt pSC pTwoN) pSC pTwoN
  let pRaw := BSTProg.comp .evalUnivPure (.binOp .pair pCodeG (.binOp .pair pBudG (.unOp .id)))
  let pAns := BSTProg.comp (.mapWordList B_fastProg) (.binOp .pair pN pRaw)
  let pOutE := BSTProg.comp .evalUnivPure
    (.binOp .pair pCodeE (.binOp .pair pTwoN (.binOp .pair (.unOp .id) pAns)))
  set n := x.length
  have hBig : 2 ^ (2 * n + 20) * (12 * cSP + 12 * cUE + 400) ≤
      2 ^ polyBound (12 * cSP + 12 * cUE + 80) 2 n := by
    clear hcSP hcUE
    set C := 12 * cSP + 12 * cUE + 80
    have h1 : 12 * cSP + 12 * cUE + 400 ≤ 2 ^ (C + 4) := by
      have hC1 : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
      have h16 : 2 ^ C * 16 = 2 ^ (C + 4) := (pow_add 2 C 4).symm
      have hC5 : 12 * cSP + 12 * cUE + 400 ≤ C * 16 := by dsimp [C]; omega
      have h16c : C * 16 ≤ 2 ^ (C + 4) := by rw [← h16]; exact Nat.mul_le_mul_right 16 hC1
      exact le_trans hC5 h16c
    have h2 : 2 ^ (2 * n + 20) * 2 ^ (C + 4) = 2 ^ (2 * n + C + 24) := by
      rw [← pow_add, show 2 * n + 20 + (C + 4) = 2 * n + C + 24 by omega]
    have h3 : 2 * n + C + 24 ≤ polyBound C 2 n := by
      have hC : 80 ≤ C := by dsimp [C]; omega
      have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by
        rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2n : 2 * n + 24 ≤ 80 * (n + 1) ^ 2 := by rw [hsq]; omega
      have hc2n : 2 * n + 24 ≤ C * (n + 1) ^ 2 := le_trans h2n (Nat.mul_le_mul_right _ hC)
      unfold polyBound; omega
    exact le_trans (Nat.mul_le_mul_left _ h1) (by rw [h2]; exact Nat.pow_le_pow_right (by omega) h3)
  have hMain : ComputesWithin emptyOracle A_diagProg x (boolToWord (A_diag x))
      (2 ^ (2 * n + 20) * (12 * cSP + 12 * cUE + 400)) := by
    apply ComputesWithin.cond (ComputesWithin.isAllTrue' emptyOracle x)
      (B₁ := 2 ^ (2 * n + 18) * (12 * cSP + 12 * cUE + 400)) _
      (aDiag_cond_arith n (12 * cSP + 12 * cUE + 400) (by omega))
    cases hall : x.all (· = true) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, A_diag, hall, boolToWord]
      exact (ComputesWithin.const' emptyOracle [] x).mono (by
        have h1 : 1 ≤ 2 ^ (2 * n + 18) := Nat.one_le_two_pow
        have h2 := Nat.mul_le_mul h1 (by omega : 1 ≤ 12 * cSP + 12 * cUE + 400)
        simpa using h2)
    | true =>
      simp only [wordToBool_boolToWord, ↓reduceIte, A_diag, hall]
      set e := (Nat.unpair n).1
      set budG := if stepCap n < 2 ^ n then stepCap n else 2 ^ n
      set raw := ((evalProg emptyOracle (decodeProg (Nat.unpair e).1) budG x).map Prod.fst).getD []
      set ans := (decodeWordList raw).map (B_fast n)
      set outE := ((evalProg emptyOracle (decodeProg (Nat.unpair e).2) (2 ^ n)
        (pairWord x ans)).map Prod.fst).getD []
      have hn_len : (natBits n).length ≤ n := natBits_length_le n
      have he_le : e ≤ n := Nat.unpair_left_le n
      have hcg_le : (Nat.unpair e).1 ≤ n := le_trans (Nat.unpair_left_le e) he_le
      have hce_le : (Nat.unpair e).2 ≤ n := le_trans (Nat.unpair_right_le e) he_le
      have h2n_len : (natBits (2 ^ n)).length = n + 1 := natBits_pow2_len n
      have hk_le : logParam n ≤ n := by
        unfold logParam; exact Nat.le_of_lt_succ (Nat.log_lt_self 2 (Nat.succ_ne_zero n))
      have hbudG_le : budG ≤ 2 ^ n := by dsimp [budG]; split_ifs <;> omega
      have hbudG_len : (natBits budG).length ≤ n + 1 := by
        dsimp [budG]; split_ifs with hlt
        · rw [natBits_length]
          have hle := natBitsLen_le_log_succ (stepCap n)
          have hlog : Nat.log 2 (stepCap n + 1) ≤ n := by
            have := Nat.log_mono_right (b := 2) (show stepCap n + 1 ≤ 2 ^ n by omega)
            rwa [Nat.log_pow (by omega : 1 < 2)] at this
          omega
        · rw [h2n_len]
      have hN : ComputesWithin emptyOracle pN x (natBits n) (n + 1) :=
        ComputesWithin.lenBits' emptyOracle x
      have hE : ComputesWithin emptyOracle pE x (natBits e) (2 * n + 3) :=
        ComputesWithin.comp hN (by
          simpa [evalUnPrim, e] using ComputesWithin.unOp emptyOracle .natUnpairFst (natBits n)
            (B := n + 1) (by
              simp only [evalUnPrim, bitsToNat_natBits]
              have := natBits_length_le (Nat.unpair n).1; dsimp [e] at he_le; omega)) (by omega)
      have hCodeG : ComputesWithin emptyOracle pCodeG x (natBits (Nat.unpair e).1) (3 * n + 5) :=
        ComputesWithin.comp hE (by
          simpa [evalUnPrim] using ComputesWithin.unOp emptyOracle .natUnpairFst (natBits e)
            (B := n + 1) (by
              simp only [evalUnPrim, bitsToNat_natBits]
              have := natBits_length_le (Nat.unpair e).1; omega)) (by omega)
      have hCodeE : ComputesWithin emptyOracle pCodeE x (natBits (Nat.unpair e).2) (3 * n + 5) :=
        ComputesWithin.comp hE (by
          simpa [evalUnPrim] using ComputesWithin.unOp emptyOracle .natUnpairSnd (natBits e)
            (B := n + 1) (by
              simp only [evalUnPrim, bitsToNat_natBits]
              have := natBits_length_le (Nat.unpair e).2; omega)) (by omega)
      have hTwoN : ComputesWithin emptyOracle pTwoN x (natBits (2 ^ n)) (2 * n + 6) :=
        ComputesWithin.pow2' hN (by omega)
      have hSC : ComputesWithin emptyOracle pSC x (natBits (stepCap n)) (9 * n + 2 * n ^ 2 + 64) :=
        ComputesWithin.comp hN ((progStepCap_computes n).mono (B₂ := 8 * n + 2 * n ^ 2 + 60) (by
          have : logParam n ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk_le 2; omega)) (by omega)
      have hBudG : ComputesWithin emptyOracle pBudG x (natBits budG) (20 * n + 4 * n ^ 2 + 145) := by
        have hLt := ComputesWithin.natLt' hSC hTwoN (B := 11 * n + 2 * n ^ 2 + 74) (by omega)
        apply ComputesWithin.cond hLt (B₁ := 9 * n + 2 * n ^ 2 + 66) _ (by omega)
        by_cases hlt : stepCap n < 2 ^ n
        · simp only [hlt, decide_true, wordToBool_boolToWord, ↓reduceIte, budG]; exact hSC.mono (by omega)
        · simp only [hlt, decide_false, wordToBool_boolToWord, ↓reduceIte, budG]; exact hTwoN.mono (by omega)
      have hRaw : ComputesWithin emptyOracle pRaw x raw (2 ^ n + 34 * n + 4 * n ^ 2 + 170) := by
        have hP2 := ComputesWithin.pair' hBudG (ComputesWithin.id' emptyOracle x)
          (B := 24 * n + 4 * n ^ 2 + 152) (by omega)
        have hArg := ComputesWithin.pair' hCodeG hP2 (B := 33 * n + 4 * n ^ 2 + 165) (by
          rw [pairWord_length]; have := natBits_length_le (Nat.unpair e).1; omega)
        have hu := ComputesWithin.evalUnivPure emptyOracle (natBits (Nat.unpair e).1)
          (natBits budG) x (B := 2 ^ n + 1) (by simp; omega)
        simpa [pRaw, raw, bitsToNat_natBits] using ComputesWithin.comp hArg hu (by omega)
      have hraw_len : raw.length ≤ n + 2 ^ n := by
        unfold raw
        cases h : evalProg emptyOracle (decodeProg (Nat.unpair e).1) budG x with
        | none => simp
        | some p => simp only [Option.map_some, Option.getD_some]; have ⟨hu, hl⟩ := evalProg_bounds budG h; omega
      have hPairNRaw := ComputesWithin.pair' hN hRaw
        (B := 2 * 2 ^ n + 38 * n + 4 * n ^ 2 + 180) (by omega)
      set Bq := 34 * 2 ^ n + 64 * n + 12 * cSP + 12 * cUE + 200
      have hMap : ComputesWithin emptyOracle (.mapWordList B_fastProg) (pairWord (natBits n) raw)
          ans ((n + 2 ^ n) * (Bq + 1) + 2) := by
        have hm := ComputesWithin.mapWordList (O := emptyOracle) (Pm := B_fastProg)
          (ctx := natBits n) (raw := raw) (ansF := fun q => boolToWord (B_fast n q))
          (Bq := Bq) (B := (n + 2 ^ n) * (Bq + 1) + 2)
          (fun q hq => by
            have hql : q.length ≤ n + 2 ^ n := le_trans (mem_decodeWordList_length_le hq) hraw_len
            exact (B_fastProg_computes n q).mono (by rw [hcSP, hcUE]; dsimp [Bq]; omega))
          (by
            have hdl : (decodeWordList raw).length ≤ n + 2 ^ n :=
              le_trans (decodeWordList_length_le raw) hraw_len
            have := Nat.mul_le_mul_right (Bq + 1) hdl; omega)
        simpa [ans, wordToBool_boolToWord] using hm
      have hAns : ComputesWithin emptyOracle pAns x ans
          (2 * 2 ^ n + 38 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 185) :=
        ComputesWithin.comp hPairNRaw hMap (by omega)
      have hans_len : ans.length ≤ n + 2 ^ n := by
        simp only [ans, List.length_map]; exact le_trans (decodeWordList_length_le raw) hraw_len
      have hOutE : ComputesWithin emptyOracle pOutE x outE
          (6 * 2 ^ n + 62 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 230) := by
        have hPairXAns := ComputesWithin.pair' (ComputesWithin.id' emptyOracle x) hAns
          (B := 3 * 2 ^ n + 42 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 195) (by omega)
        have hP2 := ComputesWithin.pair' hTwoN hPairXAns
          (B := 4 * 2 ^ n + 49 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 210)
          (by rw [h2n_len, pairWord_length]; omega)
        have hArgE := ComputesWithin.pair' hCodeE hP2
          (B := 5 * 2 ^ n + 62 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 225) (by
            rw [pairWord_length, h2n_len, pairWord_length]
            have := natBits_length_le (Nat.unpair e).2; omega)
        have hu := ComputesWithin.evalUnivPure emptyOracle (natBits (Nat.unpair e).2)
          (natBits (2 ^ n)) (pairWord x ans) (B := 2 ^ n + 1) (by simp)
        simpa [pOutE, outE, bitsToNat_natBits] using ComputesWithin.comp hArgE hu (by omega)
      have hNot := ComputesWithin.comp hOutE (ComputesWithin.notBool' emptyOracle outE)
        (B := 6 * 2 ^ n + 62 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 235) (by omega)
      have hfinal : 6 * 2 ^ n + 62 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 235 ≤
          2 ^ (2 * n + 18) * (12 * cSP + 12 * cUE + 400) := by
        set K := 12 * cSP + 12 * cUE + 400
        have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
        have hsq : n ^ 2 ≤ 2 ^ (2 * n) :=
          le_trans (Nat.pow_le_pow_left hn2 2) (by rw [← pow_mul, Nat.mul_comm])
        have h2n_sq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
        have h1_2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h1_22n : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
        have hBq_le : Bq + 1 ≤ K * 2 ^ n := by
          have hb : Bq + 1 ≤ 34 * 2 ^ n + 64 * 2 ^ n + (12 * cSP + 12 * cUE + 201) * 2 ^ n := by
            have h64 : 64 * n ≤ 64 * 2 ^ n := Nat.mul_le_mul_left 64 hn2
            have h201 : 12 * cSP + 12 * cUE + 201 ≤ (12 * cSP + 12 * cUE + 201) * 2 ^ n :=
              le_trans (by omega) (Nat.mul_le_mul_left _ h1_2n)
            dsimp [Bq]; omega
          rw [← Nat.add_mul, ← Nat.add_mul] at hb
          exact le_trans hb (Nat.mul_le_mul_right _ (by dsimp [K]; omega))
        have hmul : (n + 2 ^ n) * (Bq + 1) ≤ (2 * K) * 2 ^ (2 * n) := by
          have hm := Nat.mul_le_mul (by omega : n + 2 ^ n ≤ 2 * 2 ^ n) hBq_le
          rwa [Nat.mul_assoc, Nat.mul_left_comm (2 ^ n) K (2 ^ n), h2n_sq, ← Nat.mul_assoc] at hm
        have hpre : 6 * 2 ^ n + 62 * n + 4 * n ^ 2 + 235 ≤ K * 2 ^ (2 * n) := by
          have h2le : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
          have hk400 : 400 * 2 ^ (2 * n) ≤ K * 2 ^ (2 * n) := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
          omega
        have htot : 6 * 2 ^ n + 62 * n + 4 * n ^ 2 + (n + 2 ^ n) * (Bq + 1) + 235 ≤
            4 * (K * 2 ^ (2 * n)) := by
          have h12 : (2 * K) * 2 ^ (2 * n) + K * 2 ^ (2 * n) = (3 * K) * 2 ^ (2 * n) := by
            rw [← Nat.add_mul, show 2 * K + K = 3 * K by omega]
          have h34 : 3 * (K * 2 ^ (2 * n)) ≤ 4 * (K * 2 ^ (2 * n)) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.mul_assoc 3] at h12; omega
        have h18 : 2 ^ (2 * n + 18) = 2 ^ 18 * 2 ^ (2 * n) := by rw [pow_add, Nat.mul_comm]
        have h218 : 4 ≤ 2 ^ 18 := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        rw [h18, Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * n)) K]
        exact le_trans htot (Nat.mul_le_mul_right _ h218)
      exact hNot.mono hfinal
  exact hMain.mono hBig

/-- **Non-Reducibility Separation:** `A_diag` is not polynomial-time truth-table reducible to
`B_tree` (`¬ (A_diag ≤_{tt}^p B_tree)`). -/
theorem not_redTTP_A_diag_B_tree : ¬ RedTTP A_diag B_tree := by
  rintro ⟨Pg, Pe, cg, dg, ce, de, hall⟩
  set e := Nat.pair (encodeProg Pg) (encodeProg Pe)
  -- Threshold 1: `polyBound cg dg n ≤ stepCap n`
  have hT1 : ∃ N1 : Nat, ∀ n ≥ N1, polyBound cg dg n ≤ stepCap n := by
    set K1 := dg + Nat.log 2 (2 * cg + 2) + 4
    refine ⟨2 ^ K1, fun n hn => ?_⟩
    set k := logParam n
    have hk_ge : K1 ≤ k := by
      have : 2 ^ K1 ≤ n + 1 := by omega
      exact (Nat.le_log_iff_pow_le (by omega) (Nat.succ_ne_zero n)).mpr this
    have hn1 : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
    have hc : 2 * cg + 2 < 2 ^ (Nat.log 2 (2 * cg + 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (2 * cg + 2)
    have hpow : (n + 1) ^ dg ≤ 2 ^ (dg * (k + 1)) := by
      rw [Nat.mul_comm dg, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt hn1) dg
    have hpb := polyBound_le_mul_pow cg dg n
    have hexp : Nat.log 2 (2 * cg + 2) + 1 + dg * (k + 1) ≤ k ^ 2 := by
      have hk1 : K1 * k ≤ k * k := Nat.mul_le_mul_right k hk_ge
      rw [← pow_two] at hk1
      have hmul : (dg + Nat.log 2 (2 * cg + 2) + 4) * k = dg * k + Nat.log 2 (2 * cg + 2) * k + 4 * k := by
        rw [Nat.add_mul, Nat.add_mul]
      have hd1 : dg ≤ dg * k := Nat.le_mul_of_pos_right dg (by dsimp [K1] at hk_ge; omega)
      have hc1 : Nat.log 2 (2 * cg + 2) ≤ Nat.log 2 (2 * cg + 2) * k :=
        Nat.le_mul_of_pos_right _ (by dsimp [K1] at hk_ge; omega)
      have hdg : dg * (k + 1) = dg * k + dg := Nat.mul_add_one dg k
      dsimp [K1] at hk_ge hk1; rw [hmul] at hk1; rw [hdg]; omega
    have hmul := Nat.mul_le_mul (Nat.le_of_lt hc) hpow
    rw [← pow_add] at hmul
    exact le_trans hpb (le_trans hmul (Nat.pow_le_pow_right (by omega) hexp))
  obtain ⟨N1, hN1⟩ := hT1
  -- Threshold 2: `spTime m' ≤ 2 ^ n` for every `m' ≤ n + polyBound cg dg n`
  set D1 := dg + Nat.log 2 (2 * cg + 4) + 3
  set C2 := 4 * D1 ^ 2 + 12 * D1 + 40
  obtain ⟨N2, hN2⟩ := exists_quad_log_le_self C2
  -- Threshold 3: evaluator polynomial time `polyBound ce de (2*n + 1 + (n + polyBound cg dg n)) ≤ 2 ^ n`
  have hT3 : ∃ N3 : Nat, ∀ n ≥ N3,
      polyBound ce de (2 * n + 1 + (n + polyBound cg dg n)) ≤ 2 ^ n := by
    let c1 := cg + 4; let d1 := max dg 1
    have h1 : ∀ n, 2 * n + 1 + (n + polyBound cg dg n) ≤ polyBound c1 d1 n := by
      intro n
      have ha := polyBound_mono_params (n := n) (le_refl cg) (le_max_left dg 1)
      have hlin : n + 1 ≤ (n + 1) ^ d1 := Nat.le_self_pow (by omega) _
      have hpow : 1 ≤ (n + 1) ^ d1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      dsimp only [c1, d1] at ha hlin hpow ⊢; unfold polyBound at ha ⊢
      have h3n : 3 * (n + 1) ≤ 3 * (n + 1) ^ d1 := Nat.mul_le_mul_left 3 hlin
      rw [Nat.add_mul]; omega
    obtain ⟨N3, hN3⟩ := exists_polyBound_le_two_pow (ce * (2 * c1 + 2) ^ de + ce) (de * d1)
    exact ⟨N3, fun n hn => le_trans (le_trans (polyBound_mono (h1 n))
      (polyBound_comp_le ce de c1 d1 n)) (hN3 n hn)⟩
  obtain ⟨N3, hN3⟩ := hT3
  -- Pick `n = Nat.pair e t` above all thresholds
  set t := max (max N1 N2) (max N3 (max (2 ^ (e + 1)) 64))
  set n := Nat.pair e t
  have hn_ge_t : t ≤ n := Nat.right_le_pair e t
  have hn_N1 : N1 ≤ n := by omega
  have hn_N2 : N2 ≤ n := by omega
  have hn_N3 : N3 ≤ n := by omega
  have hn_64 : 64 ≤ n := by omega
  have he_lt_k : e < logParam n := by
    have h1 : 2 ^ (e + 1) ≤ n + 1 := by omega
    have h2 : e + 1 ≤ logParam n := (Nat.le_log_iff_pow_le (by omega) (Nat.succ_ne_zero n)).mpr h1
    omega
  have hsc_lt_2n : stepCap n < 2 ^ n := by
    unfold stepCap
    apply Nat.pow_lt_pow_right (by omega)
    have h6 : 6 ≤ logParam n := by
      have : 2 ^ 6 ≤ n + 1 := by omega
      exact (Nat.le_log_iff_pow_le (by omega) (Nat.succ_ne_zero n)).mpr this
    have hsq : logParam n ^ 2 < 2 ^ logParam n - 1 := by
      have hk := sq_le_two_pow (n := logParam n) (by omega)
      -- Since `logParam n ≥ 6`, `k^2 + 2 ≤ 2^k`
      have h6_strict : ∀ m ≥ 6, m ^ 2 + 2 ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ r ih =>
          by_cases hr : 6 ≤ r
          · have ihr := ih hr
            have hsq' : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by
              rw [pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, pow_two]; omega
            have hr2 : 2 * r + 1 ≤ r ^ 2 := by
              rw [pow_two]; exact le_trans (by omega) (Nat.mul_le_mul_left r hr)
            rw [hsq', pow_succ 2 r]; omega
          · have : r = 5 := by omega
            subst this; decide
      have := h6_strict (logParam n) h6
      omega
    have hpow : 2 ^ logParam n ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    omega
  -- Witness input `x = 1^n`
  set x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  obtain ⟨raw, u1, u2, hPg, hPe⟩ := hall x
  rw [hx_len] at hPg
  have hPg_le : polyBound cg dg n ≤ stepCap n := hN1 n hn_N1
  have hPg_sc : evalProg emptyOracle Pg (stepCap n) x = some (raw, u1) :=
    evalProg_mono hPg hPg_le
  have hraw_len : raw.length ≤ n + polyBound cg dg n := by
    have ⟨hu1, hlen⟩ := evalProg_bounds (polyBound cg dg n) hPg; omega
  -- Prove `B_fast n q = B_tree q` for EVERY `q ∈ decodeWordList raw`
  have hsp_ok : ∀ m' ≤ n + polyBound cg dg n, spTime m' ≤ 2 ^ n := by
    intro m' hm'
    have hm1 : m' + 1 ≤ 2 ^ (D1 * (logParam n + 1)) := by
      have hn1 : n + 1 < 2 ^ (logParam n + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
      have hc : 2 * cg + 4 < 2 ^ (Nat.log 2 (2 * cg + 4) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (2 * cg + 4)
      have hge1 : 1 ≤ (n + 1) ^ dg := Nat.one_le_pow dg (n + 1) (Nat.succ_pos n)
      have hpb : m' + 1 ≤ (2 * cg + 4) * (n + 1) ^ (dg + 1) := by
        have hp1 := polyBound_mono_params (n := n) (le_refl cg) (Nat.le_succ dg)
        have h1 : n + 1 ≤ (n + 1) ^ (dg + 1) := Nat.le_self_pow (Nat.succ_ne_zero dg) _
        have h2 := le_trans hm' (le_trans (Nat.add_le_add_left hp1 n)
          (Nat.add_le_add_left (polyBound_le_mul_pow cg (dg + 1) n) n))
        have h4 : 1 ≤ (n + 1) ^ (dg + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hdist : (2 * cg + 4) * (n + 1) ^ (dg + 1) =
            (2 * cg + 2) * (n + 1) ^ (dg + 1) + (n + 1) ^ (dg + 1) + (n + 1) ^ (dg + 1) := by
          rw [show 2 * cg + 4 = (2 * cg + 2) + 1 + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega
      have hpow : (n + 1) ^ (dg + 1) ≤ 2 ^ ((dg + 1) * (logParam n + 1)) := by
        rw [Nat.mul_comm (dg + 1), pow_mul]; exact Nat.pow_le_pow_left (Nat.le_of_lt hn1) _
      have hexp : Nat.log 2 (2 * cg + 4) + 1 + (dg + 1) * (logParam n + 1) ≤
          D1 * (logParam n + 1) := by
        dsimp [D1]
        have h2 : Nat.log 2 (2 * cg + 4) ≤ Nat.log 2 (2 * cg + 4) * (logParam n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
      have hmul := Nat.mul_le_mul (Nat.le_of_lt hc) hpow
      rw [← pow_add] at hmul
      exact le_trans hpb (le_trans hmul (Nat.pow_le_pow_right (by omega) hexp))
    have hkm' : logParam m' ≤ D1 * (logParam n + 1) := by
      unfold logParam
      have := Nat.log_mono_right (b := 2) hm1
      rwa [Nat.log_pow (by omega : 1 < 2)] at this
    have hexp2 : 4 * logParam m' ^ 2 + 12 * logParam m' + 40 ≤
        C2 * (logParam n + 1) ^ 2 := by
      have hsq : logParam m' ^ 2 ≤ D1 ^ 2 * (logParam n + 1) ^ 2 := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hkm' 2
      have hlin : logParam n + 1 ≤ (logParam n + 1) ^ 2 := Nat.le_self_pow (by omega) _
      have hone : 1 ≤ (logParam n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      have ha := Nat.mul_le_mul_left 4 hsq
      have hb := Nat.mul_le_mul_left 12 (le_trans hkm' (Nat.mul_le_mul_left D1 hlin))
      have hc' : 40 ≤ 40 * (logParam n + 1) ^ 2 := le_trans (by omega) (Nat.mul_le_mul_left 40 hone)
      have hd1 : D1 ≤ D1 ^ 2 := Nat.le_self_pow (by omega) D1
      have hd2 : 12 * D1 * (logParam n + 1) ^ 2 ≤ (12 * D1) * (logParam n + 1) ^ 2 := le_refl _
      rw [← Nat.mul_assoc] at ha hb; dsimp [C2]
      have hsum : 4 * D1 ^ 2 * (logParam n + 1) ^ 2 + 12 * D1 * (logParam n + 1) ^ 2 + 40 * (logParam n + 1) ^ 2 =
          (4 * D1 ^ 2 + 12 * D1 + 40) * (logParam n + 1) ^ 2 := by
        rw [Nat.add_mul, Nat.add_mul]
      omega
    exact Nat.pow_le_pow_right (by omega) (le_trans hexp2 (hN2 n hn_N2))
  have hagree : ∀ q ∈ decodeWordList raw, B_fast n q = B_tree q := by
    intro q hq
    have hq_len : q.length ≤ n + polyBound cg dg n :=
      le_trans (mem_decodeWordList_length_le hq) hraw_len
    unfold B_fast B_tree
    cases h1 : unpairWord q with
    | none => rfl
    | some r1 =>
      rcases r1 with ⟨tag, rest⟩
      have hq1 := unpairWord_sound h1
      cases tag with
      | nil => rfl
      | cons b bs =>
        cases bs with
        | cons _ _ => cases b <;> rfl
        | nil =>
          cases b with
          | false =>
            dsimp only
            cases h2 : unpairWord rest with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨a, w⟩
              have hq2 := unpairWord_sound h2
              have ha_le : a.length ≤ n + polyBound cg dg n := by
                rw [hq1, hq2, pairWord_length, pairWord_length] at hq_len; omega
              obtain ⟨usp, husp⟩ := (secretPathProg_computes a.length).mono (hsp_ok a.length ha_le)
              simp only [husp, Option.map_some, Option.getD_some]
          | true =>
            dsimp only
            cases h2 : unpairWord rest with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨a, w⟩
              have hq2 := unpairWord_sound h2
              have ha_le : a.length ≤ n + polyBound cg dg n := by
                rw [hq1, hq2, pairWord_length, pairWord_length] at hq_len; omega
              by_cases hlt : a.length < n
              · simp only [hlt, ↓reduceIte]
                obtain ⟨usp, husp⟩ := (secretPathProg_computes a.length).mono (hsp_ok a.length ha_le)
                have hue_le : 2 ^ (a.length / 2) + 40 * a.length + 100 ≤ 2 ^ n := by
                  have hhalf : 2 ^ (a.length / 2) ≤ 2 ^ (n - 2) :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  have hlin : 40 * a.length + 100 ≤ 2 ^ (n - 2) := by
                    have hsq : (n - 2) ^ 2 ≤ 2 ^ (n - 2) := sq_le_two_pow (by omega)
                    have hmul : 43 * (n - 2) ≤ (n - 2) ^ 2 := by
                      rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega : 43 ≤ n - 2)
                    omega
                  have hadd : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
                    rw [show n - 1 = (n - 2) + 1 by omega, nat_pow2_double]
                  have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                obtain ⟨uue, huue⟩ := (univEProg_computes a).mono hue_le
                simp only [husp, huue, Option.map_some, Option.getD_some, wordToBool_boolToWord]
              · simp only [hlt, ↓reduceIte]
                have hm_ge : n ≤ a.length := by omega
                have he_m : e < logParam a.length :=
                  lt_of_lt_of_le he_lt_k (Nat.log_mono_right (by omega))
                have hsc_mono : stepCap n ≤ stepCap a.length :=
                  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) 2)
                have hraw_eq : genRawFor e n (stepCap a.length) = raw := by
                  unfold genRawFor
                  have hpg' : evalProg emptyOracle (decodeProg (Nat.unpair e).1) (stepCap a.length)
                      (List.replicate n true) = some (raw, u1) := by
                    have hdec : decodeProg (Nat.unpair e).1 = Pg := by
                      simp [e, decodeProg_encodeProg]
                    rw [hdec]
                    exact evalProg_mono hPg_sc hsc_mono
                  simp [hpg']
                have hq_eq : q = tag1 a w := by rw [hq1, hq2]; rfl
                have hne : w ≠ secretPath a.length := by
                  intro hw_eq
                  have hmem : tag1 a (secretPath a.length) ∈
                      decodeWordList (genRawFor e n (stepCap a.length)) := by
                    rw [hraw_eq, ← hw_eq, ← hq_eq]; exact hq
                  exact secretPath_avoids he_m hm_ge rfl hmem
                simp [hne]
  have hans_eq : (decodeWordList raw).map (B_fast n) = (decodeWordList raw).map B_tree :=
    List.map_congr_left hagree
  -- Contradict `A_diag x`!
  have hPe_le : polyBound ce de (pairWord x ((decodeWordList raw).map B_tree)).length ≤ 2 ^ n := by
    have hlen : (pairWord x ((decodeWordList raw).map B_tree)).length ≤
        2 * n + 1 + (n + polyBound cg dg n) := by
      rw [pairWord_length, hx_len, List.length_map]
      have := decodeWordList_length_le raw; omega
    exact le_trans (polyBound_mono hlen) (hN3 n hn_N3)
  have hPe_2n : evalProg emptyOracle Pe (2 ^ n) (pairWord x ((decodeWordList raw).map B_tree)) =
      some (boolToWord (A_diag x), u2) := evalProg_mono hPe hPe_le
  have hA_eval : A_diag x = !(A_diag x) := by
    have hallT : x.all (· = true) = true := by simp [x]
    have hraw_step : ((evalProg emptyOracle (decodeProg (Nat.unpair (Nat.unpair x.length).1).1)
        (if stepCap x.length < 2 ^ x.length then stepCap x.length else 2 ^ x.length) x).map
        Prod.fst).getD [] = raw := by
      rw [hx_len]; simp only [hsc_lt_2n, ↓reduceIte]
      have h1 : (Nat.unpair n).1 = e := by simp [n]
      rw [h1]
      have h2 : decodeProg (Nat.unpair e).1 = Pg := by simp [e]
      rw [h2, hPg_sc]; rfl
    have hPe_step : ((evalProg emptyOracle (decodeProg (Nat.unpair (Nat.unpair x.length).1).2)
        (2 ^ x.length) (pairWord x ((decodeWordList raw).map (B_fast x.length)))).map
        Prod.fst).getD [] = boolToWord (A_diag x) := by
      rw [hx_len, hans_eq]
      have h1 : (Nat.unpair n).1 = e := by simp [n]
      rw [h1]
      have h2 : decodeProg (Nat.unpair e).2 = Pe := by simp [e]
      rw [h2, hPe_2n]; rfl
    conv_lhs => unfold A_diag
    simp only [hallT, ↓reduceIte, hraw_step, hPe_step, wordToBool_boolToWord]
  cases hAx : A_diag x <;> simp [hAx] at hA_eval

/-- **Flagship Theorem 2 (BST 1993 — `EXP` Adaptive Turing vs. Ladner–Lynch Logspace Separation):**
There exists a concrete language `B_tree ∈ InEXP` that is `≤_T^p`-complete for `InEXP` yet fails
to be `≤_{tt}^p`-complete—and hence, via `bst93_ll_logspace_turing_subset_poly_tt`, fails to be
`≤_T^{LL-L}`-complete, `≤_{tt}^L`-complete, or `≤_m^L`-complete for `InEXP`. -/
theorem bst93_exp_poly_turing_complete_not_ll_logspace_complete :
    ∃ B : Word → Bool,
      InEXP B ∧
      IsComplete InEXP RedTuringP B ∧
      ¬ IsComplete InEXP RedTTP B ∧
      ¬ IsComplete InEXP RedTuringLLL B ∧
      ¬ IsComplete InEXP RedTTL B ∧
      ¬ IsComplete InEXP RedManyOneL B := by
  refine ⟨B_tree, B_tree_inEXP, B_tree_redTuringP_complete, ?_, ?_, ?_, ?_⟩
  · intro h; exact not_redTTP_A_diag_B_tree (h.2 A_diag A_diag_inEXP)
  · intro h; exact not_redTTP_A_diag_B_tree
      (bst93_ll_logspace_turing_subset_poly_tt (h.2 A_diag A_diag_inEXP))
  · intro h; exact not_redTTP_A_diag_B_tree (redTTL_to_redTTP (h.2 A_diag A_diag_inEXP))
  · intro h; exact not_redTTP_A_diag_B_tree
      (redManyOneP_to_redTTP (redManyOneL_to_redManyOneP (h.2 A_diag A_diag_inEXP)))

/-! ## Section 4: Ruzzo–Simon–Tompa `O(log n)`-Query-Length Separation on `EXP`

Every query `q` issued by a Ruzzo–Simon–Tompa oracle machine satisfies
`|q| ≤ qC * ⌊log₂(|x| + 1)⌋ + qB`, so simulating the `EXP`-complete oracle `univE` on every
such query costs `2 ^ (|q| / 2) + O(|q|) ≤ poly(|x|)`. Consequently, every language
`≤_T^{RST-L}`-reducible to `univE` lies in `InP`, while direct diagonalization yields
`diagP ∈ InEXP \ InP`. Thus `univE` is `≤_m^L`-complete for `InEXP` yet NOT
`≤_T^{RST-L}`-complete for `InEXP`. -/

/-- Any language `≤_T^{RST-L}`-reducible to `univE` lies in `InP`, because each `O(log n)`-length
query to `univE` can be answered inline in polynomial time via `univEProg`. -/
theorem inP_of_redTuringRSTL_univE (L : Word → Bool) (h : RedTuringRSTL L univE) : InP L := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨cm, dm, hpm⟩ := cfgCount_poly M.base
  set K := 2 ^ M.qB + 40 * M.qC + 40 * M.qB + 110
  set dQ := max M.qC 1
  refine ⟨.runRSTWith M univEProg, (2 * cm + 2) * (K + 2) + 6, dm + dQ, fun x => ?_⟩
  set n := x.length
  set Bq := K * (n + 1) ^ dQ
  have hpow_q : ∀ q : Word, q.length ≤ rstQueryBound M.qC M.qB n →
      2 ^ (q.length / 2) + 40 * q.length + 100 ≤ Bq := by
    intro q hq
    have hlog_pow : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hlog_le : Nat.log 2 (n + 1) ≤ n + 1 := Nat.le_of_lt (Nat.log_lt_self 2 (Nat.succ_ne_zero n))
    have h2q : 2 ^ (q.length / 2) ≤ 2 ^ M.qB * (n + 1) ^ M.qC := by
      have h1 : 2 ^ (q.length / 2) ≤ 2 ^ (M.qC * Nat.log 2 (n + 1) + M.qB) :=
        Nat.pow_le_pow_right (by omega) (by unfold rstQueryBound at hq; omega)
      have h2 : 2 ^ (M.qC * Nat.log 2 (n + 1) + M.qB) =
          2 ^ M.qB * (2 ^ Nat.log 2 (n + 1)) ^ M.qC := by
        rw [pow_add, Nat.mul_comm M.qC, pow_mul, Nat.mul_comm]
      have h3 : (2 ^ Nat.log 2 (n + 1)) ^ M.qC ≤ (n + 1) ^ M.qC :=
        Nat.pow_le_pow_left hlog_pow M.qC
      have h4 := Nat.mul_le_mul_left (2 ^ M.qB) h3
      omega
    have hp1 : (n + 1) ^ M.qC ≤ (n + 1) ^ dQ := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
    have hp2 : n + 1 ≤ (n + 1) ^ dQ := Nat.le_self_pow (by dsimp [dQ]; omega) _
    have hp3 : 1 ≤ (n + 1) ^ dQ := Nat.one_le_pow dQ (n + 1) (Nat.succ_pos n)
    have hq_lin : q.length ≤ M.qC * (n + 1) + M.qB := by
      have : M.qC * Nat.log 2 (n + 1) ≤ M.qC * (n + 1) := Nat.mul_le_mul_left M.qC hlog_le
      unfold rstQueryBound at hq; omega
    have hmul1 : 2 ^ M.qB * (n + 1) ^ M.qC ≤ 2 ^ M.qB * (n + 1) ^ dQ := Nat.mul_le_mul_left _ hp1
    have hmul2 : M.qC * (n + 1) ≤ M.qC * (n + 1) ^ dQ := Nat.mul_le_mul_left _ hp2
    have h2q_le : 2 ^ (q.length / 2) ≤ 2 ^ M.qB * (n + 1) ^ dQ := le_trans h2q hmul1
    have h40_1 : 40 * (M.qC * (n + 1)) ≤ 40 * M.qC * (n + 1) ^ dQ := by
      rw [Nat.mul_assoc 40 M.qC]; exact Nat.mul_le_mul_left 40 hmul2
    have h40_2 : 40 * M.qB + 100 ≤ (40 * M.qB + 100) * (n + 1) ^ dQ :=
      le_trans (by omega) (Nat.mul_le_mul_left _ hp3)
    have h40_le : 40 * q.length ≤ 40 * M.qC * (n + 1) ^ dQ + 40 * M.qB := by
      have := Nat.mul_le_mul_left 40 (le_trans hq_lin (Nat.add_le_add_right hmul2 M.qB))
      rw [Nat.mul_add, ← Nat.mul_assoc] at this; exact this
    dsimp [Bq, K]
    have hdist : (2 ^ M.qB + 40 * M.qC + 40 * M.qB + 110) * (n + 1) ^ dQ =
        2 ^ M.qB * (n + 1) ^ dQ + 40 * M.qC * (n + 1) ^ dQ +
          (40 * M.qB * (n + 1) ^ dQ + 110 * (n + 1) ^ dQ) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
    have h110 : 100 ≤ 110 * (n + 1) ^ dQ := le_trans (by omega) (Nat.mul_le_mul_left 110 hp3)
    have h40b : 40 * M.qB ≤ 40 * M.qB * (n + 1) ^ dQ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos n))
    rw [hdist]; omega
  have hcfg : cfgCount M.base n ≤ (2 * cm + 2) * (n + 1) ^ dm := polyBound_le_mul_pow cm dm n |>.trans' (hpm n)
  have hB : cfgCount M.base n + 1 + cfgCount M.base n * (Bq + 1) + 2 ≤
      polyBound ((2 * cm + 2) * (K + 2) + 6) (dm + dQ) n := by
    have hge_q : 1 ≤ (n + 1) ^ dQ := Nat.one_le_pow dQ (n + 1) (Nat.succ_pos n)
    have hge_m : 1 ≤ (n + 1) ^ dm := Nat.one_le_pow dm (n + 1) (Nat.succ_pos n)
    have hpow_mul : (n + 1) ^ dm * (n + 1) ^ dQ = (n + 1) ^ (dm + dQ) := (pow_add (n + 1) dm dQ).symm
    have hBq1 : Bq + 1 ≤ (K + 1) * (n + 1) ^ dQ := by
      rw [Nat.add_one_mul]; exact Nat.add_le_add_left hge_q Bq
    have hmul : cfgCount M.base n * (Bq + 1) ≤ (2 * cm + 2) * (K + 1) * (n + 1) ^ (dm + dQ) := by
      have hm := Nat.mul_le_mul hcfg hBq1
      rwa [Nat.mul_assoc, Nat.mul_left_comm ((n + 1) ^ dm) (K + 1) ((n + 1) ^ dQ), hpow_mul, ← Nat.mul_assoc] at hm
    have hge_tot : (n + 1) ^ dm ≤ (n + 1) ^ (dm + dQ) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hge_1 : 1 ≤ (n + 1) ^ (dm + dQ) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hcfg_tot : cfgCount M.base n ≤ (2 * cm + 2) * (n + 1) ^ (dm + dQ) :=
      le_trans hcfg (Nat.mul_le_mul_left _ hge_tot)
    have h3 : 3 ≤ 6 * (n + 1) ^ (dm + dQ) := le_trans (by omega) (Nat.mul_le_mul_left 6 hge_1)
    have hdist : ((2 * cm + 2) * (K + 2) + 6) * (n + 1) ^ (dm + dQ) =
        (2 * cm + 2) * (n + 1) ^ (dm + dQ) + (2 * cm + 2) * (K + 1) * (n + 1) ^ (dm + dQ) +
          6 * (n + 1) ^ (dm + dQ) := by
      have hc : (2 * cm + 2) * (K + 2) = (2 * cm + 2) + (2 * cm + 2) * (K + 1) := by
        rw [Nat.mul_add (2 * cm + 2) K 2, Nat.mul_add (2 * cm + 2) K 1, Nat.mul_one]; omega
      rw [Nat.add_mul, hc, Nat.add_mul]
    unfold polyBound; rw [hdist]; omega
  exact ComputesWithin.runRSTWith (hM x) (fun q hq => (univEProg_computes q).mono (hpow_q q hq)) hB

/-- Tally diagonal language `diagP ∈ InEXP \ InP`: on `1^n`, decodes program `(Nat.unpair n).1`,
simulates it for `2^n` fuel, and negates the resulting acceptance bit. -/
def diagP (x : Word) : Bool :=
  if x.all (· = true) then
    !(wordToBool (((evalProg emptyOracle (decodeProg (Nat.unpair x.length).1) (2 ^ x.length) x).map
      Prod.fst).getD []))
  else
    false

/-- `BSTProg` deciding `diagP` in exponential time. -/
def diagPProg : BSTProg :=
  let pN := BSTProg.unOp .lenBits
  let pCode := BSTProg.comp (.unOp .natUnpairFst) pN
  let pTwo := BSTProg.binOp (.natOp .pow2) pN (.const [])
  .cond (.unOp .isAllTrue)
    (.comp (.unOp .notBool)
      (.comp .evalUnivPure (.binOp .pair pCode (.binOp .pair pTwo (.unOp .id)))))
    (.const [])

/-- `diagP` lies in `InEXP`. -/
theorem diagP_inEXP : InEXP diagP := by
  refine ⟨diagPProg, 20, 1, fun x => ?_⟩
  set n := x.length
  let pN := BSTProg.unOp .lenBits
  let pCode := BSTProg.comp (.unOp .natUnpairFst) pN
  let pTwo := BSTProg.binOp (.natOp .pow2) pN (.const [])
  have hN := ComputesWithin.lenBits' emptyOracle x
  have hn_len : (natBits n).length ≤ n := natBits_length_le n
  have h2n_len : (natBits (2 ^ n)).length = n + 1 := natBits_pow2_len n
  have hc_len : (natBits (Nat.unpair n).1).length ≤ n :=
    le_trans (natBits_length_le _) (Nat.unpair_left_le n)
  have hBig : 2 ^ n + 18 * n + 40 ≤ 2 ^ polyBound 20 1 n := by
    have hn2 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : 2 ^ n + 18 * n + 40 ≤ 64 * 2 ^ n := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    have h2 : 64 * 2 ^ n = 2 ^ (n + 6) := by
      rw [show (64 : Nat) = 2 ^ 6 by decide, ← pow_add, Nat.add_comm]
    have h3 : n + 6 ≤ polyBound 20 1 n := by unfold polyBound; simp only [pow_one]; omega
    exact le_trans h1 (by rw [h2]; exact Nat.pow_le_pow_right (by omega) h3)
  have hMain : ComputesWithin emptyOracle diagPProg x (boolToWord (diagP x)) (2 ^ n + 18 * n + 40) := by
    apply ComputesWithin.cond (ComputesWithin.isAllTrue' emptyOracle x)
      (B₁ := 2 ^ n + 18 * n + 36) _ (by omega)
    cases hall : x.all (· = true) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, diagP, hall, boolToWord]
      exact (ComputesWithin.const' emptyOracle [] x).mono (by simp)
    | true =>
      simp only [wordToBool_boolToWord, ↓reduceIte, diagP, hall]
      have hCode : ComputesWithin emptyOracle pCode x (natBits (Nat.unpair n).1) (2 * n + 3) :=
        ComputesWithin.comp hN (by
          simpa [evalUnPrim] using ComputesWithin.unOp emptyOracle .natUnpairFst (natBits n)
            (B := n + 1) (by simp only [evalUnPrim, bitsToNat_natBits]; omega)) (by omega)
      have hTwo : ComputesWithin emptyOracle pTwo x (natBits (2 ^ n)) (2 * n + 6) :=
        ComputesWithin.pow2' hN (by omega)
      have hP2 := ComputesWithin.pair' hTwo (ComputesWithin.id' emptyOracle x) (B := 6 * n + 14)
        (by rw [h2n_len]; omega)
      have hArg := ComputesWithin.pair' hCode hP2 (B := 13 * n + 26)
        (by rw [pairWord_length, h2n_len]; omega)
      have hu := ComputesWithin.evalUnivPure emptyOracle (natBits (Nat.unpair n).1)
        (natBits (2 ^ n)) x (B := 2 ^ n + 1) (by simp)
      have hSim := ComputesWithin.comp hArg hu (B := 2 ^ n + 13 * n + 29) (by omega)
      rw [bitsToNat_natBits, bitsToNat_natBits] at hSim
      exact ComputesWithin.comp hSim (ComputesWithin.notBool' emptyOracle _) (by omega)
  exact hMain.mono hBig

/-- `diagP` does not lie in `InP` (unconditional time-hierarchy diagonalization `P ⊊ EXP`). -/
theorem diagP_not_inP : ¬ InP diagP := by
  rintro ⟨P, c, d, hP⟩
  obtain ⟨N, hN⟩ := exists_polyBound_le_two_pow c d
  set n := Nat.pair (encodeProg P) N
  set x := List.replicate n true
  have hx_len : x.length = n := List.length_replicate
  have hall : x.all (· = true) = true := by simp [x]
  obtain ⟨u, hu⟩ := hP x
  rw [hx_len] at hu
  have h2n := evalProg_mono hu (hN n (Nat.right_le_pair (encodeProg P) N))
  have hdiag : diagP x = !(diagP x) := by
    conv_lhs => unfold diagP
    simp only [hall, ↓reduceIte, hx_len, n, Nat.unpair_pair, decodeProg_encodeProg, h2n,
      Option.map_some, Option.getD_some, wordToBool_boolToWord]
  cases h : diagP x <;> simp [h] at hdiag

/-- **Flagship Theorem 3 (BST 1993 — Ruzzo–Simon–Tompa `O(log n)`-Query Separation on `EXP`):**
The universal exponential-time language `univE` is `≤_m^L`-complete for `InEXP` yet fails to be
`≤_T^{RST-L}`-complete for `InEXP`, yielding an unconditional separation `≤_T^{RST-L} ⊊ ≤_m^L`
on `InEXP`. -/
theorem bst93_rst_logspace_strict_lt_manyOne_logspace :
    InEXP univE ∧
    IsComplete InEXP RedManyOneL univE ∧
    ¬ IsComplete InEXP RedTuringRSTL univE ∧
    (∃ L : Word → Bool, InEXP L ∧ RedManyOneL L L ∧ ¬ RedTuringRSTL L univE) :=
  ⟨univE_inEXP, univE_redManyOneL_complete,
    fun hcomp => diagP_not_inP (inP_of_redTuringRSTL_univE diagP (hcomp.2 diagP diagP_inEXP)),
    ⟨diagP, diagP_inEXP, redManyOneL_refl diagP,
      fun hred => diagP_not_inP (inP_of_redTuringRSTL_univE diagP hred)⟩⟩

end PNP.BST93
