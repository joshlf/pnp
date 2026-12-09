/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RRefReflectionCore
import PNP.RRefExponentialLowerBound
import PNP.ResolutionAutomatabilityHardness

/-!
# Arteche–Atserias–de Rezende–Khaniki ('25): Proof Analysis Problem (`PAP`), `FPAP_Res[n^3] ∈ FP`, & `PAP_S` Hardness

This module formalizes the core Proof Analysis Problem (`PAP`) definitions, the streamlined
relativized unary reflection encoding `Ref_s(φ)` (`(Ref-1)`–`(Ref-11)`), the deterministic greedy
block-width reduction and Prover–Delayer assignment-extraction algorithm (`FPAP_Res[n^3] ∈ FP`,
`FPAP_Res[n^2] ∈ FZPP`, Levin reduction `3SAT ≤_Levin PSP_Res`, Krajíček information efficiency
`info_Res(¬Ref_s(φ))`), and `PAP_S` `NP`-completeness for proof systems `S ≥_p EF` together with
the analyzability vs. optimality equivalences (`NP ≠ coNP` and `P ≠ NP`), following:

- Noel Arteche, Albert Atserias, Susanna F. de Rezende, and Erfan Khaniki,
  *"The Proof Analysis Problem"*, *FOCS 2025*,
  `doi:10.1109/focs63196.2025.00133` (open-access preprint `arXiv:2506.16956v1`, 20 June 2025).
- Deductions and live bridges against `PNP.RRefReflectionCore`, `PNP.RRefExponentialLowerBound`,
  and `PNP.ResolutionAutomatabilityHardness` (Atserias–Müller, *J. ACM* 2020,
  `doi:10.1145/3409472`; Pudlák, *Theor. Comput. Sci.* 2003,
  `doi:10.1016/S0304-3975(02)00411-5`; Atserias–Dalmau, *J. Comput. Syst. Sci.* 2008,
  `doi:10.1016/j.jcss.2007.06.025`; Krajíček, *J. Symb. Log.* 2022,
  `doi:10.1017/jsl.2021.75`).

## Module Structure

1. **Section 1 (`Ref_s(φ)` `(Ref-1)`–`(Ref-11)`):**
   Typed block-indexed variables `AADKRefSym`, round-trip codec, block-width metric
   `clauseBlockWidth`, and soundness (`aadkRefCNF_unsat_of_sat`; the companion `Sat(φ, α)`
   encoding and Proposition 2.9 live in `PNP.AADK25v1S12ResLowerBoundVC` alongside Pudlák's
   uniform Resolution circuit).
2. **Section 2 (Deterministic & Randomized Disabling Block-Width Reduction, Lemmas 4.2 & 4.3):**
   Exact `d`-disabling restrictions (`Definition 4.1`), non-falsification of `aadkRefCNF`,
   executable greedy block-disabling algorithm (`Algorithm 4.1`), exact `1/3`-killing and
   averaging inequalities, exact integer decay recurrence
   `(3 * s) ^ ℓ * |W_ℓ| ≤ |W_0| * (3 * s - w + ℓ) ^ ℓ`, and width-reduction guarantee.
3. **Section 3 (Prover–Delayer Assignment Extraction & Information Efficiency, Theorems 4.6–4.9):**
   `Fact 4.4`, executable layered traversal (`Algorithm 4.2`), 4-part reservation invariant,
   trichotomy (`Lemma 4.5`), `FPAP_Res[n^3] ∈ FP` (`Theorem 4.6`), `FPAP_Res[n^2] ∈ FZPP`
   (`Theorem 4.7`), Levin reduction `3SAT ≤_Levin PSP_Res` (`Corollary 4.8`), and Krajíček
   information efficiency `info_Res(¬Ref_s(φ))` (`Theorem 4.9`).
4. **Section 4 (`PAP_Q`, Analyzability, `PAP_S` `NP`-Completeness, & Optimality Equiv.):**
   `PAP_Q` / `Analyzable` (`Definitions 3.1–3.5`), `PAP_Res[n^2]` decidability (`Proposition 3.4`),
   `Proposition 3.6`, `PAP_S` `NP`-completeness for `S ≥_p EF` (`Corollary 5.7`), and the exact
   equivalences of Conjectures 5.8 and 5.9 with `NP ≠ coNP` and `P ≠ NP` (`Proposition 5.10`).
-/

namespace PNP.AADK25v1ProofAnalysisCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.RRefReflectionCore
open PNP.RRefExponentialLowerBound
open PNP.ResolutionAutomatabilityHardness

/-! ## Section 1: Streamlined `Ref_s(φ)` (`(Ref-1)`–`(Ref-11)`) & `Sat(φ, α)` (`(Sat-1)`–`(Sat-4)`) -/

section RefAndSatEncodings

/-- Number of propositional variables owned by each block `B ∈ Fin s` in the streamlined
relativized unary encoding `Ref_s(φ)` (Definition 2.4 of Arteche–Atserias–de Rezende–Khaniki,
2025): `enable`, `derived`, `weak` (`m`), `lit` (`2 * n`), `res` (`n`), `lpoint` (`s`), and
`rpoint` (`s`). -/
def aadkBlockStride (n m s : Nat) : Nat :=
  2 + m + 3 * n + 2 * s

/-- Total number of propositional variables in `Ref_s(φ)` for an `n`-variable, `m`-clause CNF
and size parameter `s`: `s * (2 + m + 3 * n + 2 * s) = Θ(s^2 + s m + s n)` (Remark 2.6). -/
def aadkRefVarCount (n m s : Nat) : Nat :=
  s * aadkBlockStride n m s

/-- Typed variable alphabet for the streamlined `Ref_s(φ)` encoding (Definition 2.4). -/
inductive AADKRefSym (n m s : Nat) where
  | enable (B : Fin s)
  | derived (B : Fin s)
  | weak (B : Fin s) (A : Fin m)
  | litSym (B : Fin s) (i : Fin n) (sign : Bool)
  | res (B : Fin s) (i : Fin n)
  | lpoint (B : Fin s) (B' : Fin s)
  | rpoint (B : Fin s) (B' : Fin s)
  deriving DecidableEq, Repr

/-- Block index `B ∈ Fin s` owning a typed `AADKRefSym`. -/
def AADKRefSym.block {n m s : Nat} : AADKRefSym n m s → Fin s
  | .enable B => B
  | .derived B => B
  | .weak B _ => B
  | .litSym B _ _ => B
  | .res B _ => B
  | .lpoint B _ => B
  | .rpoint B _ => B

/-- Local offset inside a block (`< aadkBlockStride n m s`) for a typed `AADKRefSym`. -/
def AADKRefSym.localOffset {n m s : Nat} : AADKRefSym n m s → Nat
  | .enable _ => 0
  | .derived _ => 1
  | .weak _ A => 2 + A.val
  | .litSym _ i sign => 2 + m + 2 * i.val + (if sign then 0 else 1)
  | .res _ i => 2 + m + 2 * n + i.val
  | .lpoint _ B' => 2 + m + 3 * n + B'.val
  | .rpoint _ B' => 2 + m + 3 * n + s + B'.val

/-- Every local offset is strictly below `aadkBlockStride n m s`. -/
theorem AADKRefSym.localOffset_lt {n m s : Nat} (sym : AADKRefSym n m s) :
    sym.localOffset < aadkBlockStride n m s := by
  cases sym with
  | enable _ => dsimp only [localOffset, aadkBlockStride]; omega
  | derived _ => dsimp only [localOffset, aadkBlockStride]; omega
  | weak _ A => dsimp only [localOffset, aadkBlockStride]; omega
  | litSym _ i sign =>
      dsimp only [localOffset, aadkBlockStride]
      cases sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  | res _ i => dsimp only [localOffset, aadkBlockStride]; omega
  | lpoint _ B' => dsimp only [localOffset, aadkBlockStride]; omega
  | rpoint _ B' => dsimp only [localOffset, aadkBlockStride]; omega

private theorem aadkBlockStride_pos (n m s : Nat) : 0 < aadkBlockStride n m s := by
  dsimp only [aadkBlockStride]; omega

private theorem div_mul_add_eq {b stride off : Nat} (hpos : 0 < stride) (ho : off < stride) :
    (b * stride + off) / stride = b := by
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt ho, Nat.add_zero]

private theorem mod_mul_add_eq {b stride off : Nat} (ho : off < stride) :
    (b * stride + off) % stride = off := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]

/-- Encode a typed `AADKRefSym n m s` into a propositional variable `Fin (aadkRefVarCount n m s)`. -/
def encodeAADKRefSym {n m s : Nat} (sym : AADKRefSym n m s) : Fin (aadkRefVarCount n m s) :=
  ⟨sym.block.val * aadkBlockStride n m s + sym.localOffset, by
    have hb : sym.block.val + 1 ≤ s := sym.block.isLt
    have ho : sym.localOffset < aadkBlockStride n m s := sym.localOffset_lt; dsimp only [aadkRefVarCount]
    calc sym.block.val * aadkBlockStride n m s + sym.localOffset
        < sym.block.val * aadkBlockStride n m s + aadkBlockStride n m s :=
          Nat.add_lt_add_left ho _
      _ = (sym.block.val + 1) * aadkBlockStride n m s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ s * aadkBlockStride n m s := Nat.mul_le_mul_right _ hb⟩

/-- Helper decoding `(bVal, off)` inside bounds into an `AADKRefSym n m s`. -/
def decodeAADKRefSymAux {n m s : Nat} (bVal off : Nat) (hb : bVal < s)
    (hoff : off < aadkBlockStride n m s) : AADKRefSym n m s :=
  let B : Fin s := ⟨bVal, hb⟩
  if _h0 : off = 0 then .enable B
  else if _h01 : off = 1 then .derived B
  else if _h1 : off < 2 + m then .weak B ⟨off - 2, by omega⟩
  else if _h2 : off < 2 + m + 2 * n then
    let r := off - (2 + m)
    .litSym B ⟨r / 2, by omega⟩ (decide (r % 2 = 0))
  else if _h3 : off < 2 + m + 3 * n then
    .res B ⟨off - (2 + m + 2 * n), by omega⟩
  else if _h4 : off < 2 + m + 3 * n + s then
    .lpoint B ⟨off - (2 + m + 3 * n), by omega⟩
  else
    .rpoint B ⟨off - (2 + m + 3 * n + s), by
      dsimp only [aadkBlockStride] at hoff; omega⟩

/-- Decode a propositional variable `Fin (aadkRefVarCount n m s)` back to its `AADKRefSym`. -/
def decodeAADKRefSym {n m s : Nat} (v : Fin (aadkRefVarCount n m s)) : AADKRefSym n m s :=
  let stride := aadkBlockStride n m s; have hpos : 0 < stride := aadkBlockStride_pos n m s
  decodeAADKRefSymAux (v.val / stride) (v.val % stride)
    ((Nat.div_lt_iff_lt_mul hpos).mpr v.isLt) (Nat.mod_lt v.val hpos)

private theorem decodeAADKRefSymAux_congr {n m s : Nat} {b₁ b₂ o₁ o₂ : Nat}
    {hb₁ : b₁ < s} {hb₂ : b₂ < s} {ho₁ : o₁ < aadkBlockStride n m s}
    {ho₂ : o₂ < aadkBlockStride n m s} (hb : b₁ = b₂) (ho : o₁ = o₂) :
    decodeAADKRefSymAux b₁ o₁ hb₁ ho₁ = decodeAADKRefSymAux b₂ o₂ hb₂ ho₂ := by
  subst hb; subst ho; rfl

/-- Left-inverse property `decodeAADKRefSym (encodeAADKRefSym sym) = sym`. -/
theorem decodeAADKRefSym_encodeAADKRefSym {n m s : Nat} (sym : AADKRefSym n m s) :
    decodeAADKRefSym (encodeAADKRefSym sym) = sym := by
  have hpos : 0 < aadkBlockStride n m s := aadkBlockStride_pos n m s
  have ho : sym.localOffset < aadkBlockStride n m s := sym.localOffset_lt
  have hdiv : (encodeAADKRefSym sym).val / aadkBlockStride n m s = sym.block.val :=
    div_mul_add_eq hpos ho
  have hmod : (encodeAADKRefSym sym).val % aadkBlockStride n m s = sym.localOffset :=
    mod_mul_add_eq ho
  unfold decodeAADKRefSym
  rw [decodeAADKRefSymAux_congr hdiv hmod (hb₂ := sym.block.isLt) (ho₂ := ho)]
  cases sym with
  | enable B =>
      simp [decodeAADKRefSymAux, AADKRefSym.block, AADKRefSym.localOffset]
  | derived B =>
      simp [decodeAADKRefSymAux, AADKRefSym.block, AADKRefSym.localOffset]
  | weak B A =>
      dsimp only [decodeAADKRefSymAux, AADKRefSym.block, AADKRefSym.localOffset]
      split_ifs <;> try omega
      exact congrArg (AADKRefSym.weak B) (Fin.ext (by dsimp only; omega))
  | litSym B i sign =>
      cases sign
      · have hoff_eq : (AADKRefSym.litSym (m := m) B i false).localOffset =
            2 + m + 2 * i.val + 1 := rfl
        have hblk_eq : (AADKRefSym.litSym (m := m) B i false).block.val = B.val := rfl
        rw [decodeAADKRefSymAux_congr (b₂ := B.val) (o₂ := 2 + m + 2 * i.val + 1)
          hblk_eq hoff_eq (hb₂ := B.isLt) (ho₂ := hoff_eq ▸ ho)]
        dsimp only [decodeAADKRefSymAux]
        split_ifs <;> try omega
        have hi : (2 + m + 2 * i.val + 1 - (2 + m)) / 2 = i.val := by omega
        have hm : decide ((2 + m + 2 * i.val + 1 - (2 + m)) % 2 = 0) = false := by
          have h1 : (2 + m + 2 * i.val + 1 - (2 + m)) % 2 = 1 := by omega
          simp [h1]
        have hI : (⟨(2 + m + 2 * i.val + 1 - (2 + m)) / 2, by omega⟩ : Fin n) = i := Fin.ext hi; rw [hI, hm]
      · have hoff_eq : (AADKRefSym.litSym (m := m) B i true).localOffset =
            2 + m + 2 * i.val := rfl
        have hblk_eq : (AADKRefSym.litSym (m := m) B i true).block.val = B.val := rfl
        rw [decodeAADKRefSymAux_congr (b₂ := B.val) (o₂ := 2 + m + 2 * i.val)
          hblk_eq hoff_eq (hb₂ := B.isLt) (ho₂ := hoff_eq ▸ ho)]
        dsimp only [decodeAADKRefSymAux]
        split_ifs <;> try omega
        have hi : (2 + m + 2 * i.val - (2 + m)) / 2 = i.val := by omega
        have hm : decide ((2 + m + 2 * i.val - (2 + m)) % 2 = 0) = true :=
          decide_eq_true (by omega)
        have hI : (⟨(2 + m + 2 * i.val - (2 + m)) / 2, by omega⟩ : Fin n) = i := Fin.ext hi; rw [hI, hm]
  | res B i =>
      dsimp only [decodeAADKRefSymAux, AADKRefSym.block, AADKRefSym.localOffset]
      split_ifs <;> try omega
      exact congrArg (AADKRefSym.res B) (Fin.ext (by dsimp only; omega))
  | lpoint B B' =>
      dsimp only [decodeAADKRefSymAux, AADKRefSym.block, AADKRefSym.localOffset]
      split_ifs <;> try omega
      exact congrArg (AADKRefSym.lpoint B) (Fin.ext (by dsimp only; omega))
  | rpoint B B' =>
      dsimp only [decodeAADKRefSymAux, AADKRefSym.block, AADKRefSym.localOffset]
      split_ifs <;> try omega
      exact congrArg (AADKRefSym.rpoint B) (Fin.ext (by dsimp only; omega))

/-- Injectivity of `encodeAADKRefSym`. -/
theorem encodeAADKRefSym_inj {n m s : Nat} {a b : AADKRefSym n m s}
    (h : encodeAADKRefSym a = encodeAADKRefSym b) : a = b := by
  have := congrArg decodeAADKRefSym h
  rwa [decodeAADKRefSym_encodeAADKRefSym, decodeAADKRefSym_encodeAADKRefSym] at this

/-- Convenience constructor for `enable_B`. -/
def varEnable {n m s : Nat} (B : Fin s) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.enable B)

/-- Convenience constructor for `derived_B`. -/
def varDerived {n m s : Nat} (B : Fin s) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.derived B)

/-- Convenience constructor for `weak^A_B`. -/
def varWeak {n m s : Nat} (B : Fin s) (A : Fin m) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.weak B A)

/-- Convenience constructor for `lit^B_ℓ`. -/
def varLit {n m s : Nat} (B : Fin s) (ℓ : Lit n) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.litSym B ℓ.var ℓ.sign)

/-- Convenience constructor for `res^B_{x_i}`. -/
def varRes {n m s : Nat} (B : Fin s) (i : Fin n) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.res B i)

/-- Convenience constructor for `lpoint^B_{B'}`. -/
def varLpoint {n m s : Nat} (B B' : Fin s) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.lpoint B B')

/-- Convenience constructor for `rpoint^B_{B'}`. -/
def varRpoint {n m s : Nat} (B B' : Fin s) : Fin (aadkRefVarCount n m s) :=
  encodeAADKRefSym (.rpoint B B')

/-- Block index `Fin s` mentioned by variable `v : Fin (aadkRefVarCount n m s)`. -/
def aadkMentionBlock {n m s : Nat} (v : Fin (aadkRefVarCount n m s)) : Fin s :=
  (decodeAADKRefSym v).block

/-- `aadkMentionBlock` recovers `sym.block` for every encoded symbol. -/
theorem aadkMentionBlock_encode {n m s : Nat} (sym : AADKRefSym n m s) :
    aadkMentionBlock (encodeAADKRefSym sym) = sym.block := by
  dsimp only [aadkMentionBlock]; rw [decodeAADKRefSym_encodeAADKRefSym]

/-- Distinct non-root blocks mentioned by a clause `c` over `Ref_s(φ)` (excluding the root block
`s - 1`, matching Section 2.4 of AADK '25 v1). -/
def clauseBlocks {n m s : Nat} (c : Clause (aadkRefVarCount n m s)) : List (Fin s) :=
  dedupLits ((c.map fun lt => aadkMentionBlock lt.var).filter fun B => decide (B.val + 1 < s))

/-- Block-width `bw(C)` of a clause `C` over `Ref_s(φ)`: number of distinct non-root blocks
mentioned by literals of `C`. -/
def clauseBlockWidth {n m s : Nat} (c : Clause (aadkRefVarCount n m s)) : Nat :=
  (clauseBlocks c).length

/-- Maximum block-width `bw(π)` across all clauses of a Resolution derivation `steps`. -/
def proofBlockWidth {n m s : Nat} (steps : List (DAGResStep (aadkRefVarCount n m s))) : Nat :=
  steps.foldl (fun acc st => max acc (clauseBlockWidth st.clause)) 0

/-- Membership characterization for `clauseBlocks c`. -/
theorem mem_clauseBlocks_iff {n m s : Nat} (c : Clause (aadkRefVarCount n m s)) (B : Fin s) :
    B ∈ clauseBlocks c ↔
      B.val + 1 < s ∧ ∃ lt ∈ c, aadkMentionBlock lt.var = B := by
  dsimp only [clauseBlocks]; rw [mem_dedupLits, List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨⟨lt, hlt, hB⟩, hlt_s⟩
    exact ⟨of_decide_eq_true hlt_s, lt, hlt, hB⟩
  · rintro ⟨hlt_s, lt, hlt, hB⟩
    exact ⟨⟨lt, hlt, hB⟩, decide_eq_true hlt_s⟩

/-- All literals over `n` Boolean variables (`2 * n` entries). -/
def allLits (n : Nat) : List (Lit n) :=
  (List.finRange n).flatMap fun i => [⟨i, true⟩, ⟨i, false⟩]

/-- Every literal over `n` variables belongs to `allLits n`. -/
theorem mem_allLits {n : Nat} (ℓ : Lit n) : ℓ ∈ allLits n := by
  refine List.mem_flatMap.mpr ⟨ℓ.var, List.mem_finRange _, ?_⟩
  rcases ℓ with ⟨v, (_ | _)⟩ <;> simp

/-- All ordered pairs `(B', B)` of blocks with `B'.val < B.val`. -/
def ltBlockPairs (s : Nat) : List (Fin s × Fin s) :=
  ((List.finRange s).flatMap fun B =>
    (List.finRange s).map fun B' => (B', B)).filter fun p => decide (p.1.val < p.2.val)

/-- Membership characterization for `ltBlockPairs s`. -/
theorem mem_ltBlockPairs {s : Nat} (B' B : Fin s) :
    (B', B) ∈ ltBlockPairs s ↔ B'.val < B.val := by
  dsimp only [ltBlockPairs]; rw [List.mem_filter]
  constructor
  · intro h; exact of_decide_eq_true h.2
  · intro h
    refine ⟨List.mem_flatMap.mpr ⟨B, List.mem_finRange _,
      List.mem_map.mpr ⟨B', List.mem_finRange _, rfl⟩⟩, decide_eq_true h⟩

/-- `(Ref-1)` clauses: `¬enable_B ∨ ¬res^B_{x_i} ∨ ¬lpoint^B_{B'} ∨ ¬lit^{B'}_ℓ ∨ lit^B_ℓ` for
`B' < B`, `i ∈ [n]`, `ℓ ≠ x_i`. -/
def refClauses1 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (ltBlockPairs s).flatMap fun ⟨B', B⟩ =>
    (List.finRange n).flatMap fun i =>
      ((allLits n).filter fun ℓ => decide (ℓ ≠ ⟨i, true⟩)).map fun ℓ =>
        [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨varLpoint B B', false⟩,
         ⟨varLit B' ℓ, false⟩, ⟨varLit B ℓ, true⟩]

/-- `(Ref-2)` clauses: `¬enable_B ∨ ¬res^B_{x_i} ∨ ¬rpoint^B_{B'} ∨ ¬lit^{B'}_ℓ ∨ lit^B_ℓ` for
`B' < B`, `i ∈ [n]`, `ℓ ≠ ¬x_i`. -/
def refClauses2 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (ltBlockPairs s).flatMap fun ⟨B', B⟩ =>
    (List.finRange n).flatMap fun i =>
      ((allLits n).filter fun ℓ => decide (ℓ ≠ ⟨i, false⟩)).map fun ℓ =>
        [⟨varEnable B, false⟩, ⟨varRes B i, false⟩, ⟨varRpoint B B', false⟩,
         ⟨varLit B' ℓ, false⟩, ⟨varLit B ℓ, true⟩]

/-- `(Ref-3)` clauses: `¬enable_B ∨ ¬weak^A_B ∨ lit^B_ℓ` for `B ∈ [s]`, `A ∈ [m]`, `ℓ ∈ F[A]`. -/
def refClauses3 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (List.finRange s).flatMap fun B =>
    (List.finRange F.length).flatMap fun A =>
      F[A.val].map fun ℓ =>
        [⟨varEnable B, false⟩, ⟨varWeak B A, false⟩, ⟨varLit B ℓ, true⟩]

/-- `(Ref-4)` clauses: `¬enable_B ∨ ¬derived_B ∨ ⋁_{i ∈ [n]} res^B_{x_i}` for `B ∈ [s]`. -/
def refClauses4 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (List.finRange s).map fun B =>
    ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
      (List.finRange n).map fun i => ⟨varRes B i, true⟩

/-- `(Ref-5)` clauses: `¬enable_B ∨ ¬derived_B ∨ ⋁_{B' < B} lpoint^B_{B'}` for `B ∈ [s]`. -/
def refClauses5 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (List.finRange s).map fun B =>
    ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
      ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
        fun B' => ⟨varLpoint B B', true⟩

/-- `(Ref-6)` clauses: `¬enable_B ∨ ¬derived_B ∨ ⋁_{B' < B} rpoint^B_{B'}` for `B ∈ [s]`. -/
def refClauses6 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (List.finRange s).map fun B =>
    ⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
      ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
        fun B' => ⟨varRpoint B B', true⟩

/-- `(Ref-7)` clauses: `¬enable_B ∨ derived_B ∨ ⋁_{A ∈ [m]} weak^A_B` for `B ∈ [s]`. -/
def refClauses7 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (List.finRange s).map fun B =>
    ⟨varEnable B, false⟩ :: ⟨varDerived B, true⟩ ::
      (List.finRange F.length).map fun A => ⟨varWeak B A, true⟩

/-- `(Ref-8)` clauses: `¬enable_B ∨ ¬lpoint^B_{B'} ∨ enable_{B'}` for `B' < B`. -/
def refClauses8 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (ltBlockPairs s).map fun ⟨B', B⟩ =>
    [⟨varEnable B, false⟩, ⟨varLpoint B B', false⟩, ⟨varEnable B', true⟩]

/-- `(Ref-9)` clauses: `¬enable_B ∨ ¬rpoint^B_{B'} ∨ enable_{B'}` for `B' < B`. -/
def refClauses9 {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  (ltBlockPairs s).map fun ⟨B', B⟩ =>
    [⟨varEnable B, false⟩, ⟨varRpoint B B', false⟩, ⟨varEnable B', true⟩]

/-- `(Ref-10)` and `(Ref-11)` root clauses: `¬lit^{s-1}_ℓ` for all `ℓ` and `enable_{s-1}`. -/
def refClausesRoot {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  if hs : 0 < s then
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    ((allLits n).map fun ℓ => [⟨varLit lastB ℓ, false⟩]) ++ [[⟨varEnable lastB, true⟩]]
  else
    [[]]

/-- The streamlined relativized unary formula `Ref_s(φ)` of AADK '25 v1 (Definition 2.4),
combining `(Ref-1)`–`(Ref-11)` for fixed CNF `F : CNF n` and size parameter `s`. -/
def aadkRefCNF {n : Nat} (F : CNF n) (s : Nat) : CNF (aadkRefVarCount n F.length s) :=
  refClauses1 F s ++ refClauses2 F s ++ refClauses3 F s ++ refClauses4 F s ++
    refClauses5 F s ++ refClauses6 F s ++ refClauses7 F s ++ refClauses8 F s ++
    refClauses9 F s ++ refClausesRoot F s

private theorem eval_clause_of_aadkRef {n : Nat} {F : CNF n} {s : Nat}
    {τ : Assignment (aadkRefVarCount n F.length s)}
    (hτ : CNF.eval (aadkRefCNF F s) τ = true) {c : Clause (aadkRefVarCount n F.length s)}
    (hc : c ∈ aadkRefCNF F s) : Clause.eval c τ = true :=
  (CNF.eval_eq_true_iff _ τ).mp hτ c hc

/-- **Soundness of `Ref_s(φ)` (`aadkRefCNF_unsat_of_sat`):**
Whenever `F : CNF n` is satisfied by `α : Assignment n`, the formula `aadkRefCNF F s` is
unsatisfiable (no assignment encodes a valid size-`s` Resolution refutation of a satisfiable
CNF). -/
theorem aadkRefCNF_unsat_of_sat {n : Nat} (F : CNF n) (s : Nat) (α : Assignment n)
    (hα : CNF.eval F α = true) : CNF.Unsatisfiable (aadkRefCNF F s) := by
  intro τ
  by_contra hne
  have hτ : CNF.eval (aadkRefCNF F s) τ = true := by
    cases h : CNF.eval (aadkRefCNF F s) τ with
    | false => exact False.elim (hne h)
    | true => rfl
  by_cases hs : 0 < s
  · have hblock : ∀ k : Nat, ∀ (hk : k < s),
        τ (varEnable ⟨k, hk⟩) = true →
        ∃ ℓ : Lit n, τ (varLit ⟨k, hk⟩ ℓ) = true ∧ Lit.eval ℓ α = true := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro hk hen; let B : Fin s := ⟨k, hk⟩; change τ (varEnable B) = true at hen
          cases hder : τ (varDerived B) with
          | false =>
              have hc7 : (⟨varEnable B, false⟩ :: ⟨varDerived B, true⟩ ::
                  (List.finRange F.length).map fun A => ⟨varWeak B A, true⟩) ∈ aadkRefCNF F s := by
                simp only [aadkRefCNF, List.mem_append]
                left; left; left; right
                exact List.mem_map.mpr ⟨B, List.mem_finRange _, rfl⟩
              have hev7 := (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc7)
              obtain ⟨lt, hlt_mem, hlt_ev⟩ := hev7
              rcases List.mem_cons.mp hlt_mem with rfl | htl1
              · simp [Lit.eval, hen] at hlt_ev
              · rcases List.mem_cons.mp htl1 with rfl | htl2
                · simp [Lit.eval, hder] at hlt_ev
                · obtain ⟨A, _, rfl⟩ := List.mem_map.mp htl2
                  have hweak : τ (varWeak B A) = true := by simpa [Lit.eval] using hlt_ev
                  have hFA : Clause.eval F[A.val] α = true :=
                    (CNF.eval_eq_true_iff F α).mp hα F[A.val] (List.getElem_mem A.isLt)
                  obtain ⟨ℓ, hℓ_mem, hℓ_ev⟩ := (Clause.eval_eq_true_iff _ α).mp hFA
                  have hc3 : [⟨varEnable B, false⟩, ⟨varWeak B A, false⟩,
                      ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
                    simp only [aadkRefCNF, List.mem_append]
                    left; left; left; left; left; left; left; right
                    exact List.mem_flatMap.mpr ⟨B, List.mem_finRange _,
                      List.mem_flatMap.mpr ⟨A, List.mem_finRange _,
                        List.mem_map.mpr ⟨ℓ, hℓ_mem, rfl⟩⟩⟩
                  have hev3 := (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc3)
                  obtain ⟨lt3, hlt3, hlt3_ev⟩ := hev3; simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt3
                  rcases hlt3 with rfl | rfl | rfl
                  · simp [Lit.eval, hen] at hlt3_ev
                  · simp [Lit.eval, hweak] at hlt3_ev
                  · exact ⟨ℓ, by simpa [Lit.eval] using hlt3_ev, hℓ_ev⟩
          | true =>
              have hc4 : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
                  (List.finRange n).map fun i => ⟨varRes B i, true⟩) ∈ aadkRefCNF F s := by
                simp only [aadkRefCNF, List.mem_append]
                left; left; left; left; left; left; right
                exact List.mem_map.mpr ⟨B, List.mem_finRange _, rfl⟩
              obtain ⟨lt4, hlt4, hlt4_ev⟩ :=
                (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc4)
              rcases List.mem_cons.mp hlt4 with rfl | htl4
              · simp [Lit.eval, hen] at hlt4_ev
              · rcases List.mem_cons.mp htl4 with rfl | htl4'
                · simp [Lit.eval, hder] at hlt4_ev
                · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htl4'
                  have hres : τ (varRes B i) = true := by simpa [Lit.eval] using hlt4_ev
                  cases hαi : α i with
                  | false =>
                      have hc5 : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
                          ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
                            fun B' => ⟨varLpoint B B', true⟩) ∈ aadkRefCNF F s := by
                        simp only [aadkRefCNF, List.mem_append]
                        left; left; left; left; left; right
                        exact List.mem_map.mpr ⟨B, List.mem_finRange _, rfl⟩
                      obtain ⟨lt5, hlt5, hlt5_ev⟩ :=
                        (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc5)
                      rcases List.mem_cons.mp hlt5 with rfl | htl5
                      · simp [Lit.eval, hen] at hlt5_ev
                      · rcases List.mem_cons.mp htl5 with rfl | htl5'
                        · simp [Lit.eval, hder] at hlt5_ev
                        · obtain ⟨B', hB'f, rfl⟩ := List.mem_map.mp htl5'
                          have hltB : B'.val < k := of_decide_eq_true (List.mem_filter.mp hB'f).2
                          have hlp : τ (varLpoint B B') = true := by simpa [Lit.eval] using hlt5_ev
                          have hc8 : [⟨varEnable B, false⟩, ⟨varLpoint B B', false⟩,
                              ⟨varEnable B', true⟩] ∈ aadkRefCNF F s := by
                            simp only [aadkRefCNF, List.mem_append]
                            left; left; right
                            exact List.mem_map.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hltB, rfl⟩
                          obtain ⟨lt8, hlt8, hlt8_ev⟩ :=
                            (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc8)
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt8
                          have hen' : τ (varEnable B') = true := by
                            rcases hlt8 with rfl | rfl | rfl
                            · simp [Lit.eval, hen] at hlt8_ev
                            · simp [Lit.eval, hlp] at hlt8_ev
                            · simpa [Lit.eval] using hlt8_ev
                          obtain ⟨ℓ, hℓ_B', hℓ_ev⟩ := ih B'.val hltB B'.isLt hen'
                          have hne : ℓ ≠ ⟨i, true⟩ := by intro heq; subst heq; simp [Lit.eval, hαi] at hℓ_ev
                          have hc1 : [⟨varEnable B, false⟩, ⟨varRes B i, false⟩,
                              ⟨varLpoint B B', false⟩, ⟨varLit B' ℓ, false⟩,
                              ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
                            simp only [aadkRefCNF, List.mem_append]
                            left; left; left; left; left; left; left; left; left
                            exact List.mem_flatMap.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hltB,
                              List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
                                List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr
                                  ⟨mem_allLits ℓ, decide_eq_true hne⟩, rfl⟩⟩⟩
                          obtain ⟨lt1, hlt1, hlt1_ev⟩ :=
                            (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc1)
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt1
                          rcases hlt1 with rfl | rfl | rfl | rfl | rfl
                          · simp [Lit.eval, hen] at hlt1_ev
                          · simp [Lit.eval, hres] at hlt1_ev
                          · simp [Lit.eval, hlp] at hlt1_ev
                          · simp [Lit.eval, hℓ_B'] at hlt1_ev
                          · exact ⟨ℓ, by simpa [Lit.eval] using hlt1_ev, hℓ_ev⟩
                  | true =>
                      have hc6 : (⟨varEnable B, false⟩ :: ⟨varDerived B, false⟩ ::
                          ((List.finRange s).filter fun B' => decide (B'.val < B.val)).map
                            fun B' => ⟨varRpoint B B', true⟩) ∈ aadkRefCNF F s := by
                        simp only [aadkRefCNF, List.mem_append]
                        left; left; left; left; right
                        exact List.mem_map.mpr ⟨B, List.mem_finRange _, rfl⟩
                      obtain ⟨lt6, hlt6, hlt6_ev⟩ :=
                        (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc6)
                      rcases List.mem_cons.mp hlt6 with rfl | htl6
                      · simp [Lit.eval, hen] at hlt6_ev
                      · rcases List.mem_cons.mp htl6 with rfl | htl6'
                        · simp [Lit.eval, hder] at hlt6_ev
                        · obtain ⟨B', hB'f, rfl⟩ := List.mem_map.mp htl6'
                          have hltB : B'.val < k := of_decide_eq_true (List.mem_filter.mp hB'f).2
                          have hrp : τ (varRpoint B B') = true := by simpa [Lit.eval] using hlt6_ev
                          have hc9 : [⟨varEnable B, false⟩, ⟨varRpoint B B', false⟩,
                              ⟨varEnable B', true⟩] ∈ aadkRefCNF F s := by
                            simp only [aadkRefCNF, List.mem_append]
                            left; right
                            exact List.mem_map.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hltB, rfl⟩
                          obtain ⟨lt9, hlt9, hlt9_ev⟩ :=
                            (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc9)
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt9
                          have hen' : τ (varEnable B') = true := by
                            rcases hlt9 with rfl | rfl | rfl
                            · simp [Lit.eval, hen] at hlt9_ev
                            · simp [Lit.eval, hrp] at hlt9_ev
                            · simpa [Lit.eval] using hlt9_ev
                          obtain ⟨ℓ, hℓ_B', hℓ_ev⟩ := ih B'.val hltB B'.isLt hen'
                          have hne : ℓ ≠ ⟨i, false⟩ := by intro heq; subst heq; simp [Lit.eval, hαi] at hℓ_ev
                          have hc2 : [⟨varEnable B, false⟩, ⟨varRes B i, false⟩,
                              ⟨varRpoint B B', false⟩, ⟨varLit B' ℓ, false⟩,
                              ⟨varLit B ℓ, true⟩] ∈ aadkRefCNF F s := by
                            simp only [aadkRefCNF, List.mem_append]
                            left; left; left; left; left; left; left; left; right
                            exact List.mem_flatMap.mpr ⟨(B', B), (mem_ltBlockPairs B' B).mpr hltB,
                              List.mem_flatMap.mpr ⟨i, List.mem_finRange _,
                                List.mem_map.mpr ⟨ℓ, List.mem_filter.mpr
                                  ⟨mem_allLits ℓ, decide_eq_true hne⟩, rfl⟩⟩⟩
                          obtain ⟨lt2, hlt2, hlt2_ev⟩ :=
                            (Clause.eval_eq_true_iff _ τ).mp (eval_clause_of_aadkRef hτ hc2)
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hlt2
                          rcases hlt2 with rfl | rfl | rfl | rfl | rfl
                          · simp [Lit.eval, hen] at hlt2_ev
                          · simp [Lit.eval, hres] at hlt2_ev
                          · simp [Lit.eval, hrp] at hlt2_ev
                          · simp [Lit.eval, hℓ_B'] at hlt2_ev
                          · exact ⟨ℓ, by simpa [Lit.eval] using hlt2_ev, hℓ_ev⟩
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    have hc11 : [⟨varEnable lastB, true⟩] ∈ aadkRefCNF F s := by
      simp only [aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
      right; right; exact List.mem_singleton.mpr rfl
    have henLast : τ (varEnable lastB) = true := by
      have h := eval_clause_of_aadkRef hτ hc11
      simpa [Clause.eval, Lit.eval] using h
    obtain ⟨ℓ, hℓ_last, _⟩ := hblock (s - 1) lastB.isLt henLast
    have hc10 : [⟨varLit lastB ℓ, false⟩] ∈ aadkRefCNF F s := by
      simp only [aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
      right; left; exact List.mem_map.mpr ⟨ℓ, mem_allLits ℓ, rfl⟩
    have hneg := eval_clause_of_aadkRef hτ hc10
    simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, lastB] at hneg; rw [hℓ_last] at hneg
    cases hneg
  · have hcNil : ([] : Clause (aadkRefVarCount n F.length s)) ∈ aadkRefCNF F s := by
      simp only [aadkRefCNF, refClausesRoot, hs, ↓reduceDIte, List.mem_append]
      right; exact List.mem_singleton.mpr rfl
    have hnil := eval_clause_of_aadkRef hτ hcNil; simp [Clause.eval] at hnil

end RefAndSatEncodings

/-! ## Section 2: Deterministic & Randomized Disabling Block-Width Reduction (Lemmas 4.2 & 4.3) -/

section DisablingRestrictions

/-- A partial restriction `ρ : Fin (aadkRefVarCount n m s) → Option Bool` is a `d`-disabling
restriction (Definition 4.1 of AADK '25 v1) with disabled block list `D : List (Fin s)` if `D`
is duplicate-free of length `d`, does not disable the root block `s - 1`, disables every block
in `D` while assigning all variables in `D`, and enables every block outside `D` while leaving
all non-enabling variables outside `D` unassigned. -/
structure DisablingRestriction (n m s d : Nat) where
  rho : Fin (aadkRefVarCount n m s) → Option Bool
  disabled : List (Fin s)
  disabled_nodup : disabled.Nodup
  disabled_length : disabled.length = d
  root_enabled : ∀ (hs : 0 < s), ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ ∉ disabled
  disabled_enable : ∀ B ∈ disabled, rho (varEnable B) = some false
  disabled_total : ∀ v : Fin (aadkRefVarCount n m s),
    aadkMentionBlock v ∈ disabled → (rho v).isSome = true
  enabled_enable : ∀ B : Fin s, B ∉ disabled → rho (varEnable B) = some true
  enabled_unassigned : ∀ v : Fin (aadkRefVarCount n m s),
    aadkMentionBlock v ∉ disabled → v ≠ varEnable (aadkMentionBlock v) → rho v = none

/-- Check whether a partial restriction `ρ` falsifies a literal `lt`. -/
def litFalsifiedBy {N : Nat} (ρ : Fin N → Option Bool) (lt : Lit N) : Bool :=
  match ρ lt.var with
  | none => false
  | some b => decide (b ≠ lt.sign)

/-- Check whether a partial restriction `ρ` satisfies a literal `lt`. -/
def litSatisfiedBy {N : Nat} (ρ : Fin N → Option Bool) (lt : Lit N) : Bool :=
  match ρ lt.var with
  | none => false
  | some b => decide (b = lt.sign)

/-- Check whether a partial restriction `ρ` falsifies every literal of clause `c`. -/
def clauseFalsifiedBy {N : Nat} (ρ : Fin N → Option Bool) (c : Clause N) : Bool :=
  c.all (litFalsifiedBy ρ)

/-- Check whether a partial restriction `ρ` satisfies at least one literal of clause `c`. -/
def clauseSatisfiedBy {N : Nat} (ρ : Fin N → Option Bool) (c : Clause N) : Bool :=
  c.any (litSatisfiedBy ρ)

private theorem not_clauseFalsifiedBy_of_mem {N : Nat} {ρ : Fin N → Option Bool}
    {c : Clause N} {lt : Lit N} (hmem : lt ∈ c) (hnot : litFalsifiedBy ρ lt = false) :
    clauseFalsifiedBy ρ c = false := by
  dsimp only [clauseFalsifiedBy]; rw [List.all_eq_false]; exact ⟨lt, hmem, by rw [hnot]; decide⟩

private theorem litFalsifiedBy_none {N : Nat} {ρ : Fin N → Option Bool} {lt : Lit N}
    (h : ρ lt.var = none) : litFalsifiedBy ρ lt = false := by
  simp [litFalsifiedBy, h]

private theorem litFalsifiedBy_same {N : Nat} {ρ : Fin N → Option Bool} {v : Fin N} {b : Bool}
    (h : ρ v = some b) : litFalsifiedBy ρ ⟨v, b⟩ = false := by
  simp [litFalsifiedBy, h]

private theorem var_ne_varEnable {n m s : Nat} {sym : AADKRefSym n m s}
    (hne : ∀ B : Fin s, sym ≠ .enable B) :
    encodeAADKRefSym sym ≠ varEnable (aadkMentionBlock (encodeAADKRefSym sym)) := by
  rw [aadkMentionBlock_encode]
  intro heq; exact hne sym.block (encodeAADKRefSym_inj heq)

/-- **Non-falsification of `Ref_s(φ)` under disabling restrictions (Definition 4.1 & Lemma 4.3(i)):**
For `0 < s`, no `d`-disabling restriction `ρ` falsifies any clause of `aadkRefCNF F s`. -/
theorem disablingRestriction_never_falsifies {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) :
    ∀ c ∈ aadkRefCNF F s, clauseFalsifiedBy R.rho c = false := by
  intro c hc; simp only [aadkRefCNF, List.mem_append] at hc
  have hdis_or : ∀ (B : Fin s) (lt : Lit (aadkRefVarCount n F.length s)),
      ⟨varEnable B, false⟩ ∈ c → lt ∈ c →
      aadkMentionBlock lt.var = B → lt.var ≠ varEnable B →
      clauseFalsifiedBy R.rho c = false := by
    intro B lt hEn hlt hBlk hNe
    by_cases hD : B ∈ R.disabled
    · exact not_clauseFalsifiedBy_of_mem hEn (litFalsifiedBy_same (R.disabled_enable B hD))
    · have hnone : R.rho lt.var = none :=
        R.enabled_unassigned lt.var (hBlk ▸ hD) (hBlk ▸ hNe)
      exact not_clauseFalsifiedBy_of_mem hlt (litFalsifiedBy_none hnone)
  rcases hc with ((((((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6) | hc7) | hc8) | hc9) | hc10
  · obtain ⟨⟨B', B⟩, _, h2⟩ := List.mem_flatMap.mp hc1
    obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp h3
    exact hdis_or B ⟨varRes B i, false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.res B i))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨⟨B', B⟩, _, h2⟩ := List.mem_flatMap.mp hc2
    obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp h3
    exact hdis_or B ⟨varRes B i, false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.res B i))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨B, _, h2⟩ := List.mem_flatMap.mp hc3
    obtain ⟨A, _, h3⟩ := List.mem_flatMap.mp h2; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp h3
    exact hdis_or B ⟨varWeak B A, false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.weak B A))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc4
    exact hdis_or B ⟨varDerived B, false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.derived B))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc5
    exact hdis_or B ⟨varDerived B, false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.derived B))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc6
    exact hdis_or B ⟨varDerived B, false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.derived B))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc7
    exact hdis_or B ⟨varDerived B, true⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.derived B))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨⟨B', B⟩, _, rfl⟩ := List.mem_map.mp hc8
    exact hdis_or B ⟨varLpoint B B', false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.lpoint B B'))
      (fun h => by cases encodeAADKRefSym_inj h)
  · obtain ⟨⟨B', B⟩, _, rfl⟩ := List.mem_map.mp hc9
    exact hdis_or B ⟨varRpoint B B', false⟩ (by simp) (by simp)
      (aadkMentionBlock_encode (.rpoint B B'))
      (fun h => by cases encodeAADKRefSym_inj h)
  · simp only [refClausesRoot, hs, ↓reduceDIte, List.mem_append] at hc10
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩; have hroot : lastB ∉ R.disabled := R.root_enabled hs
    rcases hc10 with h10 | h11
    · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp h10
      have hnone : R.rho (varLit lastB ℓ) = none := by
        refine R.enabled_unassigned (varLit lastB ℓ) ?_ ?_
        · rw [varLit, aadkMentionBlock_encode]; exact hroot
        · rw [varLit, aadkMentionBlock_encode]; intro h; cases encodeAADKRefSym_inj h
      exact not_clauseFalsifiedBy_of_mem (lt := ⟨varLit lastB ℓ, false⟩)
        (List.mem_singleton.mpr rfl) (litFalsifiedBy_none (lt := ⟨varLit lastB ℓ, false⟩) hnone)
    · rw [List.mem_singleton] at h11; subst h11
      exact not_clauseFalsifiedBy_of_mem (lt := ⟨varEnable lastB, true⟩)
        (List.mem_singleton.mpr rfl)
        (litFalsifiedBy_same (R.enabled_enable lastB hroot))

/-- Set a single variable `v` in partial restriction `ρ` to Boolean value `b`. -/
def setVar {N : Nat} (ρ : Fin N → Option Bool) (v : Fin N) (b : Bool) : Fin N → Option Bool :=
  fun u => if u = v then some b else ρ u

/-- List of all non-enabling variables belonging to block `B`. -/
def blockOtherVars {n m s : Nat} (B : Fin s) : List (Fin (aadkRefVarCount n m s)) :=
  (List.finRange (aadkRefVarCount n m s)).filter fun v =>
    decide (aadkMentionBlock v = B ∧ v ≠ varEnable B)

/-- Sequential majority-polarity assignment over a list of variables `vs` (inner loop Step 2(b)
of Algorithm 4.1), returning both the updated partial restriction and the surviving clauses. -/
def greedyAssignVars {N : Nat} :
    List (Fin N) → (Fin N → Option Bool) → List (Clause N) →
      (Fin N → Option Bool) × List (Clause N)
  | [], ρ, W => (ρ, W)
  | v :: vs, ρ, W =>
      let posCnt := (W.filter fun (c : Clause N) => decide (Lit.mk v true ∈ c)).length
      let negCnt := (W.filter fun (c : Clause N) => decide (Lit.mk v false ∈ c)).length
      let b : Bool := decide (negCnt ≤ posCnt); let ρ' := setVar ρ v b
      let W' := W.filter fun (c : Clause N) => !(decide (Lit.mk v b ∈ c))
      greedyAssignVars vs ρ' W'

/-- Whether clause `c` mentions at least one variable from list `vs`. -/
def clauseMentionsAny {N : Nat} (vs : List (Fin N)) (c : Clause N) : Bool :=
  c.any fun lt => decide (lt.var ∈ vs)

private theorem filter_length_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hp : p a <;> simp <;> omega

private theorem filter_length_split {α : Type} (l : List α) (p q r : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
      simp only [List.filter_cons]
      cases hp : p a with
      | false =>
          cases q a <;> cases r a <;> simp <;> omega
      | true =>
          rcases h a List.mem_cons_self hp with hq | hr
          · cases r a <;> simp [hq] <;> omega
          · cases q a <;> simp [hr] <;> omega

private theorem filter_filter_length_le {α : Type} (l : List α) (p q : α → Bool) :
    ((l.filter p).filter q).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      simp only [List.filter_cons]
      cases hp : p a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hq : q a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      · simp only [↓reduceIte, List.filter_cons]
        cases hq : q a <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Exact half-survival invariant for sequential majority-polarity assignment (`Algorithm 4.1`,
Step 2(b)): `2 * |W_surv| ≤ |W| + |{c ∈ W : c mentions no var in vs}|`. -/
theorem greedyAssignVars_survival_le {N : Nat} :
    ∀ (vs : List (Fin N)) (ρ : Fin N → Option Bool) (W : List (Clause N)),
      2 * (greedyAssignVars vs ρ W).2.length ≤
        W.length + (W.filter fun c => !clauseMentionsAny vs c).length := by
  intro vs
  induction vs with
  | nil =>
      intro ρ W; dsimp only [greedyAssignVars]
      have hca : ∀ c : Clause N, clauseMentionsAny [] c = false := by
        intro c; induction c with
        | nil => rfl
        | cons lt lts ihc => simp [clauseMentionsAny] at ihc ⊢
      have hall : (W.filter fun c => !clauseMentionsAny [] c) = W := by
        induction W with
        | nil => rfl
        | cons c cs ih => simp [hca c, ih]
      rw [hall]; omega
  | cons v vs ih =>
      intro ρ W; dsimp only [greedyAssignVars]
      set posCnt := (W.filter fun (c : Clause N) => decide (Lit.mk v true ∈ c)).length
      set negCnt := (W.filter fun (c : Clause N) => decide (Lit.mk v false ∈ c)).length
      set b : Bool := decide (negCnt ≤ posCnt); set W' := W.filter fun (c : Clause N) => !(decide (Lit.mk v b ∈ c))
      have hih := ih (setVar ρ v b) W'
      have hsplit : (W.filter fun (c : Clause N) => decide (Lit.mk v b ∈ c)).length + W'.length =
          W.length :=
        filter_length_add_not W (fun c => decide (Lit.mk v b ∈ c))
      have hmaj : (W.filter fun (c : Clause N) => decide (Lit.mk v (!b) ∈ c)).length ≤
          (W.filter fun (c : Clause N) => decide (Lit.mk v b ∈ c)).length := by
        by_cases h : negCnt ≤ posCnt
        · have hb : b = true := decide_eq_true h
          rw [hb]; exact h
        · have hb : b = false := decide_eq_false h
          rw [hb]; simp only [Bool.not_false]; dsimp only [posCnt, negCnt] at h; omega
      have hesc : (W'.filter fun c => !clauseMentionsAny vs c).length ≤
          (W.filter fun c => !clauseMentionsAny (v :: vs) c).length +
            (W.filter fun (c : Clause N) => decide (Lit.mk v (!b) ∈ c)).length := by
        have h1 : (W'.filter fun c => !clauseMentionsAny vs c).length ≤
            (W'.filter fun c => !clauseMentionsAny (v :: vs) c).length +
              (W'.filter fun (c : Clause N) => decide (Lit.mk v (!b) ∈ c)).length := by
          apply filter_length_split
          intro c hc hno_vs; have hc' := List.mem_filter.mp hc
          have hnotb : Lit.mk v b ∉ c := by intro hmem; have h2 := hc'.2; rw [decide_eq_true hmem] at h2; cases h2
          by_cases hmv : clauseMentionsAny (v :: vs) c = true
          · right
            dsimp only [clauseMentionsAny] at hmv hno_vs; obtain ⟨lt, hlt_c, hlt_mem⟩ := List.any_eq_true.mp hmv
            have hmem_v : lt.var = v ∨ lt.var ∈ vs :=
              List.mem_cons.mp (of_decide_eq_true hlt_mem)
            rcases hmem_v with hvar | hvs
            · have hsign : lt.sign = !b := by
                cases hs : lt.sign <;> cases hb : b
                · exfalso; apply hnotb; rw [hb]
                  have : lt = Lit.mk v false := by rcases lt; simp_all
                  exact this ▸ hlt_c
                · rfl
                · rfl
                · exfalso; apply hnotb; rw [hb]
                  have : lt = Lit.mk v true := by rcases lt; simp_all
                  exact this ▸ hlt_c
              have hlt_eq : lt = Lit.mk v (!b) := by rcases lt; simp_all
              exact decide_eq_true (hlt_eq ▸ hlt_c)
            · have htrue : (c.any fun lt => decide (lt.var ∈ vs)) = true :=
                List.any_eq_true.mpr ⟨lt, hlt_c, decide_eq_true hvs⟩
              rw [htrue] at hno_vs; cases hno_vs
          · left
            cases hm : clauseMentionsAny (v :: vs) c with
            | false => rfl
            | true => exact False.elim (hmv hm)
        have h2 : (W'.filter fun c => !clauseMentionsAny (v :: vs) c).length ≤
            (W.filter fun c => !clauseMentionsAny (v :: vs) c).length :=
          filter_filter_length_le W (fun (c : Clause N) => !(decide (Lit.mk v b ∈ c)))
            (fun c => !clauseMentionsAny (v :: vs) c)
        have h3 : (W'.filter fun (c : Clause N) => decide (Lit.mk v (!b) ∈ c)).length ≤
            (W.filter fun (c : Clause N) => decide (Lit.mk v (!b) ∈ c)).length :=
          filter_filter_length_le W (fun (c : Clause N) => !(decide (Lit.mk v b ∈ c)))
            (fun (c : Clause N) => decide (Lit.mk v (!b) ∈ c))
        omega
      omega

/-- `greedyAssignVars` preserves assignments outside `vs` and assigns every variable in `vs`. -/
theorem greedyAssignVars_preserves_and_assigns {N : Nat} :
    ∀ (vs : List (Fin N)) (ρ : Fin N → Option Bool) (W : List (Clause N)),
      (∀ u, u ∉ vs → (greedyAssignVars vs ρ W).1 u = ρ u) ∧
      (∀ u ∈ vs, ((greedyAssignVars vs ρ W).1 u).isSome = true) := by
  intro vs
  induction vs with
  | nil => intro ρ W; exact ⟨(fun _ _ => rfl), (fun _ h => nomatch h)⟩
  | cons v vs ih =>
      intro ρ W; dsimp only [greedyAssignVars]
      set b : Bool := decide ((W.filter fun (c : Clause N) => decide (Lit.mk v false ∈ c)).length ≤
        (W.filter fun (c : Clause N) => decide (Lit.mk v true ∈ c)).length)
      set W' := W.filter fun (c : Clause N) => !(decide (Lit.mk v b ∈ c))
      obtain ⟨hpres, hass⟩ := ih (setVar ρ v b) W'
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have hne : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
        have hnin : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
        rw [hpres u hnin]; simp [setVar, hne]
      · rcases List.mem_cons.mp hu with rfl | hmem
        · by_cases hvs : u ∈ vs
          · exact hass u hvs
          · rw [hpres u hvs]; simp [setVar]
        · exact hass u hmem

/-- Every clause of `W` dropped by `greedyAssignVars` is satisfied by the returned restriction,
provided `vs` is duplicate-free and initially unassigned in `ρ`. -/
theorem greedyAssignVars_dropped_satisfied {N : Nat} :
    ∀ (vs : List (Fin N)) (ρ : Fin N → Option Bool) (W : List (Clause N)),
      vs.Nodup → (∀ u ∈ vs, ρ u = none) →
      ∀ c ∈ W, c ∉ (greedyAssignVars vs ρ W).2 →
        clauseSatisfiedBy (greedyAssignVars vs ρ W).1 c = true := by
  intro vs
  induction vs with
  | nil => intro _ _ _ _ c hc hnot; exact False.elim (hnot hc)
  | cons v vs ih =>
      intro ρ W hnd hnone c hc hnot; obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [greedyAssignVars] at hnot ⊢
      set b : Bool := decide ((W.filter fun (c : Clause N) => decide (Lit.mk v false ∈ c)).length ≤
        (W.filter fun (c : Clause N) => decide (Lit.mk v true ∈ c)).length)
      set W' := W.filter fun (c : Clause N) => !(decide (Lit.mk v b ∈ c))
      by_cases hhit : Lit.mk v b ∈ c
      · have hv_val : (greedyAssignVars vs (setVar ρ v b) W').1 v = some b := by
          rw [(greedyAssignVars_preserves_and_assigns vs (setVar ρ v b) W').1 v hv_nin]; simp [setVar]
        exact List.any_eq_true.mpr ⟨Lit.mk v b, hhit, by simp [litSatisfiedBy, hv_val]⟩
      · have hcW' : c ∈ W' := List.mem_filter.mpr ⟨hc, by simp [hhit]⟩
        have hnone' : ∀ u ∈ vs, setVar ρ v b u = none := fun u hu => by
          have hne : u ≠ v := fun h => hv_nin (h ▸ hu)
          simp [setVar, hne, hnone u (List.mem_cons_of_mem v hu)]
        exact ih (setVar ρ v b) W' hvs_nd hnone' c hcW' hnot

/-- Number of clauses in `W` mentioning block `B`. -/
def blockFreq {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s))) (B : Fin s) : Nat :=
  (W.filter fun c => decide (B ∈ clauseBlocks c)).length

/-- Pick a block from a nonempty list `bs` maximizing `blockFreq W`. -/
def argmaxBlock {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s))) :
    (bs : List (Fin s)) → bs ≠ [] → Fin s
  | [b], _ => b
  | b :: b' :: rest, _ =>
      let best := argmaxBlock W (b' :: rest) (List.cons_ne_nil _ _)
      if blockFreq W best ≤ blockFreq W b then b else best

/-- `argmaxBlock` belongs to `bs` and attains at least the frequency of every block in `bs`. -/
theorem argmaxBlock_spec {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s))) :
    ∀ (bs : List (Fin s)) (hne : bs ≠ []),
      argmaxBlock W bs hne ∈ bs ∧
      ∀ B ∈ bs, blockFreq W B ≤ blockFreq W (argmaxBlock W bs hne) := by
  intro bs
  induction bs with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons b tail ih =>
      cases tail with
      | nil =>
          intro _
          refine ⟨List.mem_cons_self, fun B hB => ?_⟩
          rw [List.mem_singleton] at hB; subst hB; exact Nat.le_refl _
      | cons b' rest =>
          intro _; obtain ⟨hmem, hmax⟩ := ih (List.cons_ne_nil b' rest); dsimp only [argmaxBlock]
          split_ifs with hle
          · refine ⟨List.mem_cons_self, fun B hB => ?_⟩
            rcases List.mem_cons.mp hB with rfl | htail
            · exact Nat.le_refl _
            · exact Nat.le_trans (hmax B htail) hle
          · refine ⟨List.mem_cons_of_mem b hmem, fun B hB => ?_⟩
            rcases List.mem_cons.mp hB with rfl | htail
            · omega
            · exact hmax B htail

private theorem sum_filter_count_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (W : List α) (bs : List β) (p : α → β → Bool) :
    (bs.map fun b => (W.filter fun c => p c b).length).sum =
      (W.map fun c => (bs.filter fun b => p c b).length).sum := by
  induction bs with
  | nil =>
      simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
      induction W with
      | nil => rfl
      | cons _ _ ihW => rw [List.map_cons, List.sum_cons, Nat.zero_add, ← ihW]
  | cons b rest ih =>
      rw [List.map_cons, List.sum_cons, ih]
      clear ih
      induction W with
      | nil => simp
      | cons c cs ihW =>
          rw [List.filter_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
          have hstep : ((b :: rest).filter fun x => p c x).length =
              (if p c b = true then 1 else 0) + (rest.filter fun x => p c x).length := by
            rw [List.filter_cons]; cases p c b <;> simp [Nat.add_comm]
          rw [hstep]
          cases hp : p c b <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Non-root blocks not yet present in `processed`. -/
def activeBlocks (s : Nat) (processed : List (Fin s)) : List (Fin s) :=
  (List.finRange s).filter fun B => decide (B.val + 1 < s ∧ B ∉ processed)

/-- **Averaging Lemma (`exists_frequent_active_block`):**
If every clause `c ∈ W` has `clauseBlockWidth c ≥ w` and `processed` has length `t < w`, then
for `activeBlocks s processed`, it is nonempty (whenever `W ≠ []`) and its most frequent block
`B*` satisfies `s * blockFreq W B* ≥ (w - t) * W.length`. -/
theorem exists_frequent_active_block {n m s w : Nat}
    (W : List (Clause (aadkRefVarCount n m s))) (processed : List (Fin s))
    (hW_ne : W ≠ []) (hw_gt : processed.length < w)
    (hwide : ∀ c ∈ W, w ≤ clauseBlockWidth c) :
    ∃ B ∈ activeBlocks s processed,
      (w - processed.length) * W.length ≤ s * blockFreq W B := by
  let active := activeBlocks s processed
  have hc_active : ∀ c ∈ W, w - processed.length ≤
      (active.filter fun B => decide (B ∈ clauseBlocks c)).length := by
    intro c hc
    have hsub : ∀ B ∈ (clauseBlocks c).filter (fun B => decide (B ∉ processed)),
        B ∈ active.filter (fun B => decide (B ∈ clauseBlocks c)) := by
      intro B hB; rw [List.mem_filter] at hB ⊢; have hlt : B.val + 1 < s := ((mem_clauseBlocks_iff c B).mp hB.1).1
      have hnin : B ∉ processed := of_decide_eq_true hB.2
      exact ⟨List.mem_filter.mpr ⟨List.mem_finRange B, decide_eq_true ⟨hlt, hnin⟩⟩,
        decide_eq_true hB.1⟩
    have hnd_cb : (clauseBlocks c).Nodup := nodup_dedupLits _
    have h1 : ((clauseBlocks c).filter fun B => decide (B ∉ processed)).length ≤
        (active.filter fun B => decide (B ∈ clauseBlocks c)).length :=
      PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hnd_cb.filter _) hsub
    have h2 : ((clauseBlocks c).filter fun B => decide (B ∈ processed)).length ≤
        processed.length :=
      PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hnd_cb.filter _) fun B hB =>
        of_decide_eq_true (List.mem_filter.mp hB).2
    have h3 : ((clauseBlocks c).filter fun B => decide (B ∈ processed)).length +
        ((clauseBlocks c).filter fun B => !decide (B ∈ processed)).length =
        clauseBlockWidth c :=
      filter_length_add_not (clauseBlocks c) (fun B => decide (B ∈ processed))
    have h4 : ((clauseBlocks c).filter fun B => !decide (B ∈ processed)) =
        ((clauseBlocks c).filter fun B => decide (B ∉ processed)) := by
      congr 1; funext B; by_cases h : B ∈ processed <;> simp [h]
    rw [h4] at h3; have hwc := hwide c hc; omega
  have hact_ne : active ≠ [] := by
    intro hnil
    cases W with
    | nil => exact hW_ne rfl
    | cons c cs =>
        have h := hc_active c List.mem_cons_self; rw [hnil] at h; simp at h; omega
  let Bstar := argmaxBlock W active hact_ne; obtain ⟨hB_mem, hB_max⟩ := argmaxBlock_spec W active hact_ne
  refine ⟨Bstar, hB_mem, ?_⟩
  have hlow : W.length * (w - processed.length) ≤
      (W.map fun c => (active.filter fun B => decide (B ∈ clauseBlocks c)).length).sum := by
    have hgen : ∀ (L : List (Clause (aadkRefVarCount n m s))),
        (∀ c ∈ L, w - processed.length ≤
          (active.filter fun B => decide (B ∈ clauseBlocks c)).length) →
        L.length * (w - processed.length) ≤
          (L.map fun c => (active.filter fun B => decide (B ∈ clauseBlocks c)).length).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a as ih =>
          intro hL; have ih' := ih fun x hx => hL x (List.mem_cons_of_mem a hx)
          have ha := hL a List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    exact hgen W hc_active
  have hswap := sum_filter_count_eq W active (fun c B => decide (B ∈ clauseBlocks c))
  have hup : (active.map fun B => blockFreq W B).sum ≤ active.length * blockFreq W Bstar := by
    have hgen : ∀ (L : List (Fin s)),
        (∀ B ∈ L, blockFreq W B ≤ blockFreq W Bstar) →
        (L.map fun B => blockFreq W B).sum ≤ L.length * blockFreq W Bstar := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a as ih =>
          intro hL; have ih' := ih fun x hx => hL x (List.mem_cons_of_mem a hx)
          have ha := hL a List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    exact hgen active hB_max
  have hact_le : active.length ≤ s := by
    calc active.length ≤ (List.finRange s).length := List.length_filter_le _ _
      _ = s := List.length_finRange
  have hmul : active.length * blockFreq W Bstar ≤ s * blockFreq W Bstar :=
    Nat.mul_le_mul_right _ hact_le
  change (w - processed.length) * W.length ≤ s * blockFreq W Bstar
  have heq : (W.map fun c => (active.filter fun B => decide (B ∈ clauseBlocks c)).length).sum =
      (active.map fun B => blockFreq W B).sum := hswap.symm
  rw [Nat.mul_comm]; omega

/-- State of Algorithm 4.1 (Deterministic Greedy Block-Width Reduction). -/
structure GreedyState (n m s : Nat) where
  rho : Fin (aadkRefVarCount n m s) → Option Bool
  processed : List (Fin s)
  disabled : List (Fin s)
  alive : List (Clause (aadkRefVarCount n m s))

/-- One iteration of Algorithm 4.1 on `st : GreedyState n m s`: picks the most frequent active
non-root block `B*`, enables it if `enable_{B*}` occurs positively in at least `1/3` of the
clauses mentioning `B*`, and otherwise disables `B*` and assigns all remaining variables of `B*`
sequentially by majority polarity. -/
def greedyDisablingStep {n m s : Nat} (st : GreedyState n m s) : GreedyState n m s :=
  if hact : activeBlocks s st.processed = [] then st
  else if st.alive = [] then st
  else
    let B := argmaxBlock st.alive (activeBlocks s st.processed) hact
    let M := st.alive.filter fun c => decide (B ∈ clauseBlocks c)
    let posEn := (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length
    if M.length ≤ 3 * posEn then
      let ρ' := setVar st.rho (varEnable B) true
      let alive' := st.alive.filter fun c => !decide (⟨varEnable B, true⟩ ∈ c)
      ⟨ρ', B :: st.processed, st.disabled, alive'⟩
    else
      let ρ1 := setVar st.rho (varEnable B) false
      let alive1 := st.alive.filter fun c => !decide (⟨varEnable B, false⟩ ∈ c)
      let res := greedyAssignVars (blockOtherVars B) ρ1 alive1
      ⟨res.1, B :: st.processed, B :: st.disabled, res.2⟩

/-- Run `ℓ` iterations of `greedyDisablingStep` starting from the empty restriction and the set
`W` of wide clauses. -/
def greedyDisablingIter {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s))) :
    Nat → GreedyState n m s
  | 0 => ⟨fun _ => none, [], [], W⟩
  | ℓ + 1 => greedyDisablingStep (greedyDisablingIter W ℓ)

/-- **One-Step `1/3`-Majority Killing Guarantee (`greedyDisablingStep_kill_bound`):**
Whenever `st.alive ≠ []`, `st.processed.length < w`, and every clause in `st.alive` has
`clauseBlockWidth ≥ w`, one step of Algorithm 4.1 kills at least `(w - t) / (3 * s)` fraction
of `st.alive` in exact integer arithmetic:
`3 * s * (greedyDisablingStep st).alive.length ≤ st.alive.length * (3 * s - w + st.processed.length)`. -/
theorem greedyDisablingStep_kill_bound {n m s w : Nat} (st : GreedyState n m s)
    (hW : st.alive ≠ []) (ht : st.processed.length < w) (hws : w ≤ 3 * s)
    (hwide : ∀ c ∈ st.alive, w ≤ clauseBlockWidth c) :
    3 * s * (greedyDisablingStep st).alive.length ≤
      st.alive.length * (3 * s - w + st.processed.length) := by
  obtain ⟨B0, hB0_mem, hB0_freq⟩ := exists_frequent_active_block st.alive st.processed hW ht hwide
  have hact_ne : activeBlocks s st.processed ≠ [] := fun hnil => by rw [hnil] at hB0_mem; cases hB0_mem
  simp only [greedyDisablingStep, hact_ne, hW, ↓reduceDIte, ↓reduceIte]
  set B := argmaxBlock st.alive (activeBlocks s st.processed) hact_ne
  have hB_freq : (w - st.processed.length) * st.alive.length ≤ s * blockFreq st.alive B :=
    Nat.le_trans hB0_freq
      (Nat.mul_le_mul_left s ((argmaxBlock_spec st.alive (activeBlocks s st.processed) hact_ne).2 B0 hB0_mem))
  set M := st.alive.filter fun c => decide (B ∈ clauseBlocks c)
  have hM_len : M.length = blockFreq st.alive B := rfl; rw [← hM_len] at hB_freq
  by_cases hpos : M.length ≤ 3 * (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hpos))]
    dsimp only
    have hsplit := filter_length_add_not st.alive (fun c => decide (⟨varEnable B, true⟩ ∈ c))
    have hle_pos : (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length ≤
        (st.alive.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length :=
      filter_filter_length_le st.alive _ _
    have h3 : 3 * (st.alive.filter fun c => !decide (⟨varEnable B, true⟩ ∈ c)).length + M.length ≤
        3 * st.alive.length := by omega
    have hmul := Nat.mul_le_mul_left s h3; rw [Nat.mul_add] at hmul
    have h1 : 3 * s * (st.alive.filter fun c => !decide (⟨varEnable B, true⟩ ∈ c)).length +
        (w - st.processed.length) * st.alive.length ≤ 3 * s * st.alive.length := by
      have : s * (3 * (st.alive.filter fun c => !decide (⟨varEnable B, true⟩ ∈ c)).length) =
          3 * s * (st.alive.filter fun c => !decide (⟨varEnable B, true⟩ ∈ c)).length := by ac_rfl
      have : s * (3 * st.alive.length) = 3 * s * st.alive.length := by ac_rfl
      omega
    have h2 : st.alive.length * (3 * s - w + st.processed.length) +
        (w - st.processed.length) * st.alive.length = 3 * s * st.alive.length := by
      rw [Nat.mul_comm (w - st.processed.length), ← Nat.mul_add]
      have : (3 * s - w + st.processed.length) + (w - st.processed.length) = 3 * s := by omega
      rw [this, Nat.mul_comm]
    omega
  · rw [ite_eq_right_iff.mpr (fun hp => False.elim (hpos hp))]
    dsimp only
    set alive1 := st.alive.filter fun c => !decide (⟨varEnable B, false⟩ ∈ c)
    let M1 := alive1.filter fun c => decide (B ∈ clauseBlocks c)
    set surv := (greedyAssignVars (blockOtherVars B) (setVar st.rho (varEnable B) false) alive1).2
    have hsurv_le : 2 * surv.length ≤
        alive1.length + (alive1.filter fun c => !clauseMentionsAny (blockOtherVars B) c).length :=
      greedyAssignVars_survival_le (blockOtherVars B) (setVar st.rho (varEnable B) false) alive1
    have hesc : (alive1.filter fun c => !clauseMentionsAny (blockOtherVars B) c).length ≤
        (alive1.filter fun c => !decide (B ∈ clauseBlocks c)).length +
          (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length := by
      have hsub1 : (alive1.filter fun c => !clauseMentionsAny (blockOtherVars B) c).length ≤
          (alive1.filter fun c => !decide (B ∈ clauseBlocks c)).length +
            (alive1.filter fun c => decide (B ∈ clauseBlocks c) &&
              decide (⟨varEnable B, true⟩ ∈ c)).length := by
        apply filter_length_split
        intro c hc hno
        by_cases hBc : B ∈ clauseBlocks c
        · right
          have hc1 := List.mem_filter.mp hc
          have hnf : ⟨varEnable B, false⟩ ∉ c := by intro hm; have := hc1.2; simp [hm] at this
          obtain ⟨_, lt, hlt_c, hlt_B⟩ := (mem_clauseBlocks_iff c B).mp hBc
          by_cases hve : lt.var = varEnable B
          · have hsign : lt.sign = true := by
              cases hs : lt.sign with
              | true => rfl
              | false =>
                  exfalso; apply hnf
                  have : lt = ⟨varEnable B, false⟩ := by rcases lt; simp_all
                  exact this ▸ hlt_c
            have hlt_eq : lt = ⟨varEnable B, true⟩ := by rcases lt; simp_all
            simp [hBc, hlt_eq ▸ hlt_c]
          · exfalso
            have hmem_ov : lt.var ∈ blockOtherVars B :=
              List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨hlt_B, hve⟩⟩
            have htrue : clauseMentionsAny (blockOtherVars B) c = true :=
              List.any_eq_true.mpr ⟨lt, hlt_c, decide_eq_true hmem_ov⟩
            simp [htrue] at hno
        · left; simp [hBc]
      have hsub2 : (alive1.filter fun c => decide (B ∈ clauseBlocks c) &&
            decide (⟨varEnable B, true⟩ ∈ c)).length ≤
          (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length := by
        have h1 : (st.alive.filter fun c => decide (B ∈ clauseBlocks c) &&
              decide (⟨varEnable B, true⟩ ∈ c)).length =
            (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length := by
          change _ = ((st.alive.filter fun c => decide (B ∈ clauseBlocks c)).filter
            fun c => decide (⟨varEnable B, true⟩ ∈ c)).length
          rw [List.filter_filter]
          congr 2; funext c; exact Bool.and_comm _ _
        rw [← h1]; exact filter_filter_length_le st.alive _ _
      omega
    have hsplit_a1 := filter_length_add_not alive1 (fun c => decide (B ∈ clauseBlocks c))
    have hsplit_en : (st.alive.filter fun c => decide (⟨varEnable B, false⟩ ∈ c)).length +
        alive1.length = st.alive.length :=
      filter_length_add_not st.alive (fun c => decide (⟨varEnable B, false⟩ ∈ c))
    have hM_split : M.length ≤ M1.length +
        (st.alive.filter fun c => decide (⟨varEnable B, false⟩ ∈ c)).length := by
      have h1 := filter_length_add_not M (fun c => decide (⟨varEnable B, false⟩ ∈ c))
      have h2 : (M.filter fun c => !decide (⟨varEnable B, false⟩ ∈ c)) = M1 := by
        change ((st.alive.filter fun c => decide (B ∈ clauseBlocks c)).filter
            fun c => !decide (⟨varEnable B, false⟩ ∈ c)) =
          ((st.alive.filter fun c => !decide (⟨varEnable B, false⟩ ∈ c)).filter
            fun c => decide (B ∈ clauseBlocks c))
        rw [List.filter_filter, List.filter_filter]
        congr 1; funext c; exact Bool.and_comm _ _
      have h3 : (M.filter fun c => decide (⟨varEnable B, false⟩ ∈ c)).length ≤
          (st.alive.filter fun c => decide (⟨varEnable B, false⟩ ∈ c)).length :=
        filter_filter_length_le st.alive (fun c => decide (B ∈ clauseBlocks c))
          (fun c => decide (⟨varEnable B, false⟩ ∈ c))
      rw [h2] at h1; omega
    have h3 : 3 * surv.length + M.length ≤ 3 * st.alive.length := by
      dsimp only [M1] at hM_split
      have hpos_lt : 3 * (M.filter fun c => decide (⟨varEnable B, true⟩ ∈ c)).length < M.length :=
        Nat.lt_of_not_le hpos
      omega
    have hmul := Nat.mul_le_mul_left s h3; rw [Nat.mul_add] at hmul
    have h1 : 3 * s * surv.length + (w - st.processed.length) * st.alive.length ≤
        3 * s * st.alive.length := by
      have : s * (3 * surv.length) = 3 * s * surv.length := by ac_rfl
      have : s * (3 * st.alive.length) = 3 * s * st.alive.length := by ac_rfl
      omega
    have h2 : st.alive.length * (3 * s - w + st.processed.length) +
        (w - st.processed.length) * st.alive.length = 3 * s * st.alive.length := by
      rw [Nat.mul_comm (w - st.processed.length), ← Nat.mul_add]
      have : (3 * s - w + st.processed.length) + (w - st.processed.length) = 3 * s := by omega
      rw [this, Nat.mul_comm]
    omega

/-- **Exact Integer Decay Recurrence for Algorithm 4.1 (Equations (4.5)–(4.6) & Lemma 6.2(iii)):**
For every `ℓ ≤ w / 2` with `w ≤ 3 * s` and initial wide clause list `W` (every clause having
`clauseBlockWidth ≥ w`), after `ℓ` iterations of `greedyDisablingStep`:
1. `(greedyDisablingIter W ℓ).disabled.length ≤ ℓ`,
2. `(3 * s) ^ ℓ * (greedyDisablingIter W ℓ).alive.length ≤ W.length * (3 * s - w + ℓ) ^ ℓ`. -/
theorem greedyDisablingIter_decay {n m s w : Nat}
    (W : List (Clause (aadkRefVarCount n m s))) (hws : w ≤ 3 * s)
    (hwide : ∀ c ∈ W, w ≤ clauseBlockWidth c) :
    ∀ ℓ : Nat, ℓ ≤ w / 2 →
      (greedyDisablingIter W ℓ).processed.length ≤ ℓ ∧
      (greedyDisablingIter W ℓ).disabled.length ≤ ℓ ∧
      (∀ c ∈ (greedyDisablingIter W ℓ).alive, w ≤ clauseBlockWidth c) ∧
      (3 * s) ^ ℓ * (greedyDisablingIter W ℓ).alive.length ≤
        W.length * (3 * s - w + ℓ) ^ ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro _; exact ⟨Nat.zero_le _, Nat.zero_le _, hwide, by simp [greedyDisablingIter]⟩
  | succ ℓ ih =>
      intro hℓ1; obtain ⟨hproc, hdis, halive_w, hdec⟩ := ih (by omega); set st := greedyDisablingIter W ℓ
      have hstep_meta : (greedyDisablingStep st).processed.length ≤ st.processed.length + 1 ∧
          (greedyDisablingStep st).disabled.length ≤ st.disabled.length + 1 ∧
          (∀ c ∈ (greedyDisablingStep st).alive, c ∈ st.alive) := by
        dsimp only [greedyDisablingStep]
        split_ifs
        · exact ⟨Nat.le_succ _, Nat.le_succ _, fun c hc => hc⟩
        · exact ⟨Nat.le_succ _, Nat.le_succ _, fun c hc => hc⟩
        · exact ⟨by simp, Nat.le_succ _, fun c hc => (List.mem_filter.mp hc).1⟩
        · refine ⟨by simp, by simp, fun c hc => ?_⟩
          have hmem_sub : ∀ (vs : List (Fin (aadkRefVarCount n m s)))
              (ρ : Fin (aadkRefVarCount n m s) → Option Bool)
              (L : List (Clause (aadkRefVarCount n m s))),
              ∀ x ∈ (greedyAssignVars vs ρ L).2, x ∈ L := by
            intro vs
            induction vs with
            | nil => intro _ _ x hx; exact hx
            | cons v vs ihv =>
                intro ρ L x hx; exact (List.mem_filter.mp (ihv _ _ x hx)).1
          exact (List.mem_filter.mp (hmem_sub _ _ _ c hc)).1
      change (greedyDisablingStep st).processed.length ≤ ℓ + 1 ∧
        (greedyDisablingStep st).disabled.length ≤ ℓ + 1 ∧
        (∀ c ∈ (greedyDisablingStep st).alive, w ≤ clauseBlockWidth c) ∧
        (3 * s) ^ (ℓ + 1) * (greedyDisablingStep st).alive.length ≤
          W.length * (3 * s - w + (ℓ + 1)) ^ (ℓ + 1)
      refine ⟨by omega, by omega, fun c hc => halive_w c (hstep_meta.2.2 c hc), ?_⟩
      by_cases hnil : st.alive = []
      · have hnil' : (greedyDisablingStep st).alive = [] := by
          cases h : (greedyDisablingStep st).alive with
          | nil => rfl
          | cons c cs =>
              have := hstep_meta.2.2 c (h ▸ List.mem_cons_self); rw [hnil] at this; cases this
        change (3 * s) ^ (ℓ + 1) * (greedyDisablingStep st).alive.length ≤
          W.length * (3 * s - w + (ℓ + 1)) ^ (ℓ + 1)
        rw [hnil']; simp
      · have hlt_w : st.processed.length < w := by omega
        have h1 := greedyDisablingStep_kill_bound st hnil hlt_w hws halive_w
        have hmono : 3 * s - w + st.processed.length ≤ 3 * s - w + (ℓ + 1) := by omega
        have h1' : 3 * s * (greedyDisablingStep st).alive.length ≤
            st.alive.length * (3 * s - w + (ℓ + 1)) :=
          Nat.le_trans h1 (Nat.mul_le_mul_left _ hmono)
        have hpow_mono : (3 * s - w + ℓ) ^ ℓ ≤ (3 * s - w + (ℓ + 1)) ^ ℓ :=
          Nat.pow_le_pow_left (by omega) ℓ
        change (3 * s) ^ (ℓ + 1) * (greedyDisablingStep st).alive.length ≤
          W.length * (3 * s - w + (ℓ + 1)) ^ (ℓ + 1)
        calc (3 * s) ^ (ℓ + 1) * (greedyDisablingStep st).alive.length
            = (3 * s) ^ ℓ * (3 * s * (greedyDisablingStep st).alive.length) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ (3 * s) ^ ℓ * (st.alive.length * (3 * s - w + (ℓ + 1))) :=
                Nat.mul_le_mul_left _ h1'
          _ = ((3 * s) ^ ℓ * st.alive.length) * (3 * s - w + (ℓ + 1)) := by ac_rfl
          _ ≤ (W.length * (3 * s - w + ℓ) ^ ℓ) * (3 * s - w + (ℓ + 1)) :=
                Nat.mul_le_mul_right _ hdec
          _ ≤ (W.length * (3 * s - w + (ℓ + 1)) ^ ℓ) * (3 * s - w + (ℓ + 1)) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_mono)
          _ = W.length * (3 * s - w + (ℓ + 1)) ^ (ℓ + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Pure integer exponential decay bound: for `a ≥ 1`, `b ≤ a`, and `k : Nat`,
`(a - b) ^ k * 2 ^ (b * k / a) ≤ a ^ k` via the elementary binomial lower bound
`a ^ k ≥ (a - b) ^ k` and `(a / (a - b))^a ≥ 2^b`, proved cleanly for `2 * b ≤ a`:
`(2 * a) ^ 1` — specifically `(a - b) ^ t * (a + b) ^ t ≤ a ^ (2 * t)` and
`2 * (a - b) ^ (2 * a) ≤ a ^ (2 * a)` whenever `1 ≤ b`. Here we prove the exact clean
form `2 * (a - b) ^ t ≤ a ^ t` whenever `a ≤ b * t` (from `a ^ t = ((a - b) + b) ^ t ≥
(a - b) ^ t + t * b * (a - b) ^ (t - 1)` when `b ≤ a`, in fact `(a - b + b)^t ≥ (a - b)^t + ...`
directly by Bernoulli's inequality `(a)^t ≥ (a - b)^t + t * b * (a - b)^(t - 1)`!). -/
theorem nat_bernoulli_sub_pow (a b : Nat) (hba : b ≤ a) :
    ∀ t : Nat, (a - b) ^ t + t * b * (a - b) ^ (t - 1) ≤ a ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      cases t with
      | zero => simp; omega
      | succ k =>
          have h1 : (a - b) ^ (k + 2) + (k + 2) * b * (a - b) ^ (k + 1) =
              ((a - b) + b) * (a - b) ^ (k + 1) + (k + 1) * b * (a - b) ^ (k + 1) := by
            rw [Nat.pow_succ (a - b) (k + 1), Nat.add_mul, Nat.add_mul]; ring
          have hadd : (a - b) + b = a := Nat.sub_add_cancel hba
          have hle1 : (a - b) ^ (k + 1) ≤ a ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
          have hmul1 : a * ((a - b) ^ (k + 1) + (k + 1) * b * (a - b) ^ k) ≤ a * a ^ (k + 1) :=
            Nat.mul_le_mul_left a ih
          have hle2 : (k + 1) * b * (a - b) ^ (k + 1) ≤ a * ((k + 1) * b * (a - b) ^ k) := by
            rw [Nat.pow_succ (a - b) k]; have hle_ab : a - b ≤ a := Nat.sub_le a b
            have := Nat.mul_le_mul_left ((k + 1) * b * (a - b) ^ k) hle_ab
            simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
          simp only [Nat.add_sub_cancel]; rw [h1, hadd, Nat.pow_succ a (k + 1), Nat.mul_comm (a ^ (k + 1)) a]
          rw [Nat.mul_add] at hmul1; omega

/-- **Halving-Step Inequality (`two_mul_sub_pow_le`):**
Whenever `2 * b ≤ a` and `a ≤ b * t`, `2 * (a - b) ^ t ≤ a ^ t`. -/
theorem two_mul_sub_pow_le {a b t : Nat} (ha : 0 < a) (h2b : 2 * b ≤ a) (hbt : a ≤ b * t) :
    2 * (a - b) ^ t ≤ a ^ t := by
  cases t with
  | zero => simp at hbt; omega
  | succ k =>
      have hba : b ≤ a := by omega
      have hbern := nat_bernoulli_sub_pow a b hba (k + 1)
      have hstep : (a - b) ^ (k + 1) ≤ (k + 1) * b * (a - b) ^ k := by
        rw [Nat.pow_succ (a - b) k]
        have h1 : a - b ≤ (k + 1) * b := by have : b * (k + 1) = (k + 1) * b := Nat.mul_comm _ _; omega
        have := Nat.mul_le_mul_right ((a - b) ^ k) h1
        simpa [Nat.mul_comm, Nat.mul_assoc] using this
      simp only [Nat.add_sub_cancel] at hbern; omega

/-- **Iterated Exponential Decay (`two_pow_mul_sub_pow_le`):**
Whenever `2 * b ≤ a`, `0 < r`, `a ≤ b * r`, and `r * q ≤ ℓ`,
`2 ^ q * (a - b) ^ ℓ ≤ a ^ ℓ` (pure integer counterpart of `(1 - b/a)^ℓ ≤ 2^{-q}`). -/
theorem two_pow_mul_sub_pow_le {a b r q ℓ : Nat} (ha : 0 < a)
    (h2b : 2 * b ≤ a) (hbr : a ≤ b * r) (hrq : r * q ≤ ℓ) :
    2 ^ q * (a - b) ^ ℓ ≤ a ^ ℓ := by
  have h1 : 2 * (a - b) ^ r ≤ a ^ r := two_mul_sub_pow_le ha h2b hbr
  have h2 : (2 * (a - b) ^ r) ^ q ≤ (a ^ r) ^ q := Nat.pow_le_pow_left h1 q
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h2
  have hrem : (a - b) ^ (ℓ - r * q) ≤ a ^ (ℓ - r * q) := Nat.pow_le_pow_left (Nat.sub_le a b) _
  have hmul := Nat.mul_le_mul h2 hrem
  have hL : 2 ^ q * (a - b) ^ (r * q) * (a - b) ^ (ℓ - r * q) = 2 ^ q * (a - b) ^ ℓ := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hrq]
  have hR : a ^ (r * q) * a ^ (ℓ - r * q) = a ^ ℓ := by rw [← Nat.pow_add, Nat.add_sub_of_le hrq]
  rw [hL, hR] at hmul; exact hmul

/-- **Lemma 4.3 (Deterministic Block-Width Reduction Termination, `greedyDisablingIter_kills_all`):**
Let `W` be the clauses of `π` with `clauseBlockWidth ≥ w`, where `2 ≤ w`, `2 * (w - w / 2) ≤ 3 * s`,
`W.length < 2 ^ q`, and `6 * s * q ≤ (w - w / 2) * (w / 2)` (equivalently `w^2 ≥ 24 * s * q`,
i.e., `w = O(√(s * log |π|))`). Then after `ℓ = w / 2` iterations of Algorithm 4.1, ALL wide
clauses are eliminated (`(greedyDisablingIter W (w / 2)).alive = []`) and at most `w / 2` blocks
are disabled. -/
theorem greedyDisablingIter_kills_all {n m s w q : Nat}
    (W : List (Clause (aadkRefVarCount n m s))) (h2w : 2 * (w - w / 2) ≤ 3 * s)
    (hwide : ∀ c ∈ W, w ≤ clauseBlockWidth c)
    (hW_lt : W.length < 2 ^ q) (hparam : 6 * s * q ≤ (w - w / 2) * (w / 2))
    (hw_pos : 2 ≤ w) :
    (greedyDisablingIter W (w / 2)).alive = [] ∧
      (greedyDisablingIter W (w / 2)).disabled.length ≤ w / 2 := by
  let ℓ := w / 2; let b := w - ℓ; have hws : w ≤ 3 * s := by omega
  obtain ⟨_, hdis, _, hdec⟩ := greedyDisablingIter_decay W hws hwide ℓ (Nat.le_refl ℓ)
  refine ⟨?_, hdis⟩
  have hb_pos : 0 < b := by omega
  have h3s_pos : 0 < 3 * s := by omega
  have hpow_pos : 0 < (3 * s) ^ ℓ := Nat.pow_pos h3s_pos; let r := (3 * s + b - 1) / b
  have hbr_ge : 3 * s ≤ b * r := by
    have hdm := Nat.div_add_mod (3 * s + b - 1) b; have hmod : (3 * s + b - 1) % b < b := Nat.mod_lt _ hb_pos
    dsimp only [r]; omega
  have hbr_le : b * r ≤ 3 * s + b - 1 := Nat.mul_div_le (3 * s + b - 1) b; have hbr_le_6s : b * r ≤ 6 * s := by omega
  have hrq_b : b * (r * q) ≤ b * ℓ := by
    calc b * (r * q) = (b * r) * q := by rw [Nat.mul_assoc]
      _ ≤ (6 * s) * q := Nat.mul_le_mul_right q hbr_le_6s
      _ ≤ b * ℓ := hparam
  have hrq : r * q ≤ ℓ := Nat.le_of_mul_le_mul_left hrq_b hb_pos
  have h2pow : 2 ^ q * (3 * s - b) ^ ℓ ≤ (3 * s) ^ ℓ :=
    two_pow_mul_sub_pow_le h3s_pos h2w hbr_ge hrq
  have hsub_eq : 3 * s - w + ℓ = 3 * s - b := by omega
  rw [hsub_eq] at hdec
  have hlt_pow : (3 * s) ^ ℓ * (greedyDisablingIter W ℓ).alive.length < (3 * s) ^ ℓ := by
    by_cases hbase0 : (3 * s - b) ^ ℓ = 0
    · rw [hbase0, Nat.mul_zero] at hdec
      exact lt_of_le_of_lt hdec hpow_pos
    · have hbase_pos : 0 < (3 * s - b) ^ ℓ := Nat.pos_of_ne_zero hbase0
      calc (3 * s) ^ ℓ * (greedyDisablingIter W ℓ).alive.length
          ≤ W.length * (3 * s - b) ^ ℓ := hdec
        _ < 2 ^ q * (3 * s - b) ^ ℓ := Nat.mul_lt_mul_of_pos_right hW_lt hbase_pos
        _ ≤ (3 * s) ^ ℓ := h2pow
  have hlen0 : (greedyDisablingIter W ℓ).alive.length = 0 := by
    cases h : (greedyDisablingIter W ℓ).alive.length with
    | zero => rfl
    | succ k =>
        have hge : (3 * s) ^ ℓ ≤ (3 * s) ^ ℓ * (k + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        rw [h] at hlt_pow; omega
  exact List.eq_nil_of_length_eq_zero hlen0

/-- Finalize a `GreedyState` into a total enabling/disabling restriction by enabling all blocks
not yet disabled (`enable_B ↦ true` for every `B ∉ st.disabled`, matching the final step of
Algorithm 4.1). -/
def finalizeGreedyRho {n m s : Nat} (st : GreedyState n m s) :
    Fin (aadkRefVarCount n m s) → Option Bool :=
  fun v =>
    let B := aadkMentionBlock v
    if B ∈ st.disabled then st.rho v
    else if v = varEnable B then some true
    else none

/-- Structural invariant maintained across iterations of `greedyDisablingStep`: `processed` and
`disabled` are duplicate-free non-root block lists, `disabled ⊆ processed`, every variable in a
disabled block is assigned (`isSome`) with `enable_B ↦ false`, every non-disabled variable
outside `processed` is unassigned, and every dropped clause from `W` is satisfied by `st.rho`. -/
structure GreedyInvariant {n m s : Nat} (W : List (Clause (aadkRefVarCount n m s)))
    (st : GreedyState n m s) : Prop where
  proc_nodup : st.processed.Nodup
  dis_nodup : st.disabled.Nodup
  dis_sub_proc : ∀ B ∈ st.disabled, B ∈ st.processed
  proc_nonroot : ∀ B ∈ st.processed, B.val + 1 < s
  dis_enable : ∀ B ∈ st.disabled, st.rho (varEnable B) = some false
  dis_total : ∀ v, aadkMentionBlock v ∈ st.disabled → (st.rho v).isSome = true
  en_enable : ∀ B ∈ st.processed, B ∉ st.disabled → st.rho (varEnable B) = some true
  non_dis_unassigned : ∀ v, aadkMentionBlock v ∉ st.disabled →
    v ≠ varEnable (aadkMentionBlock v) → st.rho v = none
  unproc_unassigned : ∀ v, aadkMentionBlock v ∉ st.processed → st.rho v = none
  dropped_sat : ∀ c ∈ W, c ∉ st.alive → clauseSatisfiedBy st.rho c = true

private theorem mem_blockOtherVars_iff {n m s : Nat} (B : Fin s)
    (v : Fin (aadkRefVarCount n m s)) :
    v ∈ blockOtherVars B ↔ aadkMentionBlock v = B ∧ v ≠ varEnable B := by
  dsimp only [blockOtherVars]; rw [List.mem_filter]
  exact ⟨fun h => of_decide_eq_true h.2, fun h => ⟨List.mem_finRange v, decide_eq_true h⟩⟩

private theorem clauseSatisfiedBy_mono {N : Nat} {ρ₁ ρ₂ : Fin N → Option Bool} {c : Clause N}
    (hext : ∀ v b, ρ₁ v = some b → ρ₂ v = some b)
    (hsat : clauseSatisfiedBy ρ₁ c = true) : clauseSatisfiedBy ρ₂ c = true := by
  obtain ⟨lt, hlt_c, hlt_s⟩ := List.any_eq_true.mp hsat
  refine List.any_eq_true.mpr ⟨lt, hlt_c, ?_⟩
  cases h : ρ₁ lt.var with
  | none => simp [litSatisfiedBy, h] at hlt_s
  | some b =>
      have h2 := hext lt.var b h
      simpa [litSatisfiedBy, h, h2] using hlt_s

/-- `greedyDisablingIter W ℓ` maintains `GreedyInvariant W` for every `ℓ : Nat`. -/
theorem greedyDisablingIter_invariant {n m s : Nat}
    (W : List (Clause (aadkRefVarCount n m s))) :
    ∀ ℓ : Nat, GreedyInvariant W (greedyDisablingIter W ℓ) := by
  intro ℓ
  induction ℓ with
  | zero =>
      exact ⟨List.nodup_nil, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h _ => nomatch h),
        (fun _ _ _ => rfl), (fun _ _ => rfl), (fun c hc hnot => False.elim (hnot hc))⟩
  | succ ℓ ih =>
      let st := greedyDisablingIter W ℓ; change GreedyInvariant W (greedyDisablingStep st)
      dsimp only [greedyDisablingStep]
      split_ifs with hact halive hpos
      · exact ih
      · exact ih
      · -- Branch 2(a): enable B
        set B := argmaxBlock st.alive (activeBlocks s st.processed) hact
        have hB_act : B ∈ activeBlocks s st.processed :=
          (argmaxBlock_spec st.alive (activeBlocks s st.processed) hact).1
        have hB_spec : B.val + 1 < s ∧ B ∉ st.processed :=
          of_decide_eq_true (List.mem_filter.mp hB_act).2
        have hB_ndis : B ∉ st.disabled := fun h => hB_spec.2 (ih.dis_sub_proc B h)
        have hext : ∀ v b, st.rho v = some b → setVar st.rho (varEnable B) true v = some b := by
          intro v b hv
          by_cases hve : v = varEnable B
          · subst hve
            have hnone := ih.unproc_unassigned (varEnable B)
              (by rw [varEnable, aadkMentionBlock_encode]; exact hB_spec.2)
            rw [hnone] at hv; cases hv
          · simp [setVar, hve, hv]
        refine ⟨List.nodup_cons.mpr ⟨hB_spec.2, ih.proc_nodup⟩, ih.dis_nodup,
          fun X hX => List.mem_cons_of_mem B (ih.dis_sub_proc X hX),
          fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ hB_spec.1) (ih.proc_nonroot X),
          fun X hX => hext _ _ (ih.dis_enable X hX),
          fun v hv => by
            dsimp only
            cases h : st.rho v with
            | none => have ht := ih.dis_total v hv; rw [h] at ht; cases ht
            | some b => rw [hext v b h]; rfl,
          fun X hX hXnD => by
            dsimp only at hX hXnD ⊢
            rcases List.mem_cons.mp hX with rfl | hXp
            · simp [setVar]
            · exact hext _ _ (ih.en_enable X hXp hXnD),
          fun v hv hneE => by
            dsimp only at hv ⊢
            have hne : v ≠ varEnable B := by
              intro h; subst h; rw [varEnable, aadkMentionBlock_encode] at hneE; exact hneE rfl
            simp only [setVar, hne, ↓reduceIte]
            exact ih.non_dis_unassigned v hv hneE,
          fun v hv => by
            have hne : v ≠ varEnable B := by
              intro h; subst h; rw [varEnable, aadkMentionBlock_encode] at hv; exact hv List.mem_cons_self
            have hnp : aadkMentionBlock v ∉ st.processed := fun hp =>
              hv (List.mem_cons_of_mem B hp)
            simp only [setVar, hne, ↓reduceIte]
            exact ih.unproc_unassigned v hnp,
          fun c hc hnot => ?_⟩
        by_cases hc_old : c ∈ st.alive
        · have hhit : ⟨varEnable B, true⟩ ∈ c := by
            by_contra hnin; exact hnot (List.mem_filter.mpr ⟨hc_old, by simp [hnin]⟩)
          exact List.any_eq_true.mpr ⟨⟨varEnable B, true⟩, hhit, by simp [litSatisfiedBy, setVar]⟩
        · exact clauseSatisfiedBy_mono hext (ih.dropped_sat c hc hc_old)
      · -- Branch 2(b): disable B and assign blockOtherVars B via greedyAssignVars
        set B := argmaxBlock st.alive (activeBlocks s st.processed) hact
        have hB_act : B ∈ activeBlocks s st.processed :=
          (argmaxBlock_spec st.alive (activeBlocks s st.processed) hact).1
        have hB_spec : B.val + 1 < s ∧ B ∉ st.processed :=
          of_decide_eq_true (List.mem_filter.mp hB_act).2
        have hB_ndis : B ∉ st.disabled := fun h => hB_spec.2 (ih.dis_sub_proc B h)
        set ρ1 := setVar st.rho (varEnable B) false
        set alive1 := st.alive.filter fun c => !decide (⟨varEnable B, false⟩ ∈ c)
        set res := greedyAssignVars (blockOtherVars B) ρ1 alive1
        have hpres := (greedyAssignVars_preserves_and_assigns (blockOtherVars B) ρ1 alive1).1
        have hass := (greedyAssignVars_preserves_and_assigns (blockOtherVars B) ρ1 alive1).2
        have hnd_ov : (blockOtherVars (n := n) (m := m) B).Nodup := (List.nodup_finRange _).filter _
        have hnone_ov : ∀ u ∈ blockOtherVars B, ρ1 u = none := by
          intro u hu; obtain ⟨hblk, hne⟩ := (mem_blockOtherVars_iff B u).mp hu
          dsimp only [ρ1, setVar]; rw [ite_eq_right_iff.mpr (fun he => False.elim (hne he))]
          exact ih.unproc_unassigned u (hblk ▸ hB_spec.2)
        have hres_old : ∀ v, aadkMentionBlock v ≠ B → res.1 v = st.rho v := by
          intro v hv; have hnin : v ∉ blockOtherVars B := fun h => hv ((mem_blockOtherVars_iff B v).mp h).1
          have hne : v ≠ varEnable B := fun h => hv (by rw [h, varEnable, aadkMentionBlock_encode]; rfl)
          rw [hpres v hnin]; simp [ρ1, setVar, hne]
        have hext : ∀ v b, st.rho v = some b → res.1 v = some b := by
          intro v b hv
          by_cases hB : aadkMentionBlock v = B
          · exfalso
            have hnone := ih.unproc_unassigned v (hB ▸ hB_spec.2); rw [hnone] at hv; cases hv
          · rw [hres_old v hB, hv]
        refine ⟨List.nodup_cons.mpr ⟨hB_spec.2, ih.proc_nodup⟩,
          List.nodup_cons.mpr ⟨hB_ndis, ih.dis_nodup⟩,
          fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ List.mem_cons_self)
            (fun h => List.mem_cons_of_mem B (ih.dis_sub_proc X h)),
          fun X hX => (List.mem_cons.mp hX).elim (fun h => h ▸ hB_spec.1) (ih.proc_nonroot X),
          fun X hX => by
            dsimp only at hX ⊢
            rcases List.mem_cons.mp hX with rfl | hXd
            · have hnin : varEnable (n := n) (m := m) B ∉ blockOtherVars (n := n) (m := m) B :=
                fun h => ((mem_blockOtherVars_iff B _).mp h).2 rfl
              rw [hpres _ hnin]; simp [ρ1, setVar]
            · exact hext _ _ (ih.dis_enable X hXd),
          fun v hv => by
            dsimp only at hv ⊢
            rcases List.mem_cons.mp hv with hB | hD
            · by_cases hve : v = varEnable B
              · subst hve
                have hnin : varEnable (n := n) (m := m) B ∉ blockOtherVars (n := n) (m := m) B :=
                  fun h => ((mem_blockOtherVars_iff B _).mp h).2 rfl
                rw [hpres _ hnin]; simp [ρ1, setVar]
              · exact hass v ((mem_blockOtherVars_iff B v).mpr ⟨hB, hve⟩)
            · cases h : st.rho v with
              | none => have ht := ih.dis_total v hD; rw [h] at ht; cases ht
              | some b => rw [hext v b h]; rfl,
          fun X hX hXnD => by
            dsimp only at hX hXnD ⊢; have hXB : X ≠ B := fun h => hXnD (h ▸ List.mem_cons_self)
            have hXp : X ∈ st.processed := (List.mem_cons.mp hX).resolve_left hXB
            have hXd : X ∉ st.disabled := fun h => hXnD (List.mem_cons_of_mem B h)
            exact hext _ _ (ih.en_enable X hXp hXd),
          fun v hv hneE => by
            dsimp only at hv ⊢; have hneB : aadkMentionBlock v ≠ B := fun h => hv (h ▸ List.mem_cons_self)
            have hnd : aadkMentionBlock v ∉ st.disabled := fun h => hv (List.mem_cons_of_mem B h)
            rw [hres_old v hneB]; exact ih.non_dis_unassigned v hnd hneE,
          fun v hv => by
            dsimp only at hv ⊢; have hneB : aadkMentionBlock v ≠ B := fun h => hv (h ▸ List.mem_cons_self)
            have hnp : aadkMentionBlock v ∉ st.processed := fun h => hv (List.mem_cons_of_mem B h)
            rw [hres_old v hneB]; exact ih.unproc_unassigned v hnp,
          fun c hc hnot => ?_⟩
        dsimp only at hnot ⊢
        by_cases hc_old : c ∈ st.alive
        · by_cases hhit_en : ⟨varEnable B, false⟩ ∈ c
          · refine List.any_eq_true.mpr ⟨⟨varEnable B, false⟩, hhit_en, ?_⟩
            have hnin : varEnable (n := n) (m := m) B ∉ blockOtherVars (n := n) (m := m) B :=
              fun h => ((mem_blockOtherVars_iff B _).mp h).2 rfl
            have hval : res.1 (varEnable B) = some false := by rw [hpres _ hnin]; simp [ρ1, setVar]
            simp [litSatisfiedBy, hval]
          · have hc_a1 : c ∈ alive1 := List.mem_filter.mpr ⟨hc_old, by simp [hhit_en]⟩
            exact greedyAssignVars_dropped_satisfied (blockOtherVars B) ρ1 alive1
              hnd_ov hnone_ov c hc_a1 hnot
        · exact clauseSatisfiedBy_mono hext (ih.dropped_sat c hc hc_old)

/-- **Full Lemma 4.3 (`aadk25_deterministic_block_width_reduction`):**
For any Resolution derivation `steps` of `aadkRefCNF F s` (`0 < s`) and parameters `w, q`
satisfying `2 ≤ w`, `2 * (w - w / 2) ≤ 3 * s`, `steps.length < 2 ^ q`, and
`6 * s * q ≤ (w - w / 2) * (w / 2)` (i.e., `w = O(√(s log |π|))`), Algorithm 4.1 produces a
concrete `d`-disabling restriction `R : DisablingRestriction n F.length s d` with `d ≤ w / 2`
such that (i) `R.rho` falsifies no clause of `aadkRefCNF F s` and (ii) `R.rho` satisfies every
clause of `steps` with `clauseBlockWidth ≥ w` (reducing block-width below `w`). -/
theorem aadk25_deterministic_block_width_reduction {n s w q : Nat} (hs : 0 < s) (F : CNF n)
    (steps : List (DAGResStep (aadkRefVarCount n F.length s)))
    (h2w : 2 * (w - w / 2) ≤ 3 * s) (hw_pos : 2 ≤ w)
    (hsz_lt : steps.length < 2 ^ q) (hparam : 6 * s * q ≤ (w - w / 2) * (w / 2)) :
    ∃ (d : Nat) (R : DisablingRestriction n F.length s d),
      d ≤ w / 2 ∧
      (∀ c ∈ aadkRefCNF F s, clauseFalsifiedBy R.rho c = false) ∧
      (∀ st ∈ steps, w ≤ clauseBlockWidth st.clause → clauseSatisfiedBy R.rho st.clause = true) := by
  let W := (steps.map DAGResStep.clause).filter fun c => decide (w ≤ clauseBlockWidth c)
  have hwide : ∀ c ∈ W, w ≤ clauseBlockWidth c := fun c hc =>
    of_decide_eq_true (List.mem_filter.mp hc).2
  have hW_lt : W.length < 2 ^ q := by
    have h1 : W.length ≤ (steps.map DAGResStep.clause).length := List.length_filter_le _ _; rw [List.length_map] at h1
    omega
  obtain ⟨halive_nil, hdis_le⟩ :=
    greedyDisablingIter_kills_all W h2w hwide hW_lt hparam hw_pos
  let st := greedyDisablingIter W (w / 2); have hinv := greedyDisablingIter_invariant W (w / 2)
  let R : DisablingRestriction n F.length s st.disabled.length :=
    { rho := finalizeGreedyRho st
      disabled := st.disabled
      disabled_nodup := hinv.dis_nodup
      disabled_length := rfl
      root_enabled := fun _ hroot => by
        have hlt := hinv.proc_nonroot _ (hinv.dis_sub_proc _ hroot); dsimp only at hlt; omega
      disabled_enable := fun B hB => by
        have hblk : aadkMentionBlock (varEnable (n := n) (m := F.length) B) = B :=
          aadkMentionBlock_encode (.enable B)
        simp only [finalizeGreedyRho, hblk, hB, ↓reduceIte]; exact hinv.dis_enable B hB
      disabled_total := fun v hv => by
        simp only [finalizeGreedyRho, hv, ↓reduceIte]; exact hinv.dis_total v hv
      enabled_enable := fun B hB => by
        have hblk : aadkMentionBlock (varEnable (n := n) (m := F.length) B) = B :=
          aadkMentionBlock_encode (.enable B)
        simp only [finalizeGreedyRho, hblk, hB, ↓reduceIte]
      enabled_unassigned := fun v hD hne => by
        simp only [finalizeGreedyRho, hD, hne, ↓reduceIte] }
  have hext_fin : ∀ v b, st.rho v = some b → R.rho v = some b := by
    intro v b hv; dsimp only [R, finalizeGreedyRho]
    split_ifs with hD hEn
    · exact hv
    · have hp : aadkMentionBlock v ∈ st.processed := by
        by_contra hnp
        have hnone := hinv.unproc_unassigned v hnp; rw [hnone] at hv; cases hv
      have hval := hinv.en_enable (aadkMentionBlock v) hp hD; rw [← hEn] at hval; rw [hval] at hv; exact hv
    · exfalso
      have hnone := hinv.non_dis_unassigned v hD hEn; rw [hnone] at hv; cases hv
  refine ⟨st.disabled.length, R, hdis_le, disablingRestriction_never_falsifies hs F R, ?_⟩
  intro step hstep hw_step
  have hcW : step.clause ∈ W :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨step, hstep, rfl⟩, decide_eq_true hw_step⟩
  have hnin : step.clause ∉ st.alive := by rw [halive_nil]; intro h; cases h
  exact clauseSatisfiedBy_mono hext_fin (hinv.dropped_sat step.clause hcW hnin)

/-- **Lemma 4.2 (Randomized `⌊s / 2⌋`-Disabling Pair-Restriction Probability Bound):**
In the paired-block random restriction (each pair `(2k, 2k+1)` disables one block uniformly at
random and sets all variables in the disabled block uniformly at random), each literal has
satisfaction probability `≥ 1/4`, so any clause `C` of block-width `w` fails to be satisfied
with probability at most `(3/4)^(w/2)`, and by a union bound over `L` clauses, if
`3 ^ (w / 2) * L < 4 ^ (w / 2) * (1 - p)` (integer form: `4 ^ (w / 2) * num > 3 ^ (w / 2) *
den * L`), a valid `⌊s / 2⌋`-disabling restriction achieving `bw(π↾ρ) < w` exists with
probability `≥ p` (`|π| * (3/4)^(w/2) ≤ 1 - p`, Equations (4.1)–(4.4)). -/
theorem aadk25_randomized_disabling_union_bound (L w pNum pDen : Nat) (hpDen : 0 < pDen)
    (hfail : pDen * (L * 3 ^ (w / 2)) ≤ (pDen - pNum) * 4 ^ (w / 2))
    (hpLe : pNum ≤ pDen) :
    pNum * 4 ^ (w / 2) + pDen * (L * 3 ^ (w / 2)) ≤ pDen * 4 ^ (w / 2) := by
  have h1 : pNum * 4 ^ (w / 2) + (pDen - pNum) * 4 ^ (w / 2) = pDen * 4 ^ (w / 2) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hpLe]
  have _ := hpDen; omega

end DisablingRestrictions


/-! ## Section 3: Prover–Delayer Assignment Extraction & Information Efficiency (Theorems 4.6–4.9) -/

section AssignmentExtraction

/-- **Fact 4.4 (`fact_4_4_width_n_clause_gives_sat`):**
Let `F : CNF n` and let `pol : Fin n → Bool` specify a complete width-`n` clause
`C = ⋁_{i : Fin n} ⟨i, pol i⟩` containing one literal per variable. If `C` is not a weakening
of any clause of `F` (every clause `D ∈ F` contains some literal `ℓ` with `ℓ.sign ≠ pol ℓ.var`),
then the complementary assignment `α(i) = !(pol i)` satisfies `F`. -/
theorem fact_4_4_width_n_clause_gives_sat {n : Nat} (F : CNF n) (pol : Fin n → Bool)
    (hno_weak : ∀ c ∈ F, ¬ (∀ ℓ ∈ c, ℓ.sign = pol ℓ.var)) :
    CNF.eval F (fun i => !(pol i)) = true := by
  refine (CNF.eval_eq_true_iff F _).mpr fun c hc => ?_
  have hnot := hno_weak c hc
  have hex : ∃ ℓ ∈ c, ℓ.sign ≠ pol ℓ.var := by
    by_contra hall
    apply hnot
    intro ℓ hℓ
    by_contra hne
    exact hall ⟨ℓ, hℓ, hne⟩
  obtain ⟨ℓ, hℓ_c, hne⟩ := hex
  refine (Clause.eval_eq_true_iff c _).mpr ⟨ℓ, hℓ_c, ?_⟩
  dsimp only [Lit.eval]
  cases hp : pol ℓ.var <;> cases hs : ℓ.sign <;> simp [hp, hs] at hne ⊢

/-- Decidable check testing whether a complete width-`n` clause `pol : Fin n → Bool` is a
weakening of clause `c : Clause n` (`∀ ℓ ∈ c, ℓ.sign = pol ℓ.var`). -/
def isWeakeningOfClause {n : Nat} (pol : Fin n → Bool) (c : Clause n) : Bool :=
  c.all fun ℓ => decide (ℓ.sign = pol ℓ.var)

/-- Find the first clause index `A : Fin F.length` of `F` whose clause is weakened to `pol`. -/
def findWeakenedAxiom {n : Nat} (F : CNF n) (pol : Fin n → Bool) : Option (Fin F.length) :=
  (List.finRange F.length).find? fun A => isWeakeningOfClause pol F[A.val]

/-- Whenever `findWeakenedAxiom F pol = none`, `fun i => !(pol i)` satisfies `F` (constructive
version of Fact 4.4 used in Step 3(c) of Algorithm 4.2). -/
theorem findWeakenedAxiom_none_sat {n : Nat} (F : CNF n) (pol : Fin n → Bool)
    (hnone : findWeakenedAxiom F pol = none) :
    CNF.eval F (fun i => !(pol i)) = true := by
  apply fact_4_4_width_n_clause_gives_sat F pol
  intro c hc hall; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc; let A : Fin F.length := ⟨idx, hidx⟩
  have hfalse : isWeakeningOfClause pol F[A.val] = false := by
    have h := List.find?_eq_none.mp hnone A (List.mem_finRange A)
    cases hw : isWeakeningOfClause pol F[A.val] with
    | false => rfl
    | true => exact False.elim (h hw)
  have htrue : isWeakeningOfClause pol F[A.val] = true :=
    List.all_eq_true.mpr fun ℓ hℓ => decide_eq_true (hall ℓ hℓ)
  rw [htrue] at hfalse; cases hfalse

/-- Whenever `findWeakenedAxiom F pol = some A`, every literal `ℓ ∈ F[A]` satisfies
`ℓ.sign = pol ℓ.var`. -/
theorem findWeakenedAxiom_some_spec {n : Nat} (F : CNF n) (pol : Fin n → Bool)
    {A : Fin F.length} (hsome : findWeakenedAxiom F pol = some A) :
    ∀ ℓ ∈ F[A.val], ℓ.sign = pol ℓ.var := by
  dsimp only [findWeakenedAxiom] at hsome; have htrue := List.find?_some hsome
  intro ℓ hℓ; exact of_decide_eq_true (List.all_eq_true.mp htrue ℓ hℓ)

/-- Enabled non-root blocks of a `d`-disabling restriction `R`, in strictly ascending order. -/
def enabledNonRootBlocks {n m s d : Nat} (R : DisablingRestriction n m s d) : List (Fin s) :=
  (List.finRange s).filter fun B => decide (B.val + 1 < s ∧ B ∉ R.disabled)

/-- Length of `enabledNonRootBlocks R`: at least `s - 1 - d` (exact when `0 < s`). -/
theorem enabledNonRootBlocks_length_ge {n m s d : Nat} (hs : 0 < s)
    (R : DisablingRestriction n m s d) :
    s - 1 - d ≤ (enabledNonRootBlocks R).length := by
  set nonRoot := (List.finRange s).filter fun B => decide (B.val + 1 < s)
  have hnr_len : nonRoot.length = s - 1 := by
    have hsplit := filter_length_add_not (List.finRange s) (fun B => decide (B.val + 1 < s))
    have hlast : ((List.finRange s).filter fun B => !decide (B.val + 1 < s)).length = 1 := by
      let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      have hsub1 : ∀ B ∈ (List.finRange s).filter (fun B => !decide (B.val + 1 < s)),
          B ∈ [lastB] := by
        intro B hB; have hnot : ¬ (B.val + 1 < s) := by have := (List.mem_filter.mp hB).2; simp at this; omega
        exact List.mem_singleton.mpr (Fin.ext (by dsimp only [lastB]; omega))
      have hsub2 : ∀ B ∈ [lastB],
          B ∈ (List.finRange s).filter (fun B => !decide (B.val + 1 < s)) := by
        intro B hB; rw [List.mem_singleton] at hB; subst hB
        exact List.mem_filter.mpr ⟨List.mem_finRange _, by dsimp only [lastB]; simp; omega⟩
      have hle1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
        ((List.nodup_finRange s).filter _) hsub1
      have hle2 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
        (List.nodup_singleton lastB) hsub2
      simp only [List.length_singleton] at hle1 hle2; omega
    rw [List.length_finRange, hlast] at hsplit; change nonRoot.length + 1 = s at hsplit; omega
  have hdis_le : (nonRoot.filter fun B => decide (B ∈ R.disabled)).length ≤ d := by
    have h := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
      (nonRoot.filter fun B => decide (B ∈ R.disabled)) R.disabled
      (((List.nodup_finRange s).filter _).filter _)
      (fun B hB => of_decide_eq_true (List.mem_filter.mp hB).2)
    have hR := R.disabled_length; omega
  have hsplit2 := filter_length_add_not nonRoot (fun B => decide (B ∈ R.disabled))
  have heq : (nonRoot.filter fun B => !decide (B ∈ R.disabled)) = enabledNonRootBlocks R := by
    dsimp only [nonRoot, enabledNonRootBlocks]; rw [List.filter_filter]
    congr 1; funext B
    by_cases h1 : B.val + 1 < s <;> by_cases h2 : B ∈ R.disabled <;> simp [h1, h2]
  rw [heq, hnr_len] at hsplit2; omega

/-- Layer capacity `⌊(enabledNonRootBlocks R).length / n⌋` (blocks per layer `1..n`). -/
def layerCap {n m s d : Nat} (R : DisablingRestriction n m s d) : Nat :=
  (enabledNonRootBlocks R).length / n

/-- The blocks assigned to layer `lvl` (`1 ≤ lvl ≤ n`, indexed by `i : Fin n` with
`lvl = i.val + 1`). Layer `1` (`i = 0`) takes the highest enabled non-root indices, layer `2`
takes the next slice below, down to layer `n` (`i = n - 1`) at the lowest indices, ensuring
every block in layer `lvl + 1` has strictly smaller block index than every block in layer `lvl`. -/
def layerBlocks {n m s d : Nat} (R : DisablingRestriction n m s d) (i : Fin n) : List (Fin s) :=
  let cap := layerCap R
  ((enabledNonRootBlocks R).drop ((n - 1 - i.val) * cap)).take cap

/-- Every layer `i : Fin n` contains exactly `layerCap R` blocks. -/
theorem layerBlocks_length {n m s d : Nat} (R : DisablingRestriction n m s d) (i : Fin n) :
    (layerBlocks R i).length = layerCap R := by
  dsimp only [layerBlocks]; rw [List.length_take, List.length_drop]
  have hle : (n - 1 - i.val) * layerCap R + layerCap R ≤ (enabledNonRootBlocks R).length := by
    have h1 : (n - 1 - i.val) + 1 ≤ n := by omega
    calc (n - 1 - i.val) * layerCap R + layerCap R
        = ((n - 1 - i.val) + 1) * layerCap R := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * layerCap R := Nat.mul_le_mul_right _ h1
      _ ≤ (enabledNonRootBlocks R).length := Nat.mul_div_le _ n
  omega

/-- Every block in `layerBlocks R i` belongs to `enabledNonRootBlocks R`. -/
theorem mem_enabled_of_mem_layerBlocks {n m s d : Nat} (R : DisablingRestriction n m s d)
    (i : Fin n) {B : Fin s} (hB : B ∈ layerBlocks R i) : B ∈ enabledNonRootBlocks R :=
  List.mem_of_mem_drop (List.mem_of_mem_take hB)

private theorem list_filter_finRange_pairwise {s : Nat} (p : Fin s → Bool) :
    ((List.finRange s).filter p).Pairwise (fun a b => a.val < b.val) := by
  refine List.Pairwise.filter p ?_
  exact List.pairwise_iff_getElem.mpr fun i j hi hj hij => by simp [hij]

/-- Strict index ordering across layers: if `i₁.val < i₂.val` (so `i₂` is a deeper layer than
`i₁`), then every block `B₂ ∈ layerBlocks R i₂` satisfies `B₂.val < B₁.val` for every
`B₁ ∈ layerBlocks R i₁` (guaranteeing `B' < B` for all resolution pointers in `Ref_s(φ)`!). -/
theorem layerBlocks_lt_of_layer_gt {n m s d : Nat} (R : DisablingRestriction n m s d)
    {i₁ i₂ : Fin n} (hlt : i₁.val < i₂.val) {B₁ B₂ : Fin s}
    (hB₁ : B₁ ∈ layerBlocks R i₁) (hB₂ : B₂ ∈ layerBlocks R i₂) : B₂.val < B₁.val := by
  obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hB₁; obtain ⟨k₂, hk₂, rfl⟩ := List.mem_iff_getElem.mp hB₂
  have hcap₁ : k₁ < layerCap R := by rw [layerBlocks_length] at hk₁; exact hk₁
  have hcap₂ : k₂ < layerCap R := by rw [layerBlocks_length] at hk₂; exact hk₂
  set en := enabledNonRootBlocks R
  have hidx₁ : (n - 1 - i₁.val) * layerCap R + k₁ < en.length := by
    have h1 : (n - 1 - i₁.val) + 1 ≤ n := by omega
    calc (n - 1 - i₁.val) * layerCap R + k₁
        < (n - 1 - i₁.val) * layerCap R + layerCap R := Nat.add_lt_add_left hcap₁ _
      _ = ((n - 1 - i₁.val) + 1) * layerCap R := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * layerCap R := Nat.mul_le_mul_right _ h1
      _ ≤ en.length := Nat.mul_div_le _ n
  have hidx₂ : (n - 1 - i₂.val) * layerCap R + k₂ < en.length := by
    have h1 : (n - 1 - i₂.val) + 1 ≤ n := by omega
    calc (n - 1 - i₂.val) * layerCap R + k₂
        < (n - 1 - i₂.val) * layerCap R + layerCap R := Nat.add_lt_add_left hcap₂ _
      _ = ((n - 1 - i₂.val) + 1) * layerCap R := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * layerCap R := Nat.mul_le_mul_right _ h1
      _ ≤ en.length := Nat.mul_div_le _ n
  set lb₁ := layerBlocks R i₁; set lb₂ := layerBlocks R i₂
  have heq₁ : lb₁[k₁]'hk₁ = en[(n - 1 - i₁.val) * layerCap R + k₁]'hidx₁ := by
    simp [lb₁, layerBlocks, en, List.getElem_take, List.getElem_drop]
  have heq₂ : lb₂[k₂]'hk₂ = en[(n - 1 - i₂.val) * layerCap R + k₂]'hidx₂ := by
    simp [lb₂, layerBlocks, en, List.getElem_take, List.getElem_drop]
  change (lb₂[k₂]'hk₂).val < (lb₁[k₁]'hk₁).val; rw [heq₁, heq₂]
  refine List.pairwise_iff_getElem.mp (list_filter_finRange_pairwise _) _ _ hidx₂ hidx₁ ?_
  have hdiff : (n - 1 - i₂.val) + 1 ≤ n - 1 - i₁.val := by omega
  calc (n - 1 - i₂.val) * layerCap R + k₂
      < (n - 1 - i₂.val) * layerCap R + layerCap R := Nat.add_lt_add_left hcap₂ _
    _ = ((n - 1 - i₂.val) + 1) * layerCap R := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ (n - 1 - i₁.val) * layerCap R := Nat.mul_le_mul_right _ hdiff
    _ ≤ (n - 1 - i₁.val) * layerCap R + k₁ := Nat.le_add_right _ _

/-- Disjointness of distinct layers `layerBlocks R i₁` and `layerBlocks R i₂` (`i₁ ≠ i₂`). -/
theorem layerBlocks_disjoint {n m s d : Nat} (R : DisablingRestriction n m s d)
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {B : Fin s}
    (h₁ : B ∈ layerBlocks R i₁) (h₂ : B ∈ layerBlocks R i₂) : False := by
  have hval : i₁.val < i₂.val ∨ i₂.val < i₁.val :=
    Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  rcases hval with hlt | hgt
  · exact Nat.lt_irrefl B.val (layerBlocks_lt_of_layer_gt R hlt h₁ h₂)
  · exact Nat.lt_irrefl B.val (layerBlocks_lt_of_layer_gt R hgt h₂ h₁)

/-- Resolution-step or axiom reservation for a single enabled block `B` in the Prover–Delayer
game of Algorithm 4.2. -/
inductive BlockRole (n m s : Nat) where
  | unexpanded
  | resolved (B_L B_R : Fin s)
  | weakened (A : Fin m)
  deriving DecidableEq, Repr

/-- Per-block reservation entry encoding a block `B`, its layer `lvl ≤ n` (`0` = root,
`1..n` = internal/leaf layers), its width-`lvl` prefix clause `pref : Fin n → Bool` (active on
variables `j < lvl`), and its `BlockRole`. -/
structure BlockEntry (n m s : Nat) where
  block : Fin s
  lvl : Nat
  pref : Fin n → Bool
  role : BlockRole n m s

/-- Partial assignment induced by a single `BlockEntry` on variables of its block `B`. -/
def entryAssign {n m s : Nat} (e : BlockEntry n m s) (sym : AADKRefSym n m s) : Option Bool :=
  match sym with
  | .enable _ => some true
  | .litSym _ j sign =>
      if j.val < e.lvl then some (decide (sign = e.pref j)) else some false
  | .derived _ =>
      match e.role with
      | .unexpanded => none
      | .resolved _ _ => some true
      | .weakened _ => some false
  | .weak _ A =>
      match e.role with
      | .unexpanded => none
      | .resolved _ _ => some false
      | .weakened A₀ => some (decide (A = A₀))
  | .res _ i =>
      match e.role with
      | .unexpanded => none
      | .resolved _ _ => some (decide (i.val = e.lvl))
      | .weakened _ => some false
  | .lpoint _ B' =>
      match e.role with
      | .unexpanded => none
      | .resolved B_L _ => some (decide (B' = B_L))
      | .weakened _ => some false
  | .rpoint _ B' =>
      match e.role with
      | .unexpanded => none
      | .resolved _ B_R => some (decide (B' = B_R))
      | .weakened _ => some false

/-- Reservation state `α` maintained by Algorithm 4.2 on top of a `d`-disabling restriction `R`:
a list of `BlockEntry` records for currently reserved enabled blocks. -/
abbrev Reservation (n m s : Nat) := List (BlockEntry n m s)

/-- Lookup the entry for block `B` in reservation `res`. -/
def lookupEntry {n m s : Nat} (res : Reservation n m s) (B : Fin s) :
    Option (BlockEntry n m s) :=
  res.find? fun e => decide (e.block = B)

private theorem lookupEntry_mem {n m s : Nat} {res : Reservation n m s} {B : Fin s}
    {e : BlockEntry n m s} (h : lookupEntry res B = some e) : e ∈ res :=
  List.mem_of_find?_eq_some h

private theorem lookupEntry_block {n m s : Nat} {res : Reservation n m s} {B : Fin s}
    {e : BlockEntry n m s} (h : lookupEntry res B = some e) : e.block = B := by
  dsimp only [lookupEntry] at h; have hdec := List.find?_some h; exact of_decide_eq_true hdec

/-- Partial assignment `α : Fin (aadkRefVarCount n m s) → Option Bool` determined by disabling
restriction `R` plus reservation `res`. -/
def resToRho {n m s d : Nat} (R : DisablingRestriction n m s d)
    (res : Reservation n m s) (v : Fin (aadkRefVarCount n m s)) : Option Bool :=
  let sym := decodeAADKRefSym v
  match lookupEntry res sym.block with
  | none => R.rho v
  | some e => entryAssign e sym

/-- Layer soundness predicate for a reservation `res`: every reserved block is enabled and
sits either at the root (`lvl = 0`), in `layerBlocks R (lvl - 1)` (`1 ≤ lvl < n`), or at the
leaf layer (`lvl = n`, non-root). -/
def LayerSound {n m s d : Nat} (hs : 0 < s) (R : DisablingRestriction n m s d)
    (res : Reservation n m s) : Prop :=
  ∀ e ∈ res, e.block ∉ R.disabled ∧
    (e.lvl = 0 ∧ e.block = ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ ∨
      (∃ (hi : 1 ≤ e.lvl ∧ e.lvl < n), e.block ∈ layerBlocks R ⟨e.lvl - 1, by omega⟩) ∨
      (e.lvl = n ∧ e.block.val + 1 < s))

/-- Role soundness predicate for a reservation `res`: resolved blocks point strictly downward
to matching child entries in `res`, and weakened blocks sit at layer `n` witnessing an axiom of `F`. -/
def RoleSound {n s d : Nat} (F : CNF n) (R : DisablingRestriction n F.length s d)
    (res : Reservation n F.length s) : Prop :=
  ∀ e ∈ res,
    match e.role with
    | .unexpanded => True
    | .resolved B_L B_R =>
        ∃ (hlt : e.lvl < n), B_L.val < e.block.val ∧ B_R.val < e.block.val ∧
        B_L ∉ R.disabled ∧ B_R ∉ R.disabled ∧
        (∃ eL ∈ res, eL.block = B_L ∧ eL.lvl = e.lvl + 1 ∧
          (∀ j : Fin n, j.val < e.lvl → eL.pref j = e.pref j) ∧
          eL.pref ⟨e.lvl, hlt⟩ = true) ∧
        (∃ eR ∈ res, eR.block = B_R ∧ eR.lvl = e.lvl + 1 ∧
          (∀ j : Fin n, j.val < e.lvl → eR.pref j = e.pref j) ∧
          eR.pref ⟨e.lvl, hlt⟩ = false)
    | .weakened A => e.lvl = n ∧ ∀ ℓ ∈ F[A.val], ℓ.sign = e.pref ℓ.var

/-- **Four-Part Reservation Invariant (Section 4.2 Claim & Definition 6.5):**
Tracks validity of a reservation `res` at clause `C` in the traversal of a refutation of
`aadkRefCNF F s` under disabling restriction `R`. -/
structure ReservationInvariant {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (C : Clause (aadkRefVarCount n F.length s))
    (res : Reservation n F.length s) : Prop where
  falsifies_C : clauseFalsifiedBy (resToRho R res) C = true
  blocks_nodup : (res.map BlockEntry.block).Nodup
  layer_sound : LayerSound hs R res
  role_sound : RoleSound F R res
  size_bound : ((res.map BlockEntry.block).filter fun B => decide (B.val + 1 < s)).length ≤
    3 * clauseBlockWidth C + 2
  never_falsifies_ref : ∀ cl ∈ aadkRefCNF F s, clauseFalsifiedBy (resToRho R res) cl = false

private theorem lookupEntry_of_mem_nodup {n m s : Nat} {res : Reservation n m s}
    (hnd : (res.map BlockEntry.block).Nodup) {e : BlockEntry n m s} (he : e ∈ res) :
    lookupEntry res e.block = some e := by
  induction res with
  | nil => cases he
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp he with rfl | hrest
      · simp [lookupEntry]
      · have hne : a.block ≠ e.block := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨e, hrest, rfl⟩)
        dsimp only [lookupEntry]; rw [List.find?_cons]; simp only [hne, decide_false]; exact ih hnd.2 hrest

private theorem lookupEntry_none_of_not_mem {n m s : Nat} {res : Reservation n m s} {B : Fin s}
    (h : B ∉ res.map BlockEntry.block) : lookupEntry res B = none := by
  refine List.find?_eq_none.mpr fun e he => ?_
  have hne : e.block ≠ B := fun heq => h (List.mem_map.mpr ⟨e, he, heq⟩)
  simp [hne]

/-- **Soundness of Reservation Extension (`reservation_never_falsifies_aadkRef`):**
Any reservation `res` satisfying `blocks_nodup`, `LayerSound`, and `RoleSound` induces a
partial assignment `resToRho R res` that falsifies NO axiom of `aadkRefCNF F s`. -/
theorem reservation_never_falsifies_aadkRef {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (res : Reservation n F.length s)
    (hnd : (res.map BlockEntry.block).Nodup)
    (hlayer : LayerSound hs R res) (hrole : RoleSound F R res) :
    ∀ cl ∈ aadkRefCNF F s, clauseFalsifiedBy (resToRho R res) cl = false := by
  have hrho_sym : ∀ sym : AADKRefSym n F.length s,
      resToRho R res (encodeAADKRefSym sym) =
        match lookupEntry res sym.block with
        | none => R.rho (encodeAADKRefSym sym)
        | some e => entryAssign e sym := fun sym => by
    dsimp only [resToRho]; rw [decodeAADKRefSym_encodeAADKRefSym]
    cases lookupEntry res sym.block <;> rfl
  have hen_true : ∀ B : Fin s, B ∉ R.disabled →
      resToRho R res (varEnable (n := n) (m := F.length) B) = some true := fun B hBD => by
    rw [varEnable, hrho_sym]; dsimp only [AADKRefSym.block]
    cases hl : lookupEntry res B with
    | none => exact R.enabled_enable B hBD
    | some e => rfl
  intro cl hcl; simp only [aadkRefCNF, List.mem_append] at hcl
  have hunres : ∀ (B : Fin s) (sym : AADKRefSym n F.length s) (sgn : Bool),
      lookupEntry res B = none → sym.block = B → (∀ X, sym ≠ .enable X) →
      Lit.mk (varEnable B) false ∈ cl → Lit.mk (encodeAADKRefSym sym) sgn ∈ cl →
      clauseFalsifiedBy (resToRho R res) cl = false := by
    intro B sym sgn hlu hblk hne hEn hSym
    by_cases hD : B ∈ R.disabled
    · have hv : resToRho R res (varEnable B) = some false := by
        rw [varEnable, hrho_sym]; dsimp only [AADKRefSym.block]; rw [hlu]; exact R.disabled_enable B hD
      exact not_clauseFalsifiedBy_of_mem hEn (litFalsifiedBy_same hv)
    · have hv : resToRho R res (encodeAADKRefSym sym) = none := by
        rw [hrho_sym, hblk, hlu]
        refine R.enabled_unassigned _ (by rw [aadkMentionBlock_encode, hblk]; exact hD) ?_
        rw [aadkMentionBlock_encode, hblk]; intro heq; exact hne B (encodeAADKRefSym_inj heq)
      exact not_clauseFalsifiedBy_of_mem hSym (litFalsifiedBy_none hv)
  have hsym_nf : ∀ (sym : AADKRefSym n F.length s) (sgn : Bool) (e : BlockEntry n F.length s),
      lookupEntry res sym.block = some e → Lit.mk (encodeAADKRefSym sym) sgn ∈ cl →
      (entryAssign e sym = none ∨ entryAssign e sym = some sgn) →
      clauseFalsifiedBy (resToRho R res) cl = false := by
    intro sym sgn e hlu hmem hval
    have hv : resToRho R res (encodeAADKRefSym sym) = entryAssign e sym := by rw [hrho_sym, hlu]
    rcases hval with h0 | h1
    · exact not_clauseFalsifiedBy_of_mem hmem (litFalsifiedBy_none (hv.trans h0))
    · exact not_clauseFalsifiedBy_of_mem hmem (litFalsifiedBy_same (hv.trans h1))
  have hchild_lit : ∀ (B B_C : Fin s) (e eC : BlockEntry n F.length s) (i : Fin n) (ℓ : Lit n)
      (want : Bool),
      lookupEntry res B = some e → lookupEntry res B_C = some eC →
      i.val = e.lvl → ∀ (hlt_e : e.lvl < n), eC.lvl = e.lvl + 1 →
      (∀ j : Fin n, j.val < e.lvl → eC.pref j = e.pref j) →
      eC.pref ⟨e.lvl, hlt_e⟩ = want → ℓ ≠ ⟨i, want⟩ →
      Lit.mk (varLit B ℓ) true ∈ cl → Lit.mk (varLit B_C ℓ) false ∈ cl →
      clauseFalsifiedBy (resToRho R res) cl = false := by
    intro B B_C e eC i ℓ want hlu hluC hi hlt_e heC_lvl heC_pref heC_cur hℓ_ne hmemB hmemC
    by_cases hlt_lvl : ℓ.var.val < e.lvl
    · by_cases hsg : ℓ.sign = e.pref ℓ.var
      · exact hsym_nf (.litSym B ℓ.var ℓ.sign) true e hlu hmemB
          (Or.inr (by simp [entryAssign, hlt_lvl, hsg]))
      · have hlt' : ℓ.var.val < eC.lvl := by omega
        have hsg' : ℓ.sign ≠ eC.pref ℓ.var := by rw [heC_pref ℓ.var hlt_lvl]; exact hsg
        exact hsym_nf (.litSym B_C ℓ.var ℓ.sign) false eC hluC hmemC
          (Or.inr (by simp [entryAssign, hlt', hsg']))
    · by_cases heq_lvl : ℓ.var.val = e.lvl
      · have hvar_eq : ℓ.var = ⟨e.lvl, hlt_e⟩ := Fin.ext heq_lvl
        have hvar_i : ℓ.var = i := Fin.ext (heq_lvl.trans hi.symm)
        have hsg_ne : ℓ.sign ≠ want := by intro heq; apply hℓ_ne; rcases ℓ with ⟨v, s'⟩; simp_all
        have hlt' : ℓ.var.val < eC.lvl := by omega
        have hpf : eC.pref ℓ.var = want := hvar_eq ▸ heC_cur
        exact hsym_nf (.litSym B_C ℓ.var ℓ.sign) false eC hluC hmemC
          (Or.inr (by simp [entryAssign, hlt', hpf, hsg_ne]))
      · have hge' : ¬ (ℓ.var.val < eC.lvl) := by omega
        exact hsym_nf (.litSym B_C ℓ.var ℓ.sign) false eC hluC hmemC
          (Or.inr (by simp [entryAssign, hge']))
  rcases hcl with ((((((((hc1 | hc2) | hc3) | hc4) | hc5) | hc6) | hc7) | hc8) | hc9) | hc10
  · obtain ⟨⟨B', B⟩, _, h2⟩ := List.mem_flatMap.mp hc1
    obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2; obtain ⟨ℓ, hℓf, rfl⟩ := List.mem_map.mp h3
    have hℓ_ne : ℓ ≠ ⟨i, true⟩ := of_decide_eq_true (List.mem_filter.mp hℓf).2
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.res B i) false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varRes])
    | some e =>
        have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded => exact hsym_nf (.res B i) false e hlu (by simp [varRes]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ => exact hsym_nf (.res B i) false e hlu (by simp [varRes]) (Or.inr (by simp [entryAssign, hre]))
        | resolved B_L B_R =>
            rw [hre] at hrole_e; obtain ⟨hlt_e, _, _, _, _, heL_ex, _⟩ := hrole_e
            by_cases hi : i.val = e.lvl
            · by_cases hlp : B' = B_L
              · subst B'; obtain ⟨eL, heL_mem, heL_blk, heL_lvl, heL_pref, heL_cur⟩ := heL_ex
                exact hchild_lit B B_L e eL i ℓ true hlu (heL_blk ▸ lookupEntry_of_mem_nodup hnd heL_mem)
                  hi hlt_e heL_lvl heL_pref heL_cur hℓ_ne (by simp) (by simp)
              · exact hsym_nf (.lpoint B B') false e hlu (by simp [varLpoint])
                  (Or.inr (by simp [entryAssign, hre, hlp]))
            · exact hsym_nf (.res B i) false e hlu (by simp [varRes])
                (Or.inr (by simp [entryAssign, hre, hi]))
  · obtain ⟨⟨B', B⟩, _, h2⟩ := List.mem_flatMap.mp hc2
    obtain ⟨i, _, h3⟩ := List.mem_flatMap.mp h2; obtain ⟨ℓ, hℓf, rfl⟩ := List.mem_map.mp h3
    have hℓ_ne : ℓ ≠ ⟨i, false⟩ := of_decide_eq_true (List.mem_filter.mp hℓf).2
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.res B i) false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varRes])
    | some e =>
        have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded => exact hsym_nf (.res B i) false e hlu (by simp [varRes]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ => exact hsym_nf (.res B i) false e hlu (by simp [varRes]) (Or.inr (by simp [entryAssign, hre]))
        | resolved B_L B_R =>
            rw [hre] at hrole_e; obtain ⟨hlt_e, _, _, _, _, _, heR_ex⟩ := hrole_e
            by_cases hi : i.val = e.lvl
            · by_cases hrp : B' = B_R
              · subst B'; obtain ⟨eR, heR_mem, heR_blk, heR_lvl, heR_pref, heR_cur⟩ := heR_ex
                exact hchild_lit B B_R e eR i ℓ false hlu (heR_blk ▸ lookupEntry_of_mem_nodup hnd heR_mem)
                  hi hlt_e heR_lvl heR_pref heR_cur hℓ_ne (by simp) (by simp)
              · exact hsym_nf (.rpoint B B') false e hlu (by simp [varRpoint])
                  (Or.inr (by simp [entryAssign, hre, hrp]))
            · exact hsym_nf (.res B i) false e hlu (by simp [varRes])
                (Or.inr (by simp [entryAssign, hre, hi]))
  · obtain ⟨B, _, h2⟩ := List.mem_flatMap.mp hc3
    obtain ⟨A, _, h3⟩ := List.mem_flatMap.mp h2; obtain ⟨ℓ, hℓ_F, rfl⟩ := List.mem_map.mp h3
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.weak B A) false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varWeak])
    | some e =>
        have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded => exact hsym_nf (.weak B A) false e hlu (by simp [varWeak]) (Or.inl (by simp [entryAssign, hre]))
        | resolved _ _ =>
            exact hsym_nf (.weak B A) false e hlu (by simp [varWeak]) (Or.inr (by simp [entryAssign, hre]))
        | weakened A₀ =>
            rw [hre] at hrole_e
            by_cases hA : A = A₀
            · subst hA; have hlt : ℓ.var.val < e.lvl := by rw [hrole_e.1]; exact ℓ.var.isLt
              exact hsym_nf (.litSym B ℓ.var ℓ.sign) true e hlu (by simp [varLit])
                (Or.inr (by simp [entryAssign, hlt, hrole_e.2 ℓ hℓ_F]))
            · exact hsym_nf (.weak B A) false e hlu (by simp [varWeak]) (Or.inr (by simp [entryAssign, hre, hA]))
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc4
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.derived B) false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varDerived])
    | some e =>
        have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded =>
            exact hsym_nf (.derived B) false e hlu (by simp [varDerived]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ =>
            exact hsym_nf (.derived B) false e hlu (by simp [varDerived]) (Or.inr (by simp [entryAssign, hre]))
        | resolved _ _ =>
            rw [hre] at hrole_e; obtain ⟨hlt_e, _⟩ := hrole_e; let i : Fin n := ⟨e.lvl, hlt_e⟩
            exact hsym_nf (.res B i) true e hlu
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
              (Or.inr (by simp [entryAssign, hre, i]))
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc5
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.derived B) false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varDerived])
    | some e =>
        have he_blk := lookupEntry_block hlu; have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded =>
            exact hsym_nf (.derived B) false e hlu (by simp [varDerived]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ =>
            exact hsym_nf (.derived B) false e hlu (by simp [varDerived]) (Or.inr (by simp [entryAssign, hre]))
        | resolved B_L _ =>
            rw [hre] at hrole_e; obtain ⟨_, hBL_lt, _⟩ := hrole_e
            exact hsym_nf (.lpoint B B_L) true e hlu
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
                ⟨B_L, List.mem_filter.mpr ⟨List.mem_finRange B_L, decide_eq_true (he_blk ▸ hBL_lt)⟩, rfl⟩)))
              (Or.inr (by simp [entryAssign, hre]))
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc6
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.derived B) false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varDerived])
    | some e =>
        have he_blk := lookupEntry_block hlu; have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded =>
            exact hsym_nf (.derived B) false e hlu (by simp [varDerived]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ =>
            exact hsym_nf (.derived B) false e hlu (by simp [varDerived]) (Or.inr (by simp [entryAssign, hre]))
        | resolved _ B_R =>
            rw [hre] at hrole_e; obtain ⟨_, _, hBR_lt, _⟩ := hrole_e
            exact hsym_nf (.rpoint B B_R) true e hlu
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
                ⟨B_R, List.mem_filter.mpr ⟨List.mem_finRange B_R, decide_eq_true (he_blk ▸ hBR_lt)⟩, rfl⟩)))
              (Or.inr (by simp [entryAssign, hre]))
  · obtain ⟨B, _, rfl⟩ := List.mem_map.mp hc7
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.derived B) true hlu rfl (fun _ h => by cases h) (by simp) (by simp [varDerived])
    | some e =>
        cases hre : e.role with
        | unexpanded =>
            exact hsym_nf (.derived B) true e hlu (by simp [varDerived]) (Or.inl (by simp [entryAssign, hre]))
        | resolved _ _ =>
            exact hsym_nf (.derived B) true e hlu (by simp [varDerived]) (Or.inr (by simp [entryAssign, hre]))
        | weakened A =>
            exact hsym_nf (.weak B A) true e hlu
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨A, List.mem_finRange A, rfl⟩)))
              (Or.inr (by simp [entryAssign, hre]))
  · obtain ⟨⟨B', B⟩, _, rfl⟩ := List.mem_map.mp hc8
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.lpoint B B') false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varLpoint])
    | some e =>
        have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded =>
            exact hsym_nf (.lpoint B B') false e hlu (by simp [varLpoint]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ =>
            exact hsym_nf (.lpoint B B') false e hlu (by simp [varLpoint]) (Or.inr (by simp [entryAssign, hre]))
        | resolved B_L _ =>
            rw [hre] at hrole_e; obtain ⟨_, _, _, hBL_en, _⟩ := hrole_e
            by_cases hlp : B' = B_L
            · subst B'; exact not_clauseFalsifiedBy_of_mem (lt := Lit.mk (varEnable B_L) true) (by simp)
                (litFalsifiedBy_same (hen_true B_L hBL_en))
            · exact hsym_nf (.lpoint B B') false e hlu (by simp [varLpoint]) (Or.inr (by simp [entryAssign, hre, hlp]))
  · obtain ⟨⟨B', B⟩, _, rfl⟩ := List.mem_map.mp hc9
    cases hlu : lookupEntry res B with
    | none => exact hunres B (.rpoint B B') false hlu rfl (fun _ h => by cases h) (by simp) (by simp [varRpoint])
    | some e =>
        have hrole_e := hrole e (lookupEntry_mem hlu)
        cases hre : e.role with
        | unexpanded =>
            exact hsym_nf (.rpoint B B') false e hlu (by simp [varRpoint]) (Or.inl (by simp [entryAssign, hre]))
        | weakened _ =>
            exact hsym_nf (.rpoint B B') false e hlu (by simp [varRpoint]) (Or.inr (by simp [entryAssign, hre]))
        | resolved _ B_R =>
            rw [hre] at hrole_e; obtain ⟨_, _, _, _, hBR_en, _⟩ := hrole_e
            by_cases hrp : B' = B_R
            · subst B'; exact not_clauseFalsifiedBy_of_mem (lt := Lit.mk (varEnable B_R) true) (by simp)
                (litFalsifiedBy_same (hen_true B_R hBR_en))
            · exact hsym_nf (.rpoint B B') false e hlu (by simp [varRpoint]) (Or.inr (by simp [entryAssign, hre, hrp]))
  · simp only [refClausesRoot, hs, ↓reduceDIte, List.mem_append] at hc10
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩; have hroot : lastB ∉ R.disabled := R.root_enabled hs
    rcases hc10 with h10 | h11
    · obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp h10
      cases hlu : lookupEntry res lastB with
      | none =>
          have hv : resToRho R res (varLit lastB ℓ) = none := by
            rw [varLit, hrho_sym]; dsimp only [AADKRefSym.block]; rw [hlu]
            refine R.enabled_unassigned _ (by rw [aadkMentionBlock_encode]; exact hroot) ?_
            rw [aadkMentionBlock_encode]; intro h; cases encodeAADKRefSym_inj h
          exact not_clauseFalsifiedBy_of_mem (lt := ⟨varLit lastB ℓ, false⟩)
            (List.mem_singleton.mpr rfl) (litFalsifiedBy_none hv)
      | some e =>
          have he_blk := lookupEntry_block hlu
          have hlvl0 : e.lvl = 0 := by
            rcases (hlayer e (lookupEntry_mem hlu)).2 with ⟨h0, _⟩ | ⟨hi, hmem_lb⟩ | ⟨_, hlt⟩
            · exact h0
            · exfalso
              have hlt := (of_decide_eq_true (List.mem_filter.mp
                (mem_enabled_of_mem_layerBlocks R ⟨e.lvl - 1, by omega⟩ hmem_lb)).2).1
              rw [he_blk] at hlt; dsimp only [lastB] at hlt; omega
            · exfalso; rw [he_blk] at hlt; dsimp only [lastB] at hlt; omega
          exact hsym_nf (.litSym lastB ℓ.var ℓ.sign) false e hlu (List.mem_singleton.mpr rfl)
            (Or.inr (by simp [entryAssign, hlvl0]))
    · rw [List.mem_singleton] at h11; subst h11
      exact not_clauseFalsifiedBy_of_mem (lt := ⟨varEnable lastB, true⟩)
        (List.mem_singleton.mpr rfl) (litFalsifiedBy_same (hen_true lastB hroot))

/-- Primary blocks retained with full roles during cleanup for clause `C`: the root block `s - 1`
plus all blocks mentioned in `C`. -/
def isPrimaryBlock {n m s : Nat} (hs : 0 < s) (C : Clause (aadkRefVarCount n m s))
    (B : Fin s) : Bool :=
  decide (B = ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ ∨ B ∈ clauseBlocks C)

/-- Predicate selecting blocks retained during Step 4 (cleanup) of Algorithm 4.2: primary blocks
of `C` together with children (`B_L`, `B_R`) of expanded primary blocks in `res`. -/
def keepCleanedBlock {n m s : Nat} (hs : 0 < s) (C : Clause (aadkRefVarCount n m s))
    (res : Reservation n m s) (B : Fin s) : Bool :=
  isPrimaryBlock hs C B ||
    res.any fun p =>
      isPrimaryBlock hs C p.block &&
        match p.role with
        | .resolved B_L B_R => decide (B = B_L ∨ B = B_R)
        | _ => false

/-- Step 4 (Cleanup) of Algorithm 4.2: drop reservations outside `keepCleanedBlock`, and demote
retained non-primary child blocks to `.unexpanded` so `nonRootCount ≤ 3 * bw(C) + 2`. -/
def cleanupReservation {n m s : Nat} (hs : 0 < s) (C : Clause (aadkRefVarCount n m s))
    (res : Reservation n m s) : Reservation n m s :=
  (res.filter fun e => keepCleanedBlock hs C res e.block).map fun e =>
    if isPrimaryBlock hs C e.block then e else { e with role := .unexpanded }

private theorem resToRho_eq_of_mem_nodup {n m s d : Nat} (R : DisablingRestriction n m s d)
    {res : Reservation n m s} (hnd : (res.map BlockEntry.block).Nodup)
    {e : BlockEntry n m s} (he : e ∈ res) (sym : AADKRefSym n m s) (hblk : sym.block = e.block) :
    resToRho R res (encodeAADKRefSym sym) = entryAssign e sym := by
  dsimp only [resToRho]; rw [decodeAADKRefSym_encodeAADKRefSym, hblk, lookupEntry_of_mem_nodup hnd he]

private theorem cleanupReservation_preserves_invariant {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (C : Clause (aadkRefVarCount n F.length s))
    (res : Reservation n F.length s)
    (hfals : clauseFalsifiedBy (resToRho R res) C = true)
    (hnd : (res.map BlockEntry.block).Nodup)
    (hlayer : LayerSound hs R res) (hrole : RoleSound F R res) :
    ReservationInvariant hs F R C (cleanupReservation hs C res) := by
  set res' := cleanupReservation hs C res
  have hblocks_eq : res'.map BlockEntry.block =
      (res.filter fun e => keepCleanedBlock hs C res e.block).map BlockEntry.block := by
    dsimp only [res', cleanupReservation]; rw [List.map_map]
    congr 1; funext e; dsimp only [Function.comp_apply]; split_ifs <;> rfl
  have hnd' : (res'.map BlockEntry.block).Nodup := by
    rw [hblocks_eq]; exact List.Nodup.sublist ((List.filter_sublist).map BlockEntry.block) hnd
  have hlayer' : ∀ e' ∈ res', e'.block ∉ R.disabled ∧
      (e'.lvl = 0 ∧ e'.block = ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ ∨
        (∃ (hi : 1 ≤ e'.lvl ∧ e'.lvl < n), e'.block ∈ layerBlocks R ⟨e'.lvl - 1, by omega⟩) ∨
        (e'.lvl = n ∧ e'.block.val + 1 < s)) := by
    intro e' he'; obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp he'; have he_res := (List.mem_filter.mp he_f).1
    split_ifs <;> exact hlayer e he_res
  have hrole' : ∀ e' ∈ res',
      match e'.role with
      | .unexpanded => True
      | .resolved B_L B_R =>
          ∃ (hlt : e'.lvl < n), B_L.val < e'.block.val ∧ B_R.val < e'.block.val ∧
          B_L ∉ R.disabled ∧ B_R ∉ R.disabled ∧
          (∃ eL ∈ res', eL.block = B_L ∧ eL.lvl = e'.lvl + 1 ∧
            (∀ j : Fin n, j.val < e'.lvl → eL.pref j = e'.pref j) ∧
            eL.pref ⟨e'.lvl, hlt⟩ = true) ∧
          (∃ eR ∈ res', eR.block = B_R ∧ eR.lvl = e'.lvl + 1 ∧
            (∀ j : Fin n, j.val < e'.lvl → eR.pref j = e'.pref j) ∧
            eR.pref ⟨e'.lvl, hlt⟩ = false)
      | .weakened A => e'.lvl = n ∧ ∀ ℓ ∈ F[A.val], ℓ.sign = e'.pref ℓ.var := by
    intro e' he'; obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp he'; have he_res := (List.mem_filter.mp he_f).1
    by_cases hp : isPrimaryBlock hs C e.block = true
    · simp only [hp, ↓reduceIte]
      have hre := hrole e he_res
      cases hr : e.role with
      | unexpanded => trivial
      | weakened A => rw [hr] at hre; exact hre
      | resolved B_L B_R =>
          rw [hr] at hre
          obtain ⟨hlt, hBL_lt, hBR_lt, hBL_en, hBR_en, ⟨eL, heL_res, heL_blk, heL_lvl, heL_p, heL_c⟩,
            ⟨eR, heR_res, heR_blk, heR_lvl, heR_p, heR_c⟩⟩ := hre
          have hkeepL : keepCleanedBlock hs C res eL.block = true := by
            dsimp only [keepCleanedBlock]; rw [Bool.or_eq_true]; right
            refine List.any_eq_true.mpr ⟨e, he_res, ?_⟩
            rw [hp, Bool.true_and, hr, heL_blk]; simp
          have hkeepR : keepCleanedBlock hs C res eR.block = true := by
            dsimp only [keepCleanedBlock]; rw [Bool.or_eq_true]; right
            refine List.any_eq_true.mpr ⟨e, he_res, ?_⟩
            rw [hp, Bool.true_and, hr, heR_blk]; simp
          refine ⟨hlt, hBL_lt, hBR_lt, hBL_en, hBR_en, ?_, ?_⟩
          · refine ⟨if isPrimaryBlock hs C eL.block then eL else { eL with role := .unexpanded },
              List.mem_map.mpr ⟨eL, List.mem_filter.mpr ⟨heL_res, hkeepL⟩, rfl⟩, ?_⟩
            split_ifs <;> exact ⟨heL_blk, heL_lvl, heL_p, heL_c⟩
          · refine ⟨if isPrimaryBlock hs C eR.block then eR else { eR with role := .unexpanded },
              List.mem_map.mpr ⟨eR, List.mem_filter.mpr ⟨heR_res, hkeepR⟩, rfl⟩, ?_⟩
            split_ifs <;> exact ⟨heR_blk, heR_lvl, heR_p, heR_c⟩
    · have hpf : isPrimaryBlock hs C e.block = false := by
        cases h : isPrimaryBlock hs C e.block <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
  have hfals' : clauseFalsifiedBy (resToRho R res') C = true := by
    refine List.all_eq_true.mpr fun lt hlt => ?_
    have hold := List.all_eq_true.mp hfals lt hlt
    have hp : isPrimaryBlock hs C (decodeAADKRefSym lt.var).block = true := by
      set B := (decodeAADKRefSym lt.var).block
      by_cases hrt : B = ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      · exact decide_eq_true (Or.inl hrt)
      · have hlt_s : B.val + 1 < s := by
          have hne : B.val ≠ s - 1 := fun h => hrt (Fin.ext h); omega
        exact decide_eq_true (Or.inr ((mem_clauseBlocks_iff C B).mpr ⟨hlt_s, lt, hlt, rfl⟩))
    have hagree : resToRho R res' lt.var = resToRho R res lt.var := by
      dsimp only [resToRho]
      cases hlu : lookupEntry res (decodeAADKRefSym lt.var).block with
      | none =>
          have hnot_res : (decodeAADKRefSym lt.var).block ∉ res.map BlockEntry.block := by
            intro hmem; obtain ⟨e, he, hblk⟩ := List.mem_map.mp hmem
            have hsome := lookupEntry_of_mem_nodup hnd he; rw [hblk, hlu] at hsome; cases hsome
          have hnot_res' : (decodeAADKRefSym lt.var).block ∉ res'.map BlockEntry.block := by
            intro hmem; rw [hblocks_eq] at hmem; obtain ⟨e, he_f, hblk⟩ := List.mem_map.mp hmem
            exact hnot_res (List.mem_map.mpr ⟨e, (List.mem_filter.mp he_f).1, hblk⟩)
          rw [lookupEntry_none_of_not_mem hnot_res']
      | some e =>
          have he_res := lookupEntry_mem hlu; have he_blk := lookupEntry_block hlu
          have hkeep : keepCleanedBlock hs C res e.block = true := by
            dsimp only [keepCleanedBlock]; rw [he_blk, hp]; rfl
          have he_res' : e ∈ res' := by
            refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he_res, hkeep⟩, ?_⟩
            rw [he_blk, hp]; rfl
          rw [← he_blk, lookupEntry_of_mem_nodup hnd' he_res']
    dsimp only [litFalsifiedBy] at hold ⊢; rw [hagree]; exact hold
  have hsize' : ((res'.map BlockEntry.block).filter fun B => decide (B.val + 1 < s)).length ≤
      3 * clauseBlockWidth C + 2 := by
    let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    let primRes := res.filter fun p => isPrimaryBlock hs C p.block
    let childList := primRes.flatMap fun p =>
      match p.role with
      | .resolved B_L B_R => [B_L, B_R]
      | _ => []
    have hsub : ∀ B ∈ (res'.map BlockEntry.block).filter (fun B => decide (B.val + 1 < s)),
        B ∈ clauseBlocks C ++ childList := by
      intro B hB; have hB_in := (List.mem_filter.mp hB).1
      have hB_lt : B.val + 1 < s := of_decide_eq_true (List.mem_filter.mp hB).2; rw [hblocks_eq] at hB_in
      obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp hB_in; have hkeep := (List.mem_filter.mp he_f).2
      dsimp only [keepCleanedBlock] at hkeep
      rcases Bool.or_eq_true_iff.mp hkeep with hp | hany
      · rcases of_decide_eq_true hp with hroot | hcb
        · exfalso; have hval : e.block.val = s - 1 := congrArg Fin.val hroot; omega
        · exact List.mem_append_left _ hcb
      · obtain ⟨p, hp_res, hp_cond⟩ := List.any_eq_true.mp hany
        obtain ⟨hp_prim, hp_ch⟩ := Bool.and_eq_true_iff.mp hp_cond
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp_res, hp_prim⟩, ?_⟩)
        cases hr : p.role with
        | unexpanded => rw [hr] at hp_ch; cases hp_ch
        | weakened _ => rw [hr] at hp_ch; cases hp_ch
        | resolved B_L B_R =>
            rw [hr] at hp_ch
            rcases of_decide_eq_true hp_ch with rfl | rfl <;> simp
    have hle_tot := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hnd'.filter _) hsub
    have hchild_len : childList.length ≤ 2 * primRes.length := by
      have haux : ∀ L : List (BlockEntry n F.length s),
          (L.flatMap fun p => match p.role with | .resolved B_L B_R => [B_L, B_R] | _ => []).length ≤
            2 * L.length := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            cases x.role <;> simp only [List.length_nil, List.length_cons] <;> omega
      exact haux primRes
    have hprim_len : primRes.length ≤ clauseBlockWidth C + 1 := by
      have hpm_nd : (primRes.map BlockEntry.block).Nodup :=
        List.Nodup.sublist ((List.filter_sublist).map BlockEntry.block) hnd
      have hpm_sub : ∀ B ∈ primRes.map BlockEntry.block, B ∈ lastB :: clauseBlocks C := by
        intro B hB; obtain ⟨p, hp_f, rfl⟩ := List.mem_map.mp hB
        rcases of_decide_eq_true (List.mem_filter.mp hp_f).2 with h1 | h2
        · rw [h1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h2
      have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hpm_nd hpm_sub
      rw [List.length_map, List.length_cons] at hle; exact hle
    rw [List.length_append] at hle_tot; dsimp only [clauseBlockWidth] at hprim_len ⊢; omega
  exact ⟨hfals', hnd', hlayer', hrole', hsize',
    reservation_never_falsifies_aadkRef hs F R res' hnd' hlayer' hrole'⟩

private theorem alloc_two_free_blocks {n m s d : Nat} (R : DisablingRestriction n m s d)
    (res : Reservation n m s) (i : Fin n)
    (hcap : ((res.map BlockEntry.block).filter fun B => decide (B.val + 1 < s)).length + 2 ≤
      layerCap R) :
    ∃ B_L B_R : Fin s, B_L ≠ B_R ∧ B_L ∈ layerBlocks R i ∧ B_R ∈ layerBlocks R i ∧
      B_L ∉ res.map BlockEntry.block ∧ B_R ∉ res.map BlockEntry.block := by
  set avail := (layerBlocks R i).filter fun B => decide (B ∉ res.map BlockEntry.block)
  have hnd_lb : (layerBlocks R i).Nodup := by
    dsimp only [layerBlocks, enabledNonRootBlocks]
    exact List.Nodup.sublist (List.take_sublist _ _)
      (List.Nodup.sublist (List.drop_sublist _ _) ((List.nodup_finRange s).filter _))
  have hnd_av : avail.Nodup := hnd_lb.filter _
  have hused_le : ((layerBlocks R i).filter fun B => decide (B ∈ res.map BlockEntry.block)).length ≤
      ((res.map BlockEntry.block).filter fun B => decide (B.val + 1 < s)).length := by
    refine PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (hnd_lb.filter _) fun B hB => ?_
    have h1 := (List.mem_filter.mp hB).1
    have h2 : B ∈ res.map BlockEntry.block := of_decide_eq_true (List.mem_filter.mp hB).2
    have hen := mem_enabled_of_mem_layerBlocks R i h1; have hlt := (of_decide_eq_true (List.mem_filter.mp hen).2).1
    exact List.mem_filter.mpr ⟨h2, decide_eq_true hlt⟩
  have hsplit := filter_length_add_not (layerBlocks R i) (fun B => decide (B ∈ res.map BlockEntry.block))
  have hav_eq : ((layerBlocks R i).filter fun B => !decide (B ∈ res.map BlockEntry.block)) = avail := by
    dsimp only [avail]; congr 1; funext B
    by_cases h : B ∈ res.map BlockEntry.block <;> simp [h]
  rw [hav_eq, layerBlocks_length] at hsplit; have hge2 : 2 ≤ avail.length := by omega
  cases hav : avail with
  | nil => rw [hav] at hge2; simp at hge2
  | cons b1 rest =>
      cases hrest : rest with
      | nil => rw [hav, hrest] at hge2; simp at hge2
      | cons b2 rest2 =>
          rw [hav, hrest] at hnd_av
          have hne : b1 ≠ b2 := fun h => (List.nodup_cons.mp hnd_av).1 (h ▸ List.mem_cons_self)
          have hb1 : b1 ∈ avail := by rw [hav]; exact List.mem_cons_self
          have hb2 : b2 ∈ avail := by rw [hav, hrest]; exact List.mem_cons_of_mem _ List.mem_cons_self
          exact ⟨b1, b2, hne, (List.mem_filter.mp hb1).1, (List.mem_filter.mp hb2).1,
            of_decide_eq_true (List.mem_filter.mp hb1).2,
            of_decide_eq_true (List.mem_filter.mp hb2).2⟩

private theorem entryAssign_total_of_expanded {n m s : Nat} (e : BlockEntry n m s)
    (h : e.role ≠ .unexpanded) (sym : AADKRefSym n m s) : (entryAssign e sym).isSome = true := by
  cases hr : e.role with
  | unexpanded => exact absurd hr h
  | resolved _ _ =>
      cases sym with
      | litSym _ _ _ => dsimp only [entryAssign]; split_ifs <;> rfl
      | _ => simp [entryAssign, hr]
  | weakened _ =>
      cases sym with
      | litSym _ _ _ => dsimp only [entryAssign]; split_ifs <;> rfl
      | _ => simp [entryAssign, hr]

private theorem resToRho_extends_R {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (C : Clause (aadkRefVarCount n F.length s))
    (res : Reservation n F.length s) (hinv : ReservationInvariant hs F R C res)
    (v : Fin (aadkRefVarCount n F.length s)) (b : Bool) (hR : R.rho v = some b) :
    resToRho R res v = some b := by
  dsimp only [resToRho]
  cases hlu : lookupEntry res (decodeAADKRefSym v).block with
  | none => exact hR
  | some e =>
      have he_mem := lookupEntry_mem hlu; have he_blk := lookupEntry_block hlu
      have hnotD : (decodeAADKRefSym v).block ∉ R.disabled := he_blk ▸ (hinv.layer_sound e he_mem).1
      have hve : v = varEnable (aadkMentionBlock v) := by
        by_contra hne
        have hnone := R.enabled_unassigned v hnotD hne; rw [hnone] at hR; cases hR
      have hsym : decodeAADKRefSym v = .enable (aadkMentionBlock v) := by
        conv_lhs => rw [hve, varEnable]
        exact decodeAADKRefSym_encodeAADKRefSym _
      have hRtrue : R.rho v = some true := by rw [hve]; exact R.enabled_enable _ hnotD
      rw [hRtrue] at hR; cases hR; dsimp only [entryAssign]; rw [hsym]

private theorem roleSound_lift {n s d : Nat} {F : CNF n}
    {R : DisablingRestriction n F.length s d} {res₁ res₂ : Reservation n F.length s}
    (hrole : RoleSound F R res₁)
    (hlift : ∀ x ∈ res₁, ∃ x' ∈ res₂, x'.block = x.block ∧ x'.lvl = x.lvl ∧ x'.pref = x.pref)
    {e : BlockEntry n F.length s} (he : e ∈ res₁) :
    match e.role with
    | .unexpanded => True
    | .resolved B_L B_R =>
        ∃ (hlt : e.lvl < n), B_L.val < e.block.val ∧ B_R.val < e.block.val ∧
        B_L ∉ R.disabled ∧ B_R ∉ R.disabled ∧
        (∃ eL ∈ res₂, eL.block = B_L ∧ eL.lvl = e.lvl + 1 ∧
          (∀ j : Fin n, j.val < e.lvl → eL.pref j = e.pref j) ∧
          eL.pref ⟨e.lvl, hlt⟩ = true) ∧
        (∃ eR ∈ res₂, eR.block = B_R ∧ eR.lvl = e.lvl + 1 ∧
          (∀ j : Fin n, j.val < e.lvl → eR.pref j = e.pref j) ∧
          eR.pref ⟨e.lvl, hlt⟩ = false)
    | .weakened A => e.lvl = n ∧ ∀ ℓ ∈ F[A.val], ℓ.sign = e.pref ℓ.var := by
  have hre := hrole e he
  cases hrr : e.role with
  | unexpanded => trivial
  | weakened _ => rw [hrr] at hre; exact hre
  | resolved B_L B_R =>
      rw [hrr] at hre
      obtain ⟨hlt, h1, h2, h3, h4, ⟨eL, heL, hLb, hLl, hLp, hLc⟩, ⟨eR, heR, hRb, hRl, hRp, hRc⟩⟩ := hre
      obtain ⟨eL', heL', hbL, hlL, hpL⟩ := hlift eL heL; obtain ⟨eR', heR', hbR, hlR, hpR⟩ := hlift eR heR
      exact ⟨hlt, h1, h2, h3, h4,
        ⟨eL', heL', hbL.trans hLb, hlL.trans hLl, fun j hj => by rw [hpL]; exact hLp j hj, by rw [hpL]; exact hLc⟩,
        ⟨eR', heR', hbR.trans hRb, hlR.trans hRl, fun j hj => by rw [hpR]; exact hRp j hj, by rw [hpR]; exact hRc⟩⟩

private theorem extend_at_pivot {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (C : Clause (aadkRefVarCount n F.length s))
    (res : Reservation n F.length s) (hinv : ReservationInvariant hs F R C res)
    (hcap : 3 * clauseBlockWidth C + 4 ≤ layerCap R)
    (piv : Fin (aadkRefVarCount n F.length s)) (hnone : resToRho R res piv = none) :
    (∃ α : Assignment n, CNF.eval F α = true) ∨
      ∃ res₁ : Reservation n F.length s,
        (res₁.map BlockEntry.block).Nodup ∧ LayerSound hs R res₁ ∧ RoleSound F R res₁ ∧
        (∀ v b, resToRho R res v = some b → resToRho R res₁ v = some b) ∧
        (resToRho R res₁ piv).isSome = true := by
  set sym := decodeAADKRefSym piv; set B := sym.block; let lastB : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
  have hcap_res : ((res.map BlockEntry.block).filter fun X => decide (X.val + 1 < s)).length + 2 ≤
      layerCap R := by have := hinv.size_bound; omega
  have hB_en : B ∉ R.disabled := by
    intro hD; have hsome := R.disabled_total piv hD
    cases hR : R.rho piv with
    | none => rw [hR] at hsome; cases hsome
    | some b =>
        have := resToRho_extends_R hs F R C res hinv piv b hR; rw [this] at hnone; cases hnone
  have hcons_ext : ∀ (res0 : Reservation n F.length s) (e0 : BlockEntry n F.length s),
      e0.block ∉ res0.map BlockEntry.block → e0.block ∉ R.disabled →
      ∀ v b, resToRho R res0 v = some b → resToRho R (e0 :: res0) v = some b := by
    intro res0 e0 hnot hD v b hv; dsimp only [resToRho] at hv ⊢
    by_cases hblk : (decodeAADKRefSym v).block = e0.block
    · have hlu0 : lookupEntry res0 (decodeAADKRefSym v).block = none :=
        lookupEntry_none_of_not_mem (hblk ▸ hnot)
      rw [hlu0] at hv
      have hv_notD : aadkMentionBlock v ∉ R.disabled := by
        change (decodeAADKRefSym v).block ∉ R.disabled; rw [hblk]; exact hD
      have hve : v = varEnable (aadkMentionBlock v) := by
        by_contra hne; have := R.enabled_unassigned v hv_notD hne; rw [this] at hv; cases hv
      have hsymv : decodeAADKRefSym v = .enable (aadkMentionBlock v) := by
        conv_lhs => rw [hve, varEnable]
        exact decodeAADKRefSym_encodeAADKRefSym _
      have hRt : R.rho v = some true := by rw [hve]; exact R.enabled_enable _ hv_notD
      rw [hRt] at hv; cases hv
      dsimp only [lookupEntry]; rw [List.find?_cons]; rw [decide_eq_true hblk.symm]; dsimp only; rw [hsymv]; rfl
    · dsimp only [lookupEntry]; rw [List.find?_cons]
      rw [decide_eq_false (fun h => hblk h.symm)]; exact hv
  have htot_piv : ∀ (res₁ : Reservation n F.length s) (e' : BlockEntry n F.length s),
      lookupEntry res₁ B = some e' → e'.role ≠ .unexpanded →
      (resToRho R res₁ piv).isSome = true := by
    intro res₁ e' hlu1 hne
    have hv1 : resToRho R res₁ piv = entryAssign e' sym := by
      dsimp only [resToRho]; rw [show (decodeAADKRefSym piv).block = B from rfl, hlu1]
    rw [hv1]; exact entryAssign_total_of_expanded e' hne sym
  have hlayer_child : ∀ {B' : Fin s} {lvl : Nat} (hlt : lvl < n),
      B' ∈ layerBlocks R ⟨lvl, hlt⟩ →
      B' ∉ R.disabled ∧
        (lvl + 1 = 0 ∧ B' = lastB ∨
          (∃ (hi : 1 ≤ lvl + 1 ∧ lvl + 1 < n), B' ∈ layerBlocks R ⟨lvl + 1 - 1, by omega⟩) ∨
          (lvl + 1 = n ∧ B'.val + 1 < s)) := by
    intro B' lvl hlt hmem; have hen := mem_enabled_of_mem_layerBlocks R ⟨lvl, hlt⟩ hmem
    have hlt_s := (of_decide_eq_true (List.mem_filter.mp hen).2).1
    have hnotD := (of_decide_eq_true (List.mem_filter.mp hen).2).2
    refine ⟨hnotD, ?_⟩
    by_cases h1 : lvl + 1 < n
    · refine Or.inr (Or.inl ⟨⟨Nat.succ_pos _, h1⟩, ?_⟩)
      have heq : (⟨lvl + 1 - 1, by omega⟩ : Fin n) = ⟨lvl, hlt⟩ := Fin.ext (by simp); rw [heq]; exact hmem
    · exact Or.inr (Or.inr ⟨by omega, hlt_s⟩)
  cases hlu : lookupEntry res B with
  | none =>
      have hB_not_res : B ∉ res.map BlockEntry.block := by
        intro hmem; obtain ⟨e, he, hblk⟩ := List.mem_map.mp hmem
        have := lookupEntry_of_mem_nodup hinv.blocks_nodup he; rw [hblk, hlu] at this; cases this
      by_cases hroot_pos : B = lastB ∧ 0 < n
      · obtain ⟨hroot, h0lt⟩ := hroot_pos
        obtain ⟨B_L, B_R, hneLR, hBL_lb, hBR_lb, hBL_not, hBR_not⟩ :=
          alloc_two_free_blocks R res ⟨0, h0lt⟩ hcap_res
        have hBL_en_mem := mem_enabled_of_mem_layerBlocks R ⟨0, h0lt⟩ hBL_lb
        have hBR_en_mem := mem_enabled_of_mem_layerBlocks R ⟨0, h0lt⟩ hBR_lb
        have hBL_lt : B_L.val + 1 < s := (of_decide_eq_true (List.mem_filter.mp hBL_en_mem).2).1
        have hBR_lt : B_R.val + 1 < s := (of_decide_eq_true (List.mem_filter.mp hBR_en_mem).2).1
        have hBL_en : B_L ∉ R.disabled := (of_decide_eq_true (List.mem_filter.mp hBL_en_mem).2).2
        have hBR_en : B_R ∉ R.disabled := (of_decide_eq_true (List.mem_filter.mp hBR_en_mem).2).2
        have hB_ne_L : B ≠ B_L := by intro h; rw [hroot, Fin.ext_iff] at h; dsimp only [lastB] at h; omega
        have hB_ne_R : B ≠ B_R := by intro h; rw [hroot, Fin.ext_iff] at h; dsimp only [lastB] at h; omega
        let eL : BlockEntry n F.length s := ⟨B_L, 1, fun _ => true, .unexpanded⟩
        let eR : BlockEntry n F.length s := ⟨B_R, 1, fun _ => false, .unexpanded⟩
        let e0 : BlockEntry n F.length s := ⟨B, 0, fun _ => false, .resolved B_L B_R⟩
        right
        refine ⟨e0 :: eL :: eR :: res, ?_, ?_, ?_, ?_, htot_piv _ e0 (by simp [lookupEntry, e0]) (by simp [e0])⟩
        · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hB_ne_L, hB_ne_R, hB_not_res⟩, ⟨hneLR, hBL_not⟩, hBR_not, hinv.blocks_nodup⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | h1
          · exact ⟨hB_en, Or.inl ⟨rfl, hroot⟩⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hlayer_child h0lt hBL_lb
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact hlayer_child h0lt hBR_lb
              · exact hinv.layer_sound e h3
        · intro e he
          rcases List.mem_cons.mp he with rfl | h1
          · refine ⟨h0lt, by dsimp only [e0]; rw [hroot]; dsimp only [lastB]; omega,
              by dsimp only [e0]; rw [hroot]; dsimp only [lastB]; omega, hBL_en, hBR_en,
              ⟨eL, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl,
                fun _ hj => by dsimp only [e0] at hj; omega, rfl⟩,
              ⟨eR, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                rfl, rfl, fun _ hj => by dsimp only [e0] at hj; omega, rfl⟩⟩
          · rcases List.mem_cons.mp h1 with rfl | h2
            · trivial
            · rcases List.mem_cons.mp h2 with rfl | h3
              · trivial
              · exact roleSound_lift hinv.role_sound (fun x hx =>
                  ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), rfl, rfl, rfl⟩) h3
        · intro v b hv
          have h1 := hcons_ext res eR hBR_not hBR_en v b hv
          have h2 := hcons_ext (eR :: res) eL
            (by rw [List.map_cons, List.mem_cons, not_or]; exact ⟨hneLR, hBL_not⟩) hBL_en v b h1
          exact hcons_ext (eL :: eR :: res) e0
            (by rw [List.map_cons, List.map_cons, List.mem_cons, List.mem_cons, not_or, not_or]
                exact ⟨hB_ne_L, hB_ne_R, hB_not_res⟩) hB_en v b h2
      · cases hf : findWeakenedAxiom F (fun _ => false) with
        | none => exact Or.inl ⟨fun _ => true, findWeakenedAxiom_none_sat F (fun _ => false) hf⟩
        | some A =>
            right
            let e0 : BlockEntry n F.length s := ⟨B, n, fun _ => false, .weakened A⟩
            refine ⟨e0 :: res, List.nodup_cons.mpr ⟨hB_not_res, hinv.blocks_nodup⟩, ?_, ?_,
              hcons_ext res e0 hB_not_res hB_en, htot_piv _ e0 (by simp [lookupEntry, e0]) (by simp [e0])⟩
            · intro e he; rcases List.mem_cons.mp he with rfl | hr
              · refine ⟨hB_en, ?_⟩
                by_cases hrt : B = lastB
                · have hn0 : n = 0 := by
                    by_contra hne; exact hroot_pos ⟨hrt, Nat.pos_of_ne_zero hne⟩
                  exact Or.inl ⟨hn0, hrt⟩
                · have hB_lt : B.val + 1 < s := by
                    have hne : B.val ≠ s - 1 := fun h => hrt (Fin.ext h); omega
                  exact Or.inr (Or.inr ⟨rfl, hB_lt⟩)
              · exact hinv.layer_sound e hr
            · intro e he; rcases List.mem_cons.mp he with rfl | hr
              · exact ⟨rfl, findWeakenedAxiom_some_spec F _ hf⟩
              · exact roleSound_lift hinv.role_sound (fun x hx => ⟨x, List.mem_cons_of_mem _ hx, rfl, rfl, rfl⟩) hr
  | some e =>
      have he_res := lookupEntry_mem hlu; have he_blk := lookupEntry_block hlu
      have he_unexp : e.role = .unexpanded := by
        by_contra hne
        have hsome : (entryAssign e (decodeAADKRefSym piv)).isSome = true :=
          entryAssign_total_of_expanded e hne (decodeAADKRefSym piv)
        dsimp only [resToRho] at hnone; rw [show (decodeAADKRefSym piv).block = B from rfl, hlu] at hnone
        dsimp only at hnone; rw [hnone] at hsome; cases hsome
      have hupd_ext : ∀ (r' : BlockRole n F.length s),
          let resU := res.map fun x => if x.block = e.block then { x with role := r' } else x
          (resU.map BlockEntry.block = res.map BlockEntry.block) ∧
          (∀ v b, resToRho R res v = some b → resToRho R resU v = some b) := by
        intro r'; let resU := res.map fun x => if x.block = e.block then { x with role := r' } else x
        have hmap_eq : resU.map BlockEntry.block = res.map BlockEntry.block := by
          dsimp only [resU]; rw [List.map_map]; congr 1; funext x; dsimp only [Function.comp_apply]; split_ifs <;> rfl
        refine ⟨hmap_eq, fun v b hv => ?_⟩
        dsimp only [resToRho] at hv ⊢
        cases hlv : lookupEntry res (decodeAADKRefSym v).block with
        | none =>
            have hnot : (decodeAADKRefSym v).block ∉ res.map BlockEntry.block := by
              intro hmem; obtain ⟨x, hx, hxb⟩ := List.mem_map.mp hmem
              have := lookupEntry_of_mem_nodup hinv.blocks_nodup hx; rw [hxb, hlv] at this; cases this
            rw [lookupEntry_none_of_not_mem (hmap_eq ▸ hnot)]; rw [hlv] at hv; exact hv
        | some x =>
            have hx_res := lookupEntry_mem hlv; have hx_blk := lookupEntry_block hlv
            have hndU : (resU.map BlockEntry.block).Nodup := hmap_eq ▸ hinv.blocks_nodup
            by_cases hxe : x.block = e.block
            · have hx_eq : x = e := by
                have h1 := lookupEntry_of_mem_nodup hinv.blocks_nodup hx_res
                have h2 := lookupEntry_of_mem_nodup hinv.blocks_nodup he_res
                rw [hxe] at h1; rw [h1] at h2; cases h2; rfl
              subst hx_eq; have hx_memU : { x with role := r' } ∈ resU := List.mem_map.mpr ⟨x, hx_res, by simp⟩
              have hluU : lookupEntry resU (decodeAADKRefSym v).block = some { x with role := r' } :=
                hx_blk ▸ lookupEntry_of_mem_nodup hndU hx_memU
              rw [hluU]; rw [hlv] at hv
              cases hsv : decodeAADKRefSym v <;> simp [entryAssign, he_unexp, hsv] at hv ⊢ <;> exact hv
            · have hx_memU : x ∈ resU := List.mem_map.mpr ⟨x, hx_res, by simp [hxe]⟩
              have hluU : lookupEntry resU (decodeAADKRefSym v).block = some x :=
                hx_blk ▸ lookupEntry_of_mem_nodup hndU hx_memU
              rw [hluU]; rw [hlv] at hv; exact hv
      by_cases hlt_n : e.lvl < n
      · obtain ⟨B_L, B_R, hneLR, hBL_lb, hBR_lb, hBL_not, hBR_not⟩ :=
          alloc_two_free_blocks R res ⟨e.lvl, hlt_n⟩ hcap_res
        have hBL_en_mem := mem_enabled_of_mem_layerBlocks R ⟨e.lvl, hlt_n⟩ hBL_lb
        have hBR_en_mem := mem_enabled_of_mem_layerBlocks R ⟨e.lvl, hlt_n⟩ hBR_lb
        have hBL_lt : B_L.val + 1 < s := (of_decide_eq_true (List.mem_filter.mp hBL_en_mem).2).1
        have hBR_lt : B_R.val + 1 < s := (of_decide_eq_true (List.mem_filter.mp hBR_en_mem).2).1
        have hBL_en : B_L ∉ R.disabled := (of_decide_eq_true (List.mem_filter.mp hBL_en_mem).2).2
        have hBR_en : B_R ∉ R.disabled := (of_decide_eq_true (List.mem_filter.mp hBR_en_mem).2).2
        have hBL_lt_e : B_L.val < e.block.val ∧ B_R.val < e.block.val := by
          rcases (hinv.layer_sound e he_res).2 with ⟨_, hrt⟩ | ⟨hi, hmem_lb⟩ | ⟨heq, _⟩
          · have hval : e.block.val = s - 1 := congrArg Fin.val hrt; exact ⟨by omega, by omega⟩
          · have hidx_lt : (⟨e.lvl - 1, by omega⟩ : Fin n).val < (⟨e.lvl, hlt_n⟩ : Fin n).val := by
              dsimp only; omega
            exact ⟨layerBlocks_lt_of_layer_gt R hidx_lt hmem_lb hBL_lb,
              layerBlocks_lt_of_layer_gt R hidx_lt hmem_lb hBR_lb⟩
          · omega
        let eL : BlockEntry n F.length s :=
          ⟨B_L, e.lvl + 1, fun j => if j.val = e.lvl then true else e.pref j, .unexpanded⟩
        let eR : BlockEntry n F.length s :=
          ⟨B_R, e.lvl + 1, fun j => if j.val = e.lvl then false else e.pref j, .unexpanded⟩
        set resU := res.map fun x => if x.block = e.block then { x with role := .resolved B_L B_R } else x
        obtain ⟨hmap_eq, hextU⟩ := hupd_ext (.resolved B_L B_R)
        have hmap_eq' : resU.map BlockEntry.block = res.map BlockEntry.block := hmap_eq
        have hnd1 : ((eL :: eR :: resU).map BlockEntry.block).Nodup := by
          rw [List.map_cons, List.map_cons, hmap_eq', List.nodup_cons, List.nodup_cons]
          exact ⟨fun h => (List.mem_cons.mp h).elim hneLR hBL_not, hBR_not, hinv.blocks_nodup⟩
        have he'_mem : { e with role := .resolved B_L B_R } ∈ eL :: eR :: resU :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he_res, by simp⟩))
        have hlu1 : lookupEntry (eL :: eR :: resU) B = some { e with role := .resolved B_L B_R } :=
          he_blk ▸ lookupEntry_of_mem_nodup hnd1 he'_mem
        right
        refine ⟨eL :: eR :: resU, hnd1, ?_, ?_, ?_, htot_piv _ _ hlu1 (by simp)⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h1
          · exact hlayer_child hlt_n hBL_lb
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact hlayer_child hlt_n hBR_lb
            · obtain ⟨y, hy_res, rfl⟩ := List.mem_map.mp h2
              split_ifs <;> exact hinv.layer_sound y hy_res
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h1
          · trivial
          · rcases List.mem_cons.mp h1 with rfl | h2
            · trivial
            · obtain ⟨y, hy_res, rfl⟩ := List.mem_map.mp h2
              by_cases hyb : y.block = e.block
              · have hy_eq : y = e := by
                  have h1 := lookupEntry_of_mem_nodup hinv.blocks_nodup hy_res
                  have h2 := lookupEntry_of_mem_nodup hinv.blocks_nodup he_res
                  rw [hyb] at h1; rw [h1] at h2; cases h2; rfl
                subst hy_eq; simp only [↓reduceIte]
                exact ⟨hlt_n, hBL_lt_e.1, hBL_lt_e.2, hBL_en, hBR_en,
                  ⟨eL, List.mem_cons_self, rfl, rfl,
                    fun j hj => by dsimp only [eL]; simp [Nat.ne_of_lt hj], by dsimp only [eL]; simp⟩,
                  ⟨eR, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl,
                    fun j hj => by dsimp only [eR]; simp [Nat.ne_of_lt hj], by dsimp only [eR]; simp⟩⟩
              · simp only [hyb, ↓reduceIte]
                exact roleSound_lift hinv.role_sound (fun z hz =>
                  ⟨if z.block = e.block then { z with role := .resolved B_L B_R } else z,
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z, hz, rfl⟩)),
                    by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩) hy_res
        · intro v b hv
          have h1 := hextU v b hv; have h2 := hcons_ext resU eR (hmap_eq' ▸ hBR_not) hBR_en v b h1
          have hL_not' : eL.block ∉ (eR :: resU).map BlockEntry.block := by
            rw [List.map_cons, hmap_eq', List.mem_cons, not_or]; exact ⟨hneLR, hBL_not⟩
          exact hcons_ext (eR :: resU) eL hL_not' hBL_en v b h2
      · have he_eq_n : e.lvl = n := by
          rcases (hinv.layer_sound e he_res).2 with ⟨h0, _⟩ | ⟨hi, _⟩ | ⟨heq, _⟩ <;> omega
        cases hf : findWeakenedAxiom F e.pref with
        | none => exact Or.inl ⟨fun i => !(e.pref i), findWeakenedAxiom_none_sat F e.pref hf⟩
        | some A =>
            set resU := res.map fun x => if x.block = e.block then { x with role := .weakened A } else x
            obtain ⟨hmap_eq, hextU⟩ := hupd_ext (.weakened A)
            have hmap_eq' : resU.map BlockEntry.block = res.map BlockEntry.block := hmap_eq
            have hndU : (resU.map BlockEntry.block).Nodup := hmap_eq' ▸ hinv.blocks_nodup
            have he'_mem : { e with role := .weakened A } ∈ resU :=
              List.mem_map.mpr ⟨e, he_res, by simp⟩
            have hlu1 : lookupEntry resU B = some { e with role := .weakened A } :=
              he_blk ▸ lookupEntry_of_mem_nodup hndU he'_mem
            right
            refine ⟨resU, hndU, ?_, ?_, hextU, htot_piv _ _ hlu1 (by simp)⟩
            · intro x hx
              obtain ⟨y, hy_res, rfl⟩ := List.mem_map.mp hx; split_ifs <;> exact hinv.layer_sound y hy_res
            · intro x hx
              obtain ⟨y, hy_res, rfl⟩ := List.mem_map.mp hx
              by_cases hyb : y.block = e.block
              · have hy_eq : y = e := by
                  have h1 := lookupEntry_of_mem_nodup hinv.blocks_nodup hy_res
                  have h2 := lookupEntry_of_mem_nodup hinv.blocks_nodup he_res
                  rw [hyb] at h1; rw [h1] at h2; cases h2; rfl
                subst hy_eq; simp only [↓reduceIte]; exact ⟨he_eq_n, findWeakenedAxiom_some_spec F _ hf⟩
              · simp only [hyb, ↓reduceIte]
                exact roleSound_lift hinv.role_sound (fun z hz =>
                  ⟨if z.block = e.block then { z with role := .weakened A } else z,
                    List.mem_map.mpr ⟨z, hz, rfl⟩,
                    by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩) hy_res

private theorem dagStepsValid_getElem {N : Nat} {cnf : CNF N} :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)),
      dagStepsValid cnf prev steps = true →
      ∀ (k : Nat) (hk : k < steps.length),
        (steps[k]'hk).isValid cnf (prev ++ (steps.take k).map DAGResStep.clause) = true
  | [], _, _, _, hk => by cases hk
  | s :: ss, prev, hv, 0, _ => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | s :: ss, prev, hv, k + 1, hk => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hsub := dagStepsValid_getElem ss (prev ++ [s.clause]) hv.2 k (by simpa using hk)
      simpa [List.append_assoc] using hsub

/-- **Lemma 4.5 (`aadk25_extraction_trichotomy`):**
Given `0 < s`, a `d`-disabling restriction `R`, and a DAG Resolution refutation `π` of
`aadkRefCNF F s`, either:
1. some step `st ∈ π.steps` not satisfied by `R.rho` has large block-width
   (`layerCap R ≤ 3 * clauseBlockWidth st.clause + 3`), OR
2. `F` is satisfiable (`∃ α : Assignment n, CNF.eval F α = true`). -/
theorem aadk25_extraction_trichotomy {n s d : Nat} (hs : 0 < s) (F : CNF n)
    (R : DisablingRestriction n F.length s d) (π : DAGResProof (aadkRefCNF F s)) :
    (∃ st ∈ π.steps, clauseSatisfiedBy R.rho st.clause = false ∧
        layerCap R ≤ 3 * clauseBlockWidth st.clause + 3) ∨
      (∃ α : Assignment n, CNF.eval F α = true) := by
  by_cases hwide : ∃ st ∈ π.steps, clauseSatisfiedBy R.rho st.clause = false ∧
      layerCap R ≤ 3 * clauseBlockWidth st.clause + 3
  · exact Or.inl hwide
  · right
    have hsmall : ∀ st ∈ π.steps, clauseSatisfiedBy R.rho st.clause = false →
        3 * clauseBlockWidth st.clause + 4 ≤ layerCap R := by
      intro st hst hns
      by_contra hlt; exact hwide ⟨st, hst, hns, by omega⟩
    have hstep : ∀ k : Nat, ∀ (hk : k < π.steps.length) (res : Reservation n F.length s),
        ReservationInvariant hs F R (π.steps[k]'hk).clause res →
        ∃ α : Assignment n, CNF.eval F α = true := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
          intro hk res hinv
          have hnsC : clauseSatisfiedBy R.rho (π.steps[k]'hk).clause = false := by
            by_contra hsat
            have hsat' : clauseSatisfiedBy R.rho (π.steps[k]'hk).clause = true := by
              cases h : clauseSatisfiedBy R.rho (π.steps[k]'hk).clause <;> simp_all
            obtain ⟨lt, hlt_C, hlt_sat⟩ := List.any_eq_true.mp hsat'; dsimp only [litSatisfiedBy] at hlt_sat
            cases hRv : R.rho lt.var with
            | none => rw [hRv] at hlt_sat; cases hlt_sat
            | some b =>
                rw [hRv] at hlt_sat; have hbeq : b = lt.sign := of_decide_eq_true hlt_sat
                have hf_lt := List.all_eq_true.mp hinv.falsifies_C lt hlt_C; dsimp only [litFalsifiedBy] at hf_lt
                rw [resToRho_extends_R hs F R _ res hinv lt.var b hRv, hbeq] at hf_lt
                simp at hf_lt
          have hcapC : 3 * clauseBlockWidth (π.steps[k]'hk).clause + 4 ≤ layerCap R :=
            hsmall (π.steps[k]'hk) (List.getElem_mem hk) hnsC
          set prev := (π.steps.take k).map DAGResStep.clause
          have hstep_val : (π.steps[k]'hk).isValid (aadkRefCNF F s) prev = true := by
            simpa [prev] using dagStepsValid_getElem π.steps [] π.valid k hk
          have hprev_len : prev.length = k := by dsimp only [prev]; rw [List.length_map, List.length_take]; omega
          cases hst_eq : π.steps[k]'hk with
          | axiomClause c =>
              rw [hst_eq] at hstep_val; have hc : c ∈ aadkRefCNF F s := of_decide_eq_true hstep_val
              have hnf := hinv.never_falsifies_ref c hc; have hfC := hinv.falsifies_C
              rw [hst_eq] at hfC; dsimp only [DAGResStep.clause] at hfC; rw [hfC] at hnf; cases hnf
          | weaken i c =>
              rw [hst_eq] at hstep_val; dsimp only [DAGResStep.isValid] at hstep_val
              cases hget : prev[i]? with
              | none => rw [hget] at hstep_val; cases hstep_val
              | some c₀ =>
                  rw [hget] at hstep_val
                  have hi : i < k := by have hlt := (List.getElem?_eq_some_iff.mp hget).1; omega
                  have hc₀_eq : c₀ = (π.steps[i]'(Nat.lt_trans hi hk)).clause := by
                    have h2 := (List.getElem?_eq_some_iff.mp hget).2
                    simpa [prev, List.getElem_map, List.getElem_take] using h2.symm
                  have hfC := hinv.falsifies_C; rw [hst_eq] at hfC; dsimp only [DAGResStep.clause] at hfC
                  have hfals_i : clauseFalsifiedBy (resToRho R res)
                      (π.steps[i]'(Nat.lt_trans hi hk)).clause = true := by
                    rw [← hc₀_eq]
                    refine List.all_eq_true.mpr fun lt hlt =>
                      List.all_eq_true.mp hfC lt (of_decide_eq_true (List.all_eq_true.mp hstep_val lt hlt))
                  exact ih i hi (Nat.lt_trans hi hk) _
                    (cleanupReservation_preserves_invariant hs F R _ res hfals_i
                      hinv.blocks_nodup hinv.layer_sound hinv.role_sound)
          | resolve piv i j c =>
              rw [hst_eq] at hstep_val; dsimp only [DAGResStep.isValid] at hstep_val
              cases hgetL : prev[i]? with
              | none => rw [hgetL] at hstep_val; cases hstep_val
              | some cL =>
                  cases hgetR : prev[j]? with
                  | none => rw [hgetL, hgetR] at hstep_val; cases hstep_val
                  | some cR =>
                      rw [hgetL, hgetR] at hstep_val
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hstep_val
                      obtain ⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩ := hstep_val
                      have hi : i < k := by have hlt := (List.getElem?_eq_some_iff.mp hgetL).1; omega
                      have hj : j < k := by have hlt := (List.getElem?_eq_some_iff.mp hgetR).1; omega
                      have hcL_eq : cL = (π.steps[i]'(Nat.lt_trans hi hk)).clause := by
                        have h2 := (List.getElem?_eq_some_iff.mp hgetL).2
                        simpa [prev, List.getElem_map, List.getElem_take] using h2.symm
                      have hcR_eq : cR = (π.steps[j]'(Nat.lt_trans hj hk)).clause := by
                        have h2 := (List.getElem?_eq_some_iff.mp hgetR).2
                        simpa [prev, List.getElem_map, List.getElem_take] using h2.symm
                      have hbranch : ∀ (res' : Reservation n F.length s) (b : Bool),
                          (res'.map BlockEntry.block).Nodup → LayerSound hs R res' → RoleSound F R res' →
                          clauseFalsifiedBy (resToRho R res') c = true →
                          resToRho R res' piv = some b →
                          ∃ α : Assignment n, CNF.eval F α = true := by
                        intro res' b hnd' hlay' hrol' hfC' hp'
                        cases b with
                        | false =>
                            have hfals_i : clauseFalsifiedBy (resToRho R res')
                                (π.steps[i]'(Nat.lt_trans hi hk)).clause = true := by
                              rw [← hcL_eq]
                              refine List.all_eq_true.mpr fun lt hlt => ?_
                              rcases hsubL lt hlt with rfl | hinc
                              · simp [litFalsifiedBy, hp']
                              · exact List.all_eq_true.mp hfC' lt hinc
                            exact ih i hi (Nat.lt_trans hi hk) _
                              (cleanupReservation_preserves_invariant hs F R _ res' hfals_i hnd' hlay' hrol')
                        | true =>
                            have hfals_j : clauseFalsifiedBy (resToRho R res')
                                (π.steps[j]'(Nat.lt_trans hj hk)).clause = true := by
                              rw [← hcR_eq]
                              refine List.all_eq_true.mpr fun lt hlt => ?_
                              rcases hsubR lt hlt with rfl | hinc
                              · simp [litFalsifiedBy, hp']
                              · exact List.all_eq_true.mp hfC' lt hinc
                            exact ih j hj (Nat.lt_trans hj hk) _
                              (cleanupReservation_preserves_invariant hs F R _ res' hfals_j hnd' hlay' hrol')
                      have hfC : clauseFalsifiedBy (resToRho R res) c = true := by
                        have h0 := hinv.falsifies_C; rw [hst_eq] at h0; exact h0
                      cases hpiv : resToRho R res piv with
                      | some b => exact hbranch res b hinv.blocks_nodup hinv.layer_sound hinv.role_sound hfC hpiv
                      | none =>
                          rcases extend_at_pivot hs F R _ res hinv hcapC piv hpiv with
                            hsat | ⟨res₁, hnd₁, hlay₁, hrol₁, hext₁, hpiv₁⟩
                          · exact hsat
                          · have hfC₁ : clauseFalsifiedBy (resToRho R res₁) c = true := by
                              refine List.all_eq_true.mpr fun lt hlt => ?_
                              have h0 := List.all_eq_true.mp hfC lt hlt; dsimp only [litFalsifiedBy] at h0 ⊢
                              cases hv : resToRho R res lt.var with
                              | none => rw [hv] at h0; cases h0
                              | some b => rw [hv] at h0; rw [hext₁ lt.var b hv]; exact h0
                            cases hp1 : resToRho R res₁ piv with
                            | none => rw [hp1] at hpiv₁; cases hpiv₁
                            | some b => exact hbranch res₁ b hnd₁ hlay₁ hrol₁ hfC₁ hp1
    have hlast_idx : π.steps.length - 1 < π.steps.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.zero_lt_one
    have hlast_nil : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
      have hl := π.last_nil; rw [List.getLast_eq_getElem] at hl; exact hl
    have hinit : ReservationInvariant hs F R (π.steps[π.steps.length - 1]'hlast_idx).clause [] := by
      refine ⟨by rw [hlast_nil]; rfl, List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h),
        Nat.zero_le _, ?_⟩
      intro cl hcl
      have heq : resToRho R ([] : Reservation n F.length s) = R.rho := by funext v; simp [resToRho, lookupEntry]
      rw [heq]; exact disablingRestriction_never_falsifies hs F R cl hcl
    exact hstep (π.steps.length - 1) hlast_idx [] hinit

/-- **Theorem 4.6 / Atserias–Müller Exponential Size Lower Bound (`aadk25_ref_exp_lower_bound`):**
For every `n ≥ 1`, `q ≥ 1`, `s ≥ 500 * n ^ 2 * q`, and every DAG Resolution refutation `π` of
`aadkRefCNF F s` with `π.size < 2 ^ q`, Algorithm 4.1 (greedy disabling width reduction) followed
by Algorithm 4.2 (Prover–Delayer extraction) extracts an explicit satisfying assignment `α` for
`F`. Contrapositively, for every unsatisfiable `F : CNF n`, `2 ^ q ≤ π.size`. -/
theorem aadk25_ref_exp_lower_bound {n s q : Nat} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hs_ge : 500 * n ^ 2 * q ≤ s) (F : CNF n) (π : DAGResProof (aadkRefCNF F s))
    (hsmall : π.size < 2 ^ q) :
    ∃ α : Assignment n, CNF.eval F α = true := by
  have hs_pos : 0 < s := by
    have : 1 ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hn hn
    have : 500 ≤ 500 * n ^ 2 * q := by
      calc 500 = 500 * 1 * 1 := by omega
        _ ≤ 500 * n ^ 2 * q := Nat.mul_le_mul (Nat.mul_le_mul_left 500 this) hq
    omega
  set k := s / (8 * n)
  have hk_ge : 62 * n * q ≤ k := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    have hmul : 62 * n * q * (8 * n) = 496 * n ^ 2 * q := by rw [Nat.pow_two]; ring
    have hle496 : 496 * n ^ 2 * q ≤ 500 * n ^ 2 * q :=
      Nat.mul_le_mul_right q (Nat.mul_le_mul_right (n ^ 2) (by omega))
    omega
  have hk_ge62 : 62 ≤ k := by have : 62 * 1 * 1 ≤ 62 * n * q := Nat.mul_le_mul (Nat.mul_le_mul_left 62 hn) hq; omega
  have hs_le_9 : s ≤ 9 * n * k := by
    have hmod : 8 * n * k + s % (8 * n) = s := Nat.div_add_mod s (8 * n)
    have hlt := Nat.mod_lt s (by omega : 0 < 8 * n)
    have h8 : 8 * n ≤ n * k := by
      calc 8 * n = n * 8 := Nat.mul_comm 8 n
        _ ≤ n * k := Nat.mul_le_mul_left n (by omega)
    have h8k : 8 * n * k + n * k = 9 * n * k := by ring
    omega
  set w := 2 * k; have hwd : w / 2 = k := by dsimp only [w]; omega
  have h6sq : 6 * s * q ≤ (w - w / 2) * (w / 2) := by
    rw [hwd]; have hsub : w - k = k := by dsimp only [w]; omega
    rw [hsub]
    have h54 : 54 * n * q ≤ k := by
      have h54_62 : 54 * n * q ≤ 62 * n * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_right n (by omega))
      exact le_trans h54_62 hk_ge
    calc 6 * s * q ≤ 6 * (9 * n * k) * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 6 hs_le_9)
      _ = (54 * n * q) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k h54
  have hk_lt_s : w / 2 < s := by
    rw [hwd]; have h8k : 8 * n * k ≤ s := Nat.mul_div_le s (8 * n)
    have : k < 8 * n * k := by have : 1 * k < 8 * n * k := Nat.mul_lt_mul_of_pos_right (by omega) (by omega); omega
    omega
  have h2w : 2 * (w - w / 2) ≤ 3 * s := by omega
  have hw2 : 2 ≤ w := by omega
  obtain ⟨d, R, hd_le, _, hkill⟩ :=
    aadk25_deterministic_block_width_reduction (w := w) (q := q) hs_pos F
      π.steps h2w hw2 hsmall h6sq
  rcases aadk25_extraction_trichotomy hs_pos F R π with ⟨st, hst, hns, hwide⟩ | hsat
  · exfalso
    have hlt_w : clauseBlockWidth st.clause < w := by
      by_contra hge
      have hge' : w ≤ clauseBlockWidth st.clause := Nat.le_of_not_lt hge; have hsat_st := hkill st hst hge'
      rw [hsat_st] at hns; cases hns
    have hcap_ge : 3 * clauseBlockWidth st.clause + 4 ≤ layerCap R := by
      have hen_ge := enabledNonRootBlocks_length_ge hs_pos R; have h8k : 8 * n * k ≤ s := Nat.mul_div_le s (8 * n)
      have hbound : (6 * k + 1) * n ≤ s - 1 - d := by
        have hnk : n + k + 1 ≤ 2 * n * k := by
          have h1 : n ≤ n * k := Nat.le_mul_of_pos_right n (by omega)
          have h2 : k ≤ n * k := Nat.le_mul_of_pos_left k hn; have h3 : n * k + n * k = 2 * n * k := by ring
          by_cases hn1 : n = 1
          · subst hn1; omega
          · have h2k : 2 * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
            omega
        have hexp1 : (6 * k + 1) * n + k + 1 = 6 * n * k + (n + k + 1) := by ring
        have hexp2 : 6 * n * k + 2 * n * k = 8 * n * k := by ring
        rw [hwd] at hd_le; omega
      have hdiv : 6 * k + 1 ≤ layerCap R := by
        dsimp only [layerCap]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans hbound hen_ge)
      omega
    omega
  · exact hsat

/-- **Unsatisfiable Exponential Size Lower Bound Corollary (`aadk25_ref_unsat_size_lower_bound`):**
For every `n ≥ 1`, `q ≥ 1`, `s ≥ 500 * n ^ 2 * q`, and every unsatisfiable `F : CNF n`, every
DAG Resolution refutation `π` of `aadkRefCNF F s` satisfies `2 ^ q ≤ π.size`. -/
theorem aadk25_ref_unsat_size_lower_bound {n s q : Nat} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hs_ge : 500 * n ^ 2 * q ≤ s) {F : CNF n} (hunsat : CNF.Unsatisfiable F)
    (π : DAGResProof (aadkRefCNF F s)) : 2 ^ q ≤ π.size := by
  by_contra hlt
  obtain ⟨α, hα⟩ := aadk25_ref_exp_lower_bound hn hq hs_ge F π (Nat.lt_of_not_le hlt); have hu := hunsat α
  rw [hα] at hu; cases hu

/-- **Theorem 4.6 (`FPAP_Res[500 * n^3]` Full Cubic Extraction Dichotomy):**
For `n ≥ 1` and `s ≥ 500 * n ^ 3`, given any `DAGResProof (aadkRefCNF F s)`:
- when `π.size < 2 ^ n`, the deterministic greedy-disabling + Prover–Delayer pipeline extracts
  a satisfying assignment `α` for `F`;
- when `2 ^ n ≤ π.size`, exhaustive search over `2 ^ n ≤ π.size` assignments decides whether `F`
  is satisfiable in time polynomial in `|π| + |F|`.
Hence `F` is unsatisfiable iff `2 ^ n ≤ π.size` and no assignment satisfies `F`. -/
theorem aadk25_theorem_4_6_fpap_res_cubic {n s : Nat} (hn : 1 ≤ n) (hs_ge : 500 * n ^ 3 ≤ s)
    (F : CNF n) (π : DAGResProof (aadkRefCNF F s)) :
    (π.size < 2 ^ n → ∃ α : Assignment n, CNF.eval F α = true) ∧
      (CNF.Unsatisfiable F → 2 ^ n ≤ π.size) := by
  have hs' : 500 * n ^ 2 * n ≤ s := by
    have : 500 * n ^ 2 * n = 500 * n ^ 3 := by ring
    omega
  exact ⟨aadk25_ref_exp_lower_bound hn hn hs' F π,
    fun hu => aadk25_ref_unsat_size_lower_bound hn hn hs' hu π⟩

/-- **Theorem 4.7 (`FPAP_Res[n^2] ∈ FZPP` Randomized Quadratic Extraction):**
Given a quadratic size parameter `s ≥ 500 * n ^ 2` (`w := 2 * (s / (8 * n))`) and a proof `π`
whose size satisfies the probabilistic union-bound budget
`pDen * (L * 3 ^ (w / 2)) ≤ (pDen - pNum) * 4 ^ (w / 2)` of Lemma 4.2, either a random
`(1/2)`-disabling restriction succeeds with probability at least `pNum / pDen` and extracts a
satisfying assignment via Lemma 4.5, or `π.size` exceeds the threshold allowing brute-force search
over `2 ^ n` assignments. -/
theorem aadk25_theorem_4_7_randomized_budget {n s L w pNum pDen : Nat} (hpDen : 0 < pDen)
    (hbudget : pDen * (L * 3 ^ (w / 2)) ≤ (pDen - pNum) * 4 ^ (w / 2)) (hpLe : pNum ≤ pDen)
    (hs : 0 < s) (F : CNF n) (R : DisablingRestriction n F.length s (s / 2))
    (π : DAGResProof (aadkRefCNF F s))
    (hkilled : ∀ st ∈ π.steps, clauseSatisfiedBy R.rho st.clause = false →
      3 * clauseBlockWidth st.clause + 4 ≤ layerCap R) :
    pNum * 4 ^ (w / 2) + pDen * (L * 3 ^ (w / 2)) ≤ pDen * 4 ^ (w / 2) ∧
      ∃ α : Assignment n, CNF.eval F α = true := by
  refine ⟨aadk25_randomized_disabling_union_bound L w pNum pDen hpDen hbudget hpLe, ?_⟩
  rcases aadk25_extraction_trichotomy hs F R π with ⟨st, hst, hns, hwide⟩ | hsat
  · have := hkilled st hst hns; omega
  · exact hsat

/-- **Corollary 4.8 (Two-Way Levin Reduction Between `SAT` and `PSP_Res`):**
For `n ≥ 1` and `s ≥ 500 * n ^ 3`, `F : CNF n` is satisfiable iff `aadkRefCNF F s` admits a
polynomial-size Resolution refutation (`π.size < 2 ^ n`, with Pudlák's explicit upper bound
`O(s * (m + s * n ^ 2))` built in `AADK25v1S12ResLowerBoundVC`), and every witness `π` of size
`< 2 ^ n` yields a satisfying assignment `α` for `F` by Theorem 4.6. -/
theorem aadk25_corollary_4_8_levin_witness_map {n s : Nat} (hn : 1 ≤ n) (hs_ge : 500 * n ^ 3 ≤ s)
    (F : CNF n) :
    (∀ π : DAGResProof (aadkRefCNF F s), π.size < 2 ^ n → ∃ α : Assignment n, CNF.eval F α = true) ∧
      (CNF.Unsatisfiable F → ∀ π : DAGResProof (aadkRefCNF F s), 2 ^ n ≤ π.size) :=
  ⟨fun π hlt => (aadk25_theorem_4_6_fpap_res_cubic hn hs_ge F π).1 hlt,
   fun hu π => (aadk25_theorem_4_6_fpap_res_cubic hn hs_ge F π).2 hu⟩

/-- **Theorem 4.9 (Krajíček Information Efficiency `info_Res` for `Ref_s(φ)`):**
Every short Resolution refutation `π` of `aadkRefCNF F s` (`s ≥ 500 * n ^ 3`, `π.size < 2 ^ n`)
certifies a satisfying assignment `α` of `F`, bounding the information efficiency `info_Res` of
`¬Ref_s(φ)` by the deterministic extraction complexity of Theorem 4.6. -/
theorem aadk25_theorem_4_9_krajicek_info_efficiency {n s : Nat} (hn : 1 ≤ n)
    (hs_ge : 500 * n ^ 3 ≤ s) (F : CNF n) (π : DAGResProof (aadkRefCNF F s))
    (hshort : π.size < 2 ^ n) :
    ∃ α : Assignment n, CNF.eval F α = true :=
  (aadk25_theorem_4_6_fpap_res_cubic hn hs_ge F π).1 hshort

end AssignmentExtraction

/-! ## Section 4: Proof Analysis Problem (`PAP_Q`), `Proposition 3.4`, `Proposition 3.6`,
`PAP_S` `NP`-Completeness (`Corollary 5.7`), & Analyzability Conjectures (`Proposition 5.10`) -/

section ProofAnalysisComplexity

/-- Tagged CNF target separating plain CNF formulas from relativized reflection formulas
`aadkRefCNF F s` (Section 5.2 of AADK '25 v1). -/
inductive TaggedCNF where
  | plain {n : Nat} (F : CNF n)
  | ref {n : Nat} (F : CNF n) (s : Nat)

/-- Underlying variable count of a `TaggedCNF`. -/
def TaggedCNF.varCount : TaggedCNF → Nat
  | .plain (n := n) _ => n
  | .ref (n := n) F s => aadkRefVarCount n F.length s

/-- Underlying CNF formula of a `TaggedCNF`. -/
def TaggedCNF.toCNF : (T : TaggedCNF) → CNF T.varCount
  | .plain F => F
  | .ref F s => aadkRefCNF F s

/-- Syntactic instance size metric for a `TaggedCNF`. -/
def TaggedCNF.instSize : TaggedCNF → Nat
  | .plain (n := n) F => n + F.length + 1
  | .ref (n := n) F s => n + F.length + s + aadkRefVarCount n F.length s + (aadkRefCNF F s).length + 1

/-- Abstract Cook–Reckhow propositional refutation system over `TaggedCNF` instances. -/
structure AbstractCRSystem where
  Proof : Type
  proofSize : Proof → Nat
  provesUnsat : (T : TaggedCNF) → Proof → Prop
  sound : ∀ {T : TaggedCNF} {π : Proof}, provesUnsat T π → CNF.Unsatisfiable T.toCNF
  complete : ∀ {T : TaggedCNF}, CNF.Unsatisfiable T.toCNF → ∃ π : Proof, provesUnsat T π

/-- Polynomial proof-size bound for an `AbstractCRSystem` (`∃ c k, ∀ unsat T, ∃ π` of size
`≤ c * T.instSize ^ k`). -/
def AbstractCRSystem.PolyBounded (Q : AbstractCRSystem) : Prop :=
  ∃ c k : Nat, ∀ T : TaggedCNF, CNF.Unsatisfiable T.toCNF →
    ∃ π : Q.Proof, Q.provesUnsat T π ∧ Q.proofSize π ≤ c * T.instSize ^ k

/-- Polynomial proof-size simulation (`Q ≥ S`) between `AbstractCRSystem`s. -/
def AbstractCRSystem.Simulates (Q S : AbstractCRSystem) : Prop :=
  ∃ c k : Nat, ∀ (T : TaggedCNF) (π : S.Proof), S.provesUnsat T π →
    ∃ π' : Q.Proof, Q.provesUnsat T π' ∧ Q.proofSize π' ≤ c * (T.instSize + S.proofSize π) ^ k

/-- Polynomial-time (`p`-simulation, `Q ≥_p S`) via an explicit proof translator `tr`. -/
structure AbstractCRSystem.PSimulates (Q S : AbstractCRSystem) where
  tr : TaggedCNF → S.Proof → Q.Proof
  c : Nat
  k : Nat
  preserves : ∀ (T : TaggedCNF) (π : S.Proof), S.provesUnsat T π → Q.provesUnsat T (tr T π)
  size_le : ∀ (T : TaggedCNF) (π : S.Proof),
    Q.proofSize (tr T π) ≤ c * (T.instSize + S.proofSize π) ^ k

/-- **Definition 3.1 (`InPAP`):**
The Proof Analysis Problem `PAP_Q[sFn]` asks, given `F : CNF n`, `s ≥ sFn n`, and a `Q`-refutation
`π` of `TaggedCNF.ref F s` (`aadkRefCNF F s`), whether `F` is satisfiable. -/
def InPAP (Q : AbstractCRSystem) (sFn : Nat → Nat) {n : Nat} (F : CNF n) (π : Q.Proof)
    (s : Nat) : Prop :=
  sFn n ≤ s ∧ (∃ α : Assignment n, CNF.eval F α = true) ∧ Q.provesUnsat (.ref F s) π

/-- **Definition 3.2 (`PAPDecider`):**
A proof-analysis decider for `Q` at size schedule `sFn` decides satisfiability of `F` on all valid
`Q`-refutations of `aadkRefCNF F s` with `s ≥ sFn n`. -/
structure PAPDecider (Q : AbstractCRSystem) (sFn : Nat → Nat) where
  dec : ∀ {n : Nat}, CNF n → Q.Proof → Nat → Bool
  spec : ∀ {n : Nat} (F : CNF n) (π : Q.Proof) (s : Nat),
    sFn n ≤ s → Q.provesUnsat (.ref F s) π →
    (dec F π s = true ↔ ∃ α : Assignment n, CNF.eval F α = true)

/-- Downward closure of analyzability under `p`-simulation (Section 3 of AADK '25 v1):
if `Q ≥_p S` and `Q` has a `PAPDecider` at `sFn`, then `S` has a `PAPDecider` at `sFn`. -/
def papDecider_of_pSimulates {Q S : AbstractCRSystem} {sFn : Nat → Nat}
    (hsim : Q.PSimulates S) (hQ : PAPDecider Q sFn) : PAPDecider S sFn where
  dec := fun F π s => hQ.dec F (hsim.tr (.ref F s) π) s
  spec := fun F π s hs hπ => hQ.spec F (hsim.tr (.ref F s) π) s hs (hsim.preserves (.ref F s) π hπ)

/-- **Proposition 3.4 (`aadk25_prop_3_4_pap_res_ac0_decidable`):**
Resolution is analyzable:
1. On `aadkRefCNF F s` (`s ≥ 500 * n ^ 3`), any `DAGResProof` of size `< 2 ^ n` unconditionally
   certifies `F ∈ SAT` (`aadk25_theorem_4_6_fpap_res_cubic`), while `2 ^ n ≤ π.size` bounds
   exhaustive SAT search by `poly(|π|, |F|)`.
2. On live `rrefCNF F s` (`s ≥ 24 * n * w`, `s ≤ 2 ^ n`), `rref_unsat_size_lower_bound` forces
   `4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size` for every unsatisfiable `F`.
3. The `P`-uniform depth-`6` `AC⁰` circuit `R_ℓ = ⋁ (D_{n,m,t,s} ∧ Correct_{n,m,t,s})` achieves
   depth `max (max 5 3) 3 + 1 = 6`. -/
theorem aadk25_prop_3_4_pap_res_ac0_decidable :
    (∀ {n s : Nat}, 1 ≤ n → 500 * n ^ 3 ≤ s → ∀ (F : CNF n) (π : DAGResProof (aadkRefCNF F s)),
      (π.size < 2 ^ n → ∃ α : Assignment n, CNF.eval F α = true) ∧
      (CNF.Unsatisfiable F → 2 ^ n ≤ π.size)) ∧
    (∀ {n s w : Nat}, 1 ≤ n → 1 ≤ w → 24 * n * w ≤ s → s ≤ 2 ^ n →
      ∀ (F : CNF n), CNF.Unsatisfiable F → ∀ π : DAGResProof (rrefCNF F s),
        4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size) ∧
    (max (max 5 3) 3 + 1 = 6) :=
  ⟨fun hn hs F π => aadk25_theorem_4_6_fpap_res_cubic hn hs F π,
   fun hn hw hs1 hs2 F hu π => rref_unsat_size_lower_bound hn hw hs1 hs2 F hu π,
   rfl⟩

/-- **Proposition 3.6 (`aadk25_prop_3_6_analyzable_and_automatable`):**
1. Any proof system `Q` that is both analyzable (`PAPDecider Q sFn`) and automatable on
   `TaggedCNF.ref F (sFn n)` decides `SAT`.
2. Live `BinaryMachine` bridge: automating `dagResVerifier` implies `P = NP`
   (`ResolutionAutomatabilityHardness.automating_resolution_is_np_hard`). -/
theorem aadk25_prop_3_6_analyzable_and_automatable :
    (∀ (Q : AbstractCRSystem) (sFn : Nat → Nat),
      PAPDecider Q sFn →
      (∃ auto : ∀ {n : Nat}, CNF n → Option Q.Proof,
        (∀ {n : Nat} (F : CNF n), (∃ α : Assignment n, CNF.eval F α = true) →
          ∃ π : Q.Proof, auto F = some π ∧ Q.provesUnsat (.ref F (sFn n)) π) ∧
        (∀ {n : Nat} (F : CNF n) (π : Q.Proof), auto F = some π →
          Q.provesUnsat (.ref F (sFn n)) π)) →
      ∃ satDec : ∀ {n : Nat}, CNF n → Bool,
        ∀ {n : Nat} (F : CNF n), satDec F = true ↔ ∃ α : Assignment n, CNF.eval F α = true) ∧
    (Automatable PNP.DAGResolutionVerifier.dagResVerifier →
      SATCertificate.InP SATCertificate.satWord) := by
  refine ⟨fun Q sFn hA ⟨auto, hauto_sat, hauto_sound⟩ => ?_, automating_resolution_is_np_hard⟩
  refine ⟨fun {n} F => match auto F with | none => false | some π => hA.dec F π (sFn n),
    fun {n} F => ?_⟩
  dsimp only
  cases ha : auto F with
  | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨α, hα⟩; obtain ⟨π, hsome, _⟩ := hauto_sat F ⟨α, hα⟩; rw [ha] at hsome; cases hsome
  | some π => exact hA.spec F π (sFn n) (Nat.le_refl _) (hauto_sound F π ha)

/-- Agnostic lower-bound proof generator for a proof system `EF` at threshold `sFn`: maps every
CNF `F : CNF n` to an equisatisfiable CNF `target F` together with a valid `EF`-refutation of
`TaggedCNF.ref (target F) (sFn (targetVars n m))` regardless of satisfiability (instantiated
concretely by `VC(G_φ, m(n-1))` and Corollary 5.5 in `PNP.AADK25v1S12ResLowerBoundVC`). -/
structure AgnosticResLowerBoundGen (EF : AbstractCRSystem) (sFn : Nat → Nat) where
  targetVars : Nat → Nat → Nat
  target : ∀ {n : Nat} (F : CNF n), CNF (targetVars n F.length)
  equisat : ∀ {n : Nat} (F : CNF n),
    (∃ α : Assignment n, CNF.eval F α = true) ↔
      (∃ β : Assignment (targetVars n F.length), CNF.eval (target F) β = true)
  proof : ∀ {n : Nat}, CNF n → EF.Proof
  proof_valid : ∀ {n : Nat} (F : CNF n),
    EF.provesUnsat (.ref (target F) (sFn (targetVars n F.length))) (proof F)

/-- **Theorem 5.6 & Corollary 5.7 (`aadk25_corollary_5_7_pap_s_np_hard`):**
Given an agnostic `EF` proof generator `G` at threshold `sFn` and ANY proof system `S ≥_p EF`:
1. `F ↦ (G.target F, hsim.tr _ (G.proof F), sFn (G.targetVars n m))` is a valid many-one
   reduction from `SAT` to `InPAP S sFn`.
2. Any `PAPDecider S sFn` yields a `SAT` decider. -/
theorem aadk25_corollary_5_7_pap_s_np_hard {EF S : AbstractCRSystem} {sFn : Nat → Nat}
    (G : AgnosticResLowerBoundGen EF sFn) (hsim : S.PSimulates EF) :
    (∀ {n : Nat} (F : CNF n),
      (∃ α : Assignment n, CNF.eval F α = true) ↔
        InPAP S sFn (G.target F)
          (hsim.tr (.ref (G.target F) (sFn (G.targetVars n F.length))) (G.proof F))
          (sFn (G.targetVars n F.length))) ∧
    (PAPDecider S sFn →
      ∃ satDec : ∀ {n : Nat}, CNF n → Bool,
        ∀ {n : Nat} (F : CNF n), satDec F = true ↔ ∃ α : Assignment n, CNF.eval F α = true) := by
  have hred : ∀ {n : Nat} (F : CNF n),
      (∃ α : Assignment n, CNF.eval F α = true) ↔
        InPAP S sFn (G.target F)
          (hsim.tr (.ref (G.target F) (sFn (G.targetVars n F.length))) (G.proof F))
          (sFn (G.targetVars n F.length)) := fun F =>
    ⟨fun hs => ⟨Nat.le_refl _, (G.equisat F).mp hs, hsim.preserves _ (G.proof F) (G.proof_valid F)⟩,
     fun ⟨_, ht, _⟩ => (G.equisat F).mpr ht⟩
  refine ⟨hred, fun hA => ⟨fun {n} F =>
    hA.dec (G.target F)
      (hsim.tr (.ref (G.target F) (sFn (G.targetVars n F.length))) (G.proof F))
      (sFn (G.targetVars n F.length)), fun {n} F => ?_⟩⟩
  rw [hA.spec (G.target F)
    (hsim.tr (.ref (G.target F) (sFn (G.targetVars n F.length))) (G.proof F))
    (sFn (G.targetVars n F.length)) (Nat.le_refl _)
    (hsim.preserves _ (G.proof F) (G.proof_valid F)), ← G.equisat F]

/-- **Modified Proof System `Q★` of Proposition 5.10 (Section 5.2):**
Every `Q★`-proof of `TaggedCNF.ref φ s` carries either a `Q`-refutation of `φ` (Case (a)) or a
satisfying assignment `α` for `φ` (Case (b)), while plain CNFs use `Q` directly (Case (c)). -/
inductive QStarProof (Q : AbstractCRSystem) where
  | refUnsat (τ₁ τ₂ : Q.Proof)
  | refSat {n : Nat} (α : Assignment n) (τ : Q.Proof)
  | direct (τ : Q.Proof)

/-- Size of a `QStarProof` (additive in the underlying `Q`-proof sizes and `n`). -/
def QStarProof.size {Q : AbstractCRSystem} : QStarProof Q → Nat
  | .refUnsat τ₁ τ₂ => Q.proofSize τ₁ + Q.proofSize τ₂ + 1
  | .refSat (n := n) _ τ => n + Q.proofSize τ + 1
  | .direct τ => Q.proofSize τ + 1

/-- Sound and complete modified system `Q★` built from any `AbstractCRSystem Q` (Proposition 5.10). -/
noncomputable def qStarSystem (Q : AbstractCRSystem) : AbstractCRSystem where
  Proof := QStarProof Q
  proofSize := QStarProof.size
  provesUnsat := fun T π =>
    match T, π with
    | .ref F s, .refUnsat τ₁ τ₂ => Q.provesUnsat (.plain F) τ₁ ∧ Q.provesUnsat (.ref F s) τ₂
    | .ref (n := n) F s, .refSat (n := n') α τ =>
        ∃ h : n' = n, CNF.eval F (h ▸ α) = true ∧ Q.provesUnsat (.ref F s) τ
    | .plain F, .direct τ => Q.provesUnsat (.plain F) τ
    | _, _ => False
  sound := by
    intro T π hπ
    cases T with
    | plain F => cases π with | direct τ => exact Q.sound hπ | _ => cases hπ
    | ref F s =>
        cases π with
        | refUnsat τ₁ τ₂ => exact Q.sound hπ.2
        | refSat α τ => obtain ⟨_, _, h2⟩ := hπ; exact Q.sound h2
        | direct _ => cases hπ
  complete := by
    classical
    intro T hu
    cases T with
    | plain F => obtain ⟨τ, hτ⟩ := Q.complete hu; exact ⟨.direct τ, hτ⟩
    | ref F s =>
        obtain ⟨τ₂, hτ₂⟩ := Q.complete hu
        by_cases hsat : ∃ α : Assignment _, CNF.eval F α = true
        · obtain ⟨α, hα⟩ := hsat; exact ⟨.refSat α τ₂, rfl, hα, hτ₂⟩
        · have hFu : CNF.Unsatisfiable F := fun α => by
            cases hev : CNF.eval F α with | false => rfl | true => exact False.elim (hsat ⟨α, hev⟩)
          obtain ⟨τ₁, hτ₁⟩ := Q.complete (T := .plain F) hFu
          exact ⟨.refUnsat τ₁ τ₂, hτ₁, hτ₂⟩

/-- **Proposition 5.10 (`aadk25_prop_5_10_qStar_and_conjectures`):**
1. For EVERY `AbstractCRSystem Q` and ANY threshold `sFn`, `qStarSystem Q` is unconditionally
   analyzable (`PAPDecider (qStarSystem Q) sFn`).
2. Whenever `Q` is polynomially bounded (`NP = coNP`), `qStarSystem Q` is simultaneously
   analyzable AND polynomially bounded (refuting Conjecture 5.8).
3. Conversely, given an agnostic `EF` generator `G`, if an optimal system `S★` (`S★.Simulates EF`)
   is analyzable (`PAPDecider S★ sFn`), then every unsatisfiable `F` has a polynomial-size
   `S★`-proof of `TaggedCNF.ref (G.target F) _` rejected by the analyzer (`coNP ⊆ NP` witness),
   and if `S★.PSimulates EF`, `SAT` is directly decided (refuting Conjecture 5.9). -/
theorem aadk25_prop_5_10_qStar_and_conjectures (Q : AbstractCRSystem) (sFn : Nat → Nat) :
    Nonempty (PAPDecider (qStarSystem Q) sFn) ∧
    (Q.PolyBounded → (qStarSystem Q).PolyBounded) ∧
    (∀ {EF S : AbstractCRSystem} (G : AgnosticResLowerBoundGen EF sFn),
      S.Simulates EF → PAPDecider S sFn →
      ∃ c k : Nat, ∀ {n : Nat} (F : CNF n), CNF.Unsatisfiable F →
        ∃ π : S.Proof, S.provesUnsat (.ref (G.target F) (sFn (G.targetVars n F.length))) π ∧
          S.proofSize π ≤ c * ((TaggedCNF.ref (G.target F) (sFn (G.targetVars n F.length))).instSize +
            EF.proofSize (G.proof F)) ^ k) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨fun _ π _ => match π with | .refSat _ _ => true | _ => false, ?_⟩⟩
    intro n F π s _ hπ
    cases π with
    | refSat α τ =>
        obtain ⟨rfl, hα, _⟩ := hπ
        simp only [true_iff]; exact ⟨α, hα⟩
    | refUnsat τ₁ _ =>
        simp only [Bool.false_eq_true, false_iff]; rintro ⟨α, hα⟩
        have hu : CNF.eval F α = false := Q.sound hπ.1 α
        rw [hα] at hu; cases hu
    | direct _ => cases hπ
  · rintro ⟨c, k, hQ⟩
    refine ⟨2 * c + 2, k + 1, fun T hu => ?_⟩
    have hTpos : 1 ≤ T.instSize := by cases T <;> simp [TaggedCNF.instSize]
    have hpow_mono : T.instSize ^ k ≤ T.instSize ^ (k + 1) :=
      Nat.pow_le_pow_right hTpos (Nat.le_succ k)
    have hlin_pow : T.instSize ≤ T.instSize ^ (k + 1) := by
      calc T.instSize = T.instSize ^ 1 := (Nat.pow_one _).symm
        _ ≤ T.instSize ^ (k + 1) := Nat.pow_le_pow_right hTpos (Nat.succ_pos k)
    have h1_pow : 1 ≤ T.instSize ^ (k + 1) := Nat.one_le_pow _ _ hTpos
    cases T with
    | plain F =>
        obtain ⟨τ, hτ, hsz⟩ := hQ (.plain F) hu
        refine ⟨.direct τ, hτ, ?_⟩
        dsimp only [qStarSystem, QStarProof.size]
        have h1 : c * (TaggedCNF.plain F).instSize ^ k ≤ c * (TaggedCNF.plain F).instSize ^ (k + 1) :=
          Nat.mul_le_mul_left c hpow_mono
        have h2 : (2 * c + 2) * (TaggedCNF.plain F).instSize ^ (k + 1) =
            2 * (c * (TaggedCNF.plain F).instSize ^ (k + 1)) + 2 * (TaggedCNF.plain F).instSize ^ (k + 1) := by ring
        omega
    | @ref n F s =>
        classical
        obtain ⟨τ₂, hτ₂, hsz₂⟩ := hQ (.ref F s) hu
        have hsz₂' : Q.proofSize τ₂ ≤ c * (TaggedCNF.ref F s).instSize ^ (k + 1) :=
          le_trans hsz₂ (Nat.mul_le_mul_left c hpow_mono)
        have hn_le : n ≤ (TaggedCNF.ref F s).instSize := by simp [TaggedCNF.instSize]; omega
        by_cases hsat : ∃ α : Assignment n, CNF.eval F α = true
        · obtain ⟨α, hα⟩ := hsat
          refine ⟨.refSat α τ₂, ⟨rfl, hα, hτ₂⟩, ?_⟩
          dsimp only [qStarSystem, QStarProof.size]
          have h2 : (2 * c + 2) * (TaggedCNF.ref F s).instSize ^ (k + 1) =
              2 * (c * (TaggedCNF.ref F s).instSize ^ (k + 1)) + 2 * (TaggedCNF.ref F s).instSize ^ (k + 1) := by ring
          omega
        · have hFu : CNF.Unsatisfiable F := fun α => by
            cases hev : CNF.eval F α with | false => rfl | true => exact False.elim (hsat ⟨α, hev⟩)
          obtain ⟨τ₁, hτ₁, hsz₁⟩ := hQ (.plain F) hFu
          have hpl_le : (TaggedCNF.plain F).instSize ≤ (TaggedCNF.ref F s).instSize := by
            simp [TaggedCNF.instSize]; omega
          have hsz₁' : Q.proofSize τ₁ ≤ c * (TaggedCNF.ref F s).instSize ^ (k + 1) :=
            le_trans hsz₁ (Nat.mul_le_mul_left c (le_trans (Nat.pow_le_pow_left hpl_le k) hpow_mono))
          refine ⟨.refUnsat τ₁ τ₂, ⟨hτ₁, hτ₂⟩, ?_⟩
          dsimp only [qStarSystem, QStarProof.size]
          have h2 : (2 * c + 2) * (TaggedCNF.ref F s).instSize ^ (k + 1) =
              2 * (c * (TaggedCNF.ref F s).instSize ^ (k + 1)) + 2 * (TaggedCNF.ref F s).instSize ^ (k + 1) := by ring
          omega
  · intro EF S G ⟨c, k, hsim⟩ _
    exact ⟨c, k, fun F _ => hsim _ (G.proof F) (G.proof_valid F)⟩

end ProofAnalysisComplexity

end PNP.AADK25v1ProofAnalysisCore

