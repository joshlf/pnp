/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BussFormulaPebblingCore
import PNP.ConstructiveKarpLipton
import PNP.ProofAutomatabilityCore
import PNP.MultiplexorAndKRWToPNotInNC1

/-!
# `NC¹`-Completeness of `BFVP`, `P`-Completeness of `CVP`, and `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹`

This module formalizes the completeness and reducibility architecture connecting Buss's (1987)
`BFVP ∈ ALOGTIME` algorithm, Ruzzo's (1981) `ALOGTIME = NC¹` characterization, Ladner's (1975)
`P`-completeness of the Circuit Value Problem (`CVP`), Buss–Cook–Gupta–Ramachandran's (1992)
`NC¹`-completeness of `BFVP`, and the Karchmer–Raz–Wigderson (`KRW`) non-reducibility barrier:

## Main Components

1. **Bit-Projection (`AC⁰`/`DLOGTIME`) and `NC¹` Many-One Reducibility (`ProjReduces`, `NC1Reduces`):**
   - `BitProj` represents literal/constant bit projections (`const`, `bit`, `negBit`), inducing
     polynomial-length projection reductions `ProjReduces L₁ L₂` and polynomial-length
     `NC1Witnessable` reductions `NC1Reduces L₁ L₂`.
   - Proves `projReduces_to_nc1Reduces`, reflexivity and transitivity for both reducibilities, and
     downward closure of `InNC1` and `InAlogtime` under `NC1Reduces` (`inNC1_of_nc1Reduces`,
     `inAlogtime_of_nc1Reduces`) via formula substitution `NC1Formula.subst`.
2. **Canonical Complete-Binary-Tree `BFVP` (`bfvpWord`) and Unconditional `NC¹`-Completeness:**
   - Encodes ground Boolean formulas as length-`3 · 2^h - 2` complete binary trees with 2-bit
     internal opcodes (`AND`, `OR`, `NOT`, `ID`) and 1-bit Boolean leaves, decoded into
     `BoolFormula` by `decodeTreeFormula` with exact agreement `bfvpEvalGround_decodeTreeFormula`.
   - Proves `bfvpWord_in_nc1` and `bfvpWord_in_alogtime` (explicit depth `≤ 5 * Nat.log2 (n + 2)`,
     size `≤ 12 * (n + 2)^3`), `nc1_reduces_to_bfvp` (every `L ∈ InNC1` reduces to `bfvpWord` by a
     pure bit projection via De Morgan normal form `compileNC1ToTreeProj`),
     `unbalanced_formula_to_bfvpWord` (compiling arbitrary unbalanced `BoolFormula` via
     `bussToNC1Formula`), and the combined theorem `bfvp_is_nc1_complete`.
3. **Circuit Value Problem (`cvpWord`), `CVP ∈ P`, `P`-Hardness, and the 4-Way Collapse:**
   - Defines topologically ordered ground Boolean circuits `CVPGate` (`const`, `neg`, `andGate`,
     `orGate`), self-delimiting `pairWord`-list encoding `encodeCVP`, and total polynomial-time
     evaluator `cvpWord`.
   - Proves `cvp_in_BM_P : InBM_P cvpWord` via `CorePolyTimeFn` (`PNP.HeytingFPBinaryBridge`),
     linear-size compilation `boolFormula_to_cvp`, `bfvp_reduces_to_cvp : ProjReduces bfvpWord cvpWord`,
     `inNC1_implies_inPPoly`, and `inPPoly_reduces_to_cvp` / `inBM_P_reduces_to_cvp`.
   - Establishes the unconditional 4-way collapse `cvp_reduces_to_bfvp_iff_p_eq_nc1`:
     `ProjReduces cvpWord bfvpWord ↔ NC1Reduces cvpWord bfvpWord ↔ (∀ L, InBM_P L → InNC1 L) ↔
     (∀ L, InPPoly L → InNC1 L)`.
   - Connects directly to `PNP.MultiplexorAndKRWToPNotInNC1`: under `KRWConjecture`, `CVP` does
     not `NC¹`-reduce (nor projection-reduce) to `BFVP` (`krw_implies_cvp_not_reduces_to_bfvp`).

## Attribution & Scope

Builds on Buss (*STOC 1987*), Ruzzo (*JCSS* 1981), Ladner (*SIGACT News* 1975), and
Buss–Cook–Gupta–Ramachandran (*SICOMP* 1992), and anchors into `PNP.AlogtimeAndBFVPCore`,
`PNP.BussFormulaPebblingCore`, `PNP.ConstructiveKarpLipton`, `PNP.ProofAutomatabilityCore`,
and `PNP.MultiplexorAndKRWToPNotInNC1`.

All proofs rely solely on Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.AlogtimeAndBFVP

open PNP.BussFormulaPebbling (nat_log2_poly_le bussToNC1Formula
  buss_unbalanced_formula_to_log_depth_circuit)
open PNP.OracleCircuit (Word lookup)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1 NC1Witnessable InUniformNC1 InBM_P
  bmPolyTimeFn_singleton_iff_inBM_P)
open PNP.VLVNLSecondOrder (NC2Gate NC2Circuit)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure ComputesSlice InPPoly inP_implies_inPPoly
  wordsOfLen mem_wordsOfLen_iff)
open PNP.ProofAutomatabilityCore (bmDecider_to_inP core_reverse_of)
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length fstWord_pairWord
  sndWord_pairWord sndWord_length_le)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_tailW_of
  core_fst_of core_snd core_snd_of core_comp core_pair core_append core_ite core_iteBool
  core_headBit core_isNil_of core_loopBits_bounded corePolyTimeFn_iff_bmPolyTimeFn)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture krwIteratedTarget krwIteratedTarget_in_BM_P
  krw_conjecture_implies_P_not_subseteq_NC1)

/-! ## Section 1: Bit-Projection and `NC¹` Many-One Reducibility -/

/-- A single bit-projection instruction: constant bit, positive input bit, or negated input bit. -/
inductive BitProj : Type where
  | const (b : Bool) : BitProj
  | bit (idx : Nat) : BitProj
  | negBit (idx : Nat) : BitProj
  deriving DecidableEq, Repr

/-- Evaluate a `BitProj` on an input word `x`. -/
def BitProj.eval (x : Word) : BitProj → Bool
  | .const b => b
  | .bit idx => lookup x idx
  | .negBit idx => !(lookup x idx)

/-- Check that a `BitProj` only reads bit indices `< n`. -/
def BitProj.valid (n : Nat) : BitProj → Bool
  | .const _ => true
  | .bit idx => decide (idx < n)
  | .negBit idx => decide (idx < n)

/-- Negate a `BitProj` syntactically. -/
def BitProj.neg : BitProj → BitProj
  | .const b => .const (!b)
  | .bit idx => .negBit idx
  | .negBit idx => .bit idx

/-- Evaluation of `BitProj.neg`. -/
@[simp] theorem BitProj.eval_neg (x : Word) : ∀ p : BitProj, p.neg.eval x = !(p.eval x)
  | .const _ => rfl
  | .bit _ => rfl
  | .negBit _ => by simp [BitProj.neg, BitProj.eval]

/-- Validity of `BitProj.neg`. -/
@[simp] theorem BitProj.valid_neg (n : Nat) : ∀ p : BitProj, p.neg.valid n = p.valid n
  | .const _ | .bit _ | .negBit _ => rfl

/-- Translate a `BitProj` into an equivalent depth-`0` `NC1Formula`. -/
def BitProj.toNC1 : BitProj → NC1Formula
  | .const b => .const b
  | .bit idx => .input idx
  | .negBit idx => .neg (.input idx)

/-- Semantic equivalence of `BitProj.toNC1`. -/
@[simp] theorem BitProj.eval_toNC1 (x : Word) : ∀ p : BitProj, p.toNC1.eval x = p.eval x
  | .const _ | .bit _ | .negBit _ => rfl

/-- Validity preservation of `BitProj.toNC1`. -/
@[simp] theorem BitProj.valid_toNC1 (n : Nat) : ∀ p : BitProj, p.toNC1.valid n = p.valid n
  | .const _ | .bit _ | .negBit _ => rfl

/-- `BitProj.toNC1` always has binary depth `0`. -/
@[simp] theorem BitProj.depth_toNC1 : ∀ p : BitProj, p.toNC1.depth = 0
  | .const _ | .bit _ | .negBit _ => rfl

/-- `BitProj.toNC1` has size at most `2`. -/
theorem BitProj.size_toNC1_le : ∀ p : BitProj, p.toNC1.size ≤ 2
  | .const _ | .bit _ => Nat.le_succ 1
  | .negBit _ => Nat.le_refl 2

/-- Evaluate a list of bit projections on input word `x`. -/
def evalProjList (ps : List BitProj) (x : Word) : Word :=
  ps.map (·.eval x)

/-- `evalProjList` preserves list length. -/
@[simp] theorem evalProjList_length (ps : List BitProj) (x : Word) :
    (evalProjList ps x).length = ps.length :=
  List.length_map _

/-- `evalProjList` distributes over list append. -/
@[simp] theorem evalProjList_append (ps qs : List BitProj) (x : Word) :
    evalProjList (ps ++ qs) x = evalProjList ps x ++ evalProjList qs x :=
  List.map_append

/-- Lookup of bit `i` in `evalProjList ps x` agrees with `(ps.getD i (.const false)).eval x`. -/
theorem lookup_evalProjList (ps : List BitProj) (x : Word) (i : Nat) :
    lookup (evalProjList ps x) i = (ps.getD i (.const false)).eval x := by
  dsimp only [lookup, evalProjList]
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases ps[i]? with
  | none => rfl
  | some p => rfl

/-- Compose a `BitProj` with a list of inner projections `ps`. -/
def BitProj.subst (ps : List BitProj) : BitProj → BitProj
  | .const b => .const b
  | .bit idx => ps.getD idx (.const false)
  | .negBit idx => (ps.getD idx (.const false)).neg

/-- Semantic correctness of `BitProj.subst`. -/
theorem BitProj.eval_subst (ps : List BitProj) (x : Word) :
    ∀ p : BitProj, (p.subst ps).eval x = p.eval (evalProjList ps x)
  | .const _ => rfl
  | .bit idx => (lookup_evalProjList ps x idx).symm
  | .negBit idx => by
      dsimp only [BitProj.subst]
      rw [BitProj.eval_neg, ← lookup_evalProjList ps x idx]
      rfl

/-- Validity preservation of `BitProj.subst`. -/
theorem BitProj.valid_subst (n : Nat) (ps : List BitProj)
    (hps : ∀ q ∈ ps, q.valid n = true) :
    ∀ p : BitProj, (p.subst ps).valid n = true
  | .const _ => rfl
  | .bit idx => by
      dsimp only [BitProj.subst]
      rw [List.getD_eq_getElem?_getD]
      cases hget : ps[idx]? with
      | none => rfl
      | some q => exact hps q (List.mem_of_getElem? hget)
  | .negBit idx => by
      dsimp only [BitProj.subst]
      rw [BitProj.valid_neg, List.getD_eq_getElem?_getD]
      cases hget : ps[idx]? with
      | none => rfl
      | some q => exact hps q (List.mem_of_getElem? hget)

/-- Polynomial-length bit-projection (`AC⁰`/`DLOGTIME`-projection) many-one reducibility. -/
def ProjReduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ (A k : Nat) (P : Nat → List BitProj),
    (∀ n, (P n).length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ p ∈ P n, p.valid n = true) ∧
    (∀ x : Word, L₁ x = L₂ (evalProjList (P x.length) x))

/-- Polynomial-length `NC¹`-witnessable many-one reducibility. -/
def NC1Reduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ (f : Word → Word) (lenFn : Nat → Nat) (A k : Nat),
    (∀ n, lenFn n ≤ A * (n + 2) ^ k) ∧
    NC1Witnessable f lenFn ∧
    (∀ x : Word, L₁ x = L₂ (f x))

/-- Reflexivity of `ProjReduces`. -/
theorem projReduces_refl (L : Word → Bool) : ProjReduces L L := by
  refine ⟨1, 1, fun n => (List.range n).map BitProj.bit, fun n => ?_, fun n p hp => ?_, fun x => ?_⟩
  · simp only [List.length_map, List.length_range, Nat.one_mul, Nat.pow_one]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact decide_eq_true (List.mem_range.mp hi)
  · have hmap : evalProjList ((List.range x.length).map BitProj.bit) x = x := by
      dsimp only [evalProjList]
      rw [List.map_map]
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range, Function.comp_apply, BitProj.eval, lookup]
      have hlt : i < x.length := by simp at hi; exact hi
      simp [hlt]
    rw [hmap]

/-- Helper: bound `(A * (n + 2) ^ k + 2) ^ r` by `(A + 2) ^ r * (n + 2) ^ (k * r)`. -/
private theorem poly_comp_pow_le (A k r n : Nat) :
    (A * (n + 2) ^ k + 2) ^ r ≤ (A + 2) ^ r * (n + 2) ^ (k * r) := by
  have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  have hbase : A * (n + 2) ^ k + 2 ≤ (A + 2) * (n + 2) ^ k := by
    rw [Nat.add_mul]; omega
  calc
    (A * (n + 2) ^ k + 2) ^ r ≤ ((A + 2) * (n + 2) ^ k) ^ r := Nat.pow_le_pow_left hbase r
    _ = (A + 2) ^ r * ((n + 2) ^ k) ^ r := Nat.mul_pow (A + 2) ((n + 2) ^ k) r
    _ = (A + 2) ^ r * (n + 2) ^ (k * r) := by rw [← Nat.pow_mul]

/-- Transitivity of `ProjReduces`. -/
theorem projReduces_trans {L₁ L₂ L₃ : Word → Bool}
    (h12 : ProjReduces L₁ L₂) (h23 : ProjReduces L₂ L₃) : ProjReduces L₁ L₃ := by
  rcases h12 with ⟨A₁, k₁, P₁, hlen1, hval1, hev1⟩
  rcases h23 with ⟨A₂, k₂, P₂, hlen2, hval2, hev2⟩
  let P (n : Nat) : List BitProj := (P₂ (P₁ n).length).map (BitProj.subst (P₁ n))
  refine ⟨A₂ * (A₁ + 2) ^ k₂, k₁ * k₂, P, fun n => ?_, fun n p hp => ?_, fun x => ?_⟩
  · dsimp only [P]
    rw [List.length_map]
    calc
      (P₂ (P₁ n).length).length ≤ A₂ * ((P₁ n).length + 2) ^ k₂ := hlen2 (P₁ n).length
      _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
          Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen1 n) 2) k₂)
      _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
          Nat.mul_le_mul_left A₂ (poly_comp_pow_le A₁ k₁ k₂ n)
      _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact BitProj.valid_subst n (P₁ n) (hval1 n) q
  · rw [hev1 x, hev2 (evalProjList (P₁ x.length) x), evalProjList_length]
    have hcomp : evalProjList (P x.length) x =
        evalProjList (P₂ (P₁ x.length).length) (evalProjList (P₁ x.length) x) := by
      dsimp only [P, evalProjList]
      rw [List.map_map]
      refine List.map_congr_left fun q _ => BitProj.eval_subst (P₁ x.length) x q
    rw [hcomp]

/-- Every bit-projection reduction is an `NC¹` reduction. -/
theorem projReduces_to_nc1Reduces {L₁ L₂ : Word → Bool} (h : ProjReduces L₁ L₂) :
    NC1Reduces L₁ L₂ := by
  rcases h with ⟨A, k, P, hlen, hval, hev⟩
  refine ⟨fun x => evalProjList (P x.length) x, fun n => (P n).length, A, k, hlen,
    ⟨fun x => evalProjList_length (P x.length) x, 0, 0, 2, 0,
      fun n i => ((P n).getD i (.const false)).toNC1, fun n i _ => ?_⟩, hev⟩
  refine ⟨?_, by simp, by simp; exact BitProj.size_toNC1_le _, fun x hx => ?_⟩
  · dsimp only [NC1Formula.WellFormed]
    rw [BitProj.valid_toNC1, List.getD_eq_getElem?_getD]
    let ps := P n
    cases hget : ps[i]? with
    | none => rfl
    | some p => exact hval n p (List.mem_of_getElem? hget)
  · subst hx
    rw [BitProj.eval_toNC1, lookup_evalProjList]

/-- Substitute a family of `NC1Formula`s `G` for the input wires of an `NC1Formula`. -/
def nc1Subst (G : Nat → NC1Formula) : NC1Formula → NC1Formula
  | .const b => .const b
  | .input idx => G idx
  | .neg f => .neg (nc1Subst G f)
  | .and f₁ f₂ => .and (nc1Subst G f₁) (nc1Subst G f₂)
  | .or f₁ f₂ => .or (nc1Subst G f₁) (nc1Subst G f₂)

/-- Semantic evaluation law for `nc1Subst`. -/
theorem nc1Subst_eval (G : Nat → NC1Formula) (x y : Word) (m : Nat)
    (hG : ∀ i < m, (G i).eval x = lookup y i) :
    ∀ f : NC1Formula, f.valid m = true → (nc1Subst G f).eval x = f.eval y
  | .const _, _ => rfl
  | .input idx, hv => hG idx (of_decide_eq_true hv)
  | .neg f, hv => congrArg Bool.not (nc1Subst_eval G x y m hG f hv)
  | .and f₁ f₂, hv => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      dsimp only [nc1Subst, NC1Formula.eval]
      rw [nc1Subst_eval G x y m hG f₁ hv.1, nc1Subst_eval G x y m hG f₂ hv.2]
  | .or f₁ f₂, hv => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      dsimp only [nc1Subst, NC1Formula.eval]
      rw [nc1Subst_eval G x y m hG f₁ hv.1, nc1Subst_eval G x y m hG f₂ hv.2]

/-- Validity preservation for `nc1Subst`. -/
theorem nc1Subst_valid (G : Nat → NC1Formula) (n m : Nat)
    (hG : ∀ i < m, (G i).valid n = true) :
    ∀ f : NC1Formula, f.valid m = true → (nc1Subst G f).valid n = true
  | .const _, _ => rfl
  | .input idx, hv => hG idx (of_decide_eq_true hv)
  | .neg f, hv => nc1Subst_valid G n m hG f hv
  | .and f₁ f₂, hv => by
      dsimp only [nc1Subst]
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv ⊢
      exact ⟨nc1Subst_valid G n m hG f₁ hv.1, nc1Subst_valid G n m hG f₂ hv.2⟩
  | .or f₁ f₂, hv => by
      dsimp only [nc1Subst]
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv ⊢
      exact ⟨nc1Subst_valid G n m hG f₁ hv.1, nc1Subst_valid G n m hG f₂ hv.2⟩

/-- Depth bound for `nc1Subst`: depth adds at most the maximum input-formula depth `D`. -/
theorem nc1Subst_depth_le (G : Nat → NC1Formula) (m D : Nat)
    (hG : ∀ i < m, (G i).depth ≤ D) :
    ∀ f : NC1Formula, f.valid m = true → (nc1Subst G f).depth ≤ f.depth + D
  | .const _, _ => Nat.zero_le _
  | .input idx, hv => by
      simpa only [nc1Subst, NC1Formula.depth, Nat.zero_add] using hG idx (of_decide_eq_true hv)
  | .neg f, hv => nc1Subst_depth_le G m D hG f hv
  | .and f₁ f₂, hv => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      have h1 := nc1Subst_depth_le G m D hG f₁ hv.1
      have h2 := nc1Subst_depth_le G m D hG f₂ hv.2
      dsimp only [nc1Subst, NC1Formula.depth]; omega
  | .or f₁ f₂, hv => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      have h1 := nc1Subst_depth_le G m D hG f₁ hv.1
      have h2 := nc1Subst_depth_le G m D hG f₂ hv.2
      dsimp only [nc1Subst, NC1Formula.depth]; omega

/-- Size bound for `nc1Subst`: size scales by at most the maximum input-formula size `S ≥ 1`. -/
theorem nc1Subst_size_le (G : Nat → NC1Formula) (m S : Nat) (hS : 1 ≤ S)
    (hG : ∀ i < m, (G i).size ≤ S) :
    ∀ f : NC1Formula, f.valid m = true → (nc1Subst G f).size ≤ f.size * S
  | .const _, _ => by simpa only [nc1Subst, NC1Formula.size, Nat.one_mul] using hS
  | .input idx, hv => by
      simpa only [nc1Subst, NC1Formula.size, Nat.one_mul] using hG idx (of_decide_eq_true hv)
  | .neg f, hv => by
      have ih := nc1Subst_size_le G m S hS hG f hv
      dsimp only [nc1Subst, NC1Formula.size]
      rw [Nat.add_mul, Nat.one_mul]; omega
  | .and f₁ f₂, hv => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      have h1 := nc1Subst_size_le G m S hS hG f₁ hv.1
      have h2 := nc1Subst_size_le G m S hS hG f₂ hv.2
      dsimp only [nc1Subst, NC1Formula.size]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | .or f₁ f₂, hv => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      have h1 := nc1Subst_size_le G m S hS hG f₁ hv.1
      have h2 := nc1Subst_size_le G m S hS hG f₂ hv.2
      dsimp only [nc1Subst, NC1Formula.size]
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Helper: `Nat.log2` monotonicity for `a ≤ b`. -/
private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    exact (Nat.le_log2 hb).mpr (Nat.le_trans ((Nat.le_log2 ha).mp (Nat.le_refl _)) h)

/-- Helper: logarithmic bound on `lenFn n + 2` when `lenFn n ≤ A * (n + 2) ^ k`. -/
private theorem log2_poly_plus_two_le {len A k n : Nat} (h : len ≤ A * (n + 2) ^ k) :
    Nat.log2 (len + 2) ≤ k * Nat.log2 (n + 2) + (Nat.log2 (A + 2) + k + 1) := by
  have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
  have hle : len + 2 ≤ (A + 2) * (n + 2) ^ k := by rw [Nat.add_mul]; omega
  exact Nat.le_trans (nat_log2_mono hle) (nat_log2_poly_le (A + 2) k n)

/-- Downward closure of `InNC1` under `NC1Reduces`. -/
theorem inNC1_of_nc1Reduces {L₁ L₂ : Word → Bool}
    (hred : NC1Reduces L₁ L₂) (hL₂ : InNC1 L₂) : InNC1 L₁ := by
  rcases hred with ⟨f, lenFn, A₁, k₁, hlenB, ⟨hlenf, c₁, d₁, B₁, r₁, F₁, hF₁⟩, hevf⟩
  rcases hL₂ with ⟨c₂, d₂, B₂, r₂, F₂, hwf₂, hdep₂, hsz₂, hev₂⟩
  let S₁ (n : Nat) : Nat := (B₁ + 1) * (n + 2) ^ r₁
  refine ⟨c₂ * k₁ + c₁, c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) + d₂ + d₁,
    B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1), k₁ * r₂ + r₁,
    fun n => nc1Subst (F₁ n) (F₂ (lenFn n)), fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · exact nc1Subst_valid (F₁ n) n (lenFn n) (fun i hi => (hF₁ n i hi).1) (F₂ (lenFn n))
      (hwf₂ (lenFn n))
  · have hsub := nc1Subst_depth_le (F₁ n) (lenFn n) (c₁ * Nat.log2 (n + 2) + d₁)
      (fun i hi => (hF₁ n i hi).2.1) (F₂ (lenFn n)) (hwf₂ (lenFn n))
    have hd₂ := hdep₂ (lenFn n)
    have hlog := log2_poly_plus_two_le (hlenB n)
    have hmul : c₂ * Nat.log2 (lenFn n + 2) ≤
        c₂ * k₁ * Nat.log2 (n + 2) + c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) := by
      have := Nat.mul_le_mul_left c₂ hlog
      rwa [Nat.mul_add, ← Nat.mul_assoc] at this
    have hadd : (c₂ * k₁ + c₁) * Nat.log2 (n + 2) =
        c₂ * k₁ * Nat.log2 (n + 2) + c₁ * Nat.log2 (n + 2) := Nat.add_mul _ _ _
    dsimp only; omega
  · have hS1_pos : 1 ≤ S₁ n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hsub := nc1Subst_size_le (F₁ n) (lenFn n) (S₁ n) hS1_pos
      (fun i hi => Nat.le_trans (hF₁ n i hi).2.2.1 (by dsimp only [S₁]; rw [Nat.add_mul, Nat.one_mul]; omega))
      (F₂ (lenFn n)) (hwf₂ (lenFn n))
    have hpow : (lenFn n + 2) ^ r₂ ≤ (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) :=
      Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB n) 2) r₂)
        (poly_comp_pow_le A₁ k₁ r₂ n)
    have hF2_le : (F₂ (lenFn n)).size ≤ B₂ * (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) := by
      calc
        (F₂ (lenFn n)).size ≤ B₂ * (lenFn n + 2) ^ r₂ := hsz₂ (lenFn n)
        _ ≤ B₂ * ((A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂)) := Nat.mul_le_mul_left B₂ hpow
        _ = B₂ * (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) := (Nat.mul_assoc _ _ _).symm
    calc
      (nc1Subst (F₁ n) (F₂ (lenFn n))).size ≤ (F₂ (lenFn n)).size * S₁ n := hsub
      _ ≤ (B₂ * (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂)) * ((B₁ + 1) * (n + 2) ^ r₁) :=
          Nat.mul_le_mul_right _ hF2_le
      _ = B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1) * ((n + 2) ^ (k₁ * r₂) * (n + 2) ^ r₁) := by ac_rfl
      _ = B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1) * (n + 2) ^ (k₁ * r₂ + r₁) := by rw [← Nat.pow_add]
  · have hlenx : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    have heval := nc1Subst_eval (F₁ n) x (f x) (lenFn n)
      (fun i hi => (hF₁ n i hi).2.2.2 x hlenx) (F₂ (lenFn n)) (hwf₂ (lenFn n))
    have hfx_mem : f x ∈ wordsOfLen (lenFn n) :=
      (mem_wordsOfLen_iff (lenFn n) (f x)).mpr (by rw [hlenf x, hlenx])
    rw [heval, hev₂ (lenFn n) (f x) hfx_mem, ← hevf x]

/-- Downward closure of `InAlogtime` under `NC1Reduces`. -/
theorem inAlogtime_of_nc1Reduces {L₁ L₂ : Word → Bool}
    (hred : NC1Reduces L₁ L₂) (hL₂ : InAlogtime L₂) : InAlogtime L₁ :=
  (inAlogtime_iff_inNC1 L₁).mpr (inNC1_of_nc1Reduces hred ((inAlogtime_iff_inNC1 L₂).mp hL₂))

/-- Downward closure of `InNC1` under `ProjReduces`. -/
theorem inNC1_of_projReduces {L₁ L₂ : Word → Bool}
    (hred : ProjReduces L₁ L₂) (hL₂ : InNC1 L₂) : InNC1 L₁ :=
  inNC1_of_nc1Reduces (projReduces_to_nc1Reduces hred) hL₂

/-- Downward closure of `InAlogtime` under `ProjReduces`. -/
theorem inAlogtime_of_projReduces {L₁ L₂ : Word → Bool}
    (hred : ProjReduces L₁ L₂) (hL₂ : InAlogtime L₂) : InAlogtime L₁ :=
  inAlogtime_of_nc1Reduces (projReduces_to_nc1Reduces hred) hL₂

/-- Reflexivity of `NC1Reduces`. -/
theorem nc1Reduces_refl (L : Word → Bool) : NC1Reduces L L :=
  projReduces_to_nc1Reduces (projReduces_refl L)

/-- Transitivity of `NC1Reduces`. -/
theorem nc1Reduces_trans {L₁ L₂ L₃ : Word → Bool}
    (h12 : NC1Reduces L₁ L₂) (h23 : NC1Reduces L₂ L₃) : NC1Reduces L₁ L₃ := by
  rcases h12 with ⟨f₁, len₁, A₁, k₁, hlenB₁, ⟨hlenf₁, c₁, d₁, B₁, r₁, F₁, hF₁⟩, hev₁⟩
  rcases h23 with ⟨f₂, len₂, A₂, k₂, hlenB₂, ⟨hlenf₂, c₂, d₂, B₂, r₂, F₂, hF₂⟩, hev₂⟩
  let S₁ (n : Nat) : Nat := (B₁ + 1) * (n + 2) ^ r₁
  refine ⟨fun x => f₂ (f₁ x), fun n => len₂ (len₁ n), A₂ * (A₁ + 2) ^ k₂, k₁ * k₂,
    fun n => ?_, ⟨fun x => by rw [hlenf₂ (f₁ x), hlenf₁ x],
      c₂ * k₁ + c₁, c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) + d₂ + d₁,
      B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1), k₁ * r₂ + r₁,
      fun n i => nc1Subst (F₁ n) (F₂ (len₁ n) i), fun n i hi => ?_⟩,
    fun x => by rw [hev₁ x, hev₂ (f₁ x)]⟩
  · calc
      len₂ (len₁ n) ≤ A₂ * (len₁ n + 2) ^ k₂ := hlenB₂ (len₁ n)
      _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
          Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB₁ n) 2) k₂)
      _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
          Nat.mul_le_mul_left A₂ (poly_comp_pow_le A₁ k₁ k₂ n)
      _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
  · obtain ⟨hwf₂, hdep₂, hsz₂, hevF₂⟩ := hF₂ (len₁ n) i hi
    refine ⟨nc1Subst_valid (F₁ n) n (len₁ n) (fun j hj => (hF₁ n j hj).1) _ hwf₂,
      ?_, ?_, fun x hx => ?_⟩
    · have hsub := nc1Subst_depth_le (F₁ n) (len₁ n) (c₁ * Nat.log2 (n + 2) + d₁)
        (fun j hj => (hF₁ n j hj).2.1) _ hwf₂
      have hlog := log2_poly_plus_two_le (hlenB₁ n)
      have hmul : c₂ * Nat.log2 (len₁ n + 2) ≤
          c₂ * k₁ * Nat.log2 (n + 2) + c₂ * (Nat.log2 (A₁ + 2) + k₁ + 1) := by
        have := Nat.mul_le_mul_left c₂ hlog
        rwa [Nat.mul_add, ← Nat.mul_assoc] at this
      have hadd : (c₂ * k₁ + c₁) * Nat.log2 (n + 2) =
          c₂ * k₁ * Nat.log2 (n + 2) + c₁ * Nat.log2 (n + 2) := Nat.add_mul _ _ _
      dsimp only; omega
    · have hS1_pos : 1 ≤ S₁ n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hsub := nc1Subst_size_le (F₁ n) (len₁ n) (S₁ n) hS1_pos
        (fun j hj => Nat.le_trans (hF₁ n j hj).2.2.1 (by dsimp only [S₁]; rw [Nat.add_mul, Nat.one_mul]; omega))
        _ hwf₂
      have hpow : (len₁ n + 2) ^ r₂ ≤ (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) :=
        Nat.le_trans (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB₁ n) 2) r₂)
          (poly_comp_pow_le A₁ k₁ r₂ n)
      have hF2_le : (F₂ (len₁ n) i).size ≤ B₂ * (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) := by
        calc
          (F₂ (len₁ n) i).size ≤ B₂ * (len₁ n + 2) ^ r₂ := hsz₂
          _ ≤ B₂ * ((A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂)) := Nat.mul_le_mul_left B₂ hpow
          _ = B₂ * (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂) := (Nat.mul_assoc _ _ _).symm
      calc
        (nc1Subst (F₁ n) (F₂ (len₁ n) i)).size ≤ (F₂ (len₁ n) i).size * S₁ n := hsub
        _ ≤ (B₂ * (A₁ + 2) ^ r₂ * (n + 2) ^ (k₁ * r₂)) * ((B₁ + 1) * (n + 2) ^ r₁) :=
            Nat.mul_le_mul_right _ hF2_le
        _ = B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1) * ((n + 2) ^ (k₁ * r₂) * (n + 2) ^ r₁) := by ac_rfl
        _ = B₂ * (A₁ + 2) ^ r₂ * (B₁ + 1) * (n + 2) ^ (k₁ * r₂ + r₁) := by rw [← Nat.pow_add]
    · have heval := nc1Subst_eval (F₁ n) x (f₁ x) (len₁ n)
        (fun j hj => (hF₁ n j hj).2.2.2 x hx) _ hwf₂
      rw [heval, hevF₂ (f₁ x) (by rw [hlenf₁ x, hx])]

/-! ## Section 2: Canonical `BFVP` Language and Unconditional `NC¹`-Completeness -/

/-- Exact bit-length `3 * 2 ^ h - 2` of a height-`h` complete-binary-tree formula encoding. -/
def treeBits : Nat → Nat
  | 0 => 1
  | h + 1 => 2 + 2 * treeBits h

/-- Closed-form identity `treeBits h + 2 = 3 * 2 ^ h`. -/
theorem treeBits_add_two : ∀ h : Nat, treeBits h + 2 = 3 * 2 ^ h
  | 0 => rfl
  | h + 1 => by
      have ih := treeBits_add_two h
      dsimp only [treeBits]
      rw [Nat.pow_succ]; omega

/-- Positivity of `treeBits h`. -/
theorem treeBits_pos (h : Nat) : 1 ≤ treeBits h := by
  have := treeBits_add_two h
  have := Nat.pow_pos (a := 2) (n := h) (by decide)
  omega

/-- Unique candidate height recovered from word length `n`. -/
def bfvpHeight (n : Nat) : Nat :=
  Nat.log2 ((n + 2) / 3)

/-- `bfvpHeight (treeBits h) = h` for every height `h`. -/
@[simp] theorem bfvpHeight_treeBits (h : Nat) : bfvpHeight (treeBits h) = h := by
  dsimp only [bfvpHeight]
  rw [treeBits_add_two h, Nat.mul_div_right (2 ^ h) (by decide : 0 < 3), Nat.log2_two_pow]

/-- Apply a 2-bit internal-node opcode `(o0, o1)` to child values `(vL, vR)`:
`00 ↦ AND`, `01 ↦ OR`, `10 ↦ NOT vL`, `11 ↦ ID vL`. -/
def applyTreeOp (o0 o1 vL vR : Bool) : Bool :=
  if o0 then
    if o1 then vL else !vL
  else
    if o1 then (vL || vR) else (vL && vR)

/-- Evaluate a height-`h` complete-binary-tree ground Boolean formula stored in `w` at bit offset `off`. -/
def evalTreeBits : Nat → Word → Nat → Bool
  | 0, w, off => lookup w off
  | h + 1, w, off =>
      applyTreeOp (lookup w off) (lookup w (off + 1))
        (evalTreeBits h w (off + 2))
        (evalTreeBits h w (off + 2 + treeBits h))

/-- Decode a height-`h` complete-binary-tree slice of `w` starting at `off` into a ground `BoolFormula`. -/
def decodeTreeFormula : Nat → Word → Nat → BoolFormula
  | 0, w, off => .const (lookup w off)
  | h + 1, w, off =>
      let fL := decodeTreeFormula h w (off + 2)
      let fR := decodeTreeFormula h w (off + 2 + treeBits h)
      if lookup w off then
        if lookup w (off + 1) then fL else .not fL
      else
        if lookup w (off + 1) then .or fL fR else .and fL fR

/-- `decodeTreeFormula` always produces a ground (variable-free) `BoolFormula`. -/
theorem decodeTreeFormula_isGround : ∀ (h : Nat) (w : Word) (off : Nat),
    (decodeTreeFormula h w off).isGround = true
  | 0, _, _ => rfl
  | h + 1, w, off => by
      dsimp only [decodeTreeFormula]
      cases lookup w off <;> cases lookup w (off + 1) <;>
        simp [BoolFormula.isGround, decodeTreeFormula_isGround]

/-- Exact semantic agreement between `bfvpEvalGround (decodeTreeFormula h w off)` and `evalTreeBits h w off`. -/
theorem bfvpEvalGround_decodeTreeFormula : ∀ (h : Nat) (w : Word) (off : Nat),
    bfvpEvalGround (decodeTreeFormula h w off) = evalTreeBits h w off
  | 0, _, _ => rfl
  | h + 1, w, off => by
      dsimp only [decodeTreeFormula, evalTreeBits, applyTreeOp]
      cases lookup w off <;> cases lookup w (off + 1) <;>
        simp [bfvpEvalGround, bfvpEval, ← bfvpEvalGround_decodeTreeFormula]

/-- Slice congruence for `evalTreeBits`: depends only on bits `[off, off + treeBits h)`. -/
theorem evalTreeBits_congr : ∀ (h : Nat) (w₁ w₂ : Word) (off₁ off₂ : Nat),
    (∀ k < treeBits h, lookup w₁ (off₁ + k) = lookup w₂ (off₂ + k)) →
    evalTreeBits h w₁ off₁ = evalTreeBits h w₂ off₂
  | 0, w₁, w₂, off₁, off₂, hEq => by
      simpa only [evalTreeBits, Nat.add_zero] using hEq 0 (by decide)
  | h + 1, w₁, w₂, off₁, off₂, hEq => by
      dsimp only [evalTreeBits]
      have h0 : lookup w₁ off₁ = lookup w₂ off₂ := by
        simpa only [Nat.add_zero] using hEq 0 (by dsimp only [treeBits]; omega)
      have h1 : lookup w₁ (off₁ + 1) = lookup w₂ (off₂ + 1) :=
        hEq 1 (by dsimp only [treeBits]; omega)
      have hL : evalTreeBits h w₁ (off₁ + 2) = evalTreeBits h w₂ (off₂ + 2) :=
        evalTreeBits_congr h w₁ w₂ (off₁ + 2) (off₂ + 2) fun k hk => by
          simpa only [Nat.add_assoc] using hEq (2 + k) (by dsimp only [treeBits]; omega)
      have hR : evalTreeBits h w₁ (off₁ + 2 + treeBits h) =
          evalTreeBits h w₂ (off₂ + 2 + treeBits h) :=
        evalTreeBits_congr h w₁ w₂ (off₁ + 2 + treeBits h) (off₂ + 2 + treeBits h) fun k hk => by
          simpa only [Nat.add_assoc] using hEq (2 + treeBits h + k) (by dsimp only [treeBits]; omega)
      rw [h0, h1, hL, hR]

/-- Evaluation law for a single internal node `[o0, o1] ++ wL ++ wR` when `wL.length = treeBits h`. -/
theorem evalTreeBits_node (h : Nat) (o0 o1 : Bool) (wL wR : Word) (hL : wL.length = treeBits h) :
    evalTreeBits (h + 1) ([o0, o1] ++ wL ++ wR) 0 =
      applyTreeOp o0 o1 (evalTreeBits h wL 0) (evalTreeBits h wR 0) := by
  let w := [o0, o1] ++ wL ++ wR
  change evalTreeBits (h + 1) w 0 = applyTreeOp o0 o1 (evalTreeBits h wL 0) (evalTreeBits h wR 0)
  dsimp only [evalTreeBits]
  simp only [Nat.zero_add]
  have hb0 : lookup w 0 = o0 := rfl
  have hb1 : lookup w 1 = o1 := rfl
  have hEvL : evalTreeBits h w 2 = evalTreeBits h wL 0 :=
    evalTreeBits_congr h w wL 2 0 fun k hk => by
      dsimp only [lookup]
      have hidx : w[2 + k]? = wL[k]? := by
        dsimp only [w]
        rw [List.append_assoc, List.getElem?_append_right (by simp),
          List.length_cons, List.length_singleton, Nat.add_sub_cancel_left,
          List.getElem?_append_left (by omega)]
      simp only [hidx, Nat.zero_add]
  have hEvR : evalTreeBits h w (2 + treeBits h) = evalTreeBits h wR 0 :=
    evalTreeBits_congr h w wR (2 + treeBits h) 0 fun k _ => by
      dsimp only [lookup]
      have hlen2 : ([o0, o1] ++ wL).length = 2 + treeBits h := by simp [hL]; omega
      have hidx : w[2 + treeBits h + k]? = wR[k]? := by
        dsimp only [w]
        rw [List.getElem?_append_right (by omega), hlen2, Nat.add_sub_cancel_left]
      simp only [hidx, Nat.zero_add]
  rw [hb0, hb1, hEvL, hEvR]

/-- Canonical Boolean Formula Value Problem (`BFVP`) language over complete-binary-tree ground
formulas: accepts `w` iff `w.length = treeBits h` and `decodeTreeFormula h w 0` evaluates to `true`. -/
def bfvpWord (w : Word) : Bool :=
  let h := bfvpHeight w.length
  if treeBits h == w.length then evalTreeBits h w 0 else false

/-- `bfvpWord` agrees with `bfvpEvalGround (decodeTreeFormula h w 0)` on every length-`treeBits h` word. -/
theorem bfvpWord_eq_ground_eval (h : Nat) (w : Word) (hlen : w.length = treeBits h) :
    bfvpWord w = bfvpEvalGround (decodeTreeFormula h w 0) := by
  dsimp only [bfvpWord]
  simp only [hlen, bfvpHeight_treeBits, beq_self_eq_true, ↓reduceIte, bfvpEvalGround_decodeTreeFormula]

/-- 2-to-1 `NC1Formula` multiplexer `if s then t else f`. -/
def nc1Mux (s t f : NC1Formula) : NC1Formula :=
  .or (.and s t) (.and (.neg s) f)

/-- Explicit `O(h)`-depth, `O(8^h)`-size `NC1Formula` evaluating `evalTreeBits h w off`. -/
def evalTreeNC1 : Nat → Nat → NC1Formula
  | 0, off => .input off
  | h + 1, off =>
      let fL := evalTreeNC1 h (off + 2)
      let fR := evalTreeNC1 h (off + 2 + treeBits h)
      let partT := nc1Mux (.input (off + 1)) fL (.neg fL)
      let partF := nc1Mux (.input (off + 1)) (.or fL fR) (.and fL fR)
      nc1Mux (.input off) partT partF

/-- Semantic correctness of `evalTreeNC1`. -/
theorem eval_evalTreeNC1 : ∀ (h off : Nat) (w : Word),
    (evalTreeNC1 h off).eval w = evalTreeBits h w off
  | 0, _, _ => rfl
  | h + 1, off, w => by
      dsimp only [evalTreeNC1, nc1Mux, NC1Formula.eval, evalTreeBits, applyTreeOp]
      rw [eval_evalTreeNC1 h (off + 2) w, eval_evalTreeNC1 h (off + 2 + treeBits h) w]
      cases lookup w off <;> cases lookup w (off + 1) <;> simp

/-- Input-index validity of `evalTreeNC1`. -/
theorem valid_evalTreeNC1 (n : Nat) : ∀ (h off : Nat),
    off + treeBits h ≤ n → (evalTreeNC1 h off).valid n = true
  | 0, off, hle => decide_eq_true (by dsimp only [treeBits] at hle; omega)
  | h + 1, off, hle => by
      dsimp only [treeBits] at hle
      have h0 : decide (off < n) = true := decide_eq_true (by omega)
      have h1 : decide (off + 1 < n) = true := decide_eq_true (by omega)
      have hL := valid_evalTreeNC1 n h (off + 2) (by omega)
      have hR := valid_evalTreeNC1 n h (off + 2 + treeBits h) (by omega)
      simp only [evalTreeNC1, nc1Mux, NC1Formula.valid, h0, h1, hL, hR, Bool.and_self]

/-- Depth bound `(evalTreeNC1 h off).depth ≤ 5 * h`. -/
theorem depth_evalTreeNC1_le : ∀ (h off : Nat), (evalTreeNC1 h off).depth ≤ 5 * h
  | 0, _ => Nat.le_refl 0
  | h + 1, off => by
      have hL := depth_evalTreeNC1_le h (off + 2)
      have hR := depth_evalTreeNC1_le h (off + 2 + treeBits h)
      dsimp only [evalTreeNC1, nc1Mux, NC1Formula.depth]
      omega

/-- Size bound `(evalTreeNC1 h off).size ≤ 12 * 8 ^ h`. -/
theorem size_evalTreeNC1_le : ∀ (h off : Nat), (evalTreeNC1 h off).size ≤ 12 * 8 ^ h
  | 0, _ => by dsimp only [evalTreeNC1, NC1Formula.size]; decide
  | h + 1, off => by
      have hL := size_evalTreeNC1_le h (off + 2)
      have hR := size_evalTreeNC1_le h (off + 2 + treeBits h)
      have hp : 1 ≤ 8 ^ h := Nat.pow_pos (by decide)
      dsimp only [evalTreeNC1, nc1Mux, NC1Formula.size]
      rw [Nat.pow_succ]; omega

/-- Upper bound: `bfvpWord` lies in `InNC1` (depth `≤ 5 * log₂(n + 2)`, size `≤ 12 * (n + 2)^3`). -/
theorem bfvpWord_in_nc1 : InNC1 bfvpWord := by
  refine ⟨5, 0, 12, 3, fun n =>
    if treeBits (bfvpHeight n) == n then evalTreeNC1 (bfvpHeight n) 0 else .const false,
    fun n => ?_, fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · if hEq : (treeBits (bfvpHeight n) == n) = true then
      simp only [hEq, ↓reduceIte, NC1Formula.WellFormed]
      exact valid_evalTreeNC1 n (bfvpHeight n) 0 (by have := eq_of_beq hEq; omega)
    else
      simp only [hEq]; rfl
  · if hEq : (treeBits (bfvpHeight n) == n) = true then
      simp only [hEq, ↓reduceIte, Nat.add_zero]
      have hteq : treeBits (bfvpHeight n) = n := eq_of_beq hEq
      have hpow : 2 ^ bfvpHeight n ≤ n + 2 := by
        have := treeBits_add_two (bfvpHeight n); omega
      have hlog : bfvpHeight n ≤ Nat.log2 (n + 2) :=
        (Nat.le_log2 (by omega)).mpr hpow
      exact Nat.le_trans (depth_evalTreeNC1_le (bfvpHeight n) 0) (Nat.mul_le_mul_left 5 hlog)
    else
      simp only [hEq]; exact Nat.zero_le _
  · if hEq : (treeBits (bfvpHeight n) == n) = true then
      simp only [hEq, ↓reduceIte]
      have hteq : treeBits (bfvpHeight n) = n := eq_of_beq hEq
      have hpow : 2 ^ bfvpHeight n ≤ n + 2 := by
        have := treeBits_add_two (bfvpHeight n); omega
      have h8 : 8 ^ bfvpHeight n = (2 ^ bfvpHeight n) ^ 3 := by
        rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      calc
        (evalTreeNC1 (bfvpHeight n) 0).size ≤ 12 * 8 ^ bfvpHeight n :=
          size_evalTreeNC1_le (bfvpHeight n) 0
        _ = 12 * (2 ^ bfvpHeight n) ^ 3 := by rw [h8]
        _ ≤ 12 * (n + 2) ^ 3 := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hpow 3)
    else
      simp only [hEq, Bool.false_eq_true, ↓reduceIte, NC1Formula.size]
      have : 1 ≤ (n + 2) ^ 3 := Nat.pow_pos (by omega)
      omega
  · have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    dsimp only [bfvpWord]
    rw [hlen]
    if hEq : (treeBits (bfvpHeight n) == n) = true then
      simp only [hEq, ↓reduceIte, eval_evalTreeNC1]
    else
      simp only [hEq]; rfl

/-- Upper bound: `bfvpWord` lies in `InAlogtime`. -/
theorem bfvpWord_in_alogtime : InAlogtime bfvpWord :=
  (inAlogtime_iff_inNC1 bfvpWord).mpr bfvpWord_in_nc1

/-- Pad a single leaf `BitProj` into a height-`h` complete binary tree via `ID` (`true, true`) nodes. -/
def padLeafProj : Nat → BitProj → List BitProj
  | 0, p => [p]
  | h + 1, p =>
      [.const true, .const true] ++ padLeafProj h p ++ List.replicate (treeBits h) (.const false)

/-- Exact length `treeBits h` of `padLeafProj h p`. -/
@[simp] theorem padLeafProj_length : ∀ (h : Nat) (p : BitProj), (padLeafProj h p).length = treeBits h
  | 0, _ => rfl
  | h + 1, p => by
      simp only [padLeafProj, treeBits, List.length_append, List.length_cons, List.length_nil,
        List.length_replicate, padLeafProj_length h p]
      omega

/-- Validity of `padLeafProj h p`. -/
theorem padLeafProj_valid (n : Nat) : ∀ (h : Nat) (p : BitProj),
    p.valid n = true → ∀ q ∈ padLeafProj h p, q.valid n = true
  | 0, p, hp, q, hq => by
      simp only [padLeafProj, List.mem_singleton] at hq
      subst hq; exact hp
  | h + 1, p, hp, q, hq => by
      simp only [padLeafProj, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
        List.mem_replicate] at hq
      rcases hq with ((rfl | rfl) | hq) | ⟨_, rfl⟩
      · rfl
      · rfl
      · exact padLeafProj_valid n h p hp q hq
      · rfl

/-- Semantic evaluation of `padLeafProj h p`: evaluates identically to `p.eval x`. -/
theorem padLeafProj_eval : ∀ (h : Nat) (p : BitProj) (x : Word),
    evalTreeBits h (evalProjList (padLeafProj h p) x) 0 = p.eval x
  | 0, p, x => rfl
  | h + 1, p, x => by
      dsimp only [padLeafProj]
      rw [evalProjList_append, evalProjList_append]
      have hhdr : evalProjList [.const true, .const true] x = [true, true] := rfl
      rw [hhdr, evalTreeBits_node h true true _ _ (by rw [evalProjList_length, padLeafProj_length])]
      dsimp only [applyTreeOp]
      exact padLeafProj_eval h p x

/-- Compile any `NC1Formula` (with polarity `neg : Bool`) of binary depth `≤ h` into a height-`h`
complete-binary-tree `List BitProj` using De Morgan normal form so negations consume zero height. -/
def compileNC1ToTreeProj : NC1Formula → Bool → Nat → List BitProj
  | .const b, neg, h => padLeafProj h (.const (xor b neg))
  | .input idx, neg, h => padLeafProj h (if neg then .negBit idx else .bit idx)
  | .neg f, neg, h => compileNC1ToTreeProj f (!neg) h
  | .and f₁ f₂, neg, h =>
      match h with
      | 0 => [.const false]
      | h' + 1 =>
          [.const false, .const neg] ++
            compileNC1ToTreeProj f₁ neg h' ++ compileNC1ToTreeProj f₂ neg h'
  | .or f₁ f₂, neg, h =>
      match h with
      | 0 => [.const false]
      | h' + 1 =>
          [.const false, .const (!neg)] ++
            compileNC1ToTreeProj f₁ neg h' ++ compileNC1ToTreeProj f₂ neg h'

/-- Exact length `treeBits h` of `compileNC1ToTreeProj F neg h`. -/
theorem compileNC1ToTreeProj_length : ∀ (F : NC1Formula) (neg : Bool) (h : Nat),
    (compileNC1ToTreeProj F neg h).length = treeBits h
  | .const _, _, h => padLeafProj_length h _
  | .input _, _, h => padLeafProj_length h _
  | .neg f, neg, h => compileNC1ToTreeProj_length f (!neg) h
  | .and _ _, _, 0 => rfl
  | .and f₁ f₂, neg, h + 1 => by
      simp only [compileNC1ToTreeProj, treeBits, List.length_append, List.length_cons,
        List.length_nil, compileNC1ToTreeProj_length f₁ neg h, compileNC1ToTreeProj_length f₂ neg h]
      omega
  | .or _ _, _, 0 => rfl
  | .or f₁ f₂, neg, h + 1 => by
      simp only [compileNC1ToTreeProj, treeBits, List.length_append, List.length_cons,
        List.length_nil, compileNC1ToTreeProj_length f₁ neg h, compileNC1ToTreeProj_length f₂ neg h]
      omega

/-- Validity of `compileNC1ToTreeProj F neg h` whenever `F.valid n = true`. -/
theorem compileNC1ToTreeProj_valid (n : Nat) : ∀ (F : NC1Formula) (neg : Bool) (h : Nat),
    F.valid n = true → ∀ q ∈ compileNC1ToTreeProj F neg h, q.valid n = true
  | .const _, _, h, _, q, hq => padLeafProj_valid n h _ rfl q hq
  | .input idx, neg, h, hv, q, hq => by
      refine padLeafProj_valid n h _ ?_ q hq
      cases neg <;> exact hv
  | .neg f, neg, h, hv, q, hq => compileNC1ToTreeProj_valid n f (!neg) h hv q hq
  | .and _ _, _, 0, _, q, hq => by
      simp only [compileNC1ToTreeProj, List.mem_singleton] at hq; subst hq; rfl
  | .and f₁ f₂, neg, h + 1, hv, q, hq => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      simp only [compileNC1ToTreeProj, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hq
      rcases hq with ((rfl | rfl) | hq) | hq
      · rfl
      · rfl
      · exact compileNC1ToTreeProj_valid n f₁ neg h hv.1 q hq
      · exact compileNC1ToTreeProj_valid n f₂ neg h hv.2 q hq
  | .or _ _, _, 0, _, q, hq => by
      simp only [compileNC1ToTreeProj, List.mem_singleton] at hq; subst hq; rfl
  | .or f₁ f₂, neg, h + 1, hv, q, hq => by
      simp only [NC1Formula.valid, Bool.and_eq_true] at hv
      simp only [compileNC1ToTreeProj, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hq
      rcases hq with ((rfl | rfl) | hq) | hq
      · rfl
      · rfl
      · exact compileNC1ToTreeProj_valid n f₁ neg h hv.1 q hq
      · exact compileNC1ToTreeProj_valid n f₂ neg h hv.2 q hq

/-- Semantic evaluation of `compileNC1ToTreeProj F neg h` whenever `F.depth ≤ h`. -/
theorem compileNC1ToTreeProj_eval (x : Word) : ∀ (F : NC1Formula) (neg : Bool) (h : Nat),
    F.depth ≤ h →
    evalTreeBits h (evalProjList (compileNC1ToTreeProj F neg h) x) 0 = xor (F.eval x) neg
  | .const b, neg, h, _ => by
      dsimp only [compileNC1ToTreeProj, NC1Formula.eval]
      exact padLeafProj_eval h (.const (xor b neg)) x
  | .input idx, neg, h, _ => by
      dsimp only [compileNC1ToTreeProj, NC1Formula.eval]
      rw [padLeafProj_eval]
      cases neg <;> simp [BitProj.eval]
  | .neg f, neg, h, hd => by
      dsimp only [compileNC1ToTreeProj, NC1Formula.eval]
      rw [compileNC1ToTreeProj_eval x f (!neg) h hd]
      cases f.eval x <;> cases neg <;> rfl
  | .and _ _, _, 0, hd => by dsimp only [NC1Formula.depth] at hd; omega
  | .and f₁ f₂, neg, h + 1, hd => by
      dsimp only [NC1Formula.depth] at hd
      dsimp only [compileNC1ToTreeProj]
      rw [evalProjList_append, evalProjList_append]
      have hhdr : evalProjList [.const false, .const neg] x = [false, neg] := rfl
      rw [hhdr, evalTreeBits_node h false neg _ _
        (by rw [evalProjList_length, compileNC1ToTreeProj_length])]
      rw [compileNC1ToTreeProj_eval x f₁ neg h (by omega),
          compileNC1ToTreeProj_eval x f₂ neg h (by omega)]
      dsimp only [applyTreeOp, NC1Formula.eval]
      cases neg <;> cases f₁.eval x <;> cases f₂.eval x <;> rfl
  | .or _ _, _, 0, hd => by dsimp only [NC1Formula.depth] at hd; omega
  | .or f₁ f₂, neg, h + 1, hd => by
      dsimp only [NC1Formula.depth] at hd
      dsimp only [compileNC1ToTreeProj]
      rw [evalProjList_append, evalProjList_append]
      have hhdr : evalProjList [.const false, .const (!neg)] x = [false, !neg] := rfl
      rw [hhdr, evalTreeBits_node h false (!neg) _ _
        (by rw [evalProjList_length, compileNC1ToTreeProj_length])]
      rw [compileNC1ToTreeProj_eval x f₁ neg h (by omega),
          compileNC1ToTreeProj_eval x f₂ neg h (by omega)]
      dsimp only [applyTreeOp, NC1Formula.eval]
      cases neg <;> cases f₁.eval x <;> cases f₂.eval x <;> rfl

/-- Unconditional `NC¹`-hardness of `bfvpWord` under pure bit-projection reductions:
every `L ∈ InNC1` satisfies `ProjReduces L bfvpWord`. -/
theorem nc1_reduces_to_bfvp {L : Word → Bool} (hL : InNC1 L) : ProjReduces L bfvpWord := by
  rcases hL with ⟨c, d, _, _, F, hwf, hdep, _, hev⟩
  let H (n : Nat) : Nat := c * Nat.log2 (n + 2) + d
  refine ⟨3 * 2 ^ d, c, fun n => compileNC1ToTreeProj (F n) false (H n),
    fun n => ?_, fun n p hp => compileNC1ToTreeProj_valid n (F n) false (H n) (hwf n) p hp,
    fun x => ?_⟩
  · rw [compileNC1ToTreeProj_length]
    have htb : treeBits (H n) ≤ 3 * 2 ^ H n := by
      have := treeBits_add_two (H n); omega
    have hpow : 2 ^ H n ≤ 2 ^ d * (n + 2) ^ c := two_pow_log_linear_le c d n
    calc
      treeBits (H n) ≤ 3 * 2 ^ H n := htb
      _ ≤ 3 * (2 ^ d * (n + 2) ^ c) := Nat.mul_le_mul_left 3 hpow
      _ = 3 * 2 ^ d * (n + 2) ^ c := (Nat.mul_assoc _ _ _).symm
  · have hxmem : x ∈ wordsOfLen x.length := (mem_wordsOfLen_iff x.length x).mpr rfl
    rw [← hev x.length x hxmem]
    have hlen : (evalProjList (compileNC1ToTreeProj (F x.length) false (H x.length)) x).length =
        treeBits (H x.length) := by
      rw [evalProjList_length, compileNC1ToTreeProj_length]
    dsimp only [bfvpWord]
    simp only [hlen, bfvpHeight_treeBits, beq_self_eq_true, ↓reduceIte]
    rw [compileNC1ToTreeProj_eval x (F x.length) false (H x.length) (hdep x.length)]
    cases (F x.length).eval x <;> rfl

/-- Every `InAlogtime` language reduces to `bfvpWord` via a pure bit projection. -/
theorem alogtime_reduces_to_bfvp {L : Word → Bool} (hL : InAlogtime L) : ProjReduces L bfvpWord :=
  nc1_reduces_to_bfvp ((inAlogtime_iff_inNC1 L).mp hL)

/-- Buss balancing bridge to canonical `bfvpWord`: every arbitrary (even completely unbalanced)
`BoolFormula` `F` compiles to a polynomial-length `List BitProj` producing a `bfvpWord` instance
equivalent to `bfvpEvalWord · F`. -/
theorem unbalanced_formula_to_bfvpWord (F : BoolFormula) (n : Nat) (hF : F.valid n = true) :
    ∃ ps : List BitProj,
      ps.length ≤ 3072 * F.size ^ 10 ∧
      (∀ p ∈ ps, p.valid n = true) ∧
      (∀ x : Word, bfvpWord (evalProjList ps x) = bfvpEvalWord x F) := by
  let H := 10 * Nat.log2 F.size + 10
  let φ := bussToNC1Formula F
  let ps := compileNC1ToTreeProj φ false H
  have hBuss := buss_unbalanced_formula_to_log_depth_circuit n F hF
  refine ⟨ps, ?_, compileNC1ToTreeProj_valid n φ false H hBuss.2.2.2.2.2.1, fun x => ?_⟩
  · dsimp only [ps]
    rw [compileNC1ToTreeProj_length]
    have htb : treeBits H ≤ 3 * 2 ^ H := by have := treeBits_add_two H; omega
    have hpow : 2 ^ H ≤ 1024 * F.size ^ 10 := by
      have hlog : 2 ^ Nat.log2 F.size ≤ F.size :=
        (Nat.le_log2 (Nat.ne_of_gt F.size_pos)).mp (Nat.le_refl _)
      calc
        2 ^ H = (2 ^ Nat.log2 F.size) ^ 10 * 2 ^ 10 := by
          dsimp only [H]; rw [Nat.pow_add, Nat.mul_comm 10, Nat.pow_mul]
        _ ≤ F.size ^ 10 * 1024 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hlog 10)
        _ = 1024 * F.size ^ 10 := Nat.mul_comm _ _
    omega
  · have hlen : (evalProjList ps x).length = treeBits H := by
      dsimp only [ps]; rw [evalProjList_length, compileNC1ToTreeProj_length]
    dsimp only [bfvpWord]
    simp only [hlen, bfvpHeight_treeBits, beq_self_eq_true, ↓reduceIte]
    dsimp only [ps]
    rw [compileNC1ToTreeProj_eval x φ false H hBuss.2.2.2.2.2.2.1,
      hBuss.2.2.2.2.2.2.2.2 x]
    cases bfvpEvalWord x F <;> rfl

/-- Unconditional `NC¹`-completeness (and `ALOGTIME`-completeness) of `bfvpWord` under bit-projection
and `NC¹` reductions (Buss 1987; Buss–Cook–Gupta–Ramachandran 1992). -/
theorem bfvp_is_nc1_complete :
    InAlogtime bfvpWord ∧
    InNC1 bfvpWord ∧
    (∀ L : Word → Bool, InAlogtime L → ProjReduces L bfvpWord) ∧
    (∀ L : Word → Bool, InNC1 L → ProjReduces L bfvpWord) ∧
    (∀ L : Word → Bool, InNC1 L ↔ ProjReduces L bfvpWord) ∧
    (∀ L : Word → Bool, InNC1 L ↔ NC1Reduces L bfvpWord) :=
  ⟨bfvpWord_in_alogtime, bfvpWord_in_nc1,
   fun _ h => alogtime_reduces_to_bfvp h,
   fun _ h => nc1_reduces_to_bfvp h,
   fun _ => ⟨nc1_reduces_to_bfvp, fun h => inNC1_of_projReduces h bfvpWord_in_nc1⟩,
   fun _ => ⟨fun h => projReduces_to_nc1Reduces (nc1_reduces_to_bfvp h),
     fun h => inNC1_of_nc1Reduces h bfvpWord_in_nc1⟩⟩

/-! ## Section 3: Circuit Value Problem (`CVP`), `CVP ∈ P`, and `CVP ≤_{NC¹} BFVP ↔ P ⊆ NC¹` -/

/-- A single gate in a ground (input-free) Boolean circuit for the Circuit Value Problem (`CVP`). -/
inductive CVPGate : Type where
  | const (b : Bool) : CVPGate
  | neg (i : Nat) : CVPGate
  | andGate (i j : Nat) : CVPGate
  | orGate (i j : Nat) : CVPGate
  deriving DecidableEq, Repr

/-- Evaluate a `CVPGate` given the list `vals` of earlier gate values. -/
def CVPGate.eval (vals : Word) : CVPGate → Bool
  | .const b => b
  | .neg i => !(lookup vals i)
  | .andGate i j => lookup vals i && lookup vals j
  | .orGate i j => lookup vals i || lookup vals j

/-- Sequentially evaluate a list of `CVPGate`s, appending each gate's output to `vals`. -/
def evalCVPGates : List CVPGate → Word → Word
  | [], vals => vals
  | g :: gs, vals => evalCVPGates gs (vals ++ [g.eval vals])

/-- `evalCVPGates` distributes over list append. -/
theorem evalCVPGates_append (gs₁ gs₂ : List CVPGate) (vals : Word) :
    evalCVPGates (gs₁ ++ gs₂) vals = evalCVPGates gs₂ (evalCVPGates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => exact ih (vals ++ [g.eval vals])

/-- Length of `evalCVPGates gs vals`. -/
theorem evalCVPGates_length (gs : List CVPGate) (vals : Word) :
    (evalCVPGates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalCVPGates]
  | cons g gs ih =>
      simp only [evalCVPGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prefix preservation of `evalCVPGates`: earlier wire values never change when appending gates. -/
theorem evalCVPGates_lookup_mono (gs : List CVPGate) (vals : Word) {w : Nat} (hw : w < vals.length) :
    lookup (evalCVPGates gs vals) w = lookup vals w := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      have hw' : w < (vals ++ [g.eval vals]).length := by simp; omega
      rw [evalCVPGates, ih (vals ++ [g.eval vals]) hw']
      dsimp only [lookup]
      rw [List.getElem?_append_left hw]

/-- Self-delimiting `pairWord` encoding of a single `CVPGate`. Notice that `.const false` and
`.const true` have identical bit-length `8` and differ only at a single payload bit. -/
def encodeCVPGate : CVPGate → Word
  | .const b => pairWord [false, false, b] (pairWord [] [])
  | .neg i => pairWord [false, true, false] (pairWord (List.replicate i true) [])
  | .andGate i j => pairWord [true, false, false]
      (pairWord (List.replicate i true) (List.replicate j true))
  | .orGate i j => pairWord [true, true, false]
      (pairWord (List.replicate i true) (List.replicate j true))

/-- Right-nested `pairWord`-list encoding of a topologically ordered `CVP` circuit. -/
def encodeCVP : List CVPGate → Word
  | [] => []
  | g :: gs => pairWord (encodeCVPGate g) (encodeCVP gs)

/-- Every encoded `CVP` circuit has bit-length at least its gate count. -/
theorem length_le_encodeCVP : ∀ gs : List CVPGate, gs.length ≤ (encodeCVP gs).length
  | [] => Nat.le_refl 0
  | g :: gs => by
      have ih := length_le_encodeCVP gs
      dsimp only [encodeCVP]
      rw [pairWord_length, List.length_cons]
      omega

/-- Helper: `(w.drop i).headD false = lookup w i`. -/
private theorem headD_drop_eq_lookup (w : Word) (i : Nat) :
    (w.drop i).headD false = lookup w i := by
  dsimp only [lookup]
  by_cases hi : i < w.length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    cases hd : w.drop i with
    | nil =>
        have hlen := congrArg List.length hd
        rw [List.length_drop, List.length_nil] at hlen; omega
    | cons b bs =>
        let wd := w.drop i
        have h0 : wd[0]? = some b := by dsimp only [wd]; rw [hd]; rfl
        dsimp only [wd] at h0
        rw [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi] at h0
        exact Option.some.inj h0.symm
  · have hge : w.length ≤ i := Nat.le_of_not_lt hi
    rw [List.drop_eq_nil_of_le hge, List.getElem?_eq_none hge]; rfl

/-- Single transition step of the polynomial-time `CVP` evaluator over state
`acc = pairWord (pairWord fuel rem) vals`. -/
def cvpStep (acc : Word) : Word :=
  let state := fstWord acc
  let fuel := fstWord state
  let rem := sndWord state
  let vals := sndWord acc
  if fuel.isEmpty || rem.isEmpty then acc
  else
    let gate := fstWord rem
    let rem' := sndWord rem
    let op := fstWord gate
    let args := sndWord gate
    let arg1 := fstWord args
    let arg2 := sndWord args
    let b0 := op.headD false
    let b1 := op.tail.headD false
    let b2 := op.tail.tail.headD false
    let v1 := (vals.drop arg1.length).headD false
    let v2 := (vals.drop arg2.length).headD false
    let v :=
      if !b0 && !b1 then b2
      else if !b0 && b1 then !v1
      else if b0 && !b1 then (v1 && v2)
      else (v1 || v2)
    pairWord (pairWord fuel.tail rem') (vals ++ [v])

/-- Canonical Circuit Value Problem (`CVP`) language: evaluates the right-nested `pairWord`-encoded
gate list in `u` for up to `u.length` steps and returns the last gate's Boolean value. -/
def cvpWord (u : Word) : Bool :=
  let init := pairWord (pairWord u u) []
  let final := u.foldl (fun acc _ => cvpStep acc) init
  (sndWord final).reverse.headD false

private theorem pairWord_isEmpty_eq_false (x y : Word) : (pairWord x y).isEmpty = false := by
  have hpos : 0 < (pairWord x y).length := by rw [pairWord_length]; omega
  cases hp : pairWord x y with
  | nil => rw [hp] at hpos; cases hpos
  | cons _ _ => rfl

/-- Single-gate transition law of `cvpStep` on a valid encoded gate list `g :: gs`. -/
private theorem cvpStep_encodeCVP_cons (fb : Bool) (ft : Word) (g : CVPGate)
    (gs : List CVPGate) (vals : Word) :
    cvpStep (pairWord (pairWord (fb :: ft) (encodeCVP (g :: gs))) vals) =
      pairWord (pairWord ft (encodeCVP gs)) (vals ++ [g.eval vals]) := by
  dsimp only [cvpStep, encodeCVP]
  simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, pairWord_isEmpty_eq_false,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
  cases g with
  | const b =>
      simp only [encodeCVPGate, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
        List.tail_cons, CVPGate.eval]; rfl
  | neg i =>
      simp only [encodeCVPGate, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
        List.tail_cons, List.length_replicate, headD_drop_eq_lookup, CVPGate.eval]; rfl
  | andGate i j =>
      simp only [encodeCVPGate, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
        List.tail_cons, List.length_replicate, headD_drop_eq_lookup, CVPGate.eval]; rfl
  | orGate i j =>
      simp only [encodeCVPGate, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
        List.tail_cons, List.length_replicate, headD_drop_eq_lookup, CVPGate.eval]; rfl

/-- Stationary law of `cvpStep` once the remaining gate list is empty. -/
private theorem cvpStep_nil_rem (fuel vals : Word) :
    cvpStep (pairWord (pairWord fuel []) vals) = pairWord (pairWord fuel []) vals := by
  dsimp only [cvpStep]
  rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
  simp only [List.isEmpty_nil, Bool.or_true, ↓reduceIte]

/-- Multi-step fold law for `cvpStep` on `encodeCVP gs` whenever enough fuel and steps remain. -/
private theorem cvpStep_foldl_encodeCVP :
    ∀ (steps : Word) (fuel : Word) (gs : List CVPGate) (vals : Word),
      gs.length ≤ steps.length → gs.length ≤ fuel.length →
      sndWord (steps.foldl (fun acc _ => cvpStep acc)
        (pairWord (pairWord fuel (encodeCVP gs)) vals)) = evalCVPGates gs vals
  | [], fuel, gs, vals, hst, _ => by
      cases gs with
      | nil => simp [evalCVPGates]
      | cons _ _ => simp at hst
  | _ :: steps, fuel, [], vals, _, _ => by
      rw [List.foldl_cons]
      have h0 : encodeCVP [] = [] := rfl
      rw [h0, cvpStep_nil_rem]
      exact cvpStep_foldl_encodeCVP steps fuel [] vals (Nat.zero_le _) (Nat.zero_le _)
  | _ :: steps, fuel, g :: gs, vals, hst, hfl => by
      cases fuel with
      | nil => simp at hfl
      | cons fb ft =>
          rw [List.foldl_cons, cvpStep_encodeCVP_cons]
          exact cvpStep_foldl_encodeCVP steps ft gs (vals ++ [g.eval vals])
            (by simp at hst; omega) (by simp at hfl; omega)

/-- Exact semantic specification of `cvpWord` on any `encodeCVP gs`: returns the value of the
last gate in `evalCVPGates gs []`. -/
theorem cvpWord_encodeCVP (gs : List CVPGate) :
    cvpWord (encodeCVP gs) = (evalCVPGates gs []).reverse.headD false := by
  dsimp only [cvpWord]
  rw [cvpStep_foldl_encodeCVP (encodeCVP gs) (encodeCVP gs) gs []
    (length_le_encodeCVP gs) (length_le_encodeCVP gs)]

/-- Corollary: when the last gate is `.andGate out out`, `cvpWord` reads wire `out` directly. -/
theorem cvpWord_encodeCVP_output (gs : List CVPGate) (out : Nat) :
    cvpWord (encodeCVP (gs ++ [.andGate out out])) = lookup (evalCVPGates gs []) out := by
  rw [cvpWord_encodeCVP, evalCVPGates_append]
  dsimp only [evalCVPGates, CVPGate.eval]
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.headD_cons,
    Bool.and_self]

/-! ### 3.1: `CVP ∈ P` via `CorePolyTimeFn` (`cvp_in_BM_P`) -/

private theorem core_headBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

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

/-- `cvpStep` is polynomial-time computable in `CorePolyTimeFn`. -/
private theorem core_cvpStep :
    CorePolyTimeFn (fun p : Word => cvpStep (fstWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstate := core_fst_of hacc
  have hfuel := core_fst_of hstate
  have hrem := core_snd_of hstate
  have hvals := core_snd_of hacc
  have hgate := core_fst_of hrem
  have hrem' := core_snd_of hrem
  have hop := core_fst_of hgate
  have hargs := core_snd_of hgate
  have harg1 := core_fst_of hargs
  have harg2 := core_snd_of hargs
  have hb0 := core_headBool hop
  have hb1 := core_headBool (core_tailW_of hop)
  have hb2 := core_headBool (core_tailW_of (core_tailW_of hop))
  have hv1 := core_headBool (core_drop hvals harg1)
  have hv2 := core_headBool (core_drop hvals harg2)
  have hstop := core_orBool (core_isNil_of hfuel) (core_isNil_of hrem)
  have hc00 := core_andBool (core_notBool hb0) (core_notBool hb1)
  have hc01 := core_andBool (core_notBool hb0) hb1
  have hc10 := core_andBool hb0 (core_notBool hb1)
  have hv :=
    core_iteBool hc00 hb2
      (core_iteBool hc01 (core_notBool hv1)
        (core_iteBool hc10 (core_andBool hv1 hv2) (core_orBool hv1 hv2)))
  have hnext := core_pair (core_pair (core_tailW_of hfuel) hrem') (core_append hvals hv)
  exact (core_iteBool hstop hacc hnext).of_eq fun p => by
    dsimp only [cvpStep]
    cases (fstWord (fstWord (fstWord (sndWord p)))).isEmpty ||
      (sndWord (fstWord (fstWord (sndWord p)))).isEmpty with
    | true => rfl
    | false =>
        cases (fstWord (fstWord (sndWord (fstWord (fstWord (sndWord p)))))).headD false <;>
          cases (fstWord (fstWord (sndWord (fstWord (fstWord (sndWord p)))))).tail.headD false <;>
          rfl

/-- Unconditional upper bound: the Circuit Value Problem `cvpWord` belongs to `InBM_P` (`P`). -/
theorem cvp_in_BM_P : InBM_P cvpWord := by
  have hcore : CorePolyTimeFn (fun u => [cvpWord u]) := by
    let step : Bool → Word → Word → Word := fun _ acc _ => cvpStep acc
    have hstep : CorePolyTimeFn
        (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      core_cvpStep
    have hloop := core_loopBits_bounded core_id
      (core_pair (core_pair core_id core_id) (core_const [])) hstep
      (fun u acc => ∃ fuel rem vals,
        acc = pairWord (pairWord fuel rem) vals ∧
        fuel.length + vals.length = u.length ∧
        rem.length ≤ u.length)
      6 1
      (fun u => ⟨u, u, [], rfl, Nat.add_zero _, Nat.le_refl _⟩)
      (fun u _ acc ⟨fuel, rem, vals, hacc, hfv, hrem⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, pairWord_length, Nat.pow_one]; omega, ?_⟩
        dsimp only [step, cvpStep]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        cases hcond : fuel.isEmpty || rem.isEmpty with
        | true =>
            simp only [↓reduceIte]
            exact ⟨fuel, rem, vals, rfl, hfv, hrem⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hf_ne : fuel.isEmpty = false := by
              cases hf : fuel.isEmpty <;> simp [hf] at hcond ⊢
            cases fuel with
            | nil => simp at hf_ne
            | cons _ ft =>
                refine ⟨ft, sndWord rem, _, rfl, ?_, Nat.le_trans (sndWord_length_le rem) hrem⟩
                simp only [List.length_append, List.length_singleton]
                simp only [List.length_cons] at hfv
                omega)
    exact (core_headBool (core_reverse_of (core_snd_of hloop))).of_eq fun _ => rfl
  exact (bmPolyTimeFn_singleton_iff_inBM_P cvpWord).mp ((corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore)

/-! ### 3.2: Bit-Projection Templates for `CVP`, `BFVP ≤_{proj} CVP`, & `P`-Hardness of `CVP` -/

/-- Template circuit gate allowing input reads (`.input idx`) before projection instantiation. -/
inductive CVPProjGate : Type where
  | const (b : Bool) : CVPProjGate
  | input (idx : Nat) : CVPProjGate
  | neg (i : Nat) : CVPProjGate
  | andGate (i j : Nat) : CVPProjGate
  | orGate (i j : Nat) : CVPProjGate
  deriving DecidableEq, Repr

/-- Instantiate a `CVPProjGate` on input word `x`, yielding a ground `CVPGate`. -/
def CVPProjGate.inst (x : Word) : CVPProjGate → CVPGate
  | .const b => .const b
  | .input idx => .const (lookup x idx)
  | .neg i => .neg i
  | .andGate i j => .andGate i j
  | .orGate i j => .orGate i j

/-- Check that a `CVPProjGate` only references input indices `< n`. -/
def CVPProjGate.inputValid (n : Nat) : CVPProjGate → Bool
  | .input idx => decide (idx < n)
  | _ => true

/-- Bit-projection analogue of `pairWord g rest`. -/
def projPairWord (g rest : List BitProj) : List BitProj :=
  (SATCertificate.unary g.length).map BitProj.const ++ g ++ rest

/-- Length of `projPairWord g rest`. -/
@[simp] theorem projPairWord_length (g rest : List BitProj) :
    (projPairWord g rest).length = 2 * g.length + rest.length + 1 := by
  simp only [projPairWord, List.length_append, List.length_map, SATCertificate.unary_length]
  omega

/-- Evaluation of `projPairWord g rest` equals `pairWord (evalProjList g x) (evalProjList rest x)`. -/
@[simp] theorem evalProjList_projPairWord (g rest : List BitProj) (x : Word) :
    evalProjList (projPairWord g rest) x = pairWord (evalProjList g x) (evalProjList rest x) := by
  dsimp only [projPairWord, pairWord]
  rw [evalProjList_append, evalProjList_append, evalProjList_length]
  have hu : evalProjList ((SATCertificate.unary g.length).map BitProj.const) x =
      SATCertificate.unary g.length := by
    dsimp only [evalProjList]
    rw [List.map_map]
    exact List.map_id _
  rw [hu]

/-- Validity of `projPairWord g rest`. -/
theorem projPairWord_valid (n : Nat) (g rest : List BitProj)
    (hg : ∀ p ∈ g, p.valid n = true) (hr : ∀ p ∈ rest, p.valid n = true) :
    ∀ p ∈ projPairWord g rest, p.valid n = true := by
  intro p hp
  simp only [projPairWord, List.mem_append, List.mem_map] at hp
  rcases hp with (⟨_, _, rfl⟩ | hp) | hp
  · rfl
  · exact hg p hp
  · exact hr p hp

/-- Compile a `CVPProjGate` into a `List BitProj` evaluating to `encodeCVPGate (g.inst x)`. -/
def CVPProjGate.toBitProjs : CVPProjGate → List BitProj
  | .const b => projPairWord [.const false, .const false, .const b] (projPairWord [] [])
  | .input idx => projPairWord [.const false, .const false, .bit idx] (projPairWord [] [])
  | .neg i => projPairWord [.const false, .const true, .const false]
      (projPairWord (List.replicate i (.const true)) [])
  | .andGate i j => projPairWord [.const true, .const false, .const false]
      (projPairWord (List.replicate i (.const true)) (List.replicate j (.const true)))
  | .orGate i j => projPairWord [.const true, .const true, .const false]
      (projPairWord (List.replicate i (.const true)) (List.replicate j (.const true)))

private theorem evalProjList_replicate_const (k : Nat) (b : Bool) (x : Word) :
    evalProjList (List.replicate k (.const b)) x = List.replicate k b := by
  simp [evalProjList, BitProj.eval]

/-- `evalProjList g.toBitProjs x = encodeCVPGate (g.inst x)` for every `CVPProjGate`. -/
@[simp] theorem evalProjList_cvpProjGate (g : CVPProjGate) (x : Word) :
    evalProjList g.toBitProjs x = encodeCVPGate (g.inst x) := by
  cases g <;>
    simp only [CVPProjGate.toBitProjs, CVPProjGate.inst, encodeCVPGate,
      evalProjList_projPairWord, evalProjList_replicate_const] <;>
    rfl

/-- Validity of `g.toBitProjs` whenever `g.inputValid n = true`. -/
theorem cvpProjGate_toBitProjs_valid (n : Nat) (g : CVPProjGate)
    (hg : g.inputValid n = true) : ∀ p ∈ g.toBitProjs, p.valid n = true := by
  cases g with
  | const b =>
      refine projPairWord_valid n _ _ (fun p hp => ?_) (projPairWord_valid n [] [] (by simp) (by simp))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
  | input idx =>
      refine projPairWord_valid n _ _ (fun p hp => ?_) (projPairWord_valid n [] [] (by simp) (by simp))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · rfl
      · exact hg
  | neg i =>
      refine projPairWord_valid n _ _ (fun p hp => ?_)
        (projPairWord_valid n _ [] (fun p hp => by simp only [List.mem_replicate] at hp; rw [hp.2]; rfl)
          (by simp))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl
  | andGate i j | orGate i j =>
      refine projPairWord_valid n _ _ (fun p hp => ?_)
        (projPairWord_valid n _ _
          (fun p hp => by simp only [List.mem_replicate] at hp; rw [hp.2]; rfl)
          (fun p hp => by simp only [List.mem_replicate] at hp; rw [hp.2]; rfl))
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> rfl

/-- Compile a `List CVPProjGate` into a `List BitProj` evaluating to `encodeCVP (gs.map (·.inst x))`. -/
def encodeCVPProj : List CVPProjGate → List BitProj
  | [] => []
  | g :: gs => projPairWord g.toBitProjs (encodeCVPProj gs)

/-- Exact evaluation law for `encodeCVPProj`. -/
theorem evalProjList_encodeCVPProj (gs : List CVPProjGate) (x : Word) :
    evalProjList (encodeCVPProj gs) x = encodeCVP (gs.map (·.inst x)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [encodeCVPProj, List.map_cons, encodeCVP, evalProjList_projPairWord,
        evalProjList_cvpProjGate, ih]

/-- Validity of `encodeCVPProj`. -/
theorem encodeCVPProj_valid (n : Nat) (gs : List CVPProjGate)
    (hgs : ∀ g ∈ gs, g.inputValid n = true) :
    ∀ p ∈ encodeCVPProj gs, p.valid n = true := by
  induction gs with
  | nil => simp [encodeCVPProj]
  | cons g gs ih =>
      exact projPairWord_valid n g.toBitProjs (encodeCVPProj gs)
        (cvpProjGate_toBitProjs_valid n g (hgs g (List.mem_cons_self ..)))
        (ih fun q hq => hgs q (List.mem_cons_of_mem g hq))

/-- Length bound on `encodeCVPProj gs` when every gate's bit-projection list has length `≤ K`. -/
theorem encodeCVPProj_length_le (K : Nat) : ∀ gs : List CVPProjGate,
    (∀ g ∈ gs, g.toBitProjs.length ≤ K) →
    (encodeCVPProj gs).length ≤ gs.length * (2 * K + 1)
  | [], _ => Nat.zero_le _
  | g :: gs, hK => by
      have hg := hK g (List.mem_cons_self ..)
      have ih := encodeCVPProj_length_le K gs fun q hq => hK q (List.mem_cons_of_mem g hq)
      dsimp only [encodeCVPProj]
      rw [projPairWord_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Compile an `NC1Formula` into a linear-size (`= F.size`) `List CVPProjGate` buffer. -/
def emitNC1ToCVPProj (buf : List CVPProjGate) : NC1Formula → List CVPProjGate × Nat
  | .const b => (buf ++ [.const b], buf.length)
  | .input idx => (buf ++ [.input idx], buf.length)
  | .neg f =>
      let (b1, w1) := emitNC1ToCVPProj buf f
      (b1 ++ [.neg w1], b1.length)
  | .and f₁ f₂ =>
      let (b1, w1) := emitNC1ToCVPProj buf f₁
      let (b2, w2) := emitNC1ToCVPProj b1 f₂
      (b2 ++ [.andGate w1 w2], b2.length)
  | .or f₁ f₂ =>
      let (b1, w1) := emitNC1ToCVPProj buf f₁
      let (b2, w2) := emitNC1ToCVPProj b1 f₂
      (b2 ++ [.orGate w1 w2], b2.length)

/-- Maximum wire reference in a `CVPProjGate` is bounded by `M`. -/
def CVPProjGate.wireBound (M : Nat) : CVPProjGate → Prop
  | .const _ | .input _ => True
  | .neg i => i < M
  | .andGate i j | .orGate i j => i < M ∧ j < M

/-- Length bound on `g.toBitProjs` whenever `g.wireBound M`. -/
theorem cvpProjGate_toBitProjs_length_le {M : Nat} {g : CVPProjGate} (hb : g.wireBound M) :
    g.toBitProjs.length ≤ 3 * M + 8 := by
  cases g with
  | const _ | input _ => simp [CVPProjGate.toBitProjs]
  | neg i =>
      dsimp only [CVPProjGate.wireBound] at hb
      simp only [CVPProjGate.toBitProjs, projPairWord_length, List.length_cons,
        List.length_nil, List.length_replicate]; omega
  | andGate i j | orGate i j =>
      dsimp only [CVPProjGate.wireBound] at hb
      simp only [CVPProjGate.toBitProjs, projPairWord_length, List.length_cons,
        List.length_nil, List.length_replicate]; omega

private theorem cvpProjGate_wireBound_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) {g : CVPProjGate} :
    g.wireBound M₁ → g.wireBound M₂ := by
  cases g with
  | const _ | input _ => intro; trivial
  | neg _ => intro hi; exact Nat.lt_of_lt_of_le hi h
  | andGate _ _ | orGate _ _ => rintro ⟨hi, hj⟩; exact ⟨Nat.lt_of_lt_of_le hi h, Nat.lt_of_lt_of_le hj h⟩

private theorem lookup_append_last (ys : Word) (v : Bool) :
    lookup (ys ++ [v]) ys.length = v := by
  dsimp only [lookup]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Exact specification of `emitNC1ToCVPProj`: linear size `buf.length + F.size`, exact wire
bounds, input validity, and output semantics. -/
theorem emitNC1ToCVPProj_spec {n : Nat} (F : NC1Formula) (hF : F.valid n = true) :
    ∀ buf : List CVPProjGate,
      (∀ g ∈ buf, g.inputValid n = true) →
      (∀ g ∈ buf, g.wireBound buf.length) →
      let res := emitNC1ToCVPProj buf F
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length = buf.length + F.size ∧
      res.2 < res.1.length ∧
      res.2 = res.1.length - 1 ∧
      (∀ g ∈ res.1, g.inputValid n = true) ∧
      (∀ g ∈ res.1, g.wireBound res.1.length) ∧
      (∀ x : Word, lookup (evalCVPGates (res.1.map (·.inst x)) []) res.2 = F.eval x) := by
  induction F with
  | const b =>
      intro buf hvi hwb
      refine ⟨⟨[.const b], rfl⟩, by simp [emitNC1ToCVPProj, NC1Formula.size],
        by simp [emitNC1ToCVPProj], by simp [emitNC1ToCVPProj],
        fun g hg => by
          simp only [emitNC1ToCVPProj, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl; exact hvi g hg; rfl,
        fun g hg => by
          simp only [emitNC1ToCVPProj, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact cvpProjGate_wireBound_mono (by simp [emitNC1ToCVPProj]) (hwb g hg)
          · trivial,
        fun x => by
          dsimp only [emitNC1ToCVPProj]
          rw [List.map_append, List.map_singleton, evalCVPGates_append]
          have hg : (CVPProjGate.const b).inst x = .const b := rfl
          rw [hg]
          dsimp only [evalCVPGates, CVPGate.eval]
          have hlen : (evalCVPGates (buf.map (·.inst x)) []).length = buf.length := by
            rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]
          rw [← hlen, lookup_append_last]; rfl⟩
  | input idx =>
      intro buf hvi hwb
      refine ⟨⟨[.input idx], rfl⟩, by simp [emitNC1ToCVPProj, NC1Formula.size],
        by simp [emitNC1ToCVPProj], by simp [emitNC1ToCVPProj],
        fun g hg => by
          simp only [emitNC1ToCVPProj, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl; exact hvi g hg; exact hF,
        fun g hg => by
          simp only [emitNC1ToCVPProj, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact cvpProjGate_wireBound_mono (by simp [emitNC1ToCVPProj]) (hwb g hg)
          · trivial,
        fun x => by
          dsimp only [emitNC1ToCVPProj]
          rw [List.map_append, List.map_singleton, evalCVPGates_append]
          have hg : (CVPProjGate.input idx).inst x = .const (lookup x idx) := rfl
          rw [hg]
          dsimp only [evalCVPGates, CVPGate.eval]
          have hlen : (evalCVPGates (buf.map (·.inst x)) []).length = buf.length := by
            rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]
          rw [← hlen, lookup_append_last]; rfl⟩
  | neg f ih =>
      intro buf hvi hwb
      obtain ⟨⟨sfx1, hsfx1⟩, hlen1, hw1, _, hvi1, hwb1, hev1⟩ := ih hF buf hvi hwb
      rcases hR1 : emitNC1ToCVPProj buf f with ⟨b1, w1⟩
      rw [hR1] at hsfx1 hlen1 hw1 hvi1 hwb1 hev1
      dsimp only at hsfx1 hlen1 hw1 hvi1 hwb1 hev1
      have hEq : emitNC1ToCVPProj buf (.neg f) = (b1 ++ [.neg w1], b1.length) := by
        dsimp only [emitNC1ToCVPProj]; rw [hR1]
      rw [hEq]
      refine ⟨⟨sfx1 ++ [.neg w1], by rw [hsfx1, List.append_assoc]⟩,
        by simp only [List.length_append, List.length_singleton, hlen1, NC1Formula.size]; omega,
        by simp,
        by simp,
        fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl; exact hvi1 g hg; rfl,
        fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact cvpProjGate_wireBound_mono (by simp) (hwb1 g hg)
          · simp only [CVPProjGate.wireBound, List.length_append, List.length_singleton]; omega,
        fun x => by
          rw [List.map_append, List.map_singleton, evalCVPGates_append]
          have hg : (CVPProjGate.neg w1).inst x = .neg w1 := rfl
          rw [hg]
          dsimp only [evalCVPGates, CVPGate.eval]
          have hlen : (evalCVPGates (b1.map (·.inst x)) []).length = b1.length := by
            rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]
          rw [← hlen, lookup_append_last, hev1 x]; rfl⟩
  | and f₁ f₂ ih₁ ih₂ =>
      intro buf hvi hwb
      simp only [NC1Formula.valid, Bool.and_eq_true] at hF
      obtain ⟨⟨sfx1, hsfx1⟩, hlen1, hw1, _, hvi1, hwb1, hev1⟩ := ih₁ hF.1 buf hvi hwb
      rcases hR1 : emitNC1ToCVPProj buf f₁ with ⟨b1, w1⟩
      rw [hR1] at hsfx1 hlen1 hw1 hvi1 hwb1 hev1
      dsimp only at hsfx1 hlen1 hw1 hvi1 hwb1 hev1
      obtain ⟨⟨sfx2, hsfx2⟩, hlen2, hw2, _, hvi2, hwb2, hev2⟩ := ih₂ hF.2 b1 hvi1 hwb1
      rcases hR2 : emitNC1ToCVPProj b1 f₂ with ⟨b2, w2⟩
      rw [hR2] at hsfx2 hlen2 hw2 hvi2 hwb2 hev2
      dsimp only at hsfx2 hlen2 hw2 hvi2 hwb2 hev2
      have hEq : emitNC1ToCVPProj buf (.and f₁ f₂) = (b2 ++ [.andGate w1 w2], b2.length) := by
        dsimp only [emitNC1ToCVPProj]; rw [hR1]; dsimp only; rw [hR2]
      rw [hEq]
      have hw1_b2 : w1 < b2.length := by rw [hlen2]; omega
      refine ⟨⟨sfx1 ++ sfx2 ++ [.andGate w1 w2], by rw [hsfx2, hsfx1]; simp [List.append_assoc]⟩,
        by simp only [List.length_append, List.length_singleton, hlen1, hlen2, NC1Formula.size]; omega,
        by simp,
        by simp,
        fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl; exact hvi2 g hg; rfl,
        fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact cvpProjGate_wireBound_mono (by simp) (hwb2 g hg)
          · simp only [CVPProjGate.wireBound, List.length_append, List.length_singleton]; omega,
        fun x => by
          rw [List.map_append, List.map_singleton, evalCVPGates_append]
          have hg : (CVPProjGate.andGate w1 w2).inst x = .andGate w1 w2 := rfl
          rw [hg]
          dsimp only [evalCVPGates, CVPGate.eval]
          have hlen : (evalCVPGates (b2.map (·.inst x)) []).length = b2.length := by
            rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]
          rw [← hlen, lookup_append_last, hev2 x]
          have h1mono : lookup (evalCVPGates (b2.map (·.inst x)) []) w1 =
              lookup (evalCVPGates (b1.map (·.inst x)) []) w1 := by
            rw [hsfx2, List.map_append, evalCVPGates_append]
            exact evalCVPGates_lookup_mono _ _ (by
              rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]; exact hw1)
          rw [h1mono, hev1 x]; rfl⟩
  | or f₁ f₂ ih₁ ih₂ =>
      intro buf hvi hwb
      simp only [NC1Formula.valid, Bool.and_eq_true] at hF
      obtain ⟨⟨sfx1, hsfx1⟩, hlen1, hw1, _, hvi1, hwb1, hev1⟩ := ih₁ hF.1 buf hvi hwb
      rcases hR1 : emitNC1ToCVPProj buf f₁ with ⟨b1, w1⟩
      rw [hR1] at hsfx1 hlen1 hw1 hvi1 hwb1 hev1
      dsimp only at hsfx1 hlen1 hw1 hvi1 hwb1 hev1
      obtain ⟨⟨sfx2, hsfx2⟩, hlen2, hw2, _, hvi2, hwb2, hev2⟩ := ih₂ hF.2 b1 hvi1 hwb1
      rcases hR2 : emitNC1ToCVPProj b1 f₂ with ⟨b2, w2⟩
      rw [hR2] at hsfx2 hlen2 hw2 hvi2 hwb2 hev2
      dsimp only at hsfx2 hlen2 hw2 hvi2 hwb2 hev2
      have hEq : emitNC1ToCVPProj buf (.or f₁ f₂) = (b2 ++ [.orGate w1 w2], b2.length) := by
        dsimp only [emitNC1ToCVPProj]; rw [hR1]; dsimp only; rw [hR2]
      rw [hEq]
      have hw1_b2 : w1 < b2.length := by rw [hlen2]; omega
      refine ⟨⟨sfx1 ++ sfx2 ++ [.orGate w1 w2], by rw [hsfx2, hsfx1]; simp [List.append_assoc]⟩,
        by simp only [List.length_append, List.length_singleton, hlen1, hlen2, NC1Formula.size]; omega,
        by simp,
        by simp,
        fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl; exact hvi2 g hg; rfl,
        fun g hg => by
          simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact cvpProjGate_wireBound_mono (by simp) (hwb2 g hg)
          · simp only [CVPProjGate.wireBound, List.length_append, List.length_singleton]; omega,
        fun x => by
          rw [List.map_append, List.map_singleton, evalCVPGates_append]
          have hg : (CVPProjGate.orGate w1 w2).inst x = .orGate w1 w2 := rfl
          rw [hg]
          dsimp only [evalCVPGates, CVPGate.eval]
          have hlen : (evalCVPGates (b2.map (·.inst x)) []).length = b2.length := by
            rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]
          rw [← hlen, lookup_append_last, hev2 x]
          have h1mono : lookup (evalCVPGates (b2.map (·.inst x)) []) w1 =
              lookup (evalCVPGates (b1.map (·.inst x)) []) w1 := by
            rw [hsfx2, List.map_append, evalCVPGates_append]
            exact evalCVPGates_lookup_mono _ _ (by
              rw [evalCVPGates_length, List.length_map, List.length_nil, Nat.zero_add]; exact hw1)
          rw [h1mono, hev1 x]; rfl⟩

private theorem boolFormula_valid_of_isGround : ∀ F : BoolFormula, F.isGround = true → F.valid 0 = true
  | .const _, _ => rfl
  | .var _, h => by simp [BoolFormula.isGround] at h
  | .not f, h => boolFormula_valid_of_isGround f h
  | .and l r, h | .or l r, h => by
      simp only [BoolFormula.isGround, Bool.and_eq_true] at h
      simp only [BoolFormula.valid, boolFormula_valid_of_isGround l h.1,
        boolFormula_valid_of_isGround r h.2, Bool.and_self]

/-- Direct linear-size (`= F.size` gates) compilation from any `BoolFormula` `F` to a ground
`CVP` circuit evaluating to `bfvpEvalWord x F`. -/
theorem boolFormula_to_cvp (F : BoolFormula) (x : Word) :
    ∃ gs : List CVPGate,
      gs.length = F.size ∧
      cvpWord (encodeCVP (gs ++ [.andGate (gs.length - 1) (gs.length - 1)])) = bfvpEvalWord x F := by
  let G := F.substWord x
  let φ := G.toNC1Formula
  let res := emitNC1ToCVPProj [] φ
  have hvalid : φ.valid 0 = true := by
    rw [BoolFormula.valid_toNC1Formula]
    exact boolFormula_valid_of_isGround G (F.isGround_substWord x)
  obtain ⟨_, hlen, _, hlast, _, _, hev⟩ := emitNC1ToCVPProj_spec φ hvalid [] (by simp) (by simp)
  refine ⟨res.1.map (·.inst []), by
    rw [List.length_map]; dsimp only [res]; rw [hlen, List.length_nil, Nat.zero_add]
    rw [BoolFormula.size_toNC1Formula]; exact F.size_substWord x, ?_⟩
  rw [cvpWord_encodeCVP_output, List.length_map]
  dsimp only [res]
  rw [← hlast, hev [], BoolFormula.eval_toNC1Formula]
  exact bfvpEvalGround_substWord x F

/-- Every `InNC1` language reduces to `cvpWord` via a pure bit projection. -/
theorem inNC1_reduces_to_cvp {L : Word → Bool} (hL : InNC1 L) : ProjReduces L cvpWord := by
  rcases hL with ⟨_, _, A, k, F, hwf, _, hsz, hev⟩
  let gs (n : Nat) : List CVPProjGate :=
    let r := emitNC1ToCVPProj [] (F n)
    r.1 ++ [.andGate r.2 r.2]
  refine ⟨(A + 1) * (6 * (A + 1) + 17) + 25, 2 * k, fun n => encodeCVPProj (gs n),
    fun n => ?_, fun n p hp => ?_, fun x => ?_⟩
  · obtain ⟨_, hlen, hw, _, _, hwb, _⟩ := emitNC1ToCVPProj_spec (F n) (hwf n) [] (by simp) (by simp)
    have hM : (emitNC1ToCVPProj [] (F n)).1.length ≤ A * (n + 2) ^ k := by
      rw [hlen, List.length_nil, Nat.zero_add]; exact hsz n
    have hgs_len : (gs n).length = (emitNC1ToCVPProj [] (F n)).1.length + 1 := by
      dsimp only [gs]; simp
    have hK : ∀ g ∈ gs n, g.toBitProjs.length ≤ 3 * (A * (n + 2) ^ k) + 8 := by
      intro g hg
      dsimp only [gs] at hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact cvpProjGate_toBitProjs_length_le (cvpProjGate_wireBound_mono hM (hwb g hg))
      · exact cvpProjGate_toBitProjs_length_le (by
          dsimp only [CVPProjGate.wireBound]; exact ⟨Nat.lt_of_lt_of_le hw hM, Nat.lt_of_lt_of_le hw hM⟩)
    have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hlen_le := encodeCVPProj_length_le (3 * (A * (n + 2) ^ k) + 8) (gs n) hK
    have hgs_bound : (gs n).length ≤ (A + 1) * (n + 2) ^ k := by
      rw [hgs_len, Nat.add_mul, Nat.one_mul]; omega
    have hK_bound : 2 * (3 * (A * (n + 2) ^ k) + 8) + 1 ≤ (6 * (A + 1) + 17) * (n + 2) ^ k := by
      simp only [Nat.add_mul, Nat.mul_assoc]; omega
    calc
      (encodeCVPProj (gs n)).length ≤ (gs n).length * (2 * (3 * (A * (n + 2) ^ k) + 8) + 1) := hlen_le
      _ ≤ ((A + 1) * (n + 2) ^ k) * ((6 * (A + 1) + 17) * (n + 2) ^ k) :=
          Nat.mul_le_mul hgs_bound hK_bound
      _ = (A + 1) * (6 * (A + 1) + 17) * ((n + 2) ^ k * (n + 2) ^ k) := by ac_rfl
      _ = (A + 1) * (6 * (A + 1) + 17) * (n + 2) ^ (2 * k) := by
          rw [← Nat.pow_add, Nat.two_mul]
      _ ≤ ((A + 1) * (6 * (A + 1) + 17) + 25) * (n + 2) ^ (2 * k) :=
          Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨_, _, _, _, hvi, _, _⟩ := emitNC1ToCVPProj_spec (F n) (hwf n) [] (by simp) (by simp)
    refine encodeCVPProj_valid n (gs n) (fun g hg => ?_) p hp
    dsimp only [gs] at hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact hvi g hg
    · rfl
  · obtain ⟨_, _, _, _, _, _, hevF⟩ :=
      emitNC1ToCVPProj_spec (F x.length) (hwf x.length) [] (by simp) (by simp)
    have hxmem : x ∈ wordsOfLen x.length := (mem_wordsOfLen_iff x.length x).mpr rfl
    rw [← hev x.length x hxmem, evalProjList_encodeCVPProj]
    dsimp only [gs]
    rw [List.map_append, List.map_singleton]
    have hlast : (CVPProjGate.andGate (emitNC1ToCVPProj [] (F x.length)).2
        (emitNC1ToCVPProj [] (F x.length)).2).inst x =
        .andGate (emitNC1ToCVPProj [] (F x.length)).2
          (emitNC1ToCVPProj [] (F x.length)).2 := rfl
    rw [hlast, cvpWord_encodeCVP_output, hevF x]

/-- Direct projection reduction `BFVP ≤_{proj} CVP`. -/
theorem bfvp_reduces_to_cvp : ProjReduces bfvpWord cvpWord :=
  inNC1_reduces_to_cvp bfvpWord_in_nc1

/-- Direct `NC¹` reduction `BFVP ≤_{NC¹} CVP`. -/
theorem bfvp_nc1Reduces_to_cvp : NC1Reduces bfvpWord cvpWord :=
  projReduces_to_nc1Reduces bfvp_reduces_to_cvp

/-- Translate an `OracleCircuit.Gate` (under `emptyOracle`, so `oracle` evaluates to `false`) into
a `CVPProjGate`. -/
def oracleGateToCVPProj : OracleCircuit.Gate → CVPProjGate
  | .falsum => .const false
  | .verum => .const true
  | .input idx => .input idx
  | .neg i => .neg i
  | .conj i j => .andGate i j
  | .oracle _ => .const false

private theorem evalCVPGates_oracleGate_eq (x : Word) :
    ∀ (gs : List OracleCircuit.Gate) (vals : Word),
      evalCVPGates (gs.map (fun g => (oracleGateToCVPProj g).inst x)) vals =
        OracleCircuit.evalGates emptyOracle x gs vals
  | [], _ => rfl
  | g :: gs, vals => by
      have hg : CVPGate.eval vals ((oracleGateToCVPProj g).inst x) =
          g.eval emptyOracle x vals := by
        cases g <;> rfl
      simp only [List.map_cons, evalCVPGates, OracleCircuit.evalGates, hg]
      exact evalCVPGates_oracleGate_eq x gs (vals ++ [g.eval emptyOracle x vals])

private theorem oracleEncodeGate_length_ge_three (g : OracleCircuit.Gate) :
    3 ≤ (OracleCircuit.encodeGate g).length := by
  cases g <;> simp [OracleCircuit.encodeGate]

private theorem oracleCircuit_gates_le_encode (C : OracleCircuit.Circuit) :
    C.gates.length ≤ (OracleCircuit.encode C).length := by
  have hflat : ∀ gs : List OracleCircuit.Gate, gs.length ≤ (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        dsimp only [OracleCircuit.encodeGates] at ih ⊢
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have := oracleEncodeGate_length_ge_three g
        omega
  dsimp only [OracleCircuit.encode]
  simp only [List.length_append]
  have := hflat C.gates
  omega

/-- Every non-uniform polynomial-size circuit language `InPPoly L` reduces to `cvpWord` via a pure
bit projection (`P/poly`-hardness of `CVP`). -/
theorem inPPoly_reduces_to_cvp {L : Word → Bool} (hL : InPPoly L) : ProjReduces L cvpWord := by
  rcases hL with ⟨c, k, hC⟩
  let C : Nat → OracleCircuit.Circuit := fun n => Classical.choose (hC n)
  have hC_spec : ∀ n, (OracleCircuit.encode (C n)).length ≤ c * (n + 1) ^ k ∧
      ComputesSlice (C n) L n := fun n => Classical.choose_spec (hC n)
  let gs (n : Nat) : List CVPProjGate :=
    (C n).gates.map oracleGateToCVPProj ++ [.andGate (C n).output (C n).output]
  refine ⟨(c + 1) * (6 * (c + 1) + 17) + 25, 2 * k, fun n => encodeCVPProj (gs n),
    fun n => ?_, fun n p hp => ?_, fun x => ?_⟩
  · obtain ⟨henc, hwf, _, _⟩ := hC_spec n
    have hM : (C n).gates.length ≤ c * (n + 2) ^ k :=
      Nat.le_trans (oracleCircuit_gates_le_encode (C n))
        (Nat.le_trans henc (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)))
    have hK : ∀ g ∈ gs n, g.toBitProjs.length ≤ 3 * (c * (n + 2) ^ k) + 8 := by
      intro g hg
      dsimp only [gs] at hg
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
      rcases hg with ⟨og, hog, rfl⟩ | rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hog
        have hvg := hwf.2 ⟨i, hi⟩
        refine cvpProjGate_toBitProjs_length_le (cvpProjGate_wireBound_mono hM ?_)
        cases hgi : (C n).gates[i] with
        | falsum | verum | input _ | oracle _ => trivial
        | neg u =>
            rw [hgi] at hvg
            have hu : u < i := of_decide_eq_true hvg
            dsimp only [oracleGateToCVPProj, CVPProjGate.wireBound]; omega
        | conj u v =>
            rw [hgi] at hvg
            have huv : u < i ∧ v < i := of_decide_eq_true hvg
            dsimp only [oracleGateToCVPProj, CVPProjGate.wireBound]; omega
      · refine cvpProjGate_toBitProjs_length_le ?_
        have hout : (C n).output < (C n).gates.length := hwf.1
        dsimp only [CVPProjGate.wireBound]
        exact ⟨Nat.lt_of_lt_of_le hout hM, Nat.lt_of_lt_of_le hout hM⟩
    have h1 : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
    have hgs_len : (gs n).length = (C n).gates.length + 1 := by simp [gs]
    have hlen_le := encodeCVPProj_length_le (3 * (c * (n + 2) ^ k) + 8) (gs n) hK
    have hgs_bound : (gs n).length ≤ (c + 1) * (n + 2) ^ k := by
      rw [hgs_len, Nat.add_mul, Nat.one_mul]; omega
    have hK_bound : 2 * (3 * (c * (n + 2) ^ k) + 8) + 1 ≤ (6 * (c + 1) + 17) * (n + 2) ^ k := by
      simp only [Nat.add_mul, Nat.mul_assoc]; omega
    calc
      (encodeCVPProj (gs n)).length ≤ (gs n).length * (2 * (3 * (c * (n + 2) ^ k) + 8) + 1) := hlen_le
      _ ≤ ((c + 1) * (n + 2) ^ k) * ((6 * (c + 1) + 17) * (n + 2) ^ k) :=
          Nat.mul_le_mul hgs_bound hK_bound
      _ = (c + 1) * (6 * (c + 1) + 17) * ((n + 2) ^ k * (n + 2) ^ k) := by ac_rfl
      _ = (c + 1) * (6 * (c + 1) + 17) * (n + 2) ^ (2 * k) := by
          rw [← Nat.pow_add, Nat.two_mul]
      _ ≤ ((c + 1) * (6 * (c + 1) + 17) + 25) * (n + 2) ^ (2 * k) :=
          Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨_, hwf, hvc, _⟩ := hC_spec n
    refine encodeCVPProj_valid n (gs n) (fun g hg => ?_) p hp
    dsimp only [gs] at hg
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨og, hog, rfl⟩ | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hog
      have hvg := hwf.2 ⟨i, hi⟩
      cases hgi : (C n).gates[i] with
      | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
      | input idx =>
          rw [hgi, hvc] at hvg
          exact hvg
    · rfl
  · obtain ⟨_, _, _, hev⟩ := hC_spec x.length
    rw [← hev x rfl, evalProjList_encodeCVPProj]
    dsimp only [gs]
    rw [List.map_append, List.map_singleton, List.map_map]
    have hlast : (CVPProjGate.andGate (C x.length).output (C x.length).output).inst x =
        .andGate (C x.length).output (C x.length).output := rfl
    have hcomp : ((·.inst x) ∘ oracleGateToCVPProj) =
        (fun g => (oracleGateToCVPProj g).inst x) := rfl
    rw [hlast, hcomp, cvpWord_encodeCVP_output, evalCVPGates_oracleGate_eq]
    rfl

/-- Unconditional `P`-hardness of `cvpWord` under bit-projection reductions: every `L ∈ InBM_P`
reduces to `cvpWord` (Ladner 1975). -/
theorem inBM_P_reduces_to_cvp {L : Word → Bool} (hL : InBM_P L) : ProjReduces L cvpWord :=
  inPPoly_reduces_to_cvp (inP_implies_inPPoly (bmDecider_to_inP hL))

/-- Unconditional `P`-completeness of `cvpWord`. -/
theorem cvp_is_p_complete :
    InBM_P cvpWord ∧
    (∀ L : Word → Bool, InBM_P L → ProjReduces L cvpWord) ∧
    (∀ L : Word → Bool, InPPoly L → ProjReduces L cvpWord) :=
  ⟨cvp_in_BM_P, fun _ h => inBM_P_reduces_to_cvp h, fun _ h => inPPoly_reduces_to_cvp h⟩

/-- Unconditional 4-way collapse characterization: `CVP` reduces to `BFVP` (under either bit
projections or `NC¹` reductions) if and only if `P ⊆ NC¹`, if and only if `P/poly ⊆ NC¹`. -/
theorem cvp_reduces_to_bfvp_iff_p_eq_nc1 :
    (ProjReduces cvpWord bfvpWord ↔ NC1Reduces cvpWord bfvpWord) ∧
    (NC1Reduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L) ∧
    (NC1Reduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InPPoly L → InNC1 L) ∧
    (ProjReduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InAlogtime L) := by
  have h12 : ProjReduces cvpWord bfvpWord → NC1Reduces cvpWord bfvpWord :=
    projReduces_to_nc1Reduces
  have h24 : NC1Reduces cvpWord bfvpWord → ∀ L : Word → Bool, InPPoly L → InNC1 L := by
    intro hred L hPPoly
    have hcvp : InNC1 cvpWord := inNC1_of_nc1Reduces hred bfvpWord_in_nc1
    exact inNC1_of_projReduces (inPPoly_reduces_to_cvp hPPoly) hcvp
  have h43 : (∀ L : Word → Bool, InPPoly L → InNC1 L) → ∀ L : Word → Bool, InBM_P L → InNC1 L :=
    fun h L hP => h L (inP_implies_inPPoly (bmDecider_to_inP hP))
  have h31 : (∀ L : Word → Bool, InBM_P L → InNC1 L) → ProjReduces cvpWord bfvpWord :=
    fun h => nc1_reduces_to_bfvp (h cvpWord cvp_in_BM_P)
  refine ⟨⟨h12, fun h => h31 (h43 (h24 h))⟩,
    ⟨fun h => h43 (h24 h), fun h => h12 (h31 h)⟩,
    ⟨h24, fun h => h12 (h31 (h43 h))⟩,
    ⟨fun h L hP => (inAlogtime_iff_inNC1 L).mpr (h43 (h24 (h12 h)) L hP),
     fun h => h31 fun L hP => (inAlogtime_iff_inNC1 L).mp (h L hP)⟩⟩

/-- Uniform `P = NC¹` implies `CVP` projection-reduces to `BFVP`. -/
theorem uniform_p_eq_nc1_implies_cvp_reduces_to_bfvp
    (hEq : ∀ L : Word → Bool, InBM_P L ↔ InUniformNC1 L) :
    ProjReduces cvpWord bfvpWord :=
  (cvp_reduces_to_bfvp_iff_p_eq_nc1.1).mpr
    ((cvp_reduces_to_bfvp_iff_p_eq_nc1.2.1).mpr fun L hP => ((hEq L).mp hP).1)

/-- Conditional non-reducibility under the Karchmer–Raz–Wigderson conjecture: `KRWConjecture`
rules out both `NC1Reduces cvpWord bfvpWord` and `ProjReduces cvpWord bfvpWord`. -/
theorem krw_implies_cvp_not_reduces_to_bfvp (hKRW : KRWConjecture) :
    ¬ NC1Reduces cvpWord bfvpWord ∧ ¬ ProjReduces cvpWord bfvpWord := by
  obtain ⟨L, hLP, hLnotNC1⟩ := krw_conjecture_implies_P_not_subseteq_NC1 hKRW
  have hnotNC1 : ¬ NC1Reduces cvpWord bfvpWord := fun hred =>
    hLnotNC1 (((cvp_reduces_to_bfvp_iff_p_eq_nc1.2.1).mp hred) L hLP)
  exact ⟨hnotNC1, fun hproj => hnotNC1 (projReduces_to_nc1Reduces hproj)⟩

end PNP.AlogtimeAndBFVP
