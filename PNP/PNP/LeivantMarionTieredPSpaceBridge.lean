/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantMarionTieredPSpaceCore

/-!
# Two-Phase `SProg`/`RProg` to Physical `BinaryMachine` `PSPACE` Bridge
(`PNP.LeivantMarionTieredPSpaceBridge`)

This bridge module compiles exponential-time, polynomial-space multi-stack (`SProg (k + 1)`) and
multi-register (`RProg (n + 1)`) deciders into physical polynomial-space `BinaryMachine`
witnesses (`BMPSpaceWitness` / `InBM_PSPACE`):

1. **Halting `CellExec` Compilation & Trailing-Blank Congruence (`cellExec_halt_boundedExec`):**
   Lifts halting `CellTM` derivations into physical `BoundedExec` runs at exact constant tape length
   and recovers exact padded `CellTape` configurations across `BinaryMachine.toConfig` congruence.
2. **Polynomial-Time Arena Initializer (`arenaInitRProg`, `arenaInitRProg_poly_run`):**
   An `RProg 6` program computing the padded `Sym4` multi-slot arena on binary input `x` in
   polynomial `RProg` steps and polynomial peak word length.
3. **General Compilers (`bmPSpaceWitness_of_sprog`, `bmPSpaceWitness_of_rprog`):**
   Chains the polynomial-time phase-1 setup directly into the zero-growth in-place `CellTM`
   simulation of `wrapDeciderCell (compileSProgCell P)`, preserving `SpaceBounded S` at every
   intermediate transition without tape-padding blowup.

Prior art context: standard stack/register machine compilers target unbounded-tape transducers
directly; separating phase-1 polynomial setup from zero-growth phase-2 `CellTM` execution keeps
physical `BinaryMachine` space strictly polynomial even under exponential step budgets.
-/

set_option autoImplicit false

namespace PNP.LeivantMarionTieredPSpace

open PNP.BinaryMachine hiding Word
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge
open PNP.SATTimeSpaceTradeoff hiding Word

/-! ## Section 3c: Two-Phase Arena Setup & `SProg`/`RProg` to `BMPSpaceWitness` Bridge -/

section StackMachinePSpaceBridge

/-- Lift `CellExec` culminating in a halting `cellTapeStep` into a single `BoundedExec`
consuming at most `7 * steps + 3` `BinaryMachine` transitions at constant space `S`. -/
theorem cellExec_halt_boundedExec {Q : Nat} {M : CellTM Q} {p : BinaryMachine.Program}
    {base : Nat} (hi : CellTMInstalled M p base) (padL padR : List BinaryMachine.Symbol) :
    ∀ {steps : Nat} {q₀ q₁ : Fin Q} {t₀ t₁ : CellTape},
      CellExec M steps q₀ t₀ q₁ t₁ →
      ∀ {b : Bool}, cellTapeStep M q₁ t₁ = Sum.inr b →
      let S := 2 * (t₀.leftRev.length + 1 + t₀.right.length) + padL.length + padR.length
      ∃ final : BinaryMachine.Config, ∃ bmSteps ≤ 7 * steps + 3,
        BoundedExec S p (base + 24 * q₀.val, bmTapeOfCell padL padR t₀) bmSteps final ∧
        BinaryMachine.haltOutput p final = some b := by
  intro steps q₀ q₁ t₀ t₁ hex b hhalt S
  obtain ⟨k1, hk1, hlen1, hbe1⟩ := cellExec_to_boundedExec hi padL padR hex
  have h2 := cellTM_step_boundedExec hi padL padR q₁ t₁
  rw [hhalt] at h2
  obtain ⟨final, k2, hk2, hbe2, ho⟩ := h2
  rw [hlen1] at hbe2
  exact ⟨final, k1 + k2, by omega, boundedExec_comp hbe1 hbe2, ho⟩

private theorem listBlank_eq_append_blanks_of_last_some
    (pre' : List BinaryMachine.Symbol) (b : Bool) (m : Nat)
    (ys : List BinaryMachine.Symbol)
    (h : Turing.ListBlank.mk ys = Turing.ListBlank.mk (pre' ++ [some b] ++ List.replicate m none)) :
    ∃ d : Nat, ys = pre' ++ [some b] ++ List.replicate d none := by
  have hrel : Turing.BlankRel ys (pre' ++ [some b] ++ List.replicate m none) := Quotient.exact h
  rcases hrel with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : pre' ++ [some b] ++ List.replicate m none = ys ++ List.replicate k none := hk
    have hkm : k ≤ m := by
      by_contra hlt
      have hm_lt : m < k := Nat.lt_of_not_le hlt
      have hlen := congrArg List.length hk'
      simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
      have hle_pre : ys.length ≤ pre'.length := by omega
      have hk1 := congrArg (fun l => l[pre'.length]?) hk'
      let lhs := pre' ++ [some b] ++ List.replicate m none
      let rhs := ys ++ List.replicate k none
      have hlhs : lhs[pre'.length]? = some (some b) := by
        dsimp only [lhs]
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hrhs : rhs[pre'.length]? = some none := by
        dsimp only [rhs]
        rw [List.getElem?_append_right hle_pre, List.getElem?_replicate]
        have hsub : pre'.length - ys.length < k := by omega
        simp [hsub]
      rw [hlhs, hrhs] at hk1
      cases hk1
    refine ⟨m - k, ?_⟩
    have hlen := congrArg List.length hk'
    simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
    have hys_len : ys.length = pre'.length + 1 + (m - k) := by omega
    have htake := congrArg (List.take ys.length) hk'
    rw [List.take_left] at htake
    have hsub : pre' ++ [some b] ++ List.replicate m none =
        (pre' ++ [some b] ++ List.replicate (m - k) none) ++ List.replicate k none := by
      rw [List.append_assoc (pre' ++ [some b]), ← List.replicate_add, show m - k + k = m by omega]
    have hlen_l : (pre' ++ [some b] ++ List.replicate (m - k) none).length = ys.length := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]; omega
    rw [hsub, ← hlen_l, List.take_left] at htake
    exact htake.symm
  · refine ⟨m + k, ?_⟩
    have hk' : ys = (pre' ++ [some b] ++ List.replicate m none) ++ List.replicate k none := hk
    simp only [hk', List.append_assoc, List.replicate_add]

private theorem cellTape_of_toConfig_eq
    {q_d : Nat} {padL_d padR_d : List BinaryMachine.Symbol}
    {t : CellTape} (hpadL : padL_d = List.replicate padL_d.length none)
    (hpadR : padR_d = List.replicate padR_d.length none)
    (hpreL : ∃ l0 ls, t.leftRev = ls ++ [l0])
    (hpreR : ∃ r0 rs, t.right = rs ++ [r0])
    {c : BinaryMachine.Config}
    (hcfg : BinaryMachine.toConfig c =
      BinaryMachine.toConfig (q_d, bmTapeOfCell padL_d padR_d t)) :
    ∃ nl nr : Nat, c = (q_d, bmTapeOfCell (blanks nl) (blanks nr) t) := by
  have hq : c.1 = q_d := congrArg Turing.TM0.Cfg.q hcfg
  have hhd : c.2.2.1 = some (sym4Bits t.head).1 := congrArg (fun z => z.Tape.head) hcfg
  have hl_mk : Turing.ListBlank.mk c.2.1 =
      Turing.ListBlank.mk (t.leftRev.flatMap encSym4Rev ++ padL_d) :=
    congrArg (fun z => z.Tape.left) hcfg
  have hr_mk : Turing.ListBlank.mk c.2.2.2 =
      Turing.ListBlank.mk (some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ padR_d)) :=
    congrArg (fun z => z.Tape.right) hcfg
  rcases hpreL with ⟨l0, ls, hl⟩
  have hl_eq : t.leftRev.flatMap encSym4Rev ++ padL_d =
      (ls.flatMap encSym4Rev ++ [some (sym4Bits l0).2]) ++
        [some (sym4Bits l0).1] ++ List.replicate padL_d.length none := by
    rw [hl, List.flatMap_append, List.flatMap_singleton, encSym4Rev, ← hpadL]
    simp [List.append_assoc]
  rw [hl_eq] at hl_mk
  obtain ⟨nl, hnl⟩ := listBlank_eq_append_blanks_of_last_some _ _ _ c.2.1 hl_mk
  have hnl' : c.2.1 = t.leftRev.flatMap encSym4Rev ++ blanks nl := by
    rw [hnl, hl, List.flatMap_append, List.flatMap_singleton, encSym4Rev]
    simp [blanks, List.append_assoc]
  rcases hpreR with ⟨r0, rs, hr⟩
  have hr_eq : some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ padR_d) =
      (some (sym4Bits t.head).2 :: (rs.flatMap encSym4 ++ [some (sym4Bits r0).1])) ++
        [some (sym4Bits r0).2] ++ List.replicate padR_d.length none := by
    rw [hr, List.flatMap_append, List.flatMap_singleton, encSym4, ← hpadR]
    simp [List.append_assoc]
  rw [hr_eq] at hr_mk
  obtain ⟨nr, hnr⟩ := listBlank_eq_append_blanks_of_last_some _ _ _ c.2.2.2 hr_mk
  have hnr' : c.2.2.2 = some (sym4Bits t.head).2 :: (t.right.flatMap encSym4 ++ blanks nr) := by
    rw [hnr, hr, List.flatMap_append, List.flatMap_singleton, encSym4]
    simp [blanks, List.append_assoc]
  refine ⟨nl, nr, ?_⟩
  rcases c with ⟨cq, ⟨cl, ch, cr⟩⟩
  dsimp only at hq hhd hnl' hnr'
  subst hq; subst hhd; rw [hnl', hnr']; rfl

private def ir0 : Fin 6 := 0
private def ir1 : Fin 6 := 1
private def ir2 : Fin 6 := 2
private def ir3 : Fin 6 := 3
private def ir4 : Fin 6 := 4
private def ir5 : Fin 6 := 5

private theorem ir2_ne_ir4 : ir2 ≠ ir4 := by decide
private theorem ir3_ne_ir4 : ir3 ≠ ir4 := by decide
private theorem ir4_ne_ir0 : ir4 ≠ ir0 := by decide
private theorem ir4_ne_ir2 : ir4 ≠ ir2 := by decide

private def setR6 (a b c d e f : Word) : RState 6 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private theorem setR6_0 (a b c d e f : Word) : setR6 a b c d e f ir0 = a := rfl
private theorem setR6_1 (a b c d e f : Word) : setR6 a b c d e f ir1 = b := rfl
private theorem setR6_2 (a b c d e f : Word) : setR6 a b c d e f ir2 = c := rfl
private theorem setR6_3 (a b c d e f : Word) : setR6 a b c d e f ir3 = d := rfl
private theorem setR6_4 (a b c d e f : Word) : setR6 a b c d e f ir4 = e := rfl

private theorem supd_setR6_0 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir0 x = setR6 x b c d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_1 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir1 x = setR6 a x c d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_2 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir2 x = setR6 a b x d e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_3 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir3 x = setR6 a b c x e f := by funext i; fin_cases i <;> rfl
private theorem supd_setR6_4 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir4 x = setR6 a b c d x f := by funext i; fin_cases i <;> rfl

private theorem stoList_setR6 (a b c d e f : Word) :
    stoList (setR6 a b c d e f) = [a, b, c, d, e, f] := rfl

private theorem rtotalLen_setR6 (a b c d e f : Word) :
    rtotalLen (setR6 a b c d e f) =
      a.length + b.length + c.length + d.length + e.length + f.length := by
  unfold rtotalLen totalLen
  rw [stoList_setR6]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem initRState5_eq (x : Word) : initRState 5 x = setR6 x [] [] [] [] [] := by
  funext i; fin_cases i <;> rfl

private def repeatSeqR {n : Nat} : Nat → RProg n → RProg n
  | 0, _ => .nop
  | m + 1, body => .seq body (repeatSeqR m body)

private def arenaTailBits (k cM dM : Nat) (x : Word) : Word :=
  x.flatMap (fun b => if b then [true, false] else [false, true]) ++
    List.replicate (2 * (k + 1)) true ++
    List.replicate (2 * (cM * (x.length + 1) ^ dM + 1)) false ++
    [true, true]

private def arenaInitBits (k cM dM : Nat) (x : Word) : Word :=
  [false, false, true, true] ++ arenaTailBits k cM dM x

private def initLenRevProg : RProg 6 :=
  .seq (.whilePop ir0 (.seq (.pushBit ir1 false) (.pushBit ir3 false))
      (.seq (.pushBit ir1 true) (.pushBit ir3 false)))
    (.pushBit ir3 false)

private theorem whilePop_revLen_run :
    ∀ (x b1 b3 : Word),
      RRun (.whilePop ir0 (.seq (.pushBit ir1 false) (.pushBit ir3 false))
          (.seq (.pushBit ir1 true) (.pushBit ir3 false)))
        (setR6 x b1 [] b3 [] [])
        (setR6 [] (x.reverse ++ b1) [] (List.replicate x.length false ++ b3) [] [])
        (3 * x.length + 1)
        (2 * x.length + b1.length + b3.length)
  | [], b1, b3 => by
      simpa [rtotalLen_setR6] using RRun.whileNil (setR6_0 [] b1 [] b3 [] [])
  | b :: bs, b1, b3 => by
      have hb1 : RRun (.pushBit ir1 b) (setR6 bs b1 [] b3 [] [])
          (setR6 bs (b :: b1) [] b3 [] []) 1 (bs.length + b1.length + b3.length + 1) := by
        simpa [setR6_1, supd_setR6_1, rtotalLen_setR6] using RRun.pushBit ir1 b (setR6 bs b1 [] b3 [] [])
      have hb2 : RRun (.pushBit ir3 false) (setR6 bs (b :: b1) [] b3 [] [])
          (setR6 bs (b :: b1) [] (false :: b3) [] []) 1 (bs.length + b1.length + b3.length + 2) := by
        have h := RRun.pushBit ir3 false (setR6 bs (b :: b1) [] b3 [] [])
        rw [setR6_3, supd_setR6_3, rtotalLen_setR6] at h
        simp only [List.length_nil, List.length_cons] at h
        exact h.mono le_rfl (by omega)
      have hbody : RRun (if b then (.seq (.pushBit ir1 true) (.pushBit ir3 false))
            else (.seq (.pushBit ir1 false) (.pushBit ir3 false)))
          (supd (setR6 (b :: bs) b1 [] b3 [] []) ir0 bs)
          (setR6 bs (b :: b1) [] (false :: b3) [] []) 2 (bs.length + b1.length + b3.length + 2) := by
        rw [supd_setR6_0]; cases b <;> exact (hb1.seq hb2).mono le_rfl (by omega)
      have hrest := whilePop_revLen_run bs (b :: b1) (false :: b3)
      have hw := RRun.whileCons (setR6_0 (b :: bs) b1 [] b3 [] []) hbody hrest
      have hw' : RRun (.whilePop ir0 (.seq (.pushBit ir1 false) (.pushBit ir3 false))
            (.seq (.pushBit ir1 true) (.pushBit ir3 false)))
          (setR6 (b :: bs) b1 [] b3 [] [])
          (setR6 [] (bs.reverse ++ (b :: b1)) [] (List.replicate bs.length false ++ (false :: b3)) [] [])
          (3 * (b :: bs).length + 1) (2 * (b :: bs).length + b1.length + b3.length) := by
        refine hw.mono (by simp only [List.length_cons]; omega) ?_
        simp only [rtotalLen_setR6, List.length_cons, List.length_nil]
        omega
      rw [show (b :: bs).reverse ++ b1 = bs.reverse ++ (b :: b1) by simp [List.reverse_cons, List.append_assoc],
        show List.replicate (b :: bs).length false ++ b3 = List.replicate bs.length false ++ (false :: b3) by
          simp only [List.length_cons, List.replicate_succ', List.append_assoc]; rfl]
      exact hw'

private def mulUnaryStepProg : RProg 6 :=
  .seq (.whilePop ir2 (.appendTo ir3 ir4) (.appendTo ir3 ir4)) (.revMove ir4 ir2)

private theorem whilePop_mulUnary_run :
    ∀ (a b r1 : Word) (N : Nat),
      RRun (.whilePop ir2 (.appendTo ir3 ir4) (.appendTo ir3 ir4))
        (setR6 [] r1 a (List.replicate N false) b [])
        (setR6 [] r1 [] (List.replicate N false) (List.replicate (a.length * N) false ++ b) [])
        (2 * a.length + 1)
        (r1.length + a.length + (a.length + 1) * N + b.length)
  | [], b, r1, N => by
      simpa [rtotalLen_setR6] using
        (RRun.whileNil (setR6_2 [] r1 [] (List.replicate N false) b [])).mono le_rfl
          (by simp only [rtotalLen_setR6, List.length_nil, List.length_replicate]; omega)
  | hd :: tl, b, r1, N => by
      have hstep : RRun (if hd then .appendTo ir3 ir4 else .appendTo ir3 ir4)
          (supd (setR6 [] r1 (hd :: tl) (List.replicate N false) b []) ir2 tl)
          (setR6 [] r1 tl (List.replicate N false) (List.replicate N false ++ b) [])
          1 (r1.length + tl.length + 2 * N + b.length) := by
        rw [supd_setR6_2]
        have ha := RRun.appendTo ir3_ne_ir4 (setR6 [] r1 tl (List.replicate N false) b [])
        rw [setR6_3, setR6_4, supd_setR6_4, rtotalLen_setR6] at ha
        simp only [List.length_nil, List.length_replicate] at ha
        cases hd <;> exact ha.mono le_rfl (by omega)
      have hrest := whilePop_mulUnary_run tl (List.replicate N false ++ b) r1 N
      simp only [List.length_append, List.length_replicate] at hrest
      have hw := RRun.whileCons (setR6_2 [] r1 (hd :: tl) (List.replicate N false) b []) hstep hrest
      have hrepl : List.replicate (tl.length * N) false ++ (List.replicate N false ++ b) =
          List.replicate ((hd :: tl).length * N) false ++ b := by
        rw [← List.append_assoc, ← List.replicate_add]
        simp only [List.length_cons, Nat.succ_mul]
      rw [hrepl] at hw
      refine hw.mono (by simp only [List.length_cons]; omega) ?_
      simp only [rtotalLen_setR6, List.length_nil, List.length_cons, List.length_replicate, Nat.succ_mul]
      omega

private theorem mulUnaryStep_run (r1 : Word) (A N : Nat) :
    RRun mulUnaryStepProg
      (setR6 [] r1 (List.replicate A false) (List.replicate N false) [] [])
      (setR6 [] r1 (List.replicate (A * N) false) (List.replicate N false) [] [])
      (2 * A + 2)
      (r1.length + A + (A + 1) * N) := by
  have h1 := whilePop_mulUnary_run (List.replicate A false) [] r1 N
  simp only [List.length_replicate, List.length_nil, List.append_nil, Nat.add_zero] at h1
  have h2 := RRun.revMove ir4_ne_ir2 (setR6 [] r1 [] (List.replicate N false) (List.replicate (A * N) false) [])
  rw [setR6_4, setR6_2, supd_setR6_2, supd_setR6_4, List.append_nil, List.reverse_replicate,
    rtotalLen_setR6] at h2
  simp only [List.length_nil, List.length_replicate] at h2
  exact (h1.seq h2).mono (by omega) (by
    have hmul : (A + 1) * N = A * N + N := by ring
    have hle : A * N ≤ (A + 1) * N := Nat.mul_le_mul_right N (Nat.le_succ A)
    omega)

private theorem repeatMulUnary_run :
    ∀ (d A N : Nat), 1 ≤ N → ∀ (r1 : Word),
      RRun (repeatSeqR d mulUnaryStepProg)
        (setR6 [] r1 (List.replicate A false) (List.replicate N false) [] [])
        (setR6 [] r1 (List.replicate (A * N ^ d) false) (List.replicate N false) [] [])
        (2 * d * (A * N ^ d) + 2 * d)
        (r1.length + 2 * (A * N ^ d) + N)
  | 0, A, N, _hN, r1 => by
      have h0 := RRun.nop (setR6 [] r1 (List.replicate A false) (List.replicate N false) [] [])
      rw [rtotalLen_setR6] at h0
      simp only [List.length_nil, List.length_replicate, Nat.pow_zero, Nat.mul_one, repeatSeqR] at h0 ⊢
      exact h0.mono (Nat.zero_le _) (by omega)
  | d + 1, A, N, hN, r1 => by
      have h1 := mulUnaryStep_run r1 A N
      have h2 := repeatMulUnary_run d (A * N) N hN r1
      have hpow : A * N * N ^ d = A * N ^ (d + 1) := by rw [Nat.pow_succ']; rw [Nat.mul_assoc]
      have hpow2 : A * N ≤ A * N ^ (d + 1) := by
        rw [← hpow]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hN)
      have hleA : A ≤ A * N := Nat.le_mul_of_pos_right _ hN
      have hle1 : (A + 1) * N = A * N + N := by ring
      rw [hpow] at h2
      have hseq := h1.seq h2
      refine hseq.mono ?_ ?_
      · have ha : A ≤ A * N ^ (d + 1) := le_trans hleA hpow2
        have hexp : 2 * (d + 1) * (A * N ^ (d + 1)) =
            2 * d * (A * N ^ (d + 1)) + 2 * (A * N ^ (d + 1)) := by ring
        omega
      · rw [hle1]; omega

private theorem repeatAppend24_run :
    ∀ (c P K : Nat) (r1 : Word),
      RRun (repeatSeqR c (.appendTo ir2 ir4))
        (setR6 [] r1 (List.replicate P false) [] (List.replicate K false) [])
        (setR6 [] r1 (List.replicate P false) [] (List.replicate (c * P + K) false) [])
        c
        (r1.length + (c + 1) * P + K)
  | 0, P, K, r1 => by
      have h0 := RRun.nop (setR6 [] r1 (List.replicate P false) [] (List.replicate K false) [])
      rw [rtotalLen_setR6] at h0
      simp only [List.length_nil, List.length_replicate, Nat.zero_mul, Nat.zero_add,
        Nat.one_mul, repeatSeqR] at h0 ⊢
      exact h0.mono le_rfl (by omega)
  | c + 1, P, K, r1 => by
      have h1 := RRun.appendTo ir2_ne_ir4
        (setR6 [] r1 (List.replicate P false) [] (List.replicate K false) [])
      rw [setR6_2, setR6_4, supd_setR6_4, ← List.replicate_add, rtotalLen_setR6] at h1
      simp only [List.length_nil, List.length_replicate] at h1
      have h2 := repeatAppend24_run c P (P + K) r1
      have hadd : c * P + (P + K) = (c + 1) * P + K := by ring
      rw [hadd] at h2
      have hmul : (c + 1 + 1) * P = (c + 1) * P + P := by ring
      exact (h1.seq h2).mono (by omega) (by rw [hmul]; omega)

private def encSym4WordProg : RProg 6 :=
  .whilePop ir1 (.seq (.pushBit ir0 true) (.pushBit ir0 false))
    (.seq (.pushBit ir0 false) (.pushBit ir0 true))

private theorem encSym4Word_run :
    ∀ (w r0 : Word),
      RRun encSym4WordProg
        (setR6 r0 w [] [] [] [])
        (setR6 (w.reverse.flatMap (fun b => if b then [true, false] else [false, true]) ++ r0)
          [] [] [] [] [])
        (3 * w.length + 1)
        (r0.length + 2 * w.length)
  | [], r0 => by
      exact (RRun.whileNil (setR6_1 r0 [] [] [] [] [])).mono le_rfl (by simp [rtotalLen_setR6])
  | b :: bs, r0 => by
      have hb1 : RRun (.pushBit ir0 (if b then false else true)) (setR6 r0 bs [] [] [] [])
          (setR6 ((if b then false else true) :: r0) bs [] [] [] []) 1 (r0.length + bs.length + 1) := by
        have h := RRun.pushBit ir0 (if b then false else true) (setR6 r0 bs [] [] [] [])
        rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h
        simp only [List.length_nil] at h
        exact h.mono le_rfl (by omega)
      have hb2 : RRun (.pushBit ir0 (if b then true else false))
          (setR6 ((if b then false else true) :: r0) bs [] [] [] [])
          (setR6 ((if b then [true, false] else [false, true]) ++ r0) bs [] [] [] []) 1
          (r0.length + bs.length + 2) := by
        have h := RRun.pushBit ir0 (if b then true else false)
          (setR6 ((if b then false else true) :: r0) bs [] [] [] [])
        rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h
        cases b <;> exact h.mono le_rfl (by simp only [List.length_nil, List.length_cons]; omega)
      have hbody : RRun (if b then (.seq (.pushBit ir0 false) (.pushBit ir0 true))
            else (.seq (.pushBit ir0 true) (.pushBit ir0 false)))
          (supd (setR6 r0 (b :: bs) [] [] [] []) ir1 bs)
          (setR6 ((if b then [true, false] else [false, true]) ++ r0) bs [] [] [] [])
          2 (r0.length + bs.length + 2) := by
        rw [supd_setR6_1]; cases b <;> exact (hb1.seq hb2).mono le_rfl (by omega)
      have hrest := encSym4Word_run bs ((if b then [true, false] else [false, true]) ++ r0)
      have hw := RRun.whileCons (setR6_1 r0 (b :: bs) [] [] [] []) hbody hrest
      have hl : ((if b then [true, false] else [false, true]) ++ r0).length = r0.length + 2 := by
        cases b <;> simp
      have happ : bs.reverse.flatMap (fun x => if x then [true, false] else [false, true]) ++
            ((if b then [true, false] else [false, true]) ++ r0) =
          (b :: bs).reverse.flatMap (fun x => if x then [true, false] else [false, true]) ++ r0 := by
        simp [List.reverse_cons, List.flatMap_append, List.append_assoc]
      rw [happ] at hw
      refine hw.mono (by simp only [List.length_cons]; omega) ?_
      rw [rtotalLen_setR6, hl]
      simp only [List.length_nil, List.length_cons]
      omega

private def arenaTail4Prog (k : Nat) : RProg 6 :=
  .seq (.pushBit ir0 true) <|
  .seq (.pushBit ir0 true) <|
  .seq (.appendTo ir4 ir0) <|
  .seq (.clear ir4) <|
  .seq (pushConstR ir0 (List.replicate (2 * (k + 1)) true)) <|
  .seq encSym4WordProg <|
    pushConstR ir0 [false, false, true, true]

private def arenaTail3Prog (k cM : Nat) : RProg 6 :=
  .seq (repeatSeqR cM (.appendTo ir2 ir4)) <|
  .seq (.clear ir2) <|
  .seq (.pushBit ir4 false) <|
  .seq (.copyTo ir4 ir2) <|
  .seq (.appendTo ir2 ir4) <|
  .seq (.clear ir2) <|
    arenaTail4Prog k

private def arenaTail2Prog (k cM dM : Nat) : RProg 6 :=
  .seq (.pushBit ir2 false) <|
  .seq (repeatSeqR dM mulUnaryStepProg) <|
  .seq (.clear ir3) <|
    arenaTail3Prog k cM

private def arenaInitRProg (k cM dM : Nat) : RProg 6 :=
  .seq initLenRevProg (arenaTail2Prog k cM dM)

private theorem encWordSym4_bits_len :
    ∀ w : Word, (w.flatMap (fun b => if b then [true, false] else [false, true])).length = 2 * w.length
  | [] => rfl
  | b :: bs => by
      have ih := encWordSym4_bits_len bs
      cases b
      · change ([false, true] ++ bs.flatMap (fun x => if x then [true, false] else [false, true])).length =
          2 * (bs.length + 1)
        rw [List.length_append, ih]
        show 2 + 2 * bs.length = 2 * (bs.length + 1)
        omega
      · change ([true, false] ++ bs.flatMap (fun x => if x then [true, false] else [false, true])).length =
          2 * (bs.length + 1)
        rw [List.length_append, ih]
        show 2 + 2 * bs.length = 2 * (bs.length + 1)
        omega

private theorem arenaInitRProg_run (k cM dM : Nat) (x : Word) :
    let P := (x.length + 1) ^ dM
    let T := (4 * dM + cM + 1) * P + (6 * x.length + 2 * k + 22)
    let M := 2 * x.length + (4 * cM + 2) * P + 2 * k + 10
    RRun (arenaInitRProg k cM dM) (initRState 5 x)
      (setR6 (arenaInitBits k cM dM x) [] [] [] [] []) T M := by
  intro P T M
  let N := x.length + 1
  let B := cM * P + 1
  have hN : 1 ≤ N := Nat.succ_pos _
  have hP : 1 ≤ P := Nat.pow_pos hN
  rw [initRState5_eq]
  have h1a := whilePop_revLen_run x [] []
  simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1a
  have h1b := RRun.pushBit ir3 false
    (setR6 [] x.reverse [] (List.replicate x.length false) [] [])
  rw [setR6_3, supd_setR6_3, rtotalLen_setR6, List.length_nil, List.length_reverse,
    List.length_replicate, ← List.replicate_succ] at h1b
  have h1 : RRun initLenRevProg (setR6 x [] [] [] [] [])
      (setR6 [] x.reverse [] (List.replicate N false) [] [])
      (3 * x.length + 2) (2 * x.length + 1) :=
    (h1a.seq h1b).mono le_rfl (by omega)
  have h2a := RRun.pushBit ir2 false (setR6 [] x.reverse [] (List.replicate N false) [] [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6, List.length_nil, List.length_reverse,
    List.length_replicate] at h2a
  have h2b := repeatMulUnary_run dM 1 N hN x.reverse
  have hNP : N ^ dM = P := rfl
  simp only [Nat.one_mul, List.length_reverse, hNP] at h2b
  have h2c := RRun.clear ir3
    (setR6 [] x.reverse (List.replicate P false) (List.replicate N false) [] [])
  rw [supd_setR6_3, rtotalLen_setR6] at h2c
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h2c
  have h3a := repeatAppend24_run cM P 0 x.reverse
  simp only [List.length_reverse, Nat.add_zero] at h3a
  have h3b := RRun.clear ir2
    (setR6 [] x.reverse (List.replicate P false) [] (List.replicate (cM * P) false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h3b
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h3b
  have h3c := RRun.pushBit ir4 false
    (setR6 [] x.reverse [] [] (List.replicate (cM * P) false) [])
  rw [setR6_4, supd_setR6_4, rtotalLen_setR6, ← List.replicate_succ] at h3c
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h3c
  have h3d := RRun.copyTo ir4_ne_ir2
    (setR6 [] x.reverse [] [] (List.replicate B false) [])
  rw [setR6_4, supd_setR6_2, rtotalLen_setR6] at h3d
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h3d
  have h3e := RRun.appendTo ir2_ne_ir4
    (setR6 [] x.reverse (List.replicate B false) [] (List.replicate B false) [])
  rw [setR6_2, setR6_4, supd_setR6_4, ← List.replicate_add, rtotalLen_setR6] at h3e
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h3e
  have h3f := RRun.clear ir2
    (setR6 [] x.reverse (List.replicate B false) [] (List.replicate (B + B) false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h3f
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h3f
  have hcM1 : (cM + 1) * P = cM * P + P := by ring
  have hB_eq : B = cM * P + 1 := rfl
  have h4a := RRun.pushBit ir0 true
    (setR6 [] x.reverse [] [] (List.replicate (B + B) false) [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4a
  simp only [List.length_nil, List.length_reverse, List.length_replicate] at h4a
  have h4b := RRun.pushBit ir0 true
    (setR6 [true] x.reverse [] [] (List.replicate (B + B) false) [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4b
  simp only [List.length_nil, List.length_cons, List.length_reverse, List.length_replicate] at h4b
  have h4c := RRun.appendTo ir4_ne_ir0
    (setR6 [true, true] x.reverse [] [] (List.replicate (B + B) false) [])
  rw [setR6_4, setR6_0, supd_setR6_0, rtotalLen_setR6] at h4c
  simp only [List.length_nil, List.length_cons, List.length_reverse, List.length_replicate] at h4c
  have h4d := RRun.clear ir4
    (setR6 (List.replicate (B + B) false ++ [true, true]) x.reverse [] []
      (List.replicate (B + B) false) [])
  rw [supd_setR6_4, rtotalLen_setR6] at h4d
  simp only [List.length_nil, List.length_append, List.length_cons, List.length_reverse,
    List.length_replicate] at h4d
  let s_after_4d := List.replicate (B + B) false ++ [true, true]
  have h4e := pushConstR_run ir0 (List.replicate (2 * (k + 1)) true)
    (setR6 s_after_4d x.reverse [] [] [] [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4e
  simp only [List.length_nil, List.length_replicate, List.length_reverse, List.length_append,
    List.length_cons, s_after_4d] at h4e
  let s_after_4e := List.replicate (2 * (k + 1)) true ++ s_after_4d
  have h4f := encSym4Word_run x.reverse s_after_4e
  rw [List.reverse_reverse, List.length_reverse] at h4f
  have hs4e_len : s_after_4e.length = 2 * (k + 1) + (B + B) + 2 := by
    simp only [s_after_4e, s_after_4d, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  rw [hs4e_len] at h4f
  have h4g := pushConstR_run ir0 [false, false, true, true]
    (setR6 (x.flatMap (fun b => if b then [true, false] else [false, true]) ++ s_after_4e)
      [] [] [] [] [])
  rw [setR6_0, supd_setR6_0, rtotalLen_setR6] at h4g
  have hfm_len :
      (x.flatMap (fun b => if b then [true, false] else [false, true])).length = 2 * x.length :=
    encWordSym4_bits_len x
  simp only [List.length_nil, List.length_append, List.length_cons, hfm_len, hs4e_len] at h4g
  have hfin_eq : [false, false, true, true] ++
      (x.flatMap (fun b => if b then [true, false] else [false, true]) ++ s_after_4e) =
      arenaInitBits k cM dM x := by
    simp only [arenaInitBits, arenaTailBits, s_after_4e, s_after_4d, B,
      show cM * P + 1 + (cM * P + 1) = 2 * (cM * (x.length + 1) ^ dM + 1) by
        dsimp only [P]; omega,
      List.append_assoc]
  rw [hfin_eq] at h4g
  have h4Q : 4 * cM * P = 4 * (cM * P) := by ring
  have h4 : RRun (arenaTail4Prog k)
      (setR6 [] x.reverse [] [] (List.replicate (B + B) false) [])
      (setR6 (arenaInitBits k cM dM x) [] [] [] [] [])
      (3 * x.length + 2 * k + 11) (2 * x.length + 4 * cM * P + 2 * k + 10) := by
    refine (h4a.seq (h4b.seq (h4c.seq (h4d.seq (h4e.seq (h4f.seq h4g)))))).mono ?_ ?_
    · omega
    · rw [h4Q]
      simp only [hB_eq, Nat.max_le]; omega
  have h34 : RRun (arenaTail3Prog k cM)
      (setR6 [] x.reverse (List.replicate P false) [] [] [])
      (setR6 (arenaInitBits k cM dM x) [] [] [] [] [])
      (cM + 3 * x.length + 2 * k + 16)
      (2 * x.length + 4 * cM * P + P + 2 * k + 10) := by
    rw [hcM1] at h3a
    rw [h4Q] at h4 ⊢
    dsimp only [B] at h3d h3e h3f
    refine (h3a.seq (h3b.seq (h3c.seq (h3d.seq (h3e.seq (h3f.seq h4)))))).mono ?_ ?_
    · omega
    · simp only [Nat.max_le]; omega
  have h234 : RRun (arenaTail2Prog k cM dM)
      (setR6 [] x.reverse [] (List.replicate N false) [] [])
      (setR6 (arenaInitBits k cM dM x) [] [] [] [] [])
      (2 * dM * P + 2 * dM + cM + 3 * x.length + 2 * k + 18)
      (2 * x.length + 4 * cM * P + 2 * P + 2 * k + 10) := by
    dsimp only [N] at h2a h2b h2c
    rw [h4Q] at h34 ⊢
    refine (h2a.seq (h2b.seq (h2c.seq h34))).mono ?_ ?_
    · omega
    · simp only [Nat.max_le]; omega
  have h2dm : 2 * dM ≤ 2 * dM * P := Nat.le_mul_of_pos_right _ hP
  have h4dM : 4 * dM * P = 2 * (2 * dM * P) := by ring
  have hcMP : cM ≤ cM * P := Nat.le_mul_of_pos_right _ hP
  have h4cM2 : (4 * cM + 2) * P = 4 * cM * P + 2 * P := by ring
  have hmulT : (4 * dM + cM + 1) * P = 4 * dM * P + cM * P + P := by ring
  refine (h1.seq h234).mono ?_ ?_
  · dsimp only [T]
    rw [hmulT, h4dM]
    omega
  · dsimp only [M]
    rw [h4cM2]
    simp only [Nat.max_le]; omega

private theorem arenaInitRProg_poly_run (k cM dM : Nat) (x : Word) :
    let P₁ := (x.length + 1) ^ (dM + 1)
    let C_t := 4 * dM + cM + 2 * k + 29
    let C_m := 4 * cM + 2 * k + 14
    RRun (arenaInitRProg k cM dM) (initRState 5 x)
      (setR6 (arenaInitBits k cM dM x) [] [] [] [] []) (C_t * P₁) (C_m * P₁) := by
  intro P₁ C_t C_m
  have h := arenaInitRProg_run k cM dM x
  have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hP_le : (x.length + 1) ^ dM ≤ P₁ := by
    dsimp only [P₁]; rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hn
  have h1_le : 1 ≤ P₁ := Nat.pow_pos hn
  have hx_le : x.length + 1 ≤ P₁ := Nat.le_self_pow (Nat.succ_ne_zero dM) _
  have hm1 : (4 * dM + cM + 1) * (x.length + 1) ^ dM ≤ (4 * dM + cM + 1) * P₁ :=
    Nat.mul_le_mul_left _ hP_le
  have hm2 : (4 * cM + 2) * (x.length + 1) ^ dM ≤ (4 * cM + 2) * P₁ :=
    Nat.mul_le_mul_left _ hP_le
  have ht : (4 * dM + cM + 1) * (x.length + 1) ^ dM + (6 * x.length + 2 * k + 22) ≤ C_t * P₁ := by
    have hmul : C_t * P₁ = (4 * dM + cM + 1) * P₁ + (6 + 2 * k + 22) * P₁ := by
      dsimp only [C_t]; ring
    have hx6 : 6 * x.length ≤ 6 * P₁ := by omega
    have hk22 : 2 * k + 22 ≤ (2 * k + 22) * P₁ := Nat.le_mul_of_pos_right _ h1_le
    have hmul2 : (6 + 2 * k + 22) * P₁ = 6 * P₁ + (2 * k + 22) * P₁ := by ring
    omega
  have hm : 2 * x.length + (4 * cM + 2) * (x.length + 1) ^ dM + 2 * k + 10 ≤ C_m * P₁ := by
    have hmul : C_m * P₁ = (4 * cM + 2) * P₁ + (2 + 2 * k + 10) * P₁ := by
      dsimp only [C_m]; ring
    have hx2 : 2 * x.length ≤ 2 * P₁ := by omega
    have hk10 : 2 * k + 10 ≤ (2 * k + 10) * P₁ := Nat.le_mul_of_pos_right _ h1_le
    have hmul2 : (2 + 2 * k + 10) * P₁ = 2 * P₁ + (2 * k + 10) * P₁ := by ring
    omega
  exact h.mono ht hm

private def liftR6 {n : Nat} (s : RState n) : SState (n + 4) :=
  fun i => if h : i.val < n then s ⟨i.val, h⟩ else []

private theorem liftR6_setR6_stoList (w : Word) :
    stoList (liftR6 (setR6 w [] [] [] [] [])) = w :: List.replicate 9 [] := rfl

private theorem stoList_initSState_core (k : Nat) (x : Word) :
    stoList (initSState k x) = x :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList])
  intro i _ _
  simp only [stoList, List.getElem_map, List.getElem_finRange, initSState]
  cases i with | zero => rfl | succ _ => simp

private theorem warena_replicate_nil_core : ∀ n : Nat, warena (List.replicate n []) = blanks n
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, warena, wslot, blanks, warena_replicate_nil_core n]

private theorem flatMap_encSym4_map_symOfBit :
    ∀ w : Word, (w.map symOfBit).flatMap encSym4 =
      (w.flatMap (fun b => if b then [true, false] else [false, true])).map some
  | [] => rfl
  | b :: bs => by
      have ih := flatMap_encSym4_map_symOfBit bs
      cases b
      · simp only [List.map_cons, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
          symOfBit, symZero, encSym4, sym4Bits, List.cons_append, List.nil_append] at ih ⊢
        rw [ih]
      · simp only [List.map_cons, List.flatMap_cons, ↓reduceIte,
          symOfBit, symOne, encSym4, sym4Bits, List.cons_append, List.nil_append] at ih ⊢
        rw [ih]

private theorem flatMap_encSlot4_replicate_nil :
    ∀ n : Nat, (List.replicate n ([] : Word)).flatMap encSlot4 = List.replicate n symSep
  | 0 => rfl
  | n + 1 => by
      simp only [List.replicate_succ, List.flatMap_cons, encSlot4, List.map_nil, List.nil_append,
        List.singleton_append, flatMap_encSlot4_replicate_nil n]

private theorem flatMap_encSym4_replicate_sep :
    ∀ n : Nat, (List.replicate n symSep).flatMap encSym4 = (List.replicate (2 * n) true).map some
  | 0 => rfl
  | n + 1 => by
      rw [List.replicate_succ, List.flatMap_cons, flatMap_encSym4_replicate_sep n,
        show 2 * (n + 1) = 2 + 2 * n by omega, List.replicate_add, List.map_append]
      rfl

private theorem encSym4_arenaTape_eq (k cM dM nl nr : Nat) (x : Word) :
    let Cap := cM * (x.length + 1) ^ dM + x.length
    bmTapeOfCell (blanks nl) (blanks nr) (arenaTape Cap (initSState k x)) =
      ([some false, some false] ++ blanks nl, some true,
        some true :: ((arenaTailBits k cM dM x).map some ++ blanks nr)) := by
  intro Cap
  have hcap_diff : Cap - totalLen (initSState k x) + 1 = cM * (x.length + 1) ^ dM + 1 := by
    have htot : totalLen (initSState k x) = x.length := by
      unfold totalLen
      rw [stoList_initSState_core]
      simp [List.sum_replicate]
    omega
  have henc_blank : ∀ n : Nat, (List.replicate n symBlank).flatMap encSym4 =
      (List.replicate (2 * n) false).map some := fun n => by
    induction n with
    | zero => rfl
    | succ n' ih =>
        rw [List.replicate_succ, List.flatMap_cons, ih, show 2 * (n' + 1) = 2 + 2 * n' by omega,
          List.replicate_add, List.map_append]
        rfl
  have hflat : (encSlots4 (initSState k x) ++
      List.replicate (Cap - totalLen (initSState k x) + 1) symBlank ++ [symSep]).flatMap encSym4 =
      (arenaTailBits k cM dM x).map some := by
    unfold encSlots4 arenaTailBits
    rw [hcap_diff, stoList_initSState_core, List.flatMap_cons, flatMap_encSlot4_replicate_nil, encSlot4]
    simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [flatMap_encSym4_map_symOfBit]
    have hsep1 : encSym4 symSep ++ (List.replicate k symSep).flatMap encSym4 =
        (List.replicate (2 * (k + 1)) true).map some := by
      have heq : encSym4 symSep ++ (List.replicate k symSep).flatMap encSym4 =
          (List.replicate (k + 1) symSep).flatMap encSym4 := by
        rw [List.replicate_succ, List.flatMap_cons]
      exact heq.trans (flatMap_encSym4_replicate_sep (k + 1))
    rw [← List.append_assoc (encSym4 symSep), hsep1, henc_blank]
    simp [encSym4, symSep, sym4Bits]
  unfold bmTapeOfCell arenaTape
  rw [hflat]
  rfl

private theorem initSState_pad_tape_congr (x : Word) :
    BinaryMachine.toConfig (0, rView (blanks 0) (warena (stoList (initSState 9 x)) ++ blanks 1)) =
      BinaryMachine.toConfig (BinaryMachine.initial x) := by
  rw [stoList_initSState_core, warena, wslot, warena_replicate_nil_core, List.append_assoc,
    List.append_assoc,
    show [none] ++ (blanks 9 ++ blanks 1) = List.replicate 11 none by
      simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]]
  cases x with
  | nil =>
      rw [show ([].map some ++ List.replicate 11 none : List BinaryMachine.Symbol) =
          none :: List.replicate 10 none by simp [List.replicate_succ]]
      simpa [rView, blanks, BinaryMachine.initial] using BinaryTapeCongruence.padding _ [] [] none 0 10
  | cons b xs =>
      simpa [rView, blanks, BinaryMachine.initial] using
        BinaryTapeCongruence.padding _ [] (xs.map some) (some b) 0 11

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := nat_le_two_pow n
      rw [Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

/-- **Compile Any Exponential-Time / Polynomial-Space `SProg (k + 1)` to `BMPSpaceWitness`.**
Uses a polynomial-time `RProg 6` phase-1 arena setup followed by the zero-growth in-place
`CellTM` execution of `wrapDeciderCell (compileSProgCell P)`. -/
private theorem bmPSpaceWitness_of_setup_core {k : Nat} {L : Word → Bool} (P : SProg (k + 1))
    (cM dM timeC : Nat) (Psetup : SProg 10)
    (hsetup : ∀ x : Word, ∃ tr mr,
      tr ≤ (4 * dM + cM + 2 * k + 29) * (x.length + 1) ^ (dM + 1) ∧
      mr ≤ (4 * cM + 2 * k + 14) * (x.length + 1) ^ (dM + 1) ∧
      ∃ ts ms, ts ≤ 16 * tr * (mr + 1) ∧ ms ≤ 4 * mr + 6 ∧
      SRuns Psetup (initSState 9 x) ts ms
        (liftR6 (setR6 (arenaInitBits k cM dM x) [] [] [] [] [])))
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ 2 ^ (timeC * (cM * (x.length + 1) ^ dM + x.length + 1)) ∧
      m ≤ cM * (x.length + 1) ^ dM ∧
      SRuns P (initSState k x) t m s' ∧
      (s' ⟨0, Nat.succ_pos k⟩).head?.getD false = L x) :
    InBM_PSPACE L := by
  let Bsetup : Block 1 := (compileSProg Psetup).seq ((Block.atom 2).seq (Block.atom 2))
  let Bcell : CellBlock 0 := wrapDeciderCell (compileSProgCell P)
  let cellRows := Bcell.rows 0 Fin.elim0
  have hcell_pos : 0 < cellRows.length := by
    rw [Bcell.rows_len]
    change 0 < (compileSProgCell P).len + (1 + 1)
    omega
  let Mcell := cellTMOfRows cellRows hcell_pos
  let prog := Bsetup.rows 0 (fun _ => Bsetup.len) ++ compileCellTMRows Mcell Bsetup.len
  let C_t := 4 * dM + cM + 2 * k + 29
  let C_m := 4 * cM + 2 * k + 14
  let C_s := 16 * C_t * (C_m + 1)
  let C_m1 := 4 * C_m + 17
  let spaceC := 16 * C_s * C_m1 + 2
  let spaceD := 3 * (dM + 1)
  refine ⟨⟨prog, spaceC, spaceD, timeC + 7, fun x => ?_⟩⟩
  intro S_wit
  have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hP1_pos : 1 ≤ (x.length + 1) ^ (dM + 1) := Nat.pow_pos hx1
  obtain ⟨t₂, m₂, s₂', ht₂, hm₂, hruns₂, hout₂⟩ := hspec x
  obtain ⟨tr, mr, htr, hmr, ts, ms, hts, hms, hsr⟩ := hsetup x
  have hinst_setup : Installed Bsetup prog 0 (fun _ => Bsetup.len) := by
    refine ⟨by simp [prog, Bsetup.rows_length, compileCellTMRows_len],
      by simp [prog, Bsetup.rows_length, compileCellTMRows_len],
      fun j hj => ?_⟩
    rw [Nat.zero_add]
    exact List.getElem?_append_left (by rw [Bsetup.rows_length]; exact hj)
  have hinst_cellTM : CellTMInstalled Mcell prog Bsetup.len := by
    refine ⟨by simp only [prog, List.length_append, Bsetup.rows_length, compileCellTMRows_len, le_refl],
      fun j hj => ?_⟩
    rw [List.getElem?_append_right (by rw [Bsetup.rows_length]; exact Nat.le_add_right _ _),
      Bsetup.rows_length, Nat.add_sub_cancel_left]
  have hinst_sp : Installed (compileSProg Psetup) prog 0 (exits1 (compileSProg Psetup).len) := by
    have h1 := hinst_setup.seq_left (Or.inl Nat.zero_lt_one)
    simpa only [entry_of_pos (show 0 < ((Block.atom 2).seq (Block.atom 2)).len from by decide),
      Nat.zero_add] using h1
  have hinst_mv : Installed ((Block.atom 2).seq (Block.atom 2)) prog (compileSProg Psetup).len
      (fun _ => Bsetup.len) := by
    simpa [Nat.zero_add] using hinst_setup.seq_right
  have hinst_mv1 : Installed (Block.atom 2) prog (compileSProg Psetup).len
      (exits1 ((compileSProg Psetup).len + 1)) := by
    have h := hinst_mv.seq_left (Or.inl Nat.zero_lt_one)
    simpa only [entry_of_pos (show 0 < (Block.atom 2).len from by decide),
      show (Block.atom 2).len = 1 from rfl] using h
  have hinst_mv2 : Installed (Block.atom 2) prog ((compileSProg Psetup).len + 1)
      (fun _ => Bsetup.len) := by
    simpa [Nat.add_assoc] using hinst_mv.seq_right
  obtain ⟨T₁, nl', nr', hT₁, hex_sp⟩ := compileSProg_exec hsr hinst_sp 0 0
  have hent_sp : entry (compileSProg Psetup) 0 (exits1 (compileSProg Psetup).len) = 0 := by
    unfold entry; split_ifs <;> first | assumption | rfl
  rw [hent_sp] at hex_sp
  let Cap := cM * (x.length + 1) ^ dM + x.length
  have hmid_warena :
      rView (blanks nl') (warena (stoList (liftR6 (setR6 (arenaInitBits k cM dM x) [] [] [] [] []))) ++
        blanks (nr' + 1)) =
      (blanks nl', some false,
        some false :: some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))) := by
    rw [liftR6_setR6_stoList, warena, wslot, warena_replicate_nil_core, List.append_assoc,
      List.append_assoc,
      show [none] ++ (blanks 9 ++ blanks (nr' + 1)) = blanks (nr' + 11) by
        unfold blanks
        rw [← List.replicate_add, List.singleton_append, ← List.replicate_succ]
        congr 1; omega]
    rfl
  rw [hmid_warena] at hex_sp
  have hmv1 := Block.atom_exec (op := 2) hinst_mv1
    (t := (blanks nl', some false,
      some false :: some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))))
    (t' := (some false :: blanks nl', some false,
      some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))))
    rfl
  have hmv2 := Block.atom_exec (op := 2) hinst_mv2
    (t := (some false :: blanks nl', some false,
      some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))))
    (t' := ([some false, some false] ++ blanks nl', some true,
      some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))))
    rfl
  have hex_mv1 : Executes (BinaryMachine.step prog)
      ((compileSProg Psetup).len,
        (blanks nl', some false,
          some false :: some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))))
      1
      ((compileSProg Psetup).len + 1,
        (some false :: blanks nl', some false,
          some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11)))) := hmv1
  have hex_mv2 : Executes (BinaryMachine.step prog)
      ((compileSProg Psetup).len + 1,
        (some false :: blanks nl', some false,
          some true :: some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11))))
      1
      (Bsetup.len,
        ([some false, some false] ++ blanks nl', some true,
          some true :: ((arenaTailBits k cM dM x).map some ++ blanks (nr' + 11)))) := by
    simpa [Bsetup, Block.seq, Nat.add_assoc] using hmv2
  rw [← encSym4_arenaTape_eq k cM dM nl' (nr' + 11) x] at hex_mv2
  have hex_p1_std : Executes (BinaryMachine.step prog)
      (0, rView (blanks 0) (warena (stoList (initSState 9 x)) ++ blanks 1))
      (T₁ + 2)
      (Bsetup.len, bmTapeOfCell (blanks nl') (blanks (nr' + 11)) (arenaTape Cap (initSState k x))) := by
    simpa [Nat.add_assoc] using execComp (execComp hex_sp hex_mv1) hex_mv2
  obtain ⟨mid, hex_p1, hmid_cfg⟩ := BinaryTapeCongruence.executes prog hex_p1_std
    (initSState_pad_tape_congr x)
  have hbe_p1_raw := boundedExec_of_executes hex_p1
  have hinit_len : (BinaryMachine.initial x).2.1.length + 1 + (BinaryMachine.initial x).2.2.2.length ≤
      x.length + 1 := by
    cases x with
    | nil => decide
    | cons b bs =>
        have hlen_c : (b :: bs).length = bs.length + 1 := rfl
        simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, List.length_nil,
          List.length_map]
        rw [hlen_c]
        omega
  have hT₁_poly : T₁ + 2 ≤ spaceC * (x.length + 1) ^ spaceD := by
    let P₁ := (x.length + 1) ^ (dM + 1)
    have htr' : tr ≤ C_t * P₁ := htr
    have hmr' : mr ≤ C_m * P₁ := hmr
    have hm_le : mr + 1 ≤ (C_m + 1) * P₁ := by
      have hmul : (C_m + 1) * P₁ = C_m * P₁ + P₁ := by ring
      omega
    have hts_le : ts ≤ C_s * P₁ ^ 2 := by
      have h1 : 16 * tr * (mr + 1) ≤ 16 * (C_t * P₁) * ((C_m + 1) * P₁) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 htr') hm_le
      have heq : 16 * (C_t * P₁) * ((C_m + 1) * P₁) = C_s * P₁ ^ 2 := by
        dsimp only [C_s]; rw [Nat.pow_two]; ring
      exact le_trans hts (h1.trans_eq heq)
    have hms_le : ms + 11 ≤ C_m1 * P₁ := by
      have hm4 : 4 * mr ≤ 4 * (C_m * P₁) := Nat.mul_le_mul_left 4 hmr'
      have h17 : 17 ≤ 17 * P₁ := Nat.le_mul_of_pos_right 17 hP1_pos
      have hmul : C_m1 * P₁ = 4 * (C_m * P₁) + 17 * P₁ := by dsimp only [C_m1]; ring
      omega
    have hT₁_le : T₁ ≤ 16 * C_s * C_m1 * P₁ ^ 3 := by
      have h1 : 16 * ts * (ms + 11) ≤ 16 * (C_s * P₁ ^ 2) * (C_m1 * P₁) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 16 hts_le) hms_le
      have heq : 16 * (C_s * P₁ ^ 2) * (C_m1 * P₁) = 16 * C_s * C_m1 * P₁ ^ 3 := by
        rw [Nat.pow_succ]; ring
      exact le_trans hT₁ (h1.trans_eq heq)
    have hP3 : P₁ ^ 3 = (x.length + 1) ^ spaceD := by
      dsimp only [P₁, spaceD]; rw [← Nat.pow_mul, Nat.mul_comm]
    have hP3_pos : 1 ≤ P₁ ^ 3 := Nat.pow_pos hP1_pos
    have hmul : spaceC * (x.length + 1) ^ spaceD =
        16 * C_s * C_m1 * P₁ ^ 3 + 2 * P₁ ^ 3 := by
      dsimp only [spaceC]; rw [← hP3]; ring
    omega
  have hS_p1_le : (BinaryMachine.initial x).2.1.length + 1 + (BinaryMachine.initial x).2.2.2.length +
      (T₁ + 2) ≤ S_wit := by
    dsimp only [S_wit]; omega
  have hbe_p1 := boundedExec_mono hS_p1_le hbe_p1_raw
  have hpreL : ∃ l0 ls, (arenaTape Cap (initSState k x)).leftRev = ls ++ [l0] :=
    ⟨symBlank, [], rfl⟩
  have hpreR : ∃ r0 rs, (arenaTape Cap (initSState k x)).right = rs ++ [r0] :=
    ⟨symSep, encSlots4 (initSState k x) ++
      List.replicate (Cap - totalLen (initSState k x) + 1) symBlank, rfl⟩
  obtain ⟨nl'', nr'', hmid_eq⟩ := cellTape_of_toConfig_eq
    (by simp [blanks]) (by simp [blanks]) hpreL hpreR hmid_cfg.symm
  have hmid_space : 2 * ((arenaTape Cap (initSState k x)).leftRev.length + 1 +
      (arenaTape Cap (initSState k x)).right.length) +
      (blanks nl'').length + (blanks nr'').length ≤ S_wit := by
    have hs := hbe_p1.2 (T₁ + 2) le_rfl mid hex_p1
    unfold SpaceBounded at hs
    rw [hmid_eq, bmTapeOfCell_len] at hs
    exact hs
  obtain ⟨steps_c, hsteps_c, q₁, t_fin, hex_c, hhalt_c⟩ :=
    wrapDeciderCell_exec (Nat.succ_pos k) hruns₂ Cap (by dsimp only [Cap]; omega)
  have hcell_count : (arenaTape Cap (initSState k x)).leftRev.length + 1 +
      (arenaTape Cap (initSState k x)).right.length = Cap + (k + 1) + 4 := by
    refine arenaTape_cell_count Cap (initSState k x) ?_
    have htot : totalLen (initSState k x) = x.length := by
      unfold totalLen; rw [stoList_initSState_core]; simp [List.sum_replicate]
    omega
  have hq0_eq : Bsetup.len + 24 * (cellEntry Bcell 0 Fin.elim0) = Bsetup.len := by
    have hbpos : 0 < Bcell.len := by
      change 0 < (compileSProgCell P).len + (1 + 1); omega
    rw [cellEntry_pos hbpos, Nat.mul_zero, Nat.add_zero]
  obtain ⟨final, bmSteps, hbmSteps, hbe_p2_raw, hhalt_fin⟩ :=
    cellExec_halt_boundedExec hinst_cellTM (blanks nl'') (blanks nr'') hex_c hhalt_c
  rw [hq0_eq, ← hmid_eq] at hbe_p2_raw
  have hbe_p2 := boundedExec_mono hmid_space hbe_p2_raw
  have hbe_all := boundedExec_comp hbe_p1 hbe_p2
  rw [hcell_count] at hmid_space
  have hCap_le_Swit : cM * (x.length + 1) ^ dM + x.length + 1 ≤ S_wit := by
    dsimp only [Cap] at hmid_space
    omega
  have hS_pos : 1 ≤ S_wit := by dsimp only [S_wit]; omega
  have hcell_bound : Cap + (k + 1) + 3 ≤ S_wit := by omega
  have ht₂_le : t₂ ≤ 2 ^ (timeC * S_wit) :=
    le_trans ht₂ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left timeC hCap_le_Swit))
  have hbm_le : T₁ + 2 + bmSteps ≤ 2 ^ ((timeC + 7) * S_wit) := by
    have hSwit_pow : S_wit ≤ 2 ^ S_wit := nat_le_two_pow S_wit
    have hmul_pow : 28 * t₂ * S_wit ≤ 2 ^ ((timeC + 6) * S_wit) := by
      have h28 : 28 ≤ 2 ^ 5 := by decide
      have h1 : 28 * S_wit ≤ 2 ^ 5 * 2 ^ S_wit := Nat.mul_le_mul h28 hSwit_pow
      rw [← Nat.pow_add] at h1
      have h5s : 5 + S_wit ≤ 6 * S_wit := by omega
      have h2 : 28 * S_wit ≤ 2 ^ (6 * S_wit) := le_trans h1 (Nat.pow_le_pow_right (by decide) h5s)
      rw [show 28 * t₂ * S_wit = t₂ * (28 * S_wit) by ring]
      have h4 := Nat.mul_le_mul ht₂_le h2
      rw [← Nat.pow_add, show timeC * S_wit + 6 * S_wit = (timeC + 6) * S_wit by ring] at h4
      exact h4
    have hp1_10 : T₁ + 2 + 10 ≤ 2 ^ ((timeC + 6) * S_wit) := by
      have h16 : 16 * S_wit ≤ 2 ^ 4 * 2 ^ S_wit := Nat.mul_le_mul (by decide) hSwit_pow
      rw [← Nat.pow_add] at h16
      have hle1 : T₁ + 2 + 10 ≤ 16 * S_wit := by omega
      have hle2 : 4 + S_wit ≤ (timeC + 6) * S_wit := by
        have : 5 * S_wit ≤ (timeC + 6) * S_wit := Nat.mul_le_mul_right S_wit (by omega)
        omega
      exact le_trans (le_trans hle1 h16) (Nat.pow_le_pow_right (by decide) hle2)
    have hadd_pows : 2 ^ ((timeC + 6) * S_wit) + 2 ^ ((timeC + 6) * S_wit) ≤
        2 ^ ((timeC + 7) * S_wit) := by
      have heq : 2 ^ ((timeC + 6) * S_wit) + 2 ^ ((timeC + 6) * S_wit) =
          2 ^ ((timeC + 6) * S_wit + 1) := by
        rw [Nat.pow_succ']; ring
      rw [heq]
      exact Nat.pow_le_pow_right (by decide) (by
        have : (timeC + 7) * S_wit = (timeC + 6) * S_wit + S_wit := by ring
        omega)
    have hstep1 : T₁ + 2 + bmSteps ≤ (T₁ + 2 + 10) + 28 * t₂ * S_wit := by
      have hcm : 4 * t₂ * (Cap + (k + 1) + 3) ≤ 4 * t₂ * S_wit :=
        Nat.mul_le_mul_left (4 * t₂) hcell_bound
      have hsteps_c' : steps_c ≤ 4 * t₂ * S_wit + 1 := by
        rw [Nat.succ_eq_add_one] at hsteps_c
        omega
      have hsc := Nat.mul_le_mul_left 7 hsteps_c'
      have h28_mul : 7 * (4 * t₂ * S_wit + 1) = 28 * t₂ * S_wit + 7 := by ring
      omega
    exact le_trans hstep1 (le_trans (Nat.add_le_add hp1_10 hmul_pow) hadd_pows)
  rw [hout₂] at hhalt_fin
  exact ⟨T₁ + 2 + bmSteps, hbm_le, final, hbe_all.1,
    hbe_all.2 _ le_rfl final hbe_all.1, hbe_all.2, hhalt_fin⟩

/-- **Compile Any Exponential-Time / Polynomial-Space `SProg (k + 1)` to `BMPSpaceWitness`.**
Uses a polynomial-time `RProg 6` phase-1 arena setup followed by the zero-growth in-place
`CellTM` execution of `wrapDeciderCell (compileSProgCell P)`. -/
theorem bmPSpaceWitness_of_sprog {k : Nat} {L : Word → Bool} (P : SProg (k + 1))
    (cM dM timeC : Nat)
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ 2 ^ (timeC * (cM * (x.length + 1) ^ dM + x.length + 1)) ∧
      m ≤ cM * (x.length + 1) ^ dM ∧
      SRuns P (initSState k x) t m s' ∧
      (s' ⟨0, Nat.succ_pos k⟩).head?.getD false = L x) :
    InBM_PSPACE L := by
  refine bmPSpaceWitness_of_setup_core P cM dM timeC (compileRProg (arenaInitRProg k cM dM))
    (fun x => ?_) hspec
  obtain ⟨tr, mr, htr, hmr, hrr⟩ := arenaInitRProg_poly_run k cM dM x
  obtain ⟨ts, ms, hts, hms, hsr⟩ := compileRProg_runs hrr
  change SRuns (compileRProg (arenaInitRProg k cM dM)) (liftR6 (initRState 5 x)) ts ms
    (liftR6 (setR6 (arenaInitBits k cM dM x) [] [] [] [] [])) at hsr
  have hinit_s : liftR6 (initRState 5 x) = initSState 9 x := by
    funext i; unfold liftR6 initRState initSState
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hn : i.val < 6 <;> simp [h0, hn]
  rw [hinit_s] at hsr
  exact ⟨tr, mr, htr, hmr, ts, ms, hts, hms, hsr⟩

/-- **Compile Any Exponential-Time / Polynomial-Space `RProg (n + 1)` to `BMPSpaceWitness`.** -/
theorem bmPSpaceWitness_of_rprog {n : Nat} {L : Word → Bool} (P : RProg (n + 1))
    (cM dM timeC : Nat)
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ 2 ^ (timeC * (cM * (x.length + 1) ^ dM + x.length + 1)) ∧
      m ≤ cM * (x.length + 1) ^ dM ∧
      RRuns P (initRState n x) t m s' ∧
      (s' 0).head?.getD false = L x) :
    InBM_PSPACE L := by
  apply bmPSpaceWitness_of_sprog (k := n + 4) (compileRProg P) (4 * cM + 6) dM (timeC + 7)
  intro x
  obtain ⟨t, m, s', ht, hm, hrr, hout⟩ := hspec x
  obtain ⟨T, M, hT, hM, hsr⟩ := compileRProg_runs hrr
  change SRuns (compileRProg P) (liftR6 (initRState n x)) T M (liftR6 s') at hsr
  have hinit : liftR6 (initRState n x) = initSState (n + 4) x := by
    funext i; unfold liftR6 initRState initSState
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hn : i.val < n + 1 <;> simp [h0, hn]
  rw [hinit] at hsr
  have hMb : M ≤ (4 * cM + 6) * (x.length + 1) ^ dM := by
    have h1_pow : 1 ≤ (x.length + 1) ^ dM := Nat.pow_pos (Nat.succ_pos _)
    have h4 : 4 * m ≤ 4 * (cM * (x.length + 1) ^ dM) := Nat.mul_le_mul_left 4 hm
    have h6 : 6 ≤ 6 * (x.length + 1) ^ dM := Nat.le_mul_of_pos_right 6 h1_pow
    have hmul : (4 * cM + 6) * (x.length + 1) ^ dM =
        4 * (cM * (x.length + 1) ^ dM) + 6 * (x.length + 1) ^ dM := by ring
    omega
  let S₀ := cM * (x.length + 1) ^ dM + x.length + 1
  let S₁ := (4 * cM + 6) * (x.length + 1) ^ dM + x.length + 1
  have hS_le : S₀ ≤ S₁ := by
    dsimp only [S₀, S₁]
    have : cM * (x.length + 1) ^ dM ≤ (4 * cM + 6) * (x.length + 1) ^ dM :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hS_pos : 1 ≤ S₁ := by dsimp only [S₁]; omega
  have ht_le : t ≤ 2 ^ (timeC * S₁) :=
    le_trans ht (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left timeC hS_le))
  have hT_le : T ≤ 2 ^ ((timeC + 7) * S₁) := by
    have hm1 : m + 1 ≤ S₁ := by dsimp only [S₁]; omega
    have h2S : S₁ ≤ 2 ^ S₁ := nat_le_two_pow S₁
    have h16 : 16 * (m + 1) ≤ 2 ^ (5 * S₁) := by
      have h1 : 16 * S₁ ≤ 2 ^ 4 * 2 ^ S₁ := Nat.mul_le_mul (by decide) h2S
      rw [← Nat.pow_add] at h1
      have hle : 4 + S₁ ≤ 5 * S₁ := by omega
      exact le_trans (by omega) (le_trans h1 (Nat.pow_le_pow_right (by decide) hle))
    have hprod : 16 * t * (m + 1) ≤ 2 ^ ((timeC + 7) * S₁) := by
      rw [show 16 * t * (m + 1) = t * (16 * (m + 1)) by ring]
      have h := Nat.mul_le_mul ht_le h16
      rw [← Nat.pow_add, show timeC * S₁ + 5 * S₁ = (timeC + 5) * S₁ by ring] at h
      exact le_trans h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right S₁ (by omega)))
    exact le_trans hT hprod
  refine ⟨T, M, liftR6 s', hT_le, hMb, hsr, ?_⟩
  have h0 : liftR6 s' ⟨0, Nat.succ_pos (n + 4)⟩ = s' 0 := rfl
  rw [h0, hout]

end StackMachinePSpaceBridge

end PNP.LeivantMarionTieredPSpace
