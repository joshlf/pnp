/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25PSPACEHardnessCore
import PNP.DaviaudPT25BoundednessAndPSPACECore
import PNP.DaviaudPT25HeightHierarchyCore

/-!
# Daviaud, Purser, and Tcheng (2025) Big-O for Max-Plus Automata: Hardness Transducer Core

Zero-Mathlib module (`import PNP.*` only, strictly `{propext, Classical.choice, Quot.sound}`)
implementing the 5-tape polynomial-time transducer programs and exact step-budget lemmas that emit
the binary encoding `encodeMaxPlusPair (hardAutA M) (hardAutB M c d x)` for the Stockmeyer-Meyer
`[SM73]` -> `Lemma 3.5` -> `Proposition 3.4` `PSPACE`-hardness reduction.

## Main Components

1. **Unary Tape Combinators and Space Computation:**
   - Five-tape loop combinators (`seqRep5`, `loopOverS5`, `runs5_loopOverS5`, `runs5_seqFin5`,
     `runs5_seqRep5_emit`) and monomial polynomial space computation (`computeHardSpace5`,
     `runs5_computeHardSpace5`).
2. **Row Emitters and Automaton Entry Evaluation:**
   - Linear `-inf` and one-hot/two-hot row emitters (`emitLinearNegInf`, `emitOneHot`,
     `emitRowNegInf`, `emitRowAtConst`, `emitRowAtS1`, `emitRowAtS2`, `emitStepRow0`) with exact
     `rowBudget` execution certificates and closed-form entry specs (`hardAutB_entries`,
     `invalidHistNFA_init_eval`, `invalidHistNFA_final_eval`).
3. **Header, Init/Final, and Transition Matrix Programs:**
   - Full transducer program definitions (`emitHeaderAutAInitFinal`, `emitDelimRows`,
     `emitInitBranch`, `emitBadShapeRows`, `emitBadInitRows`, `emitNoAccRows`, `emitBadStepRows`,
     `emitHistLetterRows`, `emitTransMatM`, `emitHardPairBitsProg`) together with the verified
     header/init/final emission theorem (`runs5_emitHeaderAutAInitFinal`).
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-! ## Section 2: Concrete Single-Tape Polynomial-Time Transducer and `PSPACE`-Completeness -/

private def write1Right5 (t : Fin 5) : List Instr5 := actOne5 t (fun _ => Fin.mk 1 (by omega)) .right
private def stepRight5 (t : Fin 5) : List Instr5 := actOne5 t id .right
private def stepLeft5 (t : Fin 5) : List Instr5 := actOne5 t id .left
private def eraseStay5 (t : Fin 5) : List Instr5 := actOne5 t (fun _ => Fin.mk 0 (by omega)) .stay
private def forUnary5 (t : Fin 5) (body : List Instr5) : List Instr5 := seq5 (while5 t .right body) (rewind5 t)
private def forUnaryM1_5 (t : Fin 5) (body : List Instr5) : List Instr5 :=
  seq5 (stepRight5 t) (seq5 (while5 t .right body) (rewind5 t))
private def incUnary5 (t : Fin 5) : List Instr5 := seq5 (while5 t .right []) (seq5 (write1Right5 t) (rewind5 t))
private def decUnary5 (t : Fin 5) : List Instr5 :=
  seq5 (while5 t .right []) (seq5 (stepLeft5 t) (seq5 (eraseStay5 t) (rewind5 t)))
private def copyUnary5 (src dst : Fin 5) : List Instr5 := seq5 (forUnary5 src (write1Right5 dst)) (rewind5 dst)
private def copyUnaryM1_5 (src dst : Fin 5) : List Instr5 := seq5 (forUnaryM1_5 src (write1Right5 dst)) (rewind5 dst)
private def clearUnary5 (t : Fin 5) : List Instr5 := seq5 (while5 t .right (eraseStay5 t)) (rewind5 t)
/-- Repeats a 5-tape program `P` sequentially `n` times. -/
def seqRep5 : Nat -> List Instr5 -> List Instr5
  | 0, _ => []
  | n + 1, P => seq5 P (seqRep5 n P)

private theorem setHead5_eq_setTapeHead5 (st : MState 5 3) (t : Fin 5) (h : Nat) :
    setHead5 st t h = setTapeHead5 st t h (st.tapes t) := by
  dsimp only [setHead5, setTapeHead5]; congr 1
  funext t'; by_cases ht : t' = t; subst ht; exact (ite_eq_left rfl).symm; exact (ite_eq_right ht).symm

private theorem runs5_forUnary_emit_gen {t : Fin 5} (htOut : Not (t = tOut5))
    {Smax k p0 : Nat} {st0 : MState 5 3} {out pat : List Bool}
    (hp0 : p0 <= k) (hk : k < Smax)
    (hhd : st0.heads t = p0) (htp : st0.tapes t = unaryTape k)
    (houtH : st0.heads tOut5 = out.length) (houtT : st0.tapes tOut5 = initTape 3 (Nat.le_refl 3) out)
    (hsp0 : st0.InSpace Smax) (hlen : out.length + (k - p0) * pat.length < Smax) :
    Runs5 (forUnary5 t (emitBits5 pat)) Smax st0
      (setTapeHead5 (setTapeHead5 st0 tOut5 (out ++ repBits (k - p0) pat).length
        (initTape 3 (Nat.le_refl 3) (out ++ repBits (k - p0) pat))) t 0 (unaryTape k))
      (k * (pat.length + 4) + 2) := by
  let st : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st0 tOut5 (out ++ repBits (p - p0) pat).length
      (initTape 3 (Nat.le_refl 3) (out ++ repBits (p - p0) pat))) t p (unaryTape k)
  let st' : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st0 tOut5 (out ++ repBits (p - p0 + 1) pat).length
      (initTape 3 (Nat.le_refl 3) (out ++ repBits (p - p0 + 1) pat))) t p (unaryTape k)
  have hspF : forall (p m : Nat), p <= k -> m <= k - p0 ->
      (setTapeHead5 (setTapeHead5 st0 tOut5 (out ++ repBits m pat).length
        (initTape 3 (Nat.le_refl 3) (out ++ repBits m pat))) t p (unaryTape k)).InSpace Smax := fun p m hp hm => by
    have hml : (out ++ repBits m pat).length < Smax := by
      rw [List.length_append, repBits_len]; have := Nat.mul_le_mul_right pat.length hm; omega
    refine setTapeHead5_inSpace (setTapeHead5_inSpace hsp0 hml
      (fun i hi => initTape_of_ge (Nat.le_refl 3) _ i (by omega))) (by omega)
      (fun i hi => by rw [unaryTape_ge (by omega)])
  have hwl := runs5_whileRight (t := t) (body := emitBits5 pat) (Smax := Smax) (B := pat.length) st st' (k - p0) p0
    (fun r hr => by
      have hspR := hspF (p0 + r) (p0 + r - p0) (by omega) (by omega)
      have hne : Not ((st (p0 + r)).read t = Fin.mk 0 (by omega)) := by
        dsimp only [st, MState.read, setTapeHead5]; rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_lt (by omega)]
        intro h; cases h
      have hsub : p0 + r - p0 = r := by omega
      have hlenR : (out ++ repBits (p0 + r - p0) pat).length + pat.length < Smax := by
        rw [hsub, List.length_append, repBits_len]
        have hmul : (r + 1) * pat.length <= (k - p0) * pat.length := Nat.mul_le_mul_right pat.length (by omega)
        rw [Nat.succ_mul] at hmul; omega
      have hneO : Not (tOut5 = t) := fun h => htOut h.symm
      have hb := runs5_emitBits5_gen pat (st (p0 + r)) (out ++ repBits (p0 + r - p0) pat) hspR
        (by dsimp only [st, setTapeHead5]; rw [ite_eq_right hneO, ite_eq_left rfl])
        (by dsimp only [st, setTapeHead5]; rw [ite_eq_right hneO, ite_eq_left rfl]) hlenR
      have hcat : (out ++ repBits (p0 + r - p0) pat) ++ pat = out ++ repBits (p0 + r - p0 + 1) pat := by
        have hrr : repBits (p0 + r - p0) pat ++ pat = repBits (p0 + r - p0 + 1) pat := by
          have := repBits_add (p0 + r - p0) 1 pat
          dsimp only [repBits] at this; rw [List.append_nil] at this; exact this.symm
        rw [List.append_assoc, hrr]
      have hst'Eq : setTapeHead5 (st (p0 + r)) tOut5 ((out ++ repBits (p0 + r - p0) pat) ++ pat).length
          (initTape 3 (Nat.le_refl 3) ((out ++ repBits (p0 + r - p0) pat) ++ pat)) = st' (p0 + r) := by
        dsimp only [st, st']; rw [setTapeHead5_comm _ htOut, setTapeHead5_overwrite, hcat]
      rw [hst'Eq] at hb
      have hspR' := hspF (p0 + r) (p0 + r - p0 + 1) (by omega) (by omega)
      have hhdR' : (st' (p0 + r)).heads t + 1 < Smax := by
        dsimp only [st', setTapeHead5]; rw [ite_eq_left rfl]; omega
      have hstep : (st' (p0 + r)).stepTape t ((st' (p0 + r)).read t) .right = st (p0 + r + 1) := by
        dsimp only [st', st, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
        have hadd : p0 + r + 1 - p0 = p0 + r - p0 + 1 := by omega
        dsimp only [applyMove]; simp only [hadd]
      exact And.intro hspR (And.intro hne (And.intro hb (And.intro hspR' (And.intro hhdR' hstep)))))
    (by have heq : p0 + (k - p0) = k := (by omega)
        rw [heq]; exact hspF k (k - p0) (Nat.le_refl k) (Nat.le_refl _))
    (by have heq : p0 + (k - p0) = k := (by omega)
        rw [heq]; dsimp only [st, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_ge (Nat.le_refl k)])
  have heqK : p0 + (k - p0) = k := by omega
  rw [heqK] at hwl
  have hst0Eq : st p0 = st0 := by
    dsimp only [st]; rw [Nat.sub_self]; dsimp only [repBits]; rw [List.append_nil]
    rw [<- houtH, <- houtT, setTapeHead5_self_id, <- hhd, <- htp, setTapeHead5_self_id]
  rw [hst0Eq] at hwl
  have hrew := runs5_rewind5 (t := t) (Smax := Smax) k (st k)
    (by dsimp only [st, setTapeHead5]; rw [ite_eq_left rfl]) (hspF k (k - p0) (Nat.le_refl k) (Nat.le_refl _))
  rw [setHead5_eq_setTapeHead5] at hrew
  have hrewEq : setTapeHead5 (st k) t 0 ((st k).tapes t) =
      setTapeHead5 (setTapeHead5 st0 tOut5 (out ++ repBits (k - p0) pat).length
        (initTape 3 (Nat.le_refl 3) (out ++ repBits (k - p0) pat))) t 0 (unaryTape k) := by
    dsimp only [st]; have htpK : (setTapeHead5 (setTapeHead5 st0 tOut5 (out ++ repBits (k - p0) pat).length
      (initTape 3 (Nat.le_refl 3) (out ++ repBits (k - p0) pat))) t k (unaryTape k)).tapes t = unaryTape k := by
      dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
    rw [htpK, setTapeHead5_overwrite]
  rw [hrewEq] at hrew
  have hseq := runs5_seq hwl hrew
  have hmul : (k - p0) * (pat.length + 2) <= k * (pat.length + 2) := Nat.mul_le_mul_right _ (by omega)
  exact runs5_mono (by rw [Nat.mul_add k (pat.length + 2) 2] at *; omega) hseq

private theorem runs5_incUnary5 {t : Fin 5} {Smax k : Nat} {st : MState 5 3}
    (hk : k + 1 < Smax) (hh : st.heads t = 0) (htp : st.tapes t = unaryTape k) (hsp : st.InSpace Smax) :
    Runs5 (incUnary5 t) Smax st (setTapeHead5 st t 0 (unaryTape (k + 1))) (4 * k + 6) := by
  let s : Nat -> MState 5 3 := fun p => setTapeHead5 st t p (unaryTape k)
  have hspS : forall p, p <= k -> (s p).InSpace Smax := fun p hp =>
    setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hwl := runs5_whileRight (t := t) (body := []) (Smax := Smax) (B := 0) s s k 0
    (fun r hr => by
      simp only [Nat.zero_add]; have hspR := hspS r (by omega)
      have hne : Not ((s r).read t = Fin.mk 0 (by omega)) := by
        dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_lt hr]; intro h; cases h
      have hst : (s r).stepTape t ((s r).read t) .right = s (r + 1) := by
        dsimp only [s, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
      exact And.intro hspR (And.intro hne (And.intro (runs5_nil hspR) (And.intro hspR
        (And.intro (by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]; omega) hst)))))
    (by simp only [Nat.zero_add]; exact hspS k (Nat.le_refl k))
    (by simp only [Nat.zero_add]; dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_ge (Nat.le_refl k)])
  simp only [Nat.zero_add] at hwl
  have hs0 : s 0 = st := by dsimp only [s]; rw [<- hh, <- htp, setTapeHead5_self_id]
  rw [hs0] at hwl
  have hw := runs5_actOne (t := t) (fn := fun _ => Fin.mk 1 (by omega)) (mv := .right) (hspS k (Nat.le_refl k))
    (by dsimp only [s, setTapeHead5, applyMove]; rw [ite_eq_left rfl]; exact hk)
  have hwEq : (s k).stepTape t (Fin.mk 1 (by omega)) .right = setTapeHead5 st t (k + 1) (unaryTape (k + 1)) := by
    dsimp only [s]; rw [setTapeHead5_stepTape, writeTape_unaryTape_succ]; rfl
  rw [hwEq] at hw
  have hspK1 : (setTapeHead5 st t (k + 1) (unaryTape (k + 1))).InSpace Smax :=
    setTapeHead5_inSpace hsp hk (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrew := runs5_rewind5 (t := t) (Smax := Smax) (k + 1) (setTapeHead5 st t (k + 1) (unaryTape (k + 1)))
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hspK1
  rw [setHead5_eq_setTapeHead5] at hrew
  have hrewEq : setTapeHead5 (setTapeHead5 st t (k + 1) (unaryTape (k + 1))) t 0
      ((setTapeHead5 st t (k + 1) (unaryTape (k + 1))).tapes t) = setTapeHead5 st t 0 (unaryTape (k + 1)) := by
    have htp1 : (setTapeHead5 st t (k + 1) (unaryTape (k + 1))).tapes t = unaryTape (k + 1) := by
      dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
    rw [htp1, setTapeHead5_overwrite]
  rw [hrewEq] at hrew
  exact runs5_mono (by omega) (runs5_seq hwl (runs5_seq hw hrew))

private theorem runs5_decUnary5 {t : Fin 5} {Smax k : Nat} {st : MState 5 3}
    (hk : k + 1 < Smax) (hh : st.heads t = 0) (htp : st.tapes t = unaryTape (k + 1)) (hsp : st.InSpace Smax) :
    Runs5 (decUnary5 t) Smax st (setTapeHead5 st t 0 (unaryTape k)) (4 * k + 7) := by
  let s : Nat -> MState 5 3 := fun p => setTapeHead5 st t p (unaryTape (k + 1))
  have hspS : forall p, p <= k + 1 -> (s p).InSpace Smax := fun p hp =>
    setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hwl := runs5_whileRight (t := t) (body := []) (Smax := Smax) (B := 0) s s (k + 1) 0
    (fun r hr => by
      simp only [Nat.zero_add]; have hspR := hspS r (by omega)
      have hne : Not ((s r).read t = Fin.mk 0 (by omega)) := by
        dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_lt hr]; intro h; cases h
      have hst : (s r).stepTape t ((s r).read t) .right = s (r + 1) := by
        dsimp only [s, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
      exact And.intro hspR (And.intro hne (And.intro (runs5_nil hspR) (And.intro hspR
        (And.intro (by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]; omega) hst)))))
    (by simp only [Nat.zero_add]; exact hspS (k + 1) (Nat.le_refl _))
    (by simp only [Nat.zero_add]; dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_ge (Nat.le_refl _)])
  simp only [Nat.zero_add] at hwl
  have hs0 : s 0 = st := by dsimp only [s]; rw [<- hh, <- htp, setTapeHead5_self_id]
  rw [hs0] at hwl
  have hL := runs5_actOne (t := t) (fn := id) (mv := .left) (hspS (k + 1) (Nat.le_refl _))
    (by dsimp only [s, setTapeHead5, applyMove]; rw [ite_eq_left rfl]; omega)
  have hLEq : (s (k + 1)).stepTape t (id ((s (k + 1)).read t)) .left = s k := by
    dsimp only [s, MState.read, id]; rw [setTapeHead5_stepTape]
    dsimp only [setTapeHead5, applyMove]
    rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]; simp only [Nat.add_sub_cancel]
  rw [hLEq] at hL
  have hE := runs5_actOne (t := t) (fn := fun _ => Fin.mk 0 (by omega)) (mv := .stay) (hspS k (by omega))
    (by dsimp only [s, setTapeHead5, applyMove]; rw [ite_eq_left rfl]; omega)
  have hEEq : (s k).stepTape t (Fin.mk 0 (by omega)) .stay = setTapeHead5 st t k (unaryTape k) := by
    dsimp only [s]; rw [setTapeHead5_stepTape, writeTape_unaryTape_pred]; rfl
  rw [hEEq] at hE
  have hspK : (setTapeHead5 st t k (unaryTape k)).InSpace Smax :=
    setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrew := runs5_rewind5 (t := t) (Smax := Smax) k (setTapeHead5 st t k (unaryTape k))
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hspK
  rw [setHead5_eq_setTapeHead5] at hrew
  have hrewEq : setTapeHead5 (setTapeHead5 st t k (unaryTape k)) t 0 ((setTapeHead5 st t k (unaryTape k)).tapes t) =
      setTapeHead5 st t 0 (unaryTape k) := by
    have htpK : (setTapeHead5 st t k (unaryTape k)).tapes t = unaryTape k := by
      dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
    rw [htpK, setTapeHead5_overwrite]
  rw [hrewEq] at hrew
  exact runs5_mono (by omega) (runs5_seq hwl (runs5_seq hL (runs5_seq hE hrew)))

private theorem runs5_clearUnary5 {t : Fin 5} {Smax k : Nat} {st : MState 5 3}
    (hk : k < Smax) (hh : st.heads t = 0) (htp : st.tapes t = unaryTape k) (hsp : st.InSpace Smax) :
    Runs5 (clearUnary5 t) Smax st (setTapeHead5 st t 0 (unaryTape 0)) (5 * k + 2) := by
  let s : Nat -> MState 5 3 := fun p => setTapeHead5 st t p (unaryFrom p k)
  let s' : Nat -> MState 5 3 := fun p => setTapeHead5 st t p (unaryFrom (p + 1) k)
  have hspF : forall p q, p <= k -> (setTapeHead5 st t p (unaryFrom q k)).InSpace Smax := fun p q hp =>
    setTapeHead5_inSpace hsp (by omega) (fun i hi => by dsimp only [unaryFrom]; rw [ite_eq_right (fun h => by omega)])
  have hwl := runs5_whileRight (t := t) (body := eraseStay5 t) (Smax := Smax) (B := 1) s s' k 0
    (fun r hr => by
      simp only [Nat.zero_add]; have hspR := hspF r r (by omega)
      have hne : Not ((s r).read t = Fin.mk 0 (by omega)) := by
        dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [unaryFrom]
        rw [ite_eq_left (And.intro (Nat.le_refl r) hr)]; intro h; cases h
      have hb := runs5_actOne (t := t) (fn := fun _ => Fin.mk 0 (by omega)) (mv := .stay) hspR
        (by dsimp only [s, setTapeHead5, applyMove]; rw [ite_eq_left rfl]; omega)
      have hbEq : (s r).stepTape t (Fin.mk 0 (by omega)) .stay = s' r := by
        dsimp only [s, s']; rw [setTapeHead5_stepTape, writeTape_unaryFrom_zero hr]; rfl
      rw [hbEq] at hb
      have hstep : (s' r).stepTape t ((s' r).read t) .right = s (r + 1) := by
        dsimp only [s', s, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
      exact And.intro hspR (And.intro hne (And.intro hb (And.intro (hspF r (r + 1) (by omega))
        (And.intro (by dsimp only [s', setTapeHead5]; rw [ite_eq_left rfl]; omega) hstep)))))
    (by simp only [Nat.zero_add]; exact hspF k k (Nat.le_refl k))
    (by simp only [Nat.zero_add]; dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only [unaryFrom]; rw [ite_eq_right (fun h => by omega)])
  simp only [Nat.zero_add] at hwl
  have hs0 : s 0 = st := by
    dsimp only [s]; change setTapeHead5 st t 0 (unaryTape k) = st; rw [<- hh, <- htp, setTapeHead5_self_id]
  rw [hs0] at hwl
  have hrew := runs5_rewind5 (t := t) (Smax := Smax) k (s k)
    (by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]) (hspF k k (Nat.le_refl k))
  rw [setHead5_eq_setTapeHead5] at hrew
  have hrewEq : setTapeHead5 (s k) t 0 ((s k).tapes t) = setTapeHead5 st t 0 (unaryTape 0) := by
    dsimp only [s]; have htpK : (setTapeHead5 st t k (unaryFrom k k)).tapes t = unaryFrom k k := by
      dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
    rw [htpK, unaryFrom_self, setTapeHead5_overwrite]
  rw [hrewEq] at hrew
  exact runs5_mono (by omega) (runs5_seq hwl hrew)

private theorem runs5_copyUnary_gen {src dst : Fin 5} (hne : Not (src = dst))
    {Smax k p0 d0 : Nat} {st : MState 5 3} {tpS : Nat -> Fin 3}
    (hp0 : p0 <= k) (hk : k < Smax) (hd : d0 + (k - p0) < Smax)
    (hhs : st.heads src = p0) (htps : st.tapes src = tpS)
    (htpsNZ : forall i, p0 <= i -> i < k -> Not (tpS i = Fin.mk 0 (by omega))) (htpsZ : (tpS k).val = 0)
    (hhd : st.heads dst = d0) (htpd : st.tapes dst = unaryTape d0) (hsp : st.InSpace Smax) :
    Runs5 (forUnary5 src (write1Right5 dst)) Smax st
      (setTapeHead5 (setTapeHead5 st dst (d0 + (k - p0)) (unaryTape (d0 + (k - p0)))) src 0 tpS)
      (5 * k + 2) := by
  let s : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st dst (d0 + (p - p0)) (unaryTape (d0 + (p - p0)))) src p tpS
  let s' : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st dst (d0 + (p - p0) + 1) (unaryTape (d0 + (p - p0) + 1))) src p tpS
  have hspF : forall p m, p <= k -> m <= k - p0 ->
      (setTapeHead5 (setTapeHead5 st dst (d0 + m) (unaryTape (d0 + m))) src p tpS).InSpace Smax := fun p m hp hm =>
    setTapeHead5_inSpace (setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)]))
      (by omega) (fun i hi => by rw [<- htps]; exact hsp.2 src i hi)
  have hne' : Not (dst = src) := fun h => hne h.symm
  have hwl := runs5_whileRight (t := src) (body := write1Right5 dst) (Smax := Smax) (B := 1) s s' (k - p0) p0
    (fun r hr => by
      have hspR := hspF (p0 + r) (p0 + r - p0) (by omega) (by omega)
      have hnz : Not ((s (p0 + r)).read src = Fin.mk 0 (by omega)) := by
        dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl]; exact htpsNZ (p0 + r) (by omega) (by omega)
      have hb := runs5_actOne (t := dst) (fn := fun _ => Fin.mk 1 (by omega)) (mv := .right) hspR
        (by dsimp only [s, setTapeHead5, applyMove]; rw [ite_eq_right hne', ite_eq_left rfl]; omega)
      have hbEq : (s (p0 + r)).stepTape dst (Fin.mk 1 (by omega)) .right = s' (p0 + r) := by
        dsimp only [s, s']; rw [setTapeHead5_comm _ hne', setTapeHead5_stepTape, writeTape_unaryTape_succ]
        rw [setTapeHead5_comm _ hne]; rfl
      rw [hbEq] at hb
      have hstep : (s' (p0 + r)).stepTape src ((s' (p0 + r)).read src) .right = s (p0 + r + 1) := by
        dsimp only [s', s, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
        have hadd : p0 + r + 1 - p0 = p0 + r - p0 + 1 := by omega
        have hadd2 : d0 + (p0 + r - p0) + 1 = d0 + (p0 + r + 1 - p0) := by omega
        rw [hadd2]
      exact And.intro hspR (And.intro hnz (And.intro hb
        (And.intro (hspF (p0 + r) (p0 + r - p0 + 1) (by omega) (by omega))
          (And.intro (by dsimp only [s', setTapeHead5]; rw [ite_eq_left rfl]; omega) hstep)))))
    (by have heq : p0 + (k - p0) = k := (by omega)
        rw [heq]; exact hspF k (k - p0) (Nat.le_refl k) (Nat.le_refl _))
    (by have heq : p0 + (k - p0) = k := (by omega)
        rw [heq]; dsimp only [s, MState.read, setTapeHead5]; rw [ite_eq_left rfl, ite_eq_left rfl]; exact htpsZ)
  have heqK : p0 + (k - p0) = k := by omega
  rw [heqK] at hwl
  have hs0 : s p0 = st := by
    dsimp only [s]; rw [Nat.sub_self, Nat.add_zero]
    rw [<- htpd, <- hhd, setTapeHead5_self_id, <- htps, <- hhs, setTapeHead5_self_id]
  rw [hs0] at hwl
  have hrew := runs5_rewind5 (t := src) (Smax := Smax) k (s k)
    (by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]) (hspF k (k - p0) (Nat.le_refl k) (Nat.le_refl _))
  rw [setHead5_eq_setTapeHead5] at hrew
  have hrewEq : setTapeHead5 (s k) src 0 ((s k).tapes src) =
      setTapeHead5 (setTapeHead5 st dst (d0 + (k - p0)) (unaryTape (d0 + (k - p0)))) src 0 tpS := by
    dsimp only [s]; have htpK : (setTapeHead5 (setTapeHead5 st dst (d0 + (k - p0))
      (unaryTape (d0 + (k - p0)))) src k tpS).tapes src = tpS := by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
    rw [htpK, setTapeHead5_overwrite]
  rw [hrewEq] at hrew
  exact runs5_mono (by omega) (runs5_seq hwl hrew)

private theorem runs5_copyUnary5 {src dst : Fin 5} (hne : Not (src = dst))
    {Smax k : Nat} {st : MState 5 3}
    (hk : k < Smax) (hhs : st.heads src = 0) (htps : st.tapes src = unaryTape k)
    (hhd : st.heads dst = 0) (htpd : st.tapes dst = unaryTape 0) (hsp : st.InSpace Smax) :
    Runs5 (copyUnary5 src dst) Smax st (setTapeHead5 st dst 0 (unaryTape k)) (7 * k + 3) := by
  have h1 := runs5_copyUnary_gen hne (Nat.zero_le k) hk (by omega) hhs htps
    (fun i _ hi => by rw [unaryTape_lt hi]; intro h; cases h) (by rw [unaryTape_ge (Nat.le_refl k)]) hhd htpd hsp
  simp only [Nat.sub_zero, Nat.zero_add] at h1
  have hst1 : setTapeHead5 (setTapeHead5 st dst k (unaryTape k)) src 0 (unaryTape k) =
      setTapeHead5 st dst k (unaryTape k) := by
    rw [setTapeHead5_comm _ (fun h => hne h.symm), <- htps, <- hhs, setTapeHead5_self_id]
  rw [hst1] at h1
  have hsp1 : (setTapeHead5 st dst k (unaryTape k)).InSpace Smax :=
    setTapeHead5_inSpace hsp hk (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrew := runs5_rewind5 (t := dst) (Smax := Smax) k (setTapeHead5 st dst k (unaryTape k))
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hsp1
  rw [setHead5_eq_setTapeHead5] at hrew
  have htp1 : (setTapeHead5 st dst k (unaryTape k)).tapes dst = unaryTape k := by
    dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
  rw [htp1, setTapeHead5_overwrite] at hrew
  exact runs5_mono (by omega) (runs5_seq h1 hrew)

private theorem runs5_copyUnaryM1_5 {src dst : Fin 5} (hne : Not (src = dst))
    {Smax k : Nat} {st : MState 5 3}
    (hk1 : 1 <= k) (hk : k < Smax) (hhs : st.heads src = 0) (htps : st.tapes src = unaryTape k)
    (hhd : st.heads dst = 0) (htpd : st.tapes dst = unaryTape 0) (hsp : st.InSpace Smax) :
    Runs5 (copyUnaryM1_5 src dst) Smax st (setTapeHead5 st dst 0 (unaryTape (k - 1))) (7 * k + 4) := by
  have hstR := runs5_actOne (t := src) (fn := id) (mv := .right) hsp (by rw [hhs]; change 1 < Smax; omega)
  have hstREq : st.stepTape src (id (st.read src)) .right = setTapeHead5 st src 1 (unaryTape k) := by
    conv => lhs; rw [<- setTapeHead5_self_id st src, hhs, htps]
    dsimp only [MState.read, id]; rw [setTapeHead5_stepTape]
    dsimp only [setTapeHead5]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]; rfl
  rw [hstREq] at hstR
  have hsp1 : (setTapeHead5 st src 1 (unaryTape k)).InSpace Smax :=
    setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hne' : Not (dst = src) := fun h => hne h.symm
  have h1 := runs5_copyUnary_gen (p0 := 1) (d0 := 0) (tpS := unaryTape k) hne hk1 hk (by omega)
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl])
    (fun i _ hi => by rw [unaryTape_lt hi]; intro h; cases h) (by rw [unaryTape_ge (Nat.le_refl k)])
    (by dsimp only [setTapeHead5]; rw [ite_eq_right hne', hhd])
    (by dsimp only [setTapeHead5]; rw [ite_eq_right hne', htpd]) hsp1
  simp only [Nat.zero_add] at h1
  have hst1 : setTapeHead5 (setTapeHead5 (setTapeHead5 st src 1 (unaryTape k)) dst (k - 1) (unaryTape (k - 1)))
      src 0 (unaryTape k) = setTapeHead5 st dst (k - 1) (unaryTape (k - 1)) := by
    rw [setTapeHead5_comm _ hne', setTapeHead5_overwrite, <- htps, <- hhs, setTapeHead5_self_id]
  rw [hst1] at h1
  have hsp2 : (setTapeHead5 st dst (k - 1) (unaryTape (k - 1))).InSpace Smax :=
    setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrew := runs5_rewind5 (t := dst) (Smax := Smax) (k - 1) (setTapeHead5 st dst (k - 1) (unaryTape (k - 1)))
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hsp2
  rw [setHead5_eq_setTapeHead5] at hrew
  have htp2 : (setTapeHead5 st dst (k - 1) (unaryTape (k - 1))).tapes dst = unaryTape (k - 1) := by
    dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
  rw [htp2, setTapeHead5_overwrite] at hrew
  exact runs5_mono (by omega) (runs5_seq (runs5_seq hstR h1) hrew)

private theorem setTapeHead5_mkSt5_0 (x out : List Bool) (inH S j rem h' : Nat) :
    setTapeHead5 (mkSt5 x inH S j rem out) tIn5 h' (initTape 3 (Nat.le_refl 3) x) = mkSt5 x h' S j rem out := by
  dsimp only [setTapeHead5, mkSt5, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega

private theorem setTapeHead5_mkSt5_1 (x out : List Bool) (inH S j rem S' : Nat) :
    setTapeHead5 (mkSt5 x inH S j rem out) tS5 0 (unaryTape S') = mkSt5 x inH S' j rem out := by
  dsimp only [setTapeHead5, mkSt5, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega

private theorem setTapeHead5_mkSt5_2 (x out : List Bool) (inH S j rem j' : Nat) :
    setTapeHead5 (mkSt5 x inH S j rem out) tCtr5 0 (unaryTape j') = mkSt5 x inH S j' rem out := by
  dsimp only [setTapeHead5, mkSt5, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega

private theorem setTapeHead5_mkSt5_3 (x out : List Bool) (inH S j rem r' : Nat) :
    setTapeHead5 (mkSt5 x inH S j rem out) tTmp5 0 (unaryTape r') = mkSt5 x inH S j r' out := by
  dsimp only [setTapeHead5, mkSt5, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega

private theorem setTapeHead5_mkSt5_4 (x out out' : List Bool) (inH S j rem : Nat) :
    setTapeHead5 (mkSt5 x inH S j rem out) tOut5 out'.length (initTape 3 (Nat.le_refl 3) out') =
      mkSt5 x inH S j rem out' := by
  dsimp only [setTapeHead5, mkSt5, mk5]; congr 1
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
  . funext t; cases t with | mk tv htv => match tv with
    | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega

/-- Congruence of `encodeFinList` across equal lengths with pointwise-equal bit lists. -/
theorem encodeFinList_congr {a b : Nat} (hab : a = b)
    (f : Fin a -> List Bool) (g : Fin b -> List Bool)
    (h : forall (i : Nat) (hi : i < a), f (Fin.mk i hi) = g (Fin.mk i ((by rw [<- hab]; exact hi)))) :
    encodeFinList a f = encodeFinList b g := by
  subst hab; congr 1; funext i; exact h i.val i.isLt

/-- Splits the final element off `encodeFinList (n + 1) f`. -/
theorem encodeFinList_append_last (n : Nat) (f : Fin (n + 1) -> List Bool) :
    encodeFinList (n + 1) f =
      encodeFinList n (fun i => f (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))) ++ f (Fin.mk n (Nat.lt_succ_self n)) := by
  induction n with
  | zero => dsimp only [encodeFinList]; simp only [List.append_nil, List.nil_append]; rfl
  | succ n ih =>
    change f 0 ++ encodeFinList (n + 1) (fun i => f i.succ) = _
    rw [ih (fun i => f i.succ), <- List.append_assoc]; rfl

/-- Splits `encodeFinList (m + n) f` into the concatenation of length-`m` and length-`n` blocks. -/
theorem encodeFinList_add (m n : Nat) (f : Fin (m + n) -> List Bool) :
    encodeFinList (m + n) f =
      encodeFinList m (fun i => f (Fin.mk i.val (by omega))) ++
      encodeFinList n (fun j => f (Fin.mk (m + j.val) (by omega))) := by
  induction m with
  | zero =>
    dsimp only [encodeFinList]; rw [List.nil_append]
    exact encodeFinList_congr (Nat.zero_add n) f _ (fun i hi => by congr 1; apply Fin.ext; dsimp only []; omega)
  | succ m ih =>
    have hadd : (m + 1) + n = (m + n) + 1 := by omega
    have h1 : encodeFinList ((m + 1) + n) f =
        encodeFinList ((m + n) + 1) (fun i => f (Fin.mk i.val (by omega))) :=
      encodeFinList_congr hadd f _ (fun i hi => rfl)
    rw [h1]; dsimp only [encodeFinList]
    rw [ih (fun i => f (Fin.mk i.succ.val (by omega))), <- List.append_assoc]
    congr 1; exact encodeFinList_congr rfl _ _ (fun j hj => by congr 1; apply Fin.ext; dsimp only [Fin.succ]; omega)

/-- Loops `body` over `j = 0 .. S - 1` using unary counter `tCtr5`, remainder `tTmp5`, and optional `tIn5` step. -/
def loopOverS5 (moveIn : Bool) (body : List Instr5) : List Instr5 :=
  seqList5 [
    copyUnaryM1_5 tS5 tTmp5,
    while5 tTmp5 .stay (seqList5 ([body, incUnary5 tCtr5, decUnary5 tTmp5] ++
      if moveIn then [stepRight5 tIn5] else [])),
    body,
    clearUnary5 tCtr5,
    if moveIn then rewind5 tIn5 else []
  ]

/-- Exact execution and step-budget lemma for `loopOverS5` concatenating `encodeFinList S bits`. -/
theorem runs5_loopOverS5 {Smax S B : Nat} {x out : List Bool} (moveIn : Bool)
    (body : List Instr5) (bits : Fin S -> List Bool)
    (hS2 : 2 <= S) (hSlt : S + 1 < Smax) (hx : x.length <= Smax)
    (hout : out.length + (encodeFinList S bits).length < Smax)
    (hBody : forall (j : Fin S) (acc : List Bool),
      acc.length + (bits j).length < Smax ->
      Runs5 body Smax (mkSt5 x (if moveIn then j.val else 0) S j.val (S - 1 - j.val) acc)
        (mkSt5 x (if moveIn then j.val else 0) S j.val (S - 1 - j.val) (acc ++ bits j)) B) :
    Runs5 (loopOverS5 moveIn body) Smax
      (mkSt5 x 0 S 0 0 out) (mkSt5 x 0 S 0 0 (out ++ encodeFinList S bits))
      (S * (B + 8 * S + 18) + 16 * S + 10) := by
  let pfx : (m : Nat) -> m <= S -> List Bool := fun m hm =>
    out ++ encodeFinList m (fun i => bits (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hm)))
  have hpfxLen : forall m (hm : m <= S), (pfx m hm).length <= out.length + (encodeFinList S bits).length := by
    intro m hm
    have hsplit : encodeFinList S bits =
        encodeFinList m (fun i => bits (Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hm))) ++
        encodeFinList (S - m) (fun i => bits (Fin.mk (m + i.val) (by omega))) := by
      have heq : S = m + (S - m) := by omega
      have h1 := encodeFinList_congr heq bits (fun i => bits (Fin.mk i.val (by omega))) (fun i hi => rfl)
      rw [h1, encodeFinList_add]
    dsimp only [pfx]; rw [List.length_append, hsplit, List.length_append]; omega
  have hpfxStep : forall (m : Nat) (hm : m < S),
      pfx m (by omega) ++ bits (Fin.mk m hm) = pfx (m + 1) (by omega) := by
    intro m hm; dsimp only [pfx]; rw [List.append_assoc, encodeFinList_append_last]
  have hsp0 : (mkSt5 x 0 S 0 0 out).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by omega)
  have hcp := runs5_copyUnaryM1_5 (src := tS5) (dst := tTmp5) (by decide) (by omega) (by omega) rfl rfl rfl rfl hsp0
  rw [setTapeHead5_mkSt5_3] at hcp
  let wSt : Nat -> MState 5 3 := fun r =>
    if hr : r <= S - 1 then
      let j := S - 1 - r
      mkSt5 x (if moveIn then j else 0) S j r (pfx j (by omega))
    else mkSt5 x 0 S 0 0 out
  have hwl := runs5_whileStay (t := tTmp5)
    (body := seqList5 ([body, incUnary5 tCtr5, decUnary5 tTmp5] ++ if moveIn then [stepRight5 tIn5] else []))
    (Smax := Smax) (B := B + 8 * S + 16) wSt (S - 1)
    (fun r hr => by
      have hr1 : r + 1 <= S - 1 := by omega
      have hr0 : r <= S - 1 := by omega
      let j := S - 1 - (r + 1)
      have hjLt : j < S := by omega
      have hj1 : S - 1 - r = j + 1 := by omega
      have hremEq : S - 1 - j = r + 1 := by omega
      have hw1 : wSt (r + 1) = mkSt5 x (if moveIn then j else 0) S j (r + 1) (pfx j (by omega)) := by
        dsimp only [wSt]; rw [dite_left hr1]
      have hw0 : wSt r = mkSt5 x (if moveIn then j + 1 else 0) S (j + 1) r (pfx (j + 1) (by omega)) := by
        dsimp only [wSt]; rw [dite_left hr0]; simp only [hj1]
      have hlenJ : (pfx j (by omega)).length < Smax := Nat.lt_of_le_of_lt (hpfxLen j (by omega)) hout
      have hlenJ1 : (pfx (j + 1) (by omega)).length < Smax := Nat.lt_of_le_of_lt (hpfxLen (j + 1) (by omega)) hout
      have hsp1 : (wSt (r + 1)).InSpace Smax := by
        rw [hw1]; exact mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega) hlenJ
      have hsp0' : (wSt r).InSpace Smax := by
        rw [hw0]; exact mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega) hlenJ1
      have hnz : Not (((wSt (r + 1)).read tTmp5).val = 0) := by
        rw [hw1]; change Not ((unaryTape (r + 1) 0).val = 0)
        rw [unaryTape_lt (Nat.succ_pos r)]; dsimp only [Fin.val_mk]; omega
      have hbLen : (pfx j (by omega)).length + (bits (Fin.mk j hjLt)).length < Smax := by
        rw [<- List.length_append, hpfxStep j hjLt]; exact hlenJ1
      have hB := hBody (Fin.mk j hjLt) (pfx j (by omega)) hbLen
      rw [hremEq, hpfxStep j hjLt] at hB
      have hspAfterB : (mkSt5 x (if moveIn then j else 0) S j (r + 1) (pfx (j + 1) (by omega))).InSpace Smax :=
        mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega) hlenJ1
      have hInc := runs5_incUnary5 (t := tCtr5) (Smax := Smax) (k := j) (by omega) rfl rfl hspAfterB
      rw [setTapeHead5_mkSt5_2] at hInc
      have hspAfterI : (mkSt5 x (if moveIn then j else 0) S (j + 1) (r + 1) (pfx (j + 1) (by omega))).InSpace Smax :=
        mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega) hlenJ1
      have hDec := runs5_decUnary5 (t := tTmp5) (Smax := Smax) (k := r) (by omega) rfl rfl hspAfterI
      rw [setTapeHead5_mkSt5_3] at hDec
      have hspAfterD : (mkSt5 x (if moveIn then j else 0) S (j + 1) r (pfx (j + 1) (by omega))).InSpace Smax :=
        mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega) hlenJ1
      have hStep : Runs5 (seqList5 ([body, incUnary5 tCtr5, decUnary5 tTmp5] ++
          if moveIn then [stepRight5 tIn5] else []))
          Smax (wSt (r + 1)) (wSt r) (B + 8 * S + 16) := by
        rw [hw1, hw0]; cases moveIn with
        | false =>
          rw [ite_eq_right (by decide), List.append_nil]; dsimp only [seqList5]
          exact runs5_mono (by omega) (runs5_seq hB (runs5_seq hInc (runs5_seq hDec (runs5_nil hspAfterD))))
        | true =>
          dsimp only [List.cons_append, List.nil_append, seqList5]
          have hmv := runs5_actOne (t := tIn5) (fn := id) (mv := .right) hspAfterD (by change j + 1 < Smax; omega)
          simp only [ite_true] at hmv
          have hmvEq : (mkSt5 x j S (j + 1) r (pfx (j + 1) (by omega))).stepTape tIn5
              (id ((mkSt5 x j S (j + 1) r (pfx (j + 1) (by omega))).read tIn5)) .right =
              mkSt5 x (j + 1) S (j + 1) r (pfx (j + 1) (by omega)) := by
            dsimp only [mkSt5, MState.read, id]; rw [mk5_stepTape_0]; dsimp only [mk5, applyMove]
            congr 1; funext t; cases t with | mk tv htv => match tv with
            | 0 => exact writeTape_same _ _ | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | _ + 5 => omega
          rw [hmvEq] at hmv; rw [hw0] at hsp0'
          exact runs5_mono (by omega) (runs5_seq hB (runs5_seq hInc (runs5_seq hDec (runs5_seq hmv (runs5_nil hsp0')))))
      exact And.intro hsp1 (And.intro hnz (And.intro hStep hsp0')))
    (by dsimp only [wSt]; rw [dite_left (Nat.zero_le _)]
        exact mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega)
          (Nat.lt_of_le_of_lt (hpfxLen (S - 1) (by omega)) hout))
    (by dsimp only [wSt]; rw [dite_left (Nat.zero_le _)]
        change (unaryTape 0 0).val = 0; rw [unaryTape_ge (Nat.le_refl 0)])
  have hwStart : wSt (S - 1) = mkSt5 x 0 S 0 (S - 1) out := by
    dsimp only [wSt]; rw [dite_left (Nat.le_refl _)]; simp only [Nat.sub_self]
    have h0 : (if moveIn = true then 0 else 0) = 0 := by cases moveIn <;> rfl
    rw [h0]; dsimp only [pfx, encodeFinList]; rw [List.append_nil]
  have hwEnd : wSt 0 = mkSt5 x (if moveIn then S - 1 else 0) S (S - 1) 0 (pfx (S - 1) (by omega)) := by
    dsimp only [wSt]; rw [dite_left (Nat.zero_le _)]; simp only [Nat.sub_zero]
  rw [hwStart, hwEnd] at hwl
  have hPfxFull : pfx (S - 1 + 1) (by omega) = out ++ encodeFinList S bits := by
    have heqS : S - 1 + 1 = S := by omega
    dsimp only [pfx]; congr 1; exact encodeFinList_congr heqS _ _ (fun i hi => rfl)
  have hLastLen : (pfx (S - 1) (by omega)).length + (bits (Fin.mk (S - 1) (by omega))).length < Smax := by
    rw [<- List.length_append, hpfxStep (S - 1) (by omega), hPfxFull, List.length_append]; exact hout
  have hLast := hBody (Fin.mk (S - 1) (by omega)) (pfx (S - 1) (by omega)) hLastLen
  rw [Nat.sub_self, hpfxStep (S - 1) (by omega), hPfxFull] at hLast
  have hspAfterL : (mkSt5 x (if moveIn then S - 1 else 0) S (S - 1) 0 (out ++ encodeFinList S bits)).InSpace Smax :=
    mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega)
      (by rw [List.length_append]; exact hout)
  have hClr := runs5_clearUnary5 (t := tCtr5) (Smax := Smax) (k := S - 1) (by omega) rfl rfl hspAfterL
  rw [setTapeHead5_mkSt5_2] at hClr
  have hspAfterC : (mkSt5 x (if moveIn then S - 1 else 0) S 0 0 (out ++ encodeFinList S bits)).InSpace Smax :=
    mkSt5_inSpace (by cases moveIn <;> simp <;> omega) hx (by omega) (by omega) (by omega)
      (by rw [List.length_append]; exact hout)
  have hTail : Runs5 (if moveIn then rewind5 tIn5 else []) Smax
      (mkSt5 x (if moveIn then S - 1 else 0) S 0 0 (out ++ encodeFinList S bits))
      (mkSt5 x 0 S 0 0 (out ++ encodeFinList S bits)) (2 * S + 1) := by
    cases moveIn with
    | false => exact runs5_mono (by omega) (runs5_nil hspAfterC)
    | true =>
      have hr := runs5_rewind5 (t := tIn5) (Smax := Smax) (S - 1) _ rfl hspAfterC
      simp only [ite_true] at hr; rw [setHead5_eq_setTapeHead5] at hr
      have htpI : (mkSt5 x (S - 1) S 0 0 (out ++ encodeFinList S bits)).tapes tIn5 = initTape 3 (Nat.le_refl 3) x := rfl
      rw [htpI, setTapeHead5_mkSt5_0] at hr; exact runs5_mono (by omega) hr
  have hspFinal : (mkSt5 x 0 S 0 0 (out ++ encodeFinList S bits)).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by rw [List.length_append]; exact hout)
  have hAll := runs5_seq hcp (runs5_seq hwl (runs5_seq hLast (runs5_seq hClr (runs5_seq hTail (runs5_nil hspFinal)))))
  have hmul : (S - 1) * (B + 8 * S + 16 + 2) + B <= S * (B + 8 * S + 18) := by
    have h18 : B + 8 * S + 16 + 2 = B + 8 * S + 18 := by omega
    rw [h18]
    have h1 : (S - 1) * (B + 8 * S + 18) + (B + 8 * S + 18) = S * (B + 8 * S + 18) := by
      have hS1 : S - 1 + 1 = S := by omega
      rw [<- Nat.succ_mul, Nat.succ_eq_add_one, hS1]
    omega
  exact runs5_mono (by omega) hAll

private def initSPlus1_5 : List Instr5 :=
  seq5 (forUnary5 tIn5 (write1Right5 tS5)) (seq5 (write1Right5 tS5) (rewind5 tS5))

private theorem runs5_initSPlus1_5 {Smax : Nat} {x : List Bool} (hx : x.length + 1 < Smax) :
    Runs5 initSPlus1_5 Smax (mkSt5 x 0 0 0 0 []) (mkSt5 x 0 (x.length + 1) 0 0 []) (7 * x.length + 6) := by
  have hsp0 : (mkSt5 x 0 0 0 0 []).InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have h1 := runs5_copyUnary_gen (src := tIn5) (dst := tS5) (p0 := 0) (d0 := 0)
    (tpS := initTape 3 (Nat.le_refl 3) x) (by decide) (Nat.zero_le x.length)
    (by omega) (by omega) rfl rfl
    (fun i _ hi => by intro h; exact initTape_ne_zero_of_lt (Nat.le_refl 3) x i hi (congrArg Fin.val h))
    (initTape_of_ge (Nat.le_refl 3) x x.length (Nat.le_refl _)) rfl rfl hsp0
  simp only [Nat.sub_zero, Nat.zero_add] at h1
  have hst1 : setTapeHead5 (setTapeHead5 (mkSt5 x 0 0 0 0 []) tS5 x.length (unaryTape x.length)) tIn5 0
      (initTape 3 (Nat.le_refl 3) x) = setTapeHead5 (mkSt5 x 0 0 0 0 []) tS5 x.length (unaryTape x.length) := by
    rw [setTapeHead5_comm _ (by decide), setTapeHead5_mkSt5_0]
  rw [hst1] at h1
  have hsp1 : (setTapeHead5 (mkSt5 x 0 0 0 0 []) tS5 x.length (unaryTape x.length)).InSpace Smax :=
    setTapeHead5_inSpace hsp0 (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hw := runs5_actOne (t := tS5) (fn := fun _ => Fin.mk 1 (by omega)) (mv := .right) hsp1
    (by dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl]; exact hx)
  rw [setTapeHead5_stepTape, writeTape_unaryTape_succ] at hw
  have hsp2 : (setTapeHead5 (mkSt5 x 0 0 0 0 []) tS5 (x.length + 1) (unaryTape (x.length + 1))).InSpace Smax :=
    setTapeHead5_inSpace hsp0 hx (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrew := runs5_rewind5 (t := tS5) (Smax := Smax) (x.length + 1) _
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hsp2
  rw [setHead5_eq_setTapeHead5] at hrew
  have htp2 : (setTapeHead5 (mkSt5 x 0 0 0 0 []) tS5 (x.length + 1) (unaryTape (x.length + 1))).tapes tS5 =
      unaryTape (x.length + 1) := by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
  rw [htp2, setTapeHead5_overwrite, setTapeHead5_mkSt5_1] at hrew
  exact runs5_mono (by omega) (runs5_seq h1 (runs5_seq hw hrew))

private def mulSByInPlus1_5 : List Instr5 :=
  seqList5 [
    forUnary5 tS5 (seq5 (forUnary5 tIn5 (write1Right5 tTmp5)) (write1Right5 tTmp5)),
    rewind5 tTmp5, clearUnary5 tS5, copyUnary5 tTmp5 tS5, clearUnary5 tTmp5
  ]

private theorem runs5_mulSByInPlus1_5 {Smax m : Nat} {x : List Bool}
    (hm : m * (x.length + 1) < Smax) (hm0 : m < Smax) (hx : x.length < Smax) :
    Runs5 mulSByInPlus1_5 Smax (mkSt5 x 0 m 0 0 []) (mkSt5 x 0 (m * (x.length + 1)) 0 0 [])
      (m * (5 * x.length + 7) + 14 * (m * (x.length + 1)) + 5 * m + 10) := by
  let st0 := mkSt5 x 0 m 0 0 []
  have hsp0 : st0.InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  let s : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st0 tTmp5 (p * (x.length + 1)) (unaryTape (p * (x.length + 1)))) tS5 p (unaryTape m)
  let s' : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st0 tTmp5 ((p + 1) * (x.length + 1))
      (unaryTape ((p + 1) * (x.length + 1)))) tS5 p (unaryTape m)
  have hspF : forall p q, p <= m -> q <= m ->
      (setTapeHead5 (setTapeHead5 st0 tTmp5 (q * (x.length + 1))
        (unaryTape (q * (x.length + 1)))) tS5 p (unaryTape m)).InSpace Smax :=
    fun p q hp hq => by
      have hqlt : q * (x.length + 1) < Smax := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hq) hm
      exact setTapeHead5_inSpace (setTapeHead5_inSpace hsp0 hqlt (fun i hi => by rw [unaryTape_ge (by omega)]))
        (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hwl := runs5_whileRight (t := tS5) (body := seq5 (forUnary5 tIn5 (write1Right5 tTmp5)) (write1Right5 tTmp5))
    (Smax := Smax) (B := 5 * x.length + 3) s s' m 0
    (fun r hr => by
      simp only [Nat.zero_add]; have hspR := hspF r r (by omega) (by omega)
      have hnz : Not ((s r).read tS5 = Fin.mk 0 (by omega)) := by
        dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_lt hr]; intro h; cases h
      have hr1 : (r + 1) * (x.length + 1) < Smax :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : r + 1 <= m)) hm
      have hcp := runs5_copyUnary_gen (src := tIn5) (dst := tTmp5) (p0 := 0) (d0 := r * (x.length + 1))
        (tpS := initTape 3 (Nat.le_refl 3) x) (by decide)
        (Nat.zero_le x.length) hx (by rw [Nat.succ_mul] at hr1; omega)
        (by dsimp only [s, setTapeHead5]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl)
        (by dsimp only [s, setTapeHead5]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl)
        (fun i _ hi => by intro h; exact initTape_ne_zero_of_lt (Nat.le_refl 3) x i hi (congrArg Fin.val h))
        (initTape_of_ge (Nat.le_refl 3) x x.length (Nat.le_refl _))
        (by dsimp only [s, setTapeHead5]; rw [ite_eq_right (by decide), ite_eq_left rfl])
        (by dsimp only [s, setTapeHead5]; rw [ite_eq_right (by decide), ite_eq_left rfl]) hspR
      simp only [Nat.sub_zero] at hcp
      have hmidEq : setTapeHead5 (setTapeHead5 (s r) tTmp5 (r * (x.length + 1) + x.length)
          (unaryTape (r * (x.length + 1) + x.length))) tIn5 0 (initTape 3 (Nat.le_refl 3) x) =
          setTapeHead5 (setTapeHead5 st0 tTmp5 (r * (x.length + 1) + x.length)
          (unaryTape (r * (x.length + 1) + x.length))) tS5 r (unaryTape m) := by
        dsimp only [s]
        rw [setTapeHead5_comm _ (by decide : Not (tS5 = tTmp5)), setTapeHead5_overwrite]
        rw [setTapeHead5_comm _ (by decide : Not (tS5 = tIn5)), setTapeHead5_comm _ (by decide : Not (tTmp5 = tIn5))]
        rw [setTapeHead5_mkSt5_0]
      rw [hmidEq] at hcp
      have hspMid : (setTapeHead5 (setTapeHead5 st0 tTmp5 (r * (x.length + 1) + x.length)
          (unaryTape (r * (x.length + 1) + x.length))) tS5 r (unaryTape m)).InSpace Smax :=
        setTapeHead5_inSpace (setTapeHead5_inSpace hsp0 (by rw [Nat.succ_mul] at hr1; omega)
          (fun i hi => by rw [unaryTape_ge (by rw [Nat.succ_mul] at hr1; omega)]))
          (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
      have hw1 := runs5_actOne (t := tTmp5) (fn := fun _ => Fin.mk 1 (by omega)) (mv := .right) hspMid
        (by dsimp only [setTapeHead5, applyMove]
            rw [ite_eq_right (by decide), ite_eq_left rfl]; rw [Nat.succ_mul] at hr1; omega)
      have hw1Eq : (setTapeHead5 (setTapeHead5 st0 tTmp5 (r * (x.length + 1) + x.length)
          (unaryTape (r * (x.length + 1) + x.length))) tS5 r (unaryTape m)).stepTape tTmp5
          (Fin.mk 1 (by omega)) .right = s' r := by
        dsimp only [s']; rw [setTapeHead5_comm _ (by decide : Not (tTmp5 = tS5)), setTapeHead5_stepTape,
          writeTape_unaryTape_succ, setTapeHead5_comm _ (by decide : Not (tS5 = tTmp5))]
        have hadd : r * (x.length + 1) + x.length + 1 = (r + 1) * (x.length + 1) := by rw [Nat.succ_mul]; omega
        dsimp only [applyMove]; rw [hadd]
      rw [hw1Eq] at hw1
      have hstep : (s' r).stepTape tS5 ((s' r).read tS5) .right = s (r + 1) := by
        dsimp only [s', s, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
      exact And.intro hspR (And.intro hnz (And.intro (runs5_mono (by omega) (runs5_seq hcp hw1))
        (And.intro (hspF r (r + 1) (by omega) (by omega))
        (And.intro (by dsimp only [s', setTapeHead5]; rw [ite_eq_left rfl]; omega) hstep)))))
    (by simp only [Nat.zero_add]; exact hspF m m (Nat.le_refl m) (Nat.le_refl m))
    (by simp only [Nat.zero_add]; dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_ge (Nat.le_refl m)])
  simp only [Nat.zero_add] at hwl
  have hs0 : s 0 = st0 := by
    dsimp only [s]; rw [Nat.zero_mul, setTapeHead5_mkSt5_3, setTapeHead5_mkSt5_1]
  rw [hs0] at hwl
  have hrewS := runs5_rewind5 (t := tS5) (Smax := Smax) m (s m)
    (by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]) (hspF m m (Nat.le_refl m) (Nat.le_refl m))
  rw [setHead5_eq_setTapeHead5] at hrewS
  have htpSm : (s m).tapes tS5 = unaryTape m := by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]
  rw [htpSm] at hrewS
  have hrewSEq : setTapeHead5 (s m) tS5 0 (unaryTape m) =
      setTapeHead5 st0 tTmp5 (m * (x.length + 1)) (unaryTape (m * (x.length + 1))) := by
    dsimp only [s]
    rw [setTapeHead5_overwrite, setTapeHead5_comm _ (by decide : Not (tTmp5 = tS5)), setTapeHead5_mkSt5_1]
  rw [hrewSEq] at hrewS
  have hspAfter1 : (setTapeHead5 st0 tTmp5 (m * (x.length + 1)) (unaryTape (m * (x.length + 1)))).InSpace Smax :=
    setTapeHead5_inSpace hsp0 hm (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrewT := runs5_rewind5 (t := tTmp5) (Smax := Smax) (m * (x.length + 1)) _
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hspAfter1
  rw [setHead5_eq_setTapeHead5] at hrewT
  have htpT : (setTapeHead5 st0 tTmp5 (m * (x.length + 1)) (unaryTape (m * (x.length + 1)))).tapes tTmp5 =
      unaryTape (m * (x.length + 1)) := by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
  rw [htpT, setTapeHead5_overwrite, setTapeHead5_mkSt5_3] at hrewT
  have hsp2 : (mkSt5 x 0 m 0 (m * (x.length + 1)) []).InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hClrS := runs5_clearUnary5 (t := tS5) (Smax := Smax) (k := m) hm0 rfl rfl hsp2
  rw [setTapeHead5_mkSt5_1] at hClrS
  have hsp3 : (mkSt5 x 0 0 0 (m * (x.length + 1)) []).InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hCp := runs5_copyUnary5 (src := tTmp5) (dst := tS5) (by decide) hm rfl rfl rfl rfl hsp3
  rw [setTapeHead5_mkSt5_1] at hCp
  have hsp4 : (mkSt5 x 0 (m * (x.length + 1)) 0 (m * (x.length + 1)) []).InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hClrT := runs5_clearUnary5 (t := tTmp5) (Smax := Smax) (k := m * (x.length + 1)) hm rfl rfl hsp4
  rw [setTapeHead5_mkSt5_3] at hClrT
  have hsp5 : (mkSt5 x 0 (m * (x.length + 1)) 0 0 []).InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hAll := runs5_seq (runs5_seq hwl hrewS)
    (runs5_seq hrewT (runs5_seq hClrS (runs5_seq hCp (runs5_seq hClrT (runs5_nil hsp5)))))
  have hmAdd : m * (5 * x.length + 3 + 2) + 2 * m = m * (5 * x.length + 7) := by
    have h1 : 5 * x.length + 3 + 2 = 5 * x.length + 5 := by omega
    rw [h1, Nat.mul_add, Nat.mul_add]; omega
  exact runs5_mono (by omega) hAll

private def mulSByConst_5 (K : Nat) : List Instr5 :=
  seqList5 [
    forUnary5 tS5 (seqRep5 K (write1Right5 tTmp5)),
    rewind5 tTmp5, clearUnary5 tS5, copyUnary5 tTmp5 tS5, clearUnary5 tTmp5
  ]

private theorem runs5_mulSByConst_5 {Smax m : Nat} {x : List Bool} (K : Nat)
    (hKm : K * m < Smax) (hm0 : m < Smax) (hx : x.length <= Smax) :
    Runs5 (mulSByConst_5 K) Smax (mkSt5 x 0 m 0 0 []) (mkSt5 x 0 (K * m) 0 0 [])
      (m * (K + 4) + 14 * (K * m) + 5 * m + 10) := by
  let st0 := mkSt5 x 0 m 0 0 []
  have hsp0 : st0.InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hRep : forall (c0 r0 : Nat) (stA : MState 5 3), stA.InSpace Smax ->
      stA.heads tTmp5 = r0 -> stA.tapes tTmp5 = unaryTape r0 -> r0 + c0 < Smax ->
      Runs5 (seqRep5 c0 (write1Right5 tTmp5)) Smax stA (setTapeHead5 stA tTmp5 (r0 + c0) (unaryTape (r0 + c0))) c0 := by
    intro c0; induction c0 with
    | zero =>
      intro r0 stA hspA hhA htpA _
      dsimp only [seqRep5]; rw [Nat.add_zero, <- htpA, <- hhA, setTapeHead5_self_id]; exact runs5_nil hspA
    | succ c0 ih =>
      intro r0 stA hspA hhA htpA hlt
      have hw := runs5_actOne (t := tTmp5) (fn := fun _ => Fin.mk 1 (by omega)) (mv := .right) hspA
        (by rw [hhA]; change r0 + 1 < Smax; omega)
      have hwEq : stA.stepTape tTmp5 (Fin.mk 1 (by omega)) .right =
          setTapeHead5 stA tTmp5 (r0 + 1) (unaryTape (r0 + 1)) := by
        conv => lhs; rw [<- setTapeHead5_self_id stA tTmp5, hhA, htpA]
        rw [setTapeHead5_stepTape, writeTape_unaryTape_succ]; rfl
      rw [hwEq] at hw
      have hsp1 : (setTapeHead5 stA tTmp5 (r0 + 1) (unaryTape (r0 + 1))).InSpace Smax :=
        setTapeHead5_inSpace hspA (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
      have h2 := ih (r0 + 1) _ hsp1 (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl])
        (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) (by omega)
      rw [setTapeHead5_overwrite] at h2
      have hadd : r0 + 1 + c0 = r0 + (c0 + 1) := by omega
      rw [hadd] at h2
      exact runs5_mono (by omega) (runs5_seq hw h2)
  let s : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st0 tTmp5 (p * K) (unaryTape (p * K))) tS5 p (unaryTape m)
  let s' : Nat -> MState 5 3 := fun p =>
    setTapeHead5 (setTapeHead5 st0 tTmp5 ((p + 1) * K) (unaryTape ((p + 1) * K))) tS5 p (unaryTape m)
  have hspF : forall p q, p <= m -> q <= m ->
      (setTapeHead5 (setTapeHead5 st0 tTmp5 (q * K) (unaryTape (q * K))) tS5 p (unaryTape m)).InSpace Smax :=
    fun p q hp hq => by
      have hqlt : q * K < Smax := by rw [Nat.mul_comm q K]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K hq) hKm
      exact setTapeHead5_inSpace (setTapeHead5_inSpace hsp0 hqlt (fun i hi => by rw [unaryTape_ge (by omega)]))
        (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
  have hwl := runs5_whileRight (t := tS5) (body := seqRep5 K (write1Right5 tTmp5)) (Smax := Smax) (B := K) s s' m 0
    (fun r hr => by
      simp only [Nat.zero_add]; have hspR := hspF r r (by omega) (by omega)
      have hnz : Not ((s r).read tS5 = Fin.mk 0 (by omega)) := by
        dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_lt hr]; intro h; cases h
      have hr1 : (r + 1) * K < Smax := by
        rw [Nat.mul_comm (r + 1) K]
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K (by omega : r + 1 <= m)) hKm
      have hb := hRep K (r * K) (s r) hspR
        (by dsimp only [s, setTapeHead5]; rw [ite_eq_right (by decide), ite_eq_left rfl])
        (by dsimp only [s, setTapeHead5]; rw [ite_eq_right (by decide), ite_eq_left rfl])
        (by rw [Nat.succ_mul] at hr1; exact hr1)
      have hbEq : setTapeHead5 (s r) tTmp5 (r * K + K) (unaryTape (r * K + K)) = s' r := by
        dsimp only [s, s']; rw [setTapeHead5_comm _ (by decide : Not (tS5 = tTmp5)), setTapeHead5_overwrite]
        rw [Nat.succ_mul]
      rw [hbEq] at hb
      have hstep : (s' r).stepTape tS5 ((s' r).read tS5) .right = s (r + 1) := by
        dsimp only [s', s, MState.read]; rw [setTapeHead5_stepTape]
        dsimp only [setTapeHead5, applyMove]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]
      exact And.intro hspR (And.intro hnz (And.intro hb (And.intro (hspF r (r + 1) (by omega) (by omega))
        (And.intro (by dsimp only [s', setTapeHead5]; rw [ite_eq_left rfl]; omega) hstep)))))
    (by simp only [Nat.zero_add]; exact hspF m m (Nat.le_refl m) (Nat.le_refl m))
    (by simp only [Nat.zero_add]; dsimp only [s, MState.read, setTapeHead5]
        rw [ite_eq_left rfl, ite_eq_left rfl, unaryTape_ge (Nat.le_refl m)])
  simp only [Nat.zero_add] at hwl
  have hs0 : s 0 = st0 := by dsimp only [s]; rw [Nat.zero_mul, setTapeHead5_mkSt5_3, setTapeHead5_mkSt5_1]
  rw [hs0] at hwl
  have hrewS := runs5_rewind5 (t := tS5) (Smax := Smax) m (s m)
    (by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]) (hspF m m (Nat.le_refl m) (Nat.le_refl m))
  rw [setHead5_eq_setTapeHead5] at hrewS
  have htpSm : (s m).tapes tS5 = unaryTape m := by dsimp only [s, setTapeHead5]; rw [ite_eq_left rfl]
  rw [htpSm] at hrewS
  have hrewSEq : setTapeHead5 (s m) tS5 0 (unaryTape m) = setTapeHead5 st0 tTmp5 (K * m) (unaryTape (K * m)) := by
    dsimp only [s]; rw [setTapeHead5_overwrite, setTapeHead5_comm _ (by decide : Not (tTmp5 = tS5)),
      setTapeHead5_mkSt5_1, Nat.mul_comm m K]
  rw [hrewSEq] at hrewS
  have hspAfter1 : (setTapeHead5 st0 tTmp5 (K * m) (unaryTape (K * m))).InSpace Smax :=
    setTapeHead5_inSpace hsp0 hKm (fun i hi => by rw [unaryTape_ge (by omega)])
  have hrewT := runs5_rewind5 (t := tTmp5) (Smax := Smax) (K * m) _
    (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) hspAfter1
  rw [setHead5_eq_setTapeHead5] at hrewT
  have htpT : (setTapeHead5 st0 tTmp5 (K * m) (unaryTape (K * m))).tapes tTmp5 = unaryTape (K * m) := by
    dsimp only [setTapeHead5]; rw [ite_eq_left rfl]
  rw [htpT, setTapeHead5_overwrite, setTapeHead5_mkSt5_3] at hrewT
  have hsp2 : (mkSt5 x 0 m 0 (K * m) []).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hClrS := runs5_clearUnary5 (t := tS5) (Smax := Smax) (k := m) hm0 rfl rfl hsp2
  rw [setTapeHead5_mkSt5_1] at hClrS
  have hsp3 : (mkSt5 x 0 0 0 (K * m) []).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hCp := runs5_copyUnary5 (src := tTmp5) (dst := tS5) (by decide) hKm rfl rfl rfl rfl hsp3
  rw [setTapeHead5_mkSt5_1] at hCp
  have hsp4 : (mkSt5 x 0 (K * m) 0 (K * m) []).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hClrT := runs5_clearUnary5 (t := tTmp5) (Smax := Smax) (k := K * m) hKm rfl rfl hsp4
  rw [setTapeHead5_mkSt5_3] at hClrT
  have hsp5 : (mkSt5 x 0 (K * m) 0 0 []).InSpace Smax :=
    mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hAll := runs5_seq (runs5_seq hwl hrewS)
    (runs5_seq hrewT (runs5_seq hClrS (runs5_seq hCp (runs5_seq hClrT (runs5_nil hsp5)))))
  have hmAdd : m * (K + 2) + 2 * m = m * (K + 4) := by rw [Nat.mul_add, Nat.mul_add]; omega
  exact runs5_mono (by omega) hAll

/-- Five-tape program computing `hardSpace c d |x|` in unary on tape `tS5`. -/
def computeHardSpace5 (c d : Nat) : List Instr5 :=
  seqList5 [initSPlus1_5, seqRep5 (Nat.max d 1 - 1) mulSByInPlus1_5, mulSByConst_5 (2 * c + 2)]

/-- Exact execution and quadratic-in-`S` step budget for `computeHardSpace5 c d`. -/
theorem runs5_computeHardSpace5 {Smax : Nat} (c d : Nat) {x : List Bool}
    (hSlt : hardSpace c d x.length < Smax) :
    Runs5 (computeHardSpace5 c d) Smax (mkSt5 x 0 0 0 0 []) (mkSt5 x 0 (hardSpace c d x.length) 0 0 [])
      ((40 * Nat.max d 1 + 2 * c + 40) * (hardSpace c d x.length * hardSpace c d x.length + 1)) := by
  let S := hardSpace c d x.length
  have hSge := hardSpace_ge c d x.length
  have h1 := runs5_initSPlus1_5 (Smax := Smax) (x := x) (by omega)
  have hPow : forall (k m : Nat), m * (x.length + 1) ^ k <= S ->
      Runs5 (seqRep5 k mulSByInPlus1_5) Smax (mkSt5 x 0 m 0 0 [])
        (mkSt5 x 0 (m * (x.length + 1) ^ k) 0 0 []) (k * (5 * (S * S) + 26 * S + 10)) := by
    intro k; induction k with
    | zero =>
      intro m hm; dsimp only [seqRep5]; rw [Nat.pow_zero, Nat.mul_one] at hm |-; rw [Nat.zero_mul]
      exact runs5_nil (mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega)
        (by simp only [List.length_nil]; omega))
    | succ k ih =>
      intro m hm
      have hpow1 : 1 <= (x.length + 1) ^ k := Nat.pow_pos (Nat.succ_pos _)
      have hpow2 : x.length + 1 <= (x.length + 1) ^ (k + 1) := by
        have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (by omega : 1 <= k + 1)
        rwa [Nat.pow_one] at this
      have hmLeS : m <= S := by
        have := Nat.mul_le_mul_left m (Nat.le_trans (Nat.succ_pos x.length) hpow2)
        rw [Nat.mul_one] at this; omega
      have hmnLeS : m * (x.length + 1) <= S := by
        have := Nat.mul_le_mul_left m hpow2; omega
      have hStep := runs5_mulSByInPlus1_5 (Smax := Smax) (m := m) (x := x) (by omega) (by omega) (by omega)
      have hRest := ih (m * (x.length + 1)) (by
        have heq : m * (x.length + 1) * (x.length + 1) ^ k = m * (x.length + 1) ^ (k + 1) := by
          rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (x.length + 1)]
        rw [heq]; exact hm)
      have heq2 : m * (x.length + 1) * (x.length + 1) ^ k = m * (x.length + 1) ^ (k + 1) := by
        rw [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (x.length + 1)]
      rw [heq2] at hRest
      have hseq := runs5_seq hStep hRest
      have hmx : m * x.length <= S * S := Nat.mul_le_mul hmLeS (by omega)
      have hmb1 : m * (5 * x.length + 7) <= 5 * (S * S) + 7 * S := by
        rw [Nat.mul_add, <- Nat.mul_assoc, Nat.mul_comm m 5, Nat.mul_assoc]
        have := Nat.mul_le_mul_left 5 hmx; have := Nat.mul_le_mul_right 7 hmLeS; omega
      have hmb2 : 14 * (m * (x.length + 1)) <= 14 * S := Nat.mul_le_mul_left 14 hmnLeS
      have hstepB : m * (5 * x.length + 7) + 14 * (m * (x.length + 1)) + 5 * m + 10 <= 5 * (S * S) + 26 * S + 10 := by
        omega
      refine runs5_mono ?_ hseq
      have hsm : (k + 1) * (5 * (S * S) + 26 * S + 10) =
          (5 * (S * S) + 26 * S + 10) + k * (5 * (S * S) + 26 * S + 10) := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hsm]; exact Nat.add_le_add_right hstepB _
  let e := Nat.max d 1 - 1
  have hePow : (x.length + 1) * (x.length + 1) ^ e = (x.length + 1) ^ (Nat.max d 1) := by
    have h1e : e + 1 = Nat.max d 1 := by
      dsimp only [e]; have := Nat.le_max_right d 1; rw [<- nat_max_eq] at this; omega
    rw [<- h1e, Nat.pow_succ, Nat.mul_comm]
  have hPowLeS : (x.length + 1) ^ (Nat.max d 1) <= S := by
    dsimp only [S, hardSpace]
    have := Nat.mul_le_mul_right ((x.length + 1) ^ (Nat.max d 1)) (by omega : 1 <= 2 * c + 2)
    simpa only [Nat.one_mul] using this
  have h2 := hPow e (x.length + 1) (by rw [hePow]; exact hPowLeS)
  rw [hePow] at h2
  have h3 := runs5_mulSByConst_5 (Smax := Smax) (m := (x.length + 1) ^ (Nat.max d 1)) (x := x) (2 * c + 2)
    (by exact hSlt) (by omega) (by omega)
  have hspEnd : (mkSt5 x 0 S 0 0 []).InSpace Smax :=
    mkSt5_inSpace (by omega) (by omega) (by omega) (by omega) (by omega) (by simp only [List.length_nil]; omega)
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_nil hspEnd)))
  have hSsq : S <= S * S := by have := Nat.mul_le_mul_left S (by omega : 1 <= S); simpa only [Nat.mul_one] using this
  have hB2 : e * (5 * (S * S) + 26 * S + 10) <= Nat.max d 1 * (40 * (S * S) + 10) := by
    have h1' : 5 * (S * S) + 26 * S + 10 <= 40 * (S * S) + 10 := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by dsimp only [e]; omega)) (Nat.mul_le_mul_left _ h1')
  have hB3 : (x.length + 1) ^ (Nat.max d 1) * (2 * c + 2 + 4) <= (2 * c + 6) * S := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left (2 * c + 6) hPowLeS
  have hFinalB : (7 * x.length + 6) + (e * (5 * (S * S) + 26 * S + 10) +
      ((x.length + 1) ^ (Nat.max d 1) * (2 * c + 2 + 4) + 14 * S + 5 * (x.length + 1) ^ (Nat.max d 1) + 10 + 0)) <=
      (40 * Nat.max d 1 + 2 * c + 40) * (S * S + 1) := by
    have hA1 : Nat.max d 1 * (40 * (S * S) + 10) <= 40 * Nat.max d 1 * (S * S + 1) := by
      have : 40 * (S * S) + 10 <= 40 * (S * S + 1) := by omega
      calc Nat.max d 1 * (40 * (S * S) + 10) <= Nat.max d 1 * (40 * (S * S + 1)) := Nat.mul_le_mul_left _ this
        _ = 40 * Nat.max d 1 * (S * S + 1) := by rw [<- Nat.mul_assoc, Nat.mul_comm (Nat.max d 1) 40]
    have hA2 : (2 * c + 6) * S <= (2 * c + 6) * (S * S + 1) := Nat.mul_le_mul_left _ (by omega)
    have hA3 : 34 * (S * S + 1) = 34 * (S * S) + 34 := by rw [Nat.mul_add, Nat.mul_one]
    have hExp : (40 * Nat.max d 1 + 2 * c + 40) * (S * S + 1) =
        40 * Nat.max d 1 * (S * S + 1) + (2 * c + 6) * (S * S + 1) + 34 * (S * S + 1) := by
      rw [<- Nat.add_mul, <- Nat.add_mul]; congr 1
    omega
  exact runs5_mono hFinalB hAll

/-- Factors `encodeFinList (m * n) f` into nested `encodeFinList m` and `encodeFinList n` encodings. -/
theorem encodeFinList_mul (m n : Nat) (f : Fin (m * n) -> List Bool) :
    encodeFinList (m * n) f =
      encodeFinList m (fun i => encodeFinList n (fun j => f (Fin.mk (i.val * n + j.val)
        (by have := i.isLt; have := j.isLt
            have h1 : (i.val + 1) * n <= m * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at h1; omega)))) := by
  induction m with
  | zero =>
    have hz : 0 * n = 0 := Nat.zero_mul n
    exact encodeFinList_congr hz f (fun i => Fin.elim0 i) (fun i hi => by rw [hz] at hi; omega)
  | succ m ih =>
    have hmul : (m + 1) * n = n + m * n := by rw [Nat.succ_mul, Nat.add_comm]
    have h1 := encodeFinList_congr hmul f (fun k => f (Fin.mk k.val (by omega))) (fun _ _ => rfl)
    rw [h1, encodeFinList_add]
    dsimp only [encodeFinList]
    congr 1
    . exact encodeFinList_congr rfl _ _ (fun j hj => by
        congr 1; apply Fin.ext; dsimp only [Fin.val_zero]; rw [Nat.zero_mul, Nat.zero_add])
    . rw [ih (fun k => f (Fin.mk (n + k.val) (by omega)))]
      exact encodeFinList_congr rfl _ _ (fun i hi => encodeFinList_congr rfl _ _ (fun j hj => by
        congr 1; apply Fin.ext; dsimp only [Fin.succ]; rw [Nat.succ_mul]; omega))

/-- Expresses `encodeUnary n` as `repBits n [true] ++ [false]`. -/
theorem encodeUnary_eq_repBits (n : Nat) : encodeUnary n = repBits n [true] ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [encodeUnary, repBits]; rw [ih]; rfl

/-- Expresses `encodeNMaxVec q f` for a constant vector as `repBits q (encodeNMax v)`. -/
theorem encodeNMaxVec_const (q : Nat) (v : NMax) (f : Fin q -> NMax) (hf : forall i, f i = v) :
    encodeNMaxVec q f = repBits q (encodeNMax v) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change encodeNMax (f 0) ++ encodeNMaxVec q (fun i => f i.succ) = encodeNMax v ++ repBits q (encodeNMax v)
    rw [hf 0, ih (fun i => f i.succ) (fun i => hf i.succ)]

/-- Expresses `encodeNMaxVec q f` for a one-hot vector with entry `v` at column `col`. -/
theorem encodeNMaxVec_oneHot (q col : Nat) (hcol : col < q) (v : NMax) (f : Fin q -> NMax)
    (hf : forall i : Fin q, f i = if i.val = col then v else .negInf) :
    encodeNMaxVec q f = repBits col [false, false] ++ encodeNMax v ++ repBits (q - 1 - col) [false, false] := by
  have hsum : q = col + (1 + (q - 1 - col)) := by omega
  dsimp only [encodeNMaxVec]
  have h1 := encodeFinList_congr hsum (fun i => encodeNMax (f i)) (fun i => encodeNMax (f (Fin.mk i.val (by omega))))
    (fun _ _ => rfl)
  rw [h1, encodeFinList_add, encodeFinList_add]
  have hL : encodeFinList col (fun i => encodeNMax (f (Fin.mk i.val (by omega)))) = repBits col [false, false] :=
    encodeNMaxVec_const col .negInf (fun i => f (Fin.mk i.val (by omega)))
      (fun i => by rw [hf]; exact ite_eq_right (by have := i.isLt; dsimp only [Fin.val_mk]; omega))
  have hM : encodeFinList 1 (fun i => encodeNMax (f (Fin.mk (col + i.val) (by omega)))) = encodeNMax v := by
    dsimp only [encodeFinList]; rw [List.append_nil, hf]
    rw [ite_eq_left (by dsimp only [Fin.val_zero, Fin.val_mk]; omega)]
  have hR : encodeFinList (q - 1 - col) (fun i => encodeNMax (f (Fin.mk (col + (1 + i.val)) (by omega)))) =
      repBits (q - 1 - col) [false, false] :=
    encodeNMaxVec_const (q - 1 - col) .negInf (fun i => f (Fin.mk (col + (1 + i.val)) (by omega)))
      (fun i => by rw [hf]; exact ite_eq_right (by dsimp only [Fin.val_mk]; omega))
  rw [hL, hM, hR, List.append_assoc]

/-- Expresses `encodeNMaxVec q f` for a two-hot vector with entry `v` at columns `c1 < c2`. -/
theorem encodeNMaxVec_twoHot (q c1 c2 : Nat) (h12 : c1 < c2) (hc2 : c2 < q) (v : NMax) (f : Fin q -> NMax)
    (hf : forall i : Fin q, f i = if i.val = c1 \/ i.val = c2 then v else .negInf) :
    encodeNMaxVec q f = repBits c1 [false, false] ++ encodeNMax v ++
      repBits (c2 - c1 - 1) [false, false] ++ encodeNMax v ++ repBits (q - 1 - c2) [false, false] := by
  have hsum : q = c1 + (1 + ((c2 - c1 - 1) + (1 + (q - 1 - c2)))) := by omega
  dsimp only [encodeNMaxVec]
  have h1 := encodeFinList_congr hsum (fun i => encodeNMax (f i)) (fun i => encodeNMax (f (Fin.mk i.val (by omega))))
    (fun _ _ => rfl)
  rw [h1, encodeFinList_add, encodeFinList_add, encodeFinList_add, encodeFinList_add]
  have hA : encodeFinList c1 (fun i => encodeNMax (f (Fin.mk i.val (by omega)))) = repBits c1 [false, false] :=
    encodeNMaxVec_const c1 .negInf _
      (fun i => by rw [hf]; exact ite_eq_right (by have := i.isLt; dsimp only [Fin.val_mk]; omega))
  have hB : encodeFinList 1 (fun i => encodeNMax (f (Fin.mk (c1 + i.val) (by omega)))) = encodeNMax v := by
    dsimp only [encodeFinList]; rw [List.append_nil, hf]
    rw [ite_eq_left (Or.inl (by dsimp only [Fin.val_zero, Fin.val_mk]; omega))]
  have hC : encodeFinList (c2 - c1 - 1) (fun i => encodeNMax (f (Fin.mk (c1 + (1 + i.val)) (by omega)))) =
      repBits (c2 - c1 - 1) [false, false] :=
    encodeNMaxVec_const _ .negInf _
      (fun i => by rw [hf]; exact ite_eq_right (by have := i.isLt; dsimp only [Fin.val_mk]; omega))
  have hD : encodeFinList 1 (fun i => encodeNMax
      (f (Fin.mk (c1 + (1 + ((c2 - c1 - 1) + i.val))) (by omega)))) = encodeNMax v := by
    dsimp only [encodeFinList]; rw [List.append_nil, hf]
    rw [ite_eq_left (Or.inr (by dsimp only [Fin.val_zero, Fin.val_mk]; omega))]
  have hE : encodeFinList (q - 1 - c2) (fun i => encodeNMax
      (f (Fin.mk (c1 + (1 + ((c2 - c1 - 1) + (1 + i.val)))) (by omega)))) =
      repBits (q - 1 - c2) [false, false] :=
    encodeNMaxVec_const _ .negInf _ (fun i => by rw [hf]; exact ite_eq_right (by dsimp only [Fin.val_mk]; omega))
  rw [hA, hB, hC, hD, hE]; simp only [List.append_assoc]

/-- Exact execution and step-budget lemma for `seqFin5 n prog` concatenating `encodeFinList n bits`. -/
theorem runs5_seqFin5 {Smax B : Nat} {x : List Bool} {inH S j rem : Nat}
    (hx : x.length <= Smax) (hin : inH < Smax) (hS : S <= Smax) (hj : j <= Smax) (hr : rem <= Smax) :
    forall (n : Nat) (prog : Fin n -> List Instr5) (bits : Fin n -> List Bool) (out : List Bool),
    out.length + (encodeFinList n bits).length < Smax ->
    (forall (i : Fin n) (acc : List Bool), acc.length + (bits i).length < Smax ->
      Runs5 (prog i) Smax (mkSt5 x inH S j rem acc) (mkSt5 x inH S j rem (acc ++ bits i)) B) ->
    Runs5 (seqFin5 n prog) Smax (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeFinList n bits)) (n * B) := by
  intro n; induction n with
  | zero =>
    intro prog bits out hout _
    dsimp only [seqFin5, encodeFinList]; rw [List.append_nil, Nat.zero_mul]
    exact runs5_nil (mkSt5_inSpace hin hx hS hj hr (by omega))
  | succ n ih =>
    intro prog bits out hout hP
    dsimp only [seqFin5, encodeFinList] at hout |-
    rw [List.length_append] at hout
    have h1 := hP 0 out (by omega)
    have h2 := ih (fun i => prog i.succ) (fun i => bits i.succ) (out ++ bits 0)
      (by rw [List.length_append]; omega) (fun i acc hacc => hP i.succ acc hacc)
    have hseq := runs5_seq h1 h2
    rw [List.append_assoc] at hseq
    exact runs5_mono (by rw [Nat.succ_mul]; omega) hseq

/-- Conditionally repeats `m` copies of `pat` once per unary mark on tape `t` (no-op when `m = 0`). -/
def emitOptFor (t : Fin 5) (m : Nat) (pat : List Bool) : List Instr5 :=
  if m = 0 then [] else forUnary5 t (emitBits5 (repBits m pat))

/-- Conditionally repeats `m` copies of `pat` for `k - 1` marks on tape `t` (no-op when `m = 0`). -/
def emitOptForM1 (t : Fin 5) (m : Nat) (pat : List Bool) : List Instr5 :=
  if m = 0 then [] else forUnaryM1_5 t (emitBits5 (repBits m pat))

/-- Execution and step-budget lemma for `emitOptFor`. -/
theorem runs5_emitOptFor {t : Fin 5} (htOut : Not (t = tOut5))
    {Smax k : Nat} {st : MState 5 3} {out pat : List Bool} (m : Nat)
    (hk : k < Smax) (hhd : st.heads t = 0) (htp : st.tapes t = unaryTape k)
    (houtH : st.heads tOut5 = out.length) (houtT : st.tapes tOut5 = initTape 3 (Nat.le_refl 3) out)
    (hsp : st.InSpace Smax) (hlen : out.length + (k * m) * pat.length < Smax) :
    Runs5 (emitOptFor t m pat) Smax st
      (setTapeHead5 st tOut5 (out ++ repBits (k * m) pat).length
        (initTape 3 (Nat.le_refl 3) (out ++ repBits (k * m) pat)))
      (k * (m * pat.length + 4) + 2) := by
  dsimp only [emitOptFor]; by_cases hm : m = 0
  . rw [ite_eq_left hm]; subst hm; rw [Nat.mul_zero]; dsimp only [repBits]; rw [List.append_nil]
    rw [<- houtT, <- houtH, setTapeHead5_self_id]; exact runs5_mono (by omega) (runs5_nil hsp)
  . rw [ite_eq_right hm]
    have h := runs5_forUnary_emit_gen htOut (Nat.zero_le k) hk hhd htp houtH houtT hsp
      (by rw [Nat.sub_zero, repBits_len, <- Nat.mul_assoc]; exact hlen)
    rw [Nat.sub_zero, <- repBits_mul, repBits_len] at h
    have hstEq : setTapeHead5 (setTapeHead5 st tOut5 (out ++ repBits (k * m) pat).length
        (initTape 3 (Nat.le_refl 3) (out ++ repBits (k * m) pat))) t 0 (unaryTape k) =
        setTapeHead5 st tOut5 (out ++ repBits (k * m) pat).length
          (initTape 3 (Nat.le_refl 3) (out ++ repBits (k * m) pat)) := by
      rw [setTapeHead5_comm _ (fun h => htOut h.symm), <- htp, <- hhd, setTapeHead5_self_id]
    rw [hstEq] at h; exact h

/-- Execution and step-budget lemma for `emitOptForM1`. -/
theorem runs5_emitOptForM1 {t : Fin 5} (htOut : Not (t = tOut5))
    {Smax k : Nat} {st : MState 5 3} {out pat : List Bool} (m : Nat)
    (hm1 : m = 0 \/ 1 <= k) (hk : k < Smax) (hhd : st.heads t = 0) (htp : st.tapes t = unaryTape k)
    (houtH : st.heads tOut5 = out.length) (houtT : st.tapes tOut5 = initTape 3 (Nat.le_refl 3) out)
    (hsp : st.InSpace Smax) (hlen : out.length + ((k - 1) * m) * pat.length < Smax) :
    Runs5 (emitOptForM1 t m pat) Smax st
      (setTapeHead5 st tOut5 (out ++ repBits ((k - 1) * m) pat).length
        (initTape 3 (Nat.le_refl 3) (out ++ repBits ((k - 1) * m) pat)))
      (k * (m * pat.length + 4) + 3) := by
  dsimp only [emitOptForM1]; by_cases hm : m = 0
  . rw [ite_eq_left hm]; subst hm; rw [Nat.mul_zero]; dsimp only [repBits]; rw [List.append_nil]
    rw [<- houtT, <- houtH, setTapeHead5_self_id]; exact runs5_mono (by omega) (runs5_nil hsp)
  . rw [ite_eq_right hm]
    have hk1 : 1 <= k := match hm1 with | Or.inl h0 => absurd h0 hm | Or.inr h => h
    have hstR := runs5_actOne (t := t) (fn := id) (mv := .right) hsp (by rw [hhd]; change 1 < Smax; omega)
    have hstREq : st.stepTape t (id (st.read t)) .right = setTapeHead5 st t 1 (unaryTape k) := by
      conv => lhs; rw [<- setTapeHead5_self_id st t, hhd, htp]
      dsimp only [MState.read, id]; rw [setTapeHead5_stepTape]
      dsimp only [setTapeHead5]; rw [ite_eq_left rfl, ite_eq_left rfl, writeTape_same]; rfl
    rw [hstREq] at hstR
    have hsp1 : (setTapeHead5 st t 1 (unaryTape k)).InSpace Smax :=
      setTapeHead5_inSpace hsp (by omega) (fun i hi => by rw [unaryTape_ge (by omega)])
    have hneO : Not (tOut5 = t) := fun h => htOut h.symm
    have h := runs5_forUnary_emit_gen htOut hk1 hk
      (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl]) (by dsimp only [setTapeHead5]; rw [ite_eq_left rfl])
      (by dsimp only [setTapeHead5]; rw [ite_eq_right hneO, houtH])
      (by dsimp only [setTapeHead5]; rw [ite_eq_right hneO, houtT]) hsp1
      (by rw [repBits_len, <- Nat.mul_assoc]; exact hlen)
    rw [<- repBits_mul, repBits_len] at h
    have hstEq : setTapeHead5 (setTapeHead5 (setTapeHead5 st t 1 (unaryTape k)) tOut5
        (out ++ repBits ((k - 1) * m) pat).length (initTape 3 (Nat.le_refl 3) (out ++ repBits ((k - 1) * m) pat)))
        t 0 (unaryTape k) =
        setTapeHead5 st tOut5 (out ++ repBits ((k - 1) * m) pat).length
          (initTape 3 (Nat.le_refl 3) (out ++ repBits ((k - 1) * m) pat)) := by
      rw [setTapeHead5_comm _ hneO, setTapeHead5_overwrite, <- htp, <- hhd, setTapeHead5_self_id]
    rw [hstEq] at h
    exact runs5_mono (by omega) (runs5_seq hstR h)

/-- Emits a linear combination of `c0, S, S - 1, j, j - 1, rem` copies of `encodeNMax .negInf`. -/
def emitLinearNegInf (c0 s0 sm0 j0 jm0 r0 : Nat) : List Instr5 :=
  seqList5 [
    emitBits5 (repBits c0 [false, false]),
    emitOptFor tS5 s0 [false, false],
    emitOptForM1 tS5 sm0 [false, false],
    emitOptFor tCtr5 j0 [false, false],
    emitOptForM1 tCtr5 jm0 [false, false],
    emitOptFor tTmp5 r0 [false, false]
  ]

/-- Exact execution and step-budget lemma for `emitLinearNegInf`. -/
theorem runs5_emitLinearNegInf {Smax : Nat} {x out : List Bool} {inH S j rem : Nat}
    (c0 s0 sm0 j0 jm0 r0 : Nat)
    (hS1 : 1 <= S) (hjm : jm0 = 0 \/ 1 <= j)
    (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (hout : out.length + 2 * (c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem) < Smax) :
    Runs5 (emitLinearNegInf c0 s0 sm0 j0 jm0 r0) Smax
      (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem
        (out ++ repBits (c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem) [false, false]))
      (2 * c0 + S * (2 * (s0 + sm0 + j0 + jm0 + r0) + 20) + 12) := by
  let pat := [false, false]
  have hplen : pat.length = 2 := rfl
  let o1 := out ++ repBits c0 pat
  let o2 := o1 ++ repBits (S * s0) pat
  let o3 := o2 ++ repBits ((S - 1) * sm0) pat
  let o4 := o3 ++ repBits (j * j0) pat
  let o5 := o4 ++ repBits ((j - 1) * jm0) pat
  let o6 := o5 ++ repBits (rem * r0) pat
  have hlen6 : o6.length = out.length + 2 * (c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem) := by
    dsimp only [o6, o5, o4, o3, o2, o1]
    simp only [List.length_append, repBits_len, hplen]
    rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0, Nat.mul_comm (j - 1) jm0, Nat.mul_comm rem r0]
    omega
  have hsp : forall bs : List Bool, bs.length < Smax -> (mkSt5 x inH S j rem bs).InSpace Smax := fun bs hb =>
    mkSt5_inSpace hin hx (by omega) (by omega) (by omega) hb
  have h2p : ([false, false] : List Bool).length = 2 := rfl
  have h1 := runs5_emitBits5_gen (repBits c0 pat) (mkSt5 x inH S j rem out) out (hsp out (by omega)) rfl rfl
    (by rw [repBits_len, hplen]; omega)
  rw [setTapeHead5_mkSt5_4] at h1
  have h2 := runs5_emitOptFor (t := tS5) (pat := [false, false]) (by decide) s0 hS rfl rfl rfl rfl
    (hsp o1 (by dsimp only [o1, pat]; simp only [List.length_append, repBits_len, h2p]; omega))
    (by dsimp only [o1, pat]; simp only [List.length_append, repBits_len, h2p]; rw [Nat.mul_comm S s0]; omega)
  rw [setTapeHead5_mkSt5_4] at h2
  have h3 := runs5_emitOptForM1 (t := tS5) (pat := [false, false]) (by decide) sm0 (Or.inr hS1) hS rfl rfl rfl rfl
    (hsp o2 (by
      dsimp only [o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0]; omega))
    (by
      dsimp only [o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0]; omega)
  rw [setTapeHead5_mkSt5_4] at h3
  have h4 := runs5_emitOptFor (t := tCtr5) (pat := [false, false]) (by decide) j0 (by omega) rfl rfl rfl rfl
    (hsp o3 (by
      dsimp only [o3, o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0]; omega))
    (by
      dsimp only [o3, o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0]; omega)
  rw [setTapeHead5_mkSt5_4] at h4
  have h5 := runs5_emitOptForM1 (t := tCtr5) (pat := [false, false]) (by decide) jm0 hjm (by omega) rfl rfl rfl rfl
    (hsp o4 (by
      dsimp only [o4, o3, o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0]; omega))
    (by
      dsimp only [o4, o3, o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0, Nat.mul_comm (j - 1) jm0]; omega)
  rw [setTapeHead5_mkSt5_4] at h5
  have h6 := runs5_emitOptFor (t := tTmp5) (pat := [false, false]) (by decide) r0 (by omega) rfl rfl rfl rfl
    (hsp o5 (by
      dsimp only [o5, o4, o3, o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0, Nat.mul_comm (j - 1) jm0]; omega))
    (by
      dsimp only [o5, o4, o3, o2, o1, pat]; simp only [List.length_append, repBits_len, h2p]
      rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0,
          Nat.mul_comm (j - 1) jm0, Nat.mul_comm rem r0]; omega)
  rw [setTapeHead5_mkSt5_4] at h6
  have ho6Eq : o6 = out ++ repBits (c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem) pat := by
    dsimp only [o6, o5, o4, o3, o2, o1]
    simp only [List.append_assoc, <- repBits_add]
    rw [Nat.mul_comm S s0, Nat.mul_comm (S - 1) sm0, Nat.mul_comm j j0, Nat.mul_comm (j - 1) jm0, Nat.mul_comm rem r0]
  change Runs5 _ _ _ (mkSt5 x inH S j rem o6) _ at h6
  rw [ho6Eq] at h6
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4
    (runs5_seq h5 (runs5_seq h6 (runs5_nil (hsp _ (by rw [<- ho6Eq, hlen6]; exact hout))))))))
  have hmJ : j * (j0 * 2 + 4) <= S * (j0 * 2 + 4) := Nat.mul_le_mul_right _ hj
  have hmJm : j * (jm0 * 2 + 4) <= S * (jm0 * 2 + 4) := Nat.mul_le_mul_right _ hj
  have hmR : rem * (r0 * 2 + 4) <= S * (r0 * 2 + 4) := Nat.mul_le_mul_right _ hrem
  have hSum : S * (s0 * 2 + 4) + S * (sm0 * 2 + 4) + S * (j0 * 2 + 4) + S * (jm0 * 2 + 4) + S * (r0 * 2 + 4) =
      S * (2 * (s0 + sm0 + j0 + jm0 + r0) + 20) := by
    rw [<- Nat.mul_add, <- Nat.mul_add, <- Nat.mul_add, <- Nat.mul_add]; congr 1; omega
  have hlen1 : (repBits c0 pat).length = 2 * c0 := by rw [repBits_len, hplen]; omega
  rw [hlen1, h2p] at hAll
  exact runs5_mono (by omega) hAll

/-- Per-row 5-tape step budget for emitting a single row of `hardAutB`'s transition matrix. -/
def rowBudget (M : DetTM) (S : Nat) : Nat :=
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  4 * (11 + C + A + 2) + S * (8 * (A + 4) + 50) + 60

/-- Emits a one-hot row of `NMax` values with linear `-inf` prefix, entry `v`, and linear `-inf` suffix. -/
def emitOneHot (c0 s0 sm0 j0 jm0 r0 : Nat) (v : NMax) (c1 s1 sm1 j1 jm1 r1 : Nat) : List Instr5 :=
  seqList5 [emitLinearNegInf c0 s0 sm0 j0 jm0 r0, emitBits5 (encodeNMax v), emitLinearNegInf c1 s1 sm1 j1 jm1 r1]

/-- Emits an all-`-inf` row of length `histNFASize M S + 2`. -/
def emitRowNegInf (M : DetTM) : List Instr5 :=
  emitLinearNegInf (11 + stepConst M) (cfgAlpha M.numStates M.alphaSize + 3) 0 0 0 0

/-- Emits a one-hot row of `hardAutB` with entry `v` at constant column `col`. -/
def emitRowAtConst (M : DetTM) (col : Nat) (v : NMax) : List Instr5 :=
  emitOneHot col 0 0 0 0 0 v (10 + stepConst M - col) (cfgAlpha M.numStates M.alphaSize + 3) 0 0 0 0

/-- Emits a one-hot row of `hardAutB` with entry `v` at column `k + S`. -/
def emitRowAtS1 (M : DetTM) (k : Nat) (v : NMax) : List Instr5 :=
  emitOneHot k 1 0 0 0 0 v (10 + stepConst M - k) (cfgAlpha M.numStates M.alphaSize + 2) 0 0 0 0

/-- Emits a one-hot row of `hardAutB` with entry `v` at column `k + 2 * S`. -/
def emitRowAtS2 (M : DetTM) (k : Nat) (v : NMax) : List Instr5 :=
  emitOneHot k 2 0 0 0 0 v (10 + stepConst M - k) (cfgAlpha M.numStates M.alphaSize + 1) 0 0 0 0

/-- Closed-form expansion `histNFASize M S + 2 = 11 + stepConst M + (cfgAlpha + 3) * S`. -/
theorem histNFASize_eq (M : DetTM) (S : Nat) :
    histNFASize M S + 1 + 1 = 11 + stepConst M + (cfgAlpha M.numStates M.alphaSize + 3) * S := by
  dsimp only [histNFASize]
  rw [Nat.mul_add S, Nat.mul_one, Nat.add_mul, Nat.mul_comm S]
  have h3 : 3 * S = S + S + S := by rw [Nat.succ_mul, Nat.two_mul]
  omega

/-- Lower bound `3 <= cfgAlpha M.numStates M.alphaSize`. -/
theorem cfgAlpha_ge_three (M : DetTM) : 3 <= cfgAlpha M.numStates M.alphaSize := by
  dsimp only [cfgAlpha]; have := M.hAlpha
  have h1 : 1 * M.alphaSize <= (M.numStates + 1) * M.alphaSize := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  rw [Nat.one_mul] at h1; omega

/-- Lower bounds `3 + cfgAlpha <= stepConst M` and `18 <= stepConst M`. -/
theorem stepConst_ge (M : DetTM) :
    3 + cfgAlpha M.numStates M.alphaSize <= stepConst M /\ 18 <= stepConst M := by
  have hA := cfgAlpha_ge_three M; dsimp only [stepConst]
  have hmul : 4 * 3 <= (cfgAlpha M.numStates M.alphaSize + 1) * cfgAlpha M.numStates M.alphaSize :=
    Nat.mul_le_mul (by omega) hA
  have hmul2 : 1 * cfgAlpha M.numStates M.alphaSize <=
      (cfgAlpha M.numStates M.alphaSize + 1) * cfgAlpha M.numStates M.alphaSize :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.one_mul] at hmul2; omega

/-- Exact execution and `rowBudget` lemma for `emitRowNegInf M`. -/
theorem runs5_emitRowNegInf {M : DetTM} {Smax S inH j rem : Nat} {x out : List Bool}
    (hS1 : 1 <= S) (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (f : Fin (histNFASize M S + 1 + 1) -> NMax)
    (hf : forall q, f q = .negInf)
    (hout : out.length + (encodeNMaxVec (histNFASize M S + 1 + 1) f).length < Smax) :
    Runs5 (emitRowNegInf M) Smax (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f)) (rowBudget M S) := by
  have hvec : encodeNMaxVec (histNFASize M S + 1 + 1) f = repBits (histNFASize M S + 1 + 1) [false, false] :=
    encodeNMaxVec_const _ .negInf f hf
  have hsum : 11 + stepConst M + (cfgAlpha M.numStates M.alphaSize + 3) * S +
      0 * (S - 1) + 0 * j + 0 * (j - 1) + 0 * rem =
      histNFASize M S + 1 + 1 := by
    rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero]
  have h2p : ([false, false] : List Bool).length = 2 := rfl
  have hlen : (encodeNMaxVec (histNFASize M S + 1 + 1) f).length = 2 * (histNFASize M S + 1 + 1) := by
    rw [hvec, repBits_len, h2p, Nat.mul_comm]
  have hrun := runs5_emitLinearNegInf (Smax := Smax) (x := x) (out := out) (inH := inH) (S := S) (j := j) (rem := rem)
    (11 + stepConst M) (cfgAlpha M.numStates M.alphaSize + 3) 0 0 0 0
    hS1 (Or.inl rfl) hin hx hS hj hrem (by rw [hsum, <- hlen]; exact hout)
  rw [hsum, <- hvec] at hrun
  refine runs5_mono ?_ hrun
  dsimp only [rowBudget]
  have hm : S * (2 * (cfgAlpha M.numStates M.alphaSize + 3 + 0 + 0 + 0 + 0) + 20) <=
      S * (8 * (cfgAlpha M.numStates M.alphaSize + 4) + 50) := Nat.mul_le_mul_left S (by omega)
  omega

/-- Exact execution and `rowBudget` lemma for `emitOneHot`. -/
theorem runs5_emitOneHot {M : DetTM} {Smax S inH j rem : Nat} {x out : List Bool}
    (c0 s0 sm0 j0 jm0 r0 c1 s1 sm1 j1 jm1 r1 : Nat) (v : NMax)
    (hvLen : (encodeNMax v).length = 2)
    (hS1 : 1 <= S) (hjm0 : jm0 = 0 \/ 1 <= j) (hjm1 : jm1 = 0 \/ 1 <= j)
    (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (hc0 : c0 <= 11 + stepConst M + cfgAlpha M.numStates M.alphaSize + 2)
    (hc1 : c1 <= 11 + stepConst M + cfgAlpha M.numStates M.alphaSize + 2)
    (hm0 : s0 + sm0 + j0 + jm0 + r0 <= cfgAlpha M.numStates M.alphaSize + 4)
    (hm1 : s1 + sm1 + j1 + jm1 + r1 <= cfgAlpha M.numStates M.alphaSize + 4)
    (f : Fin (histNFASize M S + 1 + 1) -> NMax)
    (hSum : (c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem) + 1 +
            (c1 + s1 * S + sm1 * (S - 1) + j1 * j + jm1 * (j - 1) + r1 * rem) = histNFASize M S + 1 + 1)
    (hf : forall q : Fin (histNFASize M S + 1 + 1),
      f q = if q.val = c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem then v else .negInf)
    (hout : out.length + (encodeNMaxVec (histNFASize M S + 1 + 1) f).length < Smax) :
    Runs5 (emitOneHot c0 s0 sm0 j0 jm0 r0 v c1 s1 sm1 j1 jm1 r1) Smax
      (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f)) (rowBudget M S) := by
  let N0 := c0 + s0 * S + sm0 * (S - 1) + j0 * j + jm0 * (j - 1) + r0 * rem
  let N1 := c1 + s1 * S + sm1 * (S - 1) + j1 * j + jm1 * (j - 1) + r1 * rem
  have hN1eq : histNFASize M S + 1 + 1 - 1 - N0 = N1 := by omega
  have hvec : encodeNMaxVec (histNFASize M S + 1 + 1) f =
      repBits N0 [false, false] ++ encodeNMax v ++ repBits N1 [false, false] := by
    rw [<- hN1eq]; exact encodeNMaxVec_oneHot _ N0 (by omega) v f hf
  have h2p : ([false, false] : List Bool).length = 2 := rfl
  have hlen : (encodeNMaxVec (histNFASize M S + 1 + 1) f).length = 2 * N0 + 2 + 2 * N1 := by
    rw [hvec]; simp only [List.length_append, repBits_len, h2p, hvLen]; omega
  let o1 := out ++ repBits N0 [false, false]
  let o2 := o1 ++ encodeNMax v
  have h1 := runs5_emitLinearNegInf (Smax := Smax) (x := x) (out := out) (inH := inH) (S := S) (j := j) (rem := rem)
    c0 s0 sm0 j0 jm0 r0 hS1 hjm0 hin hx hS hj hrem (by omega)
  have h2 := runs5_emitBits5_gen (Smax := Smax) (encodeNMax v) (mkSt5 x inH S j rem o1) o1
    (mkSt5_inSpace hin hx (by omega) (by omega) (by omega)
      (by dsimp only [o1]; rw [List.length_append, repBits_len, h2p]; omega))
    rfl rfl (by dsimp only [o1]; rw [List.length_append, repBits_len, h2p, hvLen]; omega)
  rw [setTapeHead5_mkSt5_4] at h2
  have h3 := runs5_emitLinearNegInf (Smax := Smax) (x := x) (out := o2) (inH := inH) (S := S) (j := j) (rem := rem)
    c1 s1 sm1 j1 jm1 r1 hS1 hjm1 hin hx hS hj hrem
    (by dsimp only [o2, o1]; simp only [List.length_append, repBits_len, h2p, hvLen]; omega)
  have hspE : (mkSt5 x inH S j rem (o2 ++ repBits N1 [false, false])).InSpace Smax :=
    mkSt5_inSpace hin hx (by omega) (by omega) (by omega)
      (by dsimp only [o2, o1]; simp only [List.length_append, repBits_len, h2p, hvLen]; omega)
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_nil hspE)))
  have hcat : o2 ++ repBits N1 [false, false] = out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f := by
    dsimp only [o2, o1]; rw [hvec]; simp only [List.append_assoc]
  rw [hcat, hvLen] at hAll
  refine runs5_mono ?_ hAll
  dsimp only [rowBudget]
  have hms : S * (2 * (s0 + sm0 + j0 + jm0 + r0) + 20) + S * (2 * (s1 + sm1 + j1 + jm1 + r1) + 20) <=
      S * (8 * (cfgAlpha M.numStates M.alphaSize + 4) + 50) := by
    rw [<- Nat.mul_add]; exact Nat.mul_le_mul_left S (by omega)
  omega

/-- Closed-form characterization of `init`, `final`, and `trans` entries of `hardAutB`. -/
theorem hardAutB_entries (M : DetTM) {S : Nat} (hS : 2 <= S) (x : List Bool) :
    let N := invalidHistNFA M S hS x
    let B := NFA.countOrZeroAut N.univToCof
    (forall q : Fin (histNFASize M S + 1 + 1),
      B.init q = if h0 : q.val = 0 then .fin 0 else if h1 : q.val = 1 then .negInf
        else if N.init (Fin.mk (q.val - 2) (by have := q.isLt; omega)) then .fin 0 else .negInf) /\
    (forall q : Fin (histNFASize M S + 1 + 1),
      B.final q = if h0 : q.val = 0 then .fin 0 else if h1 : q.val = 1 then .fin 0
        else if N.final (Fin.mk (q.val - 2) (by have := q.isLt; omega)) then .fin 0 else .negInf) /\
    (forall (a : Fin (cfgAlpha M.numStates M.alphaSize + 2)) (p q : Fin (histNFASize M S + 1 + 1)),
      B.trans a p q =
        if hp0 : p.val = 0 then (if q.val = 0 then .fin 0 else .negInf)
        else if hp1 : p.val = 1 then (if q.val = 1 then .fin 1 else .negInf)
        else if ha : a.val < cfgAlpha M.numStates M.alphaSize + 1 then
          if hq : 2 <= q.val then
            if N.trans (Fin.mk a.val ha) (Fin.mk (p.val - 2) (by have := p.isLt; omega))
              (Fin.mk (q.val - 2) (by have := q.isLt; omega)) then .fin 1 else .negInf
          else .negInf
        else
          if q.val = 1 then
            if N.final (Fin.mk (p.val - 2) (by have := p.isLt; omega)) then .fin 1 else .negInf
          else .negInf) := by
  intro N B
  refine And.intro (fun q => ?_) (And.intro (fun q => ?_) (fun a p q => ?_))
  . cases q using Fin.cases with
    | zero => rfl
    | succ q1 =>
      cases q1 using Fin.cases with
      | zero => rfl
      | succ r =>
        dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero, NFA.toMaxPlusCount, NFA.univToCof]
        simp only [Fin.cases_succ, Fin.val_succ]
        rw [dite_right (by omega : Not (r.val + 1 = 0)), dite_right (by omega : Not (r.val + 1 + 1 = 0)),
            dite_right (by omega : Not (r.val + 1 + 1 = 1))]
        have hr : (Fin.mk (r.val + 1 - 1) (by have := r.isLt; omega) : Fin (histNFASize M S)) =
            Fin.mk (r.val + 1 + 1 - 2) (by have := r.isLt; omega) := Fin.ext (by dsimp only []; omega)
        rw [hr]
  . cases q using Fin.cases with
    | zero => rfl
    | succ q1 =>
      cases q1 using Fin.cases with
      | zero => rfl
      | succ r =>
        dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero, NFA.toMaxPlusCount, NFA.univToCof]
        simp only [Fin.cases_succ, Fin.val_succ]
        rw [dite_right (by omega : Not (r.val + 1 = 0)), dite_right (by omega : Not (r.val + 1 + 1 = 0)),
            dite_right (by omega : Not (r.val + 1 + 1 = 1))]
        have hr : (Fin.mk (r.val + 1 - 1) (by have := r.isLt; omega) : Fin (histNFASize M S)) =
            Fin.mk (r.val + 1 + 1 - 2) (by have := r.isLt; omega) := Fin.ext (by dsimp only []; omega)
        rw [hr]
  . cases p using Fin.cases with
    | zero =>
      cases q using Fin.cases with
      | zero => rfl
      | succ q1 =>
        dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero]
        simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ]
        rw [ite_eq_right (by omega : Not (q1.val + 1 = 0))]; rfl
    | succ p1 =>
      cases p1 using Fin.cases with
      | zero =>
        cases q using Fin.cases with
        | zero => rfl
        | succ q1 =>
          cases q1 using Fin.cases with
          | zero => rfl
          | succ s =>
            dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero, NFA.toMaxPlusCount, NFA.univToCof]
            simp only [Fin.cases_succ, Fin.val_zero, Fin.val_succ, dite_true]
            rw [decide_eq_false (by omega : Not (s.val + 1 = 0)),
                ite_eq_right (by omega : Not (s.val + 1 + 1 = 1))]; rfl
      | succ r =>
        cases q using Fin.cases with
        | zero =>
          dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero]
          simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ]
          rw [dite_right (by omega : Not (r.val + 1 + 1 = 0)), dite_right (by omega : Not (r.val + 1 + 1 = 1))]
          by_cases ha : a.val < cfgAlpha M.numStates M.alphaSize + 1
          . rw [dite_left ha]; rfl
          . rw [dite_right ha]; rfl
        | succ q1 =>
          cases q1 using Fin.cases with
          | zero =>
            dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero, NFA.toMaxPlusCount, NFA.univToCof]
            simp only [Fin.cases_succ, Fin.val_zero, Fin.val_succ]
            rw [dite_right (by omega : Not (r.val + 1 = 0)), dite_right (by omega : Not (r.val + 1 + 1 = 0)),
                dite_right (by omega : Not (r.val + 1 + 1 = 1))]
            by_cases ha : a.val < cfgAlpha M.numStates M.alphaSize + 1
            . rw [dite_left ha, dite_left ha]; rfl
            . rw [dite_right ha, dite_right ha]
              have hr : (Fin.mk (r.val + 1 - 1) (by have := r.isLt; omega) : Fin (histNFASize M S)) =
                  Fin.mk (r.val + 1 + 1 - 2) (by have := r.isLt; omega) := Fin.ext (by dsimp only []; omega)
              rw [hr]; rfl
          | succ s =>
            dsimp only [B, NFA.countOrZeroAut, MaxPlusAutomaton.totalizeZero, NFA.toMaxPlusCount, NFA.univToCof]
            simp only [Fin.cases_succ, Fin.val_succ]
            rw [dite_right (by omega : Not (r.val + 1 = 0)), dite_right (by omega : Not (r.val + 1 + 1 = 0)),
                dite_right (by omega : Not (r.val + 1 + 1 = 1))]
            by_cases ha : a.val < cfgAlpha M.numStates M.alphaSize + 1
            . rw [dite_left ha, dite_left ha, dite_right (by omega : Not (s.val + 1 = 0)),
                  dite_left (by omega : 2 <= s.val + 1 + 1)]
              have hr : (Fin.mk (r.val + 1 - 1) (by have := r.isLt; omega) : Fin (histNFASize M S)) =
                  Fin.mk (r.val + 1 + 1 - 2) (by have := r.isLt; omega) := Fin.ext (by dsimp only []; omega)
              have hs : (Fin.mk (s.val + 1 - 1) (by have := s.isLt; omega) : Fin (histNFASize M S)) =
                  Fin.mk (s.val + 1 + 1 - 2) (by have := s.isLt; omega) := Fin.ext (by dsimp only []; omega)
              rw [hr, hs]
            . rw [dite_right ha, dite_right ha, ite_eq_right (by omega : Not (s.val + 1 + 1 = 1)),
                  decide_eq_false (by omega : Not (s.val + 1 = 0)), Bool.false_and]; rfl

/-- Exact execution and `rowBudget` lemma for `emitRowAtConst`. -/
theorem runs5_emitRowAtConst {M : DetTM} {Smax S inH j rem : Nat} {x out : List Bool}
    (col : Nat) (v : NMax) (hvLen : (encodeNMax v).length = 2) (hcol : col <= 10 + stepConst M)
    (hS1 : 1 <= S) (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (f : Fin (histNFASize M S + 1 + 1) -> NMax)
    (hf : forall q : Fin (histNFASize M S + 1 + 1), f q = if q.val = col then v else .negInf)
    (hout : out.length + (encodeNMaxVec (histNFASize M S + 1 + 1) f).length < Smax) :
    Runs5 (emitRowAtConst M col v) Smax (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f)) (rowBudget M S) :=
  runs5_emitOneHot col 0 0 0 0 0 (10 + stepConst M - col) (cfgAlpha M.numStates M.alphaSize + 3) 0 0 0 0 v hvLen
    hS1 (Or.inl rfl) (Or.inl rfl) hin hx hS hj hrem (by omega) (by omega) (by omega) (by omega) f
    (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero]; omega)
    (fun q => by simp only [Nat.zero_mul, Nat.add_zero]; exact hf q) hout

/-- Exact execution and `rowBudget` lemma for `emitRowAtS1`. -/
theorem runs5_emitRowAtS1 {M : DetTM} {Smax S inH j rem : Nat} {x out : List Bool}
    (k : Nat) (v : NMax) (hvLen : (encodeNMax v).length = 2) (hk : k <= 10 + stepConst M)
    (hS1 : 1 <= S) (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (f : Fin (histNFASize M S + 1 + 1) -> NMax)
    (hf : forall q : Fin (histNFASize M S + 1 + 1), f q = if q.val = k + S then v else .negInf)
    (hout : out.length + (encodeNMaxVec (histNFASize M S + 1 + 1) f).length < Smax) :
    Runs5 (emitRowAtS1 M k v) Smax (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f)) (rowBudget M S) :=
  runs5_emitOneHot k 1 0 0 0 0 (10 + stepConst M - k) (cfgAlpha M.numStates M.alphaSize + 2) 0 0 0 0 v hvLen
    hS1 (Or.inl rfl) (Or.inl rfl) hin hx hS hj hrem (by omega) (by omega) (by omega) (by omega) f
    (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
        have hmul : (cfgAlpha M.numStates M.alphaSize + 3) * S =
            S + (cfgAlpha M.numStates M.alphaSize + 2) * S := by rw [Nat.succ_mul]; omega
        omega)
    (fun q => by simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]; exact hf q) hout

/-- Exact execution and `rowBudget` lemma for `emitRowAtS2`. -/
theorem runs5_emitRowAtS2 {M : DetTM} {Smax S inH j rem : Nat} {x out : List Bool}
    (k : Nat) (v : NMax) (hvLen : (encodeNMax v).length = 2) (hk : k <= 10 + stepConst M)
    (hS1 : 1 <= S) (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (f : Fin (histNFASize M S + 1 + 1) -> NMax)
    (hf : forall q : Fin (histNFASize M S + 1 + 1), f q = if q.val = k + 2 * S then v else .negInf)
    (hout : out.length + (encodeNMaxVec (histNFASize M S + 1 + 1) f).length < Smax) :
    Runs5 (emitRowAtS2 M k v) Smax (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f)) (rowBudget M S) :=
  runs5_emitOneHot k 2 0 0 0 0 (10 + stepConst M - k) (cfgAlpha M.numStates M.alphaSize + 1) 0 0 0 0 v hvLen
    hS1 (Or.inl rfl) (Or.inl rfl) hin hx hS hj hrem (by omega) (by omega) (by omega) (by omega) f
    (by rw [histNFASize_eq]; simp only [Nat.zero_mul, Nat.add_zero]
        have hmul : (cfgAlpha M.numStates M.alphaSize + 3) * S =
            2 * S + (cfgAlpha M.numStates M.alphaSize + 1) * S := by
          have : cfgAlpha M.numStates M.alphaSize + 3 = (cfgAlpha M.numStates M.alphaSize + 1) + 2 := by omega
          rw [this, Nat.add_mul]; omega
        omega)
    (fun q => by simp only [Nat.zero_mul, Nat.add_zero]; exact hf q) hout

/-- Emits the two-hot initial row of `badStepNFA` for history letter index `aVal`. -/
def emitStepRow0 (M : DetTM) (aVal : Nat) : List Instr5 :=
  seqList5 [
    emitLinearNegInf 11 2 0 0 0 0,
    emitBits5 (encodeNMax (.fin 1)),
    emitBits5 (repBits (1 + aVal) [false, false]),
    emitBits5 (encodeNMax (.fin 1)),
    emitLinearNegInf (stepConst M - 3 - aVal) (cfgAlpha M.numStates M.alphaSize + 1) 0 0 0 0
  ]

/-- Exact execution and `rowBudget` lemma for `emitStepRow0`. -/
theorem runs5_emitStepRow0 {M : DetTM} {Smax S inH j rem : Nat} {x out : List Bool}
    (aVal : Nat) (haVal : aVal < cfgAlpha M.numStates M.alphaSize + 1)
    (hS1 : 1 <= S) (hin : inH < Smax) (hx : x.length <= Smax) (hS : S < Smax) (hj : j <= S) (hrem : rem <= S)
    (f : Fin (histNFASize M S + 1 + 1) -> NMax)
    (hf : forall q : Fin (histNFASize M S + 1 + 1),
      f q = if q.val = 11 + 2 * S \/ q.val = 13 + aVal + 2 * S then .fin 1 else .negInf)
    (hout : out.length + (encodeNMaxVec (histNFASize M S + 1 + 1) f).length < Smax) :
    Runs5 (emitStepRow0 M aVal) Smax (mkSt5 x inH S j rem out)
      (mkSt5 x inH S j rem (out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f)) (rowBudget M S) := by
  have hC := stepConst_ge M
  have hqB := histNFASize_eq M S
  have hmul : (cfgAlpha M.numStates M.alphaSize + 3) * S =
      2 * S + (cfgAlpha M.numStates M.alphaSize + 1) * S := by
    have : cfgAlpha M.numStates M.alphaSize + 3 = (cfgAlpha M.numStates M.alphaSize + 1) + 2 := by omega
    rw [this, Nat.add_mul]; omega
  let N0 := 11 + 2 * S
  let N2 := (stepConst M - 3 - aVal) + (cfgAlpha M.numStates M.alphaSize + 1) * S
  have hvec : encodeNMaxVec (histNFASize M S + 1 + 1) f =
      repBits N0 [false, false] ++ encodeNMax (.fin 1) ++ repBits (1 + aVal) [false, false] ++
      encodeNMax (.fin 1) ++ repBits N2 [false, false] := by
    have h := encodeNMaxVec_twoHot (histNFASize M S + 1 + 1) (11 + 2 * S) (13 + aVal + 2 * S)
      (by omega) (by omega) (.fin 1) f hf
    have hsub1 : 13 + aVal + 2 * S - (11 + 2 * S) - 1 = 1 + aVal := by omega
    have hsub2 : histNFASize M S + 1 + 1 - 1 - (13 + aVal + 2 * S) = N2 := by dsimp only [N2]; omega
    rw [hsub1, hsub2] at h; exact h
  have h2p : ([false, false] : List Bool).length = 2 := rfl
  have hf1 : (encodeNMax (.fin 1)).length = 2 := rfl
  have hlen : (encodeNMaxVec (histNFASize M S + 1 + 1) f).length = 2 * N0 + 2 + 2 * (1 + aVal) + 2 + 2 * N2 := by
    rw [hvec]; simp only [List.length_append, repBits_len, h2p, hf1]; omega
  let o1 := out ++ repBits N0 [false, false]
  let o2 := o1 ++ encodeNMax (.fin 1)
  let o3 := o2 ++ repBits (1 + aVal) [false, false]
  let o4 := o3 ++ encodeNMax (.fin 1)
  have hsp : forall bs : List Bool, bs.length < Smax -> (mkSt5 x inH S j rem bs).InSpace Smax :=
    fun bs hb => mkSt5_inSpace hin hx (by omega) (by omega) (by omega) hb
  have h1 := runs5_emitLinearNegInf (Smax := Smax) (x := x) (out := out) (inH := inH) (S := S) (j := j) (rem := rem)
    11 2 0 0 0 0 hS1 (Or.inl rfl) hin hx hS hj hrem (by simp only [Nat.zero_mul, Nat.add_zero]; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at h1
  have h2 := runs5_emitBits5_gen (Smax := Smax) (encodeNMax (.fin 1)) (mkSt5 x inH S j rem o1) o1
    (hsp o1 (by dsimp only [o1]; rw [List.length_append, repBits_len, h2p]; omega)) rfl rfl
    (by dsimp only [o1]; rw [List.length_append, repBits_len, h2p, hf1]; omega)
  rw [setTapeHead5_mkSt5_4] at h2
  have h3 := runs5_emitBits5_gen (Smax := Smax) (repBits (1 + aVal) [false, false]) (mkSt5 x inH S j rem o2) o2
    (hsp o2 (by dsimp only [o2, o1]; simp only [List.length_append, repBits_len, h2p, hf1]; omega)) rfl rfl
    (by dsimp only [o2, o1]; simp only [List.length_append, repBits_len, h2p, hf1]; omega)
  rw [setTapeHead5_mkSt5_4] at h3
  have h4 := runs5_emitBits5_gen (Smax := Smax) (encodeNMax (.fin 1)) (mkSt5 x inH S j rem o3) o3
    (hsp o3 (by dsimp only [o3, o2, o1]; simp only [List.length_append, repBits_len, h2p, hf1]; omega)) rfl rfl
    (by dsimp only [o3, o2, o1]; simp only [List.length_append, repBits_len, h2p, hf1]; omega)
  rw [setTapeHead5_mkSt5_4] at h4
  have h5 := runs5_emitLinearNegInf (Smax := Smax) (x := x) (out := o4) (inH := inH) (S := S) (j := j) (rem := rem)
    (stepConst M - 3 - aVal) (cfgAlpha M.numStates M.alphaSize + 1) 0 0 0 0 hS1 (Or.inl rfl) hin hx hS hj hrem
    (by simp only [Nat.zero_mul, Nat.add_zero]; dsimp only [o4, o3, o2, o1]
        simp only [List.length_append, repBits_len, h2p, hf1]; dsimp only [N2] at hlen; omega)
  simp only [Nat.zero_mul, Nat.add_zero] at h5
  have hcat : o4 ++ repBits N2 [false, false] = out ++ encodeNMaxVec (histNFASize M S + 1 + 1) f := by
    dsimp only [o4, o3, o2, o1]; rw [hvec]; simp only [List.append_assoc]
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4 (runs5_seq h5
    (runs5_nil (hsp _ (by rw [hcat, List.length_append]; exact hout)))))))
  rw [hcat, hf1, repBits_len, h2p] at hAll
  refine runs5_mono ?_ hAll
  dsimp only [rowBudget]
  have hms : S * (2 * 2 + 20) + S * (2 * (cfgAlpha M.numStates M.alphaSize + 1) + 20) <=
      S * (8 * (cfgAlpha M.numStates M.alphaSize + 4) + 50) := by
    rw [<- Nat.mul_add]; exact Nat.mul_le_mul_left S (by omega)
  omega

/-- Emits the pair header, `hardAutA M` encoding, and `hardAutB` init and final vectors. -/
def emitHeaderAutAInitFinal (M : DetTM) : List Instr5 :=
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  let b0 := encodeNMax (.fin 0)
  let bN := encodeNMax .negInf
  seqList5 [
    emitBits5 (encodeUnary (A + 2) ++ encodeUnary 1 ++ repBits (11 + C) [true]),
    forUnary5 tS5 (emitBits5 (repBits (A + 3) [true])),
    emitBit5 false,
    emitBits5 (encodeNMaxVec 1 (hardAutA M).init ++ encodeNMaxVec 1 (hardAutA M).final ++
      encodeNMaxTrans (A + 2) 1 (hardAutA M).trans),
    -- hardAutB.init: [0, -inf, 0] ++ (-inf)^(3+S) ++ [0] ++ (-inf)^(2+S) ++ [0, -inf, 0] ++ (-inf)^((C-1) + S*(A+1))
    emitBits5 (b0 ++ bN ++ b0),
    emitLinearNegInf 3 1 0 0 0 0,
    emitBits5 b0,
    emitLinearNegInf 2 1 0 0 0 0,
    emitBits5 (b0 ++ bN ++ b0),
    emitLinearNegInf (C - 1) (A + 1) 0 0 0 0,
    -- hardAutB.final: [0, 0, 0, -inf, 0, 0] ++ 0^S ++ [-inf, -inf, 0] ++ (-inf)^S
    --   ++ [0, -inf, -inf, 0] ++ (-inf)^((C-2) + S*(A+1))
    emitBits5 (b0 ++ b0 ++ b0 ++ bN ++ b0 ++ b0),
    forUnary5 tS5 (emitBits5 b0),
    emitBits5 (bN ++ bN ++ b0),
    emitLinearNegInf 0 1 0 0 0 0,
    emitBits5 (b0 ++ bN ++ bN ++ b0),
    emitLinearNegInf (C - 2) (A + 1) 0 0 0 0
  ]

/-- Emits rows `2 .. histNFASize M S + 1` of `hardAutB`'s delimiter-letter transition matrix. -/
def emitDelimRows (M : DetTM) : List Instr5 :=
  let Ap1 := cfgAlpha M.numStates M.alphaSize + 1
  let C := stepConst M
  let r1 := emitRowAtConst M 1 (.fin 1)
  let rN := emitRowNegInf M
  seqList5 [
    r1, rN, r1, r1, loopOverS5 false r1,
    rN, rN, r1, loopOverS5 false rN,
    r1, rN,
    rN, r1, seqRep5 (C - 2) rN, loopOverS5 false (seqRep5 Ap1 rN)
  ]

/-- Emits one tape-cell row of `badInitNFA` conditioned on input symbol `symVal` and position flag `isZ`. -/
def emitInitBranch (M : DetTM) (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1))
    (isZ : Bool) (symVal : Nat) (hSym : symVal < 3) : List Instr5 :=
  let xFin : Fin M.alphaSize := Fin.mk symVal (by have := M.hAlpha; omega)
  let expSym : CfgSym M.numStates M.alphaSize := if isZ then .head M.start xFin else .cell xFin
  if a' = histSymOfCfg expSym then
    ifSymEq5 tTmp5 0 (emitRowAtS1 M 7 (.fin 1))
      (emitOneHot 10 1 0 1 0 0 (.fin 1) (1 + stepConst M) (cfgAlpha M.numStates M.alphaSize + 1) 0 0 0 1)
  else emitRowAtS1 M 8 (.fin 1)

/-- Emits the `badShapeNFA` rows of `hardAutB` for history letter `a'`. -/
def emitBadShapeRows (M : DetTM) (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    List Instr5 :=
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  seqList5 [
    if a' = histHash M then emitRowAtConst M 6 (.fin 1) else emitRowAtConst M 4 (.fin 1),
    if a' = histHash M then emitRowAtConst M 4 (.fin 1) else emitRowAtConst M 7 (.fin 1),
    emitRowAtConst M 4 (.fin 1),
    if a' = histHash M then emitRowAtConst M 3 (.fin 1) else emitRowAtConst M 4 (.fin 1),
    if a' = histHash M then loopOverS5 false (emitRowAtConst M 4 (.fin 1))
    else loopOverS5 false (ifSymEq5 tTmp5 0 (emitRowAtConst M 5 (.fin 1))
      (emitOneHot 7 0 0 1 0 0 (.fin 1) (4 + C) (A + 2) 0 0 0 1))
  ]

/-- Emits the `badInitNFA` rows of `hardAutB` for history letter `a'`. -/
def emitBadInitRows (M : DetTM) (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    List Instr5 :=
  seqList5 [
    if a' = histHash M then emitRowAtS1 M 9 (.fin 1) else emitRowAtS1 M 8 (.fin 1),
    emitRowAtS1 M 7 (.fin 1),
    emitRowAtS1 M 8 (.fin 1),
    loopOverS5 true (ifSymEq5 tCtr5 0
      (ifSymEq5 tIn5 0 (emitInitBranch M a' true 0 (by omega))
        (ifSymEq5 tIn5 1 (emitInitBranch M a' true 1 (by omega))
          (emitInitBranch M a' true 2 (by omega))))
      (ifSymEq5 tIn5 0 (emitInitBranch M a' false 0 (by omega))
        (ifSymEq5 tIn5 1 (emitInitBranch M a' false 1 (by omega))
          (emitInitBranch M a' false 2 (by omega)))))
  ]

/-- Emits the `noAccNFA` rows of `hardAutB` for history letter `a'`. -/
def emitNoAccRows (M : DetTM) (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    List Instr5 :=
  seqList5 [
    if isAcceptHistLetter M a' then emitRowAtS2 M 10 (.fin 1) else emitRowAtS2 M 9 (.fin 1),
    emitRowAtS2 M 10 (.fin 1)
  ]

/-- Emits the `badStepNFA` rows of `hardAutB` for history letter `a'`. -/
def emitBadStepRows (M : DetTM) (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    List Instr5 :=
  let A := cfgAlpha M.numStates M.alphaSize
  let Ap1 := A + 1
  let C := stepConst M
  let hApos : 0 < M.alphaSize := by have := M.hAlpha; omega
  let hCfgPos : 0 < A := Nat.mul_pos (Nat.succ_pos _) hApos
  let rN := emitRowNegInf M
  seqList5 [
    emitStepRow0 M a'.val,
    emitRowAtS2 M 12 (.fin 1),
    seqFin5 Ap1 (fun idxL =>
      if a'.val < A then emitRowAtS2 M (11 + (2 + Ap1 + idxL.val * A + a'.val)) (.fin 1) else rN),
    seqFin5 (Ap1 * A) (fun off =>
      let lVal := off.val / A
      let cVal := off.val % A
      let lOpt := if h : lVal < A then some (CfgSym.ofFin hApos (Fin.mk lVal h)) else none
      let cSym := CfgSym.ofFin hApos (Fin.mk cVal (Nat.mod_lt _ hCfgPos))
      let expIdx := (optCfgIdx M (localNextCell M lOpt cSym (optCfgOfHist M a'))).val
      emitOneHot (11 + C + expIdx) 2 Ap1 0 0 0 (.fin 1) (A - expIdx) 0 0 0 0 0),
    loopOverS5 false (ifSymEq5 tCtr5 0
      (seqFin5 Ap1 (fun e => if e.val = a'.val then rN else emitRowAtS2 M 12 (.fin 1)))
      (seqFin5 Ap1 (fun e =>
        emitOneHot (11 + C + e.val) 2 0 0 Ap1 0 (.fin 1) (2 * A + 1 - e.val) 0 0 0 0 Ap1)))
  ]

/-- Emits all NFA-component rows of `hardAutB` for history letter `a'`. -/
def emitHistLetterRows (M : DetTM) (a' : Fin (cfgAlpha M.numStates M.alphaSize + 1)) :
    List Instr5 :=
  seqList5 [
    emitBadShapeRows M a',
    emitBadInitRows M a',
    emitNoAccRows M a',
    emitBadStepRows M a'
  ]

/-- Emits the full transition matrix of `hardAutB` for letter `a`. -/
def emitTransMatM (M : DetTM) (a : Fin (cfgAlpha M.numStates M.alphaSize + 2)) : List Instr5 :=
  seqList5 [
    emitRowAtConst M 0 (.fin 0),
    emitRowAtConst M 1 (.fin 1),
    if ha : a.val < cfgAlpha M.numStates M.alphaSize + 1 then emitHistLetterRows M (Fin.mk a.val ha)
    else emitDelimRows M
  ]

/-- Complete 5-tape transducer program emitting `encodeMaxPlusPair (hardAutA M) (hardAutB M c d x)`. -/
def emitHardPairBitsProg (M : DetTM) (c d : Nat) : List Instr5 :=
  seqList5 [
    computeHardSpace5 c d,
    emitHeaderAutAInitFinal M,
    seqFin5 (cfgAlpha M.numStates M.alphaSize + 2) (emitTransMatM M),
    rewind5 tOut5
  ] ++ [.done]

/-- Exact execution and step-budget lemma for `seqRep5 k P` appending `repBits k pat`. -/
theorem runs5_seqRep5_emit {Smax B : Nat} {x : List Bool} {inH S j rem : Nat}
    (hx : x.length <= Smax) (hin : inH < Smax) (hS : S <= Smax) (hj : j <= Smax) (hr : rem <= Smax)
    (P : List Instr5) (pat : List Bool)
    (hP : forall acc : List Bool, acc.length + pat.length < Smax ->
      Runs5 P Smax (mkSt5 x inH S j rem acc) (mkSt5 x inH S j rem (acc ++ pat)) B) :
    forall (k : Nat) (out : List Bool), out.length + k * pat.length < Smax ->
    Runs5 (seqRep5 k P) Smax (mkSt5 x inH S j rem out) (mkSt5 x inH S j rem (out ++ repBits k pat)) (k * B) := by
  intro k; induction k with
  | zero =>
    intro out hout; dsimp only [seqRep5, repBits]; rw [List.append_nil, Nat.zero_mul]
    exact runs5_nil (mkSt5_inSpace hin hx hS hj hr (by omega))
  | succ k ih =>
    intro out hout; dsimp only [seqRep5, repBits]
    rw [Nat.succ_mul] at hout
    have h1 := hP out (by omega)
    have h2 := ih (out ++ pat) (by rw [List.length_append]; omega)
    have hseq := runs5_seq h1 h2
    rw [List.append_assoc] at hseq
    exact runs5_mono (by rw [Nat.succ_mul]; omega) hseq

/-- Closed-form evaluation of `(invalidHistNFA M S hS x).init r`. -/
theorem invalidHistNFA_init_eval (M : DetTM) {S : Nat} (hS : 2 <= S) (x : List Bool)
    (r : Fin (histNFASize M S)) :
    (invalidHistNFA M S hS x).init r =
      (decide (r.val = 0) || decide (r.val = 4 + S) ||
       decide (r.val = 7 + 2 * S) || decide (r.val = 9 + 2 * S)) := by
  dsimp only [invalidHistNFA, NFA.union, badShapeNFA, badInitNFA, noAccNFA, badStepNFA, NFA.ofDFA]
  by_cases h1 : r.val < (4 + S) + (3 + S)
  . rw [dite_left h1]
    by_cases h2 : r.val < 4 + S
    . rw [dite_left h2]
      have hne1 : Not (r.val = 4 + S) := by omega
      have hne2 : Not (r.val = 7 + 2 * S) := by omega
      have hne3 : Not (r.val = 9 + 2 * S) := by omega
      rw [decide_eq_false hne1, decide_eq_false hne2, decide_eq_false hne3]
      simp only [Bool.or_false]; by_cases h0 : r.val = 0
      . rw [decide_eq_true h0]; apply decide_eq_true; exact Fin.ext h0
      . rw [decide_eq_false h0]; apply decide_eq_false; intro h; exact h0 (congrArg Fin.val h)
    . rw [dite_right h2]
      have hne0 : Not (r.val = 0) := by omega
      have hne2 : Not (r.val = 7 + 2 * S) := by omega
      have hne3 : Not (r.val = 9 + 2 * S) := by omega
      rw [decide_eq_false hne0, decide_eq_false hne2, decide_eq_false hne3]
      simp only [Bool.false_or, Bool.or_false]; by_cases h0 : r.val = 4 + S
      . rw [decide_eq_true h0]; apply decide_eq_true; apply Fin.ext; dsimp only []; omega
      . rw [decide_eq_false h0]; apply decide_eq_false
        intro h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
  . rw [dite_right h1]
    have hne0 : Not (r.val = 0) := by omega
    have hne1 : Not (r.val = 4 + S) := by omega
    rw [decide_eq_false hne0, decide_eq_false hne1]; simp only [Bool.false_or]
    by_cases h2 : r.val - ((4 + S) + (3 + S)) < 2
    . rw [dite_left h2]
      have hne3 : Not (r.val = 9 + 2 * S) := by omega
      rw [decide_eq_false hne3, Bool.or_false]; by_cases h0 : r.val = 7 + 2 * S
      . rw [decide_eq_true h0]; apply decide_eq_true; apply Fin.ext; dsimp only []; omega
      . rw [decide_eq_false h0]; apply decide_eq_false
        intro h; have hv := congrArg Fin.val h; dsimp only [] at hv; omega
    . rw [dite_right h2]
      have hne2 : Not (r.val = 7 + 2 * S) := by omega
      rw [decide_eq_false hne2, Bool.false_or]; by_cases h0 : r.val = 9 + 2 * S
      . rw [decide_eq_true h0]; apply decide_eq_true; omega
      . rw [decide_eq_false h0]; apply decide_eq_false; omega

/-- Closed-form evaluation of `(invalidHistNFA M S hS x).final r`. -/
theorem invalidHistNFA_final_eval (M : DetTM) {S : Nat} (hS : 2 <= S) (x : List Bool)
    (r : Fin (histNFASize M S)) :
    (invalidHistNFA M S hS x).final r =
      if r.val < 4 + S then decide (Not (r.val = 1))
      else if r.val < 7 + 2 * S then decide (r.val = 6 + S)
      else if r.val < 9 + 2 * S then decide (r.val = 7 + 2 * S)
      else decide (r.val = 10 + 2 * S) := by
  dsimp only [invalidHistNFA, NFA.union, badShapeNFA, badInitNFA, noAccNFA, badStepNFA, NFA.ofDFA]
  by_cases h1 : r.val < (4 + S) + (3 + S)
  . rw [dite_left h1]
    by_cases h2 : r.val < 4 + S
    . rw [dite_left h2, ite_eq_left h2]
    . rw [dite_right h2, ite_eq_right h2, ite_eq_left (by omega)]
      by_cases h6 : r.val = 6 + S
      . rw [decide_eq_true h6]; apply decide_eq_true; omega
      . rw [decide_eq_false h6]; apply decide_eq_false; omega
  . rw [dite_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h2 : r.val - ((4 + S) + (3 + S)) < 2
    . rw [dite_left h2, ite_eq_left (by omega)]
      by_cases h7 : r.val = 7 + 2 * S
      . rw [decide_eq_true h7]; apply decide_eq_true; omega
      . rw [decide_eq_false h7]; apply decide_eq_false; omega
    . rw [dite_right h2, ite_eq_right (by omega)]
      by_cases h10 : r.val = 10 + 2 * S
      . rw [decide_eq_true h10]; apply decide_eq_true; omega
      . rw [decide_eq_false h10]; apply decide_eq_false; omega

/-- Closed-form bitstring formula for `encodeNMaxVec _ (hardAutB).init`. -/
theorem encodeNMaxVec_hardAutB_init (M : DetTM) {S : Nat} (hS2 : 2 <= S) (x : List Bool) :
    let A := cfgAlpha M.numStates M.alphaSize
    let C := stepConst M
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let b0 := encodeNMax (.fin 0)
    let bN := encodeNMax .negInf
    encodeNMaxVec (histNFASize M S + 1 + 1) B.init =
      (b0 ++ bN ++ b0) ++ repBits (3 + S) bN ++ b0 ++ repBits (2 + S) bN ++
      (b0 ++ bN ++ b0) ++ repBits ((C - 1) + (A + 1) * S) bN := by
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
  let b0 := encodeNMax (.fin 0)
  let bN := encodeNMax .negInf
  have hC := stepConst_ge M
  have hEnt := hardAutB_entries M hS2 x
  have hqB := histNFASize_eq M S
  have hmulA : (A + 3) * S = 2 * S + (A + 1) * S := by
    have : A + 3 = (A + 1) + 2 := by omega
    rw [this, Nat.add_mul]; omega
  have hsum : histNFASize M S + 1 + 1 =
      3 + ((3 + S) + (1 + ((2 + S) + (3 + ((C - 1) + (A + 1) * S))))) := by
    rw [hqB]; dsimp only [A, C] at hmulA |-; omega
  have hInitAt : forall (k : Nat) (hk : k < histNFASize M S + 1 + 1),
      B.init (Fin.mk k hk) =
        if k = 0 \/ k = 2 \/ k = 6 + S \/ k = 9 + 2 * S \/ k = 11 + 2 * S then .fin 0
        else .negInf := fun k hk => by
    rw [hEnt.1]; dsimp only [Fin.val_mk]
    by_cases h0 : k = 0
    . rw [dite_left h0, ite_eq_left (Or.inl h0)]
    . rw [dite_right h0]
      by_cases h1 : k = 1
      . rw [dite_left h1, ite_eq_right (by omega)]
      . rw [dite_right h1, invalidHistNFA_init_eval]; dsimp only [Fin.val_mk]
        by_cases hhit : k = 2 \/ k = 6 + S \/ k = 9 + 2 * S \/ k = 11 + 2 * S
        . have ht : (decide (k - 2 = 0) || decide (k - 2 = 4 + S) ||
              decide (k - 2 = 7 + 2 * S) || decide (k - 2 = 9 + 2 * S)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          rw [ht, ite_eq_left rfl, ite_eq_left (Or.inr hhit)]
        . have hf : (decide (k - 2 = 0) || decide (k - 2 = 4 + S) ||
              decide (k - 2 = 7 + 2 * S) || decide (k - 2 = 9 + 2 * S)) = false := by
            rw [decide_eq_false (by omega), decide_eq_false (by omega),
                decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
          rw [hf, ite_eq_right (by decide), ite_eq_right (by omega)]
  dsimp only [encodeNMaxVec]
  rw [encodeFinList_congr hsum (fun i => encodeNMax (B.init i))
      (fun i => encodeNMax (B.init (Fin.mk i.val (by omega)))) (fun _ _ => rfl)]
  rw [encodeFinList_add 3 ((3 + S) + (1 + ((2 + S) + (3 + ((C - 1) + (A + 1) * S))))),
      encodeFinList_add (3 + S) (1 + ((2 + S) + (3 + ((C - 1) + (A + 1) * S)))),
      encodeFinList_add 1 ((2 + S) + (3 + ((C - 1) + (A + 1) * S))),
      encodeFinList_add (2 + S) (3 + ((C - 1) + (A + 1) * S)),
      encodeFinList_add 3 ((C - 1) + (A + 1) * S)]
  have hP1 : encodeFinList 3 (fun i => encodeNMax (B.init (Fin.mk i.val (by omega)))) =
      b0 ++ bN ++ b0 := by
    dsimp only [encodeFinList]; rw [List.append_nil]
    simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
    rw [hInitAt 0 (by omega), hInitAt 1 (by omega), hInitAt 2 (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hP2 : encodeFinList (3 + S)
      (fun j => encodeNMax (B.init (Fin.mk (3 + j.val) (by omega)))) = repBits (3 + S) bN :=
    encodeNMaxVec_const (3 + S) .negInf _ (fun j => by
      rw [hInitAt (3 + j.val) (by omega)]; have := j.isLt; rw [ite_eq_right (by omega)])
  have hP3 : encodeFinList 1 (fun j =>
      encodeNMax (B.init (Fin.mk (3 + ((3 + S) + j.val)) (by omega)))) = b0 := by
    dsimp only [encodeFinList]; rw [List.append_nil, hInitAt _ (by omega)]
    simp only [Fin.val_zero]; rw [ite_eq_left (by omega)]
  have hP4 : encodeFinList (2 + S) (fun j =>
      encodeNMax (B.init (Fin.mk (3 + ((3 + S) + (1 + j.val))) (by omega)))) =
      repBits (2 + S) bN :=
    encodeNMaxVec_const (2 + S) .negInf _ (fun j => by
      rw [hInitAt _ (by omega)]; have := j.isLt; rw [ite_eq_right (by omega)])
  have hP5 : encodeFinList 3 (fun j =>
      encodeNMax (B.init (Fin.mk (3 + ((3 + S) + (1 + ((2 + S) + j.val)))) (by omega)))) =
      b0 ++ bN ++ b0 := by
    dsimp only [encodeFinList]; rw [List.append_nil]
    simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
    rw [hInitAt _ (by omega), hInitAt _ (by omega), hInitAt _ (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hP6 : encodeFinList ((C - 1) + (A + 1) * S) (fun j =>
      encodeNMax (B.init (Fin.mk (3 + ((3 + S) + (1 + ((2 + S) + (3 + j.val))))) (by omega)))) =
      repBits ((C - 1) + (A + 1) * S) bN :=
    encodeNMaxVec_const _ .negInf _ (fun j => by
      rw [hInitAt _ (by omega)]; rw [ite_eq_right (by omega)])
  rw [hP1, hP2, hP3, hP4, hP5, hP6]; dsimp only [b0, bN, A, C]; simp only [List.append_assoc]

/-- Closed-form bitstring formula for `encodeNMaxVec _ (hardAutB).final`. -/
theorem encodeNMaxVec_hardAutB_final (M : DetTM) {S : Nat} (hS2 : 2 <= S) (x : List Bool)
    (_hFinTag : True := trivial) :
    let A := cfgAlpha M.numStates M.alphaSize
    let C := stepConst M
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let b0 := encodeNMax (.fin 0)
    let bN := encodeNMax .negInf
    encodeNMaxVec (histNFASize M S + 1 + 1) B.final =
      (b0 ++ b0 ++ b0 ++ bN ++ b0 ++ b0) ++ repBits S b0 ++ (bN ++ bN ++ b0) ++ repBits S bN ++
      (b0 ++ bN ++ bN ++ b0) ++ repBits ((C - 2) + (A + 1) * S) bN := by
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
  let b0 := encodeNMax (.fin 0)
  let bN := encodeNMax .negInf
  have hC := stepConst_ge M
  have hEnt := hardAutB_entries M hS2 x
  have hqB := histNFASize_eq M S
  have hmulA : (A + 3) * S = 2 * S + (A + 1) * S := by
    have : A + 3 = (A + 1) + 2 := by omega
    rw [this, Nat.add_mul]; omega
  have hsum : histNFASize M S + 1 + 1 =
      6 + (S + (3 + (S + (4 + ((C - 2) + (A + 1) * S))))) := by
    rw [hqB]; dsimp only [A, C] at hmulA |-; omega
  have hFinalAt : forall (k : Nat) (hk : k < histNFASize M S + 1 + 1),
      B.final (Fin.mk k hk) =
        if (k < 6 + S /\ Not (k = 3)) \/ k = 8 + S \/ k = 9 + 2 * S \/ k = 12 + 2 * S then .fin 0
        else .negInf := fun k hk => by
    rw [hEnt.2.1]; dsimp only [Fin.val_mk]
    by_cases h0 : k = 0
    . rw [dite_left h0, ite_eq_left (by omega)]
    . rw [dite_right h0]
      by_cases h1 : k = 1
      . rw [dite_left h1, ite_eq_left (by omega)]
      . rw [dite_right h1, invalidHistNFA_final_eval]; dsimp only [Fin.val_mk]
        by_cases hc1 : k - 2 < 4 + S
        . rw [ite_eq_left hc1]
          by_cases h3 : k = 3
          . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right (by omega)]
          . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
        . rw [ite_eq_right hc1]
          by_cases hc2 : k - 2 < 7 + 2 * S
          . rw [ite_eq_left hc2]
            by_cases h8 : k = 8 + S
            . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
            . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right (by omega)]
          . rw [ite_eq_right hc2]
            by_cases hc3 : k - 2 < 9 + 2 * S
            . rw [ite_eq_left hc3]
              by_cases h9 : k = 9 + 2 * S
              . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
              . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right (by omega)]
            . rw [ite_eq_right hc3]
              by_cases h12 : k = 12 + 2 * S
              . rw [decide_eq_true (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
              . rw [decide_eq_false (by omega), ite_eq_right (by decide), ite_eq_right (by omega)]
  dsimp only [encodeNMaxVec]
  rw [encodeFinList_congr hsum (fun i => encodeNMax (B.final i))
      (fun i => encodeNMax (B.final (Fin.mk i.val (by omega)))) (fun _ _ => rfl)]
  rw [encodeFinList_add 6 (S + (3 + (S + (4 + ((C - 2) + (A + 1) * S))))),
      encodeFinList_add S (3 + (S + (4 + ((C - 2) + (A + 1) * S)))),
      encodeFinList_add 3 (S + (4 + ((C - 2) + (A + 1) * S))),
      encodeFinList_add S (4 + ((C - 2) + (A + 1) * S)),
      encodeFinList_add 4 ((C - 2) + (A + 1) * S)]
  have hF1 : encodeFinList 6 (fun i => encodeNMax (B.final (Fin.mk i.val (by omega)))) =
      b0 ++ b0 ++ b0 ++ bN ++ b0 ++ b0 := by
    dsimp only [encodeFinList]; rw [List.append_nil]
    simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
    rw [hFinalAt 0 (by omega), hFinalAt 1 (by omega), hFinalAt 2 (by omega),
        hFinalAt 3 (by omega), hFinalAt 4 (by omega), hFinalAt 5 (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  have hF2 : encodeFinList S (fun j => encodeNMax (B.final (Fin.mk (6 + j.val) (by omega)))) =
      repBits S b0 :=
    encodeNMaxVec_const S (.fin 0) _ (fun j => by
      rw [hFinalAt _ (by omega)]; have := j.isLt; rw [ite_eq_left (by omega)])
  have hF3 : encodeFinList 3 (fun j =>
      encodeNMax (B.final (Fin.mk (6 + (S + j.val)) (by omega)))) = bN ++ bN ++ b0 := by
    dsimp only [encodeFinList]; rw [List.append_nil]
    simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
    rw [hFinalAt _ (by omega), hFinalAt _ (by omega), hFinalAt _ (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hF4 : encodeFinList S (fun j =>
      encodeNMax (B.final (Fin.mk (6 + (S + (3 + j.val))) (by omega)))) = repBits S bN :=
    encodeNMaxVec_const S .negInf _ (fun j => by
      rw [hFinalAt _ (by omega)]; have := j.isLt; rw [ite_eq_right (by omega)])
  have hF5 : encodeFinList 4 (fun j =>
      encodeNMax (B.final (Fin.mk (6 + (S + (3 + (S + j.val)))) (by omega)))) =
      b0 ++ bN ++ bN ++ b0 := by
    dsimp only [encodeFinList]; rw [List.append_nil]
    simp only [Fin.val_zero, Fin.val_succ, List.append_assoc]
    rw [hFinalAt _ (by omega), hFinalAt _ (by omega),
        hFinalAt _ (by omega), hFinalAt _ (by omega),
        ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left (by omega)]
  have hF6 : encodeFinList ((C - 2) + (A + 1) * S) (fun j =>
      encodeNMax (B.final (Fin.mk (6 + (S + (3 + (S + (4 + j.val))))) (by omega)))) =
      repBits ((C - 2) + (A + 1) * S) bN :=
    encodeNMaxVec_const _ .negInf _ (fun j => by
      rw [hFinalAt _ (by omega)]; rw [ite_eq_right (by omega)])
  rw [hF1, hF2, hF3, hF4, hF5, hF6]; dsimp only [b0, bN, A, C]; simp only [List.append_assoc]

/-- Exact execution and step-budget lemma for `emitHeaderAutAInitFinal M`. -/
theorem runs5_emitHeaderAutAInitFinal {M : DetTM} {Smax S : Nat} {x : List Bool}
    (hS2 : 2 <= S) (hSlt : S < Smax) (hx : x.length <= Smax)
    (hOut : let A := cfgAlpha M.numStates M.alphaSize
      let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
      let pfx := encodeUnary (A + 2) ++ encodeUnary 1 ++ encodeUnary (histNFASize M S + 1 + 1) ++
        encodeNMaxVec 1 (hardAutA M).init ++ encodeNMaxVec 1 (hardAutA M).final ++
        encodeNMaxTrans (A + 2) 1 (hardAutA M).trans ++
        encodeNMaxVec (histNFASize M S + 1 + 1) B.init ++
        encodeNMaxVec (histNFASize M S + 1 + 1) B.final
      pfx.length < Smax) :
    let A := cfgAlpha M.numStates M.alphaSize
    let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
    let pfx := encodeUnary (A + 2) ++ encodeUnary 1 ++ encodeUnary (histNFASize M S + 1 + 1) ++
      encodeNMaxVec 1 (hardAutA M).init ++ encodeNMaxVec 1 (hardAutA M).final ++
      encodeNMaxTrans (A + 2) 1 (hardAutA M).trans ++
      encodeNMaxVec (histNFASize M S + 1 + 1) B.init ++
      encodeNMaxVec (histNFASize M S + 1 + 1) B.final
    Runs5 (emitHeaderAutAInitFinal M) Smax (mkSt5 x 0 S 0 0 []) (mkSt5 x 0 S 0 0 pfx)
      (10 * (11 + stepConst M + A + 2) + S * (8 * (A + 4) + 120) + 120) := by
  dsimp only [] at hOut |-
  let A := cfgAlpha M.numStates M.alphaSize
  let C := stepConst M
  let B := NFA.countOrZeroAut (invalidHistNFA M S hS2 x).univToCof
  let b0 := encodeNMax (.fin 0)
  let bN := encodeNMax .negInf
  have hC := stepConst_ge M
  have hqB := histNFASize_eq M S
  have hUeq : encodeUnary (histNFASize M S + 1 + 1) =
      repBits (11 + C) [true] ++ repBits S (repBits (A + 3) [true]) ++ [false] := by
    rw [hqB, encodeUnary_eq_repBits, repBits_add, Nat.mul_comm (A + 3) S, repBits_mul]
  let p1 := encodeUnary (A + 2) ++ encodeUnary 1 ++ repBits (11 + C) [true]
  let p2 := repBits S (repBits (A + 3) [true])
  let p3 := [false]
  let p4 := encodeNMaxVec 1 (hardAutA M).init ++ encodeNMaxVec 1 (hardAutA M).final ++
    encodeNMaxTrans (A + 2) 1 (hardAutA M).trans
  let p5 := b0 ++ bN ++ b0
  let p6 := repBits (3 + S) bN
  let p7 := b0
  let p8 := repBits (2 + S) bN
  let p9 := b0 ++ bN ++ b0
  let p10 := repBits ((C - 1) + (A + 1) * S) bN
  let p11 := b0 ++ b0 ++ b0 ++ bN ++ b0 ++ b0
  let p12 := repBits S b0
  let p13 := bN ++ bN ++ b0
  let p14 := repBits S bN
  let p15 := b0 ++ bN ++ bN ++ b0
  let p16 := repBits ((C - 2) + (A + 1) * S) bN
  have hPfxEq : encodeUnary (A + 2) ++ encodeUnary 1 ++ encodeUnary (histNFASize M S + 1 + 1) ++
      encodeNMaxVec 1 (hardAutA M).init ++ encodeNMaxVec 1 (hardAutA M).final ++
      encodeNMaxTrans (A + 2) 1 (hardAutA M).trans ++
      encodeNMaxVec (histNFASize M S + 1 + 1) B.init ++
      encodeNMaxVec (histNFASize M S + 1 + 1) B.final =
      p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++
      p9 ++ p10 ++ p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16 := by
    rw [hUeq, encodeNMaxVec_hardAutB_init M hS2 x, encodeNMaxVec_hardAutB_final M hS2 x]
    dsimp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, b0, bN, A, C]
    simp only [List.append_assoc]
  rw [hPfxEq] at hOut |-
  have hPfxLen : forall (a b : List Bool), (a ++ b).length < Smax -> a.length < Smax :=
    fun a b h => by rw [List.length_append] at h; omega
  have hL16 : (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 ++ p9 ++ p10 ++
      p11 ++ p12 ++ p13 ++ p14 ++ p15 ++ p16).length < Smax := hOut
  have hL15 := hPfxLen _ p16 hL16
  have hL14 := hPfxLen _ p15 hL15
  have hL13 := hPfxLen _ p14 hL14
  have hL12 := hPfxLen _ p13 hL13
  have hL11 := hPfxLen _ p12 hL12
  have hL10 := hPfxLen _ p11 hL11
  have hL9 := hPfxLen _ p10 hL10
  have hL8 := hPfxLen _ p9 hL9
  have hL7 := hPfxLen _ p8 hL8
  have hL6 := hPfxLen _ p7 hL7
  have hL5 := hPfxLen _ p6 hL6
  have hL4 := hPfxLen _ p5 hL5
  have hL3 := hPfxLen _ p4 hL4
  have hL2 := hPfxLen _ p3 hL3
  have hL1 := hPfxLen _ p2 hL2
  have hsp : forall bs : List Bool, bs.length < Smax -> (mkSt5 x 0 S 0 0 bs).InSpace Smax :=
    fun bs hb => mkSt5_inSpace (by omega) hx (by omega) (by omega) (by omega) hb
  have hBit : forall (bs acc : List Bool), (acc ++ bs).length < Smax ->
      Runs5 (emitBits5 bs) Smax (mkSt5 x 0 S 0 0 acc) (mkSt5 x 0 S 0 0 (acc ++ bs)) bs.length :=
    fun bs acc ha => by
      rw [List.length_append] at ha
      have h := runs5_emitBits5_gen bs (mkSt5 x 0 S 0 0 acc) acc (hsp acc (by omega)) rfl rfl ha
      rwa [setTapeHead5_mkSt5_4] at h
  have hForS : forall (pat acc : List Bool), (acc ++ repBits S pat).length < Smax ->
      Runs5 (forUnary5 tS5 (emitBits5 pat)) Smax (mkSt5 x 0 S 0 0 acc)
        (mkSt5 x 0 S 0 0 (acc ++ repBits S pat)) (S * (pat.length + 4) + 2) :=
    fun pat acc ha => by
      rw [List.length_append, repBits_len] at ha
      have h := runs5_forUnary_emit_gen (t := tS5) (by decide) (Nat.zero_le S) hSlt rfl rfl rfl rfl
        (hsp acc (by omega)) (by rw [Nat.sub_zero]; exact ha)
      rw [Nat.sub_zero, setTapeHead5_mkSt5_4, setTapeHead5_mkSt5_1] at h; exact h
  have hLin : forall (c0 s0 : Nat) (acc : List Bool),
      (acc ++ repBits (c0 + s0 * S) bN).length < Smax ->
      Runs5 (emitLinearNegInf c0 s0 0 0 0 0) Smax (mkSt5 x 0 S 0 0 acc)
        (mkSt5 x 0 S 0 0 (acc ++ repBits (c0 + s0 * S) bN)) (2 * c0 + S * (2 * s0 + 20) + 12) :=
    fun c0 s0 acc ha => by
      have hbNL : bN.length = 2 := rfl
      rw [List.length_append, repBits_len, hbNL, Nat.mul_comm _ 2] at ha
      have h := runs5_emitLinearNegInf (Smax := Smax) (x := x) (out := acc) (inH := 0) (S := S)
        (j := 0) (rem := 0) c0 s0 0 0 0 0 (by omega) (Or.inl rfl) (by omega) hx hSlt (by omega)
        (by omega) (by simp only [Nat.zero_mul, Nat.add_zero]; exact ha)
      have hbNeq : ([false, false] : List Bool) = bN := rfl
      rw [hbNeq] at h
      simpa only [Nat.zero_mul, Nat.add_zero] using h
  have h1 := hBit p1 [] (by rw [List.nil_append]; exact hL1); rw [List.nil_append] at h1
  have h2 := hForS (repBits (A + 3) [true]) p1 hL2
  have h3 := runs5_emitBit5_gen (Smax := Smax) (st := mkSt5 x 0 S 0 0 (p1 ++ p2))
    (out := p1 ++ p2) false (hsp _ hL2) rfl rfl (by
      have := hL3; dsimp only [p3] at this
      rw [List.length_append] at this; exact this)
  rw [setTapeHead5_mkSt5_4] at h3
  have h4 := hBit p4 _ hL4
  have h5 := hBit p5 _ hL5
  have h6 := hLin 3 1 _ (by rw [Nat.one_mul]; exact hL6); rw [Nat.one_mul] at h6
  have h7 := hBit p7 _ hL7
  have h8 := hLin 2 1 _ (by rw [Nat.one_mul]; exact hL8); rw [Nat.one_mul] at h8
  have h9 := hBit p9 _ hL9
  have h10 := hLin (C - 1) (A + 1) _ hL10
  have h11 := hBit p11 _ hL11
  have h12 := hForS b0 _ hL12
  have h13 := hBit p13 _ hL13
  have h14 := hLin 0 1 _ (by rw [Nat.zero_add, Nat.one_mul]; exact hL14)
  rw [Nat.zero_add, Nat.one_mul] at h14
  have h15 := hBit p15 _ hL15
  have h16 := hLin (C - 2) (A + 1) _ hL16
  have hAll := runs5_seq h1 (runs5_seq h2 (runs5_seq h3 (runs5_seq h4 (runs5_seq h5
    (runs5_seq h6 (runs5_seq h7 (runs5_seq h8 (runs5_seq h9 (runs5_seq h10 (runs5_seq h11
      (runs5_seq h12 (runs5_seq h13 (runs5_seq h14 (runs5_seq h15 (runs5_seq h16
        (runs5_nil (hsp _ hOut)))))))))))))))))
  have hp1L : p1.length = (A + 3) + 2 + (11 + C) := by
    dsimp only [p1]
    simp only [List.length_append, length_encodeUnary, repBits_len,
               List.length_cons, List.length_nil]
    omega
  have hp4L : p4.length = 4 + 2 * (A + 2) := by
    dsimp only [p4, encodeNMaxTrans, encodeNMaxMat, encodeNMaxVec, hardAutA, NFA.lenAut]
    have htr : encodeFinList (A + 2)
        (fun _ => encodeFinList 1 (fun _ => encodeFinList 1 (fun _ => encodeNMax (.fin 1)))) =
        repBits (A + 2) (encodeNMax (.fin 1)) := by
      have := encodeNMaxVec_const (A + 2) (.fin 1) (fun _ => .fin 1) (fun _ => rfl)
      dsimp only [encodeNMaxVec] at this
      have h1' : forall n, encodeFinList n
          (fun _ => encodeFinList 1 (fun _ => encodeFinList 1 (fun _ => encodeNMax (.fin 1)))) =
          encodeFinList n (fun _ => encodeNMax (.fin 1)) := fun n =>
        encodeFinList_congr rfl _ _ (fun _ _ => by
          dsimp only [encodeFinList]; simp only [List.append_nil])
      rw [h1', this]
    rw [List.length_append, List.length_append, htr, repBits_len]
    dsimp only [encodeFinList, encodeNMax, encodePos, encodePosFuel]
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hlenSmall : p5.length = 6 /\ p7.length = 2 /\ p9.length = 6 /\ p11.length = 12 /\
      p13.length = 6 /\ p15.length = 8 /\ b0.length = 2 /\
      (repBits (A + 3) [true]).length = A + 3 := by
    refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro rfl (And.intro rfl (And.intro rfl ?_))))))
    rw [repBits_len]; simp only [List.length_cons, List.length_nil]; omega
  rw [hp1L, hp4L, hlenSmall.1, hlenSmall.2.1, hlenSmall.2.2.2.1,
      hlenSmall.2.2.2.2.1, hlenSmall.2.2.2.2.2.1, hlenSmall.2.2.2.2.2.2.2] at hAll
  refine runs5_mono ?_ hAll
  have hSsum : S * (A + 3 + 4) + S * (2 * 1 + 20) + S * (2 * 1 + 20) + S * (2 * (A + 1) + 20) +
      S * (2 + 4) + S * (2 * 1 + 20) + S * (2 * (A + 1) + 20) <= S * (8 * (A + 4) + 120) := by
    repeat rw [<- Nat.mul_add]
    exact Nat.mul_le_mul_left S (by omega)
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 hAll hL1 hL2 hL3 hL4 hL5 hL6
    hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14 hL15 hL16 hOut hPfxEq hUeq hp1L hp4L hlenSmall
  dsimp only [A, C] at hSsum |-
  omega


end PNP.DaviaudPT25
