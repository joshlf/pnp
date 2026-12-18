/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAngeliRW24MealyMonoidCore
/-!
# Section 4 `ePCP -> Complete S-Automaton` Construction and 6-Way Equivalence (`DAngeliRW24EPCPAutomatonCore`)
Formalizes Section 4 of D'Angeli, Rodaro, Wachter (*49th MFCS 2024*, LIPIcs 306 Art. 44,
`doi:10.4230/LIPIcs.MFCS.2024.44`; `arXiv:2402.01372v2`), reducing equal-length padded PCP (`ePCP`,
`L >= 2`) to structural properties of `M(T)` without black boxes:
1. `EPCPInstance` (`e = none`, `L >= 2`, `|I| + |Lambda| >= 2`), `Sec4AlphaParam` (`|Gamma| + 10 + 2|I|(L-1)`
   alphabet restoring `{iota, f_alpha, f_beta, f}`).
2. `sec4Aut` from `ex27WithIdAut`, embeddings (`Fact 4.2`), and `sec4IdE`.
3. `fromBlocks`/`toBlocks`, block removal (`2 + |p_1| + |p_0|` at `mu_0 = 3`, `Fact 4.4`), `Prop 4.7`, `Cor 4.8`,
   `Lem 4.10`, `Fact 4.11`, `Lem 4.12`, repaired `Lem 4.13` (`s = t >= 2` on `iota`), and 6-way equivalence.
4. Concrete `Nat`-table compiler `compileEPCPToConcrete` and canonical `AutIso` to `sec4Aut`.
-/
set_option autoImplicit false
namespace PNP.DAngeliRW24EPCPAutomatonCore
open PNP.DAngeliRW24MealyMonoidCore
/-! ## Section 1: ePCP Instances, Projections, and Exact Alphabet Cardinality -/

/-- Equal-length padded Post Correspondence Problem (`ePCP`) instance with base alphabet
`Fin numAlpha`, index set `Fin numIndices`, padding length `padLen >= 2`, and `|I| + |Lambda| >= 2`.
In each word list, `none` represents the padding symbol `e` and `some lam` represents `lam`. -/
structure EPCPInstance where
  -- Size of base alphabet `Lambda`.
  numAlpha : Nat
  -- Size of index set `I`.
  numIndices : Nat
  -- Uniform padded tile length `L`.
  padLen : Nat
  -- Top tile homomorphism `phi : I -> (Lambda + {e})^L`.
  phi : Fin numIndices -> List (Option (Fin numAlpha))
  -- Bottom tile homomorphism `psi : I -> (Lambda + {e})^L`.
  psi : Fin numIndices -> List (Option (Fin numAlpha))
  -- Exact length `L` invariant for `phi`.
  hPhiLen : forall i, (phi i).length = padLen
  -- Exact length `L` invariant for `psi`.
  hPsiLen : forall i, (psi i).length = padLen
  -- Guard `L >= 2` needed so `alpha_{i, 1} .. alpha_{i, L-1}` exist.
  hPadLen : 2 <= padLen
  -- Guard `|I| + |Lambda| >= 2` ensuring Example 2.7 generates a free monoid.
  hNonTriv : 2 <= numAlpha + numIndices

/-- Base free-monoid generator alphabet `R = Lambda + I` for `inst`. -/
abbrev BaseR (inst : EPCPInstance) : Type := Sum (Fin inst.numAlpha) (Fin inst.numIndices)

/-- Padded state set `R^ = (Lambda + I) + {e}` (`none` = `e`, `some r` = `r`). -/
abbrev RHat (inst : EPCPInstance) : Type := Option (BaseR inst)

/-- Base alphabet `BaseR inst` contains at least two distinct elements. -/
theorem baseR_ge_two (inst : EPCPInstance) : exists x y : BaseR inst, Ne x y := by
  have h : 2 <= inst.numAlpha + inst.numIndices := inst.hNonTriv
  by_cases ha : 2 <= inst.numAlpha
  . exact Exists.intro (Sum.inl (Fin.mk 0 (by omega)))
      (Exists.intro (Sum.inl (Fin.mk 1 (by omega))) (fun h => by cases h))
  . by_cases ha1 : inst.numAlpha = 1
    . have hi : 1 <= inst.numIndices := by omega
      exact Exists.intro (Sum.inl (Fin.mk 0 (by omega)))
        (Exists.intro (Sum.inr (Fin.mk 0 hi)) (fun h => by cases h))
    . have ha0 : inst.numAlpha = 0 := by omega
      have hi : 2 <= inst.numIndices := by omega
      exact Exists.intro (Sum.inr (Fin.mk 0 (by omega)))
        (Exists.intro (Sum.inr (Fin.mk 1 (by omega))) (fun h => by cases h))

/-- Natural projection `pi : (R^)* -> R*` erasing the identity/padding symbol `e` (`none`). -/
def piRHat {inst : EPCPInstance} (u : List (RHat inst)) : List (BaseR inst) :=
  u.filterMap id

/-- `e`-equivalence of two words over `R^`: equality after erasing `e`. -/
def EEquiv (inst : EPCPInstance) (u v : List (RHat inst)) : Prop :=
  piRHat u = piRHat v

/-- Lift `inst.phi i` from `Option (Fin numAlpha)` to `RHat inst`. -/
def liftPhiWord (inst : EPCPInstance) (i : Fin inst.numIndices) : List (RHat inst) :=
  (inst.phi i).map (Option.map Sum.inl)

/-- Lift `inst.psi i` from `Option (Fin numAlpha)` to `RHat inst`. -/
def liftPsiWord (inst : EPCPInstance) (i : Fin inst.numIndices) : List (RHat inst) :=
  (inst.psi i).map (Option.map Sum.inl)

/-- `liftPhiWord` preserves `padLen`. -/
theorem liftPhiWord_length (inst : EPCPInstance) (i : Fin inst.numIndices) :
    (liftPhiWord inst i).length = inst.padLen := by
  simp [liftPhiWord, inst.hPhiLen]

/-- `liftPsiWord` preserves `padLen`. -/
theorem liftPsiWord_length (inst : EPCPInstance) (i : Fin inst.numIndices) :
    (liftPsiWord inst i).length = inst.padLen := by
  simp [liftPsiWord, inst.hPsiLen]

/-- Solvability predicate for an `ePCP` instance: there exists a non-empty index sequence `w`
whose `phi` and `psi` concatenations are `e`-equivalent. -/
def EPCPHasSolution (inst : EPCPInstance) : Prop :=
  exists w : NEWord (Fin inst.numIndices),
    EEquiv inst (w.toList.flatMap (liftPhiWord inst)) (w.toList.flatMap (liftPsiWord inst))

/-- Homomorphism `L(w)` repeating each index `i` `inst.padLen` times. -/
def lHom (inst : EPCPInstance) (w : List (Fin inst.numIndices)) : List (RHat inst) :=
  w.flatMap (fun i => List.replicate inst.padLen (some (Sum.inr i)))

/-- States `Q = R^ + {#_1, #_2}` of the Section 4 complete S-automaton `T`. -/
inductive Sec4State (inst : EPCPInstance) : Type
  | rhat (r : RHat inst)
  | sharp1
  | sharp2
  deriving DecidableEq

/-- The dedicated identity state `e` in `Sec4State inst`. -/
def sec4IdE (inst : EPCPInstance) : Sec4State inst := Sec4State.rhat none

/-- Alphabet `Sigma` of the Section 4 automaton parameterized by base alphabet `Gamma`, index count
`nI`, and padding length `L` (`>= 2`), explicitly including `{iota, f_alpha, f_beta, f}`. -/
inductive Sec4AlphaParam (Gamma : Type) (nI L : Nat) : Type
  | gamma (g : Gamma)
  | letA
  | letB
  | iota
  | alpha0
  | alphaL
  | beta0
  | betaL
  | fAlpha
  | fBeta
  | fBot
  | alphaMid (i : Fin nI) (ell : Fin (L - 1))
  | betaMid (i : Fin nI) (ell : Fin (L - 1))
  deriving DecidableEq

/-- Alphabet of the Section 4 automaton instantiated with `Gamma = BaseR inst`. -/
abbrev Sec4Alpha (inst : EPCPInstance) : Type :=
  Sec4AlphaParam (BaseR inst) inst.numIndices inst.padLen
private theorem sec4_mid_lt {nI L j ell : Nat} (hj : j < nI) (he : ell < L - 1) :
    j * (L - 1) + ell < nI * (L - 1) := by
  have hmul : (j + 1) * (L - 1) <= nI * (L - 1) := Nat.mul_le_mul_right (L - 1) hj
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega
private theorem sec4_mid_div_mod {L j ell : Nat} (hLpos : 0 < L - 1) (he : ell < L - 1) :
    (j * (L - 1) + ell) / (L - 1) = j /\ (j * (L - 1) + ell) % (L - 1) = ell := by
  exact And.intro (by rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt he, Nat.add_zero])
    (by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he])

private theorem sec4_mid_upper {nG nI L j ell : Nat} (hj : j < nI) (he : ell < L - 1) :
    nG + 10 + (j * (L - 1) + ell) < nG + 10 + 2 * nI * (L - 1) /\
    nG + 10 + nI * (L - 1) + (j * (L - 1) + ell) < nG + 10 + 2 * nI * (L - 1) := by
  have h1 := sec4_mid_lt hj he; rw [Nat.two_mul, Nat.add_mul]; exact And.intro (by omega) (by omega)

/-- Encode `Sec4AlphaParam (Fin nG) nI L` into `Fin (nG + 10 + 2 * nI * (L - 1))`. -/
def sec4AlphaToFin (nG nI L : Nat) : Sec4AlphaParam (Fin nG) nI L -> Fin (nG + 10 + 2 * nI * (L - 1))
  | .gamma g => Fin.mk g.val (by omega) | .letA => Fin.mk nG (by omega) | .letB => Fin.mk (nG + 1) (by omega)
  | .iota => Fin.mk (nG + 2) (by omega) | .alpha0 => Fin.mk (nG + 3) (by omega) | .alphaL => Fin.mk (nG + 4) (by omega)
  | .beta0 => Fin.mk (nG + 5) (by omega) | .betaL => Fin.mk (nG + 6) (by omega) | .fAlpha => Fin.mk (nG + 7) (by omega)
  | .fBeta => Fin.mk (nG + 8) (by omega) | .fBot => Fin.mk (nG + 9) (by omega)
  | .alphaMid i ell => Fin.mk (nG + 10 + (i.val * (L - 1) + ell.val)) (sec4_mid_upper i.isLt ell.isLt).1
  | .betaMid i ell => Fin.mk (nG + 10 + nI * (L - 1) + (i.val * (L - 1) + ell.val))
      (sec4_mid_upper i.isLt ell.isLt).2

/-- Decode `Fin (nG + 10 + 2 * nI * (L - 1))` back into `Sec4AlphaParam (Fin nG) nI L`. -/
def finToSec4Alpha (nG nI L : Nat) (hL : 2 <= L)
    (k : Fin (nG + 10 + 2 * nI * (L - 1))) : Sec4AlphaParam (Fin nG) nI L :=
  if h0 : k.val < nG then .gamma (Fin.mk k.val h0)
  else match hm : k.val - nG with
    | 0 => .letA | 1 => .letB | 2 => .iota | 3 => .alpha0 | 4 => .alphaL
    | 5 => .beta0 | 6 => .betaL | 7 => .fAlpha | 8 => .fBeta | 9 => .fBot
    | off + 10 =>
      have hLpos : 0 < L - 1 := by omega
      have htwo : 2 * nI * (L - 1) = nI * (L - 1) + nI * (L - 1) := by rw [Nat.two_mul, Nat.add_mul]
      have hk_lt := k.isLt
      if hoff : off < nI * (L - 1) then
        .alphaMid (Fin.mk (off / (L - 1)) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hoff)))
          (Fin.mk (off % (L - 1)) (Nat.mod_lt _ hLpos))
      else
        let off2 := off - nI * (L - 1)
        .betaMid (Fin.mk (off2 / (L - 1)) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)))
          (Fin.mk (off2 % (L - 1)) (Nat.mod_lt _ hLpos))

/-- Exact alphabet cardinality proof: `finToSec4Alpha` is left inverse to `sec4AlphaToFin`,
establishing `|Sigma| = |Gamma| + 10 + 2 * |I| * (L - 1)` (`12 + 2 * |I| * (L - 1)` for `|Gamma| = 2`). -/
theorem finToSec4Alpha_left_inv (nG nI L : Nat) (hL : 2 <= L)
    (c : Sec4AlphaParam (Fin nG) nI L) :
    finToSec4Alpha nG nI L hL (sec4AlphaToFin nG nI L c) = c := by
  have hLpos : 0 < L - 1 := by omega
  cases c with
  | gamma g =>
    dsimp only [sec4AlphaToFin, finToSec4Alpha]
    split <;> first | rfl | (rename_i hneg; exact False.elim (hneg g.isLt))
  | alphaMid i ell =>
    have hdm := sec4_mid_div_mod (j := i.val) hLpos ell.isLt; have h1 := sec4_mid_lt i.isLt ell.isLt
    dsimp only [sec4AlphaToFin, finToSec4Alpha]; split
    . exfalso; omega
    . repeat (first | split <;> first | (exfalso; omega) | {
        rename_i off hm; have hoff_eq : off = i.val * (L - 1) + ell.val := by omega
        split
        . simp only [hoff_eq, hdm.1, hdm.2]
        . exfalso; omega })
  | betaMid i ell =>
    have hdm := sec4_mid_div_mod (j := i.val) hLpos ell.isLt
    dsimp only [sec4AlphaToFin, finToSec4Alpha]; split
    . exfalso; omega
    . repeat (first | split <;> first | (exfalso; omega) | {
        rename_i off hm; have hoff_eq : off = nI * (L - 1) + (i.val * (L - 1) + ell.val) := by omega
        split
        . exfalso; omega
        . have hsub2 : off - nI * (L - 1) = i.val * (L - 1) + ell.val := by omega
          simp only [hsub2, hdm.1, hdm.2] })
  | letA | letB | iota | alpha0 | alphaL | beta0 | betaL | fAlpha | fBeta | fBot =>
    dsimp only [sec4AlphaToFin, finToSec4Alpha]; split
    . exfalso; omega
    . split <;> first | rfl | (exfalso; omega)

/-- Right inverse property of `finToSec4Alpha` and `sec4AlphaToFin` (`|Sigma|` formula). -/
theorem finToSec4Alpha_right_inv (nG nI L : Nat) (hL : 2 <= L)
    (k : Fin (nG + 10 + 2 * nI * (L - 1))) :
    sec4AlphaToFin nG nI L (finToSec4Alpha nG nI L hL k) = k := by
  have hLpos : 0 < L - 1 := by omega
  unfold finToSec4Alpha
  split
  . rfl
  . split <;> first
      | (apply Fin.ext; dsimp only [sec4AlphaToFin]; omega)
      | { rename_i off hm; dsimp only; split
          . apply Fin.ext; dsimp only [sec4AlphaToFin]
            have hdm := Nat.div_add_mod off (L - 1); rw [Nat.mul_comm] at hdm; omega
          . apply Fin.ext; dsimp only [sec4AlphaToFin]
            have hdm := Nat.div_add_mod (off - nI * (L - 1)) (L - 1); rw [Nat.mul_comm] at hdm; omega }

/-! ## Section 2: Automaton Construction `T` and Embeddings (`Fact 4.2`, `S`, `T_1`, `T_2`) -/

/-- Reverse-indexed `k`-th letter (`0 <= k < padLen`) of `liftPhiWord inst i`, matching
`phi(i) = phi_L(i) ... phi_1(i)` so `k = 0` gives `phi_1(i)` and `k = L - 1` gives `phi_L(i)`. -/
def phiRevAt (inst : EPCPInstance) (i : Fin inst.numIndices) (k : Nat) : RHat inst :=
  match (liftPhiWord inst i)[inst.padLen - 1 - k]? with
  | some r => r
  | none => none

/-- Reverse-indexed `k`-th letter (`0 <= k < padLen`) of `liftPsiWord inst i`. -/
def psiRevAt (inst : EPCPInstance) (i : Fin inst.numIndices) (k : Nat) : RHat inst :=
  match (liftPsiWord inst i)[inst.padLen - 1 - k]? with
  | some r => r
  | none => none

/-- Complete S-automaton `T = T_1 union T_2` constructed from an `ePCP` instance `inst` (Section 4),
with `R^` instantiated via `ex27WithIdAut (BaseR inst)`. -/
def sec4Aut (inst : EPCPInstance) : CompleteSAutomaton (Sec4State inst) (Sec4Alpha inst) where
  next q c := match q with
    | .rhat none => .rhat none
    | .rhat (some r0) => match r0 with
      | .inl _ => match c with
        | .gamma g => .rhat (some g) | .letB => .rhat (some r0) | _ => .rhat none
      | .inr i => match c with
        | .gamma g => .rhat (some g) | .letB => .rhat (some r0)
        | .alpha0 | .alphaL => .rhat (phiRevAt inst i 0)
        | .alphaMid j ell => if j = i then .rhat (phiRevAt inst i (ell.val + 1)) else .rhat none
        | .beta0 | .betaL => .rhat (psiRevAt inst i 0)
        | .betaMid j ell => if j = i then .rhat (psiRevAt inst i (ell.val + 1)) else .rhat none
        | _ => .rhat none
    | .sharp1 => match c with | .letB => .sharp1 | _ => .rhat none
    | .sharp2 => match c with | .letB => .sharp2 | _ => .rhat none
  out q c := match q with
    | .rhat none => c
    | .rhat (some r0) => match r0 with
      | .inl _ => match c with
        | .gamma _ => .gamma r0 | .letA => .letA | .letB => .letB | .iota => .iota
        | .alpha0 | .alphaL | .alphaMid _ _ | .fAlpha => .fAlpha
        | .beta0 | .betaL | .betaMid _ _ | .fBeta => .fBeta
        | .fBot => .fBot
      | .inr i => match c with
        | .gamma _ => .gamma r0 | .letA => .letA | .letB => .letB | .iota => .iota
        | .fAlpha => .fAlpha | .fBeta => .fBeta | .fBot => .fBot
        | .alpha0 | .alphaL => .alphaMid i (Fin.mk 0 (Nat.sub_pos_of_lt inst.hPadLen))
        | .alphaMid j ell =>
          if j = i then (if h : ell.val + 1 < inst.padLen - 1 then .alphaMid i (Fin.mk (ell.val + 1) h) else .alphaL)
          else .fAlpha
        | .beta0 | .betaL => .betaMid i (Fin.mk 0 (Nat.sub_pos_of_lt inst.hPadLen))
        | .betaMid j ell =>
          if j = i then (if h : ell.val + 1 < inst.padLen - 1 then .betaMid i (Fin.mk (ell.val + 1) h) else .betaL)
          else .fBeta
    | .sharp1 => match c with
      | .gamma g => .gamma g | .letA | .letB => .letB | .iota => .alpha0
      | .alpha0 | .alphaMid _ _ | .fAlpha => .fAlpha | .beta0 | .betaMid _ _ | .fBeta => .fBeta
      | .alphaL | .betaL | .fBot => .fBot
    | .sharp2 => match c with
      | .gamma g => .gamma g | .letA | .letB => .letB | .iota => .beta0
      | .alpha0 | .alphaMid _ _ | .fAlpha => .fAlpha | .beta0 | .betaMid _ _ | .fBeta => .fBeta
      | .alphaL | .betaL | .fBot => .fBot

/-- `sec4IdE inst` (`e`) acts as the identity on all letters of `Sec4Alpha inst`. -/
theorem sec4_idE_actsAsIdentity (inst : EPCPInstance) :
    ActsAsIdentity (sec4Aut inst) (sec4IdE inst) :=
  fun _ => And.intro rfl rfl

/-- Helper: `e^m` acts as identity on words and stays `e^m` under any word. -/
private theorem sec4_idE_rep_act (inst : EPCPInstance) (m : Nat) (u : List (Sec4Alpha inst)) :
    actWord (sec4Aut inst) (List.replicate m (sec4IdE inst)) u = u /\
      dualAct (sec4Aut inst) (List.replicate m (sec4IdE inst)) u =
        List.replicate m (sec4IdE inst) := by
  induction m with
  | zero => exact And.intro rfl rfl
  | succ k ih =>
    simp only [List.replicate_succ, actWord, dualAct, ih.1, ih.2]
    have hst := (sec4_idE_actsAsIdentity inst).stateAct_eq u
    exact And.intro (congrArg Prod.fst hst)
      (congrArg (fun q => q :: List.replicate k (sec4IdE inst)) (congrArg Prod.snd hst))

/-- Helper: sum of two `replicate` runs of `sec4IdE`. -/
private theorem sec4_idE_rep_add (inst : EPCPInstance) (a b : Nat) :
    List.replicate a (sec4IdE inst) ++ List.replicate b (sec4IdE inst) =
      List.replicate (a + b) (sec4IdE inst) := by
  induction a with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Helper: strip outer `e^m` blocks on both sides of `AutEq`. -/
private theorem sec4_idE_rep_strip (inst : EPCPInstance) (a b : List (Sec4State inst)) (m1 n1 m2 n2 : Nat)
    (h : AutEq (sec4Aut inst) (List.replicate m1 (sec4IdE inst) ++ a ++ List.replicate n1 (sec4IdE inst))
      (List.replicate m2 (sec4IdE inst) ++ b ++ List.replicate n2 (sec4IdE inst))) :
    AutEq (sec4Aut inst) a b := by
  have hremL : forall m s, AutEq (sec4Aut inst) (List.replicate m (sec4IdE inst) ++ s) s := fun m s u => by
    rw [actWord_append, (sec4_idE_rep_act inst m _).1]
  have hremR : forall n s, AutEq (sec4Aut inst) (s ++ List.replicate n (sec4IdE inst)) s := fun n s u => by
    rw [actWord_append, (sec4_idE_rep_act inst n u).1]
  have ha : AutEq (sec4Aut inst) (List.replicate m1 (sec4IdE inst) ++ a ++ List.replicate n1 (sec4IdE inst)) a := by
    rw [List.append_assoc]; exact autEq_trans (hremL m1 _) (hremR n1 a)
  have hb : AutEq (sec4Aut inst) (List.replicate m2 (sec4IdE inst) ++ b ++ List.replicate n2 (sec4IdE inst)) b := by
    rw [List.append_assoc]; exact autEq_trans (hremL m2 _) (hremR n2 b)
  exact autEq_trans (autEq_symm ha) (autEq_trans h hb)

/-- Subautomaton embedding of `ex27WithIdAut (BaseR inst)` (`R^`, Fact 4.2) into `sec4Aut inst`. -/
def sec4_rhat_emb (inst : EPCPInstance) :
    SubautomatonEmb (ex27WithIdAut (BaseR inst)) (sec4Aut inst) where
  embQ := Sec4State.rhat; embSigma := Sec4AlphaParam.gamma
  next_ok r g := by cases r with | none => rfl | some r0 => cases r0 <;> rfl
  out_ok r g := by cases r with | none => rfl | some r0 => cases r0 <;> rfl

/-- Fact 4.2 & Fact 4.5 combined: two `RHat` sequences are `=_{T}` iff they are `e`-equivalent. -/
theorem sec4_rhat_autEq_iff (inst : EPCPInstance) (p q : List (RHat inst)) :
    AutEq (sec4Aut inst) (p.map Sec4State.rhat) (q.map Sec4State.rhat) <-> EEquiv inst p q := by
  constructor
  . exact fun h => (ex27WithId_autEq_iff (BaseR inst) (baseR_ge_two inst) p q).mp
      ((sec4_rhat_emb inst).autEq_back (fun _ _ hgg => by cases hgg; rfl) h)
  . intro h u
    have hfilt : forall l : List (RHat inst),
        AutEq (sec4Aut inst) (l.map Sec4State.rhat) ((piRHat l).map (fun r => Sec4State.rhat (some r))) := by
      intro l v; induction l with
      | nil => rfl
      | cons x xs ih => cases x with
        | none =>
          simp only [List.map_cons, piRHat, List.filterMap_cons, id_eq]
          exact ((sec4_idE_actsAsIdentity inst).actWord_cons _ v).trans ih
        | some r => simp only [List.map_cons, piRHat, List.filterMap_cons, id_eq, actWord, ih]
    have hpi : AutEq (sec4Aut inst) ((piRHat p).map (fun r => Sec4State.rhat (some r)))
        ((piRHat q).map (fun r => Sec4State.rhat (some r))) := by unfold EEquiv at h; rw [h]; exact autEq_refl _ _
    exact autEq_trans (hfilt p) (autEq_trans hpi (autEq_symm (hfilt q))) u

/-- Projecting any `Sec4State` word onto `R^*` (dropping `e`, `#_1`, `#_2`), matching the
subautomaton `S` over `Gamma`. -/
def piS {inst : EPCPInstance} : List (Sec4State inst) -> List (BaseR inst)
  | [] => [] | .rhat (some r) :: ps => r :: piS ps
  | .rhat none :: ps => piS ps | .sharp1 :: ps => piS ps | .sharp2 :: ps => piS ps

/-- `piS` of an `RHat` list equals `piRHat`. -/
private theorem piS_rhat_map {inst : EPCPInstance} (l : List (RHat inst)) :
    piS (l.map Sec4State.rhat) = piRHat l := by
  induction l with | nil => rfl | cons r rs ih =>
    cases r <;> simp only [List.map_cons, piS, piRHat, List.filterMap_cons, id_eq, ih]

/-- Action on `Gamma`-words in `sec4Aut inst` agrees with `ex27Aut (BaseR inst)` on `piS p`. -/
theorem sec4_actWord_gamma_eq (inst : EPCPInstance) (p : List (Sec4State inst)) (u : List (BaseR inst)) :
    actWord (sec4Aut inst) p (u.map Sec4AlphaParam.gamma) =
      (actWord (ex27Aut (BaseR inst)) (piS p) u).map Sec4AlphaParam.gamma := by
  induction p with
  | nil => rfl
  | cons q ps ih =>
    simp only [actWord, ih]
    cases q with
    | rhat r => cases r with
      | none => simp only [piS]; exact congrArg Prod.fst ((sec4_idE_actsAsIdentity inst).stateAct_eq _)
      | some r0 =>
        simp only [piS]
        have hf := congrArg Prod.fst ((sec4_rhat_emb inst).state_comm (some r0)
          (actWord (ex27Aut (BaseR inst)) (piS ps) u))
        dsimp [sec4_rhat_emb] at hf; rw [hf]
        have hsub : forall (r1 : BaseR inst) (v : List (BaseR inst)),
            stateAct (ex27WithIdAut (BaseR inst)) (some r1) v = stateAct (ex27Aut (BaseR inst)) r1 v := by
          intro r1 v; induction v generalizing r1 with | nil => rfl | cons a as ihv =>
            simp only [stateAct, ex27WithIdAut, ex27Aut]; exact congrArg (fun l => r1 :: l) (ihv a)
        rw [hsub r0]; rfl
    | sharp1 | sharp2 =>
      simp only [piS]
      cases actWord (ex27Aut (BaseR inst)) (piS ps) u with
      | nil => rfl
      | cons a as =>
        simp only [List.map_cons, stateAct, sec4Aut]
        exact congrArg (fun l => Sec4AlphaParam.gamma a :: l)
          (congrArg Prod.fst ((sec4_idE_actsAsIdentity inst).stateAct_eq _))

/-- Helper: injectivity of `List.map` for injective functions. -/
private theorem sec4_list_map_inj {A B : Type} {f : A -> B}
    (hf : forall x y, f x = f y -> x = y) {xs ys : List A} (h : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih => cases ys with | nil => simp at h | cons y ys =>
    simp only [List.map_cons, List.cons.injEq] at h; rw [hf x y h.1, ih h.2]

/-- If `p =_T q` in `sec4Aut inst`, then their `S`-projections `piS p` and `piS q` are equal. -/
theorem sec4_piS_eq_of_autEq (inst : EPCPInstance) {p q : List (Sec4State inst)}
    (h : AutEq (sec4Aut inst) p q) : piS p = piS q := by
  refine (ex27_autEq_iff (BaseR inst) (baseR_ge_two inst) (piS p) (piS q)).mp ?_
  intro u
  have hu := h (u.map Sec4AlphaParam.gamma)
  rw [sec4_actWord_gamma_eq, sec4_actWord_gamma_eq] at hu
  exact sec4_list_map_inj (fun _ _ hgg => by cases hgg; rfl) hu

/-! ## Section 3: Block Factorization, Fact 4.4, Fact 4.6, Proposition 4.7, and Corollary 4.8 -/

/-- State sequence corresponding to a boolean `#`-marker (`false => #_1`, `true => #_2`). -/
def sharpState {inst : EPCPInstance} (x : Bool) : Sec4State inst :=
  if x then Sec4State.sharp2 else Sec4State.sharp1

/-- Reconstruct a state sequence `p : List (Sec4State inst)` from its block decomposition
`(p_s #_{x_s}) ... (p_1 #_{x_1}) p_0`, where `blocks = [(p_1, x_1), ..., (p_s, x_s)]` is listed
in execution (right-to-left) order. -/
def fromBlocks {inst : EPCPInstance} :
    List (Prod (List (RHat inst)) Bool) -> List (RHat inst) -> List (Sec4State inst)
  | [], p0 => p0.map Sec4State.rhat
  | (p1, x1) :: rest, p0 =>
    fromBlocks rest p1 ++ [sharpState x1] ++ p0.map Sec4State.rhat

/-- Left-to-right accumulator decomposing a state sequence into `(blocks, p0)`. -/
def toBlocksAcc {inst : EPCPInstance} (cur : List (RHat inst)) :
    List (Sec4State inst) -> Prod (List (Prod (List (RHat inst)) Bool)) (List (RHat inst))
  | [] => Prod.mk [] cur
  | .rhat r :: ps => toBlocksAcc (cur ++ [r]) ps
  | .sharp1 :: ps =>
    let res := toBlocksAcc [] ps
    Prod.mk (res.1 ++ [Prod.mk cur false]) res.2
  | .sharp2 :: ps =>
    let res := toBlocksAcc [] ps
    Prod.mk (res.1 ++ [Prod.mk cur true]) res.2

/-- Unique block factorization `(blocks, p0)` of any state sequence `p : List (Sec4State inst)`. -/
def toBlocks {inst : EPCPInstance} (p : List (Sec4State inst)) :
    Prod (List (Prod (List (RHat inst)) Bool)) (List (RHat inst)) :=
  toBlocksAcc [] p

/-- Helper: `toBlocksAcc cur (l.map rhat ++ rest) = toBlocksAcc (cur ++ l) rest`. -/
private theorem toBlocksAcc_rhat_append {inst : EPCPInstance}
    (cur l : List (RHat inst)) (rest : List (Sec4State inst)) :
    toBlocksAcc cur (l.map Sec4State.rhat ++ rest) = toBlocksAcc (cur ++ l) rest := by
  induction l generalizing cur with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.cons_append, toBlocksAcc]
    rw [ih (cur ++ [r]), List.append_assoc, List.singleton_append]

/-- Helper: `toBlocksAcc` splits cleanly across `[sharpState x1] ++ p0.map rhat`. -/
private theorem toBlocksAcc_append_sharp_rhat {inst : EPCPInstance}
    (cur : List (RHat inst)) (pre : List (Sec4State inst)) (x1 : Bool) (p0 : List (RHat inst)) :
    toBlocksAcc cur (pre ++ [sharpState x1] ++ p0.map Sec4State.rhat) =
      Prod.mk (Prod.mk (toBlocksAcc cur pre).2 x1 :: (toBlocksAcc cur pre).1) p0 := by
  induction pre generalizing cur with
  | nil =>
    cases x1
    . simp only [List.nil_append, List.cons_append, sharpState, Bool.false_eq_true, ite_false,
        toBlocksAcc]
      have hr : toBlocksAcc [] (p0.map Sec4State.rhat) = Prod.mk [] p0 := by
        simpa [toBlocksAcc] using toBlocksAcc_rhat_append [] p0 []
      rw [hr]
      rfl
    . simp only [List.nil_append, List.cons_append, sharpState, ite_true, toBlocksAcc]
      have hr : toBlocksAcc [] (p0.map Sec4State.rhat) = Prod.mk [] p0 := by
        simpa [toBlocksAcc] using toBlocksAcc_rhat_append [] p0 []
      rw [hr]
      rfl
  | cons s ss ih =>
    cases s with
    | rhat r => simp only [List.cons_append, toBlocksAcc]; exact ih (cur ++ [r])
    | sharp1 | sharp2 =>
      rw [List.cons_append, List.cons_append]; dsimp only [toBlocksAcc]; rw [ih [], List.cons_append]

/-- Inverse round-trip: `toBlocks (fromBlocks b p0) = (b, p0)`. -/
theorem toBlocks_fromBlocks {inst : EPCPInstance}
    (b : List (Prod (List (RHat inst)) Bool)) (p0 : List (RHat inst)) :
    toBlocks (fromBlocks b p0) = Prod.mk b p0 := by
  induction b generalizing p0 with
  | nil => simp only [toBlocks, fromBlocks]; simpa [toBlocksAcc] using toBlocksAcc_rhat_append [] p0 []
  | cons hd rest ih => cases hd with | mk p1 x1 =>
    simp only [toBlocks, fromBlocks]; rw [toBlocksAcc_append_sharp_rhat]
    have hsub := ih p1; unfold toBlocks at hsub; rw [hsub]
private theorem fromBlocks_append_singleton {inst : EPCPInstance} (cur : List (RHat inst))
    (x : Bool) (b : List (Prod (List (RHat inst)) Bool)) (p1 : List (RHat inst)) :
    fromBlocks (b ++ [Prod.mk cur x]) p1 = cur.map Sec4State.rhat ++ [sharpState x] ++ fromBlocks b p1 := by
  induction b generalizing p1 with
  | nil => simp [fromBlocks, sharpState]
  | cons h2 t2 ih2 => cases h2 with | mk pa xa =>
    simp only [List.cons_append, fromBlocks]; rw [ih2 pa]; simp only [List.append_assoc]

/-- Round-trip: `fromBlocks (toBlocks p).1 (toBlocks p).2 = p`. -/
theorem fromBlocks_toBlocks {inst : EPCPInstance} (p : List (Sec4State inst)) :
    fromBlocks (toBlocks p).1 (toBlocks p).2 = p := by
  suffices h : forall (cur : List (RHat inst)) (ps : List (Sec4State inst)),
      fromBlocks (toBlocksAcc cur ps).1 (toBlocksAcc cur ps).2 = cur.map Sec4State.rhat ++ ps by
    simpa [toBlocks] using h [] p
  intro cur ps; induction ps generalizing cur with
  | nil => simp [toBlocksAcc, fromBlocks]
  | cons s ss ih => cases s with
    | rhat r => simp only [toBlocksAcc]
                rw [ih (cur ++ [r]), List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    | sharp1 => simp only [toBlocksAcc]; have hss := ih []; simp only [List.map_nil, List.nil_append] at hss
                rw [fromBlocks_append_singleton cur false, hss]
                simp only [List.append_assoc, List.singleton_append, sharpState]; rfl
    | sharp2 => simp only [toBlocksAcc]; have hss := ih []; simp only [List.map_nil, List.nil_append] at hss
                rw [fromBlocks_append_singleton cur true, hss]
                simp only [List.append_assoc, List.singleton_append, sharpState]; rfl

/-- Action of a pure `RHat` list on `[letA]`: outputs `[letA]` and emits `e^{|p0|}`. -/
theorem sec4_rhat_act_letA (inst : EPCPInstance) (p0 : List (RHat inst)) :
    actWord (sec4Aut inst) (p0.map Sec4State.rhat) [Sec4AlphaParam.letA] = [Sec4AlphaParam.letA] /\
      dualAct (sec4Aut inst) (p0.map Sec4State.rhat) [Sec4AlphaParam.letA] =
        List.replicate p0.length (sec4IdE inst) := by
  induction p0 with
  | nil => exact And.intro rfl rfl
  | cons r rs ih =>
    simp only [List.map_cons, actWord, dualAct, ih.1, ih.2, List.length_cons, List.replicate_succ]
    cases r with | none => exact And.intro rfl rfl | some r0 => cases r0 <;> exact And.intro rfl rfl

/-- Any state sequence acting on `[letB]` outputs `[letB]` and fixes itself. -/
theorem sec4_any_act_letB (inst : EPCPInstance) (p : List (Sec4State inst)) :
    actWord (sec4Aut inst) p [Sec4AlphaParam.letB] = [Sec4AlphaParam.letB] /\
      dualAct (sec4Aut inst) p [Sec4AlphaParam.letB] = p := by
  induction p with
  | nil => exact And.intro rfl rfl
  | cons q ps ih =>
    simp only [actWord, dualAct, ih.1, ih.2]
    cases q with
    | rhat r => (cases r with | none => exact And.intro rfl rfl | some r0 => cases r0 <;> exact And.intro rfl rfl)
    | sharp1 | sharp2 => exact And.intro rfl rfl

/-- Fact 4.4 (single-step `a` block removal):
`fromBlocks [] p0` outputs `[a]` and turns into `e^{|p0|}`;
`fromBlocks ((p1, x1) :: rest) p0` outputs `[b]` and turns into `fromBlocks rest p1 ++ e^{1 + |p0|}`. -/
theorem sec4_fromBlocks_act_letA (inst : EPCPInstance) :
    (forall p0 : List (RHat inst),
      actWord (sec4Aut inst) (fromBlocks [] p0) [Sec4AlphaParam.letA] = [Sec4AlphaParam.letA] /\
      dualAct (sec4Aut inst) (fromBlocks [] p0) [Sec4AlphaParam.letA] = List.replicate p0.length (sec4IdE inst)) /\
    (forall (p1 : List (RHat inst)) (x1 : Bool) (rest : List (Prod (List (RHat inst)) Bool)) (p0 : List (RHat inst)),
      actWord (sec4Aut inst) (fromBlocks ((p1, x1) :: rest) p0) [Sec4AlphaParam.letA] = [Sec4AlphaParam.letB] /\
      dualAct (sec4Aut inst) (fromBlocks ((p1, x1) :: rest) p0) [Sec4AlphaParam.letA] =
        fromBlocks rest p1 ++ List.replicate (1 + p0.length) (sec4IdE inst)) := by
  refine And.intro (fun p0 => sec4_rhat_act_letA inst p0) (fun p1 x1 rest p0 => ?_)
  simp only [fromBlocks, actWord_append, dualAct_append, (sec4_rhat_act_letA inst p0).1, (sec4_rhat_act_letA inst p0).2]
  have hs : actWord (sec4Aut inst) [sharpState x1] [Sec4AlphaParam.letA] = [Sec4AlphaParam.letB] /\
      dualAct (sec4Aut inst) [sharpState x1] [Sec4AlphaParam.letA] = [sec4IdE inst] := by
    cases x1 <;> exact And.intro rfl rfl
  rw [hs.1, hs.2, (sec4_any_act_letB inst (fromBlocks rest p1)).1, (sec4_any_act_letB inst (fromBlocks rest p1)).2]
  exact And.intro rfl (by rw [List.append_assoc, Nat.add_comm 1 p0.length, List.replicate_succ]; rfl)

/-- Number of trailing `e` states emitted by `Fact 4.4` after `mu` removals (`a^mu`), equal to
`mu + |p_0| + sum_{j=1}^{mu-1} |p_j|` (yielding `2 + |p_1| + |p_0|` at `mu = 2`, i.e., `mu_0 = 3`). -/
def blockRemovalExp {inst : EPCPInstance} :
    Nat -> List (Prod (List (RHat inst)) Bool) -> List (RHat inst) -> Nat
  | 0, _, _ => 0
  | _ + 1, [], _ => 0
  | mu + 1, (p1, _) :: rest, p0 => (1 + p0.length) + blockRemovalExp mu rest p1

/-- Tail `RHat` segment remaining after peeling `mu` `#`-blocks from `(b, p0)`. -/
def blockTailAfter {inst : EPCPInstance} :
    Nat -> List (Prod (List (RHat inst)) Bool) -> List (RHat inst) -> List (RHat inst)
  | 0, _, p0 => p0
  | _ + 1, [], p0 => p0
  | mu + 1, (p1, _) :: rest, _ => blockTailAfter mu rest p1

/-- Repaired Fact 4.4 (multi-step `a^mu` block removal): for `mu <= b.length`, applying
`dualAct _ (fromBlocks b p0) (replicate mu letA)` removes `mu` rightmost `#`-blocks and appends
exactly `blockRemovalExp mu b p0` copies of `e` (e.g. `2 + |p_1| + |p_0|` when `mu = 2`). -/
theorem sec4_fromBlocks_dual_replicate_letA (inst : EPCPInstance) :
    forall (mu : Nat) (b : List (Prod (List (RHat inst)) Bool)) (p0 : List (RHat inst)),
      mu <= b.length ->
      dualAct (sec4Aut inst) (fromBlocks b p0) (List.replicate mu Sec4AlphaParam.letA) =
        fromBlocks (b.drop mu) (blockTailAfter mu b p0) ++
          List.replicate (blockRemovalExp mu b p0) (sec4IdE inst) := by
  intro mu; induction mu with
  | zero => intro b p0 _; simp [blockTailAfter, blockRemovalExp]
  | succ k ih =>
    intro b p0 hle
    cases b with
    | nil => cases hle
    | cons hd rest =>
      cases hd with | mk p1 x1 =>
        have hk : k <= rest.length := Nat.le_of_succ_le_succ hle
        rw [show List.replicate (k + 1) (Sec4AlphaParam.letA : Sec4Alpha inst) =
            [Sec4AlphaParam.letA] ++ List.replicate k Sec4AlphaParam.letA from rfl,
          dualAct_append_word, ((sec4_fromBlocks_act_letA inst).2 p1 x1 rest p0).2]
        change dualAct (sec4Aut inst) (fromBlocks rest p1 ++ List.replicate (1 + p0.length) (sec4IdE inst)) _ =
          fromBlocks (rest.drop k) (blockTailAfter k rest p1) ++
            List.replicate ((1 + p0.length) + blockRemovalExp k rest p1) (sec4IdE inst)
        rw [dualAct_append, (sec4_idE_rep_act inst _ _).1, (sec4_idE_rep_act inst _ _).2,
          ih rest p1 hk, List.append_assoc, sec4_idE_rep_add,
          Nat.add_comm (1 + p0.length) (blockRemovalExp k rest p1)]

/-- Helper: dropping `n - (k + 1)` elements exposes `w[n - 1 - k]` at the head. -/
private theorem list_drop_sub_one_cons {A : Type} (w : List A) (k : Nat) (hk : k < w.length)
    (x : A) (hx : w[w.length - 1 - k]? = some x) :
    x :: w.drop (w.length - k) = w.drop (w.length - (k + 1)) := by
  have hlt : w.length - 1 - k < w.length := by omega
  have hget : w[w.length - 1 - k] = x := by
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hx
    exact hx
  have heq : w.length - (k + 1) = w.length - 1 - k := by omega
  have hsucc : w.length - k = w.length - 1 - k + 1 := by omega
  rw [heq, hsucc, <- hget, <- List.drop_eq_getElem_cons]

/-- State sequence `L(w)` in `List (Sec4State inst)`. -/
def lHomStates (inst : EPCPInstance) (w : List (Fin inst.numIndices)) : List (Sec4State inst) :=
  (lHom inst w).map Sec4State.rhat

/-- Mapping over `List.replicate` distributes cleanly. -/
private theorem list_map_replicate {A B : Type} (f : A -> B) (n : Nat) (x : A) :
    (List.replicate n x).map f = List.replicate n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.map_cons, ih, List.replicate_succ]
private def abStart (inst : EPCPInstance) : Bool -> Sec4Alpha inst
  | false => Sec4AlphaParam.alpha0 | true => Sec4AlphaParam.beta0
private def abEnd (inst : EPCPInstance) : Bool -> Sec4Alpha inst
  | false => Sec4AlphaParam.alphaL | true => Sec4AlphaParam.betaL
private def abMid (inst : EPCPInstance) : Bool -> Fin inst.numIndices -> Fin (inst.padLen - 1) -> Sec4Alpha inst
  | false, i, ell => Sec4AlphaParam.alphaMid i ell
  | true, i, ell => Sec4AlphaParam.betaMid i ell
private def abWord (inst : EPCPInstance) : Bool -> Fin inst.numIndices -> List (RHat inst)
  | false, i => liftPhiWord inst i | true, i => liftPsiWord inst i
private def abRevAt (inst : EPCPInstance) : Bool -> Fin inst.numIndices -> Nat -> RHat inst
  | false, i, k => phiRevAt inst i k | true, i, k => psiRevAt inst i k
private theorem abWord_len_rev (inst : EPCPInstance) (b : Bool) (i : Fin inst.numIndices) :
    (abWord inst b i).length = inst.padLen /\
      forall k, k < inst.padLen -> (abWord inst b i)[inst.padLen - 1 - k]? = some (abRevAt inst b i k) := by
  have hw : (abWord inst b i).length = inst.padLen := by
    cases b; exact liftPhiWord_length inst i; exact liftPsiWord_length inst i
  refine And.intro hw fun k hk => ?_
  cases b <;> dsimp only [abWord, abRevAt, phiRevAt, psiRevAt]
  . rw [List.getElem?_eq_getElem (by rw [liftPhiWord_length]; omega)]
  . rw [List.getElem?_eq_getElem (by rw [liftPsiWord_length]; omega)]
private theorem sec4_ab_loop (inst : EPCPInstance) (b : Bool) (i : Fin inst.numIndices)
    (c0 : Sec4Alpha inst) (hc0 : c0 = abStart inst b \/ c0 = abEnd inst b)
    (m : Nat) (hm : m < inst.padLen - 1) :
    actWord (sec4Aut inst) (List.replicate (m + 1) (Sec4State.rhat (some (Sum.inr i)))) [c0] =
      [abMid inst b i (Fin.mk m hm)] /\
    dualAct (sec4Aut inst) (List.replicate (m + 1) (Sec4State.rhat (some (Sum.inr i)))) [c0] =
      ((abWord inst b i).drop (inst.padLen - (m + 1))).map Sec4State.rhat := by
  have hab := abWord_len_rev inst b i; have hwlen := hab.1; have hrev := hab.2
  induction m with
  | zero =>
    have hact : actWord (sec4Aut inst) [Sec4State.rhat (some (Sum.inr i))] [c0] =
        [abMid inst b i (Fin.mk 0 hm)] /\ dualAct (sec4Aut inst) [Sec4State.rhat (some (Sum.inr i))] [c0] =
          [Sec4State.rhat (abRevAt inst b i 0)] := by
      cases b <;> rcases hc0 with rfl | rfl <;> exact And.intro rfl rfl
    refine And.intro hact.1 ?_; rw [List.replicate_one, hact.2]
    have hdrop := list_drop_sub_one_cons (abWord inst b i) 0 (by rw [hwlen]; have hL := inst.hPadLen; omega)
      (abRevAt inst b i 0) (by rw [hwlen]; exact hrev 0 (by have hL := inst.hPadLen; omega))
    rw [hwlen, Nat.sub_zero, List.drop_eq_nil_of_le (by rw [hwlen]; exact Nat.le_refl _)] at hdrop
    rw [<- hdrop]; rfl
  | succ k ih =>
    have hk : k < inst.padLen - 1 := by omega
    have ihk := ih hk
    rw [List.replicate_succ, <- List.singleton_append, actWord_append, dualAct_append, ihk.1, ihk.2]
    have hstep : actWord (sec4Aut inst) [Sec4State.rhat (some (Sum.inr i))] [abMid inst b i (Fin.mk k hk)] =
        [abMid inst b i (Fin.mk (k + 1) hm)] /\
      dualAct (sec4Aut inst) [Sec4State.rhat (some (Sum.inr i))] [abMid inst b i (Fin.mk k hk)] =
        [Sec4State.rhat (abRevAt inst b i (k + 1))] := by
      cases b <;> dsimp only [actWord, dualAct, stateAct, stateDual, sec4Aut, abMid, abRevAt] <;>
        simp only [ite_true, eq_true hm, dite_true] <;> exact And.intro trivial trivial
    refine And.intro hstep.1 ?_; rw [hstep.2, List.singleton_append, <- List.map_cons]; congr 1
    have hdrop := list_drop_sub_one_cons (abWord inst b i) (k + 1) (by rw [hwlen]; omega)
      (abRevAt inst b i (k + 1)) (by rw [hwlen]; exact hrev (k + 1) (by omega))
    rw [hwlen] at hdrop; exact hdrop
private theorem sec4_fact4_6_gen (inst : EPCPInstance) (b : Bool) (i : Fin inst.numIndices)
    (c0 : Sec4Alpha inst) (hc0 : c0 = abStart inst b \/ c0 = abEnd inst b) :
    actWord (sec4Aut inst) (lHomStates inst [i]) [c0] = [abEnd inst b] /\
      dualAct (sec4Aut inst) (lHomStates inst [i]) [c0] = (abWord inst b i).map Sec4State.rhat := by
  have hL := inst.hPadLen; have hm : inst.padLen - 2 < inst.padLen - 1 := by omega
  have hsub1 : inst.padLen - ((inst.padLen - 2) + 1) = 1 := by omega
  have hl1 : lHomStates inst [i] = [Sec4State.rhat (some (Sum.inr i))] ++
      List.replicate ((inst.padLen - 2) + 1) (Sec4State.rhat (some (Sum.inr i))) := by
    simp only [lHomStates, lHom, List.flatMap_cons, List.flatMap_nil, List.append_nil, list_map_replicate]
    rw [show inst.padLen = (inst.padLen - 2) + 1 + 1 from by omega, List.replicate_succ]; rfl
  have hloop := sec4_ab_loop inst b i c0 hc0 (inst.padLen - 2) hm
  rw [hl1, actWord_append, dualAct_append, hloop.1, hloop.2, hsub1]
  have hnot : Not ((inst.padLen - 2) + 1 < inst.padLen - 1) := by omega
  have hfin : actWord (sec4Aut inst) [Sec4State.rhat (some (Sum.inr i))]
      [abMid inst b i (Fin.mk (inst.padLen - 2) hm)] = [abEnd inst b] /\
    dualAct (sec4Aut inst) [Sec4State.rhat (some (Sum.inr i))] [abMid inst b i (Fin.mk (inst.padLen - 2) hm)] =
      [Sec4State.rhat (abRevAt inst b i ((inst.padLen - 2) + 1))] := by
    cases b <;> dsimp only [actWord, dualAct, stateAct, stateDual, sec4Aut, abMid, abEnd, abRevAt] <;>
      simp only [ite_true, eq_false hnot, dite_false] <;> exact And.intro trivial trivial
  refine And.intro hfin.1 ?_; rw [hfin.2, List.singleton_append, <- List.map_cons]; congr 1
  have hab := abWord_len_rev inst b i; have hwlen := hab.1; have hrev := hab.2
  have hdrop := list_drop_sub_one_cons (abWord inst b i) ((inst.padLen - 2) + 1)
    (by rw [hwlen]; omega) _ (by rw [hwlen]; exact hrev _ (by omega))
  rw [hwlen, hsub1, show inst.padLen - ((inst.padLen - 2) + 1 + 1) = 0 from by omega, List.drop_zero] at hdrop
  exact hdrop

/-- Fact 4.6: `L(i) = i^L` maps `alpha0`/`alphaL` to `alphaL` with dual `phi(i)`, and maps
`beta0`/`betaL` to `betaL` with dual `psi(i)`. -/
theorem sec4_fact4_6 (inst : EPCPInstance) (i : Fin inst.numIndices) :
    (forall c0, (c0 = Sec4AlphaParam.alpha0 \/ c0 = Sec4AlphaParam.alphaL) ->
      actWord (sec4Aut inst) (lHomStates inst [i]) [c0] = [Sec4AlphaParam.alphaL] /\
      dualAct (sec4Aut inst) (lHomStates inst [i]) [c0] = (liftPhiWord inst i).map Sec4State.rhat) /\
    (forall c0, (c0 = Sec4AlphaParam.beta0 \/ c0 = Sec4AlphaParam.betaL) ->
      actWord (sec4Aut inst) (lHomStates inst [i]) [c0] = [Sec4AlphaParam.betaL] /\
      dualAct (sec4Aut inst) (lHomStates inst [i]) [c0] = (liftPsiWord inst i).map Sec4State.rhat) :=
  And.intro (sec4_fact4_6_gen inst false i) (sec4_fact4_6_gen inst true i)

/-- `lHomStates` distributes over word concatenation. -/
theorem sec4_lHomStates_append (inst : EPCPInstance) (u v : List (Fin inst.numIndices)) :
    lHomStates inst (u ++ v) = lHomStates inst u ++ lHomStates inst v := by
  simp only [lHomStates, lHom, List.flatMap_append, List.map_append]
private theorem sec4_lHom_act_gen (inst : EPCPInstance) (b : Bool) (w : NEWord (Fin inst.numIndices)) :
    forall c0 : Sec4Alpha inst, (c0 = abStart inst b \/ c0 = abEnd inst b) ->
      actWord (sec4Aut inst) (lHomStates inst w.toList) [c0] = [abEnd inst b] /\
      dualAct (sec4Aut inst) (lHomStates inst w.toList) [c0] =
        (w.toList.flatMap (abWord inst b)).map Sec4State.rhat := by
  cases w with | mk w0 wRest =>
    have hgen : forall (xs : List (Fin inst.numIndices)) (x0 : Fin inst.numIndices) (c0 : Sec4Alpha inst),
        (c0 = abStart inst b \/ c0 = abEnd inst b) ->
        actWord (sec4Aut inst) (lHomStates inst (x0 :: xs)) [c0] = [abEnd inst b] /\
        dualAct (sec4Aut inst) (lHomStates inst (x0 :: xs)) [c0] =
          ((x0 :: xs).flatMap (abWord inst b)).map Sec4State.rhat := by
      intro xs; induction xs with
      | nil => intro x0 c0 hc0
               simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using
                 sec4_fact4_6_gen inst b x0 c0 hc0
      | cons x1 rest ih =>
        intro x0 c0 hc0; rw [show x0 :: x1 :: rest = [x0] ++ (x1 :: rest) from rfl,
          sec4_lHomStates_append, actWord_append, dualAct_append]
        have iht := ih x1 c0 hc0; have hhd := sec4_fact4_6_gen inst b x0 (abEnd inst b) (Or.inr rfl)
        rw [iht.1, iht.2, hhd.1, hhd.2]
        exact And.intro rfl (by simp only [List.singleton_append, List.flatMap_cons, List.map_append])
    exact hgen wRest w0

/-- Action of `lHomStates inst w` for a non-empty word `w` on `alpha0` or `alphaL`. -/
theorem sec4_lHom_act_alpha (inst : EPCPInstance) (w : NEWord (Fin inst.numIndices)) :
    forall c0 : Sec4Alpha inst, (c0 = Sec4AlphaParam.alpha0 \/ c0 = Sec4AlphaParam.alphaL) ->
      actWord (sec4Aut inst) (lHomStates inst w.toList) [c0] = [Sec4AlphaParam.alphaL] /\
      dualAct (sec4Aut inst) (lHomStates inst w.toList) [c0] =
        (w.toList.flatMap (liftPhiWord inst)).map Sec4State.rhat := sec4_lHom_act_gen inst false w

/-- Action of `lHomStates inst w` for a non-empty word `w` on `beta0` or `betaL`. -/
theorem sec4_lHom_act_beta (inst : EPCPInstance) (w : NEWord (Fin inst.numIndices)) :
    forall c0 : Sec4Alpha inst, (c0 = Sec4AlphaParam.beta0 \/ c0 = Sec4AlphaParam.betaL) ->
      actWord (sec4Aut inst) (lHomStates inst w.toList) [c0] = [Sec4AlphaParam.betaL] /\
      dualAct (sec4Aut inst) (lHomStates inst w.toList) [c0] =
        (w.toList.flatMap (liftPsiWord inst)).map Sec4State.rhat := sec4_lHom_act_gen inst true w
private theorem sec4_sharp_eq_on_other (inst : EPCPInstance) (c : Sec4Alpha inst)
    (hni : Ne c Sec4AlphaParam.iota) (hnb : Ne c Sec4AlphaParam.letB) :
    (sec4Aut inst).out Sec4State.sharp1 c = (sec4Aut inst).out Sec4State.sharp2 c /\
      (sec4Aut inst).next Sec4State.sharp1 c = (sec4Aut inst).next Sec4State.sharp2 c := by
  cases c with
  | iota => exact False.elim (hni rfl) | letB => exact False.elim (hnb rfl)
  | gamma _ | letA | alpha0 | alphaL | beta0 | betaL | fAlpha | fBeta | fBot
  | alphaMid _ _ | betaMid _ _ => exact And.intro rfl rfl

/-- Proposition 4.7: every `ePCP` solution `w` yields `#_1 L(w) #_1 =_T #_1 L(w) #_2`. -/
theorem sec4_prop4_7 (inst : EPCPInstance) (w : NEWord (Fin inst.numIndices))
    (hw : EEquiv inst (w.toList.flatMap (liftPhiWord inst)) (w.toList.flatMap (liftPsiWord inst))) :
    AutEq (sec4Aut inst) ([Sec4State.sharp1] ++ lHomStates inst w.toList ++ [Sec4State.sharp1])
      ([Sec4State.sharp1] ++ lHomStates inst w.toList ++ [Sec4State.sharp2]) := by
  let p : List (Sec4State inst) := [Sec4State.sharp1] ++ lHomStates inst w.toList ++ [Sec4State.sharp1]
  let q : List (Sec4State inst) := [Sec4State.sharp1] ++ lHomStates inst w.toList ++ [Sec4State.sharp2]
  show AutEq (sec4Aut inst) p q; intro u; induction u with
  | nil => simp only [actWord_nil_right]
  | cons c us ih =>
    rw [show c :: us = [c] ++ us from rfl, actWord_append_word, actWord_append_word]
    by_cases hletB : c = Sec4AlphaParam.letB
    . subst hletB; have hpB := sec4_any_act_letB inst p; have hqB := sec4_any_act_letB inst q
      rw [hpB.1, hqB.1, hpB.2, hqB.2, ih]
    . by_cases hiota : c = Sec4AlphaParam.iota
      . subst hiota
        have hpa : actWord (sec4Aut inst) p [Sec4AlphaParam.iota] = [Sec4AlphaParam.fBot] /\
            dualAct (sec4Aut inst) p [Sec4AlphaParam.iota] =
              [sec4IdE inst] ++ (w.toList.flatMap (liftPhiWord inst)).map Sec4State.rhat ++ [sec4IdE inst] := by
          dsimp only [p]; rw [actWord_append, dualAct_append,
            show actWord (sec4Aut inst) [Sec4State.sharp1] [Sec4AlphaParam.iota] = [Sec4AlphaParam.alpha0] from rfl,
            show dualAct (sec4Aut inst) [Sec4State.sharp1] [Sec4AlphaParam.iota] = [sec4IdE inst] from rfl,
            actWord_append, dualAct_append]
          have hlw := sec4_lHom_act_alpha inst w Sec4AlphaParam.alpha0 (Or.inl rfl)
          rw [hlw.1, hlw.2]; exact And.intro rfl rfl
        have hqa : actWord (sec4Aut inst) q [Sec4AlphaParam.iota] = [Sec4AlphaParam.fBot] /\
            dualAct (sec4Aut inst) q [Sec4AlphaParam.iota] =
              [sec4IdE inst] ++ (w.toList.flatMap (liftPsiWord inst)).map Sec4State.rhat ++ [sec4IdE inst] := by
          dsimp only [q]; rw [actWord_append, dualAct_append,
            show actWord (sec4Aut inst) [Sec4State.sharp2] [Sec4AlphaParam.iota] = [Sec4AlphaParam.beta0] from rfl,
            show dualAct (sec4Aut inst) [Sec4State.sharp2] [Sec4AlphaParam.iota] = [sec4IdE inst] from rfl,
            actWord_append, dualAct_append]
          have hlw := sec4_lHom_act_beta inst w Sec4AlphaParam.beta0 (Or.inl rfl)
          rw [hlw.1, hlw.2]; exact And.intro rfl rfl
        rw [hpa.1, hqa.1]
        have heq_dual : AutEq (sec4Aut inst) (dualAct (sec4Aut inst) p [Sec4AlphaParam.iota])
            (dualAct (sec4Aut inst) q [Sec4AlphaParam.iota]) := by
          rw [hpa.2, hqa.2]
          exact autEq_append (autEq_append (autEq_refl _ _) ((sec4_rhat_autEq_iff inst _ _).mpr hw)) (autEq_refl _ _)
        exact congrArg _ (heq_dual us)
      . have hother := sec4_sharp_eq_on_other inst c hiota hletB
        have hsact : actWord (sec4Aut inst) [Sec4State.sharp1] [c] =
            actWord (sec4Aut inst) [Sec4State.sharp2] [c] := by simp only [actWord, stateAct, hother.1]
        have hsdual : dualAct (sec4Aut inst) [Sec4State.sharp1] [c] =
            dualAct (sec4Aut inst) [Sec4State.sharp2] [c] := by simp only [dualAct, actWord, stateDual, hother.2]
        rw [show actWord (sec4Aut inst) p [c] = actWord (sec4Aut inst) q [c] from by
            dsimp only [p, q]; rw [actWord_append _ (_ ++ _) [_], actWord_append _ (_ ++ _) [_], hsact],
          show dualAct (sec4Aut inst) p [c] = dualAct (sec4Aut inst) q [c] from by
            dsimp only [p, q]; rw [dualAct_append _ (_ ++ _) [_], dualAct_append _ (_ ++ _) [_], hsact, hsdual]]

/-- States `#_1` and `#_2` are never `=_{T}`-equivalent because they differ on `iota`. -/
theorem sec4_sharp1_ne_sharp2 (inst : EPCPInstance) :
    Not (AutEq (sec4Aut inst) [Sec4State.sharp1] [Sec4State.sharp2]) := fun h => by
  have hi := h [Sec4AlphaParam.iota]; cases hi

/-- First half of Corollary 4.8: any `ePCP` solution implies `M(T)` is neither left
cancellative nor a free monoid. -/
theorem sec4_cor4_8_not_free (inst : EPCPInstance) (hsol : EPCPHasSolution inst) :
    Not (IsLeftCancellative (AutMonoid (sec4Aut inst))) /\
      Not (IsFreeMonoid (AutMonoid (sec4Aut inst))) := by
  cases hsol with | intro w hw =>
    have hnot_lc : Not (IsLeftCancellative (AutMonoid (sec4Aut inst))) := fun hlc => by
      let mkM : List (Sec4State inst) -> AutMonoid (sec4Aut inst) := Quotient.mk (autMonoidSetoid (sec4Aut inst))
      have hmul : SimpleMonoid.mul (mkM ([Sec4State.sharp1] ++ lHomStates inst w.toList)) (mkM [Sec4State.sharp1]) =
          SimpleMonoid.mul (mkM ([Sec4State.sharp1] ++ lHomStates inst w.toList)) (mkM [Sec4State.sharp2]) :=
        Quotient.sound (by show AutEq (sec4Aut inst) (_ ++ [_]) (_ ++ [_]); exact sec4_prop4_7 inst w hw)
      exact sec4_sharp1_ne_sharp2 inst (Quotient.exact (hlc _ _ _ hmul))
    exact And.intro hnot_lc (fun hfree => hnot_lc (isFreeMonoid_isCancellative hfree).1)

/-! ## Section 4: Compatibility, Proper Length Function `len_e`, and Converse Lemmas -/

/-- State set `Q \ {e}` obtained by omitting `e = rhat none`. -/
abbrev QWithoutE (inst : EPCPInstance) : Type := Sum (BaseR inst) Bool

/-- Embed `Q \ {e}` back into `Sec4State inst`. -/
def qWithoutEToState {inst : EPCPInstance} : QWithoutE inst -> Sec4State inst
  | .inl r => Sec4State.rhat (some r)
  | .inr b => sharpState b

/-- Projection `pi_# : Q* -> (Q \ {e})*` erasing only the identity state `e = rhat none`. -/
def piSharp {inst : EPCPInstance} : List (Sec4State inst) -> List (QWithoutE inst)
  | [] => []
  | .rhat none :: ps => piSharp ps
  | .rhat (some r) :: ps => Sum.inl r :: piSharp ps
  | .sharp1 :: ps => Sum.inr false :: piSharp ps
  | .sharp2 :: ps => Sum.inr true :: piSharp ps

/-- `piSharp` of an `RHat` list equals `(piRHat _).map Sum.inl`. -/
private theorem piSharp_rhat_map {inst : EPCPInstance} (l : List (RHat inst)) :
    piSharp (l.map Sec4State.rhat) = (piRHat l).map Sum.inl := by
  induction l with
  | nil => rfl
  | cons r rs ih => cases r <;> simp only [List.map_cons, piSharp, piRHat, List.filterMap_cons, id_eq, ih]

/-- `piSharp` distributes over list concatenation. -/
theorem piSharp_append {inst : EPCPInstance} (p q : List (Sec4State inst)) :
    piSharp (p ++ q) = piSharp p ++ piSharp q := by
  induction p with
  | nil => rfl
  | cons s ps ih =>
    cases s with
    | rhat r =>
      cases r with
      | none => simp only [List.cons_append, piSharp, ih]
      | some r0 => simp only [List.cons_append, piSharp, ih, List.cons_append]
    | sharp1 => simp only [List.cons_append, piSharp, ih, List.cons_append]
    | sharp2 => simp only [List.cons_append, piSharp, ih, List.cons_append]

/-- Every state word `p` is `=_{T}`-equivalent to `(piSharp p).map qWithoutEToState`. -/
theorem sec4_autEq_piSharp (inst : EPCPInstance) (p : List (Sec4State inst)) :
    AutEq (sec4Aut inst) p ((piSharp p).map qWithoutEToState) := by
  induction p with
  | nil => exact autEq_refl _ _
  | cons s ps ih => cases s with
    | rhat r => cases r with
      | none => simp only [piSharp]; exact fun u => by
                  change actWord (sec4Aut inst) (sec4IdE inst :: ps) u = _
                  rw [(sec4_idE_actsAsIdentity inst).actWord_cons, ih u]
      | some r0 => simp only [piSharp, List.map_cons, qWithoutEToState]; exact autEq_append (autEq_refl _ [_]) ih
    | sharp1 => simp only [piSharp, List.map_cons, qWithoutEToState, sharpState, Bool.false_eq_true, ite_false]
                exact autEq_append (autEq_refl _ [Sec4State.sharp1]) ih
    | sharp2 => simp only [piSharp, List.map_cons, qWithoutEToState, sharpState, ite_true]
                exact autEq_append (autEq_refl _ [Sec4State.sharp2]) ih

/-- Fact 4.11 (strong unconditional form): identical `pi_#` images always imply `=_{T}`. -/
theorem sec4_fact4_11_of_piSharp_eq (inst : EPCPInstance) (p q : List (Sec4State inst))
    (h : piSharp p = piSharp q) : AutEq (sec4Aut inst) p q := by
  have hp := sec4_autEq_piSharp inst p; rw [h] at hp; exact autEq_trans hp (autEq_symm (sec4_autEq_piSharp inst q))

/-- Compatibility relation `p ~ q`: equal number of `#`-blocks and identical `pi` images on the
corresponding `R^` blocks (`mu = 0` tail `p_0` plus all `#`-blocks `p_1 .. p_s`). -/
def Sec4Compatible {inst : EPCPInstance} (p q : List (Sec4State inst)) : Prop :=
  let dp := toBlocks p; let dq := toBlocks q
  dp.1.length = dq.1.length /\ piRHat dp.2 = piRHat dq.2 /\
    dp.1.map (fun a => piRHat a.1) = dq.1.map (fun b => piRHat b.1)

/-- `piS` of `fromBlocks` decomposes blockwise via `piRHat`. -/
theorem sec4_piS_fromBlocks_cons {inst : EPCPInstance} (p1 : List (RHat inst)) (x1 : Bool)
    (rest : List (Prod (List (RHat inst)) Bool)) (p0 : List (RHat inst)) :
    piS (fromBlocks (Prod.mk p1 x1 :: rest) p0) = piS (fromBlocks rest p1) ++ piRHat p0 := by
  have hpiS_app : forall a b : List (Sec4State inst), piS (a ++ b) = piS a ++ piS b := by
    intro a b; induction a with | nil => rfl | cons s as ih => cases s with
      | rhat r => cases r <;> simp only [List.cons_append, piS, ih]
      | sharp1 | sharp2 => simp only [List.cons_append, piS, ih]
  have hs : piS [(sharpState x1 : Sec4State inst)] = [] := by cases x1 <;> rfl
  simp only [fromBlocks]; rw [hpiS_app, hpiS_app, piS_rhat_map, hs, List.append_nil]
private theorem sec4_fromBlocks_act_replicate_letA (inst : EPCPInstance) :
    forall (k : Nat) (b : List (Prod (List (RHat inst)) Bool)) (p0 : List (RHat inst)),
      actWord (sec4Aut inst) (fromBlocks b p0) (List.replicate (k + 1) Sec4AlphaParam.letA) =
        if k < b.length then List.replicate (k + 1) Sec4AlphaParam.letB
        else List.replicate b.length Sec4AlphaParam.letB ++ List.replicate (k + 1 - b.length) Sec4AlphaParam.letA := by
  intro k; induction k with
  | zero =>
    intro b p0; cases b with
    | nil => simp only [List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.replicate_zero,
        List.nil_append]; exact ((sec4_fromBlocks_act_letA inst).1 p0).1
    | cons hd rest => cases hd with | mk p1 x1 =>
      simp only [List.length_cons, Nat.zero_lt_succ, ite_true]
      exact ((sec4_fromBlocks_act_letA inst).2 p1 x1 rest p0).1
  | succ k ih =>
    intro b p0; rw [show List.replicate (k + 1 + 1) (Sec4AlphaParam.letA : Sec4Alpha inst) =
        [Sec4AlphaParam.letA] ++ List.replicate (k + 1) Sec4AlphaParam.letA from rfl, actWord_append_word]
    cases b with
    | nil => have ha := (sec4_fromBlocks_act_letA inst).1 p0; rw [ha.1, ha.2, (sec4_idE_rep_act inst _ _).1]
             simp only [List.length_nil, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.replicate_zero,
               List.nil_append, List.singleton_append, List.replicate_succ]
    | cons hd rest => cases hd with | mk p1 x1 =>
      have ha := (sec4_fromBlocks_act_letA inst).2 p1 x1 rest p0
      rw [ha.1, ha.2, actWord_append, (sec4_idE_rep_act inst _ _).1, ih rest p1]
      by_cases hk : k < rest.length
      . simp only [eq_true hk, eq_true (by simp [hk] : k + 1 < (Prod.mk p1 x1 :: rest).length), ite_true]; rfl
      . have hk1 : Not (k + 1 < (Prod.mk p1 x1 :: rest).length) := by simp [hk]
        simp only [eq_false hk, eq_false hk1, ite_false]
        have hsub : k + 1 + 1 - (Prod.mk p1 x1 :: rest).length = k + 1 - rest.length := by
          simp only [List.length_cons]; omega
        rw [hsub, List.length_cons, <- List.append_assoc,
          show ([Sec4AlphaParam.letB] : List (Sec4Alpha inst)) ++ List.replicate rest.length Sec4AlphaParam.letB =
            List.replicate (rest.length + 1) Sec4AlphaParam.letB from by rw [List.replicate_succ]; rfl]

/-- Lemma 4.10: any `=_{T}`-equivalent state sequences are compatible. -/
theorem sec4_lem4_10_compatible (inst : EPCPInstance) (p q : List (Sec4State inst))
    (h : AutEq (sec4Aut inst) p q) : Sec4Compatible p q := by
  have hp : p = fromBlocks (toBlocks p).1 (toBlocks p).2 := (fromBlocks_toBlocks p).symm
  have hq : q = fromBlocks (toBlocks q).1 (toBlocks q).2 := (fromBlocks_toBlocks q).symm
  dsimp only [Sec4Compatible]
  suffices hblocks : forall (bp bq : List (Prod (List (RHat inst)) Bool)) (p0 q0 : List (RHat inst)),
      AutEq (sec4Aut inst) (fromBlocks bp p0) (fromBlocks bq q0) -> bp.length = bq.length /\
        piRHat p0 = piRHat q0 /\ bp.map (fun a => piRHat a.1) = bq.map (fun b => piRHat b.1) by
    rw [hp, hq] at h; exact hblocks (toBlocks p).1 (toBlocks q).1 (toBlocks p).2 (toBlocks q).2 h
  intro bp bq p0 q0 hbpq
  have hle : forall (b1 b2 : List (Prod (List (RHat inst)) Bool)) (r1 r2 : List (RHat inst)),
      AutEq (sec4Aut inst) (fromBlocks b1 r1) (fromBlocks b2 r2) -> b1.length <= b2.length := fun b1 b2 r1 r2 heq =>
    Classical.byContradiction fun hgt => by
      have hact := heq (List.replicate (b2.length + 1) Sec4AlphaParam.letA)
      rw [sec4_fromBlocks_act_replicate_letA, sec4_fromBlocks_act_replicate_letA] at hact
      simp only [eq_true (Nat.lt_of_not_ge hgt), eq_false (Nat.lt_irrefl b2.length), ite_true, ite_false,
        show b2.length + 1 - b2.length = 1 from by omega] at hact
      have hget := congrArg (fun l : List (Sec4Alpha inst) => l[b2.length]?) hact
      have hrhs : (List.replicate b2.length (Sec4AlphaParam.letB : Sec4Alpha inst) ++
            List.replicate 1 Sec4AlphaParam.letA)[b2.length]? = some Sec4AlphaParam.letA := by
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
      rw [show (List.replicate (b2.length + 1) (Sec4AlphaParam.letB : Sec4Alpha inst))[b2.length]? =
          some Sec4AlphaParam.letB from by simp, hrhs] at hget; cases hget
  have hlen : bp.length = bq.length := Nat.le_antisymm (hle bp bq p0 q0 hbpq) (hle bq bp q0 p0 (autEq_symm hbpq))
  refine And.intro hlen ?_; clear hp hq h hle
  induction bp generalizing bq p0 q0 with
  | nil => cases bq with
    | nil => refine And.intro ?_ rfl
             have hpis := sec4_piS_eq_of_autEq inst hbpq; simp only [fromBlocks, piS_rhat_map] at hpis; exact hpis
    | cons _ _ => cases hlen
  | cons a1 rest_p ih => cases bq with | nil => cases hlen | cons b1 rest_q =>
    cases a1 with | mk p1 x1 => cases b1 with | mk q1 y1 =>
      have hdual := autEq_dualAct hbpq [Sec4AlphaParam.letA]
      rw [((sec4_fromBlocks_act_letA inst).2 p1 x1 rest_p p0).2,
        ((sec4_fromBlocks_act_letA inst).2 q1 y1 rest_q q0).2] at hdual
      have hrest_eq := sec4_idE_rep_strip inst (fromBlocks rest_p p1) (fromBlocks rest_q q1)
        0 (1 + p0.length) 0 (1 + q0.length) hdual
      have ih_res := ih rest_q p1 q1 hrest_eq (Nat.succ.inj hlen)
      have hpis := sec4_piS_eq_of_autEq inst hbpq
      rw [sec4_piS_fromBlocks_cons, sec4_piS_fromBlocks_cons, sec4_piS_eq_of_autEq inst hrest_eq] at hpis
      exact And.intro (List.append_cancel_left hpis) (by simp only [List.map_cons, ih_res.1, ih_res.2])

/-- `Sec4Compatible` preserves `(piSharp _).length`. -/
theorem sec4_compatible_piSharp_length (inst : EPCPInstance) (p q : List (Sec4State inst))
    (hc : Sec4Compatible p q) : (piSharp p).length = (piSharp q).length := by
  have hpiS : forall (b : List (Prod (List (RHat inst)) Bool)) (p0 : List (RHat inst)),
      (piSharp (fromBlocks b p0)).length =
        b.length + (piRHat p0).length + (b.map (fun x => (piRHat x.1).length)).sum := by
    intro b; induction b with
    | nil => intro p0; simp only [fromBlocks, piSharp_rhat_map, List.length_map, List.length_nil,
        List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]
    | cons a rest ih => cases a with | mk p1 x1 =>
      intro p0; have hslen : (piSharp [(sharpState x1 : Sec4State inst)]).length = 1 := by cases x1 <;> rfl
      simp only [fromBlocks, piSharp_append, List.length_append, hslen, piSharp_rhat_map,
        List.length_map, ih p1, List.length_cons, List.map_cons, List.sum_cons]; omega
  rw [<- fromBlocks_toBlocks p, <- fromBlocks_toBlocks q, hpiS, hpiS]
  dsimp only [Sec4Compatible] at hc
  have hsum : ((toBlocks p).1.map (fun x => (piRHat x.1).length)).sum =
      ((toBlocks q).1.map (fun x => (piRHat x.1).length)).sum := by
    simpa only [List.map_map, Function.comp_def] using congrArg List.sum (congrArg (List.map List.length) hc.2.2)
  rw [hc.1, hc.2.1, hsum]

/-- Proposition 4.11: `len_e(p) := |pi_#(p)|` gives an explicit proper length function on
`AutMonoid (sec4Aut inst)` (accounting for the `mu = 0` tail length `|p_0|`). -/
def sec4_properLengthFn (inst : EPCPInstance) : ProperLengthFn (AutMonoid (sec4Aut inst)) where
  fn := Quotient.lift (fun p => (piSharp p).length) (fun _ _ h => by
    change AutEq (sec4Aut inst) _ _ at h
    exact sec4_compatible_piSharp_length inst _ _ (sec4_lem4_10_compatible inst _ _ h))
  map_one := rfl
  map_mul x y := Quotient.inductionOn x (fun p => Quotient.inductionOn y (fun q => by
    show (piSharp (p ++ q)).length = (piSharp p).length + (piSharp q).length
    rw [piSharp_append, List.length_append]))
  eq_one_of_zero x := Quotient.inductionOn x (fun p hp => Quotient.sound (by
    have hnil : piSharp p = [] := List.length_eq_zero_iff.mp hp
    have heq := sec4_autEq_piSharp inst p; rw [hnil] at heq; exact heq))

/-- Wrapper yielding `HasProperLengthFn (AutMonoid (sec4Aut inst))`. -/
theorem sec4_hasProperLengthFn (inst : EPCPInstance) :
    HasProperLengthFn (AutMonoid (sec4Aut inst)) := Nonempty.intro (sec4_properLengthFn inst)

/-- Corollary 4.8 (full): any `ePCP` solution implies `M(T)` is not left cancellative, not
free, and not equidivisible. -/
theorem sec4_cor4_8 (inst : EPCPInstance) (hsol : EPCPHasSolution inst) :
    Not (IsLeftCancellative (AutMonoid (sec4Aut inst))) /\
      Not (IsFreeMonoid (AutMonoid (sec4Aut inst))) /\
      Not (IsEquidivisibleMonoid (AutMonoid (sec4Aut inst))) := by
  have hnf := sec4_cor4_8_not_free inst hsol
  exact And.intro hnf.1 (And.intro hnf.2 fun heq => hnf.2 ((levi_lemma_iff _).mpr
    (And.intro heq (sec4_hasProperLengthFn inst))))

/-- Fact 4.11: compatibility together with `pi_#(p) = pi_#(q)` (indeed `pi_#(p) = pi_#(q)` alone)
implies `p =_T q`. -/
theorem sec4_fact4_11 (inst : EPCPInstance) (p q : List (Sec4State inst))
    (_ : Sec4Compatible p q) (hpi : piSharp p = piSharp q) : AutEq (sec4Aut inst) p q :=
  sec4_fact4_11_of_piSharp_eq inst p q hpi

/-- Lemma 4.12 (lifting direction): if `AutEq` preserves `piSharp`, then `piSharp` induces a
`MonoidIso` from `AutMonoid (sec4Aut inst)` to `(Q \ {e})*`. -/
def sec4_lem4_12_piPrime_lift (inst : EPCPInstance)
    (hinv : forall p q : List (Sec4State inst), AutEq (sec4Aut inst) p q -> piSharp p = piSharp q) :
    MonoidIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst)) where
  toFun := Quotient.lift piSharp (fun p q h => by change AutEq (sec4Aut inst) p q at h; exact hinv p q h)
  invFun w := Quotient.mk (autMonoidSetoid (sec4Aut inst)) (w.map qWithoutEToState)
  left_inv x := Quotient.inductionOn x (fun p => Quotient.sound (by
    show AutEq (sec4Aut inst) ((piSharp p).map qWithoutEToState) p; exact autEq_symm (sec4_autEq_piSharp inst p)))
  right_inv w := by
    change piSharp (w.map qWithoutEToState) = w
    induction w with
    | nil => rfl
    | cons a as ih => cases a with
      | inl r => simp only [List.map_cons, qWithoutEToState, piSharp, ih]
      | inr b => cases b <;> simp only [List.map_cons, qWithoutEToState, sharpState,
          Bool.false_eq_true, ite_false, ite_true, piSharp, ih]
  map_one := rfl
  map_mul x y := Quotient.inductionOn x (fun p => Quotient.inductionOn y (fun q => by
    show piSharp (p ++ q) = piSharp p ++ piSharp q; exact piSharp_append p q))

/-! ## Section 5: Repaired Lemma 4.13, Unified 6-Way Equivalence, and Homomorphism Extension -/
private theorem sec4_list_split_last {A : Type} (u : List A) (hpos : 0 < u.length) :
    exists v : List A, exists z : A, u = v ++ [z] := by
  induction u with
  | nil => cases hpos
  | cons a as ih => cases as with
    | nil => exact Exists.intro [] (Exists.intro a rfl)
    | cons _ _ => cases ih (by simp) with | intro v hv => cases hv with | intro z hz =>
      exact Exists.intro (a :: v) (Exists.intro z (by rw [hz]; rfl))

/-- Stripping `e` from an `RHat` sequence preserves `actWord` on singletons and `AutEq` of
`dualAct` on singletons. -/
theorem sec4_rhat_strip_e_act_dual (inst : EPCPInstance) (l : List (RHat inst)) (c : Sec4Alpha inst) :
    actWord (sec4Aut inst) (l.map Sec4State.rhat) [c] =
      actWord (sec4Aut inst) ((piRHat l).map (fun x => Sec4State.rhat (some x))) [c] /\
    AutEq (sec4Aut inst) (dualAct (sec4Aut inst) (l.map Sec4State.rhat) [c])
      (dualAct (sec4Aut inst) ((piRHat l).map (fun x => Sec4State.rhat (some x))) [c]) := by
  induction l with
  | nil => exact And.intro rfl (autEq_refl _ _)
  | cons r rs ih => cases r with
    | none =>
      rw [List.map_cons, show piRHat (none :: rs) = piRHat rs from rfl]
      refine And.intro (by change actWord (sec4Aut inst) (sec4IdE inst :: rs.map Sec4State.rhat) [c] = _
                           rw [(sec4_idE_actsAsIdentity inst).actWord_cons, ih.1]) ?_
      have hec : dualAct (sec4Aut inst) (sec4IdE inst :: rs.map Sec4State.rhat) [c] =
          sec4IdE inst :: dualAct (sec4Aut inst) (rs.map Sec4State.rhat) [c] := by
        simp only [dualAct]
        exact congrArg (fun q => q :: _) (congrArg Prod.snd ((sec4_idE_actsAsIdentity inst).stateAct_eq _))
      change AutEq (sec4Aut inst) (dualAct (sec4Aut inst) (sec4IdE inst :: rs.map Sec4State.rhat) [c]) _
      rw [hec]; exact fun u => by rw [(sec4_idE_actsAsIdentity inst).actWord_cons _ u]; exact ih.2 u
    | some r0 =>
      rw [List.map_cons, show piRHat (some r0 :: rs) = r0 :: piRHat rs from rfl, List.map_cons]
      refine And.intro (by simp only [actWord, ih.1]) ?_
      simp only [dualAct, ih.1]
      rw [<- List.singleton_append (l := dualAct (sec4Aut inst) (rs.map Sec4State.rhat) [c]),
        <- List.singleton_append (l := dualAct (sec4Aut inst) ((piRHat rs).map (fun x => Sec4State.rhat (some x))) [c])]
      exact autEq_append (autEq_refl _ _) ih.2
private def IsAlphaStrict {inst : EPCPInstance} : Sec4Alpha inst -> Prop
  | .alpha0 | .alphaMid _ _ | .fAlpha => True | _ => False
private def IsBetaStrict {inst : EPCPInstance} : Sec4Alpha inst -> Prop
  | .beta0 | .betaMid _ _ | .fBeta => True | _ => False
private def IsAlphaOrL {inst : EPCPInstance} (c : Sec4Alpha inst) : Prop :=
  IsAlphaStrict c \/ c = Sec4AlphaParam.alphaL
private def IsBetaOrL {inst : EPCPInstance} (c : Sec4Alpha inst) : Prop :=
  IsBetaStrict c \/ c = Sec4AlphaParam.betaL
private theorem sec4_alphaOrL_disjoint_betaOrL {inst : EPCPInstance} {c : Sec4Alpha inst}
    (ha : IsAlphaOrL c) (hb : IsBetaOrL c) : False := by
  rcases ha with h1 | rfl <;> rcases hb with h2 | h2
  . cases c <;> simp only [IsAlphaStrict, IsBetaStrict] at h1 h2 <;> first | cases h1 | cases h2
  . rw [h2] at h1; cases h1
  . cases h2
  . cases h2
private theorem sec4_absorbing_singletons (inst : EPCPInstance) (p : List (Sec4State inst)) :
    actWord (sec4Aut inst) p [Sec4AlphaParam.fAlpha] = [Sec4AlphaParam.fAlpha] /\
    actWord (sec4Aut inst) p [Sec4AlphaParam.fBeta] = [Sec4AlphaParam.fBeta] /\
    actWord (sec4Aut inst) p [Sec4AlphaParam.fBot] = [Sec4AlphaParam.fBot] /\
    dualAct (sec4Aut inst) p [Sec4AlphaParam.fBot] = List.replicate p.length (sec4IdE inst) := by
  induction p with
  | nil => exact And.intro rfl (And.intro rfl (And.intro rfl rfl))
  | cons q ps ih =>
    have hq : stateAct (sec4Aut inst) q [Sec4AlphaParam.fAlpha] = [Sec4AlphaParam.fAlpha] /\
        stateAct (sec4Aut inst) q [Sec4AlphaParam.fBeta] = [Sec4AlphaParam.fBeta] /\
        stateAct (sec4Aut inst) q [Sec4AlphaParam.fBot] = [Sec4AlphaParam.fBot] /\
        stateDual (sec4Aut inst) q [Sec4AlphaParam.fBot] = sec4IdE inst := by
      cases q with
      | rhat r => cases r with | none => repeat constructor | some r0 => cases r0 <;> repeat constructor
      | sharp1 | sharp2 => repeat constructor
    exact And.intro (by simp only [actWord, ih.1, hq.1]) (And.intro (by simp only [actWord, ih.2.1, hq.2.1])
      (And.intro (by simp only [actWord, ih.2.2.1, hq.2.2.1])
        (by simp only [dualAct, ih.2.2.1, ih.2.2.2, List.length_cons, List.replicate_succ, hq.2.2.2])))
private theorem sec4_rhat_step_family (inst : EPCPInstance) (b : Bool) (q : RHat inst)
    (c : Sec4Alpha inst) (hc : if b then IsBetaOrL c else IsAlphaOrL c) :
    exists c', stateAct (sec4Aut inst) (Sec4State.rhat q) [c] = [c'] /\
      (if b then IsBetaOrL c' else IsAlphaOrL c') := by
  cases q with
  | none => exact Exists.intro c (And.intro rfl hc)
  | some r0 => cases r0 with
    | inl _ =>
      cases b
      . simp only [Bool.false_eq_true, ite_false] at hc; simp only [Bool.false_eq_true, ite_false]
        cases c <;> try (rcases hc with h | h <;> cases h)
        all_goals exact Exists.intro Sec4AlphaParam.fAlpha (And.intro rfl (Or.inl trivial))
      . simp only [ite_true] at hc; simp only [ite_true]
        cases c <;> try (rcases hc with h | h <;> cases h)
        all_goals exact Exists.intro Sec4AlphaParam.fBeta (And.intro rfl (Or.inl trivial))
    | inr i =>
      cases b
      . simp only [Bool.false_eq_true, ite_false] at hc; simp only [Bool.false_eq_true, ite_false]
        cases c with
        | alpha0 | alphaL => exact Exists.intro (Sec4AlphaParam.alphaMid i
            (Fin.mk 0 (Nat.sub_pos_of_lt inst.hPadLen))) (And.intro rfl (Or.inl trivial))
        | alphaMid j ell =>
          by_cases hji : j = i
          . by_cases hlt : ell.val + 1 < inst.padLen - 1
            . exact Exists.intro (Sec4AlphaParam.alphaMid i (Fin.mk (ell.val + 1) hlt))
                (And.intro (by simp [stateAct, sec4Aut, hji, hlt]) (Or.inl trivial))
            . exact Exists.intro Sec4AlphaParam.alphaL (And.intro (by simp [stateAct, sec4Aut, hji, hlt]) (Or.inr rfl))
          . exact Exists.intro Sec4AlphaParam.fAlpha (And.intro (by simp [stateAct, sec4Aut, hji]) (Or.inl trivial))
        | fAlpha => exact Exists.intro Sec4AlphaParam.fAlpha (And.intro rfl (Or.inl trivial))
        | _ => rcases hc with h | h <;> cases h
      . simp only [ite_true] at hc; simp only [ite_true]
        cases c with
        | beta0 | betaL => exact Exists.intro (Sec4AlphaParam.betaMid i
            (Fin.mk 0 (Nat.sub_pos_of_lt inst.hPadLen))) (And.intro rfl (Or.inl trivial))
        | betaMid j ell =>
          by_cases hji : j = i
          . by_cases hlt : ell.val + 1 < inst.padLen - 1
            . exact Exists.intro (Sec4AlphaParam.betaMid i (Fin.mk (ell.val + 1) hlt))
                (And.intro (by simp [stateAct, sec4Aut, hji, hlt]) (Or.inl trivial))
            . exact Exists.intro Sec4AlphaParam.betaL (And.intro (by simp [stateAct, sec4Aut, hji, hlt]) (Or.inr rfl))
          . exact Exists.intro Sec4AlphaParam.fBeta (And.intro (by simp [stateAct, sec4Aut, hji]) (Or.inl trivial))
        | fBeta => exact Exists.intro Sec4AlphaParam.fBeta (And.intro rfl (Or.inl trivial))
        | _ => rcases hc with h | h <;> cases h
private theorem sec4_rhat_preserve_families (inst : EPCPInstance) (r : List (RHat inst)) :
    actWord (sec4Aut inst) (r.map Sec4State.rhat) [Sec4AlphaParam.iota] = [Sec4AlphaParam.iota] /\
    dualAct (sec4Aut inst) (r.map Sec4State.rhat) [Sec4AlphaParam.iota] = List.replicate r.length (sec4IdE inst) /\
    (forall c, IsAlphaOrL c -> exists c', actWord (sec4Aut inst) (r.map Sec4State.rhat) [c] = [c'] /\ IsAlphaOrL c') /\
    (forall c, IsBetaOrL c -> exists c', actWord (sec4Aut inst) (r.map Sec4State.rhat) [c] = [c'] /\ IsBetaOrL c') := by
  induction r with
  | nil => exact And.intro rfl (And.intro rfl (And.intro
      (fun c hc => Exists.intro c (And.intro rfl hc)) (fun c hc => Exists.intro c (And.intro rfl hc))))
  | cons q qs ih =>
    have hiota : stateAct (sec4Aut inst) (Sec4State.rhat q) [Sec4AlphaParam.iota] = [Sec4AlphaParam.iota] /\
        stateDual (sec4Aut inst) (Sec4State.rhat q) [Sec4AlphaParam.iota] = sec4IdE inst := by
      cases q with | none => exact And.intro rfl rfl | some r0 => cases r0 <;> exact And.intro rfl rfl
    refine And.intro (by simp only [List.map_cons, actWord, ih.1, hiota.1]) (And.intro
      (by simp only [List.map_cons, dualAct, ih.1, ih.2.1, List.length_cons, List.replicate_succ, hiota.2])
      (And.intro (fun c hc => ?_) (fun c hc => ?_)))
    . cases ih.2.2.1 c hc with | intro c0 hc0 =>
        simp only [List.map_cons, actWord, hc0.1]; exact sec4_rhat_step_family inst false q c0 hc0.2
    . cases ih.2.2.2 c hc with | intro c0 hc0 =>
        simp only [List.map_cons, actWord, hc0.1]; exact sec4_rhat_step_family inst true q c0 hc0.2
private theorem sec4_extract_lHom_from_alpha (inst : EPCPInstance) (r : List (BaseR inst))
    (c0 : Sec4Alpha inst) (hc0 : c0 = Sec4AlphaParam.alpha0 \/ c0 = Sec4AlphaParam.alphaL)
    (hact : actWord (sec4Aut inst) (r.map (fun x => Sec4State.rhat (some x))) [c0] = [Sec4AlphaParam.alphaL]) :
    exists w : List (Fin inst.numIndices), r = w.flatMap (fun i => List.replicate inst.padLen (Sum.inr i)) /\
      (c0 = Sec4AlphaParam.alpha0 -> Ne w []) := by
  let subAct (l : List (BaseR inst)) (u : List (Sec4Alpha inst)) :=
    actWord (sec4Aut inst) (l.map (fun x => Sec4State.rhat (some x))) u
  have hsub_app : forall a b u, subAct (a ++ b) u = subAct a (subAct b u) := fun a b u => by
    dsimp only [subAct]; rw [List.map_append, actWord_append]
  have hfA : forall l, subAct l [Sec4AlphaParam.fAlpha] = [Sec4AlphaParam.fAlpha] :=
    fun l => (sec4_absorbing_singletons inst _).1
  have hmidForce : forall (n k : Nat) (hk : k < inst.padLen - 1), n = inst.padLen - 1 - k ->
      forall (i : Fin inst.numIndices) (l : List (BaseR inst)),
      subAct l [Sec4AlphaParam.alphaMid i (Fin.mk k hk)] = [Sec4AlphaParam.alphaL] ->
      exists l0 : List (BaseR inst), l = l0 ++ List.replicate n (Sum.inr i) /\
        subAct l0 [Sec4AlphaParam.alphaL] = [Sec4AlphaParam.alphaL] := by
    intro n; induction n with
    | zero => intro k hk hn; omega
    | succ m ihn =>
      intro k hk hn i l hl
      cases sec4_list_split_last l (by cases l with | nil => cases hl | cons _ _ => exact Nat.succ_pos _) with
      | intro lpre hz => cases hz with | intro z hzl =>
        rw [hzl, hsub_app] at hl
        have hst : z = Sum.inr i /\ subAct [Sum.inr i] [Sec4AlphaParam.alphaMid i (Fin.mk k hk)] =
            if h : k + 1 < inst.padLen - 1 then [Sec4AlphaParam.alphaMid i (Fin.mk (k + 1) h)]
            else [Sec4AlphaParam.alphaL] := by
          cases z with
          | inl _ => rw [show subAct [Sum.inl _] [Sec4AlphaParam.alphaMid i (Fin.mk k hk)] =
              [Sec4AlphaParam.fAlpha] from rfl, hfA] at hl; cases hl
          | inr j =>
            by_cases hji : j = i
            . subst hji; refine And.intro rfl ?_
              by_cases hlt : k + 1 < inst.padLen - 1
              . simp only [subAct, List.map_singleton, actWord, stateAct, sec4Aut, ite_true, eq_true hlt, dite_true]
              . simp only [subAct, List.map_singleton, actWord, stateAct, sec4Aut, ite_true, eq_false hlt, dite_false]
            . rw [show subAct [Sum.inr j] [Sec4AlphaParam.alphaMid i (Fin.mk k hk)] = [Sec4AlphaParam.fAlpha] from by
                simp only [subAct, List.map_singleton, actWord, stateAct, sec4Aut, eq_false (Ne.symm hji), ite_false],
                hfA] at hl; cases hl
        rw [hst.1] at hzl hl; rw [hst.2] at hl
        by_cases hm0 : m = 0
        . subst hm0; simp only [eq_false (by omega : Not (k + 1 < inst.padLen - 1)), dite_false] at hl
          exact Exists.intro lpre (And.intro hzl hl)
        . have hk1 : k + 1 < inst.padLen - 1 := by omega
          simp only [eq_true hk1, dite_true] at hl
          cases ihn (k + 1) hk1 (by omega) i lpre hl with | intro l0 hl0 =>
            exact Exists.intro l0 (And.intro (by rw [hzl, hl0.1, List.append_assoc, List.replicate_succ']) hl0.2)
  have hstrong : forall (bound : Nat) (r0 : List (BaseR inst)), r0.length <= bound ->
      forall c1 : Sec4Alpha inst, (c1 = Sec4AlphaParam.alpha0 \/ c1 = Sec4AlphaParam.alphaL) ->
      subAct r0 [c1] = [Sec4AlphaParam.alphaL] -> exists w : List (Fin inst.numIndices),
        r0 = w.flatMap (fun i => List.replicate inst.padLen (Sum.inr i)) /\
        (c1 = Sec4AlphaParam.alpha0 -> Ne w []) := by
    intro bound; induction bound with
    | zero => intro r0 hlen c1 hc1 hsub0; have hrnil : r0 = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
              subst hrnil; rcases hc1 with rfl | rfl; cases hsub0; exact Exists.intro [] (And.intro rfl (by simp))
    | succ b ihb =>
      intro r0 hlen c1 hc1 hsub0; cases Nat.eq_zero_or_pos r0.length with
      | inl hz => have hrnil : r0 = [] := List.length_eq_zero_iff.mp hz; subst hrnil
                  rcases hc1 with rfl | rfl; cases hsub0; exact Exists.intro [] (And.intro rfl (by simp))
      | inr hpos =>
        cases sec4_list_split_last r0 hpos with | intro rpre hz => cases hz with | intro z hzl =>
          rw [hzl, hsub_app] at hsub0
          have hstep : exists i : Fin inst.numIndices, z = Sum.inr i /\
              subAct [z] [c1] = [Sec4AlphaParam.alphaMid i (Fin.mk 0 (Nat.sub_pos_of_lt inst.hPadLen))] := by
            cases z with
            | inl g => rw [show subAct [Sum.inl g] [c1] = [Sec4AlphaParam.fAlpha] from by
                rcases hc1 with rfl | rfl <;> rfl, hfA] at hsub0; cases hsub0
            | inr i => exact Exists.intro i (And.intro rfl (by rcases hc1 with rfl | rfl <;> rfl))
          cases hstep with | intro i hi =>
            rw [hi.2] at hsub0
            cases hmidForce (inst.padLen - 1) 0 (Nat.sub_pos_of_lt inst.hPadLen) (Nat.sub_zero _).symm i rpre hsub0
            with | intro r1 hr1 =>
              have hL := inst.hPadLen
              have hlt : r1.length <= b := by
                have hl1 : r0.length = rpre.length + 1 := by rw [hzl, List.length_append]; rfl
                have hl2 : rpre.length = r1.length + (inst.padLen - 1) := by
                  rw [hr1.1, List.length_append, List.length_replicate]
                omega
              cases ihb r1 hlt Sec4AlphaParam.alphaL (Or.inr rfl) hr1.2 with | intro w0 hw0 =>
                refine Exists.intro (w0 ++ [i]) (And.intro ?_ (fun _ => by simp))
                rw [hzl, hr1.1, hi.1, hw0.1, List.append_assoc, <- List.replicate_succ',
                  show inst.padLen - 1 + 1 = inst.padLen by omega, List.flatMap_append, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil]
  exact hstrong r.length r (Nat.le_refl _) c0 hc0 hact
private theorem sec4_rhat_flatMap_eq_lHomStates (inst : EPCPInstance) (w : List (Fin inst.numIndices)) :
    (w.flatMap (fun i => List.replicate inst.padLen (Sum.inr i : BaseR inst))).map
      (fun x => Sec4State.rhat (some x)) = lHomStates inst w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, List.map_append, lHomStates, lHom, ih, list_map_replicate]
private theorem sec4_twoBlocks_iota_eval (inst : EPCPInstance) (tag : Bool) (hd t2 : List (RHat inst)) (x2 : Bool)
    (rest : List (Prod (List (RHat inst)) Bool)) (tp : List (RHat inst)) (exp : Nat) :
    let qseq := fromBlocks (Prod.mk hd tag :: Prod.mk t2 x2 :: rest) tp ++ List.replicate exp (sec4IdE inst)
    let c0 := if tag then Sec4AlphaParam.beta0 else Sec4AlphaParam.alpha0
    exists c : Sec4Alpha inst,
      actWord (sec4Aut inst) (hd.map Sec4State.rhat) [c0] = [c] /\ (if tag then IsBetaOrL c else IsAlphaOrL c) /\
      (actWord (sec4Aut inst) qseq [Sec4AlphaParam.iota] =
        if tag then (if c = Sec4AlphaParam.betaL then [Sec4AlphaParam.fBot] else [Sec4AlphaParam.fBeta])
        else (if c = Sec4AlphaParam.alphaL then [Sec4AlphaParam.fBot] else [Sec4AlphaParam.fAlpha])) /\
      ((tag = false /\ c = Sec4AlphaParam.alphaL) \/ (tag = true /\ c = Sec4AlphaParam.betaL) ->
        exists m n, dualAct (sec4Aut inst) qseq [Sec4AlphaParam.iota] = List.replicate m (sec4IdE inst) ++
          dualAct (sec4Aut inst) (hd.map Sec4State.rhat) [c0] ++ List.replicate n (sec4IdE inst)) := by
  intro qseq c0
  have hhd_ex : exists c, actWord (sec4Aut inst) (hd.map Sec4State.rhat) [c0] = [c] /\
      (if tag then IsBetaOrL c else IsAlphaOrL c) := by
    cases tag
    . exact (sec4_rhat_preserve_families inst hd).2.2.1 Sec4AlphaParam.alpha0 (Or.inl trivial)
    . exact (sec4_rhat_preserve_families inst hd).2.2.2 Sec4AlphaParam.beta0 (Or.inl trivial)
  cases hhd_ex with | intro c hc =>
    have hsharp_a : forall x (c1 : Sec4Alpha inst), IsAlphaStrict c1 ->
        actWord (sec4Aut inst) [sharpState x] [c1] = [Sec4AlphaParam.fAlpha] := fun x c1 h1 => by
      cases x <;> cases c1 <;> simp only [IsAlphaStrict] at h1 <;> try cases h1 <;> rfl
    have hsharp_b : forall x (c1 : Sec4Alpha inst), IsBetaStrict c1 ->
        actWord (sec4Aut inst) [sharpState x] [c1] = [Sec4AlphaParam.fBeta] := fun x c1 h1 => by
      cases x <;> cases c1 <;> simp only [IsBetaStrict] at h1 <;> try cases h1 <;> rfl
    refine Exists.intro c (And.intro hc.1 (And.intro hc.2 (And.intro ?_ ?_)))
    . dsimp only [qseq]; rw [actWord_append, (sec4_idE_rep_act inst exp _).1]; simp only [fromBlocks]
      rw [actWord_append, actWord_append, (sec4_rhat_preserve_families inst tp).1,
        show actWord (sec4Aut inst) [sharpState tag] [Sec4AlphaParam.iota] = [c0] from by cases tag <;> rfl,
        actWord_append, hc.1, actWord_append]
      cases tag
      . simp only [Bool.false_eq_true, ite_false] at hc; simp only [Bool.false_eq_true, ite_false]
        rcases hc.2 with hstr | rfl
        . simp only [eq_false (fun (h : c = Sec4AlphaParam.alphaL) => by subst h; cases hstr), ite_false,
            hsharp_a x2 c hstr, (sec4_absorbing_singletons inst _).1]
        . rw [show actWord (sec4Aut inst) [sharpState x2] [Sec4AlphaParam.alphaL] = [Sec4AlphaParam.fBot]
            from by cases x2 <;> rfl]; simp only [ite_true, (sec4_absorbing_singletons inst _).2.2.1]
      . simp only [ite_true] at hc; simp only [ite_true]
        rcases hc.2 with hstr | rfl
        . simp only [eq_false (fun (h : c = Sec4AlphaParam.betaL) => by subst h; cases hstr), ite_false,
            hsharp_b x2 c hstr, (sec4_absorbing_singletons inst _).2.1]
        . rw [show actWord (sec4Aut inst) [sharpState x2] [Sec4AlphaParam.betaL] = [Sec4AlphaParam.fBot]
            from by cases x2 <;> rfl]; simp only [ite_true, (sec4_absorbing_singletons inst _).2.2.1]
    . intro hcond; dsimp only [qseq]
      rw [dualAct_append, (sec4_idE_rep_act inst exp _).1, (sec4_idE_rep_act inst exp _).2]
      simp only [fromBlocks]
      rw [dualAct_append, dualAct_append, (sec4_rhat_preserve_families inst tp).1,
        (sec4_rhat_preserve_families inst tp).2.1]
      have hs0 : actWord (sec4Aut inst) [sharpState tag] [Sec4AlphaParam.iota] = [c0] /\
          dualAct (sec4Aut inst) [sharpState tag] [Sec4AlphaParam.iota] = [sec4IdE inst] := by
        cases tag <;> exact And.intro rfl rfl
      have hbot : actWord (sec4Aut inst) [sharpState x2] [c] = [Sec4AlphaParam.fBot] /\
          dualAct (sec4Aut inst) [sharpState x2] [c] = [sec4IdE inst] := by
        rcases hcond with hL | hR
        . have ht := hL.1; have hcL := hL.2; subst ht hcL; cases x2 <;> exact And.intro rfl rfl
        . have ht := hR.1; have hcL := hR.2; subst ht hcL; cases x2 <;> exact And.intro rfl rfl
      rw [hs0.1, hs0.2, dualAct_append, hc.1, dualAct_append, hbot.1, hbot.2, (sec4_absorbing_singletons inst _).2.2.2]
      refine Exists.intro ((fromBlocks rest t2).length + 1) (Exists.intro (1 + (tp.length + exp)) ?_)
      simp only [List.append_assoc, sec4_idE_rep_add]
      rw [show [sec4IdE inst] ++ List.replicate (tp.length + exp) (sec4IdE inst) =
          List.replicate (1 + (tp.length + exp)) (sec4IdE inst) from by rw [<- List.replicate_one, sec4_idE_rep_add],
        <- List.append_assoc, show List.replicate (fromBlocks rest t2).length (sec4IdE inst) ++ [sec4IdE inst] =
          List.replicate ((fromBlocks rest t2).length + 1) (sec4IdE inst) from by
            rw [<- List.replicate_one, sec4_idE_rep_add]]
private theorem sec4_find_diff_tag {inst : EPCPInstance}
    (b1 b2 : List (Prod (List (RHat inst)) Bool)) (r1 r2 : List (RHat inst))
    (hbl : b1.length = b2.length) (hr : piRHat r1 = piRHat r2)
    (hbm : b1.map (fun a => piRHat a.1) = b2.map (fun b => piRHat b.1))
    (hneq : Ne (piSharp (fromBlocks b1 r1)) (piSharp (fromBlocks b2 r2))) :
    exists k, exists hk : k < b1.length, (b1[k]'hk).2 != (b2[k]'(by omega)).2 := by
  apply Classical.byContradiction; intro hno; apply hneq; clear hneq
  induction b1 generalizing b2 r1 r2 with
  | nil => cases b2 with | nil => simp only [fromBlocks, piSharp_rhat_map, hr] | cons _ _ => cases hbl
  | cons a1 t1 ih =>
    cases b2 with | nil => cases hbl | cons a2 t2 =>
    cases a1 with | mk p1 x1 => cases a2 with | mk q1 y1 =>
    have hxy : x1 = y1 := Classical.byContradiction fun hne0 =>
      hno (Exists.intro 0 (Exists.intro (Nat.zero_lt_succ _) (by simp [hne0])))
    subst hxy
    have hno_t : Not (exists k, exists hk : k < t1.length,
        (t1[k]'hk).2 != (t2[k]'(by simp at hbl; omega)).2) := by
      intro hex; cases hex with | intro k hk => cases hk with | intro hkt hkxy =>
        exact hno (Exists.intro (k + 1) (Exists.intro (Nat.succ_lt_succ hkt) hkxy))
    simp only [List.map_cons, List.cons.injEq] at hbm
    simp only [fromBlocks, piSharp_append, ih t2 p1 q1 (Nat.succ.inj hbl) hbm.1 hbm.2 hno_t, piSharp_rhat_map, hr]

/-- Repaired Lemma 4.13: any `=_{T}`-equivalent pair with `pi_#(p) != pi_#(q)` yields a
valid non-empty `ePCP` solution (justifying `s' = t' >= 2` via disjoint `alpha`/`beta` families
on `iota` and retaining the exact `#`-block `e`-exponent via `sec4_fromBlocks_dual_replicate_letA`). -/
theorem sec4_lem4_13_solution (inst : EPCPInstance) (p q : List (Sec4State inst))
    (heq : AutEq (sec4Aut inst) p q) (hne : Ne (piSharp p) (piSharp q)) : EPCPHasSolution inst := by
  have hmain : forall (p1 q1 : List (Sec4State inst)), AutEq (sec4Aut inst) p1 q1 ->
      forall (bp bq : List (Prod (List (RHat inst)) Bool)) (p0 q0 : List (RHat inst)),
        p1 = fromBlocks bp p0 -> q1 = fromBlocks bq q0 ->
        forall (k : Nat) (hk : k < bp.length) (hlen : bp.length = bq.length),
        (bp[k]'hk).2 = false -> (bq[k]'(by omega)).2 = true -> EPCPHasSolution inst := by
    intro p1 q1 heq1 bp bq p0 q0 hp1 hq1 k hk hlen hx hy
    let p' := dualAct (sec4Aut inst) p1 (List.replicate k Sec4AlphaParam.letA)
    let q' := dualAct (sec4Aut inst) q1 (List.replicate k Sec4AlphaParam.letA)
    have hpeq' : AutEq (sec4Aut inst) p' q' := autEq_dualAct heq1 _
    have hp_val : p' = fromBlocks (bp.drop k) (blockTailAfter k bp p0) ++
        List.replicate (blockRemovalExp k bp p0) (sec4IdE inst) := by
      dsimp only [p']; rw [hp1]; exact sec4_fromBlocks_dual_replicate_letA inst k bp p0 (Nat.le_of_lt hk)
    have hq_val : q' = fromBlocks (bq.drop k) (blockTailAfter k bq q0) ++
        List.replicate (blockRemovalExp k bq q0) (sec4IdE inst) := by
      dsimp only [q']; rw [hq1]; exact sec4_fromBlocks_dual_replicate_letA inst k bq q0 (by omega)
    let ph := (bp[k]'hk).1; let qh := (bq[k]'(by omega)).1
    let rest_p := bp.drop (k + 1); let rest_q := bq.drop (k + 1)
    have hbp_head : bp[k]'hk = Prod.mk ph false := Prod.ext rfl hx
    have hbq_head : bq[k]'(by omega) = Prod.mk qh true := Prod.ext rfl hy
    have hdrop_p2 : bp.drop k = Prod.mk ph false :: rest_p := by rw [List.drop_eq_getElem_cons hk, hbp_head]
    have hdrop_q2 : bq.drop k = Prod.mk qh true :: rest_q := by
      rw [List.drop_eq_getElem_cons (by rw [<- hlen]; exact hk), hbq_head]
    have hsame_len : rest_p.length = rest_q.length := by dsimp only [rest_p, rest_q]; simp only [List.length_drop, hlen]
    have hnotnil : Ne rest_p [] := fun hnil => by
      have hqnil : rest_q = [] := List.length_eq_zero_iff.mp (by rw [<- hsame_len, hnil]; rfl)
      rw [hdrop_p2, hnil] at hp_val; rw [hdrop_q2, hqnil] at hq_val
      have hp_a : exists ca, actWord (sec4Aut inst) p' [Sec4AlphaParam.iota] = [ca] /\ IsAlphaOrL ca := by
        rw [hp_val, actWord_append, (sec4_idE_rep_act inst _ _).1]; simp only [fromBlocks]
        rw [actWord_append, actWord_append, (sec4_rhat_preserve_families inst _).1,
          show actWord (sec4Aut inst) [sharpState false] [Sec4AlphaParam.iota] = [Sec4AlphaParam.alpha0] from rfl]
        exact (sec4_rhat_preserve_families inst ph).2.2.1 Sec4AlphaParam.alpha0 (Or.inl trivial)
      have hq_b : exists cb, actWord (sec4Aut inst) q' [Sec4AlphaParam.iota] = [cb] /\ IsBetaOrL cb := by
        rw [hq_val, actWord_append, (sec4_idE_rep_act inst _ _).1]; simp only [fromBlocks]
        rw [actWord_append, actWord_append, (sec4_rhat_preserve_families inst _).1,
          show actWord (sec4Aut inst) [sharpState true] [Sec4AlphaParam.iota] = [Sec4AlphaParam.beta0] from rfl]
        exact (sec4_rhat_preserve_families inst qh).2.2.2 Sec4AlphaParam.beta0 (Or.inl trivial)
      cases hp_a with | intro ca hca => cases hq_b with | intro cb hcb =>
        have hi := hpeq' [Sec4AlphaParam.iota]; rw [hca.1, hcb.1] at hi; injection hi with hc; subst hc
        exact sec4_alphaOrL_disjoint_betaOrL hca.2 hcb.2
    cases hrestp : rest_p with | nil => exact False.elim (hnotnil hrestp) | cons a2 rest_p2 =>
    cases hrestq : rest_q with
    | nil => exact False.elim (hnotnil (List.length_eq_zero_iff.mp (by rw [hsame_len, hrestq]; rfl)))
    | cons b2 rest_q2 =>
    cases a2 with | mk p2 x2 => cases b2 with | mk q2 y2 =>
    rw [hdrop_p2, hrestp] at hp_val; rw [hdrop_q2, hrestq] at hq_val
    have evp := sec4_twoBlocks_iota_eval inst false ph p2 x2 rest_p2 (blockTailAfter k bp p0) (blockRemovalExp k bp p0)
    have evq := sec4_twoBlocks_iota_eval inst true qh q2 y2 rest_q2 (blockTailAfter k bq q0) (blockRemovalExp k bq q0)
    cases evp with | intro ca hca => cases evq with | intro cb hcb =>
      rw [<- hp_val] at hca; rw [<- hq_val] at hcb
      have hi := hpeq' [Sec4AlphaParam.iota]; rw [hca.2.2.1, hcb.2.2.1] at hi
      simp only [Bool.false_eq_true, ite_false, ite_true] at hi
      have hcaL : ca = Sec4AlphaParam.alphaL := Classical.byContradiction fun hne => by
        simp only [eq_false hne, ite_false] at hi; by_cases hcbL : cb = Sec4AlphaParam.betaL
        . simp only [eq_true hcbL, ite_true] at hi; cases hi
        . simp only [eq_false hcbL, ite_false] at hi; cases hi
      have hcbL : cb = Sec4AlphaParam.betaL := Classical.byContradiction fun hne => by
        simp only [eq_true hcaL, ite_true, eq_false hne, ite_false] at hi; cases hi
      have hstrip := sec4_rhat_strip_e_act_dual inst ph Sec4AlphaParam.alpha0
      have hca_eq := hca.1; simp only [Bool.false_eq_true, ite_false] at hca_eq; rw [hca_eq, hcaL] at hstrip
      cases sec4_extract_lHom_from_alpha inst (piRHat ph) Sec4AlphaParam.alpha0 (Or.inl rfl) hstrip.1.symm with
      | intro w hw => cases hw_lst : w with | nil => exact False.elim ((hw.2 rfl) hw_lst) | cons w0 wRest =>
        let wNE : NEWord (Fin inst.numIndices) := Prod.mk w0 wRest
        have hcompat := sec4_lem4_10_compatible inst p1 q1 heq1; rw [hp1, hq1] at hcompat
        dsimp only [Sec4Compatible] at hcompat; rw [toBlocks_fromBlocks, toBlocks_fromBlocks] at hcompat
        dsimp only at hcompat; have hmapk := congrArg (fun l => l[k]?) hcompat.2.2
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega),
          hbp_head, hbq_head] at hmapk; injection hmapk with hpq_pi; dsimp only at hpq_pi
        have hstrip_q := sec4_rhat_strip_e_act_dual inst qh Sec4AlphaParam.beta0
        cases hca.2.2.2 (Or.inl (And.intro rfl hcaL)) with | intro m1 hm1 => cases hm1 with | intro n1 hn1 =>
        cases hcb.2.2.2 (Or.inr (And.intro rfl hcbL)) with | intro m2 hm2 => cases hm2 with | intro n2 hn2 =>
        have hdual_eq := autEq_dualAct hpeq' [Sec4AlphaParam.iota]
        simp only [Bool.false_eq_true, ite_false, ite_true] at hn1 hn2; rw [hn1, hn2] at hdual_eq
        have hwf : wNE.toList = w := by dsimp only [wNE]; rw [hw_lst]; rfl
        rw [show (piRHat ph).map (fun x => Sec4State.rhat (some x)) = lHomStates inst wNE.toList by
            rw [hw.1, <- hwf, sec4_rhat_flatMap_eq_lHomStates],
          (sec4_lHom_act_alpha inst wNE Sec4AlphaParam.alpha0 (Or.inl rfl)).2] at hstrip
        rw [show (piRHat qh).map (fun x => Sec4State.rhat (some x)) = lHomStates inst wNE.toList by
            rw [<- hpq_pi, hw.1, <- hwf, sec4_rhat_flatMap_eq_lHomStates],
          (sec4_lHom_act_beta inst wNE Sec4AlphaParam.beta0 (Or.inl rfl)).2] at hstrip_q
        exact Exists.intro wNE ((sec4_rhat_autEq_iff inst _ _).mp
          (autEq_trans (autEq_symm hstrip.2) (autEq_trans (sec4_idE_rep_strip inst _ _ m1 n1 m2 n2 hdual_eq)
            hstrip_q.2)))
  have hcompat := sec4_lem4_10_compatible inst p q heq; dsimp only [Sec4Compatible] at hcompat
  have hp := (fromBlocks_toBlocks p).symm; have hq := (fromBlocks_toBlocks q).symm
  cases sec4_find_diff_tag (toBlocks p).1 (toBlocks q).1 (toBlocks p).2 (toBlocks q).2
      hcompat.1 hcompat.2.1 hcompat.2.2 (by rw [<- hp, <- hq]; exact hne) with
  | intro k hk => cases hk with | intro hkb hkdiff =>
    cases hxp : ((toBlocks p).1[k]'hkb).2 <;> cases hyq : ((toBlocks q).1[k]'(by omega)).2
    . rw [hxp, hyq] at hkdiff; cases hkdiff
    . exact hmain p q heq (toBlocks p).1 (toBlocks q).1 (toBlocks p).2 (toBlocks q).2 hp hq k hkb hcompat.1 hxp hyq
    . exact hmain q p (autEq_symm heq) (toBlocks q).1 (toBlocks p).1 (toBlocks q).2 (toBlocks p).2
        hq hp k (by omega) hcompat.1.symm hyq hxp
    . rw [hxp, hyq] at hkdiff; cases hkdiff

/-- Lemma 4.12 (complete equivalence): `pi_#` respects `=_{T}` iff `AutMonoid (sec4Aut inst)`
is monoid-isomorphic to `(Q \ {e})*`. -/
theorem sec4_lem4_12_piPrime_iso (inst : EPCPInstance) :
    (forall p q : List (Sec4State inst), AutEq (sec4Aut inst) p q -> piSharp p = piSharp q) <->
      MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst)) :=
  Iff.intro (fun h => Nonempty.intro (sec4_lem4_12_piPrime_lift inst h))
    (fun hiso p q heq => Classical.byContradiction fun hne =>
      (sec4_cor4_8_not_free inst (sec4_lem4_13_solution inst p q heq hne)).2 (Exists.intro (QWithoutE inst) hiso))

/-- Target generator map for Homomorphism/Isomorphism Extension into
`ex27WithIdAut (QWithoutE inst)` (`e -> []`, non-`e -> [some q]`). -/
def homExtMap (inst : EPCPInstance) : Sec4State inst -> List (Option (QWithoutE inst))
  | .rhat none => [] | .rhat (some r) => [some (Sum.inl r)]
  | .sharp1 => [some (Sum.inr false)] | .sharp2 => [some (Sum.inr true)]

/-- Target base alphabet `Q \ {e}` has cardinality `>= 2`. -/
theorem qWithoutE_ge_two (inst : EPCPInstance) : exists x y : QWithoutE inst, Ne x y :=
  Exists.intro (Sum.inr false) (Exists.intro (Sum.inr true) (fun h => by cases h))

/-- Homomorphism Extension holds for `(sec4Aut inst, ex27WithIdAut (QWithoutE inst), homExtMap inst)`
if and only if `not (EPCPHasSolution inst)`. -/
theorem sec4_homExt_iff (inst : EPCPInstance) :
    (exists phi : AutMonoid (sec4Aut inst) -> AutMonoid (ex27WithIdAut (QWithoutE inst)), IsMonoidHom phi /\
        forall q : Sec4State inst, phi (Quotient.mk (autMonoidSetoid (sec4Aut inst)) [q]) =
          Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst))) (homExtMap inst q)) <->
      Not (EPCPHasSolution inst) := by
  let T2 := ex27WithIdAut (QWithoutE inst)
  let iso2 := ex27WithId_autMonoidIso (QWithoutE inst) (qWithoutE_ge_two inst)
  let mkM : List (Sec4State inst) -> AutMonoid (sec4Aut inst) := Quotient.mk (autMonoidSetoid (sec4Aut inst))
  constructor
  . intro hphi hsol; cases hphi with | intro phi hspec =>
    let psi : AutMonoid (sec4Aut inst) -> List (QWithoutE inst) := fun x => iso2.toFun (phi x)
    have hpsi_hom : IsMonoidHom psi := And.intro (by dsimp only [psi]; rw [hspec.1.1, iso2.map_one])
      (fun x y => by dsimp only [psi]; rw [hspec.1.2, iso2.map_mul])
    have hpsi_gen : forall q : Sec4State inst, psi (mkM [q]) = piSharp [q] := fun q => by
      dsimp only [psi, mkM]; rw [hspec.2 q]; cases q with | rhat r => cases r <;> rfl | sharp1 | sharp2 => rfl
    have hpsi_eq : forall p : List (Sec4State inst), psi (mkM p) = piSharp p := fun p => by
      induction p with | nil => exact hpsi_hom.1 | cons s ps ih =>
        rw [show mkM (s :: ps) = SimpleMonoid.mul (mkM [s]) (mkM ps) from rfl, hpsi_hom.2, hpsi_gen s, ih]
        exact (piSharp_append [s] ps).symm
    cases hsol with | intro w hw =>
      have hpq := congrArg psi (Quotient.sound (sec4_prop4_7 inst w hw))
      change psi (mkM _) = psi (mkM _) at hpq; rw [hpsi_eq, hpsi_eq] at hpq
      simp only [piSharp_append] at hpq; cases List.append_cancel_left hpq
  . intro hnsol
    let iso1 := sec4_lem4_12_piPrime_lift inst (fun p q heq =>
      Classical.byContradiction fun hne => hnsol (sec4_lem4_13_solution inst p q heq hne))
    let phi : AutMonoid (sec4Aut inst) -> AutMonoid T2 := fun x => iso2.invFun (iso1.toFun x)
    refine Exists.intro phi (And.intro (And.intro iso2.symm.map_one (fun x y => by
      dsimp only [phi]; rw [iso1.map_mul]; exact iso2.symm.map_mul _ _)) fun q => ?_)
    have hq : iso1.toFun (mkM [q]) = iso2.toFun (Quotient.mk (autMonoidSetoid T2) (homExtMap inst q)) := by
      cases q with | rhat r => cases r <;> rfl | sharp1 | sharp2 => rfl
    dsimp only [phi]; rw [hq]; exact iso2.left_inv _

/-- Unified 6-Way Equivalence Theorem for Section 4 (`ePCP` solvability vs freeness,
`(Q \ {e})^*` free monoid presentation, left cancellativity, equidivisibility, and
Homomorphism/Isomorphism Extension). -/
theorem sec4_six_way_equivalence (inst : EPCPInstance) :
    (Not (EPCPHasSolution inst) <-> IsFreeMonoid (AutMonoid (sec4Aut inst))) /\
    (IsFreeMonoid (AutMonoid (sec4Aut inst)) <-> MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst))) /\
    (MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst)) <-> IsLeftCancellative (AutMonoid (sec4Aut inst))) /\
    (IsLeftCancellative (AutMonoid (sec4Aut inst)) <-> IsEquidivisibleMonoid (AutMonoid (sec4Aut inst))) /\
    (IsEquidivisibleMonoid (AutMonoid (sec4Aut inst)) <->
      (exists phi : AutMonoid (sec4Aut inst) -> AutMonoid (ex27WithIdAut (QWithoutE inst)), IsMonoidHom phi /\
        forall q : Sec4State inst, phi (Quotient.mk (autMonoidSetoid (sec4Aut inst)) [q]) =
          Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst))) (homExtMap inst q))) := by
  have hc1 : Not (EPCPHasSolution inst) -> MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst)) :=
    fun h => (sec4_lem4_12_piPrime_iso inst).mp (fun p q heq =>
      Classical.byContradiction fun hne => h (sec4_lem4_13_solution inst p q heq hne))
  have hc2 : MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst)) -> IsFreeMonoid (AutMonoid (sec4Aut inst)) :=
    fun h => Exists.intro (QWithoutE inst) h
  have hc3 : IsFreeMonoid (AutMonoid (sec4Aut inst)) -> IsEquidivisibleMonoid (AutMonoid (sec4Aut inst)) :=
    fun h => ((levi_lemma_iff _).mp h).1
  have hc4 : IsEquidivisibleMonoid (AutMonoid (sec4Aut inst)) -> IsLeftCancellative (AutMonoid (sec4Aut inst)) :=
    fun h => (isFreeMonoid_isCancellative ((levi_lemma_iff _).mpr (And.intro h (sec4_hasProperLengthFn inst)))).1
  have hc5 : IsLeftCancellative (AutMonoid (sec4Aut inst)) -> Not (EPCPHasSolution inst) :=
    fun hlc hsol => (sec4_cor4_8_not_free inst hsol).1 hlc
  exact And.intro (Iff.intro (fun h => hc2 (hc1 h)) (fun h => hc5 (isFreeMonoid_isCancellative h).1))
    (And.intro (Iff.intro (fun h => hc1 (hc5 (isFreeMonoid_isCancellative h).1)) hc2)
      (And.intro (Iff.intro (fun h => hc4 (hc3 (hc2 h))) (fun h => hc1 (hc5 h)))
        (And.intro (Iff.intro (fun h => hc3 (hc2 (hc1 (hc5 h)))) hc4)
          (Iff.intro (fun h => (sec4_homExt_iff inst).mpr (hc5 (hc4 h)))
            (fun h => hc3 (hc2 (hc1 ((sec4_homExt_iff inst).mp h))))))))

/-! ## Section 6: Concrete Nat-Table Compilation (`compileEPCPToConcrete`) and `AutIso` Bridge -/

/-- Pure `Nat`/`List` lookup encoding `phiRevAt`/`psiRevAt` into state index `< 3 + nA`. -/
def concretePhiStateAt (nA L : Nat) (words : List (List (Option Nat))) (i k : Nat) : Nat :=
  match (words[i]?).bind (fun w => w[L - 1 - k]?) with
  | some (some a0) => if a0 < nA then 3 + a0 else 0
  | some none => 0
  | none => 0

/-- `concretePhiStateAt` always produces a state index `< 3 + nA + nI`. -/
theorem concretePhiStateAt_lt (nA nI L : Nat) (words : List (List (Option Nat))) (i k : Nat) :
    concretePhiStateAt nA L words i k < 3 + nA + nI := by
  unfold concretePhiStateAt
  split <;> first | (split <;> omega) | omega
private def concreteEPCPTransSharp (nA nI L q a : Nat) : Prod Nat Nat :=
  let nG := nA + nI; let offA := nG + 10; let offB := offA + nI * (L - 1)
  if a < nG then (a, 0)
  else if a < offA then match a - nG with
    | 0 => (nG + 1, 0) | 1 => (nG + 1, q) | 2 => (if q = 1 then nG + 3 else nG + 5, 0)
    | 3 | 7 => (nG + 7, 0) | 5 | 8 => (nG + 8, 0) | _ => (nG + 9, 0)
  else if a < offB then (nG + 7, 0) else (nG + 8, 0)
private def concreteEPCPTransAlpha (nA nI L q a : Nat) : Prod Nat Nat :=
  let nG := nA + nI; let offA := nG + 10; let offB := offA + nI * (L - 1)
  if a < nG then (q - 3, 3 + a)
  else if a < offA then match a - nG with
    | 1 => (nG + 1, q) | 3 | 4 => (nG + 7, 0) | 5 | 6 => (nG + 8, 0) | _ => (a, 0)
  else if a < offB then (nG + 7, 0) else (nG + 8, 0)
private def concreteEPCPTransIndex (nA nI L : Nat) (phiW psiW : List (List (Option Nat))) (i a : Nat) :
    Prod Nat Nat :=
  let nG := nA + nI; let offA := nG + 10; let offB := offA + nI * (L - 1)
  if a < nG then (nA + i, 3 + a)
  else if a < offA then match a - nG with
    | 1 => (nG + 1, 3 + nA + i) | 3 | 4 => (offA + i * (L - 1), concretePhiStateAt nA L phiW i 0)
    | 5 | 6 => (offB + i * (L - 1), concretePhiStateAt nA L psiW i 0) | _ => (a, 0)
  else if a < offB then
    let off := a - offA
    if off / (L - 1) = i then
      (if off % (L - 1) + 1 < L - 1 then offA + i * (L - 1) + (off % (L - 1) + 1) else nG + 4,
        concretePhiStateAt nA L phiW i (off % (L - 1) + 1)) else (nG + 7, 0)
  else
    let off := a - offB
    if off / (L - 1) = i then
      (if off % (L - 1) + 1 < L - 1 then offB + i * (L - 1) + (off % (L - 1) + 1) else nG + 6,
        concretePhiStateAt nA L psiW i (off % (L - 1) + 1)) else (nG + 8, 0)

/-- Pure `Nat`/`List` transition table `(out, next)` for Section 4's `sec4Aut` construction. -/
def concreteEPCPTrans (nA nI L : Nat) (phiW psiW : List (List (Option Nat))) (q a : Nat) : Prod Nat Nat :=
  if q = 0 then (a, 0) else if q = 1 \/ q = 2 then concreteEPCPTransSharp nA nI L q a
  else if q < 3 + nA then concreteEPCPTransAlpha nA nI L q a
  else concreteEPCPTransIndex nA nI L phiW psiW (q - (3 + nA)) a
private theorem concreteEPCPTransSharp_lt (nA nI L q a : Nat) (hq : q < 3 + nA + nI)
    (ha : a < (nA + nI) + 10 + 2 * nI * (L - 1)) : let res := concreteEPCPTransSharp nA nI L q a
    res.1 < (nA + nI) + 10 + 2 * nI * (L - 1) /\ res.2 < 3 + nA + nI := by
  unfold concreteEPCPTransSharp; dsimp only; split
  . exact And.intro ha (by omega)
  . split
    . split <;> first | exact And.intro (by omega) (by omega) | exact And.intro (by split <;> omega) (by omega)
    . split <;> exact And.intro (by omega) (by omega)
private theorem concreteEPCPTransAlpha_lt (nA nI L q a : Nat) (hqA : q < 3 + nA)
    (ha : a < (nA + nI) + 10 + 2 * nI * (L - 1)) : let res := concreteEPCPTransAlpha nA nI L q a
    res.1 < (nA + nI) + 10 + 2 * nI * (L - 1) /\ res.2 < 3 + nA + nI := by
  unfold concreteEPCPTransAlpha; dsimp only; split
  . exact And.intro (by omega) (by omega)
  . split <;> (split <;> exact And.intro (by omega) (by omega))
private theorem concreteEPCPTransIndex_lt (nA nI L : Nat) (hL : 2 <= L) (phiW psiW : List (List (Option Nat)))
    {i a : Nat} (hi : i < nI) (ha : a < (nA + nI) + 10 + 2 * nI * (L - 1)) :
    let res := concreteEPCPTransIndex nA nI L phiW psiW i a
    res.1 < (nA + nI) + 10 + 2 * nI * (L - 1) /\ res.2 < 3 + nA + nI := by
  have h2mid : 2 * nI * (L - 1) = nI * (L - 1) + nI * (L - 1) := by rw [Nat.two_mul, Nat.add_mul]
  have h0 := sec4_mid_lt hi (by omega : 0 < L - 1); unfold concreteEPCPTransIndex; dsimp only; split
  . exact And.intro (by omega) (by omega)
  . split
    . split <;> first
        | exact And.intro (by omega) (concretePhiStateAt_lt nA nI L phiW i 0)
        | exact And.intro (by omega) (concretePhiStateAt_lt nA nI L psiW i 0)
        | exact And.intro (by omega) (by omega)
    . split
      . split
        . refine And.intro ?_ (concretePhiStateAt_lt nA nI L phiW i _)
          split
          . rename_i hmod; have hm := sec4_mid_lt hi hmod; rw [h2mid]; omega
          . rw [h2mid]; omega
        . exact And.intro (by omega) (by omega)
      . split
        . refine And.intro ?_ (concretePhiStateAt_lt nA nI L psiW i _)
          split
          . rename_i hmod; have hm := sec4_mid_lt hi hmod; rw [h2mid]; omega
          . rw [h2mid]; omega
        . exact And.intro (by omega) (by omega)

/-- Bounds invariant for `concreteEPCPTrans`. -/
theorem concreteEPCPTrans_lt (nA nI L : Nat) (hL : 2 <= L) (phiW psiW : List (List (Option Nat)))
    {q a : Nat} (hq : q < 3 + nA + nI) (ha : a < (nA + nI) + 10 + 2 * nI * (L - 1)) :
    let res := concreteEPCPTrans nA nI L phiW psiW q a
    res.1 < (nA + nI) + 10 + 2 * nI * (L - 1) /\ res.2 < 3 + nA + nI := by
  unfold concreteEPCPTrans; dsimp only; split
  . exact And.intro ha (by omega)
  . split
    . exact concreteEPCPTransSharp_lt nA nI L q a hq ha
    . split
      . rename_i hqA; exact concreteEPCPTransAlpha_lt nA nI L q a hqA ha
      . exact concreteEPCPTransIndex_lt nA nI L hL phiW psiW (by omega) ha

/-- Pure `Nat`/`List` compiler from raw `ePCP` tuple `(nA, nI, L, phiW, psiW)` to
`ConcreteSAutomaton`, enabling direct `Primrec` verification in downstream modules. -/
def compileRawEPCP (nA nI L : Nat) (phiW psiW : List (List (Option Nat))) : ConcreteSAutomaton where
  numStates := 3 + nA + nI
  numAlpha := (nA + nI) + 10 + 2 * nI * (L - 1)
  table := (List.range (3 + nA + nI)).map (fun q =>
    (List.range ((nA + nI) + 10 + 2 * nI * (L - 1))).map (fun a =>
      concreteEPCPTrans nA nI L phiW psiW q a))

/-- Any `compileRawEPCP` with `2 <= L` is well-formed. -/
theorem compileRawEPCP_wellFormed (nA nI L : Nat) (hL : 2 <= L)
    (phiW psiW : List (List (Option Nat))) : (compileRawEPCP nA nI L phiW psiW).WellFormed := by
  refine And.intro (by dsimp [compileRawEPCP]; omega) (And.intro (by dsimp [compileRawEPCP]; omega)
    (And.intro (by dsimp [compileRawEPCP]; rw [List.length_map, List.length_range]) ?_))
  intro row hrow; dsimp only [compileRawEPCP] at hrow
  change Membership.mem ((List.range (3 + nA + nI)).map (fun q =>
    (List.range ((nA + nI) + 10 + 2 * nI * (L - 1))).map (fun a =>
      concreteEPCPTrans nA nI L phiW psiW q a))) row at hrow
  rw [List.mem_map] at hrow
  cases hrow with
  | intro q hq =>
    rw [List.mem_range] at hq
    cases hq with
    | intro hq heq =>
      subst heq
      refine And.intro (by dsimp [compileRawEPCP]; rw [List.length_map, List.length_range]) ?_
      intro entry hent
      change Membership.mem ((List.range ((nA + nI) + 10 + 2 * nI * (L - 1))).map (fun a =>
        concreteEPCPTrans nA nI L phiW psiW q a)) entry at hent
      rw [List.mem_map] at hent
      cases hent with
      | intro a ha =>
        rw [List.mem_range] at ha
        cases ha with
        | intro ha heq2 => subst heq2; exact concreteEPCPTrans_lt nA nI L hL phiW psiW hq ha

/-- Extract raw `Option Nat` word list for `inst.phi`. -/
def epcpPhiWords (inst : EPCPInstance) : List (List (Option Nat)) :=
  (List.finRange inst.numIndices).map (fun i => (inst.phi i).map (Option.map Fin.val))

/-- Extract raw `Option Nat` word list for `inst.psi`. -/
def epcpPsiWords (inst : EPCPInstance) : List (List (Option Nat)) :=
  (List.finRange inst.numIndices).map (fun i => (inst.psi i).map (Option.map Fin.val))

/-- Compile an `EPCPInstance` into a `ConcreteSAutomaton`. -/
def compileEPCPToConcrete (inst : EPCPInstance) : ConcreteSAutomaton :=
  compileRawEPCP inst.numAlpha inst.numIndices inst.padLen (epcpPhiWords inst) (epcpPsiWords inst)

/-- `compileEPCPToConcrete inst` is always well-formed. -/
theorem compileEPCPToConcrete_wellFormed (inst : EPCPInstance) : (compileEPCPToConcrete inst).WellFormed :=
  compileRawEPCP_wellFormed inst.numAlpha inst.numIndices inst.padLen inst.hPadLen _ _

/-- Encode `Sec4State inst` into `Fin (3 + inst.numAlpha + inst.numIndices)` (`sec4IdE -> 0`). -/
def sec4StateToFin (inst : EPCPInstance) : Sec4State inst -> Fin (compileEPCPToConcrete inst).numStates
  | .rhat none => Fin.mk 0 (by dsimp [compileEPCPToConcrete, compileRawEPCP]; omega)
  | .sharp1 => Fin.mk 1 (by dsimp [compileEPCPToConcrete, compileRawEPCP]; omega)
  | .sharp2 => Fin.mk 2 (by dsimp [compileEPCPToConcrete, compileRawEPCP]; omega)
  | .rhat (some (.inl a)) => Fin.mk (3 + a.val) (by dsimp [compileEPCPToConcrete, compileRawEPCP]; omega)
  | .rhat (some (.inr i)) =>
      Fin.mk (3 + inst.numAlpha + i.val) (by dsimp [compileEPCPToConcrete, compileRawEPCP]; omega)

/-- Decode `Fin (compileEPCPToConcrete inst).numStates` back to `Sec4State inst`. -/
def finToSec4State (inst : EPCPInstance) (q : Fin (compileEPCPToConcrete inst).numStates) : Sec4State inst :=
  if h0 : q.val = 0 then Sec4State.rhat none else if h1 : q.val = 1 then Sec4State.sharp1
  else if h2 : q.val = 2 then Sec4State.sharp2
  else if hA : q.val < 3 + inst.numAlpha then Sec4State.rhat (some (Sum.inl (Fin.mk (q.val - 3) (by omega))))
  else
    have hlt : q.val - (3 + inst.numAlpha) < inst.numIndices := by
      have hq := q.isLt; dsimp [compileEPCPToConcrete, compileRawEPCP] at hq; omega
    Sec4State.rhat (some (Sum.inr (Fin.mk (q.val - (3 + inst.numAlpha)) hlt)))
private theorem finToSec4State_left_inv (inst : EPCPInstance) (s : Sec4State inst) :
    finToSec4State inst (sec4StateToFin inst s) = s := by
  cases s with
  | sharp1 | sharp2 => rfl
  | rhat r => cases r with | none => rfl | some r0 => cases r0 with
    | inl a => dsimp only [sec4StateToFin, finToSec4State]
               simp only [eq_false (by omega : Not (3 + a.val = 0)), eq_false (by omega : Not (3 + a.val = 1)),
                 eq_false (by omega : Not (3 + a.val = 2)), eq_true (by omega : 3 + a.val < 3 + inst.numAlpha),
                 dite_false, dite_true]
               exact congrArg (fun x => Sec4State.rhat (some (Sum.inl x))) (Fin.ext (by dsimp; omega))
    | inr i => dsimp only [sec4StateToFin, finToSec4State]
               simp only [eq_false (by omega : Not (3 + inst.numAlpha + i.val = 0)),
                 eq_false (by omega : Not (3 + inst.numAlpha + i.val = 1)),
                 eq_false (by omega : Not (3 + inst.numAlpha + i.val = 2)),
                 eq_false (by omega : Not (3 + inst.numAlpha + i.val < 3 + inst.numAlpha)), dite_false]
               exact congrArg (fun x => Sec4State.rhat (some (Sum.inr x))) (Fin.ext (by dsimp; omega))
private theorem finToSec4State_right_inv (inst : EPCPInstance) (q : Fin (compileEPCPToConcrete inst).numStates) :
    sec4StateToFin inst (finToSec4State inst q) = q := by
  unfold finToSec4State
  by_cases h0 : q.val = 0
  . simp only [eq_true h0, dite_true]; exact Fin.ext (by dsimp [sec4StateToFin]; omega)
  . simp only [eq_false h0, dite_false]; by_cases h1 : q.val = 1
    . simp only [eq_true h1, dite_true]; exact Fin.ext (by dsimp [sec4StateToFin]; omega)
    . simp only [eq_false h1, dite_false]; by_cases h2 : q.val = 2
      . simp only [eq_true h2, dite_true]; exact Fin.ext (by dsimp [sec4StateToFin]; omega)
      . simp only [eq_false h2, dite_false]; by_cases hA : q.val < 3 + inst.numAlpha
        . simp only [eq_true hA, dite_true]; exact Fin.ext (by dsimp [sec4StateToFin]; omega)
        . simp only [eq_false hA, dite_false]; exact Fin.ext (by dsimp [sec4StateToFin]; omega)

/-- Functorial map over the `gamma` base alphabet of `Sec4AlphaParam`. -/
def Sec4AlphaParam.mapGamma {G1 G2 : Type} {nI L : Nat} (f : G1 -> G2) :
    Sec4AlphaParam G1 nI L -> Sec4AlphaParam G2 nI L
  | .gamma g => .gamma (f g) | .letA => .letA | .letB => .letB | .iota => .iota
  | .alpha0 => .alpha0 | .alphaL => .alphaL | .beta0 => .beta0 | .betaL => .betaL
  | .fAlpha => .fAlpha | .fBeta => .fBeta | .fBot => .fBot
  | .alphaMid i ell => .alphaMid i ell | .betaMid i ell => .betaMid i ell
private def baseRToFin (inst : EPCPInstance) : BaseR inst -> Fin (inst.numAlpha + inst.numIndices)
  | .inl a => Fin.mk a.val (by omega) | .inr i => Fin.mk (inst.numAlpha + i.val) (by omega)
private def finToBaseR (inst : EPCPInstance) (g : Fin (inst.numAlpha + inst.numIndices)) : BaseR inst :=
  if h : g.val < inst.numAlpha then Sum.inl (Fin.mk g.val h) else Sum.inr (Fin.mk (g.val - inst.numAlpha) (by omega))

/-- Encode `Sec4Alpha inst` into `Fin (compileEPCPToConcrete inst).numAlpha`. -/
def sec4AlphaInstToFin (inst : EPCPInstance) (c : Sec4Alpha inst) : Fin (compileEPCPToConcrete inst).numAlpha :=
  sec4AlphaToFin (inst.numAlpha + inst.numIndices) inst.numIndices inst.padLen (c.mapGamma (baseRToFin inst))

/-- Decode `Fin (compileEPCPToConcrete inst).numAlpha` back to `Sec4Alpha inst`. -/
def finToSec4AlphaInst (inst : EPCPInstance) (a : Fin (compileEPCPToConcrete inst).numAlpha) : Sec4Alpha inst :=
  (finToSec4Alpha (inst.numAlpha + inst.numIndices) inst.numIndices inst.padLen inst.hPadLen a).mapGamma
    (finToBaseR inst)
private theorem finToSec4AlphaInst_left_inv (inst : EPCPInstance) (c : Sec4Alpha inst) :
    finToSec4AlphaInst inst (sec4AlphaInstToFin inst c) = c := by
  have hb : forall r, finToBaseR inst (baseRToFin inst r) = r := fun r => by
    cases r with
    | inl a => dsimp only [baseRToFin, finToBaseR]; simp only [eq_true a.isLt, dite_true]
    | inr i => dsimp only [baseRToFin, finToBaseR]
               simp only [eq_false (by omega : Not (inst.numAlpha + i.val < inst.numAlpha)), dite_false]
               exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  unfold finToSec4AlphaInst sec4AlphaInstToFin; rw [finToSec4Alpha_left_inv]
  cases c <;> simp only [Sec4AlphaParam.mapGamma, hb]
private theorem finToSec4AlphaInst_right_inv (inst : EPCPInstance) (a : Fin (compileEPCPToConcrete inst).numAlpha) :
    sec4AlphaInstToFin inst (finToSec4AlphaInst inst a) = a := by
  have hb : forall g, baseRToFin inst (finToBaseR inst g) = g := fun g => by
    unfold finToBaseR; split <;> apply Fin.ext <;> dsimp [baseRToFin] <;> omega
  have hmap : forall x : Sec4AlphaParam (Fin (inst.numAlpha + inst.numIndices)) inst.numIndices inst.padLen,
      (x.mapGamma (finToBaseR inst)).mapGamma (baseRToFin inst) = x := fun x => by
    cases x <;> simp only [Sec4AlphaParam.mapGamma, hb]
  apply Fin.ext; dsimp only [sec4AlphaInstToFin, finToSec4AlphaInst]; rw [hmap]
  exact congrArg Fin.val (finToSec4Alpha_right_inv _ _ _ inst.hPadLen a)
private theorem concretePhiStateAt_eq_rev (inst : EPCPInstance) (isPsi : Bool) (i : Fin inst.numIndices) (k : Nat) :
    concretePhiStateAt inst.numAlpha inst.padLen (if isPsi then epcpPsiWords inst else epcpPhiWords inst) i.val k =
      (sec4StateToFin inst (Sec4State.rhat (if isPsi then psiRevAt inst i k else phiRevAt inst i k))).val := by
  have hfin : (List.finRange inst.numIndices)[i.val]? = some i := by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact i.isLt), List.getElem_finRange]; rfl
  unfold concretePhiStateAt epcpPhiWords epcpPsiWords phiRevAt psiRevAt liftPhiWord liftPsiWord
  cases isPsi <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.getElem?_map, hfin,
    Option.map_some, Option.bind_some]
  . cases (inst.phi i)[inst.padLen - 1 - k]? with
    | none => rfl | some o => cases o with | none => rfl | some a => simp [a.isLt, sec4StateToFin]
  . cases (inst.psi i)[inst.padLen - 1 - k]? with
    | none => rfl | some o => cases o with | none => rfl | some a => simp [a.isLt, sec4StateToFin]
private theorem nat_lt_ten {k : Nat} (hk : k < 10) :
    k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6\/k=7\/k=8\/k=9 := by omega
private theorem transSharp_small {nA nI L q k : Nat} (hk : k < 10) :
    concreteEPCPTransSharp nA nI L q (nA + nI + k) = match k with
      | 0 => (nA + nI + 1, 0) | 1 => (nA + nI + 1, q) | 2 => (if q = 1 then nA + nI + 3 else nA + nI + 5, 0)
      | 3 | 7 => (nA + nI + 7, 0) | 5 | 8 => (nA + nI + 8, 0) | _ => (nA + nI + 9, 0) := by
  unfold concreteEPCPTransSharp; dsimp only; simp only [eq_false (by omega : Not (nA + nI + k < nA + nI)), ite_false,
    eq_true (by omega : nA + nI + k < nA + nI + 10), ite_true, Nat.add_sub_cancel_left]
  rcases nat_lt_ten hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
private theorem transAlpha_small {nA nI L q k : Nat} (hk : k < 10) :
    concreteEPCPTransAlpha nA nI L q (nA + nI + k) = match k with
      | 1 => (nA + nI + 1, q) | 3 | 4 => (nA + nI + 7, 0)
      | 5 | 6 => (nA + nI + 8, 0) | _ => (nA + nI + k, 0) := by
  unfold concreteEPCPTransAlpha; dsimp only; simp only [eq_false (by omega : Not (nA + nI + k < nA + nI)), ite_false,
    eq_true (by omega : nA + nI + k < nA + nI + 10), ite_true, Nat.add_sub_cancel_left]
  rcases nat_lt_ten hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
private theorem transIndex_small {nA nI L : Nat} {phiW psiW : List (List (Option Nat))} {i k : Nat} (hk : k < 10) :
    concreteEPCPTransIndex nA nI L phiW psiW i (nA + nI + k) = match k with
      | 1 => (nA + nI + 1, 3 + nA + i) | 3 | 4 => (nA + nI + 10 + i * (L - 1), concretePhiStateAt nA L phiW i 0)
      | 5 | 6 => (nA + nI + 10 + nI * (L - 1) + i * (L - 1), concretePhiStateAt nA L psiW i 0)
      | _ => (nA + nI + k, 0) := by
  unfold concreteEPCPTransIndex; dsimp only; simp only [eq_false (by omega : Not (nA + nI + k < nA + nI)), ite_false,
    eq_true (by omega : nA + nI + k < nA + nI + 10), ite_true, Nat.add_sub_cancel_left]
  rcases nat_lt_ten hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
private theorem midA_ineqs {nG nI L j ell : Nat} (hj : j < nI) (he : ell < L - 1) :
    Not (nG + 10 + (j * (L - 1) + ell) < nG) /\ Not (nG + 10 + (j * (L - 1) + ell) < nG + 10) /\
    nG + 10 + (j * (L - 1) + ell) < nG + 10 + nI * (L - 1) := by
  have hm := sec4_mid_lt hj he; exact And.intro (by omega) (And.intro (by omega) (by omega))
private theorem midB_ineqs {nG nI L j ell : Nat} (_hj : j < nI) (_he : ell < L - 1) :
    Not (nG + 10 + nI * (L - 1) + (j * (L - 1) + ell) < nG) /\
    Not (nG + 10 + nI * (L - 1) + (j * (L - 1) + ell) < nG + 10) /\
    Not (nG + 10 + nI * (L - 1) + (j * (L - 1) + ell) < nG + 10 + nI * (L - 1)) :=
  And.intro (by omega) (And.intro (by omega) (by omega))
private theorem transSharp_comm (inst : EPCPInstance) (isS2 : Bool) (c : Sec4Alpha inst) :
    concreteEPCPTransSharp inst.numAlpha inst.numIndices inst.padLen (if isS2 then 2 else 1)
        (sec4AlphaInstToFin inst c).val =
      ((sec4AlphaInstToFin inst ((sec4Aut inst).out (if isS2 then .sharp2 else .sharp1) c)).val,
        (sec4StateToFin inst ((sec4Aut inst).next (if isS2 then .sharp2 else .sharp1) c)).val) := by
  cases isS2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> cases c with
  | gamma g =>
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma,
      baseRToFin, sec4Aut, concreteEPCPTransSharp]
    cases g with
    | inl y => simp only [eq_true (by omega : y.val < inst.numAlpha + inst.numIndices), ite_true]
    | inr y => simp only [eq_true (by omega : inst.numAlpha + y.val < inst.numAlpha + inst.numIndices), ite_true]
  | letA | letB | iota | alpha0 | alphaL | beta0 | betaL | fAlpha | fBeta | fBot =>
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut]
    all_goals
      first
      | exact transSharp_small (k := 0) (by decide) | exact transSharp_small (k := 1) (by decide)
      | exact transSharp_small (k := 2) (by decide) | exact transSharp_small (k := 3) (by decide)
      | exact transSharp_small (k := 4) (by decide) | exact transSharp_small (k := 5) (by decide)
      | exact transSharp_small (k := 6) (by decide) | exact transSharp_small (k := 7) (by decide)
      | exact transSharp_small (k := 8) (by decide) | exact transSharp_small (k := 9) (by decide)
  | alphaMid j ell =>
    have hq := midA_ineqs (nG := inst.numAlpha + inst.numIndices) j.isLt ell.isLt
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut,
      concreteEPCPTransSharp]
    simp only [eq_false hq.1, eq_false hq.2.1, eq_true hq.2.2, ite_false, ite_true]
  | betaMid j ell =>
    have hq := midB_ineqs (nG := inst.numAlpha + inst.numIndices) j.isLt ell.isLt
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut,
      concreteEPCPTransSharp]
    simp only [eq_false hq.1, eq_false hq.2.1, eq_false hq.2.2, ite_false]
private theorem transAlpha_comm (inst : EPCPInstance) (x : Fin inst.numAlpha) (c : Sec4Alpha inst) :
    concreteEPCPTransAlpha inst.numAlpha inst.numIndices inst.padLen (3 + x.val) (sec4AlphaInstToFin inst c).val =
      ((sec4AlphaInstToFin inst ((sec4Aut inst).out (.rhat (some (.inl x))) c)).val,
        (sec4StateToFin inst ((sec4Aut inst).next (.rhat (some (.inl x))) c)).val) := by
  cases c with
  | gamma g =>
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma,
      baseRToFin, sec4Aut, concreteEPCPTransAlpha]
    cases g with
    | inl y => simp only [eq_true (by omega : y.val < inst.numAlpha + inst.numIndices), ite_true,
        Nat.add_sub_cancel_left]
    | inr y => simp only [eq_true (by omega : inst.numAlpha + y.val < inst.numAlpha + inst.numIndices), ite_true,
        Nat.add_sub_cancel_left]; exact Prod.ext rfl (Nat.add_assoc 3 inst.numAlpha y.val).symm
  | letA | letB | iota | alpha0 | alphaL | beta0 | betaL | fAlpha | fBeta | fBot =>
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut]
    all_goals
      first
      | exact transAlpha_small (k := 0) (by decide) | exact transAlpha_small (k := 1) (by decide)
      | exact transAlpha_small (k := 2) (by decide) | exact transAlpha_small (k := 3) (by decide)
      | exact transAlpha_small (k := 4) (by decide) | exact transAlpha_small (k := 5) (by decide)
      | exact transAlpha_small (k := 6) (by decide) | exact transAlpha_small (k := 7) (by decide)
      | exact transAlpha_small (k := 8) (by decide) | exact transAlpha_small (k := 9) (by decide)
  | alphaMid j ell =>
    have hq := midA_ineqs (nG := inst.numAlpha + inst.numIndices) j.isLt ell.isLt
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut,
      concreteEPCPTransAlpha]
    simp only [eq_false hq.1, eq_false hq.2.1, eq_true hq.2.2, ite_false, ite_true]
  | betaMid j ell =>
    have hq := midB_ineqs (nG := inst.numAlpha + inst.numIndices) j.isLt ell.isLt
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut,
      concreteEPCPTransAlpha]
    simp only [eq_false hq.1, eq_false hq.2.1, eq_false hq.2.2, ite_false]
private theorem transIndex_comm (inst : EPCPInstance) (i : Fin inst.numIndices) (c : Sec4Alpha inst) :
    concreteEPCPTransIndex inst.numAlpha inst.numIndices inst.padLen (epcpPhiWords inst)
        (epcpPsiWords inst) i.val (sec4AlphaInstToFin inst c).val =
      ((sec4AlphaInstToFin inst ((sec4Aut inst).out (.rhat (some (.inr i))) c)).val,
        (sec4StateToFin inst ((sec4Aut inst).next (.rhat (some (.inr i))) c)).val) := by
  have hLpos : 0 < inst.padLen - 1 := Nat.sub_pos_of_lt inst.hPadLen
  have hphi0 := concretePhiStateAt_eq_rev inst false; have hpsi0 := concretePhiStateAt_eq_rev inst true
  cases c with
  | gamma g =>
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma,
      baseRToFin, sec4Aut, concreteEPCPTransIndex]
    cases g with
    | inl y => simp only [eq_true (by omega : y.val < inst.numAlpha + inst.numIndices), ite_true]
    | inr y => simp only [eq_true (by omega : inst.numAlpha + y.val < inst.numAlpha + inst.numIndices), ite_true]
               exact Prod.ext rfl (Nat.add_assoc 3 inst.numAlpha y.val).symm
  | letA | letB | iota | fAlpha | fBeta | fBot =>
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut]
    all_goals
      first
      | exact transIndex_small (k := 0) (by decide) | exact transIndex_small (k := 1) (by decide)
      | exact transIndex_small (k := 2) (by decide) | exact transIndex_small (k := 7) (by decide)
      | exact transIndex_small (k := 8) (by decide) | exact transIndex_small (k := 9) (by decide)
  | alpha0 | alphaL =>
    have hr := hphi0 i 0; simp only [Bool.false_eq_true, ite_false] at hr
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut]
    rw [transIndex_small (by omega : _ < 10), hr]; rfl
  | beta0 | betaL =>
    have hr := hpsi0 i 0; simp only [ite_true] at hr
    dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut]
    rw [transIndex_small (by omega : _ < 10), hr]; rfl
  | alphaMid j ell =>
    have hq := midA_ineqs (nG := inst.numAlpha + inst.numIndices) j.isLt ell.isLt
    have hdm := sec4_mid_div_mod (j := j.val) hLpos ell.isLt; have hr := hphi0 i (ell.val + 1)
    simp only [Bool.false_eq_true, ite_false] at hr; dsimp only [sec4StateToFin, sec4AlphaInstToFin,
      sec4AlphaToFin, Sec4AlphaParam.mapGamma, sec4Aut, concreteEPCPTransIndex]
    simp only [eq_false hq.1, eq_false hq.2.1, eq_true hq.2.2, ite_false, ite_true,
      Nat.add_sub_cancel_left, hdm.1, hdm.2, hr]
    by_cases hji : j = i
    . subst hji; simp only [ite_true]; by_cases hlt : ell.val + 1 < inst.padLen - 1
      . simp only [eq_true hlt, ite_true, dite_true]; exact Prod.ext (Nat.add_assoc _ _ _) rfl
      . simp only [eq_false hlt, ite_false, dite_false]; rfl
    . simp only [eq_false hji, eq_false (fun h => hji (Fin.ext h) : Not (j.val = i.val)), ite_false]
  | betaMid j ell =>
    have hq := midB_ineqs (nG := inst.numAlpha + inst.numIndices) j.isLt ell.isLt
    have hdm := sec4_mid_div_mod (j := j.val) hLpos ell.isLt; have hr := hpsi0 i (ell.val + 1)
    simp only [ite_true] at hr; dsimp only [sec4StateToFin, sec4AlphaInstToFin, sec4AlphaToFin,
      Sec4AlphaParam.mapGamma, sec4Aut, concreteEPCPTransIndex]
    simp only [eq_false hq.1, eq_false hq.2.1, eq_false hq.2.2, ite_false, Nat.add_sub_cancel_left, hdm.1, hdm.2, hr]
    by_cases hji : j = i
    . subst hji; simp only [ite_true]; by_cases hlt : ell.val + 1 < inst.padLen - 1
      . simp only [eq_true hlt, ite_true, dite_true]; exact Prod.ext (Nat.add_assoc _ _ _) rfl
      . simp only [eq_false hlt, ite_false, dite_false]; rfl
    . simp only [eq_false hji, eq_false (fun h => hji (Fin.ext h) : Not (j.val = i.val)), ite_false]
private theorem concreteEPCPTrans_comm (inst : EPCPInstance) (s : Sec4State inst) (c : Sec4Alpha inst) :
    concreteEPCPTrans inst.numAlpha inst.numIndices inst.padLen (epcpPhiWords inst)
        (epcpPsiWords inst) (sec4StateToFin inst s).val (sec4AlphaInstToFin inst c).val =
      ((sec4AlphaInstToFin inst ((sec4Aut inst).out s c)).val,
        (sec4StateToFin inst ((sec4Aut inst).next s c)).val) := by
  unfold concreteEPCPTrans; cases s with
  | sharp1 => dsimp [sec4StateToFin]; exact transSharp_comm inst false c
  | sharp2 => dsimp [sec4StateToFin]; exact transSharp_comm inst true c
  | rhat r => cases r with | none => simp [sec4StateToFin, sec4Aut] | some r0 => cases r0 with
    | inl x => dsimp [sec4StateToFin]; simp only [eq_false (by omega : Not (3 + x.val = 0)),
        eq_false (by omega : Not (3 + x.val = 1 \/ 3 + x.val = 2)),
        eq_true (by omega : 3 + x.val < 3 + inst.numAlpha), ite_false, ite_true]; exact transAlpha_comm inst x c
    | inr i => dsimp [sec4StateToFin]; simp only [eq_false (by omega : Not (3 + inst.numAlpha + i.val = 0)),
        eq_false (by omega : Not (3 + inst.numAlpha + i.val = 1 \/ 3 + inst.numAlpha + i.val = 2)),
        eq_false (by omega : Not (3 + inst.numAlpha + i.val < 3 + inst.numAlpha)),
        ite_false, Nat.add_sub_cancel_left]; exact transIndex_comm inst i c
private theorem table_lookup_comm (inst : EPCPInstance) (s : Sec4State inst) (c : Sec4Alpha inst) :
    ((compileEPCPToConcrete inst).table[(sec4StateToFin inst s).val]?).bind
        (fun row => row[(sec4AlphaInstToFin inst c).val]?) =
      some ((sec4AlphaInstToFin inst ((sec4Aut inst).out s c)).val,
        (sec4StateToFin inst ((sec4Aut inst).next s c)).val) := by
  have hsLt : (sec4StateToFin inst s).val < 3 + inst.numAlpha + inst.numIndices := (sec4StateToFin inst s).isLt
  have haLt : (sec4AlphaInstToFin inst c).val <
      inst.numAlpha + inst.numIndices + 10 + 2 * inst.numIndices * (inst.padLen - 1) := (sec4AlphaInstToFin inst c).isLt
  dsimp only [compileEPCPToConcrete, compileRawEPCP]; rw [List.getElem?_map, List.getElem?_range hsLt,
    Option.map_some, Option.bind_some, List.getElem?_map, List.getElem?_range haLt, Option.map_some,
    concreteEPCPTrans_comm]

/-- Canonical `AutIso` between `compileEPCPToConcrete inst` and `sec4Aut inst` (`0 -> sec4IdE`). -/
def compileEPCPToConcrete_iso (inst : EPCPInstance) :
    let T := compileEPCPToConcrete inst
    have hwf := compileEPCPToConcrete_wellFormed inst
    AutIso (T.toComplete hwf.1 hwf.2.1) (sec4Aut inst) := by
  intro T hwf
  exact AutIso.symm {
    toQ := sec4StateToFin inst, invQ := finToSec4State inst
    left_invQ := finToSec4State_left_inv inst, right_invQ := finToSec4State_right_inv inst
    toSigma := sec4AlphaInstToFin inst, invSigma := finToSec4AlphaInst inst
    left_invSigma := finToSec4AlphaInst_left_inv inst, right_invSigma := finToSec4AlphaInst_right_inv inst
    next_ok := fun s c => by
      dsimp only [ConcreteSAutomaton.toComplete, T]; rw [table_lookup_comm]
      apply Fin.ext; simp only [eq_true (sec4StateToFin inst _).isLt, dite_true]
    out_ok := fun s c => by
      dsimp only [ConcreteSAutomaton.toComplete, T]; rw [table_lookup_comm]
      apply Fin.ext; simp only [eq_true (sec4AlphaInstToFin inst _).isLt, dite_true] }

