/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAngeliRW24MealyMonoidCore
import PNP.DAngeliRW24EPCPAutomatonCore
import PNP.DAngeliRW24TagReductionCore
import PNP.Minsky61PostTagUndecidabilityTheorem

/-!
# Undecidability of Automaton Monoid Freeness (`DAngeliRW24FreenessUndecidabilityTheorem`)

This module establishes the complete end-to-end undecidability chain from Post `2`-Tag system
halting (`PNP.Minsky61.TwoTagHalting`) through Modified PCP (`MPCP`), PCP, and equal-length
padded PCP (`EPCPInstance`, `padLen >= 2`) to structural properties of `AutMonoid` for finite
`ConcreteSAutomaton` transducers, following Section 4 of Daniele D'Angeli, Emanuele Rodaro, and
Jan Philipp Wachter, *"The Freeness Problem for Automaton Semigroups"* (*49th MFCS 2024*, LIPIcs
Vol. 306, Art. 44, `doi:10.4230/LIPIcs.MFCS.2024.44`; `arXiv:2402.01372v2`).

## Main Results

1. **Proposition 2.7 Non-Freeness Contrast (`ex27WithId_semigroup_not_free`):**
   Adding an identity state `none` to `ex27Aut R` yields a free monoid `AutMonoid (ex27WithIdAut R)`
   when `|R| >= 2`, while its generated semigroup `AutSemigroup (ex27WithIdAut R)` contains an
   idempotent and is therefore never a free semigroup (similarly for `AutSemigroup (sec4Aut inst)`).
2. **Computable Reduction Chain (`TwoTagHalting <=_m MPCP <=_m PCP <=_m RawEPCP <=_m ConcreteSAutomaton`):**
   - `compile2TagToMPCP`: deterministic single-head/ack-bounce simulation of `TagSystem 2`.
   - `compileMPCPToPCP`: star-interleaving reduction with even `leftStar` and odd `bothStar`.
   - `compilePCPToRawEPCP`: uniform `padLen >= 2` padding into `RawEPCP` / `EPCPInstance`.
   - `compile2TagToConcreteAut`: end-to-end primitive-recursive compiler (`Primrec`) into
     well-formed `ConcreteSAutomaton` instances matching `compileEPCPToConcrete`.
3. **End-to-End Undecidability Theorems (`Theorem 4.14` & 6-Way Properties):**
   Proves `Not (REPred P) /\ Not (ComputablePred P)` on `{S : ConcreteSAutomaton}` for:
   - `ConcreteAutMonoidFree` (monoid freeness),
   - `ConcreteAutMonoidFreePres` (free monoid presentation `(Q \ Id)^*`, Theorem 4.14),
   - `ConcreteAutMonoidLeftCancellative` (left cancellativity),
   - `ConcreteAutMonoidEquidivisible` (equidivisibility),
   - `ConcreteAutHomExt` (homomorphism extension), and
   - `ConcreteAutIsoExt` (isomorphism extension).
-/

set_option autoImplicit false

namespace PNP.DAngeliRW24FreenessUndecidabilityTheorem

open PNP.DAngeliRW24MealyMonoidCore
open PNP.DAngeliRW24EPCPAutomatonCore
open PNP.Minsky61
open PNP.DAngeliRW24TagReductionCore
open Encodable

/-! ## Section 1: Proposition 2.7 Non-Freeness & Concrete Decision Problems -/

/-- Any semigroup containing an idempotent element `x * x = x` is not a free semigroup. -/
theorem semigroup_idempotent_not_free {S : Type} [SimpleSemigroup S]
    (x : S) (hx : SimpleSemigroup.mul x x = x) : Not (IsFreeSemigroup S) := by
  intro hfree
  cases hfree with
  | intro B hiso =>
    cases hiso with
    | intro iso =>
      let b : NEWord B := iso.toFun x
      have hm : iso.toFun (SimpleSemigroup.mul x x) = SimpleSemigroup.mul b b := iso.map_mul x x
      rw [hx] at hm
      have hlen : b.toList.length = (SimpleSemigroup.mul b b).toList.length :=
        congrArg (fun w : NEWord B => w.toList.length) hm
      have hlen2 : (SimpleSemigroup.mul b b).toList.length = b.toList.length + b.toList.length := by
        change (NEWord.append b b).toList.length = _
        rw [NEWord.toList_append, List.length_append]
      have hpos : 0 < b.toList.length := by
        change 0 < (b.1 :: b.2).length
        rw [List.length_cons]
        exact Nat.succ_pos _
      rw [hlen2] at hlen
      omega

/-- **Proposition 2.7 (Non-Free Automaton Semigroup Witness):**
Adding an identity state `none` yields a semigroup `AutSemigroup (ex27WithIdAut R)` containing
the idempotent `[none]`, so it is never a free semigroup (even though `AutMonoid (ex27WithIdAut R)`
is free when `|R| >= 2`). -/
theorem ex27WithId_semigroup_not_free (R : Type) :
    Not (IsFreeSemigroup (AutSemigroup (ex27WithIdAut R))) := by
  let idElt : AutSemigroup (ex27WithIdAut R) :=
    Quotient.mk (autSemigroupSetoid (ex27WithIdAut R)) (Prod.mk none [])
  refine semigroup_idempotent_not_free idElt (Quotient.sound ?_)
  intro u
  show actWord (ex27WithIdAut R) [none, none] u = actWord (ex27WithIdAut R) [none] u
  rw [(ex27WithId_actsAsIdentity R).actWord_cons]

/-- Combined Proposition 2.7 sharpness for `ex27WithIdAut R` when `|R| >= 2`:
`AutMonoid (ex27WithIdAut R)` is free, while `AutSemigroup (ex27WithIdAut R)` is not free. -/
theorem ex27WithId_prop2_7_contrast (R : Type) (hge2 : exists x y : R, Ne x y) :
    IsFreeMonoid (AutMonoid (ex27WithIdAut R)) /\
      Not (IsFreeSemigroup (AutSemigroup (ex27WithIdAut R))) :=
  And.intro (Exists.intro R (Nonempty.intro (ex27WithId_autMonoidIso R hge2)))
    (ex27WithId_semigroup_not_free R)

/-- For every `EPCPInstance`, `AutSemigroup (sec4Aut inst)` contains the idempotent `sec4IdE inst`
and is therefore never a free semigroup. -/
theorem sec4_semigroup_not_free (inst : EPCPInstance) :
    Not (IsFreeSemigroup (AutSemigroup (sec4Aut inst))) := by
  let idElt : AutSemigroup (sec4Aut inst) :=
    Quotient.mk (autSemigroupSetoid (sec4Aut inst)) (Prod.mk (sec4IdE inst) [])
  refine semigroup_idempotent_not_free idElt (Quotient.sound ?_)
  intro u
  show actWord (sec4Aut inst) [sec4IdE inst, sec4IdE inst] u =
    actWord (sec4Aut inst) [sec4IdE inst] u
  rw [(sec4_idE_actsAsIdentity inst).actWord_cons]

/-- Concrete `Nat`/`List` representation of an `ePCP` instance (`padLen >= 2`). -/
structure RawEPCP where
  -- Base alphabet cardinality `|Lambda|`.
  numAlpha : Nat
  -- Uniform padded tile length `L`.
  padLen : Nat
  -- List of padded top words `phi(i)`.
  phiWords : List (List (Option Nat))
  -- List of padded bottom words `psi(i)`.
  psiWords : List (List (Option Nat))
  deriving DecidableEq, Repr

/-- Well-formedness of a `RawEPCP` matching all invariants of `EPCPInstance`. -/
def RawEPCP.WellFormed (r : RawEPCP) : Prop :=
  2 <= r.padLen /\ r.phiWords.length = r.psiWords.length /\
    2 <= r.numAlpha + r.phiWords.length /\
    (forall w, Membership.mem r.phiWords w ->
      w.length = r.padLen /\ forall o, Membership.mem w o -> forall a, o = some a -> a < r.numAlpha) /\
    (forall w, Membership.mem r.psiWords w ->
      w.length = r.padLen /\ forall o, Membership.mem w o -> forall a, o = some a -> a < r.numAlpha)

-- Safe conversion from `Option Nat` into `Option (Fin nA)` for well-formed raw ePCP words.
private def optNatToFin (nA : Nat) : Option Nat -> Option (Fin nA)
  | none => none
  | some a => if h : a < nA then some (Fin.mk a h) else none

private theorem optNatToFin_map_val (nA : Nat) (o : Option Nat)
    (ho : forall a, o = some a -> a < nA) : (optNatToFin nA o).map Fin.val = o := by
  cases o with
  | none => rfl
  | some a =>
    have ha : a < nA := ho a rfl
    simp only [optNatToFin, eq_true ha, dite_true, Option.map_some]

/-- Convert a well-formed `RawEPCP` into an `EPCPInstance`. -/
def RawEPCP.toEPCP (r : RawEPCP) (hwf : r.WellFormed) : EPCPInstance where
  numAlpha := r.numAlpha
  numIndices := r.phiWords.length
  padLen := r.padLen
  phi i := ((r.phiWords[i.val]?).getD []).map (optNatToFin r.numAlpha)
  psi i := ((r.psiWords[i.val]?).getD []).map (optNatToFin r.numAlpha)
  hPhiLen i := by
    have hget : r.phiWords[i.val]? = some (r.phiWords[i.val]'i.isLt) :=
      List.getElem?_eq_getElem i.isLt
    rw [hget, Option.getD_some, List.length_map]
    exact (hwf.2.2.2.1 _ (List.getElem_mem i.isLt)).1
  hPsiLen i := by
    have hlt : i.val < r.psiWords.length := by rw [<- hwf.2.1]; exact i.isLt
    have hget : r.psiWords[i.val]? = some (r.psiWords[i.val]'hlt) :=
      List.getElem?_eq_getElem hlt
    rw [hget, Option.getD_some, List.length_map]
    exact (hwf.2.2.2.2 _ (List.getElem_mem hlt)).1
  hPadLen := hwf.1
  hNonTriv := hwf.2.2.1

private theorem optNatToFin_map_val_list (nA : Nat) (l : List (Option Nat))
    (hl : forall o, Membership.mem l o -> forall a, o = some a -> a < nA) :
    (l.map (optNatToFin nA)).map (Option.map Fin.val) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [optNatToFin_map_val nA x (fun a ha => hl x List.mem_cons_self a ha),
      ih (fun o ho a ha => hl o (List.mem_cons_of_mem x ho) a ha)]

private theorem epcpWords_toEPCP_aux (r : RawEPCP) (nA L : Nat) (ws : List (List (Option Nat)))
    (hlen : ws.length = r.phiWords.length)
    (hws : forall w, Membership.mem ws w -> w.length = L /\
      forall o, Membership.mem w o -> forall a, o = some a -> a < nA) :
    (List.finRange r.phiWords.length).map (fun i => ((ws[i.val]?.getD []).map (optNatToFin nA)).map
      (Option.map Fin.val)) = ws := by
  apply List.ext_getElem?; intro k; by_cases hk : k < r.phiWords.length
  . have hk' : k < ws.length := Eq.mp (congrArg (fun n => k < n) hlen.symm) hk
    have hfin : (List.finRange r.phiWords.length)[k]? = some (Fin.mk k hk) := by
      rw [List.getElem?_eq_getElem (by simp; exact hk), List.getElem_finRange]; rfl
    rw [List.getElem?_map, hfin, Option.map_some, List.getElem?_eq_getElem hk', Option.getD_some]
    exact congrArg some (optNatToFin_map_val_list nA (ws[k]'hk') (hws _ (List.getElem_mem hk')).2)
  . rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none,
      List.getElem?_eq_none (by omega)]

/-- `epcpPhiWords` of `r.toEPCP hwf` recovers `r.phiWords` identically. -/
theorem RawEPCP.epcpPhiWords_toEPCP (r : RawEPCP) (hwf : r.WellFormed) :
    epcpPhiWords (r.toEPCP hwf) = r.phiWords :=
  epcpWords_toEPCP_aux r r.numAlpha r.padLen r.phiWords rfl hwf.2.2.2.1

/-- `epcpPsiWords` of `r.toEPCP hwf` recovers `r.psiWords` identically. -/
theorem RawEPCP.epcpPsiWords_toEPCP (r : RawEPCP) (hwf : r.WellFormed) :
    epcpPsiWords (r.toEPCP hwf) = r.psiWords :=
  epcpWords_toEPCP_aux r r.numAlpha r.padLen r.psiWords hwf.2.1.symm hwf.2.2.2.2

/-- Direct equality `compileRawEPCP ... = compileEPCPToConcrete (r.toEPCP hwf)`. -/
theorem compileRawEPCP_eq_compileEPCP (r : RawEPCP) (hwf : r.WellFormed) :
    compileRawEPCP r.numAlpha r.phiWords.length r.padLen r.phiWords r.psiWords =
      compileEPCPToConcrete (r.toEPCP hwf) := by
  have hpair : Prod.mk (epcpPhiWords (r.toEPCP hwf)) (epcpPsiWords (r.toEPCP hwf)) =
      Prod.mk r.phiWords r.psiWords :=
    Prod.ext (r.epcpPhiWords_toEPCP hwf) (r.epcpPsiWords_toEPCP hwf)
  exact (congrArg (fun ps => compileRawEPCP r.numAlpha r.phiWords.length r.padLen ps.1 ps.2)
    hpair).symm

/-- Solvability of a `RawEPCP`: well-formed and `EPCPHasSolution (r.toEPCP hwf)`. -/
def RawEPCPHasSolution : Set RawEPCP :=
  fun r => Exists fun hwf : r.WellFormed => EPCPHasSolution (r.toEPCP hwf)

/-- Equivalence between `RawEPCP` and its nested tuple representation. -/
def rawEPCPEquiv :
    Equiv RawEPCP (Prod (Prod Nat Nat) (Prod (List (List (Option Nat))) (List (List (Option Nat))))) where
  toFun r := Prod.mk (Prod.mk r.numAlpha r.padLen) (Prod.mk r.phiWords r.psiWords)
  invFun p := RawEPCP.mk p.1.1 p.1.2 p.2.1 p.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `RawEPCP`. -/
instance instPrimcodableRawEPCP : Primcodable RawEPCP :=
  Primcodable.ofEquiv _ rawEPCPEquiv

/-- Equivalence between `ConcreteSAutomaton` and its raw tuple representation. -/
def concreteSAutomatonEquiv :
    Equiv ConcreteSAutomaton (Prod Nat (Prod Nat (List (List (Prod Nat Nat))))) where
  toFun S := Prod.mk S.numStates (Prod.mk S.numAlpha S.table)
  invFun p := ConcreteSAutomaton.mk p.1 p.2.1 p.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `ConcreteSAutomaton`. -/
instance instPrimcodableConcreteSAutomaton : Primcodable ConcreteSAutomaton :=
  Primcodable.ofEquiv _ concreteSAutomatonEquiv

/-- Non-identity states of a complete S-automaton `T`, excluding states acting as identity. -/
def NonIdState {Q Sigma : Type} (T : CompleteSAutomaton Q Sigma) : Type :=
  Subtype (fun q : Q => Not (ActsAsIdentity T q))

/-- Computable Boolean check deciding whether state `q` of `S.toComplete` acts as identity. -/
def isIdStateBool (S : ConcreteSAutomaton) (hQ : 0 < S.numStates) (hSig : 0 < S.numAlpha)
    (q : Fin S.numStates) : Bool :=
  (List.finRange S.numAlpha).all fun a =>
    ((S.toComplete hQ hSig).out q a == a) && ((S.toComplete hQ hSig).next q a == q)

/-- Exact correctness of `isIdStateBool`. -/
theorem isIdStateBool_eq_true_iff (S : ConcreteSAutomaton) (hQ : 0 < S.numStates)
    (hSig : 0 < S.numAlpha) (q : Fin S.numStates) :
    isIdStateBool S hQ hSig q = true <-> ActsAsIdentity (S.toComplete hQ hSig) q := by
  unfold isIdStateBool ActsAsIdentity
  rw [List.all_eq_true]
  constructor
  . intro h a
    have ha := h a (List.mem_finRange a)
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ha
    exact ha
  . intro h a _
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact h a

/-- Canonical generator map sending identity states to `[]` and non-identity states `q` to
`[some q]` in `List (Option (NonIdState (S.toComplete hQ hSig)))`. -/
def concreteNonIdMap (S : ConcreteSAutomaton) (hQ : 0 < S.numStates) (hSig : 0 < S.numAlpha)
    (q : Fin S.numStates) : List (Option (NonIdState (S.toComplete hQ hSig))) :=
  if h : isIdStateBool S hQ hSig q = true then []
  else [some (Subtype.mk q (fun hid => h ((isIdStateBool_eq_true_iff S hQ hSig q).mpr hid)))]

/-- Monoid freeness predicate on finite `ConcreteSAutomaton` instances. -/
def ConcreteAutMonoidFree : Set ConcreteSAutomaton :=
  fun S => Exists fun hwf : S.WellFormed =>
    IsFreeMonoid (AutMonoid (S.toComplete hwf.1 hwf.2.1))

/-- Free monoid presentation `(Q \ Id)^*` predicate on `ConcreteSAutomaton` (Theorem 4.14). -/
def ConcreteAutMonoidFreePres : Set ConcreteSAutomaton :=
  fun S => Exists fun hwf : S.WellFormed =>
    MonoidsIso (AutMonoid (S.toComplete hwf.1 hwf.2.1))
      (List (NonIdState (S.toComplete hwf.1 hwf.2.1)))

/-- Left cancellativity predicate on `AutMonoid` of a `ConcreteSAutomaton`. -/
def ConcreteAutMonoidLeftCancellative : Set ConcreteSAutomaton :=
  fun S => Exists fun hwf : S.WellFormed =>
    IsLeftCancellative (AutMonoid (S.toComplete hwf.1 hwf.2.1))

/-- Equidivisibility predicate on `AutMonoid` of a `ConcreteSAutomaton`. -/
def ConcreteAutMonoidEquidivisible : Set ConcreteSAutomaton :=
  fun S => Exists fun hwf : S.WellFormed =>
    IsEquidivisibleMonoid (AutMonoid (S.toComplete hwf.1 hwf.2.1))

/-- Homomorphism extension predicate on `ConcreteSAutomaton`: does `q -> concreteNonIdMap q`
extend to a monoid homomorphism `AutMonoid T -> AutMonoid (ex27WithIdAut (NonIdState T))`? -/
def ConcreteAutHomExt : Set ConcreteSAutomaton :=
  fun S => Exists fun hwf : S.WellFormed =>
    let T := S.toComplete hwf.1 hwf.2.1
    exists phi : AutMonoid T -> AutMonoid (ex27WithIdAut (NonIdState T)),
      IsMonoidHom phi /\
        forall q : Fin S.numStates,
          phi (Quotient.mk (autMonoidSetoid T) [q]) =
            Quotient.mk (autMonoidSetoid (ex27WithIdAut (NonIdState T)))
              (concreteNonIdMap S hwf.1 hwf.2.1 q)

/-- Isomorphism extension predicate on `ConcreteSAutomaton`: does `q -> concreteNonIdMap q`
extend to a monoid isomorphism `AutMonoid T <-> AutMonoid (ex27WithIdAut (NonIdState T))`? -/
def ConcreteAutIsoExt : Set ConcreteSAutomaton :=
  fun S => Exists fun hwf : S.WellFormed =>
    let T := S.toComplete hwf.1 hwf.2.1
    exists phi : MonoidIso (AutMonoid T) (AutMonoid (ex27WithIdAut (NonIdState T))),
      forall q : Fin S.numStates,
        phi.toFun (Quotient.mk (autMonoidSetoid T) [q]) =
          Quotient.mk (autMonoidSetoid (ex27WithIdAut (NonIdState T)))
            (concreteNonIdMap S hwf.1 hwf.2.1 q)

-- Helper: `ActsAsIdentity` is preserved across `AutIso`.
private theorem autIso_actsAsIdentity_iff {Q1 Sigma1 Q2 Sigma2 : Type}
    {T1 : CompleteSAutomaton Q1 Sigma1} {T2 : CompleteSAutomaton Q2 Sigma2}
    (iso : AutIso T1 T2) (q : Q1) :
    ActsAsIdentity T1 q <-> ActsAsIdentity T2 (iso.toQ q) := by
  constructor
  . intro h a; have hinv := h (iso.invSigma a)
    have h1 := iso.out_ok q (iso.invSigma a); have h2 := iso.next_ok q (iso.invSigma a)
    rw [iso.right_invSigma] at h1 h2; rw [h1, hinv.1, iso.right_invSigma, h2, hinv.2]; exact And.intro rfl rfl
  . intro h a; have h2 := h (iso.toSigma a)
    have h1 := congrArg iso.invSigma (by rw [<- iso.out_ok, h2.1] : iso.toSigma (T1.out q a) = iso.toSigma a)
    have h3 := congrArg iso.invQ (by rw [<- iso.next_ok, h2.2] : iso.toQ (T1.next q a) = iso.toQ q)
    rw [iso.left_invSigma, iso.left_invSigma] at h1; rw [iso.left_invQ, iso.left_invQ] at h3; exact And.intro h1 h3

-- Helper: in `sec4Aut inst`, `sec4IdE inst` is the unique identity state.
private theorem sec4_actsAsIdentity_iff (inst : EPCPInstance) (s : Sec4State inst) :
    ActsAsIdentity (sec4Aut inst) s <-> s = sec4IdE inst := by
  constructor
  . intro hs; cases s with
    | sharp1 => cases (hs Sec4AlphaParam.iota).1 | sharp2 => cases (hs Sec4AlphaParam.iota).1
    | rhat r => cases r with | none => rfl | some r0 => cases r0 <;> cases (hs Sec4AlphaParam.alpha0).1
  . rintro rfl; exact sec4_idE_actsAsIdentity inst

-- Helper: `List` monoid isomorphism from a type bijection.
private def listMonoidIsoOfEquiv {A B : Type} (f : A -> B) (g : B -> A)
    (hl : forall x, g (f x) = x) (hr : forall y, f (g y) = y) : MonoidIso (List A) (List B) where
  toFun xs := xs.map f; invFun ys := ys.map g
  left_inv xs := by induction xs with | nil => rfl | cons x xs ih => simp [hl, ih]
  right_inv ys := by induction ys with | nil => rfl | cons y ys ih => simp [hr, ih]
  map_one := rfl; map_mul xs ys := List.map_append

-- Helper: `AutIso` between `ex27WithIdAut A` and `ex27WithIdAut B` from a type bijection.
private def ex27WithIdAutIsoOfEquiv {A B : Type} (f : A -> B) (g : B -> A)
    (hl : forall x, g (f x) = x) (hr : forall y, f (g y) = y) :
    AutIso (ex27WithIdAut A) (ex27WithIdAut B) where
  toQ := Option.map f
  invQ := Option.map g
  toSigma := f
  invSigma := g
  left_invQ q := by cases q with | none => rfl | some x => simp [hl]
  right_invQ q := by cases q with | none => rfl | some y => simp [hr]
  left_invSigma := hl
  right_invSigma := hr
  next_ok q a := by cases q <;> rfl
  out_ok q a := by cases q <;> rfl

-- Helper: state extraction from `NonIdState` into `QWithoutE inst`.
private def sec4StateToQWithoutE {inst : EPCPInstance} :
    Sec4State inst -> QWithoutE inst
  | .rhat none => Sum.inr false
  | .rhat (some r) => Sum.inl r
  | .sharp1 => Sum.inr false
  | .sharp2 => Sum.inr true

private theorem qWithoutE_toState_ne_id (inst : EPCPInstance) (y : QWithoutE inst) :
    Not (ActsAsIdentity (sec4Aut inst) (qWithoutEToState y)) := by
  rw [sec4_actsAsIdentity_iff]
  cases y with
  | inl r => intro h; cases h
  | inr b => cases b <;> intro h <;> cases h

private theorem qWithoutEToState_sec4StateToQWithoutE {inst : EPCPInstance}
    (s : Sec4State inst) (hne : Ne s (sec4IdE inst)) :
    qWithoutEToState (sec4StateToQWithoutE s) = s := by
  cases s with
  | rhat r => cases r with | none => exact False.elim (hne rfl) | some r0 => rfl
  | sharp1 => rfl
  | sharp2 => rfl

private theorem sec4StateToQWithoutE_qWithoutEToState {inst : EPCPInstance} (y : QWithoutE inst) :
    sec4StateToQWithoutE (qWithoutEToState y) = y := by
  cases y with
  | inl _ => rfl
  | inr b => cases b <;> rfl

/-- All six `ConcreteSAutomaton` properties on `compileEPCPToConcrete inst` are equivalent to
`Not (EPCPHasSolution inst)`. -/
theorem concrete_epcp_six_properties_iff (inst : EPCPInstance) :
    let S := compileEPCPToConcrete inst
    (ConcreteAutMonoidFree S <-> Not (EPCPHasSolution inst)) /\
    (ConcreteAutMonoidFreePres S <-> Not (EPCPHasSolution inst)) /\
    (ConcreteAutMonoidLeftCancellative S <-> Not (EPCPHasSolution inst)) /\
    (ConcreteAutMonoidEquidivisible S <-> Not (EPCPHasSolution inst)) /\
    (ConcreteAutHomExt S <-> Not (EPCPHasSolution inst)) /\
    (ConcreteAutIsoExt S <-> Not (EPCPHasSolution inst)) := by
  intro S
  have hwf : S.WellFormed := compileEPCPToConcrete_wellFormed inst
  let T := S.toComplete hwf.1 hwf.2.1
  let iso : AutIso T (sec4Aut inst) := compileEPCPToConcrete_iso inst
  have hprops := autIso_preserves_monoid_props iso
  have h6 := sec4_six_way_equivalence inst
  let mIso : MonoidIso (AutMonoid T) (AutMonoid (sec4Aut inst)) := autMonoidIsoOfAutIso iso
  let toQWE : NonIdState T -> QWithoutE inst := fun x => sec4StateToQWithoutE (iso.toQ x.1)
  let ofQWE : QWithoutE inst -> NonIdState T := fun y =>
    Subtype.mk (iso.invQ (qWithoutEToState y)) (fun hid =>
      qWithoutE_toState_ne_id inst y (by
        have h1 := (autIso_actsAsIdentity_iff iso _).mp hid
        rw [iso.right_invQ] at h1
        exact h1))
  have hl_qwe : forall x, ofQWE (toQWE x) = x := fun x => by
    apply Subtype.ext
    dsimp only [ofQWE, toQWE]
    have hne : Ne (iso.toQ x.1) (sec4IdE inst) := fun hid =>
      x.2 ((autIso_actsAsIdentity_iff iso x.1).mpr ((sec4_actsAsIdentity_iff inst _).mpr hid))
    rw [qWithoutEToState_sec4StateToQWithoutE _ hne, iso.left_invQ]
  have hr_qwe : forall y, toQWE (ofQWE y) = y := fun y => by
    dsimp only [ofQWE, toQWE]
    rw [iso.right_invQ, sec4StateToQWithoutE_qWithoutEToState]
  let listIso := listMonoidIsoOfEquiv toQWE ofQWE hl_qwe hr_qwe
  let exIso : MonoidIso (AutMonoid (ex27WithIdAut (NonIdState T)))
      (AutMonoid (ex27WithIdAut (QWithoutE inst))) :=
    autMonoidIsoOfAutIso (ex27WithIdAutIsoOfEquiv toQWE ofQWE hl_qwe hr_qwe)
  have hmap_gen : forall q : Fin S.numStates,
      exIso.toFun (Quotient.mk (autMonoidSetoid (ex27WithIdAut (NonIdState T)))
        (concreteNonIdMap S hwf.1 hwf.2.1 q)) =
      Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst))) (homExtMap inst (iso.toQ q)) := by
    intro q
    unfold concreteNonIdMap
    by_cases hq : isIdStateBool S hwf.1 hwf.2.1 q = true
    . have hid : iso.toQ q = sec4IdE inst :=
        (sec4_actsAsIdentity_iff inst _).mp
          ((autIso_actsAsIdentity_iff iso q).mp ((isIdStateBool_eq_true_iff S hwf.1 hwf.2.1 q).mp hq))
      simp only [eq_true hq, dite_true, hid, sec4IdE, homExtMap]
      rfl
    . have hnid : Not (ActsAsIdentity T q) := fun hid =>
        hq ((isIdStateBool_eq_true_iff S hwf.1 hwf.2.1 q).mpr hid)
      have hne : Ne (iso.toQ q) (sec4IdE inst) := fun hid =>
        hnid ((autIso_actsAsIdentity_iff iso q).mpr ((sec4_actsAsIdentity_iff inst _).mpr hid))
      simp only [eq_false hq, dite_false]
      change Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst)))
          [some (sec4StateToQWithoutE (iso.toQ q))] =
        Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst))) (homExtMap inst (iso.toQ q))
      cases hsq : iso.toQ q with
      | rhat r =>
        cases r with
        | none => exact False.elim (hne hsq)
        | some r0 => rfl
      | sharp1 => rfl
      | sharp2 => rfl
  have hfree : ConcreteAutMonoidFree S <-> Not (EPCPHasSolution inst) := by
    constructor
    . intro h; cases h with | intro _ h1 => exact h6.1.mpr (hprops.1.mp h1)
    . intro h; exact Exists.intro hwf (hprops.1.mpr (h6.1.mp h))
  have hpres : ConcreteAutMonoidFreePres S <-> Not (EPCPHasSolution inst) := by
    constructor
    . intro h
      cases h with
      | intro _ hiso =>
        have hfr : IsFreeMonoid (AutMonoid T) := Exists.intro (NonIdState T) hiso
        exact h6.1.mpr (hprops.1.mp hfr)
    . intro h
      cases h6.2.1.mp (h6.1.mp h) with
      | intro isoQ =>
        exact Exists.intro hwf (Nonempty.intro ((mIso.trans isoQ).trans listIso.symm))
  have hlc : ConcreteAutMonoidLeftCancellative S <-> Not (EPCPHasSolution inst) := by
    constructor
    . intro h; cases h with | intro _ h1 => exact h6.1.mpr (h6.2.1.mpr (h6.2.2.1.mpr (hprops.2.1.mp h1)))
    . intro h; exact Exists.intro hwf (hprops.2.1.mpr (h6.2.2.1.mp (h6.2.1.mp (h6.1.mp h))))
  have heq : ConcreteAutMonoidEquidivisible S <-> Not (EPCPHasSolution inst) := by
    constructor
    . intro h; cases h with | intro _ h1 =>
        exact h6.1.mpr (h6.2.1.mpr (h6.2.2.1.mpr (h6.2.2.2.1.mpr (hprops.2.2.mp h1))))
    . intro h; exact Exists.intro hwf (hprops.2.2.mpr (h6.2.2.2.1.mp (h6.2.2.1.mp (h6.2.1.mp (h6.1.mp h)))))
  have hhom : ConcreteAutHomExt S <-> Not (EPCPHasSolution inst) := by
    let conjHom : forall {A B C D : Type} [SimpleMonoid A] [SimpleMonoid B]
        [SimpleMonoid C] [SimpleMonoid D] (e1 : MonoidIso B A) (e2 : MonoidIso C D)
        {f : A -> C}, IsMonoidHom f -> IsMonoidHom (fun x => e2.toFun (f (e1.toFun x))) :=
      fun e1 e2 _ hf => And.intro (by simpa only [e1.map_one, hf.1] using e2.map_one) (fun x y => by
        simpa only [e1.map_mul, hf.2] using e2.map_mul _ _)
    constructor
    . intro h; cases h with | intro _ h => cases h with | intro phi hspec =>
      let phi' := fun x => exIso.toFun (phi (mIso.invFun x))
      refine (sec4_homExt_iff inst).mp (Exists.intro phi' (And.intro (conjHom mIso.symm exIso hspec.1) (fun s => ?_)))
      change exIso.toFun (phi (Quotient.mk (autMonoidSetoid T) [iso.invQ s])) = _
      rw [hspec.2 (iso.invQ s), hmap_gen (iso.invQ s), iso.right_invQ]
    . intro h
      cases (sec4_homExt_iff inst).mpr h with | intro phi' hspec =>
      refine Exists.intro hwf (Exists.intro (fun x => exIso.invFun (phi' (mIso.toFun x)))
        (And.intro (conjHom mIso exIso.symm hspec.1) (fun q => ?_)))
      change exIso.invFun (phi' (Quotient.mk (autMonoidSetoid (sec4Aut inst)) [iso.toQ q])) = _
      rw [hspec.2 (iso.toQ q), <- hmap_gen q]; exact exIso.left_inv _
  have hiso_ext : ConcreteAutIsoExt S <-> Not (EPCPHasSolution inst) := by
    constructor
    . intro h; cases h with | intro _ h => cases h with | intro phi hgen =>
      exact hhom.mp (Exists.intro hwf (Exists.intro phi.toFun (And.intro (And.intro phi.map_one phi.map_mul) hgen)))
    . intro h
      let hinv : forall p q : List (Sec4State inst), AutEq (sec4Aut inst) p q -> piSharp p = piSharp q :=
        fun p q heq => Classical.byContradiction fun hne => h (sec4_lem4_13_solution inst p q heq hne)
      let iso1 := sec4_lem4_12_piPrime_lift inst hinv
      let iso2 := ex27WithId_autMonoidIso (QWithoutE inst) (qWithoutE_ge_two inst)
      refine Exists.intro hwf (Exists.intro ((mIso.trans (iso1.trans iso2.symm)).trans exIso.symm) (fun q => ?_))
      have h2 : iso2.invFun (piSharp [iso.toQ q]) =
          Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst))) (homExtMap inst (iso.toQ q)) := by
        cases iso.toQ q with | rhat r => cases r <;> rfl | sharp1 => rfl | sharp2 => rfl
      change exIso.invFun (iso2.invFun (piSharp [iso.toQ q])) = _
      rw [h2, <- hmap_gen q]; exact exIso.left_inv _
  exact And.intro hfree (And.intro hpres (And.intro hlc (And.intro heq (And.intro hhom hiso_ext))))

/-! ## Section 4: `PCP <=_m RawEPCP` and End-to-End Compilation to `ConcreteSAutomaton` -/

/-- Maximum word length among top and bottom tile components (`0` when empty). -/
def maxTileLen (tiles : List (Prod (List Nat) (List Nat))) : Nat :=
  tiles.foldr (fun p acc => Nat.max (Nat.max p.1.length p.2.length) acc) 0

private theorem le_maxTileLen_of_mem {tiles : List (Prod (List Nat) (List Nat))}
    {p : Prod (List Nat) (List Nat)} (hp : Membership.mem tiles p) :
    p.1.length <= maxTileLen tiles /\ p.2.length <= maxTileLen tiles := by
  induction tiles with
  | nil => cases hp
  | cons hd tl ih =>
    simp only [maxTileLen, List.foldr_cons]
    have h1 := Nat.le_max_left (Nat.max hd.1.length hd.2.length) (maxTileLen tl)
    have h2 := Nat.le_max_right (Nat.max hd.1.length hd.2.length) (maxTileLen tl)
    rcases List.mem_cons.mp hp with rfl | htl
    . have h3 := Nat.le_max_left p.1.length p.2.length
      have h4 := Nat.le_max_right p.1.length p.2.length
      exact And.intro (Nat.le_trans h3 h1) (Nat.le_trans h4 h1)
    . have ih' := ih htl
      exact And.intro (Nat.le_trans ih'.1 h2) (Nat.le_trans ih'.2 h2)

/-- Pad a symbol word `w` with trailing `none` (`e`) entries up to length `L`. -/
def padTo (L : Nat) (w : List Nat) : List (Option Nat) :=
  w.map some ++ List.replicate (L - w.length) none

private theorem padTo_length {L : Nat} {w : List Nat} (hlen : w.length <= L) :
    (padTo L w).length = L := by
  simp only [padTo, List.length_append, List.length_map, List.length_replicate]
  omega

private theorem mem_padTo_some {L : Nat} {w : List Nat} {o : Option Nat}
    (ho : Membership.mem (padTo L w) o) :
    forall a, o = some a -> Membership.mem w a := by
  intro a ha
  subst ha
  simp only [padTo, List.mem_append, List.mem_map, List.mem_replicate] at ho
  rcases ho with hmap | hrep
  . match hmap with
    | Exists.intro c (And.intro hc hce) => injection hce with he; subst he; exact hc
  . cases hrep.2

/-- Compile a `PCPInstance` into a `RawEPCP` with uniform word length `padLen >= 2`. -/
def compilePCPToRawEPCP (inst : PCPInstance) : RawEPCP where
  numAlpha := inst.numAlpha
  padLen := Nat.max 2 (maxTileLen inst.tiles)
  phiWords := inst.tiles.map (fun p => padTo (Nat.max 2 (maxTileLen inst.tiles)) p.1)
  psiWords := inst.tiles.map (fun p => padTo (Nat.max 2 (maxTileLen inst.tiles)) p.2)

/-- Every well-formed `PCPInstance` compiles to a well-formed `RawEPCP`. -/
theorem compilePCPToRawEPCP_wellFormed (inst : PCPInstance) (hwf : inst.WellFormed) :
    (compilePCPToRawEPCP inst).WellFormed := by
  have hL : forall p, Membership.mem inst.tiles p ->
      p.1.length <= Nat.max 2 (maxTileLen inst.tiles) /\
      p.2.length <= Nat.max 2 (maxTileLen inst.tiles) := fun p hp => by
    have hml := le_maxTileLen_of_mem hp
    have hmr := Nat.le_max_right 2 (maxTileLen inst.tiles)
    exact And.intro (Nat.le_trans hml.1 hmr) (Nat.le_trans hml.2 hmr)
  refine And.intro (Nat.le_max_left 2 _)
    (And.intro (by simp [compilePCPToRawEPCP]) (And.intro ?_ (And.intro ?_ ?_)))
  . have h1 := hwf.1; dsimp [compilePCPToRawEPCP]; omega
  . intro w hw
    simp only [compilePCPToRawEPCP, List.mem_map] at hw
    match hw with
    | Exists.intro p (And.intro hp heq) =>
      subst heq
      have hpl := (hL p hp).1
      have hpa := (hwf.2.2 p hp).1
      exact And.intro (padTo_length hpl) (fun o ho a ha => hpa a (mem_padTo_some ho a ha))
  . intro w hw
    simp only [compilePCPToRawEPCP, List.mem_map] at hw
    match hw with
    | Exists.intro p (And.intro hp heq) =>
      subst heq
      have hpl := (hL p hp).2
      have hpa := (hwf.2.2 p hp).2
      exact And.intro (padTo_length hpl) (fun o ho a ha => hpa a (mem_padTo_some ho a ha))

private def embedNatBase (e : EPCPInstance) (he : 0 < e.numAlpha) (a : Nat) : BaseR e :=
  Sum.inl (Fin.mk (if a < e.numAlpha then a else 0) (by split <;> omega))

private def projectBaseNat {e : EPCPInstance} : BaseR e -> Nat
  | Sum.inl a => a.val
  | Sum.inr b => b.val

private theorem projectBaseNat_embedNatBase {e : EPCPInstance} (he : 0 < e.numAlpha)
    {a : Nat} (ha : a < e.numAlpha) : projectBaseNat (embedNatBase e he a) = a := by
  simp [projectBaseNat, embedNatBase, ha]

private theorem piRHat_replicate_none {e : EPCPInstance} (n : Nat) :
    piRHat ((List.replicate n (none : Option Nat)).map
      (fun o => ((optNatToFin e.numAlpha o).map Sum.inl : RHat e))) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, piRHat, optNatToFin]

private theorem piRHat_map_some {e : EPCPInstance} (he : 0 < e.numAlpha)
    (l : List Nat) (hl : forall a, Membership.mem l a -> a < e.numAlpha) :
    piRHat ((l.map some).map
      (fun o => ((optNatToFin e.numAlpha o).map Sum.inl : RHat e))) =
      l.map (embedNatBase e he) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : a < e.numAlpha := hl a List.mem_cons_self
    have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, optNatToFin, eq_true ha, dite_true, Option.map_some,
      piRHat, List.filterMap_cons, id_eq, embedNatBase]
    exact congrArg (List.cons _) ih'

private theorem piRHat_append {e : EPCPInstance} (u v : List (RHat e)) :
    piRHat (u ++ v) = piRHat u ++ piRHat v := List.filterMap_append

private theorem piRHat_padTo (inst : PCPInstance) (_hwf : inst.WellFormed)
    (hrwf : (compilePCPToRawEPCP inst).WellFormed)
    (he : 0 < ((compilePCPToRawEPCP inst).toEPCP hrwf).numAlpha)
    (l : List Nat) (hl : forall a, Membership.mem l a -> a < inst.numAlpha) :
    piRHat ((padTo (compilePCPToRawEPCP inst).padLen l).map
      (fun o => ((optNatToFin inst.numAlpha o).map Sum.inl :
        RHat ((compilePCPToRawEPCP inst).toEPCP hrwf)))) =
      l.map (embedNatBase ((compilePCPToRawEPCP inst).toEPCP hrwf) he) := by
  let e := (compilePCPToRawEPCP inst).toEPCP hrwf
  have h1 : e.numAlpha = inst.numAlpha := rfl
  rw [padTo, List.map_append]
  dsimp only [piRHat]
  rw [List.filterMap_append]
  rw [show ((List.replicate ((compilePCPToRawEPCP inst).padLen - l.length) (none : Option Nat)).map
      (fun o => ((optNatToFin inst.numAlpha o).map Sum.inl : RHat e))).filterMap id = [] from
    piRHat_replicate_none _]
  rw [List.append_nil]
  exact piRHat_map_some he l (fun a ha => by rw [h1]; exact hl a ha)

private def toFinList (n : Nat) :
    (ts : List Nat) -> (forall i, Membership.mem ts i -> i < n) -> List (Fin n)
  | [], _ => []
  | i :: is, h =>
    Fin.mk i (h i List.mem_cons_self) :: toFinList n is (fun x hx => h x (List.mem_cons_of_mem i hx))

private theorem pcp_words_bounded (inst : PCPInstance) (hwf : inst.WellFormed)
    (ws : List Nat) (hws : forall i, Membership.mem ws i -> i < inst.tiles.length) :
    (forall a, Membership.mem (pcpTop inst ws) a -> a < inst.numAlpha) /\
    (forall a, Membership.mem (pcpBot inst ws) a -> a < inst.numAlpha) := by
  induction ws with
  | nil => simp [pcpTop, pcpBot]
  | cons i is ih =>
    have hi := hws i List.mem_cons_self
    have ih' := ih (fun x hx => hws x (List.mem_cons_of_mem i hx))
    have hp := hwf.2.2 (inst.tiles[i]'hi) (List.getElem_mem hi)
    have hget : inst.tiles[i]? = some (inst.tiles[i]'hi) := List.getElem?_eq_getElem hi
    simp only [pcpTop, pcpBot, List.flatMap_cons, hget, Option.getD_some, List.mem_append]
    exact And.intro
      (fun a ha => ha.elim (fun h1 => hp.1 a h1) (fun h2 => ih'.1 a h2))
      (fun a ha => ha.elim (fun h1 => hp.2 a h1) (fun h2 => ih'.2 a h2))

/-- Exact soundness/completeness equivalence
`PCPHasSolution inst <-> RawEPCPHasSolution (compilePCPToRawEPCP inst)`
for every well-formed `inst`. -/
theorem pcp_iff_rawEPCP (inst : PCPInstance) (hwf : inst.WellFormed) :
    PCPHasSolution inst <-> RawEPCPHasSolution (compilePCPToRawEPCP inst) := by
  let r := compilePCPToRawEPCP inst
  have hrwf : r.WellFormed := compilePCPToRawEPCP_wellFormed inst hwf
  let e := r.toEPCP hrwf
  have he : 0 < e.numAlpha := by
    dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; have := hwf.1; omega
  have hpi_toFin : forall ts (hts : forall i, Membership.mem ts i -> i < inst.tiles.length),
      piRHat ((toFinList e.numIndices ts (fun i hi => by
          dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; simp; exact hts i hi)).flatMap
        (liftPhiWord e)) = (pcpTop inst ts).map (embedNatBase e he) /\
      piRHat ((toFinList e.numIndices ts (fun i hi => by
          dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; simp; exact hts i hi)).flatMap
        (liftPsiWord e)) = (pcpBot inst ts).map (embedNatBase e he) := by
    intro ts hts
    induction ts with
    | nil => simp [toFinList, piRHat, pcpTop, pcpBot]
    | cons i is ih =>
      have hi := hts i List.mem_cons_self
      have ih' := ih (fun x hx => hts x (List.mem_cons_of_mem i hx))
      have hp := hwf.2.2 (inst.tiles[i]'hi) (List.getElem_mem hi)
      have hget : inst.tiles[i]? = some (inst.tiles[i]'hi) := List.getElem?_eq_getElem hi
      have hphi_i : liftPhiWord e (Fin.mk i (by
          dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; simp; exact hi)) =
          (padTo r.padLen (inst.tiles[i]'hi).1).map
            (fun o => ((optNatToFin inst.numAlpha o).map Sum.inl : RHat e)) := by
        dsimp [liftPhiWord, e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]
        rw [List.getElem?_map, hget, Option.map_some, Option.getD_some, List.map_map]
        rfl
      have hpsi_i : liftPsiWord e (Fin.mk i (by
          dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; simp; exact hi)) =
          (padTo r.padLen (inst.tiles[i]'hi).2).map
            (fun o => ((optNatToFin inst.numAlpha o).map Sum.inl : RHat e)) := by
        dsimp [liftPsiWord, e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]
        rw [List.getElem?_map, hget, Option.map_some, Option.getD_some, List.map_map]
        rfl
      dsimp only [toFinList]
      rw [List.flatMap_cons, List.flatMap_cons, piRHat_append, piRHat_append, hphi_i, hpsi_i,
        piRHat_padTo inst hwf hrwf he _ hp.1, piRHat_padTo inst hwf hrwf he _ hp.2, ih'.1, ih'.2]
      simp only [pcpTop, pcpBot, List.flatMap_cons, hget, Option.getD_some, List.map_append]
      exact And.intro rfl rfl
  have hpi_fin : forall ws : List (Fin e.numIndices),
      piRHat (ws.flatMap (liftPhiWord e)) = (pcpTop inst (ws.map Fin.val)).map (embedNatBase e he) /\
      piRHat (ws.flatMap (liftPsiWord e)) = (pcpBot inst (ws.map Fin.val)).map (embedNatBase e he) := by
    intro ws
    induction ws with
    | nil => simp [piRHat, pcpTop, pcpBot]
    | cons fi fis ih =>
      have hi : fi.val < inst.tiles.length := by
        have := fi.isLt
        dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP] at this; simpa using this
      have hp := hwf.2.2 (inst.tiles[fi.val]'hi) (List.getElem_mem hi)
      have hget : inst.tiles[fi.val]? = some (inst.tiles[fi.val]'hi) := List.getElem?_eq_getElem hi
      have hphi_i : liftPhiWord e fi = (padTo r.padLen (inst.tiles[fi.val]'hi).1).map
          (fun o => ((optNatToFin inst.numAlpha o).map Sum.inl : RHat e)) := by
        dsimp [liftPhiWord, e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]
        rw [List.getElem?_map, hget, Option.map_some, Option.getD_some, List.map_map]; rfl
      have hpsi_i : liftPsiWord e fi = (padTo r.padLen (inst.tiles[fi.val]'hi).2).map
          (fun o => ((optNatToFin inst.numAlpha o).map Sum.inl : RHat e)) := by
        dsimp [liftPsiWord, e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]
        rw [List.getElem?_map, hget, Option.map_some, Option.getD_some, List.map_map]; rfl
      rw [List.flatMap_cons, List.flatMap_cons, piRHat_append, piRHat_append, hphi_i, hpsi_i,
        piRHat_padTo inst hwf hrwf he _ hp.1, piRHat_padTo inst hwf hrwf he _ hp.2, ih.1, ih.2]
      simp only [List.map_cons, pcpTop, pcpBot, List.flatMap_cons, hget, Option.getD_some,
        List.map_append]
      exact And.intro rfl rfl
  constructor
  . intro hsol
    match hsol with
    | Exists.intro ts (And.intro hne (And.intro hts heq)) =>
      cases ts with
      | nil => exact False.elim (hne rfl)
      | cons i0 ts' =>
        have hts_e : forall i, Membership.mem (i0 :: ts') i -> i < e.numIndices := fun i hi => by
          dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; simp; exact hts i hi
        let nw : NEWord (Fin e.numIndices) :=
          Prod.mk (Fin.mk i0 (hts_e i0 List.mem_cons_self))
            (toFinList e.numIndices ts' (fun i hi => hts_e i (List.mem_cons_of_mem i0 hi)))
        refine Exists.intro hrwf (Exists.intro nw ?_)
        change piRHat (nw.toList.flatMap (liftPhiWord e)) =
          piRHat (nw.toList.flatMap (liftPsiWord e))
        have hnw : nw.toList = toFinList e.numIndices (i0 :: ts') (fun i hi => by
            dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP]; simp; exact hts i hi) := rfl
        rw [hnw, (hpi_toFin (i0 :: ts') hts).1, (hpi_toFin (i0 :: ts') hts).2, heq]
  . intro hsol
    match hsol with
    | Exists.intro hwf' (Exists.intro nw heq) =>
      have hws : forall j, Membership.mem (nw.toList.map Fin.val) j -> j < inst.tiles.length := by
        intro j hj
        match List.mem_map.mp hj with
        | Exists.intro fi (And.intro _ hfeq) =>
          subst hfeq
          have := fi.isLt
          dsimp [e, RawEPCP.toEPCP, r, compilePCPToRawEPCP] at this; simpa using this
      have hpeq : (pcpTop inst (nw.toList.map Fin.val)).map (embedNatBase e he) =
          (pcpBot inst (nw.toList.map Fin.val)).map (embedNatBase e he) := by
        have heq' : piRHat (nw.toList.flatMap (liftPhiWord e)) =
            piRHat (nw.toList.flatMap (liftPsiWord e)) := heq
        rw [(hpi_fin nw.toList).1, (hpi_fin nw.toList).2] at heq'
        exact heq'
      have hproj := congrArg (List.map projectBaseNat) hpeq
      have hmap_id : forall (l : List Nat), (forall a, Membership.mem l a -> a < inst.numAlpha) ->
          (l.map (embedNatBase e he)).map projectBaseNat = l := by
        intro l hl; induction l with
        | nil => rfl
        | cons a as ih =>
          have ha : a < e.numAlpha := hl a List.mem_cons_self
          have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          simp only [List.map_cons, projectBaseNat_embedNatBase he ha, ih']
      have hb := pcp_words_bounded inst hwf (nw.toList.map Fin.val) hws
      rw [hmap_id _ hb.1, hmap_id _ hb.2] at hproj
      refine Exists.intro (nw.toList.map Fin.val) (And.intro ?_ (And.intro hws hproj))
      intro hnil
      have hne : nw.toList = (nw.1 :: nw.2) := rfl
      rw [hne, List.map_cons] at hnil
      cases hnil

/-- End-to-end compiler from a Post `2`-Tag system and initial word `(T, w)` to a
`ConcreteSAutomaton` whose freeness properties characterize non-halting of `(T, w)`. -/
def compile2TagToConcreteAut (p : Prod (TagSystem 2) (List Nat)) : ConcreteSAutomaton :=
  let r := compilePCPToRawEPCP (compileMPCPToPCP (compile2TagToMPCP p.1 p.2))
  compileRawEPCP r.numAlpha r.phiWords.length r.padLen r.phiWords r.psiWords

/-- Every compiled automaton from a Post `2`-Tag input is well-formed. -/
theorem compile2TagToConcreteAut_wellFormed (p : Prod (TagSystem 2) (List Nat)) :
    (compile2TagToConcreteAut p).WellFormed := by
  have hrwf : (compilePCPToRawEPCP (compileMPCPToPCP (compile2TagToMPCP p.1 p.2))).WellFormed :=
    compilePCPToRawEPCP_wellFormed _
      (compileMPCPToPCP_wellFormed _ (compile2TagToMPCP_wellFormed p.1 p.2))
  dsimp only [compile2TagToConcreteAut]
  rw [compileRawEPCP_eq_compileEPCP _ hrwf]
  exact compileEPCPToConcrete_wellFormed _

/-- Equivalence between non-halting of a Post `2`-Tag instance `(T, w)` and all six
structural freeness/extension properties of `compile2TagToConcreteAut (T, w)`. -/
theorem twoTagHalting_iff_not_concrete_six_props (p : Prod (TagSystem 2) (List Nat)) :
    let S := compile2TagToConcreteAut p
    (ConcreteAutMonoidFree S <-> Not (TwoTagHalting p)) /\
    (ConcreteAutMonoidFreePres S <-> Not (TwoTagHalting p)) /\
    (ConcreteAutMonoidLeftCancellative S <-> Not (TwoTagHalting p)) /\
    (ConcreteAutMonoidEquidivisible S <-> Not (TwoTagHalting p)) /\
    (ConcreteAutHomExt S <-> Not (TwoTagHalting p)) /\
    (ConcreteAutIsoExt S <-> Not (TwoTagHalting p)) := by
  let r := compilePCPToRawEPCP (compileMPCPToPCP (compile2TagToMPCP p.1 p.2))
  have hm : TwoTagHalting p <-> MPCPHasSolution (compile2TagToMPCP p.1 p.2) := by
    simpa [Prod.mk.eta] using twoTagHalting_iff_mpcp p.1 p.2
  have hp := mpcp_iff_pcp (compile2TagToMPCP p.1 p.2) (compile2TagToMPCP_wellFormed p.1 p.2)
  have he := pcp_iff_rawEPCP (compileMPCPToPCP (compile2TagToMPCP p.1 p.2))
    (compileMPCPToPCP_wellFormed _ (compile2TagToMPCP_wellFormed p.1 p.2))
  have hrwf : r.WellFormed :=
    compilePCPToRawEPCP_wellFormed _
      (compileMPCPToPCP_wellFormed _ (compile2TagToMPCP_wellFormed p.1 p.2))
  have hraw : RawEPCPHasSolution r <-> EPCPHasSolution (r.toEPCP hrwf) := by
    constructor
    . intro h
      match h with
      | Exists.intro _ he' => exact he'
    . intro h; exact Exists.intro hrwf h
  have hiff : EPCPHasSolution (r.toEPCP hrwf) <-> TwoTagHalting p :=
    hraw.symm.trans (he.symm.trans (hp.symm.trans hm.symm))
  have hnot : Not (EPCPHasSolution (r.toEPCP hrwf)) <-> Not (TwoTagHalting p) :=
    Iff.intro (fun h ht => h (hiff.mpr ht)) (fun h he' => h (hiff.mp he'))
  have hsix := concrete_epcp_six_properties_iff (r.toEPCP hrwf)
  have hs : compile2TagToConcreteAut p = compileEPCPToConcrete (r.toEPCP hrwf) :=
    compileRawEPCP_eq_compileEPCP r hrwf
  dsimp only
  rw [hs]
  exact And.intro (hsix.1.trans hnot)
    (And.intro (hsix.2.1.trans hnot)
      (And.intro (hsix.2.2.1.trans hnot)
        (And.intro (hsix.2.2.2.1.trans hnot)
          (And.intro (hsix.2.2.2.2.1.trans hnot) (hsix.2.2.2.2.2.trans hnot)))))

/-! ## Section 5: Primitive Recursive Compilers and End-to-End Undecidability -/

private abbrev Primrec2 {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (f : A -> B -> C) : Prop :=
  Primrec (fun p : Prod A B => f p.1 p.2)

private theorem Primrec2.comp {A B C D : Type} [Primcodable A] [Primcodable B]
    [Primcodable C] [Primcodable D] {f : B -> C -> D} {g : A -> B} {h : A -> C}
    (hf : Primrec2 f) (hg : Primrec g) (hh : Primrec h) :
    Primrec (fun a => f (g a) (h a)) :=
  Primrec.comp hf (hg.pair hh)

private theorem Primrec2.const {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    (x : C) : Primrec2 (fun (_ : A) (_ : B) => x) :=
  Primrec.const x

private theorem primrec_natRec {A B : Type} [Primcodable A] [Primcodable B]
    {f : A -> B} {g : A -> Prod Nat B -> B} (hf : Primrec f) (hg : Primrec2 g) :
    Primrec (fun p : Prod A Nat =>
      Nat.rec (motive := fun _ => B) (f p.1) (fun k ih => g p.1 (k, ih)) p.2) :=
  Primrec.nat_rec (f := f) (g := g) hf hg

private theorem primrec_listRec {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A -> List B} {g : A -> C} {h : A -> Prod B (Prod (List B) C) -> C}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec2 h) :
    Primrec (fun a => List.recOn (motive := fun _ => C) (f a) (g a) (fun b l ih => h a (b, l, ih))) :=
  Primrec.list_rec (f := f) (g := g) (h := h) hf hg hh

private theorem primrec_listMap {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A -> List B} {g : A -> B -> C} (hf : Primrec f) (hg : Primrec2 g) :
    Primrec (fun a => (f a).map (g a)) :=
  Primrec.list_map (f := f) (g := g) hf hg

private theorem primrec_listCases {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A -> List B} {g : A -> C} {h : A -> Prod B (List B) -> C}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec2 h) :
    Primrec (fun a => List.casesOn (motive := fun _ => C) (f a) (g a) (fun b l => h a (b, l))) :=
  Primrec.list_casesOn (f := f) (g := g) (h := h) hf hg hh

private theorem primrec_optCases {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {o : A -> Option B} {f : A -> C} {g : A -> B -> C}
    (ho : Primrec o) (hf : Primrec f) (hg : Primrec2 g) :
    Primrec (fun a => Option.casesOn (motive := fun _ => C) (o a) (f a) (g a)) :=
  Primrec.option_casesOn (o := o) (f := f) (g := g) ho hf hg

private theorem primrec_nat_max : Primrec2 Nat.max := by
  have h : Primrec (fun p : Prod Nat Nat => if p.1 < p.2 then p.2 else p.1) :=
    Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
  exact h.of_eq fun p => by by_cases hlt : p.1 < p.2 <;> simp [Nat.max_def, hlt] <;> omega

private theorem primrec_list_range : Primrec List.range := by
  have hstep : Primrec2 (fun (_ : Unit) (ih : Prod Nat (List Nat)) => ih.2 ++ [ih.1]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const ([] : List Nat)))
  have hrec := primrec_natRec (Primrec.const ([] : List Nat)) hstep
  refine (hrec.comp ((Primrec.const ()).pair Primrec.id)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : (Nat.rec ([] : List Nat) (fun k acc => acc ++ [k]) n) ++ [n] =
        List.range n ++ [n] := congrArg (fun acc => acc ++ [n]) ih
    simpa [List.range_succ] using h1

private theorem primrec_list_replicate {A : Type} [Primcodable A] (a : A) :
    Primrec (fun n : Nat => List.replicate n a) := by
  have hstep : Primrec2 (fun (_ : Unit) (ih : Prod Nat (List A)) => a :: ih.2) :=
    Primrec.list_cons.comp (Primrec.const a) (Primrec.snd.comp Primrec.snd)
  have hrec := primrec_natRec (Primrec.const ([] : List A)) hstep
  refine (hrec.comp ((Primrec.const ()).pair Primrec.id)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : a :: Nat.rec ([] : List A) (fun _ acc => a :: acc) n = a :: List.replicate n a :=
      congrArg (List.cons a) ih
    simpa [List.replicate_succ] using h1

private theorem primrec_list_join {A : Type} [Primcodable A] :
    Primrec (List.flatten : List (List A) -> List A) := by
  have hstep : Primrec2 (fun (_ : List (List A))
      (ih : Prod (List A) (Prod (List (List A)) (List A))) => ih.1 ++ ih.2.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (primrec_listRec Primrec.id (Primrec.const ([] : List A)) hstep).of_eq fun ls => by
    induction ls with
    | nil => rfl
    | cons hd tl ih => exact congrArg (fun r => hd ++ r) ih

private theorem primrec_list_flatMap {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A -> List B} {g : A -> B -> List C} (hf : Primrec f) (hg : Primrec2 g) :
    Primrec (fun a => (f a).flatMap (g a)) :=
  (primrec_list_join.comp (primrec_listMap hf hg)).of_eq fun a => by
    induction (f a) with
    | nil => rfl
    | cons hd tl ih =>
      change g a hd ++ (tl.map (g a)).flatten = g a hd ++ tl.flatMap (g a)
      rw [ih]

private theorem primrec_list_map_pair {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A -> List B} {g : Prod A B -> C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).map (fun b => g (Prod.mk a b))) :=
  primrec_listMap hf (hg : Primrec2 (fun a b => g (Prod.mk a b)))

private theorem primrec_list_flatMap_pair {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : A -> List B} {g : Prod A B -> List C} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).flatMap (fun b => g (Prod.mk a b))) :=
  primrec_list_flatMap hf (hg : Primrec2 (fun a b => g (Prod.mk a b)))

private theorem primrec_list_foldr_nat {A B : Type} [Primcodable A] [Primcodable B]
    {f : A -> List B} {g : A -> B -> Nat -> Nat} (init : A -> Nat)
    (hf : Primrec f) (hinit : Primrec init)
    (hg : Primrec (fun p : Prod A (Prod B Nat) => g p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (f a).foldr (g a) (init a)) := by
  have hstep : Primrec2 (fun (a : A) (ih : Prod B (Prod (List B) Nat)) => g a ih.1 ih.2.2) :=
    hg.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (primrec_listRec hf hinit hstep).of_eq fun a => by
    induction (f a) with
    | nil => rfl
    | cons hd tl ih => exact congrArg (g a hd) ih

private theorem primrec_list_all {A B : Type} [Primcodable A] [Primcodable B]
    {f : A -> List B} {p : A -> B -> Bool} (hf : Primrec f) (hp : Primrec2 p) :
    Primrec (fun a => (f a).all (p a)) := by
  have hstep : Primrec2 (fun (a : A) (ih : Prod B (Prod (List B) Bool)) => p a ih.1 && ih.2.2) :=
    Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (primrec_listRec hf (Primrec.const true) hstep).of_eq fun a => by
    induction (f a) with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.all_cons]
      exact congrArg (fun r => p a hd && r) ih

private theorem primrec_maxNatList : Primrec maxNatList := by
  have hmax : Primrec (fun p : Prod (List Nat) (Prod Nat Nat) => Nat.max p.2.1 p.2.2) :=
    primrec_nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (primrec_list_foldr_nat (g := fun _ b acc => Nat.max b acc)
    (fun _ => 0) Primrec.id (Primrec.const 0) hmax).of_eq fun l => ?_
  induction l with
  | nil => rfl
  | cons a as ih => simp only [maxNatList]; exact congrArg (Nat.max a) ih

private theorem primrec_maxNatListList : Primrec maxNatListList := by
  have hmax : Primrec (fun p : Prod (List (List Nat)) (Prod (List Nat) Nat) =>
      Nat.max (maxNatList p.2.1) p.2.2) :=
    primrec_nat_max.comp
      (primrec_maxNatList.comp
        (Primrec.fst.comp (Primrec.snd : Primrec (fun p : Prod (List (List Nat)) (Prod (List Nat) Nat) => p.2))))
      (Primrec.snd.comp (Primrec.snd : Primrec (fun p : Prod (List (List Nat)) (Prod (List Nat) Nat) => p.2)))
  refine (primrec_list_foldr_nat (g := fun _ l acc => Nat.max (maxNatList l) acc)
    (fun _ => 0) Primrec.id (Primrec.const 0) hmax).of_eq fun ls => ?_
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [maxNatListList]; exact congrArg (Nat.max (maxNatList l)) ih

private theorem primrec_tagAlphabetBound :
    Primrec (fun p : Prod (TagSystem 2) (List Nat) => tagAlphabetBound p.1 p.2) := by
  have hfst : Primrec (fun p : Prod (TagSystem 2) (List Nat) => p.1) := Primrec.fst
  have hsnd : Primrec (fun p : Prod (TagSystem 2) (List Nat) => p.2) := Primrec.snd
  have hprod : Primrec (fun T : TagSystem 2 => T.prod) := Primrec.of_equiv (e := tagSystemEquiv 2)
  have hmax := primrec_nat_max.comp (Primrec.list_length.comp (hprod.comp hfst))
    (primrec_nat_max.comp (primrec_maxNatList.comp hsnd) (primrec_maxNatListList.comp (hprod.comp hfst)))
  exact (Primrec.nat_add.comp (Primrec.const 1) hmax).of_eq fun _ => rfl

private theorem primrec_tagMPCPFirstTile :
    Primrec (fun p : Prod (Prod (TagSystem 2) (List Nat)) Nat => tagMPCPFirstTile p.1.2 p.2) := by
  have hK : Primrec (fun p : Prod (Prod (TagSystem 2) (List Nat)) Nat => p.2) := Primrec.snd
  have hw0 : Primrec (fun p : Prod (Prod (TagSystem 2) (List Nat)) Nat => p.1.2) := Primrec.snd.comp Primrec.fst
  have hdol := Primrec.nat_mul.comp (Primrec.const 2) hK
  have hL := Primrec.nat_add.comp hdol (Primrec.const 1)
  have hR := Primrec.nat_add.comp hdol (Primrec.const 2)
  have hbot0 := Primrec.list_cons.comp hdol (Primrec.list_cons.comp hL (Primrec.const ([] : List Nat)))
  have hbot := Primrec.list_append.comp (Primrec.list_append.comp hbot0 hw0)
    (Primrec.list_cons.comp hR (Primrec.const ([] : List Nat)))
  exact ((Primrec.list_cons.comp hdol (Primrec.const ([] : List Nat))).pair hbot).of_eq fun _ => rfl

private theorem primrec_tagMPCPRestTiles :
    Primrec (fun p : Prod (TagSystem 2) Nat => tagMPCPRestTiles p.1 p.2) := by
  have hT : Primrec (fun p : Prod (TagSystem 2) Nat => p.1) := Primrec.fst
  have hK : Primrec (fun p : Prod (TagSystem 2) Nat => p.2) := Primrec.snd
  have htrule : Primrec2 (fun (p : Prod (TagSystem 2) Nat) (a : Nat) => tagRule p.1 a) :=
    primrec_tagRule2.comp
      ((hT.comp (Primrec.fst : Primrec (fun q : Prod (Prod (TagSystem 2) Nat) Nat => q.1))).pair
        (Primrec.snd : Primrec (fun q : Prod (Prod (TagSystem 2) Nat) Nat => q.2)))
  have hrK : Primrec (fun p : Prod (TagSystem 2) Nat => List.range p.2) := primrec_list_range.comp hK
  have hs0 : Primrec (fun K : Nat => 2 * K) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have mkSym (off : Nat) : Primrec (fun K : Nat => 2 * K + off) := Primrec.nat_add.comp hs0 (Primrec.const off)
  have hL : Primrec (fun p : Prod (TagSystem 2) Nat => mpcpSymL p.2) := (mkSym 1).comp hK
  have hR : Primrec (fun p : Prod (TagSystem 2) Nat => mpcpSymR p.2) := (mkSym 2).comp hK
  have hM : Primrec (fun p : Prod (TagSystem 2) Nat => mpcpSymM p.2) := (mkSym 3).comp hK
  have hAck : Primrec (fun p : Prod (TagSystem 2) Nat => mpcpSymAck p.2) := (mkSym 4).comp hK
  have hStop : Primrec (fun p : Prod (TagSystem 2) Nat => mpcpSymStop p.2) := (mkSym 5).comp hK
  have hFin : Primrec (fun p : Prod (TagSystem 2) Nat => mpcpSymFin p.2) := (mkSym 6).comp hK
  have hHead : Primrec2 (fun (p : Prod (TagSystem 2) Nat) (a : Nat) => mpcpSymHead p.2 a) :=
    Primrec.nat_add.comp
      (hK.comp (Primrec.fst : Primrec (fun q : Prod (Prod (TagSystem 2) Nat) Nat => q.1)))
      (Primrec.snd : Primrec (fun q : Prod (Prod (TagSystem 2) Nat) Nat => q.2))
  let hnil1 : Primrec (fun _ : Prod (Prod (TagSystem 2) Nat) Nat => ([] : List Nat)) := Primrec.const []
  let hnil2 : Primrec (fun _ : Prod (Prod (Prod (TagSystem 2) Nat) Nat) Nat => ([] : List Nat)) := Primrec.const []
  let hnil0 : Primrec (fun _ : Prod (TagSystem 2) Nat => ([] : List (Prod (List Nat) (List Nat)))) := Primrec.const []
  let hsnd1 : Primrec (fun q : Prod (Prod (TagSystem 2) Nat) Nat => q.2) := Primrec.snd
  let hfst1 : Primrec (fun q : Prod (Prod (TagSystem 2) Nat) Nat => q.1) := Primrec.fst
  let qfst : Primrec (fun q : Prod (Prod (Prod (TagSystem 2) Nat) Nat) Nat => q.1.1) := Primrec.fst.comp Primrec.fst
  let qa : Primrec (fun q : Prod (Prod (Prod (TagSystem 2) Nat) Nat) Nat => q.1.2) := Primrec.snd.comp Primrec.fst
  let qc : Primrec (fun q : Prod (Prod (Prod (TagSystem 2) Nat) Nat) Nat => q.2) := Primrec.snd
  let c1 := primrec_list_map_pair hrK ((Primrec.list_cons.comp hsnd1 hnil1).pair (Primrec.list_cons.comp hsnd1 hnil1))
  let l2 :=
    let hnilA : Primrec (fun _ : Prod (TagSystem 2) Nat => ([] : List Nat)) := Primrec.const []
    let t1 := (Primrec.list_cons.comp hR hnilA).pair (Primrec.list_cons.comp hR hnilA)
    let t2 := (Primrec.list_cons.comp hL (Primrec.list_cons.comp hR hnilA)).pair (Primrec.list_cons.comp hStop hnilA)
    let t3 := (Primrec.list_cons.comp hM (Primrec.list_cons.comp hAck hnilA)).pair (Primrec.list_cons.comp hL hnilA)
    let t4 := (Primrec.list_cons.comp hStop (Primrec.list_cons.comp hFin hnilA)).pair
      (Primrec.list_cons.comp hFin hnilA)
    Primrec.list_cons.comp t1 (Primrec.list_cons.comp t2 (Primrec.list_cons.comp t3 (Primrec.list_cons.comp t4 hnil0)))
  let b3 := primrec_list_flatMap_pair hrK (primrec_list_map_pair (hrK.comp hfst1)
    ((Primrec.list_cons.comp (hL.comp qfst) (Primrec.list_cons.comp qa (Primrec.list_cons.comp qc hnil2))).pair
      (Primrec.list_cons.comp (hM.comp qfst) (Primrec.list_cons.comp (hHead.comp qfst qa) hnil2))))
  let c4 := primrec_list_map_pair hrK
    ((Primrec.list_cons.comp (hL.comp hfst1)
      (Primrec.list_cons.comp hsnd1 (Primrec.list_cons.comp (hR.comp hfst1) hnil1))).pair
      (Primrec.list_cons.comp (hStop.comp hfst1) hnil1))
  let c5 := primrec_list_map_pair hrK
    ((Primrec.list_cons.comp (hM.comp hfst1) (Primrec.list_cons.comp hsnd1 hnil1)).pair
      (Primrec.list_cons.comp (hM.comp hfst1) (Primrec.list_cons.comp hsnd1 hnil1)))
  let c6 := primrec_list_map_pair hrK
    ((Primrec.list_cons.comp (hM.comp hfst1)
      (Primrec.list_cons.comp hsnd1 (Primrec.list_cons.comp (hAck.comp hfst1) hnil1))).pair
      (Primrec.list_cons.comp (hL.comp hfst1) (Primrec.list_cons.comp hsnd1 hnil1)))
  let c7 := primrec_list_map_pair hrK
    ((Primrec.list_cons.comp hsnd1 (Primrec.list_cons.comp (hAck.comp hfst1) hnil1)).pair
      (Primrec.list_cons.comp (hAck.comp hfst1) (Primrec.list_cons.comp hsnd1 hnil1)))
  let c8 := primrec_list_flatMap_pair hrK (primrec_list_map_pair (hrK.comp hfst1)
    ((Primrec.list_cons.comp (hM.comp qfst)
      (Primrec.list_cons.comp (hHead.comp qfst qa) (Primrec.list_cons.comp qc hnil2))).pair
      (Primrec.list_cons.comp (hM.comp qfst)
        (Primrec.list_cons.comp qc (Primrec.list_cons.comp (hHead.comp qfst qa) hnil2)))))
  let c9 := primrec_list_map_pair hrK
    ((Primrec.list_cons.comp (hM.comp hfst1)
      (Primrec.list_cons.comp (hHead.comp hfst1 hsnd1) (Primrec.list_cons.comp (hR.comp hfst1) hnil1))).pair
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_cons.comp (hM.comp hfst1) hnil1) htrule)
        (Primrec.list_cons.comp (hAck.comp hfst1) (Primrec.list_cons.comp (hR.comp hfst1) hnil1))))
  let c10 := primrec_list_flatMap_pair hrK (primrec_list_map_pair (hrK.comp hfst1)
    ((Primrec.list_cons.comp (hHead.comp qfst qa) (Primrec.list_cons.comp qc hnil2)).pair
      (Primrec.list_cons.comp qc (Primrec.list_cons.comp (hHead.comp qfst qa) hnil2))))
  let c11 := primrec_list_map_pair hrK
    ((Primrec.list_cons.comp (hHead.comp hfst1 hsnd1) (Primrec.list_cons.comp (hR.comp hfst1) hnil1)).pair
      (Primrec.list_append.comp htrule
        (Primrec.list_cons.comp (hAck.comp hfst1) (Primrec.list_cons.comp (hR.comp hfst1) hnil1))))
  let allRest := Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp c1 l2) b3)
        c4) c5) c6) c7) c8) c9) c10) c11
  exact allRest.of_eq fun _ => rfl

private theorem primrec_compile2TagToMPCP :
    Primrec (fun p : Prod (TagSystem 2) (List Nat) => compile2TagToMPCP p.1 p.2) := by
  have hK := primrec_tagAlphabetBound
  have halpha := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hK) (Primrec.const 7)
  have hfirst := primrec_tagMPCPFirstTile.comp (Primrec.id.pair hK)
  have hrest := primrec_tagMPCPRestTiles.comp ((Primrec.fst.comp Primrec.id).pair hK)
  have hraw : Primrec (fun p : Prod (TagSystem 2) (List Nat) =>
      Prod.mk (2 * tagAlphabetBound p.1 p.2 + 7)
        (tagMPCPFirstTile p.2 (tagAlphabetBound p.1 p.2) ::
          tagMPCPRestTiles p.1 (tagAlphabetBound p.1 p.2))) :=
    halpha.pair (Primrec.list_cons.comp hfirst hrest)
  exact (Primrec.of_equiv_symm.comp hraw).of_eq fun _ => rfl

private theorem primrec_leftStar : Primrec leftStar := by
  have hstep : Primrec2 (fun (_ : List Nat) (a : Nat) => [0, a + 2]) :=
    Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
        (Primrec.const ([] : List Nat)))
  exact (primrec_list_flatMap Primrec.id hstep).of_eq fun _ => rfl

private theorem primrec_rightStar : Primrec rightStar := by
  have hstep : Primrec2 (fun (_ : List Nat) (a : Nat) => [a + 2, 0]) :=
    Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 2))
      (Primrec.list_cons.comp (Primrec.const 0) (Primrec.const ([] : List Nat)))
  exact (primrec_list_flatMap Primrec.id hstep).of_eq fun _ => rfl

private theorem primrec_bothStar : Primrec bothStar :=
  (Primrec.list_cons.comp (Primrec.const 0) primrec_rightStar).of_eq fun _ => rfl

private theorem primrec_compileMPCPToPCP : Primrec compileMPCPToPCP := by
  have hinst : Primrec (fun m : MPCPInstance => Prod.mk m.numAlpha m.tiles) :=
    Primrec.of_equiv (e := mpcpInstanceEquiv)
  have htiles : Primrec MPCPInstance.tiles := Primrec.snd.comp hinst
  have hnumA : Primrec MPCPInstance.numAlpha := Primrec.fst.comp hinst
  have hpAlpha : Primrec (fun m : MPCPInstance => Nat.max 2 (m.numAlpha + 2)) :=
    primrec_nat_max.comp (Primrec.const 2) (Primrec.nat_add.comp hnumA (Primrec.const 2))
  have hmap : Primrec (fun m : MPCPInstance =>
      m.tiles.map (fun p => Prod.mk (leftStar p.1) (rightStar p.2))) := by
    let msnd : Primrec (fun q : Prod MPCPInstance (Prod (List Nat) (List Nat)) => q.2) := Primrec.snd
    exact primrec_list_map_pair htiles ((primrec_leftStar.comp (Primrec.fst.comp msnd)).pair
      (primrec_rightStar.comp (Primrec.snd.comp msnd)))
  have hcons : Primrec2 (fun (m : MPCPInstance)
      (hd_tl : Prod (Prod (List Nat) (List Nat)) (List (Prod (List Nat) (List Nat)))) =>
      (leftStar hd_tl.1.1, bothStar hd_tl.1.2) ::
        (m.tiles.map (fun p => Prod.mk (leftStar p.1) (rightStar p.2)) ++ [Prod.mk [0, 1] [1]])) :=
    Primrec.list_cons.comp
      ((primrec_leftStar.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).pair
        (primrec_bothStar.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.list_append.comp (hmap.comp Primrec.fst) (Primrec.const [Prod.mk [0, 1] [1]]))
  have hptiles : Primrec (fun m : MPCPInstance => (compileMPCPToPCP m).tiles) :=
    (primrec_listCases htiles
      (Primrec.const ([] : List (Prod (List Nat) (List Nat)))) hcons).of_eq fun m => by
      cases ht : m.tiles <;> simp [compileMPCPToPCP, ht]
  exact (Primrec.of_equiv_symm.comp (hpAlpha.pair hptiles)).of_eq fun m => by rfl

private theorem primrec_maxTileLen : Primrec maxTileLen :=
  (primrec_list_foldr_nat (fun _ => 0) Primrec.id (Primrec.const 0)
    (primrec_nat_max.comp
      (primrec_nat_max.comp
        (Primrec.list_length.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd))).of_eq fun _ => rfl

private theorem primrec_padTo : Primrec2 padTo := by
  have hsnd2 : Primrec (fun q : Prod (Prod Nat (List Nat)) Nat => q.2) := Primrec.snd
  have hmap : Primrec (fun p : Prod Nat (List Nat) => p.2.map some) :=
    primrec_listMap (Primrec.snd : Primrec (fun p : Prod Nat (List Nat) => p.2))
      (Primrec.option_some.comp hsnd2)
  have hrep : Primrec (fun p : Prod Nat (List Nat) => List.replicate (p.1 - p.2.length) (none : Option Nat)) :=
    (primrec_list_replicate (none : Option Nat)).comp
      (Primrec.nat_sub.comp (Primrec.fst : Primrec (fun p : Prod Nat (List Nat) => p.1))
        (Primrec.list_length.comp (Primrec.snd : Primrec (fun p : Prod Nat (List Nat) => p.2))))
  exact (Primrec.list_append.comp hmap hrep).of_eq fun _ => rfl

private theorem primrec_compilePCPToRawEPCP : Primrec compilePCPToRawEPCP := by
  have hinst : Primrec (fun p : PCPInstance => Prod.mk p.numAlpha p.tiles) :=
    Primrec.of_equiv (e := pcpInstanceEquiv)
  have hnumA := Primrec.fst.comp hinst
  have htiles := Primrec.snd.comp hinst
  have hL : Primrec (fun p : PCPInstance => Nat.max 2 (maxTileLen p.tiles)) :=
    primrec_nat_max.comp (Primrec.const 2) (primrec_maxTileLen.comp htiles)
  let hp1 : Primrec (fun q : Prod PCPInstance (Prod (List Nat) (List Nat)) => q.1) := Primrec.fst
  let hp2 : Primrec (fun q : Prod PCPInstance (Prod (List Nat) (List Nat)) => q.2) := Primrec.snd
  have hphi := primrec_list_map_pair htiles
    (primrec_padTo.comp (hL.comp hp1) (Primrec.fst.comp hp2))
  have hpsi := primrec_list_map_pair htiles
    (primrec_padTo.comp (hL.comp hp1) (Primrec.snd.comp hp2))
  exact (Primrec.of_equiv_symm.comp ((hnumA.pair hL).pair (hphi.pair hpsi))).of_eq fun _ => rfl

private theorem primrec_rawEPCP_fields :
    Primrec RawEPCP.numAlpha /\ Primrec RawEPCP.padLen /\
    Primrec RawEPCP.phiWords /\ Primrec RawEPCP.psiWords := by
  have hraw : Primrec (fun r : RawEPCP =>
      Prod.mk (Prod.mk r.numAlpha r.padLen) (Prod.mk r.phiWords r.psiWords)) :=
    Primrec.of_equiv (e := rawEPCPEquiv)
  exact And.intro (Primrec.fst.comp (Primrec.fst.comp hraw))
    (And.intro (Primrec.snd.comp (Primrec.fst.comp hraw))
      (And.intro (Primrec.fst.comp (Primrec.snd.comp hraw))
        (Primrec.snd.comp (Primrec.snd.comp hraw))))

private theorem primrec_phiLookup :
    Primrec (fun p : Prod Nat (Option (Option Nat)) =>
      match p.2 with
      | none => 0
      | some none => 0
      | some (some a0) => if a0 < p.1 then 3 + a0 else 0) := by
  have hinner : Primrec2 (fun (p : Prod Nat (Option (Option Nat))) (o : Option Nat) =>
      match o with
      | none => 0
      | some a0 => if a0 < p.1 then 3 + a0 else 0) := by
    let A' := Prod (Prod Nat (Option (Option Nat))) (Option Nat)
    let Q' := Prod A' Nat
    have hnone : Primrec (fun _ : A' => 0) := Primrec.const 0
    have ha0 : Primrec (fun q : Q' => q.2) := Primrec.snd
    have hnA : Primrec (fun q : Q' => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hsome : Primrec2 (fun (q : A') (a0 : Nat) => if a0 < q.1.1 then 3 + a0 else 0) :=
      Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha0 hnA)
        (Primrec.nat_add.comp (Primrec.const 3) ha0) (Primrec.const 0)
    exact (primrec_optCases (Primrec.snd : Primrec (fun q : A' => q.2)) hnone hsome).of_eq
      fun q => by dsimp only; cases q.2 <;> rfl
  exact (primrec_optCases (Primrec.snd : Primrec (fun p : Prod Nat (Option (Option Nat)) => p.2))
    (Primrec.const 0) hinner).of_eq fun p => by
    dsimp only; cases p.2 with
    | none => rfl
    | some o => cases o <;> rfl

private theorem primrec_concretePhiStateAt_raw :
    Primrec (fun x : Prod (Prod Nat Nat) (Prod (List (List (Option Nat))) (Prod Nat Nat)) =>
      concretePhiStateAt x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := Prod (Prod Nat Nat) (Prod (List (List (Option Nat))) (Prod Nat Nat))
  have hnA : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hwords : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hword : Primrec (fun x : X => x.2.1[x.2.2.1]?) :=
    Primrec.list_getElem?.comp hwords hi
  have hidx : Primrec (fun x : X => x.1.2 - 1 - x.2.2.2) :=
    Primrec.nat_sub.comp (Primrec.nat_sub.comp hL (Primrec.const 1)) hk
  have hobind : Primrec (fun x : X =>
      (x.2.1[x.2.2.1]?).bind (fun w => w[x.1.2 - 1 - x.2.2.2]?)) :=
    Primrec.option_bind hword
      (Primrec.list_getElem?.comp (Primrec.snd : Primrec (fun p : Prod X (List (Option Nat)) => p.2))
        (hidx.comp (Primrec.fst : Primrec (fun p : Prod X (List (Option Nat)) => p.1))))
  exact (primrec_phiLookup.comp (hnA.pair hobind)).of_eq fun x => by
    dsimp only [concretePhiStateAt]
    cases h : (x.2.1[x.2.2.1]?).bind (fun w => w[x.1.2 - 1 - x.2.2.2]?) with
    | none => rfl
    | some o => cases o <;> rfl

private theorem lt10_cases (m : Nat) (hm : m < 10) :
    m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7 \/ m = 8 \/ m = 9 := by
  omega

private def rawTransSharp (nA nI L q a : Nat) : Prod Nat Nat :=
  let nG := nA + nI; let offA := nG + 10; let offB := offA + nI * (L - 1)
  if a < nG then (a, 0)
  else if a < offA then match a - nG with
    | 0 => (nG + 1, 0) | 1 => (nG + 1, q) | 2 => (if q = 1 then nG + 3 else nG + 5, 0)
    | 3 | 7 => (nG + 7, 0) | 5 | 8 => (nG + 8, 0) | _ => (nG + 9, 0)
  else if a < offB then (nG + 7, 0) else (nG + 8, 0)

private def rawTransAlpha (nA nI L q a : Nat) : Prod Nat Nat :=
  let nG := nA + nI; let offA := nG + 10; let offB := offA + nI * (L - 1)
  if a < nG then (q - 3, 3 + a)
  else if a < offA then match a - nG with
    | 1 => (nG + 1, q) | 3 | 4 => (nG + 7, 0) | 5 | 6 => (nG + 8, 0) | _ => (a, 0)
  else if a < offB then (nG + 7, 0) else (nG + 8, 0)

private def rawTransIndex (nA nI L : Nat) (phiW psiW : List (List (Option Nat))) (i a : Nat) :
    Prod Nat Nat :=
  let nG := nA + nI; let offA := nG + 10; let offB := offA + nI * (L - 1)
  if a < nG then (nA + i, 3 + a)
  else if a < offA then match a - nG with
    | 1 => (nG + 1, 3 + nA + i)
    | 3 | 4 => (offA + i * (L - 1), concretePhiStateAt nA L phiW i 0)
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

private theorem primrec_case10 {X Y : Type} [Primcodable X] [Primcodable Y]
    {m : X -> Nat} (hm : Primrec m) {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : X -> Y}
    (h0 : Primrec b0) (h1 : Primrec b1) (h2 : Primrec b2) (h3 : Primrec b3) (h4 : Primrec b4)
    (h5 : Primrec b5) (h6 : Primrec b6) (h7 : Primrec b7) (h8 : Primrec b8) (h9 : Primrec b9) :
    Primrec (fun x => match m x with
      | 0 => b0 x | 1 => b1 x | 2 => b2 x | 3 => b3 x | 4 => b4 x
      | 5 => b5 x | 6 => b6 x | 7 => b7 x | 8 => b8 x | _ => b9 x) := by
  have hi := Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 0)) h0
    (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 1)) h1
      (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 2)) h2
        (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 3)) h3
          (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 4)) h4
            (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 5)) h5
              (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 6)) h6
                (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 7)) h7
                  (Primrec.ite (PrimrecRel.comp Primrec.eq hm (Primrec.const 8)) h8 h9))))))))
  exact hi.of_eq fun x => by
    rcases Nat.lt_or_ge (m x) 9 with hlt | hge
    . rcases lt10_cases (m x) (by omega) with h | h | h | h | h | h | h | h | h | h <;> simp [h]
    . match Nat.exists_eq_add_of_le' hge with
      | Exists.intro k hk => rw [hk]; simp

private theorem primrec_rawTransSharp :
    Primrec (fun x : Prod RawEPCP (Prod Nat Nat) =>
      rawTransSharp x.1.numAlpha x.1.phiWords.length x.1.padLen x.2.1 x.2.2) := by
  have hf := primrec_rawEPCP_fields
  have hr : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.1) := Primrec.fst
  have hq : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.2) := Primrec.snd.comp Primrec.snd
  have hnI := Primrec.list_length.comp (hf.2.2.1.comp hr)
  have hnG := Primrec.nat_add.comp (hf.1.comp hr) hnI
  have hoffA := Primrec.nat_add.comp hnG (Primrec.const 10)
  have hoffB := Primrec.nat_add.comp hoffA (Primrec.nat_mul.comp hnI
    (Primrec.nat_sub.comp (hf.2.1.comp hr) (Primrec.const 1)))
  have mkZ (k : Nat) := (Primrec.nat_add.comp hnG (Primrec.const k)).pair (Primrec.const 0)
  have hb2 := (Primrec.ite (PrimrecRel.comp Primrec.eq hq (Primrec.const 1))
    (Primrec.nat_add.comp hnG (Primrec.const 3)) (Primrec.nat_add.comp hnG (Primrec.const 5))).pair (Primrec.const 0)
  have caseMid := primrec_case10 (Primrec.nat_sub.comp ha hnG) (mkZ 1)
    ((Primrec.nat_add.comp hnG (Primrec.const 1)).pair hq) hb2 (mkZ 7) (mkZ 9) (mkZ 8) (mkZ 9) (mkZ 7) (mkZ 8) (mkZ 9)
  have res := Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hnG) (ha.pair (Primrec.const 0))
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hoffA) caseMid
      (Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hoffB) (mkZ 7) (mkZ 8)))
  exact res.of_eq fun x => by
    dsimp only [rawTransSharp]; split <;> try rfl
    split
    . rcases lt10_cases (x.2.2 - (x.1.numAlpha + x.1.phiWords.length)) (by omega) with
        h | h | h | h | h | h | h | h | h | h <;> simp [h]
    . split <;> rfl

private theorem primrec_rawTransAlpha :
    Primrec (fun x : Prod RawEPCP (Prod Nat Nat) =>
      rawTransAlpha x.1.numAlpha x.1.phiWords.length x.1.padLen x.2.1 x.2.2) := by
  have hf := primrec_rawEPCP_fields
  have hr : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.1) := Primrec.fst
  have hq : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.2) := Primrec.snd.comp Primrec.snd
  have hnI := Primrec.list_length.comp (hf.2.2.1.comp hr)
  have hnG := Primrec.nat_add.comp (hf.1.comp hr) hnI
  have hoffA := Primrec.nat_add.comp hnG (Primrec.const 10)
  have hoffB := Primrec.nat_add.comp hoffA (Primrec.nat_mul.comp hnI
    (Primrec.nat_sub.comp (hf.2.1.comp hr) (Primrec.const 1)))
  have mkZ (k : Nat) := (Primrec.nat_add.comp hnG (Primrec.const k)).pair (Primrec.const 0)
  have hself := ha.pair (Primrec.const 0)
  have caseMid := primrec_case10 (Primrec.nat_sub.comp ha hnG) hself
    ((Primrec.nat_add.comp hnG (Primrec.const 1)).pair hq) hself (mkZ 7) (mkZ 7) (mkZ 8) (mkZ 8) hself hself hself
  have res := Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hnG)
    ((Primrec.nat_sub.comp hq (Primrec.const 3)).pair (Primrec.nat_add.comp (Primrec.const 3) ha))
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hoffA) caseMid
      (Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hoffB) (mkZ 7) (mkZ 8)))
  exact res.of_eq fun x => by
    dsimp only [rawTransAlpha]; split <;> try rfl
    split
    . rcases lt10_cases (x.2.2 - (x.1.numAlpha + x.1.phiWords.length)) (by omega) with
        h | h | h | h | h | h | h | h | h | h <;> simp [h]
    . split <;> rfl

private theorem primrec_rawTransIndex :
    Primrec (fun x : Prod RawEPCP (Prod Nat Nat) =>
      rawTransIndex x.1.numAlpha x.1.phiWords.length x.1.padLen
        x.1.phiWords x.1.psiWords (x.2.1 - (3 + x.1.numAlpha)) x.2.2) := by
  have hf := primrec_rawEPCP_fields
  have hr : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.1) := Primrec.fst
  have hq : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
  have ha : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.2) := Primrec.snd.comp Primrec.snd
  have hnA := hf.1.comp hr; have hL := hf.2.1.comp hr
  have hphi := hf.2.2.1.comp hr; have hpsi := hf.2.2.2.comp hr
  have hnI := Primrec.list_length.comp hphi; have hnG := Primrec.nat_add.comp hnA hnI
  have hLm1 := Primrec.nat_sub.comp hL (Primrec.const 1)
  have hoffA := Primrec.nat_add.comp hnG (Primrec.const 10)
  have hoffB := Primrec.nat_add.comp hoffA (Primrec.nat_mul.comp hnI hLm1)
  have hi := Primrec.nat_sub.comp hq (Primrec.nat_add.comp (Primrec.const 3) hnA)
  have hdiv1 := Primrec.nat_div.comp (Primrec.nat_sub.comp ha hoffA) hLm1
  have hk1 := Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp ha hoffA) hLm1) (Primrec.const 1)
  have hdiv2 := Primrec.nat_div.comp (Primrec.nat_sub.comp ha hoffB) hLm1
  have hk2 := Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp ha hoffB) hLm1) (Primrec.const 1)
  have hphi0 := primrec_concretePhiStateAt_raw.comp ((hnA.pair hL).pair (hphi.pair (hi.pair (Primrec.const 0))))
  have hpsi0 := primrec_concretePhiStateAt_raw.comp ((hnA.pair hL).pair (hpsi.pair (hi.pair (Primrec.const 0))))
  have hphi1 := primrec_concretePhiStateAt_raw.comp ((hnA.pair hL).pair (hphi.pair (hi.pair hk1)))
  have hpsi2 := primrec_concretePhiStateAt_raw.comp ((hnA.pair hL).pair (hpsi.pair (hi.pair hk2)))
  have hself := ha.pair (Primrec.const 0)
  have hbA := (Primrec.nat_add.comp hoffA (Primrec.nat_mul.comp hi hLm1)).pair hphi0
  have hbB := (Primrec.nat_add.comp hoffB (Primrec.nat_mul.comp hi hLm1)).pair hpsi0
  have caseMid := primrec_case10 (Primrec.nat_sub.comp ha hnG) hself
    ((Primrec.nat_add.comp hnG (Primrec.const 1)).pair
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hnA) hi))
    hself hbA hbA hbB hbB hself hself hself
  have caseA := Primrec.ite (PrimrecRel.comp Primrec.eq hdiv1 hi)
    ((Primrec.ite (PrimrecRel.comp Primrec.nat_lt hk1 hLm1)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hoffA (Primrec.nat_mul.comp hi hLm1)) hk1)
      (Primrec.nat_add.comp hnG (Primrec.const 4))).pair hphi1)
    ((Primrec.nat_add.comp hnG (Primrec.const 7)).pair (Primrec.const 0))
  have caseB := Primrec.ite (PrimrecRel.comp Primrec.eq hdiv2 hi)
    ((Primrec.ite (PrimrecRel.comp Primrec.nat_lt hk2 hLm1)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hoffB (Primrec.nat_mul.comp hi hLm1)) hk2)
      (Primrec.nat_add.comp hnG (Primrec.const 6))).pair hpsi2)
    ((Primrec.nat_add.comp hnG (Primrec.const 8)).pair (Primrec.const 0))
  have res := Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hnG)
    ((Primrec.nat_add.comp hnA hi).pair (Primrec.nat_add.comp (Primrec.const 3) ha))
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hoffA) caseMid
      (Primrec.ite (PrimrecRel.comp Primrec.nat_lt ha hoffB) caseA caseB))
  exact res.of_eq fun x => by
    dsimp only [rawTransIndex]
    split <;> try rfl
    split
    . rcases lt10_cases (x.2.2 - (x.1.numAlpha + x.1.phiWords.length)) (by omega) with
        h | h | h | h | h | h | h | h | h | h <;> simp [h]
    . split <;> rfl

private theorem primrec_compileRawEPCP_raw :
    Primrec (fun r : RawEPCP =>
      compileRawEPCP r.numAlpha r.phiWords.length r.padLen r.phiWords r.psiWords) := by
  have hf := primrec_rawEPCP_fields
  have hnA := hf.1
  have hL := hf.2.1
  have hphi := hf.2.2.1
  have hnI := Primrec.list_length.comp hphi
  have hnumQ : Primrec (fun r : RawEPCP => 3 + r.numAlpha + r.phiWords.length) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const 3) hnA) hnI
  have hnG : Primrec (fun r : RawEPCP => r.numAlpha + r.phiWords.length) :=
    Primrec.nat_add.comp hnA hnI
  have hLm1 : Primrec (fun r : RawEPCP => r.padLen - 1) :=
    Primrec.nat_sub.comp hL (Primrec.const 1)
  have hnumA : Primrec (fun r : RawEPCP =>
      (r.numAlpha + r.phiWords.length) + 10 + 2 * r.phiWords.length * (r.padLen - 1)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hnG (Primrec.const 10))
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hnI) hLm1)
  have htrans : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) =>
      concreteEPCPTrans x.1.numAlpha x.1.phiWords.length x.1.padLen
        x.1.phiWords x.1.psiWords x.2.1 x.2.2) := by
    have hr : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.1) := Primrec.fst
    have hq : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.1) := Primrec.fst.comp Primrec.snd
    have ha : Primrec (fun x : Prod RawEPCP (Prod Nat Nat) => x.2.2) := Primrec.snd.comp Primrec.snd
    have res := Primrec.ite (PrimrecRel.comp Primrec.eq hq (Primrec.const 0))
      (ha.pair (Primrec.const 0))
      (Primrec.ite (PrimrecRel.comp Primrec.eq hq (Primrec.const 1)) primrec_rawTransSharp
        (Primrec.ite (PrimrecRel.comp Primrec.eq hq (Primrec.const 2)) primrec_rawTransSharp
          (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hq
              (Primrec.nat_add.comp (Primrec.const 3) (hnA.comp hr)))
            primrec_rawTransAlpha primrec_rawTransIndex)))
    exact res.of_eq fun x => by
      dsimp only [concreteEPCPTrans]
      by_cases h0 : x.2.1 = 0 <;> by_cases h1 : x.2.1 = 1 <;> by_cases h2 : x.2.1 = 2 <;>
        simp [h0, h1, h2] <;> rfl
  have htab : Primrec (fun r : RawEPCP =>
      (List.range (3 + r.numAlpha + r.phiWords.length)).map (fun q =>
        (List.range ((r.numAlpha + r.phiWords.length) + 10 + 2 * r.phiWords.length * (r.padLen - 1))).map
          (fun a => concreteEPCPTrans r.numAlpha r.phiWords.length r.padLen
            r.phiWords r.psiWords q a))) :=
    primrec_list_map_pair (primrec_list_range.comp hnumQ)
      (primrec_list_map_pair
        (primrec_list_range.comp (hnumA.comp (Primrec.fst : Primrec (fun p : Prod RawEPCP Nat => p.1))))
        (htrans.comp
          ((Primrec.fst.comp (Primrec.fst : Primrec (fun p : Prod (Prod RawEPCP Nat) Nat => p.1))).pair
            ((Primrec.snd.comp (Primrec.fst : Primrec (fun p : Prod (Prod RawEPCP Nat) Nat => p.1))).pair
              (Primrec.snd : Primrec (fun p : Prod (Prod RawEPCP Nat) Nat => p.2))))))
  exact (Primrec.of_equiv_symm.comp (hnumQ.pair (hnumA.pair htab))).of_eq fun r => by rfl

/-- End-to-end compiler `compile2TagToConcreteAut` is primitive recursive (`Primrec`). -/
theorem primrec_compile2TagToConcreteAut : Primrec compile2TagToConcreteAut :=
  primrec_compileRawEPCP_raw.comp (primrec_compilePCPToRawEPCP.comp
    (primrec_compileMPCPToPCP.comp primrec_compile2TagToMPCP))

private theorem rePred_exists_listNat {A : Type} [Primcodable A]
    (chk : A -> List Nat -> Bool) (hchk : Primrec2 chk) :
    REPred (fun a : A => Exists fun w : List Nat => chk a w = true) := by
  have hdec0 : Primrec (Encodable.decode : Nat -> Option (List Nat)) := Primrec.decode
  have hnone : Primrec (fun _ : Prod A Nat => (none : Option Unit)) := Primrec.const none
  have hsome : Primrec2 (fun (p : Prod A Nat) (w : List Nat) => if chk p.1 w then some () else none) :=
    Primrec.ite (PrimrecRel.comp Primrec.eq
        (hchk.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const true))
      (Primrec.const (some ())) (Primrec.const none)
  have hdec : Primrec2 (fun (a : A) (c : Nat) =>
      match (Encodable.decode c : Option (List Nat)) with
      | none => (none : Option Unit)
      | some w => if chk a w then some () else none) :=
    (primrec_optCases (hdec0.comp Primrec.snd) hnone hsome).of_eq fun p => by
      dsimp only; cases (Encodable.decode p.2 : Option (List Nat)) <;> rfl
  have hf : Partrec (fun a : A => Nat.rfindOpt (fun c =>
      match (Encodable.decode c : Option (List Nat)) with
      | none => (none : Option Unit)
      | some w => if chk a w then some () else none)) :=
    Partrec.rfindOpt hdec.to_comp
  refine REPred.of_eq hf.dom_re fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  . intro h
    match h with
    | Exists.intro c (Exists.intro u hc) =>
      cases hdec : (Encodable.decode c : Option (List Nat)) with
      | none => rw [hdec] at hc; cases hc
      | some w =>
        rw [hdec] at hc
        by_cases hw : chk a w = true
        . exact Exists.intro w hw
        . simp [hw] at hc
  . intro h
    match h with
    | Exists.intro w hw =>
      refine Exists.intro (Encodable.encode w) (Exists.intro () ?_)
      simp [hw]

private theorem rePred_pullback {A B : Type} [Primcodable A] [Primcodable B]
    {P : Set A} {Q : Set B} {f : A -> B} (hf : Primrec f)
    (hiff : forall a, P a <-> Q (f a)) (hQ : REPred Q) : REPred P :=
  REPred.of_eq (hQ.comp hf.to_comp : REPred (fun a => Q (f a))) fun a => (hiff a).symm

private theorem not_re_not_comp_of_compl_many_one {A : Type} [Primcodable A]
    (P : Set A) {f : Prod (TagSystem 2) (List Nat) -> A} (hf : Primrec f)
    (hiff : forall p, P (f p) <-> Not (TwoTagHalting p)) :
    Not (REPred P) /\ Not (ComputablePred P) := by
  have hnotre : Not (REPred P) := fun hre =>
    minsky61_post_two_tag_undecidable.2.1 (rePred_pullback hf (fun p => (hiff p).symm) hre)
  exact And.intro hnotre fun hcomp => hnotre (ComputablePred.computable_iff_re_compl_re'.mp hcomp).1

private theorem not_re_compl_not_comp_of_many_one {A : Type} [Primcodable A]
    (P : Set A) {f : Prod (TagSystem 2) (List Nat) -> A} (hf : Primrec f)
    (hiff : forall p, TwoTagHalting p <-> P (f p))
    (hre : REPred P) : REPred P /\ Not (REPred (compl P)) /\ Not (ComputablePred P) := by
  have hnotcore : Not (REPred (compl P)) := fun hc =>
    minsky61_post_two_tag_undecidable.2.1
      (rePred_pullback hf (fun p => not_congr (hiff p)) hc)
  have hnotcomp : Not (ComputablePred P) := fun hcomp =>
    hnotcore (ComputablePred.computable_iff_re_compl_re'.mp hcomp).2
  exact And.intro hre (And.intro hnotcore hnotcomp)

private theorem primrec_tilesProj {I : Type} [Primcodable I]
    {tiles : I -> List (Prod (List Nat) (List Nat))} (htiles : Primrec tiles) (fstSide : Bool) :
    Primrec2 (fun (inst : I) (w : List Nat) =>
      w.flatMap (fun i =>
        let p := (tiles inst)[i]?.getD (Prod.mk ([] : List Nat) ([] : List Nat))
        if fstSide then p.1 else p.2)) := by
  have hget : Primrec (fun q : Prod (Prod I (List Nat)) Nat => (tiles q.1.1)[q.2]?) :=
    Primrec.list_getElem?.comp (htiles.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hnil : Primrec (fun _ : Prod (Prod I (List Nat)) Nat =>
      Prod.mk ([] : List Nat) ([] : List Nat)) :=
    Primrec.const (Prod.mk ([] : List Nat) ([] : List Nat))
  have hsome : Primrec2 (fun (_ : Prod (Prod I (List Nat)) Nat)
      (p : Prod (List Nat) (List Nat)) => p) := Primrec.snd
  have hpair : Primrec (fun q : Prod (Prod I (List Nat)) Nat =>
      (tiles q.1.1)[q.2]?.getD (Prod.mk ([] : List Nat) ([] : List Nat))) :=
    (primrec_optCases hget hnil hsome).of_eq fun q => by
      dsimp only; cases (tiles q.1.1)[q.2]? <;> rfl
  have hstep : Primrec2 (fun (q : Prod I (List Nat)) (i : Nat) =>
      let p := (tiles q.1)[i]?.getD (Prod.mk ([] : List Nat) ([] : List Nat))
      if fstSide then p.1 else p.2) := by
    cases fstSide
    . exact (Primrec.snd.comp hpair).of_eq fun _ => rfl
    . exact (Primrec.fst.comp hpair).of_eq fun _ => rfl
  exact (primrec_list_flatMap Primrec.snd hstep).of_eq fun _ => rfl

private theorem primrec_mpcpTop : Primrec2 mpcpTop := by
  have hm : Primrec (fun inst : MPCPInstance => Prod.mk inst.numAlpha inst.tiles) :=
    Primrec.of_equiv (e := mpcpInstanceEquiv)
  exact (primrec_tilesProj (Primrec.snd.comp hm) true).of_eq fun _ => rfl

private theorem primrec_mpcpBot : Primrec2 mpcpBot := by
  have hm : Primrec (fun inst : MPCPInstance => Prod.mk inst.numAlpha inst.tiles) :=
    Primrec.of_equiv (e := mpcpInstanceEquiv)
  exact (primrec_tilesProj (Primrec.snd.comp hm) false).of_eq fun _ => rfl

private theorem primrec_pcpTop : Primrec2 pcpTop := by
  have hp : Primrec (fun inst : PCPInstance => Prod.mk inst.numAlpha inst.tiles) :=
    Primrec.of_equiv (e := pcpInstanceEquiv)
  exact (primrec_tilesProj (Primrec.snd.comp hp) true).of_eq fun _ => rfl

private theorem primrec_pcpBot : Primrec2 pcpBot := by
  have hp : Primrec (fun inst : PCPInstance => Prod.mk inst.numAlpha inst.tiles) :=
    Primrec.of_equiv (e := pcpInstanceEquiv)
  exact (primrec_tilesProj (Primrec.snd.comp hp) false).of_eq fun _ => rfl

/-- `MPCPHasSolution` is recursively enumerable (`REPred`), its complement is not `REPred`,
and it is undecidable (`Not (ComputablePred MPCPHasSolution)`). -/
theorem mpcpHasSolution_undecidable :
    REPred MPCPHasSolution /\ Not (REPred (compl MPCPHasSolution)) /\
      Not (ComputablePred MPCPHasSolution) := by
  have hmpcp_re : REPred MPCPHasSolution := by
    let chk : MPCPInstance -> List Nat -> Bool := fun inst w =>
      decide (w.head? = some 0) && w.all (fun i => decide (i < inst.tiles.length)) &&
        decide (mpcpTop inst w = mpcpBot inst w)
    have hm : Primrec (fun inst : MPCPInstance => Prod.mk inst.numAlpha inst.tiles) :=
      Primrec.of_equiv (e := mpcpInstanceEquiv)
    have htiles : Primrec (fun inst : MPCPInstance => inst.tiles) := Primrec.snd.comp hm
    have hhead : Primrec (fun w : List Nat => w.head?) := by
      have hcons : Primrec2 (fun (_ : List Nat) (p : Prod Nat (List Nat)) => some p.1) :=
        Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)
      exact (primrec_listCases
        Primrec.id (Primrec.const (none : Option Nat)) hcons).of_eq fun w => by
        cases w <;> rfl
    have hb1 : Primrec (fun q : Prod MPCPInstance (List Nat) => decide (q.2.head? = some 0)) :=
      (PrimrecRel.comp Primrec.eq (hhead.comp Primrec.snd) (Primrec.const (some 0))).decide
    have hb2 : Primrec (fun q : Prod MPCPInstance (List Nat) =>
        q.2.all (fun i => decide (i < q.1.tiles.length))) :=
      primrec_list_all Primrec.snd ((PrimrecRel.comp Primrec.nat_lt
        (Primrec.snd : Primrec (fun q : Prod (Prod MPCPInstance (List Nat)) Nat => q.2))
        (Primrec.list_length.comp (htiles.comp (Primrec.fst.comp Primrec.fst)))).decide)
    have hb3 : Primrec (fun q : Prod MPCPInstance (List Nat) => decide (mpcpTop q.1 q.2 = mpcpBot q.1 q.2)) :=
      (PrimrecRel.comp Primrec.eq primrec_mpcpTop primrec_mpcpBot).decide
    have hchk : Primrec2 chk :=
      (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3).of_eq fun _ => rfl
    refine (rePred_exists_listNat chk hchk).of_eq fun inst => ?_
    simp only [MPCPHasSolution, chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  exact not_re_compl_not_comp_of_many_one MPCPHasSolution
    (primrec_compile2TagToMPCP.of_eq fun p => rfl)
    (fun p => by simpa [Prod.mk.eta] using twoTagHalting_iff_mpcp p.1 p.2) hmpcp_re

/-- `PCPHasSolution` is `REPred`, its complement is not `REPred`, and it is undecidable. -/
theorem pcpHasSolution_undecidable :
    REPred PCPHasSolution /\ Not (REPred (compl PCPHasSolution)) /\
      Not (ComputablePred PCPHasSolution) := by
  have hpcp_re : REPred PCPHasSolution := by
    let chk : PCPInstance -> List Nat -> Bool := fun inst w =>
      !(w.isEmpty) && w.all (fun i => decide (i < inst.tiles.length)) &&
        decide (pcpTop inst w = pcpBot inst w)
    have hp : Primrec (fun inst : PCPInstance => Prod.mk inst.numAlpha inst.tiles) :=
      Primrec.of_equiv (e := pcpInstanceEquiv)
    have htiles : Primrec (fun inst : PCPInstance => inst.tiles) := Primrec.snd.comp hp
    have hemp : Primrec (fun w : List Nat => w.isEmpty) :=
      (primrec_listCases
        Primrec.id (Primrec.const true) (Primrec2.const false)).of_eq fun w => by
        cases w <;> rfl
    have hb1 : Primrec (fun q : Prod PCPInstance (List Nat) => !(q.2.isEmpty)) :=
      Primrec.not.comp (hemp.comp Primrec.snd)
    have hb2 : Primrec (fun q : Prod PCPInstance (List Nat) =>
        q.2.all (fun i => decide (i < q.1.tiles.length))) :=
      primrec_list_all Primrec.snd ((PrimrecRel.comp Primrec.nat_lt
        (Primrec.snd : Primrec (fun q : Prod (Prod PCPInstance (List Nat)) Nat => q.2))
        (Primrec.list_length.comp (htiles.comp (Primrec.fst.comp Primrec.fst)))).decide)
    have hb3 : Primrec (fun q : Prod PCPInstance (List Nat) => decide (pcpTop q.1 q.2 = pcpBot q.1 q.2)) :=
      (PrimrecRel.comp Primrec.eq primrec_pcpTop primrec_pcpBot).decide
    have hchk : Primrec2 chk :=
      (Primrec.and.comp (Primrec.and.comp hb1 hb2) hb3).of_eq fun _ => rfl
    refine (rePred_exists_listNat chk hchk).of_eq fun inst => ?_
    simp only [PCPHasSolution, chk, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem, decide_eq_true_eq, List.all_eq_true, and_assoc]
    constructor <;> intro h <;> match h with
      | Exists.intro w h =>
        refine Exists.intro w ?_
        try simp_all [List.eq_nil_iff_forall_not_mem]
  have hf : Primrec (fun p : Prod (TagSystem 2) (List Nat) =>
      compileMPCPToPCP (compile2TagToMPCP p.1 p.2)) :=
    primrec_compileMPCPToPCP.comp primrec_compile2TagToMPCP
  exact not_re_compl_not_comp_of_many_one PCPHasSolution hf
    (fun p => show TwoTagHalting p <-> _ from
      (by simpa [Prod.mk.eta] using twoTagHalting_iff_mpcp p.1 p.2 :
        TwoTagHalting p <-> MPCPHasSolution (compile2TagToMPCP p.1 p.2)).trans
        (mpcp_iff_pcp _ (compile2TagToMPCP_wellFormed p.1 p.2))) hpcp_re

/-- Non-recursively-enumerable complement and undecidability of `RawEPCPHasSolution`. -/
theorem rawEPCPHasSolution_undecidable :
    Not (REPred (compl RawEPCPHasSolution)) /\ Not (ComputablePred RawEPCPHasSolution) := by
  have hf : Primrec (fun p : Prod (TagSystem 2) (List Nat) =>
      compilePCPToRawEPCP (compileMPCPToPCP (compile2TagToMPCP p.1 p.2))) :=
    primrec_compilePCPToRawEPCP.comp (primrec_compileMPCPToPCP.comp primrec_compile2TagToMPCP)
  have hiff : forall p, TwoTagHalting p <-> RawEPCPHasSolution
      (compilePCPToRawEPCP (compileMPCPToPCP (compile2TagToMPCP p.1 p.2))) := fun p =>
    ((by simpa [Prod.mk.eta] using twoTagHalting_iff_mpcp p.1 p.2 :
        TwoTagHalting p <-> MPCPHasSolution (compile2TagToMPCP p.1 p.2)).trans
      (mpcp_iff_pcp _ (compile2TagToMPCP_wellFormed p.1 p.2))).trans
      (pcp_iff_rawEPCP _ (compileMPCPToPCP_wellFormed _ (compile2TagToMPCP_wellFormed p.1 p.2)))
  have h1 := not_re_not_comp_of_compl_many_one (compl RawEPCPHasSolution) hf
    (fun p => not_congr (hiff p).symm)
  refine And.intro h1.1 fun hcomp => ?_
  match hcomp with
  | Exists.intro d hd =>
    exact minsky61_post_two_tag_undecidable.2.2
      (Exists.intro (Classical.decPred TwoTagHalting) ((hd.comp hf.to_comp).of_eq fun p => by
        simp only [decide_eq_decide]
        exact (hiff p).symm))

/-- Undecidability of monoid freeness (`ConcreteAutMonoidFree`) on finite S-automata. -/
theorem concreteAutMonoidFree_undecidable :
    Not (REPred ConcreteAutMonoidFree) /\ Not (ComputablePred ConcreteAutMonoidFree) :=
  not_re_not_comp_of_compl_many_one ConcreteAutMonoidFree primrec_compile2TagToConcreteAut
    (fun p => (twoTagHalting_iff_not_concrete_six_props p).1)

/-- **Theorem 4.14 (D'Angeli-Rodaro-Wachter, MFCS 2024):**
Deciding whether the automaton monoid `AutMonoid T` of a finite S-automaton is freely
presented by its non-identity generators `(Q \ Id)^*` (`ConcreteAutMonoidFreePres`) is
neither recursively enumerable nor computable. -/
theorem concreteAutMonoidFreePres_undecidable :
    Not (REPred ConcreteAutMonoidFreePres) /\ Not (ComputablePred ConcreteAutMonoidFreePres) :=
  not_re_not_comp_of_compl_many_one ConcreteAutMonoidFreePres primrec_compile2TagToConcreteAut
    (fun p => (twoTagHalting_iff_not_concrete_six_props p).2.1)

/-- Undecidability of left cancellativity (`ConcreteAutMonoidLeftCancellative`). -/
theorem concreteAutMonoidLeftCancellative_undecidable :
    Not (REPred ConcreteAutMonoidLeftCancellative) /\
      Not (ComputablePred ConcreteAutMonoidLeftCancellative) :=
  not_re_not_comp_of_compl_many_one ConcreteAutMonoidLeftCancellative primrec_compile2TagToConcreteAut
    (fun p => (twoTagHalting_iff_not_concrete_six_props p).2.2.1)

/-- Undecidability of equidivisibility (`ConcreteAutMonoidEquidivisible`). -/
theorem concreteAutMonoidEquidivisible_undecidable :
    Not (REPred ConcreteAutMonoidEquidivisible) /\
      Not (ComputablePred ConcreteAutMonoidEquidivisible) :=
  not_re_not_comp_of_compl_many_one ConcreteAutMonoidEquidivisible primrec_compile2TagToConcreteAut
    (fun p => (twoTagHalting_iff_not_concrete_six_props p).2.2.2.1)

/-- Undecidability of homomorphism extension (`ConcreteAutHomExt`). -/
theorem concreteAutHomExt_undecidable :
    Not (REPred ConcreteAutHomExt) /\ Not (ComputablePred ConcreteAutHomExt) :=
  not_re_not_comp_of_compl_many_one ConcreteAutHomExt primrec_compile2TagToConcreteAut
    (fun p => (twoTagHalting_iff_not_concrete_six_props p).2.2.2.2.1)

/-- Undecidability of isomorphism extension (`ConcreteAutIsoExt`). -/
theorem concreteAutIsoExt_undecidable :
    Not (REPred ConcreteAutIsoExt) /\ Not (ComputablePred ConcreteAutIsoExt) :=
  not_re_not_comp_of_compl_many_one ConcreteAutIsoExt primrec_compile2TagToConcreteAut
    (fun p => (twoTagHalting_iff_not_concrete_six_props p).2.2.2.2.2)

/-- Combined master theorem bundling Proposition 2.7 non-freeness contrasts, intermediate
`MPCP`/`PCP` undecidability, and all six undecidable automaton monoid properties of
D'Angeli-Rodaro-Wachter (MFCS 2024). -/
theorem dangeliRW24_freeness_undecidable_suite :
    (forall (R : Type), (exists x y : R, Ne x y) ->
      IsFreeMonoid (AutMonoid (ex27WithIdAut R)) /\
        Not (IsFreeSemigroup (AutSemigroup (ex27WithIdAut R)))) /\
    (forall inst : EPCPInstance, Not (IsFreeSemigroup (AutSemigroup (sec4Aut inst)))) /\
    (REPred MPCPHasSolution /\ Not (REPred (compl MPCPHasSolution)) /\
      Not (ComputablePred MPCPHasSolution)) /\
    (REPred PCPHasSolution /\ Not (REPred (compl PCPHasSolution)) /\
      Not (ComputablePred PCPHasSolution)) /\
    (Not (REPred (compl RawEPCPHasSolution)) /\ Not (ComputablePred RawEPCPHasSolution)) /\
    (Not (REPred ConcreteAutMonoidFree) /\ Not (ComputablePred ConcreteAutMonoidFree)) /\
    (Not (REPred ConcreteAutMonoidFreePres) /\ Not (ComputablePred ConcreteAutMonoidFreePres)) /\
    (Not (REPred ConcreteAutMonoidLeftCancellative) /\
      Not (ComputablePred ConcreteAutMonoidLeftCancellative)) /\
    (Not (REPred ConcreteAutMonoidEquidivisible) /\
      Not (ComputablePred ConcreteAutMonoidEquidivisible)) /\
    (Not (REPred ConcreteAutHomExt) /\ Not (ComputablePred ConcreteAutHomExt)) /\
    (Not (REPred ConcreteAutIsoExt) /\ Not (ComputablePred ConcreteAutIsoExt)) :=
  And.intro ex27WithId_prop2_7_contrast
    (And.intro sec4_semigroup_not_free
      (And.intro mpcpHasSolution_undecidable
        (And.intro pcpHasSolution_undecidable
          (And.intro rawEPCPHasSolution_undecidable
            (And.intro concreteAutMonoidFree_undecidable
              (And.intro concreteAutMonoidFreePres_undecidable
                (And.intro concreteAutMonoidLeftCancellative_undecidable
                  (And.intro concreteAutMonoidEquidivisible_undecidable
                    (And.intro concreteAutHomExt_undecidable concreteAutIsoExt_undecidable)))))))))
