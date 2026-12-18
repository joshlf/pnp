/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAngeliRW24MealyMonoidCore
import PNP.DAngeliRW24EPCPAutomatonCore
import PNP.DAngeliRW24TagReductionCore
import PNP.DAngeliRW24FreenessUndecidabilityTheorem

/-!
# Automaton Monoid Freeness Undecidability Atlas (`D'Angeli-Rodaro-Wachter 2024`)

Top-level synthesis atlas for Section 4 and the end-to-end Post `2`-Tag undecidability chain of
Daniele D'Angeli, Emanuele Rodaro, and Jan Philipp Wachter, *"The Freeness Problem for Automaton
Semigroups"* (*49th MFCS 2024*, LIPIcs Vol. 306, Art. 44, `doi:10.4230/LIPIcs.MFCS.2024.44`;
extended version `arXiv:2402.01372v2`).

## Architecture Across Modules

1. **`PNP.DAngeliRW24MealyMonoidCore` (Zero-Mathlib):**
   Complete S-automata (`CompleteSAutomaton`), cross-diagram actions `(actWord, dualAct)`, congruence
   monoid `AutMonoid T` and semigroup `AutSemigroup T`, Fact 2.1 (cancellativity of free monoids
   and free semigroups), Fact 2.2 (Levi's Lemma `levi_lemma_iff`), Example 2.7 (`ex27Aut`,
   `ex27WithIdAut`), `|R| = 1` collapse (`ex27_unit_not_free`), and `ConcreteSAutomaton` transport.
2. **`PNP.DAngeliRW24EPCPAutomatonCore` (Zero-Mathlib):**
   Equal-length padded PCP (`EPCPInstance`, `padLen >= 2`), Section 4 transducer `sec4Aut` with
   corrected alphabet cardinality `|Gamma| + 10 + 2|I|(L - 1)`, `sec4_prop4_7`, `sec4_cor4_8`,
   `sec4_lem4_10_compatible`, `sec4_properLengthFn`, `sec4_lem4_12_piPrime_iso`,
   `sec4_lem4_13_solution`, `sec4_six_way_equivalence`, and concrete compiler `compileEPCPToConcrete`.
3. **`PNP.DAngeliRW24TagReductionCore` (`TwoTagHalting <=_m MPCP <=_m PCP`):**
   Constructive single-head and ack-bounce `2`-Tag simulation (`compile2TagToMPCP`,
   `twoTagHalting_iff_mpcp`) and star-interleaving reduction (`compileMPCPToPCP`, `mpcp_iff_pcp`).
4. **`PNP.DAngeliRW24FreenessUndecidabilityTheorem` (`PCP <=_m ePCP <=_m ConcreteSAutomaton`):**
   Proposition 2.7 contrast (`ex27WithId_prop2_7_contrast`, `sec4_semigroup_not_free`), primitive
   recursive end-to-end compiler `compile2TagToConcreteAut`, equivalence
   `twoTagHalting_iff_not_concrete_six_props`, and undecidability (`Not REPred /\ Not ComputablePred`)
   for all six concrete automaton monoid problems including `Theorem 4.14`
   (`concreteAutMonoidFreePres_undecidable`).
5. **`PNP.DAngeliRW24AutomatonFreenessAtlas` (This Module, Zero Direct Mathlib Imports):**
   Concrete finite witnesses for halting and looping `2`-Tag instances compiled via
   `compile2TagToConcreteAut`, concrete `ePCP` YES/NO instances (`sampleYesEPCP`, `sampleNoEPCP`),
   sharpness boundary witnesses (`|R| = 1`, Proposition 2.7, `mu = 0` tail separation, `padLen >= 2`),
   and the unified `DAngeliRW24PaperBundle` master certification.
-/

set_option autoImplicit false

namespace PNP.DAngeliRW24AutomatonFreenessAtlas

open PNP.DAngeliRW24MealyMonoidCore
open PNP.DAngeliRW24EPCPAutomatonCore
open PNP.DAngeliRW24TagReductionCore
open PNP.DAngeliRW24FreenessUndecidabilityTheorem
open PNP.Minsky61

/-! ## Section 1: Concrete `2`-Tag, `ePCP`, and Sharpness Witnesses -/

/-- Concrete finite `ConcreteSAutomaton` obtained by compiling the halting Post `2`-Tag instance
`(sampleHalting2Tag, [0, 1, 2, 1])` via `compile2TagToConcreteAut`. -/
def sampleHalting2TagConcreteAut : ConcreteSAutomaton :=
  compile2TagToConcreteAut (sampleHalting2Tag, [0, 1, 2, 1])

/-- **Concrete Halting `2`-Tag Witness:** `sampleHalting2Tag` halts from `[0, 1, 2, 1]` in `3`
steps (`sampleHalting2Tag_trace`), so `sampleHalting2TagConcreteAut` is well-formed and falsifies
all six monoid freeness, free presentation, cancellativity, equidivisibility, and extension
properties simultaneously. -/
theorem sampleHalting2Tag_concrete_witness :
    sampleHalting2TagConcreteAut.WellFormed /\
    TwoTagHalting (sampleHalting2Tag, [0, 1, 2, 1]) /\
    Not (ConcreteAutMonoidFree sampleHalting2TagConcreteAut) /\
    Not (ConcreteAutMonoidFreePres sampleHalting2TagConcreteAut) /\
    Not (ConcreteAutMonoidLeftCancellative sampleHalting2TagConcreteAut) /\
    Not (ConcreteAutMonoidEquidivisible sampleHalting2TagConcreteAut) /\
    Not (ConcreteAutHomExt sampleHalting2TagConcreteAut) /\
    Not (ConcreteAutIsoExt sampleHalting2TagConcreteAut) := by
  have hwf : sampleHalting2TagConcreteAut.WellFormed :=
    compile2TagToConcreteAut_wellFormed (sampleHalting2Tag, [0, 1, 2, 1])
  have hhalt : TwoTagHalting (sampleHalting2Tag, [0, 1, 2, 1]) :=
    Exists.intro 3 (Exists.intro [1] sampleHalting2Tag_trace)
  have hsix := twoTagHalting_iff_not_concrete_six_props (sampleHalting2Tag, [0, 1, 2, 1])
  exact And.intro hwf (And.intro hhalt
    (And.intro (fun h => (hsix.1.mp h) hhalt)
      (And.intro (fun h => (hsix.2.1.mp h) hhalt)
        (And.intro (fun h => (hsix.2.2.1.mp h) hhalt)
          (And.intro (fun h => (hsix.2.2.2.1.mp h) hhalt)
            (And.intro (fun h => (hsix.2.2.2.2.1.mp h) hhalt)
              (fun h => (hsix.2.2.2.2.2.mp h) hhalt)))))))

/-- Concrete finite `ConcreteSAutomaton` obtained by compiling the non-halting periodic Post
`2`-Tag instance `(sampleLoop2Tag, [0, 0])` via `compile2TagToConcreteAut`. -/
def sampleLoop2TagConcreteAut : ConcreteSAutomaton :=
  compile2TagToConcreteAut (sampleLoop2Tag, [0, 0])

/-- **Concrete Looping `2`-Tag Witness:** `sampleLoop2Tag` never halts from `[0, 0]`
(`sampleLoop2Tag_never_halts`), so `sampleLoop2TagConcreteAut` is well-formed and satisfies all
six monoid freeness, free presentation, cancellativity, equidivisibility, and extension properties
simultaneously. -/
theorem sampleLoop2Tag_concrete_witness :
    sampleLoop2TagConcreteAut.WellFormed /\
    Not (TwoTagHalting (sampleLoop2Tag, [0, 0])) /\
    ConcreteAutMonoidFree sampleLoop2TagConcreteAut /\
    ConcreteAutMonoidFreePres sampleLoop2TagConcreteAut /\
    ConcreteAutMonoidLeftCancellative sampleLoop2TagConcreteAut /\
    ConcreteAutMonoidEquidivisible sampleLoop2TagConcreteAut /\
    ConcreteAutHomExt sampleLoop2TagConcreteAut /\
    ConcreteAutIsoExt sampleLoop2TagConcreteAut := by
  have hwf : sampleLoop2TagConcreteAut.WellFormed :=
    compile2TagToConcreteAut_wellFormed (sampleLoop2Tag, [0, 0])
  have hno : Not (TwoTagHalting (sampleLoop2Tag, [0, 0])) := sampleLoop2Tag_never_halts.2
  have hsix := twoTagHalting_iff_not_concrete_six_props (sampleLoop2Tag, [0, 0])
  exact And.intro hwf (And.intro hno
    (And.intro (hsix.1.mpr hno)
      (And.intro (hsix.2.1.mpr hno)
        (And.intro (hsix.2.2.1.mpr hno)
          (And.intro (hsix.2.2.2.1.mpr hno)
            (And.intro (hsix.2.2.2.2.1.mpr hno) (hsix.2.2.2.2.2.mpr hno)))))))

/-- Concrete solvable `ePCP` instance (`|Lambda| = 1`, `|I| = 1`, `L = 2`):
`phi(0) = [0, e]` and `psi(0) = [e, 0]`, yielding a `5`-state, `14`-letter transducer. -/
def sampleYesEPCP : EPCPInstance where
  numAlpha := 1
  numIndices := 1
  padLen := 2
  phi _ := [some (Fin.mk 0 Nat.zero_lt_one), none]
  psi _ := [none, some (Fin.mk 0 Nat.zero_lt_one)]
  hPhiLen _ := rfl
  hPsiLen _ := rfl
  hPadLen := Nat.le_refl 2
  hNonTriv := Nat.le_refl 2

/-- **Concrete Solvable `ePCP` Witness (`5` States, `14` Letters):**
`w = [0]` solves `sampleYesEPCP`, yielding `#_1 L([0]) #_1 =_T #_1 L([0]) #_2` (`sec4_prop4_7`),
refuting left cancellativity, freeness, and equidivisibility of `AutMonoid (sec4Aut sampleYesEPCP)`,
and refuting all six concrete properties of `compileEPCPToConcrete sampleYesEPCP`. -/
theorem sampleYesEPCP_witness :
    (compileEPCPToConcrete sampleYesEPCP).numStates = 5 /\
    (compileEPCPToConcrete sampleYesEPCP).numAlpha = 14 /\
    (compileEPCPToConcrete sampleYesEPCP).WellFormed /\
    EPCPHasSolution sampleYesEPCP /\
    AutEq (sec4Aut sampleYesEPCP)
      ([Sec4State.sharp1] ++ lHomStates sampleYesEPCP [Fin.mk 0 Nat.zero_lt_one] ++
        [Sec4State.sharp1])
      ([Sec4State.sharp1] ++ lHomStates sampleYesEPCP [Fin.mk 0 Nat.zero_lt_one] ++
        [Sec4State.sharp2]) /\
    Not (IsLeftCancellative (AutMonoid (sec4Aut sampleYesEPCP))) /\
    Not (IsFreeMonoid (AutMonoid (sec4Aut sampleYesEPCP))) /\
    Not (IsEquidivisibleMonoid (AutMonoid (sec4Aut sampleYesEPCP))) /\
    Not (ConcreteAutMonoidFree (compileEPCPToConcrete sampleYesEPCP)) /\
    Not (ConcreteAutMonoidFreePres (compileEPCPToConcrete sampleYesEPCP)) /\
    Not (ConcreteAutMonoidLeftCancellative (compileEPCPToConcrete sampleYesEPCP)) /\
    Not (ConcreteAutMonoidEquidivisible (compileEPCPToConcrete sampleYesEPCP)) /\
    Not (ConcreteAutHomExt (compileEPCPToConcrete sampleYesEPCP)) /\
    Not (ConcreteAutIsoExt (compileEPCPToConcrete sampleYesEPCP)) := by
  have hsol : EPCPHasSolution sampleYesEPCP :=
    Exists.intro (Prod.mk (Fin.mk 0 Nat.zero_lt_one) []) rfl
  have hprop := sec4_prop4_7 sampleYesEPCP (Prod.mk (Fin.mk 0 Nat.zero_lt_one) []) rfl
  have hcor := sec4_cor4_8 sampleYesEPCP hsol
  have hsix := concrete_epcp_six_properties_iff sampleYesEPCP
  exact And.intro rfl (And.intro rfl (And.intro (compileEPCPToConcrete_wellFormed sampleYesEPCP)
    (And.intro hsol (And.intro hprop (And.intro hcor.1 (And.intro hcor.2.1 (And.intro hcor.2.2
      (And.intro (fun h => (hsix.1.mp h) hsol)
        (And.intro (fun h => (hsix.2.1.mp h) hsol)
          (And.intro (fun h => (hsix.2.2.1.mp h) hsol)
            (And.intro (fun h => (hsix.2.2.2.1.mp h) hsol)
              (And.intro (fun h => (hsix.2.2.2.2.1.mp h) hsol)
                (fun h => (hsix.2.2.2.2.2.mp h) hsol)))))))))))))

/-- Concrete unsolvable `ePCP` instance (`|Lambda| = 1`, `|I| = 1`, `L = 2`):
`phi(0) = [0, 0]` (`2` non-`e` letters) and `psi(0) = [0, e]` (`1` non-`e` letter). -/
def sampleNoEPCP : EPCPInstance where
  numAlpha := 1
  numIndices := 1
  padLen := 2
  phi _ := [some (Fin.mk 0 Nat.zero_lt_one), some (Fin.mk 0 Nat.zero_lt_one)]
  psi _ := [some (Fin.mk 0 Nat.zero_lt_one), none]
  hPhiLen _ := rfl
  hPsiLen _ := rfl
  hPadLen := Nat.le_refl 2
  hNonTriv := Nat.le_refl 2

-- Proof that `sampleNoEPCP` has no solution by non-`e` length mismatch (`2 * |w| != |w|`).
private theorem sampleNoEPCP_no_solution : Not (EPCPHasSolution sampleNoEPCP) := by
  have hphi_len : forall ws : List (Fin sampleNoEPCP.numIndices),
      (piRHat (ws.flatMap (liftPhiWord sampleNoEPCP))).length = 2 * ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons i is ih =>
      have h1 : (piRHat (liftPhiWord sampleNoEPCP i)).length = 2 := by
        have hi : i = Fin.mk 0 Nat.zero_lt_one := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi
        rfl
      rw [List.flatMap_cons, piRHat, List.filterMap_append, List.length_append]
      change (piRHat (liftPhiWord sampleNoEPCP i)).length +
          (piRHat (is.flatMap (liftPhiWord sampleNoEPCP))).length = _
      rw [h1, ih, List.length_cons]
      omega
  have hpsi_len : forall ws : List (Fin sampleNoEPCP.numIndices),
      (piRHat (ws.flatMap (liftPsiWord sampleNoEPCP))).length = ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons i is ih =>
      have h1 : (piRHat (liftPsiWord sampleNoEPCP i)).length = 1 := by
        have hi : i = Fin.mk 0 Nat.zero_lt_one := Fin.ext (Nat.lt_one_iff.mp i.isLt)
        subst hi
        rfl
      rw [List.flatMap_cons, piRHat, List.filterMap_append, List.length_append]
      change (piRHat (liftPsiWord sampleNoEPCP i)).length +
          (piRHat (is.flatMap (liftPsiWord sampleNoEPCP))).length = _
      rw [h1, ih, List.length_cons]
      omega
  intro hsol
  cases hsol with
  | intro w hw =>
    have hlen : (piRHat (w.toList.flatMap (liftPhiWord sampleNoEPCP))).length =
        (piRHat (w.toList.flatMap (liftPsiWord sampleNoEPCP))).length :=
      congrArg List.length hw
    rw [hphi_len w.toList, hpsi_len w.toList] at hlen
    have hpos : 0 < w.toList.length := by
      change 0 < (w.1 :: w.2).length
      rw [List.length_cons]
      exact Nat.succ_pos _
    omega

/-- **Concrete Unsolvable `ePCP` Witness (`5` States, `14` Letters):**
`sampleNoEPCP` has no solution, so `AutMonoid (sec4Aut sampleNoEPCP)` is free (isomorphic to
`(Q \ {e})^*`), all six concrete properties hold on `compileEPCPToConcrete sampleNoEPCP`, yet its
generated semigroup `AutSemigroup (sec4Aut sampleNoEPCP)` remains non-free (`Proposition 2.7`). -/
theorem sampleNoEPCP_witness :
    (compileEPCPToConcrete sampleNoEPCP).numStates = 5 /\
    (compileEPCPToConcrete sampleNoEPCP).numAlpha = 14 /\
    (compileEPCPToConcrete sampleNoEPCP).WellFormed /\
    Not (EPCPHasSolution sampleNoEPCP) /\
    IsFreeMonoid (AutMonoid (sec4Aut sampleNoEPCP)) /\
    MonoidsIso (AutMonoid (sec4Aut sampleNoEPCP)) (List (QWithoutE sampleNoEPCP)) /\
    Not (IsFreeSemigroup (AutSemigroup (sec4Aut sampleNoEPCP))) /\
    ConcreteAutMonoidFree (compileEPCPToConcrete sampleNoEPCP) /\
    ConcreteAutMonoidFreePres (compileEPCPToConcrete sampleNoEPCP) /\
    ConcreteAutMonoidLeftCancellative (compileEPCPToConcrete sampleNoEPCP) /\
    ConcreteAutMonoidEquidivisible (compileEPCPToConcrete sampleNoEPCP) /\
    ConcreteAutHomExt (compileEPCPToConcrete sampleNoEPCP) /\
    ConcreteAutIsoExt (compileEPCPToConcrete sampleNoEPCP) := by
  have hno := sampleNoEPCP_no_solution
  have h4 := sec4_six_way_equivalence sampleNoEPCP
  have hfree : IsFreeMonoid (AutMonoid (sec4Aut sampleNoEPCP)) := h4.1.mp hno
  have hiso : MonoidsIso (AutMonoid (sec4Aut sampleNoEPCP)) (List (QWithoutE sampleNoEPCP)) :=
    h4.2.1.mp hfree
  have hsix := concrete_epcp_six_properties_iff sampleNoEPCP
  exact And.intro rfl (And.intro rfl (And.intro (compileEPCPToConcrete_wellFormed sampleNoEPCP)
    (And.intro hno (And.intro hfree (And.intro hiso (And.intro (sec4_semigroup_not_free sampleNoEPCP)
      (And.intro (hsix.1.mpr hno)
        (And.intro (hsix.2.1.mpr hno)
          (And.intro (hsix.2.2.1.mpr hno)
            (And.intro (hsix.2.2.2.1.mpr hno)
              (And.intro (hsix.2.2.2.2.1.mpr hno) (hsix.2.2.2.2.2.mpr hno))))))))))))

/-- **Sharpness Controls (`|R| = 1`, `Prop 2.7`, `mu = 0` Tail, `L >= 2`):**
1. Unary alphabet collapse: `ex27Aut Unit` satisfies `[()] =_T [(), ()]` and is not free.
2. Monoid vs. semigroup sharpness (`Proposition 2.7`): `AutMonoid (ex27WithIdAut Bool)` is free
   while `AutSemigroup (ex27WithIdAut Bool)` is not free.
3. Residual `mu = 0` tail sharpness: `[#_1, a0]` and `[#_1, a0, a0]` in `sec4Aut sampleNoEPCP`
   share `#`-block count `1` and identical `#`-block prefixes, yet differ in `sec4_properLengthFn`
   (`2 != 3`) and are therefore distinct in `AutMonoid (sec4Aut sampleNoEPCP)`.
4. Uniform padding lower bound: every `EPCPInstance` enforces `2 <= padLen`. -/
theorem sharpness_controls_witness :
    (AutEq (ex27Aut Unit) [()] [(), ()] /\ Not (IsFreeSemigroup (AutSemigroup (ex27Aut Unit)))) /\
    (IsFreeMonoid (AutMonoid (ex27WithIdAut Bool)) /\
      Not (IsFreeSemigroup (AutSemigroup (ex27WithIdAut Bool)))) /\
    (let a0 : Sec4State sampleNoEPCP := Sec4State.rhat (some (Sum.inl (Fin.mk 0 Nat.zero_lt_one)))
     let p1 : List (Sec4State sampleNoEPCP) := [Sec4State.sharp1, a0]
     let p2 : List (Sec4State sampleNoEPCP) := [Sec4State.sharp1, a0, a0]
     (toBlocks p1).1.length = 1 /\
     (toBlocks p2).1.length = 1 /\
     (toBlocks p1).1.map (fun b => piRHat b.1) = (toBlocks p2).1.map (fun b => piRHat b.1) /\
     (sec4_properLengthFn sampleNoEPCP).fn (Quotient.mk (autMonoidSetoid (sec4Aut sampleNoEPCP)) p1) = 2 /\
     (sec4_properLengthFn sampleNoEPCP).fn (Quotient.mk (autMonoidSetoid (sec4Aut sampleNoEPCP)) p2) = 3 /\
     Not (AutEq (sec4Aut sampleNoEPCP) p1 p2)) /\
    (forall inst : EPCPInstance, 2 <= inst.padLen) := by
  have h27 := ex27WithId_prop2_7_contrast Bool
    (Exists.intro false (Exists.intro true (fun h => by cases h)))
  refine And.intro ex27_unit_not_free (And.intro h27 (And.intro ?_ (fun inst => inst.hPadLen)))
  let a0 : Sec4State sampleNoEPCP := Sec4State.rhat (some (Sum.inl (Fin.mk 0 Nat.zero_lt_one)))
  let p1 : List (Sec4State sampleNoEPCP) := [Sec4State.sharp1, a0]
  let p2 : List (Sec4State sampleNoEPCP) := [Sec4State.sharp1, a0, a0]
  refine And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl ?_))))
  intro heq
  have hlen := congrArg (sec4_properLengthFn sampleNoEPCP).fn (Quotient.sound heq)
  change (2 : Nat) = 3 at hlen
  cases hlen

/-! ## Section 2: Unified Paper Bundle & Master Atlas (`DAngeliRW24PaperBundle`) -/

/-- Complete formalization bundle for D'Angeli, Rodaro, and Wachter (*MFCS 2024*, Section 4 and
end-to-end `2`-Tag undecidability), aggregating Fact 2.1, Fact 2.2 (Levi's Lemma), Proposition 2.7,
Section 4 `ePCP` 6-way equivalence, the `TwoTagHalting <=_m MPCP <=_m PCP <=_m RawEPCP` chain,
Theorem 4.14 and all six undecidable automaton monoid properties, and concrete finite witnesses. -/
structure DAngeliRW24PaperBundle : Prop where
  -- Fact 2.1: free monoids and free semigroups are cancellative.
  fact2_1_cancellative :
    (forall B : Type, IsCancellative (List B) /\ IsCancellative (NEWord B)) /\
    (forall {M : Type} [SimpleMonoid M], IsFreeMonoid M -> IsCancellative M) /\
    (forall {S : Type} [SimpleSemigroup S], IsFreeSemigroup S -> IsCancellative S)
  -- Fact 2.2 (Levi's Lemma): monoid freeness iff equidivisibility plus a proper length function.
  fact2_2_levi_lemma :
    forall (M : Type) [SimpleMonoid M],
      IsFreeMonoid M <-> IsEquidivisibleMonoid M /\ HasProperLengthFn M
  -- Proposition 2.7 and |R| = 1 / sec4Aut semigroup non-freeness contrasts.
  prop2_7_contrast :
    (AutEq (ex27Aut Unit) [()] [(), ()] /\ Not (IsFreeSemigroup (AutSemigroup (ex27Aut Unit)))) /\
    (forall (R : Type), (exists x y : R, Ne x y) ->
      IsFreeMonoid (AutMonoid (ex27WithIdAut R)) /\
        Not (IsFreeSemigroup (AutSemigroup (ex27WithIdAut R)))) /\
    (forall inst : EPCPInstance, Not (IsFreeSemigroup (AutSemigroup (sec4Aut inst))))
  -- Section 4 ePCP 6-way equivalence and concrete table compilation.
  sec4_epcp_six_way :
    (forall inst : EPCPInstance, (compileEPCPToConcrete inst).WellFormed) /\
    (forall inst : EPCPInstance,
      (Not (EPCPHasSolution inst) <-> IsFreeMonoid (AutMonoid (sec4Aut inst))) /\
      (IsFreeMonoid (AutMonoid (sec4Aut inst)) <->
        MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst))) /\
      (MonoidsIso (AutMonoid (sec4Aut inst)) (List (QWithoutE inst)) <->
        IsLeftCancellative (AutMonoid (sec4Aut inst))) /\
      (IsLeftCancellative (AutMonoid (sec4Aut inst)) <->
        IsEquidivisibleMonoid (AutMonoid (sec4Aut inst))) /\
      (IsEquidivisibleMonoid (AutMonoid (sec4Aut inst)) <->
        (exists phi : AutMonoid (sec4Aut inst) -> AutMonoid (ex27WithIdAut (QWithoutE inst)),
          IsMonoidHom phi /\
          forall q : Sec4State inst,
            phi (Quotient.mk (autMonoidSetoid (sec4Aut inst)) [q]) =
              Quotient.mk (autMonoidSetoid (ex27WithIdAut (QWithoutE inst)))
                (homExtMap inst q)))) /\
    (forall inst : EPCPInstance,
      let S := compileEPCPToConcrete inst
      (ConcreteAutMonoidFree S <-> Not (EPCPHasSolution inst)) /\
      (ConcreteAutMonoidFreePres S <-> Not (EPCPHasSolution inst)) /\
      (ConcreteAutMonoidLeftCancellative S <-> Not (EPCPHasSolution inst)) /\
      (ConcreteAutMonoidEquidivisible S <-> Not (EPCPHasSolution inst)) /\
      (ConcreteAutHomExt S <-> Not (EPCPHasSolution inst)) /\
      (ConcreteAutIsoExt S <-> Not (EPCPHasSolution inst)))
  -- Constructive Tag -> MPCP -> PCP -> RawEPCP reduction chain.
  tag_reduction_chain :
    (forall T w0, (compile2TagToMPCP T w0).WellFormed /\
      (TwoTagHalting (Prod.mk T w0) <-> MPCPHasSolution (compile2TagToMPCP T w0))) /\
    (forall inst : MPCPInstance, inst.WellFormed ->
      (compileMPCPToPCP inst).WellFormed /\
        (MPCPHasSolution inst <-> PCPHasSolution (compileMPCPToPCP inst))) /\
    (forall inst : PCPInstance, inst.WellFormed ->
      (compilePCPToRawEPCP inst).WellFormed /\
        (PCPHasSolution inst <-> RawEPCPHasSolution (compilePCPToRawEPCP inst)))
  -- End-to-end 2-Tag -> ConcreteSAutomaton reduction (well-formed, Primrec, 6-way iff).
  two_tag_compiler :
    (forall p : Prod (TagSystem 2) (List Nat), (compile2TagToConcreteAut p).WellFormed) /\
    Primrec compile2TagToConcreteAut /\
    (forall p : Prod (TagSystem 2) (List Nat),
      let S := compile2TagToConcreteAut p
      (ConcreteAutMonoidFree S <-> Not (TwoTagHalting p)) /\
      (ConcreteAutMonoidFreePres S <-> Not (TwoTagHalting p)) /\
      (ConcreteAutMonoidLeftCancellative S <-> Not (TwoTagHalting p)) /\
      (ConcreteAutMonoidEquidivisible S <-> Not (TwoTagHalting p)) /\
      (ConcreteAutHomExt S <-> Not (TwoTagHalting p)) /\
      (ConcreteAutIsoExt S <-> Not (TwoTagHalting p)))
  -- Undecidability suite (Prop 2.7, MPCP, PCP, RawEPCP, and all 6 concrete properties incl. Thm 4.14).
  undecidable_suite :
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
    (Not (REPred ConcreteAutIsoExt) /\ Not (ComputablePred ConcreteAutIsoExt))
  -- Concrete halting/looping 2-Tag, YES/NO ePCP, and sharpness boundary witnesses.
  concrete_witnesses :
    (sampleHalting2TagConcreteAut.WellFormed /\ TwoTagHalting (sampleHalting2Tag, [0, 1, 2, 1]) /\
      Not (ConcreteAutMonoidFree sampleHalting2TagConcreteAut) /\
      Not (ConcreteAutMonoidFreePres sampleHalting2TagConcreteAut) /\
      Not (ConcreteAutMonoidLeftCancellative sampleHalting2TagConcreteAut) /\
      Not (ConcreteAutMonoidEquidivisible sampleHalting2TagConcreteAut) /\
      Not (ConcreteAutHomExt sampleHalting2TagConcreteAut) /\
      Not (ConcreteAutIsoExt sampleHalting2TagConcreteAut)) /\
    (sampleLoop2TagConcreteAut.WellFormed /\ Not (TwoTagHalting (sampleLoop2Tag, [0, 0])) /\
      ConcreteAutMonoidFree sampleLoop2TagConcreteAut /\
      ConcreteAutMonoidFreePres sampleLoop2TagConcreteAut /\
      ConcreteAutMonoidLeftCancellative sampleLoop2TagConcreteAut /\
      ConcreteAutMonoidEquidivisible sampleLoop2TagConcreteAut /\
      ConcreteAutHomExt sampleLoop2TagConcreteAut /\
      ConcreteAutIsoExt sampleLoop2TagConcreteAut) /\
    (EPCPHasSolution sampleYesEPCP /\ Not (IsFreeMonoid (AutMonoid (sec4Aut sampleYesEPCP)))) /\
    (Not (EPCPHasSolution sampleNoEPCP) /\ IsFreeMonoid (AutMonoid (sec4Aut sampleNoEPCP)) /\
      Not (IsFreeSemigroup (AutSemigroup (sec4Aut sampleNoEPCP))))

/-- **Master Certification Theorem (`DAngeliRW24PaperBundle`):**
Inhabits `DAngeliRW24PaperBundle` from `DAngeliRW24MealyMonoidCore`, `DAngeliRW24EPCPAutomatonCore`,
`DAngeliRW24TagReductionCore`, `DAngeliRW24FreenessUndecidabilityTheorem`, and Section 1 witnesses. -/
theorem dangeliRW24_paper_bundle : DAngeliRW24PaperBundle where
  fact2_1_cancellative :=
    And.intro (fun B => And.intro (list_isCancellative B) (neWord_isCancellative B))
      (And.intro isFreeMonoid_isCancellative isFreeSemigroup_isCancellative)
  fact2_2_levi_lemma := levi_lemma_iff
  prop2_7_contrast :=
    And.intro ex27_unit_not_free
      (And.intro ex27WithId_prop2_7_contrast sec4_semigroup_not_free)
  sec4_epcp_six_way :=
    And.intro compileEPCPToConcrete_wellFormed
      (And.intro sec4_six_way_equivalence concrete_epcp_six_properties_iff)
  tag_reduction_chain :=
    And.intro (fun T w0 => And.intro (compile2TagToMPCP_wellFormed T w0) (twoTagHalting_iff_mpcp T w0))
      (And.intro (fun inst h => And.intro (compileMPCPToPCP_wellFormed inst h) (mpcp_iff_pcp inst h))
        (fun inst h => And.intro (compilePCPToRawEPCP_wellFormed inst h) (pcp_iff_rawEPCP inst h)))
  two_tag_compiler :=
    And.intro compile2TagToConcreteAut_wellFormed
      (And.intro primrec_compile2TagToConcreteAut twoTagHalting_iff_not_concrete_six_props)
  undecidable_suite := dangeliRW24_freeness_undecidable_suite
  concrete_witnesses :=
    And.intro sampleHalting2Tag_concrete_witness (And.intro sampleLoop2Tag_concrete_witness
      (And.intro (And.intro sampleYesEPCP_witness.2.2.2.1 sampleYesEPCP_witness.2.2.2.2.2.2.1)
        (And.intro sampleNoEPCP_witness.2.2.2.1
          (And.intro sampleNoEPCP_witness.2.2.2.2.1 sampleNoEPCP_witness.2.2.2.2.2.2.1))))

/-- **Unified Top-Level Atlas (`dangeliRW24_automaton_freeness_atlas`):**
Exposes the complete `DAngeliRW24PaperBundle` together with `sharpness_controls_witness`,
`dangeliRW24_freeness_undecidable_suite`, and direct access to Theorem 4.14
(`concreteAutMonoidFreePres_undecidable`) and the concrete halting/looping `2`-Tag witnesses. -/
theorem dangeliRW24_automaton_freeness_atlas :
    DAngeliRW24PaperBundle /\
    (Not (REPred ConcreteAutMonoidFreePres) /\ Not (ComputablePred ConcreteAutMonoidFreePres)) /\
    (AutEq (ex27Aut Unit) [()] [(), ()] /\ Not (IsFreeSemigroup (AutSemigroup (ex27Aut Unit)))) /\
    (IsFreeMonoid (AutMonoid (ex27WithIdAut Bool)) /\
      Not (IsFreeSemigroup (AutSemigroup (ex27WithIdAut Bool)))) /\
    (forall inst : EPCPInstance, 2 <= inst.padLen) :=
  And.intro dangeliRW24_paper_bundle
    (And.intro concreteAutMonoidFreePres_undecidable
      (And.intro sharpness_controls_witness.1
        (And.intro sharpness_controls_witness.2.1 sharpness_controls_witness.2.2.2)))

end PNP.DAngeliRW24AutomatonFreenessAtlas
