/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pierce94TwoCounterEncodingCore
import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List

/-!
# Undecidability of Full `F_<:` Subtyping & Kernel `F_<:` Sharpness (Pierce 1994)

This module proves the three flagship theorems of Benjamin C. Pierce's landmark paper
(*Bounded Quantification Is Undecidable*, *Information and Computation* 112(1):131–165,
July 1994, `doi:10.1006/inco.1994.1055`; preliminary version POPL 1992):

## Flagship Theorems

1. **Flagship Theorem 1 — Exact Bidirectional Reduction (`p2cmHalts_iff_algSub`,
   `p2cmHalts_iff_declSub`, `code_dom_iff_fullFsub`):**
   - **Exact Polarity (Halting ↔ Derivability):** A concrete two-counter Minsky machine `M` halts
     from configuration `cfg` **if and only if** the constructed acyclic Full `F_<:` subtyping
     judgment `encodeConfig M cfg` is derivable in `AlgSub` (equivalently `DeclSub`). Every
     halting state terminates the deterministic subtype proof search in `⊤`, whereas every
     non-halting run yields an infinite algorithmic search descent with no finite derivation.
   - Composing with `compileCodeToP2CM_halts_iff` gives an exact bidirectional reduction from
     Mathlib's `Nat.Partrec.Code` halting problem `(c.eval 0).Dom` to Full `F_<:` subtyping.
2. **Flagship Theorem 2 — Unconditional Undecidability of Full `F_<:` Subtyping
   (`pierce94_fullFsub_undecidable`, `pierce94_fullFsub_encoded_undecidable`,
   `pierce94_fullFsub_not_co_re`):**
   - Establishes explicit `Primcodable` Gödel codings for `FTy`, `CounterId`, `P2CMInstr`, and
     subtyping queries `Ctx × FTy × FTy`.
   - Proves that the end-to-end compiler `encodeCodeToFsub : Nat.Partrec.Code → Ctx × FTy × FTy`
     is `Computable`, yielding unconditional undecidability of both structured Full `F_<:`
     subtyping (`¬ ComputablePred FullFsubSubQuery`) and its `Nat`-encoded decision problem
     (`¬ ComputablePred FullFsubSubEncoded`), together with non-co-semi-decidability
     (`¬ REPred (fun q => ¬ DeclSub q.1 q.2.1 q.2.2)`).
3. **Flagship Theorem 3 — Exact Sharpness Separating Full `F_<:` vs. Kernel `F_<:` & Concrete
   Kernel-Checked Witnesses (`pierce94_nonterminating_loop`, `pierce94_kernel_strict_subset_full`,
   `pierce94_sharpness_and_witnesses`):**
   - **Pierce/Ghelli Non-Terminating Acyclic Search Instance:** Using the closed type
     `thetaLoop := ∀ α <: ⊤. ¬(∀ β <: α. ¬β)` in the acyclic context `[thetaLoop]`, proves that
     deterministic `algStep` search loops forever with strictly growing contexts `loopCtx k`,
     rejecting every finite fuel bound (`¬ AlgSub`, `¬ DeclSub`), while Kernel `F_<:` immediately
     terminates and returns `false` by `rfl`.
   - **Strict Inclusion `KernelFsub ⊊ FullFsub`:** Exhibits an explicit valid Full `F_<:`
     derivation (`[] ⊢ (∀ X <: ⊤. X) <: (∀ X <: (⊤ → ⊤). X)`) rejected by Kernel `F_<:` (`rfl`).
   - **Concrete `rfl`-Verified `P2CM` → Full `F_<:` Traces:** Executes a halting increment–decrement
     two-counter machine (`sampleIncDecHalt`) directly inside `searchAlgSubFuel` by `rfl`, paired
     with a diverging two-counter loop (`sampleLoop`) proved non-derivable in Full `F_<:`.

## Prior-Art Credit

Undecidability of Full `F_<:` subtyping, the non-terminating Ghelli–Pierce example, and the
decidability sharpness contrast with Kernel `F_<:` are due to Benjamin C. Pierce (POPL 1992;
Inf. Comput. 1994, `doi:10.1006/inco.1994.1055`), building on Curien and Ghelli (1992), Cardelli–
Martini–Mitchell–Scedrov (1994), and Minsky (1961). Prior formalizations in interactive theorem
provers include Forster and Kirst's Coq Undecidability Library (`Fsub`) and `cslib`.
-/

namespace PNP.Pierce94SubtypingUndecidabilityTheorem

open PNP.Pierce94FullFsubCore
open PNP.Pierce94TwoCounterEncodingCore
open PNP.MinskyPartrec
open PNP.RegisterMachineBlock
open Nat.Partrec (Code)
open Encodable

/-! ## Section 1: Flagship Theorem 1 — Exact Bidirectional Reduction (`Halts ↔ Full F_<:`) -/

/-- General bidirectional reduction from any context satisfying the program and counter invariants:
`P2CMHalts M cfg ↔ AlgSub Γ (.tvar s) (callRHS (M.length + 1) (.tvar s) (clampPc (M.length + 1) cfg.pc) C1 C2)`. -/
theorem p2cmHalts_iff_algSub_of_invariants {M : P2CM} {Γ : Ctx} {s : Nat} {C1 C2 : FTy}
    {cfg : P2CMConfig}
    (hp : RepresentsProg M Γ s)
    (hc0 : RepresentsCounter Γ C1 cfg.c0)
    (hc1 : RepresentsCounter Γ C2 cfg.c1) :
    P2CMHalts M cfg ↔
      AlgSub Γ (.tvar s)
        (callRHS (M.length + 1) (.tvar s) (clampPc (M.length + 1) cfg.pc) C1 C2) := by
  constructor
  · rintro ⟨t, cfgEnd, hstepN, hnone⟩
    induction t generalizing Γ s C1 C2 cfg with
    | zero =>
      simp only [p2cmStepN_zero, Option.some.injEq] at hstepN
      subst hstepN
      exact encode_halt_algSub hp hnone
    | succ t ih =>
      simp only [p2cmStepN] at hstepN
      cases hst : p2cmStep M cfg with
      | none => rw [hst] at hstepN; cases hstepN
      | some cfg' =>
        rw [hst, Option.bind_some] at hstepN
        obtain ⟨Γ', s', C1', C2', hp', hc0', hc1', hiff, _⟩ :=
          encode_step_lockstep hp hc0 hc1 hst
        exact hiff.mpr (ih hp' hc0' hc1' hstepN)
  · intro halg
    obtain ⟨d, hd⟩ := algSub_iff_exists_algSubD.mp halg
    clear halg
    induction d using Nat.strongRecOn generalizing Γ s C1 C2 cfg with
    | ind d ih =>
      cases hst : p2cmStep M cfg with
      | none => exact p2cmHalts_of_none hst
      | some cfg' =>
        obtain ⟨Γ', s', C1', C2', hp', hc0', hc1', _, hD⟩ :=
          encode_step_lockstep hp hc0 hc1 hst
        obtain ⟨d', hlt, hd'⟩ := hD d hd
        have hhalts' : P2CMHalts M cfg' := ih d' hlt hp' hc0' hc1' hd'
        exact (p2cmHalts_of_stepN (t := 1) (by rw [p2cmStepN_one]; exact hst)).mpr hhalts'

/-- **Flagship Theorem 1a (Algorithmic Full `F_<:` Reduction, Polarity: Halting ↔ Derivability):**
A two-counter machine `M` halts from `cfg` if and only if `encodeConfig M cfg` is derivable in
algorithmic Full `F_<:`. -/
theorem p2cmHalts_iff_algSub (M : P2CM) (cfg : P2CMConfig) :
    P2CMHalts M cfg ↔
      AlgSub (encodeConfig M cfg).1 (encodeConfig M cfg).2.1 (encodeConfig M cfg).2.2 :=
  p2cmHalts_iff_algSub_of_invariants
    (representsProg_init M)
    (representsCounter_numTy [progTy M] cfg.c0)
    (representsCounter_numTy [progTy M] cfg.c1)

/-- **Flagship Theorem 1b (Declarative Full `F_<:` Reduction, Polarity: Halting ↔ Derivability):**
A two-counter machine `M` halts from `cfg` if and only if `encodeConfig M cfg` is derivable in
declarative Full `F_<:` (`DeclSub`). -/
theorem p2cmHalts_iff_declSub (M : P2CM) (cfg : P2CMConfig) :
    P2CMHalts M cfg ↔
      DeclSub (encodeConfig M cfg).1 (encodeConfig M cfg).2.1 (encodeConfig M cfg).2.2 :=
  (p2cmHalts_iff_algSub M cfg).trans (declSub_iff_algSub _ _ _).symm

/-- End-to-end compiler mapping any Mathlib `Nat.Partrec.Code` (on input `0`) to a concrete
acyclic Full `F_<:` subtyping query `(Γ, S, T)`. -/
noncomputable def encodeCodeToFsub (c : Code) : Ctx × FTy × FTy :=
  encodeConfig (compileCodeToP2CM c) ⟨0, 0, 0⟩

/-- **Flagship Theorem 1c (`Nat.Partrec.Code` Halting ↔ Full `F_<:` Subtyping):**
`(c.eval 0).Dom` holds if and only if `encodeCodeToFsub c` is derivable in Full `F_<:`
(equivalently `AlgSub` or `DeclSub`). -/
theorem code_dom_iff_fullFsub (c : Code) :
    (c.eval 0).Dom ↔
      DeclSub (encodeCodeToFsub c).1 (encodeCodeToFsub c).2.1 (encodeCodeToFsub c).2.2 :=
  (compileCodeToP2CM_halts_iff c).trans (p2cmHalts_iff_declSub _ _)

/-! ## Section 2: `Primcodable` Instances & Computability of the Reduction -/

/-- Canonical equivalence `CounterId ≃ Bool` (`c0 ↔ false`, `c1 ↔ true`). -/
def counterIdEquivBool : CounterId ≃ Bool where
  toFun | .c0 => false | .c1 => true
  invFun | false => .c0 | true => .c1
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

/-- `Primcodable` instance for `CounterId`. -/
instance instPrimcodableCounterId : Primcodable CounterId :=
  Primcodable.ofEquiv Bool counterIdEquivBool

/-- Canonical equivalence `P2CMInstr ≃ Option ((Bool × Nat) ⊕ (Bool × Nat × Nat))`. -/
def p2cmInstrEquiv : P2CMInstr ≃ Option ((Bool × Nat) ⊕ (Bool × Nat × Nat)) where
  toFun
    | .halt => none
    | .inc c q => some (Sum.inl (counterIdEquivBool c, q))
    | .decJump c qz qp => some (Sum.inr (counterIdEquivBool c, qz, qp))
  invFun
    | none => .halt
    | some (Sum.inl (b, q)) => .inc (counterIdEquivBool.symm b) q
    | some (Sum.inr (b, qz, qp)) => .decJump (counterIdEquivBool.symm b) qz qp
  left_inv ins := by
    cases ins with
    | halt => rfl
    | inc c q => cases c <;> rfl
    | decJump c qz qp => cases c <;> rfl
  right_inv x := by
    rcases x with _ | (⟨b, q⟩ | ⟨b, qz, qp⟩)
    · rfl
    · cases b <;> rfl
    · cases b <;> rfl

/-- `Primcodable` instance for `P2CMInstr`. -/
instance instPrimcodableP2CMInstr : Primcodable P2CMInstr :=
  Primcodable.ofEquiv _ p2cmInstrEquiv

/-- Cantor-pair Gödel encoding of `FTy` into `Nat`. -/
def encodeFTy : FTy → Nat
  | .top => 0
  | .tvar i => Nat.pair 1 i + 1
  | .arr a b => Nat.pair 2 (Nat.pair (encodeFTy a) (encodeFTy b)) + 1
  | .all a b => Nat.pair 3 (Nat.pair (encodeFTy a) (encodeFTy b)) + 1

/-- Strong-recursive decoder inverting `encodeFTy`. -/
def decodeFTy : Nat → Option FTy
  | 0 => some .top
  | n + 1 =>
    let tag := n.unpair.1
    let pay := n.unpair.2
    if tag = 1 then some (.tvar pay)
    else if tag = 2 then
      have _ha : pay.unpair.1 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le pay) (Nat.unpair_right_le n))
      have _hb : pay.unpair.2 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le pay) (Nat.unpair_right_le n))
      (decodeFTy pay.unpair.1).bind fun a =>
        (decodeFTy pay.unpair.2).map fun b => .arr a b
    else if tag = 3 then
      have _ha : pay.unpair.1 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le pay) (Nat.unpair_right_le n))
      have _hb : pay.unpair.2 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le pay) (Nat.unpair_right_le n))
      (decodeFTy pay.unpair.1).bind fun a =>
        (decodeFTy pay.unpair.2).map fun b => .all a b
    else none

/-- `decodeFTy` is a left inverse to `encodeFTy`. -/
theorem decodeFTy_encodeFTy (T : FTy) : decodeFTy (encodeFTy T) = some T := by
  induction T with
  | top => simp [encodeFTy, decodeFTy]
  | tvar i => simp [encodeFTy, decodeFTy]
  | arr a b iha ihb => simp [encodeFTy, decodeFTy, iha, ihb]
  | all a b iha ihb => simp [encodeFTy, decodeFTy, iha, ihb]

/-- `encodeFTy` and `decodeFTy` form an `Encodable` instance for `FTy`. -/
instance instEncodableFTy : Encodable FTy where
  encode := encodeFTy
  decode := decodeFTy
  encodek := decodeFTy_encodeFTy

/-- Boolean validity checker for `FTy` Gödel codes. -/
def isValidFTyCode : Nat → Bool
  | 0 => true
  | n + 1 =>
    let tag := n.unpair.1
    let pay := n.unpair.2
    if tag = 1 then true
    else if tag = 2 || tag = 3 then
      have _ha : pay.unpair.1 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le pay) (Nat.unpair_right_le n))
      have _hb : pay.unpair.2 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le pay) (Nat.unpair_right_le n))
      isValidFTyCode pay.unpair.1 && isValidFTyCode pay.unpair.2
    else false

/-- `decodeFTy n` maps via `encodeFTy` to `some n` iff `isValidFTyCode n = true`. -/
private theorem decodeFTy_map_encodeFTy (n : Nat) :
    (decodeFTy n).map encodeFTy = if isValidFTyCode n then some n else none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [decodeFTy, isValidFTyCode, encodeFTy]
    | succ n =>
      unfold decodeFTy isValidFTyCode
      dsimp only
      set tag := n.unpair.1
      set pay := n.unpair.2
      by_cases h1 : tag = 1
      · simp only [h1, ↓reduceIte, Option.map_some, encodeFTy]
        have hpair : Nat.pair 1 pay = n := by rw [← h1]; exact Nat.pair_unpair n
        rw [hpair]
      · simp only [h1, ↓reduceIte]
        have ha : pay.unpair.1 < n + 1 :=
          Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le pay) (Nat.unpair_right_le n))
        have hb : pay.unpair.2 < n + 1 :=
          Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le pay) (Nat.unpair_right_le n))
        have iha := ih pay.unpair.1 ha
        have ihb := ih pay.unpair.2 hb
        by_cases h2 : tag = 2
        · simp only [h2, ↓reduceIte]
          cases hda : decodeFTy pay.unpair.1 with
          | none =>
            rw [hda] at iha
            cases hv : isValidFTyCode pay.unpair.1 <;> simp [hv] at iha ⊢
          | some a =>
            rw [hda] at iha
            cases hva : isValidFTyCode pay.unpair.1 with
            | false => simp [hva] at iha
            | true =>
              simp only [hva, ↓reduceIte, Option.map_some, Option.some.injEq] at iha
              cases hdb : decodeFTy pay.unpair.2 with
              | none =>
                rw [hdb] at ihb
                cases hvb : isValidFTyCode pay.unpair.2 <;> simp [hvb] at ihb ⊢
              | some b =>
                rw [hdb] at ihb
                cases hvb : isValidFTyCode pay.unpair.2 with
                | false => simp [hvb] at ihb
                | true =>
                  simp only [hvb, ↓reduceIte, Option.map_some, Option.some.injEq] at ihb
                  have hpair : Nat.pair 2 pay = n := by rw [← h2]; exact Nat.pair_unpair n
                  simp [encodeFTy, iha, ihb, hpair]
        · by_cases h3 : tag = 3
          · simp only [h3, ↓reduceIte]
            cases hda : decodeFTy pay.unpair.1 with
            | none =>
              rw [hda] at iha
              cases hv : isValidFTyCode pay.unpair.1 <;> simp [hv] at iha ⊢
            | some a =>
              rw [hda] at iha
              cases hva : isValidFTyCode pay.unpair.1 with
              | false => simp [hva] at iha
              | true =>
                simp only [hva, ↓reduceIte, Option.map_some, Option.some.injEq] at iha
                cases hdb : decodeFTy pay.unpair.2 with
                | none =>
                  rw [hdb] at ihb
                  cases hvb : isValidFTyCode pay.unpair.2 <;> simp [hvb] at ihb ⊢
                | some b =>
                  rw [hdb] at ihb
                  cases hvb : isValidFTyCode pay.unpair.2 with
                  | false => simp [hvb] at ihb
                  | true =>
                    simp only [hvb, ↓reduceIte, Option.map_some, Option.some.injEq] at ihb
                    have hpair : Nat.pair 3 pay = n := by rw [← h3]; exact Nat.pair_unpair n
                    simp [encodeFTy, iha, ihb, hpair]
          · simp [h2, h3]

/-- `isValidFTyCode` is primitive recursive (by strong recursion over `Nat`). -/
private theorem primrec_isValidFTyCode : Primrec isValidFTyCode := by
  have hstep : Primrec₂ (fun (_ : Unit) (hist : List Bool) =>
      let n := hist.length
      some (if n = 0 then true
      else
        let m := n - 1
        let tag := m.unpair.1
        let pay := m.unpair.2
        if tag = 1 then true
        else if tag = 2 ∨ tag = 3 then
          (hist[pay.unpair.1]?.getD false) && (hist[pay.unpair.2]?.getD false)
        else false)) := by
    have hh : Primrec (fun p : Unit × List Bool => p.2) := Primrec.snd
    have hn : Primrec (fun p : Unit × List Bool => p.2.length) := Primrec.list_length.comp hh
    have hm : Primrec (fun p : Unit × List Bool => p.2.length - 1) :=
      Primrec.nat_sub.comp hn (Primrec.const 1)
    have htag : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hm)
    have hpay : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hm)
    have ha : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp hpay)
    have hb : Primrec (fun p : Unit × List Bool => (p.2.length - 1).unpair.2.unpair.2) :=
      Primrec.snd.comp (Primrec.unpair.comp hpay)
    have hga : Primrec (fun p : Unit × List Bool =>
        (p.2[(p.2.length - 1).unpair.2.unpair.1]?).getD false) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp hh ha) (Primrec.const false)
    have hgb : Primrec (fun p : Unit × List Bool =>
        (p.2[(p.2.length - 1).unpair.2.unpair.2]?).getD false) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp hh hb) (Primrec.const false)
    have h23 : PrimrecPred (fun p : Unit × List Bool =>
        (p.2.length - 1).unpair.1 = 2 ∨ (p.2.length - 1).unpair.1 = 3) :=
      (Primrec.eq.comp htag (Primrec.const 2)).or (Primrec.eq.comp htag (Primrec.const 3))
    have hinner := Primrec.ite h23 (Primrec.and.comp hga hgb) (Primrec.const false)
    have hnz := Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) (Primrec.const true) hinner
    have hval := Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const true) hnz
    exact (Primrec.option_some.comp hval).to₂
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : Nat) => isValidFTyCode n) hstep (by
    intro _ n
    simp only [List.length_map, List.length_range, Option.some.injEq]
    cases n with
    | zero => simp [isValidFTyCode]
    | succ n =>
      have ha : n.unpair.2.unpair.1 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
      have hb : n.unpair.2.unpair.2 < n + 1 :=
        Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, isValidFTyCode]
      by_cases h1 : n.unpair.1 = 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h23 : n.unpair.1 = 2 ∨ n.unpair.1 = 3
        · simp only [h23, ↓reduceIte, List.getElem?_map, List.getElem?_range, ha, hb,
            Option.map_some, Option.getD_some]
          rcases h23 with h | h <;> simp [h]
        · have h2 : n.unpair.1 ≠ 2 := fun h => h23 (Or.inl h)
          have h3 : n.unpair.1 ≠ 3 := fun h => h23 (Or.inr h)
          simp [h2, h3])
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- `Primcodable` instance for `FTy` via `encodeFTy` and `decodeFTy`. -/
instance instPrimcodableFTy : Primcodable FTy where
  prim := by
    have hopt : Primrec (fun n : Nat => (decodeFTy n).map encodeFTy) :=
      (Primrec.ite (Primrec.eq.comp primrec_isValidFTyCode (Primrec.const true))
        (Primrec.option_some.comp Primrec.id) (Primrec.const none)).of_eq fun n => by
          rw [decodeFTy_map_encodeFTy]
          cases isValidFTyCode n <;> simp
    have hnat : Primrec (fun n : Nat => encode (@decode FTy _ n)) :=
      (Primrec.encode.comp hopt).of_eq fun n => by
        change encode ((decodeFTy n).map encodeFTy) = encode (decodeFTy n)
        cases decodeFTy n <;> rfl
    exact Primrec.nat_iff.mp hnat

/-- `FTy.tvar` is primitive recursive. -/
private theorem primrec_fty_tvar : Primrec FTy.tvar :=
  Primrec.encode_iff.mp (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id))

/-- `FTy.arr` is primitive recursive. -/
private theorem primrec_fty_arr : Primrec₂ FTy.arr :=
  Primrec.encode_iff.mp
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst (α := FTy) (β := FTy)))
        (Primrec.encode.comp (Primrec.snd (α := FTy) (β := FTy))))))

/-- `FTy.all` is primitive recursive. -/
private theorem primrec_fty_all : Primrec₂ FTy.all :=
  Primrec.encode_iff.mp
    (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 3)
      (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst (α := FTy) (β := FTy)))
        (Primrec.encode.comp (Primrec.snd (α := FTy) (β := FTy))))))

/-- `neg` is primitive recursive. -/
private theorem primrec_neg : Primrec neg :=
  primrec_fty_all.comp Primrec.id (Primrec.const (FTy.tvar 0))

/-- `topTuple` is primitive recursive. -/
private theorem primrec_topTuple : Primrec topTuple := by
  have hrec := Primrec.nat_rec₁ FTy.top
    ((primrec_fty_arr.comp (Primrec.const (neg .top)) Primrec.snd).to₂)
  exact hrec.of_eq fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [topTuple, ih]

/-- `pickTy` is primitive recursive in `(m, (q, B))`. -/
private theorem primrec_pickTy : Primrec (fun x : Nat × Nat × FTy => pickTy x.1 x.2.1 x.2.2) := by
  let build (q : Nat) (B : FTy) (m : Nat) : FTy :=
    if m = 0 then .top
    else if q < m then
      let core := FTy.arr (neg B) (topTuple (m - 1 - q))
      Nat.rec (motive := fun _ => FTy) core (fun _ acc => FTy.arr (neg .top) acc) q
    else topTuple m
  have hbuild_eq : ∀ m q B, build q B m = pickTy m q B := by
    intro m
    induction m with
    | zero => intro q B; rfl
    | succ m ih =>
      intro q B
      cases q with
      | zero => simp [build, pickTy]
      | succ q =>
        by_cases hlt : q < m
        · have hlt' : q + 1 < m + 1 := Nat.succ_lt_succ hlt
          have hih := ih q B
          have hne : m ≠ 0 := by omega
          simp only [build, hne, hlt, ↓reduceIte] at hih
          have hsub : m + 1 - 1 - (q + 1) = m - 1 - q := by omega
          simp only [build, Nat.succ_ne_zero, hlt', ↓reduceIte, hsub, pickTy]
          rw [← hih]
        · have hnot' : ¬(q + 1 < m + 1) := by omega
          have hih := ih q B
          cases m with
          | zero => simp [build, pickTy, topTuple]
          | succ m' =>
            simp only [build, Nat.succ_ne_zero, hlt, ↓reduceIte] at hih
            simp only [build, Nat.succ_ne_zero, hnot', ↓reduceIte, pickTy]
            rw [← hih]; rfl
  have hm : Primrec (fun x : Nat × Nat × FTy => x.1) := Primrec.fst
  have hq : Primrec (fun x : Nat × Nat × FTy => x.2.1) := Primrec.fst.comp Primrec.snd
  have hB : Primrec (fun x : Nat × Nat × FTy => x.2.2) := Primrec.snd.comp Primrec.snd
  have hcore : Primrec (fun x : Nat × Nat × FTy =>
      FTy.arr (neg x.2.2) (topTuple (x.1 - 1 - x.2.1))) :=
    primrec_fty_arr.comp (primrec_neg.comp hB)
      (primrec_topTuple.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp hm (Primrec.const 1)) hq))
  have hwrap : Primrec (fun x : Nat × Nat × FTy =>
      Nat.rec (motive := fun _ => FTy) (FTy.arr (neg x.2.2) (topTuple (x.1 - 1 - x.2.1)))
        (fun _ acc => FTy.arr (neg .top) acc) x.2.1) :=
    Primrec.nat_rec' hq hcore
      (primrec_fty_arr.comp (Primrec.const (neg .top)) (Primrec.snd.comp Primrec.snd)).to₂
  have hinner := Primrec.ite (Primrec.nat_lt.comp hq hm) hwrap (primrec_topTuple.comp hm)
  have hfull := Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) (Primrec.const FTy.top) hinner
  exact hfull.of_eq fun ⟨m, q, B⟩ => hbuild_eq m q B

/-- `tupleTy` is primitive recursive. -/
private theorem primrec_tupleTy : Primrec tupleTy := by
  have hfold : Primrec (fun As : List FTy =>
      As.reverse.foldl (fun acc A => FTy.arr (neg A) acc) .top) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const .top)
      (primrec_fty_arr.comp (primrec_neg.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).to₂
  exact hfold.of_eq fun As => by
    induction As with
    | nil => rfl
    | cons A As ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, tupleTy]
      rw [ih]

/-- `clampPc` is primitive recursive. -/
private theorem primrec_clampPc : Primrec₂ clampPc :=
  (Primrec.ite
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
    Primrec.snd (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))).to₂

/-- Helper: `callRHS m S q C1 C2` for fixed closed-shift arguments is primitive recursive in `(m, q)`. -/
private theorem primrec_callRHS_const (S C1 C2 : FTy) :
    Primrec₂ (fun m q => callRHS m S q C1 C2) :=
  (primrec_fty_all.comp (Primrec.const S)
    (primrec_pickTy.comp ((Primrec.fst (α := Nat) (β := Nat)).pair
      ((Primrec.snd (α := Nat) (β := Nat)).pair (Primrec.const
        (FTy.all (shift 1 0 C1) (FTy.all (shift 2 0 C2)
          (dispatchTy (.tvar 2) (.tvar 1) (.tvar 0))))))))).to₂

/-- `encodeInstrBody` is primitive recursive in `(m, ins)`. -/
private theorem primrec_encodeInstrBody : Primrec₂ encodeInstrBody := by
  have hfs0 : Primrec fireSlot0 :=
    primrec_fty_arr.comp
      (primrec_fty_arr.comp primrec_neg (Primrec.const FTy.top))
      (Primrec.const (FTy.arr .top (.arr .top .top)))
  have hfs1 : Primrec fireSlot1 :=
    primrec_fty_arr.comp (Primrec.const FTy.top)
      (primrec_fty_arr.comp
        (primrec_fty_arr.comp primrec_neg (Primrec.const FTy.top))
        (Primrec.const (FTy.arr .top .top)))
  have hfs2 : Primrec fireSlot2 :=
    primrec_fty_arr.comp (Primrec.const FTy.top)
      (primrec_fty_arr.comp (Primrec.const FTy.top)
        (primrec_fty_arr.comp
          (primrec_fty_arr.comp primrec_neg (Primrec.const FTy.top))
          (Primrec.const FTy.top)))
  have hinc0 : Primrec (fun p : Nat × Bool × Nat =>
      fireSlot0 (callRHS p.1 (.tvar 2) (clampPc p.1 p.2.2) (succTy (.tvar 1)) (.tvar 0))) :=
    hfs0.comp ((primrec_callRHS_const (.tvar 2) (succTy (.tvar 1)) (.tvar 0)).comp
      Primrec.fst (primrec_clampPc.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  have hinc1 : Primrec (fun p : Nat × Bool × Nat =>
      fireSlot0 (callRHS p.1 (.tvar 2) (clampPc p.1 p.2.2) (.tvar 1) (succTy (.tvar 0)))) :=
    hfs0.comp ((primrec_callRHS_const (.tvar 2) (.tvar 1) (succTy (.tvar 0))).comp
      Primrec.fst (primrec_clampPc.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))
  have hinc : Primrec₂ (fun (m : Nat) (y : Bool × Nat) =>
      if y.1 then fireSlot0 (callRHS m (.tvar 2) (clampPc m y.2) (.tvar 1) (succTy (.tvar 0)))
      else fireSlot0 (callRHS m (.tvar 2) (clampPc m y.2) (succTy (.tvar 1)) (.tvar 0))) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      hinc1 hinc0).to₂
  have hdec0 : Primrec (fun p : Nat × Bool × Nat × Nat =>
      fireSlot1 (decTest0 p.1 (.tvar 2) (.tvar 0) (clampPc p.1 p.2.2.1) (clampPc p.1 p.2.2.2))) :=
    hfs1.comp (primrec_fty_all.comp (Primrec.const (FTy.tvar 2))
      (primrec_fty_arr.comp
        (primrec_neg.comp ((primrec_callRHS_const (.tvar 0) zeroTy (shift 1 0 (.tvar 0))).comp
          Primrec.fst (primrec_clampPc.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (primrec_fty_arr.comp
          (primrec_fty_all.comp (Primrec.const FTy.top)
            (primrec_neg.comp ((primrec_callRHS_const (.tvar 1) (.tvar 0) (shift 2 0 (.tvar 0))).comp
              Primrec.fst (primrec_clampPc.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
          (Primrec.const FTy.top))))
  have hdec1 : Primrec (fun p : Nat × Bool × Nat × Nat =>
      fireSlot2 (decTest1 p.1 (.tvar 2) (.tvar 1) (clampPc p.1 p.2.2.1) (clampPc p.1 p.2.2.2))) :=
    hfs2.comp (primrec_fty_all.comp (Primrec.const (FTy.tvar 2))
      (primrec_fty_arr.comp
        (primrec_neg.comp ((primrec_callRHS_const (.tvar 0) (shift 1 0 (.tvar 1)) zeroTy).comp
          Primrec.fst (primrec_clampPc.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
        (primrec_fty_arr.comp
          (primrec_fty_all.comp (Primrec.const FTy.top)
            (primrec_neg.comp ((primrec_callRHS_const (.tvar 1) (shift 2 0 (.tvar 1)) (.tvar 0)).comp
              Primrec.fst (primrec_clampPc.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))
          (Primrec.const FTy.top))))
  have hdec : Primrec₂ (fun (m : Nat) (y : Bool × Nat × Nat) =>
      if y.1 then fireSlot2 (decTest1 m (.tvar 2) (.tvar 1) (clampPc m y.2.1) (clampPc m y.2.2))
      else fireSlot1 (decTest0 m (.tvar 2) (.tvar 0) (clampPc m y.2.1) (clampPc m y.2.2))) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
      hdec1 hdec0).to₂
  have hsum : Primrec₂ (fun (m : Nat) (s : (Bool × Nat) ⊕ (Bool × Nat × Nat)) =>
      Sum.casesOn (motive := fun _ => FTy) s
        (fun y => if y.1 then fireSlot0 (callRHS m (.tvar 2) (clampPc m y.2) (.tvar 1) (succTy (.tvar 0)))
                  else fireSlot0 (callRHS m (.tvar 2) (clampPc m y.2) (succTy (.tvar 1)) (.tvar 0)))
        (fun y => if y.1 then fireSlot2 (decTest1 m (.tvar 2) (.tvar 1) (clampPc m y.2.1) (clampPc m y.2.2))
                  else fireSlot1 (decTest0 m (.tvar 2) (.tvar 0) (clampPc m y.2.1) (clampPc m y.2.2)))) :=
    (Primrec.sumCasesOn Primrec.snd
      (hinc.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hdec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hopt : Primrec₂ (fun (m : Nat) (o : Option ((Bool × Nat) ⊕ (Bool × Nat × Nat))) =>
      Option.casesOn (motive := fun _ => FTy) o fireHalt fun s =>
        Sum.casesOn (motive := fun _ => FTy) s
          (fun y => if y.1 then fireSlot0 (callRHS m (.tvar 2) (clampPc m y.2) (.tvar 1) (succTy (.tvar 0)))
                    else fireSlot0 (callRHS m (.tvar 2) (clampPc m y.2) (succTy (.tvar 1)) (.tvar 0)))
          (fun y => if y.1 then fireSlot2 (decTest1 m (.tvar 2) (.tvar 1) (clampPc m y.2.1) (clampPc m y.2.2))
                    else fireSlot1 (decTest0 m (.tvar 2) (.tvar 0) (clampPc m y.2.1) (clampPc m y.2.2)))) :=
    (Primrec.option_casesOn Primrec.snd (Primrec.const fireHalt)
      (hsum.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hto : Primrec p2cmInstrEquiv :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)
  exact (hopt.comp Primrec.fst (hto.comp Primrec.snd)).of_eq fun ⟨m, ins⟩ => by
    cases ins with
    | halt => rfl
    | inc c q => cases c <;> rfl
    | decJump c qz qp => cases c <;> rfl

/-- `progTy` is primitive recursive. -/
theorem primrec_progTy : Primrec progTy := by
  have hpad : Primrec paddedInstrs :=
    Primrec.list_append.comp Primrec.id (Primrec.const [P2CMInstr.halt])
  have hmap : Primrec (fun M : P2CM =>
      (paddedInstrs M).map fun ins =>
        FTy.all .top (FTy.all .top (encodeInstrBody (M.length + 1) ins))) :=
    Primrec.list_map hpad
      (primrec_fty_all.comp (Primrec.const FTy.top)
        (primrec_fty_all.comp (Primrec.const FTy.top)
          (primrec_encodeInstrBody.comp
            (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)) Primrec.snd))).to₂
  exact primrec_fty_all.comp (Primrec.const FTy.top) (primrec_tupleTy.comp hmap)

/-- Initial-configuration encoder `M ↦ encodeConfig M ⟨0, 0, 0⟩` is primitive recursive. -/
theorem primrec_encodeConfigInit : Primrec (fun M : P2CM => encodeConfig M ⟨0, 0, 0⟩) := by
  have hctx : Primrec (fun M : P2CM => [progTy M]) :=
    Primrec.list_cons.comp primrec_progTy (Primrec.const [])
  have hrhs : Primrec (fun M : P2CM =>
      callRHS (M.length + 1) (.tvar 0) (clampPc (M.length + 1) 0) (numTy 0) (numTy 0)) :=
    (primrec_callRHS_const (.tvar 0) (numTy 0) (numTy 0)).comp
      (Primrec.succ.comp Primrec.list_length)
      (primrec_clampPc.comp (Primrec.succ.comp Primrec.list_length) (Primrec.const 0))
  exact hctx.pair ((Primrec.const (FTy.tvar 0)).pair hrhs)

/-- `hasDivisor` is primitive recursive. -/
private theorem primrec_hasDivisor : Primrec₂ hasDivisor := by
  have hstep : Primrec (fun q : Nat × Nat × Bool =>
      (decide (2 ≤ q.2.1) && decide (q.2.1 < q.1) && decide (q.1 % q.2.1 = 0)) || q.2.2) := by
    have hn : Primrec (fun q : Nat × Nat × Bool => q.1) := Primrec.fst
    have hk : Primrec (fun q : Nat × Nat × Bool => q.2.1) := Primrec.fst.comp Primrec.snd
    have ha : Primrec (fun q : Nat × Nat × Bool => q.2.2) := Primrec.snd.comp Primrec.snd
    have h1 : Primrec (fun q : Nat × Nat × Bool => decide (2 ≤ q.2.1)) :=
      Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) hk) (Primrec.const true) (Primrec.const false)
        |>.of_eq fun q => by by_cases h : 2 ≤ q.2.1 <;> simp [h]
    have h2 : Primrec (fun q : Nat × Nat × Bool => decide (q.2.1 < q.1)) :=
      Primrec.ite (Primrec.nat_lt.comp hk hn) (Primrec.const true) (Primrec.const false)
        |>.of_eq fun q => by by_cases h : q.2.1 < q.1 <;> simp [h]
    have h3 : Primrec (fun q : Nat × Nat × Bool => decide (q.1 % q.2.1 = 0)) :=
      Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hn hk) (Primrec.const 0))
        (Primrec.const true) (Primrec.const false)
        |>.of_eq fun q => by by_cases h : q.1 % q.2.1 = 0 <;> simp [h]
    exact Primrec.or.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) ha
  have hrec := Primrec.nat_rec' Primrec.snd (Primrec.const false)
    (hstep.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact Primrec₂.of_eq hrec.to₂ fun n k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      change ((decide (2 ≤ k) && decide (k < n) && decide (n % k = 0)) ||
        Nat.rec false (fun y IH => (decide (2 ≤ y) && decide (y < n) && decide (n % y = 0)) || IH) k) =
        hasDivisor n (k + 1)
      rw [ih]; rfl

/-- `isPrimeBool` is primitive recursive. -/
private theorem primrec_isPrimeBool : Primrec isPrimeBool := by
  have h2 : Primrec (fun n : Nat => decide (2 ≤ n)) :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) Primrec.id)
      (Primrec.const true) (Primrec.const false)).of_eq fun n => by
      by_cases h : 2 ≤ n <;> simp [h]
  exact Primrec.and.comp h2 (Primrec.not.comp (primrec_hasDivisor.comp Primrec.id Primrec.id))

/-- `nextPrime` is computable via unbounded search (`Computable.find`). -/
private theorem computable_nextPrime : Computable nextPrime := by
  have hP : ComputablePred (fun p : Nat × Nat => p.1 + 1 ≤ p.2 ∧ Nat.Prime p.2) := by
    rw [ComputablePred.computable_iff]
    refine ⟨fun p => decide (p.1 + 1 ≤ p.2) && isPrimeBool p.2, ?_, ?_⟩
    · have hle : Primrec (fun p : Nat × Nat => decide (p.1 + 1 ≤ p.2)) :=
        (Primrec.ite (Primrec.nat_le.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
          (Primrec.const true) (Primrec.const false)).of_eq fun p => by
          by_cases h : p.1 + 1 ≤ p.2 <;> simp [h]
      exact (Primrec.and.comp hle (primrec_isPrimeBool.comp Primrec.snd)).to_comp
    · funext p
      apply propext
      simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_iff]
  exact Computable.find hP (fun k => ⟨nextPrime k, nextPrime_spec k⟩) |>.of_eq fun k => by
    unfold nextPrime
    congr 1

/-- `nthPrime` is computable. -/
theorem computable_nthPrime : Computable nthPrime := by
  have hrec := Computable.nat_rec Computable.id (Computable.const 2)
    (computable_nextPrime.comp (Computable.snd.comp Computable.snd)).to₂
  exact hrec.of_eq fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      change nextPrime (Nat.rec 2 (fun _ IH => nextPrime IH) j) = nextPrime (nthPrime j)
      exact congrArg nextPrime ih

/-- `P2CMInstr.inc` is primitive recursive. -/
private theorem primrec_p2cm_inc : Primrec₂ P2CMInstr.inc := by
  have hinv : Primrec p2cmInstrEquiv.symm := by
    have heq : ∀ x, encode (p2cmInstrEquiv.symm x) = encode x := fun x => by
      change encode (p2cmInstrEquiv (p2cmInstrEquiv.symm x)) = encode x
      rw [Equiv.apply_symm_apply]
    exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun x => (heq x).symm)
  have hcid : Primrec counterIdEquivBool :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)
  exact Primrec₂.of_eq
    ((hinv.comp (Primrec.option_some.comp (Primrec.sumInl.comp
      ((hcid.comp Primrec.fst).pair Primrec.snd)))).to₂)
    fun c q => by cases c <;> rfl

/-- `P2CMInstr.decJump` is primitive recursive. -/
private theorem primrec_p2cm_decJump :
    Primrec (fun x : CounterId × Nat × Nat => P2CMInstr.decJump x.1 x.2.1 x.2.2) := by
  have hinv : Primrec p2cmInstrEquiv.symm := by
    have heq : ∀ x, encode (p2cmInstrEquiv.symm x) = encode x := fun x => by
      change encode (p2cmInstrEquiv (p2cmInstrEquiv.symm x)) = encode x
      rw [Equiv.apply_symm_apply]
    exact Primrec.encode_iff.mp (Primrec.encode.of_eq fun x => (heq x).symm)
  have hcid : Primrec counterIdEquivBool :=
    Primrec.encode_iff.mp (Primrec.encode.of_eq fun _ => rfl)
  exact (hinv.comp (Primrec.option_some.comp (Primrec.sumInr.comp
    ((hcid.comp Primrec.fst).pair Primrec.snd)))).of_eq fun ⟨c, qz, qp⟩ => by cases c <;> rfl

/-- `mulBlock` is primitive recursive in `(p, (off, exitTgt))`. -/
private theorem primrec_mulBlock :
    Primrec (fun x : Nat × Nat × Nat => mulBlock x.1 x.2.1 x.2.2) := by
  have hp : Primrec (fun x : Nat × Nat × Nat => x.1) := Primrec.fst
  have hoff : Primrec (fun x : Nat × Nat × Nat => x.2.1) := Primrec.fst.comp Primrec.snd
  have hex : Primrec (fun x : Nat × Nat × Nat => x.2.2) := Primrec.snd.comp Primrec.snd
  have h0 : Primrec (fun x : Nat × Nat × Nat =>
      [P2CMInstr.decJump .c0 (x.2.1 + x.1 + 1) (x.2.1 + 1)]) :=
    Primrec.list_cons.comp
      (primrec_p2cm_decJump.comp ((Primrec.const CounterId.c0).pair
        ((Primrec.succ.comp (Primrec.nat_add.comp hoff hp)).pair (Primrec.succ.comp hoff))))
      (Primrec.const [])
  have hmid : Primrec (fun x : Nat × Nat × Nat =>
      (List.range x.1).map fun i =>
        P2CMInstr.inc .c1 (if i + 1 < x.1 then x.2.1 + 2 + i else x.2.1)) :=
    Primrec.list_map (Primrec.list_range.comp hp)
      (primrec_p2cm_inc.comp (Primrec.const CounterId.c1)
        (Primrec.ite
          (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (hp.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.nat_add.comp (hoff.comp Primrec.fst) (Primrec.const 2))
            Primrec.snd)
          (hoff.comp Primrec.fst))).to₂
  have htail : Primrec (fun x : Nat × Nat × Nat =>
      [P2CMInstr.decJump .c1 x.2.2 (x.2.1 + x.1 + 2),
       P2CMInstr.inc .c0 (x.2.1 + x.1 + 1)]) :=
    Primrec.list_cons.comp
      (primrec_p2cm_decJump.comp ((Primrec.const CounterId.c1).pair
        (hex.pair (Primrec.nat_add.comp (Primrec.nat_add.comp hoff hp) (Primrec.const 2)))))
      (Primrec.list_cons.comp
        (primrec_p2cm_inc.comp (Primrec.const CounterId.c0)
          (Primrec.succ.comp (Primrec.nat_add.comp hoff hp)))
        (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_append.comp h0 hmid) htail

/-- `divTestBlock` is primitive recursive in `(p, (off, (zeroTgt, posTgt)))`. -/
private theorem primrec_divTestBlock :
    Primrec (fun x : Nat × Nat × Nat × Nat => divTestBlock x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hp : Primrec (fun x : Nat × Nat × Nat × Nat => x.1) := Primrec.fst
  have hoff : Primrec (fun x : Nat × Nat × Nat × Nat => x.2.1) := Primrec.fst.comp Primrec.snd
  have hz : Primrec (fun x : Nat × Nat × Nat × Nat => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpos : Primrec (fun x : Nat × Nat × Nat × Nat => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h1 : Primrec (fun x : Nat × Nat × Nat × Nat =>
      [P2CMInstr.decJump .c0 (x.2.1 + x.1 + 1) (x.2.1 + 1)]) :=
    Primrec.list_cons.comp
      (primrec_p2cm_decJump.comp ((Primrec.const CounterId.c0).pair
        ((Primrec.succ.comp (Primrec.nat_add.comp hoff hp)).pair (Primrec.succ.comp hoff))))
      (Primrec.const [])
  have h2 : Primrec (fun x : Nat × Nat × Nat × Nat =>
      (List.range (x.1 - 1)).map fun i =>
        P2CMInstr.decJump .c0 (x.2.1 + x.1 + 3 + (x.1 - 2 - i)) (x.2.1 + 2 + i)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hp (Primrec.const 1)))
      (primrec_p2cm_decJump.comp ((Primrec.const CounterId.c0).pair
        ((Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.nat_add.comp (hoff.comp Primrec.fst) (hp.comp Primrec.fst))
              (Primrec.const 3))
            (Primrec.nat_sub.comp (Primrec.nat_sub.comp (hp.comp Primrec.fst) (Primrec.const 2))
              Primrec.snd)).pair
         (Primrec.nat_add.comp (Primrec.nat_add.comp (hoff.comp Primrec.fst) (Primrec.const 2))
            Primrec.snd)))).to₂
  have h3 : Primrec (fun x : Nat × Nat × Nat × Nat =>
      [P2CMInstr.inc .c1 x.2.1,
       P2CMInstr.decJump .c1 x.2.2.2 (x.2.1 + x.1 + 2),
       P2CMInstr.inc .c0 (x.2.1 + x.1 + 1)]) :=
    Primrec.list_cons.comp (primrec_p2cm_inc.comp (Primrec.const CounterId.c1) hoff)
      (Primrec.list_cons.comp
        (primrec_p2cm_decJump.comp ((Primrec.const CounterId.c1).pair
          (hpos.pair (Primrec.nat_add.comp (Primrec.nat_add.comp hoff hp) (Primrec.const 2)))))
        (Primrec.list_cons.comp
          (primrec_p2cm_inc.comp (Primrec.const CounterId.c0)
            (Primrec.succ.comp (Primrec.nat_add.comp hoff hp)))
          (Primrec.const [])))
  have h4 : Primrec (fun x : Nat × Nat × Nat × Nat =>
      (List.range (x.1 - 1)).map fun i => P2CMInstr.inc .c0 (x.2.1 + x.1 + 4 + i)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hp (Primrec.const 1)))
      (primrec_p2cm_inc.comp (Primrec.const CounterId.c0)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_add.comp (hoff.comp Primrec.fst) (hp.comp Primrec.fst))
            (Primrec.const 4))
          Primrec.snd)).to₂
  have h5 : Primrec (fun x : Nat × Nat × Nat × Nat =>
      [P2CMInstr.decJump .c1 x.2.2.1 (x.2.1 + 2 * x.1 + 3)]) :=
    Primrec.list_cons.comp
      (primrec_p2cm_decJump.comp ((Primrec.const CounterId.c1).pair
        (hz.pair (Primrec.nat_add.comp
          (Primrec.nat_add.comp hoff (Primrec.nat_mul.comp (Primrec.const 2) hp))
          (Primrec.const 3)))))
      (Primrec.const [])
  have h6 : Primrec (fun x : Nat × Nat × Nat × Nat =>
      (List.range x.1).map fun i =>
        P2CMInstr.inc .c0
          (if i + 1 < x.1 then x.2.1 + 2 * x.1 + 4 + i else x.2.1 + 2 * x.1 + 2)) :=
    Primrec.list_map (Primrec.list_range.comp hp)
      (primrec_p2cm_inc.comp (Primrec.const CounterId.c0)
        (Primrec.ite
          (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.snd) (hp.comp Primrec.fst))
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (hoff.comp Primrec.fst)
                (Primrec.nat_mul.comp (Primrec.const 2) (hp.comp Primrec.fst)))
              (Primrec.const 4))
            Primrec.snd)
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (hoff.comp Primrec.fst)
              (Primrec.nat_mul.comp (Primrec.const 2) (hp.comp Primrec.fst)))
            (Primrec.const 2)))).to₂
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3) h4) h5) h6

/-- Helper: `Computable` is closed under `if c a then f a else g a` for `DecidablePred`. -/
private theorem computable_ite_prop {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hp : Computable (fun a => decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a => if p a then f a else g a) :=
  (Computable.cond hp hf hg).of_eq fun a => by by_cases h : p a <;> simp [h]

/-- Helper: `Primrec` equality test as a `Bool` function. -/
private theorem primrec_decide_eq {α : Type*} [Primcodable α]
    {f g : α → Nat} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a = g a)) :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a = g a <;> simp [h]

/-- Helper: `Primrec` strict-less-than test as a `Bool` function. -/
private theorem primrec_decide_lt {α : Type*} [Primcodable α]
    {f g : α → Nat} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => decide (f a < g a)) :=
  (Primrec.ite (Primrec.nat_lt.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : f a < g a <;> simp [h]

/-- `regInstrBlockLen` is computable. -/
private theorem computable_regInstrBlockLen : Computable₂ regInstrBlockLen := by
  have hr : Primrec (fun p : Nat × RawRegInstr => p.1) := Primrec.fst
  have hop : Primrec (fun p : Nat × RawRegInstr => p.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun p : Nat × RawRegInstr => (p.2.1 - 1) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hop (Primrec.const 1)) (Primrec.const 2)
  have hp : Computable (fun p : Nat × RawRegInstr => nthPrime ((p.2.1 - 1) / 2)) :=
    computable_nthPrime.comp hj.to_comp
  have hodd := computable_ite_prop
    (primrec_decide_eq (Primrec.nat_mod.comp hop (Primrec.const 2)) (Primrec.const 1)).to_comp
    (Primrec.nat_add.to_comp.comp hp (Computable.const 3))
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 3) hp)
      (Computable.const 3))
  have hlt := computable_ite_prop (primrec_decide_lt hj hr).to_comp hodd (Computable.const 1)
  have hfull := computable_ite_prop (primrec_decide_eq hop (Primrec.const 0)).to_comp
    (Computable.const 1) hlt
  exact hfull.to₂

/-- Pure-`Nat` helper for `compileRegInstr` parameterized by the precomputed prime `p`. -/
private def compileRegInstrWithPrime (r off tgtA tgtB op p : Nat) : List P2CMInstr :=
  if op = 0 then [.halt]
  else if (op - 1) / 2 < r then
    if op % 2 = 1 then mulBlock p off tgtA
    else divTestBlock p off tgtA tgtB
  else [.halt]

/-- `compileRegInstrWithPrime` is primitive recursive over `(Nat × Nat × Nat) × (Nat × Nat × Nat)`. -/
private theorem primrec_compileRegInstrWithPrime :
    Primrec (fun x : (Nat × Nat × Nat) × (Nat × Nat × Nat) =>
      compileRegInstrWithPrime x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2) := by
  let N6 := (Nat × Nat × Nat) × (Nat × Nat × Nat)
  have hr : Primrec (fun x : N6 => x.1.1) := Primrec.fst.comp Primrec.fst
  have hoff : Primrec (fun x : N6 => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hta : Primrec (fun x : N6 => x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have htb : Primrec (fun x : N6 => x.2.1) := Primrec.fst.comp Primrec.snd
  have hop : Primrec (fun x : N6 => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun x : N6 => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec (fun x : N6 => (x.2.2.1 - 1) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hop (Primrec.const 1)) (Primrec.const 2)
  have hmul : Primrec (fun x : N6 => mulBlock x.2.2.2 x.1.2.1 x.1.2.2) :=
    primrec_mulBlock.comp (hp.pair (hoff.pair hta))
  have hdiv : Primrec (fun x : N6 => divTestBlock x.2.2.2 x.1.2.1 x.1.2.2 x.2.1) :=
    primrec_divTestBlock.comp (hp.pair (hoff.pair (hta.pair htb)))
  have hodd := Primrec.ite
    (Primrec.eq.comp (Primrec.nat_mod.comp hop (Primrec.const 2)) (Primrec.const 1))
    hmul hdiv
  have hlt := Primrec.ite (Primrec.nat_lt.comp hj hr) hodd (Primrec.const [P2CMInstr.halt])
  exact Primrec.ite (Primrec.eq.comp hop (Primrec.const 0)) (Primrec.const [P2CMInstr.halt]) hlt

/-- `compileRegInstr` is computable as a function of `((r, offs), (endOff, (off, ins)))`. -/
private theorem computable_compileRegInstr :
    Computable (fun x : (Nat × List Nat) × (Nat × Nat × RawRegInstr) =>
      compileRegInstr x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  let X := (Nat × List Nat) × (Nat × Nat × RawRegInstr)
  have hr : Primrec (fun x : X => x.1.1) := Primrec.fst.comp Primrec.fst
  have hoffs : Primrec (fun x : X => x.1.2) := Primrec.snd.comp Primrec.fst
  have hend : Primrec (fun x : X => x.2.1) := Primrec.fst.comp Primrec.snd
  have hoff : Primrec (fun x : X => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hins : Primrec (fun x : X => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hop : Primrec (fun x : X => x.2.2.2.1) := Primrec.fst.comp hins
  have hna : Primrec (fun x : X => x.2.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hins)
  have hnb : Primrec (fun x : X => x.2.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp hins)
  have hta : Primrec (fun x : X => x.1.2.getD x.2.2.2.2.1 x.2.1) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hoffs hna) hend).of_eq
      fun x => by simp [List.getD_eq_getElem?_getD]
  have htb : Primrec (fun x : X => x.1.2.getD x.2.2.2.2.2 x.2.1) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hoffs hnb) hend).of_eq
      fun x => by simp [List.getD_eq_getElem?_getD]
  have hj : Primrec (fun x : X => (x.2.2.2.1 - 1) / 2) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hop (Primrec.const 1)) (Primrec.const 2)
  have hp : Computable (fun x : X => nthPrime ((x.2.2.2.1 - 1) / 2)) :=
    computable_nthPrime.comp hj.to_comp
  have hpack : Computable (fun x : X =>
      ((x.1.1, x.2.2.1, x.1.2.getD x.2.2.2.2.1 x.2.1),
       (x.1.2.getD x.2.2.2.2.2 x.2.1, x.2.2.2.1, nthPrime ((x.2.2.2.1 - 1) / 2)))) :=
    (hr.pair (hoff.pair hta)).to_comp.pair (htb.to_comp.pair (hop.to_comp.pair hp))
  exact (primrec_compileRegInstrWithPrime.to_comp.comp hpack).of_eq
    fun ⟨⟨r, offs⟩, endOff, off, op, na, nb⟩ => by
      dsimp only [compileRegInstr, compileRegInstrWithPrime]

/-- `regOffsets r prog 1` is computable in `(r, prog)`. -/
private theorem computable_regOffsets1 :
    Computable (fun rp : Nat × RawRegProg => regOffsets rp.1 rp.2 1) := by
  let step (rp : Nat × RawRegProg) (st : Nat × List Nat × Nat) : List Nat × Nat :=
    Option.casesOn rp.2[st.1]? (st.2.1, st.2.2) fun ins =>
      (st.2.2 :: st.2.1, st.2.2 + regInstrBlockLen rp.1 ins)
  have hstep : Computable₂ step := by
    let Q := (Nat × RawRegProg) × (Nat × List Nat × Nat)
    have hr : Computable (fun q : Q => q.1.1) := Computable.fst.comp Computable.fst
    have hprog : Computable (fun q : Q => q.1.2) := Computable.snd.comp Computable.fst
    have hk : Computable (fun q : Q => q.2.1) := Computable.fst.comp Computable.snd
    have hrev : Computable (fun q : Q => q.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hcur : Computable (fun q : Q => q.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hget : Computable (fun q : Q => q.1.2[q.2.1]?) :=
      Computable.list_getElem?.comp hprog hk
    have hsome : Computable₂ (fun (q : Q) (ins : RawRegInstr) =>
        (q.2.2.2 :: q.2.2.1, q.2.2.2 + regInstrBlockLen q.1.1 ins)) :=
      ((Computable.list_cons.comp (hcur.comp Computable.fst) (hrev.comp Computable.fst)).pair
        (Primrec.nat_add.to_comp.comp (hcur.comp Computable.fst)
          (computable_regInstrBlockLen.comp (hr.comp Computable.fst) Computable.snd))).to₂
    exact (Computable.option_casesOn hget (hrev.pair hcur) hsome).to₂
  let iter (rp : Nat × RawRegProg) (k : Nat) : List Nat × Nat :=
    Nat.rec (motive := fun _ => List Nat × Nat) ([], 1) (fun i acc => step rp (i, acc)) k
  have hiter : Computable (fun rp : Nat × RawRegProg => iter rp rp.2.length) :=
    Computable.nat_rec (Computable.list_length.comp Computable.snd)
      (Computable.const ([], 1)) hstep
  have hout : Computable (fun rp : Nat × RawRegProg =>
      let res := iter rp rp.2.length
      (res.2 :: res.1).reverse) :=
    Computable.list_reverse.comp
      (Computable.list_cons.comp (Computable.snd.comp hiter) (Computable.fst.comp hiter))
  refine hout.of_eq fun ⟨r, prog⟩ => ?_
  have hinv : ∀ m k revOffs curOff, m = prog.length - k → k ≤ prog.length →
      (Nat.rec (motive := fun _ => List Nat × Nat) (revOffs, curOff)
        (fun i acc => step (r, prog) (k + i, acc)) m).2 ::
      (Nat.rec (motive := fun _ => List Nat × Nat) (revOffs, curOff)
        (fun i acc => step (r, prog) (k + i, acc)) m).1 =
      (regOffsets r (prog.drop k) curOff).reverse ++ revOffs := by
    intro m
    induction m with
    | zero =>
      intro k revOffs curOff hm hle
      have hk : prog.length ≤ k := by omega
      simp [List.drop_eq_nil_of_le hk, regOffsets]
    | succ m ih =>
      intro k revOffs curOff hm hle
      have hlt : k < prog.length := by omega
      have hdrop : prog.drop k = prog[k] :: prog.drop (k + 1) := List.drop_eq_getElem_cons hlt
      have hshift : ∀ n (st : List Nat × Nat),
          Nat.rec (motive := fun _ => List Nat × Nat) st
            (fun i acc => step (r, prog) (k + i, acc)) (n + 1) =
          Nat.rec (motive := fun _ => List Nat × Nat) (step (r, prog) (k, st))
            (fun i acc => step (r, prog) (k + 1 + i, acc)) n := by
        intro n
        induction n with
        | zero => intro st; rfl
        | succ n ihn =>
          intro st
          change step (r, prog) (k + (n + 1),
            Nat.rec (motive := fun _ => List Nat × Nat) st
              (fun i acc => step (r, prog) (k + i, acc)) (n + 1)) =
            step (r, prog) (k + 1 + n,
              Nat.rec (motive := fun _ => List Nat × Nat) (step (r, prog) (k, st))
                (fun i acc => step (r, prog) (k + 1 + i, acc)) n)
          rw [ihn st, show k + (n + 1) = k + 1 + n by omega]
      rw [hshift m (revOffs, curOff)]
      have hst0 : step (r, prog) (k, revOffs, curOff) =
          (curOff :: revOffs, curOff + regInstrBlockLen r prog[k]) := by
        simp [step, List.getElem?_eq_getElem hlt]
      rw [hst0]
      have hrec := ih (k + 1) (curOff :: revOffs) (curOff + regInstrBlockLen r prog[k])
        (by omega) (by omega)
      rw [hrec, hdrop, regOffsets, List.reverse_cons, List.append_assoc]
      rfl
  have h0 := hinv prog.length 0 [] 1 (by omega) (Nat.zero_le _)
  simp only [List.drop_zero, List.append_nil] at h0
  dsimp only [iter]
  have heq0 : (fun i acc => step (r, prog) (0 + i, acc)) = (fun i acc => step (r, prog) (i, acc)) := by
    funext i acc; simp
  rw [heq0] at h0
  rw [h0, List.reverse_reverse]

/-- `compileRegBody r offs endOff prog 1` is computable in `(r, prog)`. -/
private theorem computable_compileRegBody1 :
    Computable (fun rp : Nat × RawRegProg =>
      let offs := regOffsets rp.1 rp.2 1
      let endOff := offs.getD rp.2.length 0
      compileRegBody rp.1 offs endOff rp.2 1) := by
  let P := (Nat × RawRegProg) × List Nat × Nat
  let step (p : P) (st : Nat × List P2CMInstr × Nat) : List P2CMInstr × Nat :=
    Option.casesOn p.1.2[st.1]? (st.2.1, st.2.2) fun ins =>
      (st.2.1 ++ compileRegInstr p.1.1 p.2.1 p.2.2 st.2.2 ins,
       st.2.2 + regInstrBlockLen p.1.1 ins)
  have hstep : Computable₂ step := by
    let Q := P × (Nat × List P2CMInstr × Nat)
    have hr : Primrec (fun q : Q => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hprog : Primrec (fun q : Q => q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hoffs : Primrec (fun q : Q => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hend : Primrec (fun q : Q => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun q : Q => q.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hcur : Primrec (fun q : Q => q.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hget : Computable (fun q : Q => q.1.1.2[q.2.1]?) :=
      (Primrec.list_getElem?.comp hprog hk).to_comp
    have harg : Primrec (fun qi : Q × RawRegInstr =>
        ((qi.1.1.1.1, qi.1.1.2.1), (qi.1.1.2.2, qi.1.2.2.2, qi.2))) :=
      ((hr.comp Primrec.fst).pair (hoffs.comp Primrec.fst)).pair
        ((hend.comp Primrec.fst).pair ((hcur.comp Primrec.fst).pair Primrec.snd))
    have hsome : Computable₂ (fun (q : Q) (ins : RawRegInstr) =>
        (q.2.2.1 ++ compileRegInstr q.1.1.1 q.1.2.1 q.1.2.2 q.2.2.2 ins,
         q.2.2.2 + regInstrBlockLen q.1.1.1 ins)) :=
      ((Computable.list_append.comp (hacc.comp Primrec.fst).to_comp
          (computable_compileRegInstr.comp harg.to_comp)).pair
        (Primrec.nat_add.to_comp.comp (hcur.comp Primrec.fst).to_comp
          (computable_regInstrBlockLen.comp (hr.comp Primrec.fst).to_comp Computable.snd))).to₂
    exact (Computable.option_casesOn hget (hacc.pair hcur).to_comp hsome).to₂
  have hP : Computable (fun rp : Nat × RawRegProg =>
      (rp, regOffsets rp.1 rp.2 1, (regOffsets rp.1 rp.2 1).getD rp.2.length 0)) :=
    Computable.id.pair (computable_regOffsets1.pair
      ((Primrec.option_getD.to_comp.comp
        (Computable.list_getElem?.comp computable_regOffsets1
          (Computable.list_length.comp Computable.snd))
        (Computable.const 0)).of_eq fun rp => by simp [List.getD_eq_getElem?_getD]))
  have hiter : Computable (fun p : P =>
      (Nat.rec (motive := fun _ => List P2CMInstr × Nat) ([], 1)
        (fun i acc => step p (i, acc)) p.1.2.length).1) :=
    Computable.fst.comp
      (Computable.nat_rec (Computable.list_length.comp (Computable.snd.comp Computable.fst))
        (Computable.const ([], 1)) hstep)
  refine (hiter.comp hP).of_eq fun ⟨r, prog⟩ => ?_
  set offs := regOffsets r prog 1
  set endOff := offs.getD prog.length 0
  have hinv : ∀ m k acc curOff, m = prog.length - k → k ≤ prog.length →
      (Nat.rec (motive := fun _ => List P2CMInstr × Nat) (acc, curOff)
        (fun i st => step ((r, prog), offs, endOff) (k + i, st)) m).1 =
      acc ++ compileRegBody r offs endOff (prog.drop k) curOff := by
    intro m
    induction m with
    | zero =>
      intro k acc curOff hm hle
      have hk : prog.length ≤ k := by omega
      simp [List.drop_eq_nil_of_le hk, compileRegBody]
    | succ m ih =>
      intro k acc curOff hm hle
      have hlt : k < prog.length := by omega
      have hdrop : prog.drop k = prog[k] :: prog.drop (k + 1) := List.drop_eq_getElem_cons hlt
      have hshift : ∀ n (st : List P2CMInstr × Nat),
          Nat.rec (motive := fun _ => List P2CMInstr × Nat) st
            (fun i s => step ((r, prog), offs, endOff) (k + i, s)) (n + 1) =
          Nat.rec (motive := fun _ => List P2CMInstr × Nat)
            (step ((r, prog), offs, endOff) (k, st))
            (fun i s => step ((r, prog), offs, endOff) (k + 1 + i, s)) n := by
        intro n
        induction n with
        | zero => intro st; rfl
        | succ n ihn =>
          intro st
          change step ((r, prog), offs, endOff) (k + (n + 1),
            Nat.rec (motive := fun _ => List P2CMInstr × Nat) st
              (fun i s => step ((r, prog), offs, endOff) (k + i, s)) (n + 1)) =
            step ((r, prog), offs, endOff) (k + 1 + n,
              Nat.rec (motive := fun _ => List P2CMInstr × Nat)
                (step ((r, prog), offs, endOff) (k, st))
                (fun i s => step ((r, prog), offs, endOff) (k + 1 + i, s)) n)
          rw [ihn st, show k + (n + 1) = k + 1 + n by omega]
      rw [hshift m (acc, curOff)]
      have hst0 : step ((r, prog), offs, endOff) (k, acc, curOff) =
          (acc ++ compileRegInstr r offs endOff curOff prog[k],
           curOff + regInstrBlockLen r prog[k]) := by
        simp [step, List.getElem?_eq_getElem hlt]
      rw [hst0]
      have hrec := ih (k + 1) (acc ++ compileRegInstr r offs endOff curOff prog[k])
        (curOff + regInstrBlockLen r prog[k]) (by omega) (by omega)
      rw [hrec, hdrop, compileRegBody, List.append_assoc]
  have h0 := hinv prog.length 0 [] 1 (by omega) (Nat.zero_le _)
  have heq0 : (fun i st => step ((r, prog), offs, endOff) (0 + i, st)) =
      (fun i st => step ((r, prog), offs, endOff) (i, st)) := by
    funext i st; simp
  rw [heq0] at h0
  simpa [offs, endOff] using h0

/-- `compileRegToP2CM` is computable in `(r, prog)`. -/
theorem computable_compileRegToP2CM :
    Computable (fun rp : Nat × RawRegProg => compileRegToP2CM rp.1 rp.2) :=
  Computable.list_append.comp
    (Computable.list_append.comp (Computable.const [P2CMInstr.inc .c0 1]) computable_compileRegBody1)
    (Computable.const [P2CMInstr.halt])

/-- `compileCodeToP2CM` is computable on `Nat.Partrec.Code`. -/
theorem computable_compileCodeToP2CM : Computable compileCodeToP2CM :=
  computable_compileRegToP2CM.comp compilePartrecToReg_primrec.to_comp

/-- End-to-end reduction `encodeCodeToFsub : Nat.Partrec.Code → Ctx × FTy × FTy` is computable. -/
theorem computable_encodeCodeToFsub : Computable encodeCodeToFsub :=
  primrec_encodeConfigInit.to_comp.comp computable_compileCodeToP2CM

/-! ## Section 3: Flagship Theorem 2 — Unconditional Undecidability of Full `F_<:` Subtyping -/

/-- Structured Full `F_<:` subtyping decision predicate on `(Γ, S, T)`. -/
def FullFsubSubQuery (q : Ctx × FTy × FTy) : Prop :=
  DeclSub q.1 q.2.1 q.2.2

/-- Pure-`Nat` Gödel-encoded Full `F_<:` subtyping decision predicate. -/
def FullFsubSubEncoded (n : Nat) : Prop :=
  ∃ q : Ctx × FTy × FTy, encode q = n ∧ DeclSub q.1 q.2.1 q.2.2

/-- Pullback of `ComputablePred` along any `Computable` reduction. -/
private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (hP : ComputablePred P) (hf : Computable f) :
    ComputablePred (fun a => P (f a)) := by
  rw [ComputablePred.computable_iff] at hP ⊢
  obtain ⟨g, hg, hEq⟩ := hP
  refine ⟨g ∘ f, hg.comp hf, ?_⟩
  funext a
  exact congrFun hEq (f a)

/-- Pullback of `REPred` along any `Computable` reduction. -/
private theorem rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {f : α → β} (hP : REPred P) (hf : Computable f) :
    REPred (fun a => P (f a)) :=
  Partrec.comp hP hf

/-- **Undecidability of Two-Counter Machine Halting (`P2CM`)**:
no computable algorithm decides `P2CMHalts M ⟨0, 0, 0⟩`. -/
theorem p2cm_halting_undecidable : ¬ ComputablePred (fun M : P2CM => P2CMHalts M ⟨0, 0, 0⟩) := by
  intro hdec
  have hcode : ComputablePred (fun c : Code => (c.eval 0).Dom) :=
    (computablePred_comp hdec computable_compileCodeToP2CM).of_eq fun c =>
      (compileCodeToP2CM_halts_iff c).symm
  exact ComputablePred.halting_problem 0 hcode

/-- **Flagship Theorem 2a — Unconditional Undecidability of Full `F_<:` Subtyping (`DeclSub`):**
no computable algorithm decides declarative Full `F_<:` subtyping `DeclSub`. -/
theorem pierce94_fullFsub_undecidable : ¬ ComputablePred FullFsubSubQuery := by
  intro hdec
  have hcode : ComputablePred (fun c : Code => (c.eval 0).Dom) :=
    (computablePred_comp hdec computable_encodeCodeToFsub).of_eq fun c =>
      (code_dom_iff_fullFsub c).symm
  exact ComputablePred.halting_problem 0 hcode

/-- **Flagship Theorem 2b — Unconditional Undecidability of Algorithmic Full `F_<:` Subtyping:**
no computable algorithm decides `AlgSub`. -/
theorem pierce94_algSub_undecidable :
    ¬ ComputablePred (fun q : Ctx × FTy × FTy => AlgSub q.1 q.2.1 q.2.2) := by
  intro hdec
  exact pierce94_fullFsub_undecidable (hdec.of_eq fun q => (declSub_iff_algSub q.1 q.2.1 q.2.2).symm)

/-- **Flagship Theorem 2c — Unconditional Undecidability on `Nat` (`FullFsubSubEncoded`):**
no computable predicate on `Nat` decides Gödel-encoded Full `F_<:` subtyping judgments. -/
theorem pierce94_fullFsub_encoded_undecidable : ¬ ComputablePred FullFsubSubEncoded := by
  intro hdec
  have hq : ComputablePred FullFsubSubQuery :=
    (computablePred_comp hdec Computable.encode).of_eq fun q => by
      constructor
      · rintro ⟨q', heq, hsub⟩
        have : q' = q := Encodable.encode_injective heq
        subst this; exact hsub
      · intro hsub
        exact ⟨q, rfl, hsub⟩
  exact pierce94_fullFsub_undecidable hq

/-- **Non-Co-Semi-Decidability of Full `F_<:` Subtyping:**
the complement of Full `F_<:` subtyping (`¬ DeclSub`) is not recursively enumerable (`¬ REPred`). -/
theorem pierce94_fullFsub_not_co_re :
    ¬ REPred (fun q : Ctx × FTy × FTy => ¬ DeclSub q.1 q.2.1 q.2.2) := by
  intro hre
  have hcode : REPred (fun c : Code => ¬ (c.eval 0).Dom) :=
    (rePred_comp hre computable_encodeCodeToFsub).of_eq fun c =>
      not_congr (code_dom_iff_fullFsub c).symm
  exact ComputablePred.halting_problem_not_re 0 hcode

/-! ## Section 4: Flagship Theorem 3 — Non-Terminating Loop, Kernel vs. Full Sharpness & Traces -/

/-- Pierce's closed self-applying loop type `θ := ∀ α <: ⊤. ¬(∀ β <: α. ¬β)` (Ghelli 1990;
Pierce 1994 §2). In an acyclic context `[thetaLoop]`, variable `0` unfolds identically to a
self-referential `X <: ¬(∀ Y <: X. ¬Y)` loop, driving algorithmic Full `F_<:` search into an
unbounded growing-context cycle while Kernel `F_<:` terminates immediately. -/
def thetaLoop : FTy :=
  .all .top (neg (.all (.tvar 0) (neg (.tvar 0))))

/-- `thetaLoop` is strictly closed (`Closed thetaLoop`), so `[thetaLoop]` is acyclic. -/
theorem closed_thetaLoop : Closed thetaLoop := by
  simp [thetaLoop, Closed, ClosedAt, neg]

/-- Growing acyclic context chain `X <: θ, Y₁ <: X, ..., Y_k <: Y_{k-1}` reached after `k`
cycles of Pierce's non-terminating Full `F_<:` query. -/
def loopCtx : Nat → Ctx
  | 0 => [thetaLoop]
  | k + 1 => .tvar 0 :: loopCtx k

/-- The looping RHS `∀ β <: #0. ¬β`. -/
def loopRHS : FTy := .all (.tvar 0) (neg (.tvar 0))

/-- Clean lookup characterization for `loopCtx k`: index `i < k` promotes to `tvar (i + 1)`,
and index `k` promotes to `thetaLoop`. -/
theorem ctxLookup_loopCtx_lt {k i : Nat} (hlt : i < k) :
    ctxLookup (loopCtx k) i = some (.tvar (i + 1)) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => simp [loopCtx, ctxLookup, shift, shiftIdx]
    | succ j =>
      rw [loopCtx, ctxLookup_succ, ih (Nat.lt_of_succ_lt_succ hlt)]
      simp [shift, shiftIdx]

/-- Lookup at the bottom index `k` of `loopCtx k` hits the closed type `thetaLoop`. -/
theorem ctxLookup_loopCtx_eq (k : Nat) :
    ctxLookup (loopCtx k) k = some thetaLoop := by
  induction k with
  | zero => simp [loopCtx, ctxLookup, shift_of_closed closed_thetaLoop]
  | succ k ih =>
    rw [loopCtx, ctxLookup_succ, ih]
    simp [shift_of_closed closed_thetaLoop]

/-- Unfolding `tvar i` (`i ≤ k`) in `loopCtx k` strictly decreases `AlgSubD` size and reaches
`thetaLoop`. -/
theorem algSubD_loopCtx_chain {k i d : Nat} {T : FTy}
    (hi : i ≤ k) (hneTop : T ≠ .top) (hneVar : ∀ j, T ≠ .tvar j)
    (h : AlgSubD d (loopCtx k) (.tvar i) T) :
    ∃ d', d' < d ∧ AlgSubD d' (loopCtx k) thetaLoop T := by
  induction hgap : k - i generalizing i d with
  | zero =>
    have heq : i = k := by omega
    subst heq
    exact algSubD_tvar_inv hneTop (hneVar i) (ctxLookup_loopCtx_eq i) h
  | succ g ih =>
    have hlt : i < k := by omega
    obtain ⟨d₁, hlt₁, h1⟩ := algSubD_tvar_inv hneTop (hneVar i) (ctxLookup_loopCtx_lt hlt) h
    obtain ⟨d₂, hlt₂, h2⟩ := ih (i := i + 1) (by omega) h1 (by omega)
    exact ⟨d₂, Nat.lt_trans hlt₂ hlt₁, h2⟩

/-- One full cycle of Pierce's loop strictly shrinks any hypothetical `AlgSubD` derivation from
`loopCtx k` to `loopCtx (k + 1)`. -/
theorem pierce94_loop_cycle_algSubD {k d : Nat}
    (h : AlgSubD d (loopCtx k) (.tvar 0) loopRHS) :
    ∃ d', d' < d ∧ AlgSubD d' (loopCtx (k + 1)) (.tvar 0) loopRHS := by
  obtain ⟨d₁, hlt₁, h1⟩ :=
    algSubD_loopCtx_chain (Nat.zero_le k) (by intro h; cases h) (fun _ h => by cases h) h
  obtain ⟨_, d₂, _, hlt₂, _, h2⟩ := algSubD_all_inv h1
  obtain ⟨d₃, hlt₃, h3⟩ := algSubD_neg_inv h2
  exact ⟨d₃, by omega, h3⟩

/-- Deterministic `searchAlgSubFuel` step along the `loopCtx k` variable chain (`r` promotions left). -/
private theorem searchAlgSubFuel_loop_chain {k : Nat} :
    ∀ (r i fuel : Nat), i + r = k →
      searchAlgSubFuel (fuel + r + 1) (loopCtx k) (.tvar i) loopRHS =
        searchAlgSubFuel fuel (loopCtx k) thetaLoop loopRHS := by
  intro r
  induction r with
  | zero =>
    intro i fuel hik
    have hi : i = k := by omega
    subst hi
    simp only [searchAlgSubFuel, algStep, loopRHS, ctxLookup_loopCtx_eq]
  | succ r ih =>
    intro i fuel hik
    have hlt : i < k := by omega
    rw [show fuel + (r + 1) + 1 = (fuel + r + 1) + 1 by omega]
    simp only [searchAlgSubFuel, algStep, loopRHS, ctxLookup_loopCtx_lt hlt]
    exact ih (i + 1) fuel (by omega)

/-- **Exact Non-Termination Cycle of `searchAlgSubFuel` on Pierce's Loop:**
for every `k` and every positive fuel `fuel + 1`, after `k + 3` deterministic algorithmic steps
`loopCtx k` advances identically to `loopCtx (k + 1)` with strictly reduced fuel `fuel + 1`,
never terminating at any finite fuel budget. -/
theorem pierce94_loop_step_cycle (k fuel : Nat) :
    searchAlgSubFuel (fuel + k + 4) (loopCtx k) (.tvar 0) loopRHS =
      searchAlgSubFuel (fuel + 1) (loopCtx (k + 1)) (.tvar 0) loopRHS := by
  rw [show fuel + k + 4 = (fuel + 3) + k + 1 by omega]
  rw [searchAlgSubFuel_loop_chain k 0 (fuel + 3) (Nat.zero_add k)]
  have h1 : searchAlgSubFuel (fuel + 3) (loopCtx k) thetaLoop loopRHS =
      (searchAlgSubFuel (fuel + 2) (loopCtx k) (.tvar 0) .top &&
       searchAlgSubFuel (fuel + 2) (loopCtx (k + 1)) (neg loopRHS) (neg (.tvar 0))) := rfl
  have h2 : searchAlgSubFuel (fuel + 2) (loopCtx k) (.tvar 0) .top = true := rfl
  have h3 : searchAlgSubFuel (fuel + 2) (loopCtx (k + 1)) (neg loopRHS) (neg (.tvar 0)) =
      (searchAlgSubFuel (fuel + 1) (loopCtx (k + 1)) (.tvar 0) loopRHS &&
       searchAlgSubFuel (fuel + 1) (.tvar 0 :: loopCtx (k + 1)) (.tvar 0) (.tvar 0)) := rfl
  have h4 : searchAlgSubFuel (fuel + 1) (.tvar 0 :: loopCtx (k + 1)) (.tvar 0) (.tvar 0) = true := by
    simp [searchAlgSubFuel, algStep]
  rw [h1, h2, Bool.true_and, h3, h4, Bool.and_true]

/-- **Flagship Theorem 3a — Pierce's Non-Terminating Algorithmic Subtyping Loop:**
1. `[thetaLoop]` is strictly acyclic (`Closed thetaLoop`),
2. Deterministic `searchAlgSubFuel` enters an infinite growing-context loop and returns `false`
   at every finite fuel budget,
3. `[thetaLoop] ⊢ #0 <: ∀ β <: #0. ¬β` is not derivable in `AlgSub` or `DeclSub`, AND
4. Kernel `F_<:` terminates immediately and rejects it (`decideKernelSub = false` by `rfl`). -/
theorem pierce94_nonterminating_loop :
    Closed thetaLoop ∧
    (∀ k fuel, searchAlgSubFuel (fuel + k + 4) (loopCtx k) (.tvar 0) loopRHS =
      searchAlgSubFuel (fuel + 1) (loopCtx (k + 1)) (.tvar 0) loopRHS) ∧
    (∀ fuel, searchAlgSubFuel fuel [thetaLoop] (.tvar 0) loopRHS = false) ∧
    ¬ AlgSub [thetaLoop] (.tvar 0) loopRHS ∧
    ¬ DeclSub [thetaLoop] (.tvar 0) loopRHS ∧
    decideKernelSub [thetaLoop] (.tvar 0) loopRHS = false ∧
    ¬ KernelDeclSub [thetaLoop] (.tvar 0) loopRHS := by
  have hnotAlg : ∀ k, ¬ AlgSub (loopCtx k) (.tvar 0) loopRHS := by
    intro k halg
    obtain ⟨d, hd⟩ := algSub_iff_exists_algSubD.mp halg
    clear halg
    induction d using Nat.strongRecOn generalizing k with
    | ind d ih =>
      obtain ⟨d', hlt, hd'⟩ := pierce94_loop_cycle_algSubD hd
      exact ih d' hlt (k + 1) hd'
  have hnotAlg0 : ¬ AlgSub [thetaLoop] (.tvar 0) loopRHS := hnotAlg 0
  have hfalse : ∀ fuel, searchAlgSubFuel fuel [thetaLoop] (.tvar 0) loopRHS = false := by
    intro fuel
    cases hb : searchAlgSubFuel fuel [thetaLoop] (.tvar 0) loopRHS with
    | false => rfl
    | true => exact False.elim (hnotAlg0 (searchAlgSubFuel_sound fuel _ _ _ hb))
  have hker : decideKernelSub [thetaLoop] (.tvar 0) loopRHS = false := rfl
  refine ⟨closed_thetaLoop, pierce94_loop_step_cycle, hfalse, hnotAlg0,
    fun h => hnotAlg0 ((declSub_iff_algSub _ _ _).mp h), hker,
    fun h => by
      have ht := (decideKernelSub_iff_decl [thetaLoop] (.tvar 0) loopRHS).mpr h
      rw [hker] at ht; cases ht⟩

/-- Witness LHS separating Full `F_<:` from Kernel `F_<:`: `∀ X <: ⊤. X`. -/
def witnessFullOnlyS : FTy := .all .top (.tvar 0)

/-- Witness RHS separating Full `F_<:` from Kernel `F_<:`: `∀ X <: (⊤ → ⊤). X`. -/
def witnessFullOnlyT : FTy := .all (.arr .top .top) (.tvar 0)

/-- **Flagship Theorem 3b — Strict Inclusion `Kernel F_<: ⊊ Full F_<:`:**
every Kernel `F_<:` judgment is valid in Full `F_<:`, yet `[] ⊢ (∀ X <: ⊤. X) <: (∀ X <: (⊤ → ⊤). X)`
is valid in Full `F_<:` (`searchAlgSubFuel 3 = true` by `rfl`) and rejected by Kernel `F_<:`
(`decideKernelSub = false` by `rfl`). -/
theorem pierce94_kernel_strict_subset_full :
    (∀ Γ S T, KernelDeclSub Γ S T → DeclSub Γ S T) ∧
    searchAlgSubFuel 3 [] witnessFullOnlyS witnessFullOnlyT = true ∧
    DeclSub [] witnessFullOnlyS witnessFullOnlyT ∧
    decideKernelSub [] witnessFullOnlyS witnessFullOnlyT = false ∧
    ¬ KernelDeclSub [] witnessFullOnlyS witnessFullOnlyT := by
  have hsearch : searchAlgSubFuel 3 [] witnessFullOnlyS witnessFullOnlyT = true := rfl
  have hker : decideKernelSub [] witnessFullOnlyS witnessFullOnlyT = false := rfl
  refine ⟨fun _ _ _ h => kernelDeclSub_to_declSub h, hsearch,
    (declSub_iff_algSub _ _ _).mpr (searchAlgSubFuel_sound 3 _ _ _ hsearch), hker,
    fun h => by
      have ht := (decideKernelSub_iff_decl [] witnessFullOnlyS witnessFullOnlyT).mpr h
      rw [hker] at ht; cases ht⟩

/-- Concrete halting 2-counter machine: increments `c0` (`0 → 1`), then decrements `c0` (`1 → 0`)
and jumps via `ifPos` to `.halt` at pc `2`. -/
def sampleIncDecHalt : P2CM :=
  [.inc .c0 1, .decJump .c0 3 2, .halt]

/-- Concrete non-halting 2-counter machine: loops forever incrementing `c0`. -/
def sampleLoop : P2CM :=
  [.inc .c0 0]

/-- `sampleLoop` never halts from any `(0, c0, c1)` configuration. -/
theorem sampleLoop_not_halts : ¬ P2CMHalts sampleLoop ⟨0, 0, 0⟩ := by
  rintro ⟨t, cfgEnd, ht, hnone⟩
  have hrun : ∀ n c0, p2cmStepN sampleLoop n ⟨0, c0, 0⟩ = some ⟨0, c0 + n, 0⟩ := by
    intro n
    induction n with
    | zero => intro c0; rfl
    | succ n ih =>
      intro c0
      have hst : p2cmStep sampleLoop ⟨0, c0, 0⟩ = some ⟨0, c0 + 1, 0⟩ := rfl
      rw [p2cmStepN, hst, Option.bind_some, ih (c0 + 1)]
      congr 2; omega
  rw [hrun t 0, Option.some.injEq] at ht
  subst ht
  simp [p2cmStep, sampleLoop] at hnone

/-- **Flagship Theorem 3c — Complete Sharpness & Kernel-Checked `P2CM` → Full `F_<:` Witnesses:**
Unites:
1. Full `F_<:` undecidability (`¬ ComputablePred FullFsubSubQuery`, `¬ ComputablePred FullFsubSubEncoded`)
   vs. Kernel `F_<:` constructive decidability (`decideKernelSub_iff_decl`),
2. Strict inclusion `Kernel F_<: ⊊ Full F_<:` and Pierce's non-terminating acyclic loop, and
3. Kernel-executed `rfl` traces: `sampleIncDecHalt` halts in 2 steps and its encoded Full `F_<:`
   subtyping query succeeds in `searchAlgSubFuel 80` by `rfl` (while Kernel `F_<:` rejects it by
   `rfl`), whereas `sampleLoop` diverges and its encoded Full `F_<:` query is non-derivable. -/
theorem pierce94_sharpness_and_witnesses :
    (¬ ComputablePred FullFsubSubQuery ∧
     ¬ ComputablePred FullFsubSubEncoded ∧
     ∀ Γ S T, decideKernelSub Γ S T = true ↔ KernelDeclSub Γ S T) ∧
    (p2cmStepN sampleIncDecHalt 2 ⟨0, 0, 0⟩ = some ⟨2, 0, 0⟩ ∧
     p2cmStep sampleIncDecHalt ⟨2, 0, 0⟩ = none ∧
     searchAlgSubFuel 80
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 = true ∧
     DeclSub
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 ∧
     decideKernelSub
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
       (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 = false) ∧
    (¬ P2CMHalts sampleLoop ⟨0, 0, 0⟩ ∧
     ¬ DeclSub
       (encodeConfig sampleLoop ⟨0, 0, 0⟩).1
       (encodeConfig sampleLoop ⟨0, 0, 0⟩).2.1
       (encodeConfig sampleLoop ⟨0, 0, 0⟩).2.2) := by
  have htrace : searchAlgSubFuel 80
      (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
      (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
      (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 = true := rfl
  have hker_rej : decideKernelSub
      (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).1
      (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.1
      (encodeConfig sampleIncDecHalt ⟨0, 0, 0⟩).2.2 = false := rfl
  refine ⟨⟨pierce94_fullFsub_undecidable, pierce94_fullFsub_encoded_undecidable,
            decideKernelSub_iff_decl⟩,
          ⟨rfl, rfl, htrace,
            (declSub_iff_algSub _ _ _).mpr (searchAlgSubFuel_sound 80 _ _ _ htrace),
            hker_rej⟩,
          ⟨sampleLoop_not_halts,
            fun h => sampleLoop_not_halts ((p2cmHalts_iff_declSub sampleLoop ⟨0, 0, 0⟩).mpr h)⟩⟩

end PNP.Pierce94SubtypingUndecidabilityTheorem
