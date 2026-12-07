/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LeivantMarionTieredPSpaceSound
import PNP.SATTimeSpaceTradeoff

/-!
# Leivant–Marion Tiered Parameter-Substitution Characterization of `PSPACE`
(`PNP.LeivantMarionTieredPSpace`)

This module completes the Leivant–Marion (1997) machine-free characterization of polynomial space
(`InBM_PSPACE L ↔ InTieredSubstPSpace L`) atop `PNP.LeivantMarionTieredPSpaceSound`:

1. **Prefix-Free Configuration Codec (`Section 5a`):**
   Formalizes `encPSpaceCfg` / `decPSpaceCfg` encoding physical `BinaryMachine.Config` states
   `(q, l, cur, r)` together with `stepPadSpace` reductions.
2. **Tier-1 Drivers & Tape-Comparison Combinators (`Section 5b–5c`):**
   Constructs `CorePolyTimeFn` drivers (`core_savitchDrv`, `core_pspaceInitCfg`, `core_capDrv`,
   `core_lCfgDrv`), compiled into tier-1 `TieredWordProg [1] 0` drivers driving bounded linear
   tape-list matching (`eqSymListThen`, `oneEqListProg`, `twoEqListsProg`).
3. **Savitch Completeness & Bidirectional `PSPACE` Equivalence (`Section 5d`):**
   Formalizes single-step `BinaryMachine` transition checking, midpoint guessing, Savitch
   halving reachability directly inside `TieredSubstProg`, and proves
   `inBM_pspace_iff_tieredSubstRec` (`InBM_PSPACE L ↔ InTieredSubstPSpace L`) as well as
   `inTieredWordComputable_implies_tieredSubstPSpace`.

Prior art context: building alongside `Heraud & Nowak` (*ITP* 2011, Coq `BC ↔ Cobham`),
`Férée, Hainry, Hoyrup, & Péchoux` (*CPP* 2018, Coq polynomial quasi-interpretations), and
`Glover & Hoffmann` (*LICS* 2026, Istari `LFPL`), this module paired with
`PNP.LeivantMarionTieredPSpaceSound` establishes the full `TieredSubstProg = PSPACE` theorem.
-/

set_option autoImplicit false

namespace PNP.LeivantMarionTieredPSpace

open PNP.BellantoniCookSafeRecCore (Word)
open PNP.BinaryMachine hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.LeivantTieredWordRecCore
open PNP.LeivantTieredWordRecFPEquiv
open PNP.SATTimeSpaceTradeoff hiding Word
open PNP.LeivantMarionTieredPSpaceTier1
open PNP.LeivantMarionTieredPSpaceDFS

/-! ## Section 5: Savitch `PSPACE` Completeness (`BMPSpace → TieredSubstProg`) -/

section SavitchCompleteness

open PNP.LeivantMarionTieredPSpaceTier1
open PNP.LeivantMarionTieredPSpaceDFS
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.ClockedSearch (Executes)

/-- Unary encoding of a natural number as `q` copies of `true` terminated by `false`. -/
def pspaceUnary (q : Nat) : Word := List.replicate q true ++ [false]

/-- Exact bit-length `q + 1` of `pspaceUnary q`. -/
@[simp] theorem pspaceUnary_length (q : Nat) : (pspaceUnary q).length = q + 1 := by
  simp [pspaceUnary]

/-- Prefix-free decoder for `pspaceUnary`. -/
def parsePspaceUnary : Word → Option (Nat × Word)
  | false :: rest => some (0, rest)
  | true :: rest => (parsePspaceUnary rest).map fun p => (p.1 + 1, p.2)
  | [] => none

/-- `parsePspaceUnary` recovers `(q, rest)` from `pspaceUnary q ++ rest`. -/
@[simp] theorem parsePspaceUnary_append (q : Nat) (rest : Word) :
    parsePspaceUnary (pspaceUnary q ++ rest) = some (q, rest) := by
  induction q with
  | zero => rfl
  | succ q ih =>
      have h : pspaceUnary (q + 1) ++ rest = true :: (pspaceUnary q ++ rest) := by
        simp only [pspaceUnary, List.replicate_succ, List.cons_append]
      rw [h, parsePspaceUnary, ih]; rfl

/-- Prefix-free configuration encoder `encPSpaceCfg` for Leivant–Marion Savitch simulation:
stores `pspaceUnary q`, the scanned symbol `encSym cur`, the left tape stack `encSymList l`,
and the right tape stack `encSymList r` so left-to-right bit streaming peels `q` and `cur`
at the front and preserves `l`/`r` stack tops at their heads. -/
def encPSpaceCfg (c : BinaryMachine.Config) : Word :=
  pspaceUnary c.1 ++ SATTimeSpaceTradeoff.encSym c.2.2.1 ++
    SATTimeSpaceTradeoff.encSymList c.2.1 ++ SATTimeSpaceTradeoff.encSymList c.2.2.2

/-- Prefix-free decoder inverting `encPSpaceCfg`. -/
def decPSpaceCfg (xs : Word) : Option (BinaryMachine.Config × Word) := do
  let (q, r1) ← parsePspaceUnary xs
  let (cur, r2) ← SATTimeSpaceTradeoff.decSym r1
  let (l, r3) ← SATTimeSpaceTradeoff.decSymListAux (r2.length + 1) r2
  let (r, rest) ← SATTimeSpaceTradeoff.decSymListAux (r3.length + 1) r3
  pure ((q, (l, cur, r)), rest)

/-- Exact bit-length formula for `encPSpaceCfg c`. -/
theorem encPSpaceCfg_length_eq (c : BinaryMachine.Config) :
    (encPSpaceCfg c).length = c.1 + 2 * (c.2.1.length + 1 + c.2.2.2.length) + 5 := by
  unfold encPSpaceCfg
  simp only [List.length_append, pspaceUnary_length, SATTimeSpaceTradeoff.encSymList_length,
    SATTimeSpaceTradeoff.encSym_length]
  omega

/-- Strict bit-length bound `(encPSpaceCfg c).length < pLen + 2 * S + 5` whenever
`c.1 < pLen` and `SpaceBounded S c`. -/
theorem encPSpaceCfg_length_lt {pLen S : Nat} {c : BinaryMachine.Config}
    (hq : c.1 < pLen) (hs : SATTimeSpaceTradeoff.SpaceBounded S c) :
    (encPSpaceCfg c).length < pLen + 2 * S + 5 := by
  rw [encPSpaceCfg_length_eq]
  unfold SATTimeSpaceTradeoff.SpaceBounded at hs
  omega

private theorem len_le_pspaceSymList_app (xs : List BinaryMachine.Symbol) (r : Word) :
    xs.length + 1 ≤ (SATTimeSpaceTradeoff.encSymList xs ++ r).length + 1 := by
  rw [List.length_append, SATTimeSpaceTradeoff.encSymList_length]
  omega

private theorem decSymListAux_pspace_app (xs : List BinaryMachine.Symbol) :
    ∀ {fuel : Nat} (rest : Word), xs.length + 1 ≤ fuel →
      SATTimeSpaceTradeoff.decSymListAux fuel (SATTimeSpaceTradeoff.encSymList xs ++ rest) =
        some (xs, rest)
  | 0, _, hf => False.elim (Nat.not_lt_zero _ hf)
  | fuel + 1, rest, hf => by
      cases xs with
      | nil => rfl
      | cons s tl =>
          have htl : tl.length + 1 ≤ fuel := Nat.le_of_succ_le_succ hf
          have hcons : SATTimeSpaceTradeoff.encSymList (s :: tl) ++ rest =
              SATTimeSpaceTradeoff.encSym s ++ (SATTimeSpaceTradeoff.encSymList tl ++ rest) := by
            simp only [SATTimeSpaceTradeoff.encSymList, List.flatMap_cons, List.append_assoc]
          rw [hcons]
          rcases s with _ | ⟨_ | _⟩ <;>
            (dsimp only [SATTimeSpaceTradeoff.encSym, List.cons_append, List.nil_append,
              SATTimeSpaceTradeoff.decSymListAux]
             rw [decSymListAux_pspace_app tl rest htl]; rfl)

/-- `decPSpaceCfg` exactly recovers `(c, rest)` from `encPSpaceCfg c ++ rest`. -/
theorem decPSpaceCfg_encPSpaceCfg_append (c : BinaryMachine.Config) (rest : Word) :
    decPSpaceCfg (encPSpaceCfg c ++ rest) = some (c, rest) := by
  unfold decPSpaceCfg encPSpaceCfg
  rw [List.append_assoc, List.append_assoc, List.append_assoc, parsePspaceUnary_append]
  simp only [Bind.bind, Option.bind,
    SATTimeSpaceTradeoff.decSym_encSym_append,
    decSymListAux_pspace_app c.2.1 _ (len_le_pspaceSymList_app _ _),
    decSymListAux_pspace_app c.2.2.2 rest (len_le_pspaceSymList_app _ _),
    Pure.pure]

/-- Injectivity of `encPSpaceCfg` on `BinaryMachine.Config`. -/
theorem encPSpaceCfg_injective : Function.Injective encPSpaceCfg := by
  intro c₁ c₂ h
  have h1 := decPSpaceCfg_encPSpaceCfg_append c₁ []
  rw [h, decPSpaceCfg_encPSpaceCfg_append c₂ []] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

private theorem executes_implies_stepNSpace (p : BinaryMachine.Program) (S : Nat) :
    ∀ {t : Nat} {c₀ c₁ : BinaryMachine.Config},
      Executes (BinaryMachine.step p) c₀ t c₁ →
      (∀ k ≤ t, ∀ mid : BinaryMachine.Config,
        Executes (BinaryMachine.step p) c₀ k mid → SATTimeSpaceTradeoff.SpaceBounded S mid) →
      SATTimeSpaceTradeoff.stepNSpace p S t c₀ = some c₁
  | 0, c₀, c₁, hex, hall => by
      cases hex
      have hsb := hall 0 (Nat.le_refl 0) c₀ (Executes.refl _)
      simp only [SATTimeSpaceTradeoff.stepNSpace, hsb, ↓reduceIte]
  | t + 1, c₀, c₁, Executes.next hstep hrest, hall => by
      have hsb0 := hall 0 (Nat.zero_le _) c₀ (Executes.refl _)
      have hnext := executes_implies_stepNSpace p S hrest (fun k hk mid hm =>
        hall (k + 1) (Nat.succ_le_succ hk) mid (Executes.next hstep hm))
      simp only [SATTimeSpaceTradeoff.stepNSpace, hsb0, ↓reduceIte, hstep, Option.bind_some, hnext]

private theorem executes_lt_prog_len (p : BinaryMachine.Program) :
    ∀ {t : Nat} {c₀ c₁ : BinaryMachine.Config},
      0 < p.length → c₀.1 < p.length → Executes (BinaryMachine.step p) c₀ t c₁ → c₁.1 < p.length
  | 0, c₀, _, _, hq, Executes.refl _ => hq
  | t + 1, c₀, c₁, hp, hq, Executes.next hstep hrest => by
      unfold BinaryMachine.step at hstep
      cases hl : BinaryMachine.lookup p c₀.1 c₀.2.2.1 with
      | none => simp [hl] at hstep
      | some ins =>
          simp only [hl, Option.bind_some] at hstep
          by_cases hlt : ins.1 < p.length
          · simp only [hlt, ↓reduceIte] at hstep
            cases ha : BinaryMachine.action ins.2 c₀.2 with
            | none => simp [ha] at hstep
            | some td =>
                simp only [ha, Option.map_some, Option.some.injEq] at hstep
                subst hstep
                exact executes_lt_prog_len p hp hlt hrest
          · simp [hlt] at hstep

private theorem haltOutput_lt_prog_len {p : BinaryMachine.Program} {c : BinaryMachine.Config}
    {b : Bool} (h : BinaryMachine.haltOutput p c = some b) : c.1 < p.length := by
  unfold BinaryMachine.haltOutput BinaryMachine.lookup at h
  cases hpq : p[c.1]? with
  | none => simp [hpq] at h
  | some _ => exact (List.getElem?_eq_some_iff.mp hpq).1

private theorem executes_halt_det {p : BinaryMachine.Program} :
    ∀ {t₁ t₂ : Nat} {c₀ c₁ c₂ : BinaryMachine.Config},
      Executes (BinaryMachine.step p) c₀ t₁ c₁ → BinaryMachine.step p c₁ = none →
      Executes (BinaryMachine.step p) c₀ t₂ c₂ → BinaryMachine.step p c₂ = none →
      c₁ = c₂
  | 0, 0, _, _, _, Executes.refl _, _, Executes.refl _, _ => rfl
  | 0, _ + 1, _, _, _, Executes.refl _, hh1, Executes.next hst _, _ => by
      rw [hh1] at hst; cases hst
  | _ + 1, 0, _, _, _, Executes.next hst _, _, Executes.refl _, hh2 => by
      rw [hh2] at hst; cases hst
  | _ + 1, _ + 1, _, _, _, Executes.next hst1 hr1, hh1, Executes.next hst2 hr2, hh2 => by
      rw [hst1] at hst2
      cases Option.some.inj hst2
      exact executes_halt_det hr1 hh1 hr2 hh2

private theorem bm_pspace_witness_iff_stepPadSpace {L : Word → Bool} (w : BMPSpaceWitness L) :
    ∀ x : Word,
      let S := w.spaceCoeff * (x.length + 1) ^ w.spaceDeg + x.length + 1
      let D := max w.timeCoeff 1 * S
      L x = true ↔
        ∃ final : BinaryMachine.Config,
          SATTimeSpaceTradeoff.SpaceBounded S final ∧ final.1 < w.prog.length ∧
          BinaryMachine.haltOutput w.prog final = some true ∧
          SATTimeSpaceTradeoff.stepPadSpace w.prog S (2 ^ D) (BinaryMachine.initial x) = some final := by
  intro x S D
  have hw := w.spec x
  dsimp only at hw
  obtain ⟨t, ht, final0, hex0, hsb0, hall0, hho0⟩ := hw
  have hhalt0 : BinaryMachine.step w.prog final0 = none := BinaryMachine.haltOutput_halts w.prog final0 hho0
  have hlt0 : final0.1 < w.prog.length := haltOutput_lt_prog_len hho0
  have hns0 := executes_implies_stepNSpace w.prog S hex0 hall0
  have ht_le_D : t ≤ 2 ^ D := by
    have hD_le : w.timeCoeff * S ≤ D := Nat.mul_le_mul_right S (Nat.le_max_left _ _)
    exact le_trans ht (Nat.pow_le_pow_right (by decide) hD_le)
  have hpad0 : SATTimeSpaceTradeoff.stepPadSpace w.prog S (2 ^ D) (BinaryMachine.initial x) = some final0 :=
    SATTimeSpaceTradeoff.stepPadSpace_of_executes_halt w.prog S ht_le_D hhalt0 hsb0 hex0
      (fun _ _ => trivial) hns0
  constructor
  · intro hLx
    rw [hLx] at hho0
    exact ⟨final0, hsb0, hlt0, hho0, hpad0⟩
  · rintro ⟨final1, _, _, hho1, hpad1⟩
    have hhalt1 : BinaryMachine.step w.prog final1 = none := BinaryMachine.haltOutput_halts w.prog final1 hho1
    obtain ⟨_, _, hex1, _⟩ := SATTimeSpaceTradeoff.stepPadSpace_implies_executes_le w.prog S (2 ^ D) hpad1
    have heq := executes_halt_det hex0 hhalt0 hex1 hhalt1
    rw [← heq, hho0] at hho1
    exact Option.some.inj hho1

private theorem stepPadSpace_pow2_succ (p : BinaryMachine.Program) (S d : Nat)
    (c₀ c₁ : BinaryMachine.Config) :
    SATTimeSpaceTradeoff.stepPadSpace p S (2 ^ (d + 1)) c₀ = some c₁ ↔
      ∃ mid : BinaryMachine.Config,
        SATTimeSpaceTradeoff.SpaceBounded S mid ∧
        SATTimeSpaceTradeoff.stepPadSpace p S (2 ^ d) c₀ = some mid ∧
        SATTimeSpaceTradeoff.stepPadSpace p S (2 ^ d) mid = some c₁ := by
  have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  rw [h2, SATTimeSpaceTradeoff.stepPadSpace_add]
  constructor
  · intro h
    obtain ⟨mid, hl, hr⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨mid, (SATTimeSpaceTradeoff.stepPadSpace_implies_spaceBounded_endpoints p S (2 ^ d) hl).2, hl, hr⟩
  · rintro ⟨mid, _, hl, hr⟩
    rw [hl, Option.bind_some, hr]

private theorem stepPadSpace_one_iff (p : BinaryMachine.Program) (S : Nat)
    (c₀ c₁ : BinaryMachine.Config) :
    SATTimeSpaceTradeoff.stepPadSpace p S 1 c₀ = some c₁ ↔
      SATTimeSpaceTradeoff.SpaceBounded S c₀ ∧ SATTimeSpaceTradeoff.SpaceBounded S c₁ ∧
        SATTimeSpaceTradeoff.stepPad p c₀ = c₁ := by
  constructor
  · intro h
    if hs0 : SATTimeSpaceTradeoff.SpaceBounded S c₀ then
      simp only [SATTimeSpaceTradeoff.stepPadSpace, hs0, ↓reduceIte] at h
      if hs1 : SATTimeSpaceTradeoff.SpaceBounded S (SATTimeSpaceTradeoff.stepPad p c₀) then
        simp only [hs1, ↓reduceIte, Option.some.injEq] at h
        subst h; exact ⟨hs0, hs1, rfl⟩
      else simp only [hs1, ↓reduceIte, reduceCtorEq] at h
    else simp only [SATTimeSpaceTradeoff.stepPadSpace, hs0, ↓reduceIte, reduceCtorEq] at h
  · rintro ⟨hs0, hs1, hstep⟩
    subst hstep
    simp only [SATTimeSpaceTradeoff.stepPadSpace, hs0, hs1, ↓reduceIte]

/-! ### Section 5b: Polynomial-Time `CorePolyTimeFn` Drivers Compiled to `TieredWordProg [1] 0` -/

private theorem core_repTrue_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length true) := by
  let stepFn : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (true :: out)
  have hstep : CorePolyTimeFn (fun z => stepFn ((fstWord z).headD false)
      (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    have hacc : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
    refine (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_consBit_of (core_snd_of hacc) true))).of_eq fun z => ?_
    unfold stepFn; cases fstWord (fstWord (sndWord z)) <;> rfl
  have hf' := hf
  rcases hf' with ⟨w⟩
  let P : Word → Word → Prop := fun u acc =>
    ∃ rem out, acc = pairWord rem out ∧ 2 * rem.length + out.length ≤ 2 * (f u).length
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const [])) hstep P
    (2 * w.coeff + 4) w.deg
    (fun x => ⟨f x, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hinv⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · have hlen := w.toPolyWitness.len_le u
        have h4 := Nat.mul_le_mul_left 4 (Nat.one_le_pow w.deg (u.length + 1) (Nat.succ_pos _))
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil => exact ⟨[], out, by simp [stepFn, fstWord_pairWord], hinv⟩
        | cons _ rs =>
            exact ⟨rs, true :: out, by simp [stepFn, fstWord_pairWord, sndWord_pairWord],
              by simp only [List.length_cons] at hinv ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word),
      xs.foldl (fun a b => stepFn b a u) (pairWord rem out) =
        pairWord (rem.drop xs.length) (List.replicate (min xs.length rem.length) true ++ out) := by
    intro xs
    induction xs with
    | nil => intro rem out u; simp
    | cons b tl ih =>
        intro rem out u
        cases rem with
        | nil =>
            have hs0 : ∀ c : Bool, stepFn c (pairWord [] out) u = pairWord [] out := fun c => by
              simp [stepFn, fstWord_pairWord]
            simp only [List.foldl_cons, List.length_nil, Nat.min_zero, List.replicate_zero,
              List.nil_append, List.drop_nil]
            rw [hs0 b, ih [] out u]
            simp
        | cons b' rs =>
            simp only [List.foldl_cons, List.length_cons, List.drop_succ_cons]
            have hs : ∀ c, stepFn c (pairWord (b' :: rs) out) u = pairWord rs (true :: out) := by
              intro c; simp [stepFn, fstWord_pairWord, sndWord_pairWord]
            have hmin : min (tl.length + 1) (rs.length + 1) = min tl.length rs.length + 1 := by omega
            have hrep : List.replicate (min tl.length rs.length) true ++ true :: out =
                List.replicate (min (tl.length + 1) (rs.length + 1)) true ++ out := by
              rw [hmin, List.replicate_succ']
              simp [List.append_assoc]
            rw [hs b, ih rs (true :: out) u, hrep]
  exact (core_snd_of hloop).of_eq fun x => by
    have hf' := hfold (f x) (f x) [] x
    simpa [sndWord_pairWord] using congrArg sndWord hf'

private theorem core_repTrue_len (c d : Nat) :
    CorePolyTimeFn (fun x => List.replicate (c * (x.length + 1) ^ d + x.length + 1) true) := by
  have h1 := core_polyBudget c d
  have h2 := core_repTrue_of (core_consBit true)
  exact (core_append h1 h2).of_eq fun x => by
    simp only [List.length_cons, ← List.replicate_add, Nat.add_assoc]

private theorem core_lCfgDrv (pLen c d : Nat) :
    CorePolyTimeFn (fun x => List.replicate (pLen + 2 * (c * (x.length + 1) ^ d + x.length + 1) + 5) true) := by
  have hS := core_repTrue_len c d
  have h1 := core_append (core_const (List.replicate (pLen + 5) true)) (core_append hS hS)
  exact h1.of_eq fun x => by
    simp only [← List.replicate_add]
    congr 1; omega

private theorem core_capDrv (c d : Nat) :
    CorePolyTimeFn (fun x => List.replicate (c * (x.length + 1) ^ d + x.length) true) := by
  have hS := core_repTrue_len c d
  exact (core_tailW_of hS).of_eq fun x => by
    rw [List.replicate_succ, List.tail_cons]

private theorem core_savitchDrv (pLen c d timeC : Nat) :
    CorePolyTimeFn (fun x =>
      let S := c * (x.length + 1) ^ d + x.length + 1
      let L := pLen + 2 * S + 5
      let D := max timeC 1 * S
      (List.replicate D (List.replicate L true ++ [false])).flatten) := by
  let chunk : Word → Word := fun x =>
    List.replicate (pLen + 2 * (c * (x.length + 1) ^ d + x.length + 1) + 5) true ++ [false]
  have hchunk : CorePolyTimeFn chunk := core_append (core_lCfgDrv pLen c d) (core_const [false])
  have hS := core_repTrue_len c d
  let dFn : Word → Word := fun x =>
    List.replicate ((List.replicate (max timeC 1) true).length *
      (List.replicate (c * (x.length + 1) ^ d + x.length + 1) true).length) true
  have hdFn : CorePolyTimeFn dFn := core_unaryLenMul (core_const (List.replicate (max timeC 1) true)) hS
  let stepFn : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (chunk u ++ out)
  have hstep : CorePolyTimeFn (fun z => stepFn ((fstWord z).headD false)
      (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    have hacc : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
    have hu : CorePolyTimeFn (fun z => sndWord (sndWord z)) := core_snd_of core_snd
    refine (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_append (core_comp hchunk hu) (core_snd_of hacc)))).of_eq fun z => ?_
    unfold stepFn; cases fstWord (fstWord (sndWord z)) <;> rfl
  have hdFn' := hdFn
  rcases hchunk with ⟨wc⟩
  rcases hdFn' with ⟨wd⟩
  let k := wd.deg + wc.deg + 1
  let kB := 2 * k
  let cB := 2 * wd.coeff + wc.coeff * wd.coeff + 2
  let P : Word → Word → Prop := fun u acc =>
    ∃ rem out, acc = pairWord rem out ∧
      rem.length ≤ (dFn u).length ∧
      (chunk u).length * rem.length + out.length ≤ (chunk u).length * (dFn u).length
  have hloop := core_loopBits_bounded hdFn (core_pair hdFn (core_const [])) hstep P cB kB
    (fun x => ⟨dFn x, [], rfl, le_rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hrem, hinv⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · rw [pairWord_length]
        have hd_b := wd.toPolyWitness.len_le u
        have hc_b := wc.toPolyWitness.len_le u
        set N := u.length + 1
        have hN : 1 ≤ N := Nat.succ_pos _
        have h1 : (chunk u).length ≤ wc.coeff * N ^ k :=
          le_trans hc_b (Nat.mul_le_mul_left wc.coeff
            (Nat.pow_le_pow_right hN (by dsimp only [k]; omega)))
        have h2 : (dFn u).length ≤ wd.coeff * N ^ k :=
          le_trans hd_b (Nat.mul_le_mul_left wd.coeff
            (Nat.pow_le_pow_right hN (by dsimp only [k]; omega)))
        have h2k : (dFn u).length ≤ wd.coeff * N ^ kB :=
          le_trans h2 (Nat.mul_le_mul_left wd.coeff
            (Nat.pow_le_pow_right hN (by dsimp only [kB, k]; omega)))
        have h3 : (chunk u).length * (dFn u).length ≤ (wc.coeff * wd.coeff) * N ^ kB := by
          have h := Nat.mul_le_mul h1 h2
          calc (chunk u).length * (dFn u).length ≤ (wc.coeff * N ^ k) * (wd.coeff * N ^ k) := h
            _ = (wc.coeff * wd.coeff) * (N ^ k * N ^ k) := by ring
            _ = (wc.coeff * wd.coeff) * N ^ kB := by rw [← Nat.pow_add, ← Nat.two_mul]
        have h1pow : 1 ≤ N ^ kB := Nat.one_le_pow kB N hN
        have hrem_b : 2 * rem.length ≤ (2 * wd.coeff) * N ^ kB := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left 2 (le_trans hrem h2k)
        have hout_b : out.length ≤ (wc.coeff * wd.coeff) * N ^ kB :=
          le_trans (le_trans (Nat.le_add_left _ _) hinv) h3
        dsimp only [cB]
        rw [Nat.add_mul, Nat.add_mul]
        clear * - hrem_b hout_b h1pow; omega
      · cases rem with
        | nil => exact ⟨[], out, by simp [stepFn, fstWord_pairWord], hrem, hinv⟩
        | cons _ rs =>
            exact ⟨rs, chunk u ++ out, by simp [stepFn, fstWord_pairWord, sndWord_pairWord],
              le_trans (Nat.le_succ _) (by simpa using hrem), by
                simp only [List.length_cons, List.length_append, Nat.mul_add, Nat.mul_one] at hinv ⊢
                omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => stepFn b a u) (pairWord rem out) =
        pairWord [] ((List.replicate xs.length (chunk u)).flatten ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u hlen
        cases rem with
        | nil => simp
        | cons _ _ => simp at hlen
    | cons b tl ih =>
        intro rem out u hlen
        cases rem with
        | nil => simp at hlen
        | cons b' rs =>
            have htl : rs.length = tl.length := by simpa using hlen
            have hs : stepFn b (pairWord (b' :: rs) out) u = pairWord rs (chunk u ++ out) := by
              simp [stepFn, fstWord_pairWord, sndWord_pairWord]
            simp only [List.foldl_cons, List.length_cons, List.replicate_succ', List.flatten_append,
              List.flatten_singleton, List.append_assoc]
            rw [hs, ih rs (chunk u ++ out) u htl, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    have hf := hfold (dFn x) (dFn x) [] x rfl
    have hD : (dFn x).length = max timeC 1 * (c * (x.length + 1) ^ d + x.length + 1) := by
      simp [dFn]
    simpa [sndWord_pairWord, chunk, hD] using congrArg sndWord hf

private theorem core_pspaceInitCfg :
    CorePolyTimeFn (fun x : Word => encPSpaceCfg (BinaryMachine.initial x)) := by
  let headSym : Word → Word := fun x =>
    match x with
    | [] => [false, false]
    | false :: _ => [false, true]
    | true :: _ => [true, false]
  have hhead : CorePolyTimeFn headSym := by
    refine (core_ite (core_isNil_of core_id) (core_const [false, false])
      (core_ite core_headBit (core_const [true, false]) (core_const [false, true]))).of_eq fun x => ?_
    cases x with
    | nil => rfl
    | cons b _ => cases b <;> rfl
  let initOutFn : Word → Word := fun x => [false] ++ headSym x ++ [true, true]
  have hinitOut : CorePolyTimeFn initOutFn :=
    core_append (core_append (core_const [false]) hhead) (core_const [true, true])
  let stepFn : Bool → Word → Word → Word := fun b acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (out ++ if b then [true, false] else [false, true])
  have hbitSym : CorePolyTimeFn (fun z => if ((fstWord z).headD false) then [true, false] else [false, true]) :=
    (core_ite core_fst (core_const [true, false]) (core_const [false, true])).of_eq fun z => by
      cases fstWord z with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hstep : CorePolyTimeFn (fun z => stepFn ((fstWord z).headD false)
      (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    have hacc : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
    refine (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_append (core_snd_of hacc) hbitSym))).of_eq fun z => ?_
    unfold stepFn; cases fstWord (fstWord (sndWord z)) <;> rfl
  let P : Word → Word → Prop := fun u acc =>
    ∃ rem out, acc = pairWord rem out ∧ 2 * rem.length + out.length ≤ 2 * u.length + 5
  have hloop := core_loopBits_bounded core_tailW (core_pair core_tailW hinitOut) hstep P 10 1
    (fun x => ⟨x.tail, initOutFn x, rfl, by
      have hh : (headSym x).length = 2 := by cases x with | nil => rfl | cons b _ => cases b <;> rfl
      have hl : x.tail.length ≤ x.length := by cases x <;> simp
      simp only [initOutFn, List.length_append, List.length_cons,
        List.length_nil, hh]
      omega⟩)
    (fun u b acc ⟨rem, out, hacc, hinv⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.pow_one]
        omega
      · cases rem with
        | nil => exact ⟨[], out, by simp [stepFn, fstWord_pairWord], hinv⟩
        | cons _ rs =>
            exact ⟨rs, out ++ (if b then [true, false] else [false, true]),
              by simp [stepFn, fstWord_pairWord, sndWord_pairWord], by
                have hb : (if b then [true, false] else [false, true]).length = 2 := by
                  cases b <;> rfl
                simp only [List.length_cons, List.length_append, hb] at hinv ⊢
                omega⟩)
  have hfold : ∀ (xs out u : Word),
      xs.foldl (fun a b => stepFn b a u) (pairWord xs out) =
        pairWord [] (out ++ (xs.map some).flatMap SATTimeSpaceTradeoff.encSym) := by
    intro xs
    induction xs with
    | nil => intro out u; simp
    | cons b tl ih =>
        intro out u
        have hs : stepFn b (pairWord (b :: tl) out) u =
            pairWord tl (out ++ SATTimeSpaceTradeoff.encSym (some b)) := by
          cases b <;> simp [stepFn, fstWord_pairWord, sndWord_pairWord, SATTimeSpaceTradeoff.encSym]
        simp only [List.foldl_cons, List.map_cons, List.flatMap_cons]
        rw [hs, ih (out ++ SATTimeSpaceTradeoff.encSym (some b)) u, List.append_assoc]
  exact (core_append (core_snd_of hloop) (core_const [true, true])).of_eq fun x => by
    have hf := hfold x.tail (initOutFn x) x
    have hmap : (x.map some).tail = x.tail.map some := by cases x <;> rfl
    have hc : SATTimeSpaceTradeoff.encSym ((x.map some).head?.getD none) = headSym x := by
      cases x with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    rw [congrArg sndWord hf, sndWord_pairWord]
    simp only [initOutFn, encPSpaceCfg, BinaryMachine.initial, pspaceUnary,
      SATTimeSpaceTradeoff.encSymList, hc, hmap, List.replicate_zero, List.flatMap_nil,
      List.nil_append, List.append_assoc]

private noncomputable def tier1OfCorePoly (f : Word → Word) (hf : CorePolyTimeFn f) :
    { e : TieredWordProg [1] 0 // ∀ x : Word, evalTiered e (toTier1Env (fun _ : Fin 1 => x)) = f x } := by
  have hbm : BMPolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mp hf
  have ht := bmPolyTimeFn_to_inTieredWordComputable_one hbm
  exact ⟨Classical.choose ht, fun x => (Classical.choose_spec ht).2 x⟩

/-! ### Section 5c: Uniform Savitch Step & Tape Verification Combinators -/

private theorem evalSubstVec_vnil_eq {m n : Nat} (t1 : Fin m → Word) (t0 : Fin n → Word) :
    evalSubstVec t1 (.vnil n) t0 = Fin.elim0 := by
  conv_lhs => unfold evalSubstVec

private theorem evalSubstVec_vcons_eq {m n k : Nat} (t1 : Fin m → Word)
    (hd : TieredSubstProg m n) (tl : SubstArgVec m n k) (t0 : Fin n → Word) :
    evalSubstVec t1 (.vcons hd tl) t0 =
      Fin.cons (evalSubst t1 hd t0) (evalSubstVec t1 tl t0) := by
  conv_lhs => unfold evalSubstVec

private theorem evalSubstRec_nil_eq {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0) (base : TieredSubstProg m n)
    (sub0f sub0t sub1f sub1t : SubstArgVec m n n) (step0 step1 : TieredSubstProg m (n + 2))
    (t0 : Fin n → Word) :
    evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 [] t0 =
      evalSubst t1 base t0 := by
  conv_lhs => unfold evalSubstRec

private theorem evalSubstRec_false_eq {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0) (base : TieredSubstProg m n)
    (sub0f sub0t sub1f sub1t : SubstArgVec m n n) (step0 step1 : TieredSubstProg m (n + 2))
    (ws : Word) (t0 : Fin n → Word) :
    evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 (false :: ws) t0 =
      evalSubst t1 step0
        (cons2Env
          (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
            (evalSubstVec t1 sub0f t0))
          (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
            (evalSubstVec t1 sub1f t0))
          t0) := by
  conv_lhs => unfold evalSubstRec

private theorem evalSubstRec_true_eq {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0) (base : TieredSubstProg m n)
    (sub0f sub0t sub1f sub1t : SubstArgVec m n n) (step0 step1 : TieredSubstProg m (n + 2))
    (ws : Word) (t0 : Fin n → Word) :
    evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 (true :: ws) t0 =
      evalSubst t1 step1
        (cons2Env
          (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
            (evalSubstVec t1 sub0t t0))
          (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0 step1 ws
            (evalSubstVec t1 sub1t t0))
          t0) := by
  conv_lhs => unfold evalSubstRec

private def substConstFalse {m n : Nat} : TieredSubstProg m n := .cons0 (.nil n)

private def substConstTrue {m n : Nat} : TieredSubstProg m n := .cons1 (.nil n)

private def substConstWord {m n : Nat} : Word → TieredSubstProg m n
  | [] => .nil n
  | false :: ws => .cons0 (substConstWord ws)
  | true :: ws => .cons1 (substConstWord ws)

private theorem evalSubst_constWord {m n : Nat} (t1 : Fin m → Word) (w : Word) (t0 : Fin n → Word) :
    evalSubst t1 (substConstWord w) t0 = w := by
  induction w with
  | nil => exact evalSubst_nil_eq t1 t0
  | cons b ws ih =>
      cases b with
      | false => rw [substConstWord, evalSubst_cons0_eq, ih]
      | true => rw [substConstWord, evalSubst_cons1_eq, ih]

private def substBoolNot {m n : Nat} (a : TieredSubstProg m n) : TieredSubstProg m n :=
  .cases a substConstTrue substConstTrue substConstFalse

private def substBoolAnd {m n : Nat} (a b : TieredSubstProg m n) : TieredSubstProg m n :=
  .cases a substConstFalse substConstFalse (.cases b substConstFalse substConstFalse substConstTrue)

private def substBoolOr {m n : Nat} (a b : TieredSubstProg m n) : TieredSubstProg m n :=
  .cases a (.cases b substConstFalse substConstFalse substConstTrue)
    (.cases b substConstFalse substConstFalse substConstTrue) substConstTrue

private def substIte {m n : Nat} (c t f : TieredSubstProg m n) : TieredSubstProg m n :=
  .cases c f f t

@[simp] private theorem evalSubst_constFalse {m n : Nat} (t1 : Fin m → Word) (t0 : Fin n → Word) :
    evalSubst t1 (substConstFalse (m := m) (n := n)) t0 = [false] := by
  rw [substConstFalse, evalSubst_cons0_eq, evalSubst_nil_eq]

@[simp] private theorem evalSubst_constTrue {m n : Nat} (t1 : Fin m → Word) (t0 : Fin n → Word) :
    evalSubst t1 (substConstTrue (m := m) (n := n)) t0 = [true] := by
  rw [substConstTrue, evalSubst_cons1_eq, evalSubst_nil_eq]

@[simp] private theorem evalSubst_boolNot {m n : Nat} (t1 : Fin m → Word)
    (a : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (substBoolNot a) t0 = [!boolOfWord (evalSubst t1 a t0)] := by
  rw [substBoolNot, evalSubst_cases_eq]
  cases evalSubst t1 a t0 with
  | nil => simp [boolOfWord]
  | cons b _ => cases b <;> simp [boolOfWord]

@[simp] private theorem evalSubst_boolAnd {m n : Nat} (t1 : Fin m → Word)
    (a b : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (substBoolAnd a b) t0 =
      [boolOfWord (evalSubst t1 a t0) && boolOfWord (evalSubst t1 b t0)] := by
  rw [substBoolAnd, evalSubst_cases_eq]
  cases evalSubst t1 a t0 with
  | nil => simp [boolOfWord]
  | cons ba _ =>
      cases ba with
      | false => simp [boolOfWord]
      | true =>
          rw [evalSubst_cases_eq]
          cases evalSubst t1 b t0 with
          | nil => simp [boolOfWord]
          | cons bb _ => cases bb <;> simp [boolOfWord]

@[simp] private theorem evalSubst_boolOr {m n : Nat} (t1 : Fin m → Word)
    (a b : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (substBoolOr a b) t0 =
      [boolOfWord (evalSubst t1 a t0) || boolOfWord (evalSubst t1 b t0)] := by
  rw [substBoolOr, evalSubst_cases_eq]
  cases evalSubst t1 a t0 with
  | nil =>
      rw [evalSubst_cases_eq]
      cases evalSubst t1 b t0 with
      | nil => simp [boolOfWord]
      | cons bb _ => cases bb <;> simp [boolOfWord]
  | cons ba _ =>
      cases ba with
      | false =>
          rw [evalSubst_cases_eq]
          cases evalSubst t1 b t0 with
          | nil => simp [boolOfWord]
          | cons bb _ => cases bb <;> simp [boolOfWord]
      | true => simp [boolOfWord]

@[simp] private theorem evalSubst_ite {m n : Nat} (t1 : Fin m → Word)
    (c t f : TieredSubstProg m n) (t0 : Fin n → Word) :
    evalSubst t1 (substIte c t f) t0 =
      if boolOfWord (evalSubst t1 c t0) then evalSubst t1 t t0 else evalSubst t1 f t0 := by
  rw [substIte, evalSubst_cases_eq]
  cases evalSubst t1 c t0 with
  | nil => simp [boolOfWord]
  | cons b _ => cases b <;> simp [boolOfWord]

private def substArgVecAux {m n : Nat} :
    ∀ (k : Nat), (Fin k → TieredSubstProg m n) → SubstArgVec m n k
  | 0, _ => .vnil n
  | k + 1, f => .vcons (f 0) (substArgVecAux k fun i => f i.succ)

private theorem evalSubstVec_aux {m n : Nat} :
    ∀ (k : Nat) (f : Fin k → TieredSubstProg m n) (t1 : Fin m → Word) (t0 : Fin n → Word)
      (i : Fin k), evalSubstVec t1 (substArgVecAux k f) t0 i = evalSubst t1 (f i) t0
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, f, t1, t0, i => by
      rw [substArgVecAux, evalSubstVec_vcons_eq]
      refine Fin.cases rfl (fun j => evalSubstVec_aux k (fun r => f r.succ) t1 t0 j) i

private def iterSubst {m n : Nat} (drv : TieredWordProg (List.replicate m 1) 0)
    (base : TieredSubstProg m n) (stepArgs : SubstArgVec m n n) : TieredSubstProg m n :=
  .substRec drv base stepArgs stepArgs (substArgVecAux n .param) (substArgVecAux n .param)
    (.param ⟨0, Nat.zero_lt_succ _⟩) (.param ⟨0, Nat.zero_lt_succ _⟩)

private theorem evalSubst_iterSubst {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0)
    (base : TieredSubstProg m n) (stepArgs : SubstArgVec m n n) (t0 : Fin n → Word) :
    evalSubst t1 (iterSubst drv base stepArgs) t0 =
      evalSubst t1 base (Nat.iterate (evalSubstVec t1 stepArgs) (evalTiered drv (toTier1Env t1)).length t0) := by
  rw [iterSubst, evalSubst_substRec_eq]
  generalize evalTiered drv (toTier1Env t1) = w
  induction w generalizing t0 with
  | nil =>
      rw [evalSubstRec_nil_eq, List.length_nil, Function.iterate_zero_apply]
  | cons b ws ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      cases b with
      | false =>
          rw [evalSubstRec_false_eq, evalSubst_param_eq]
          exact ih (evalSubstVec t1 stepArgs t0)
      | true =>
          rw [evalSubstRec_true_eq, evalSubst_param_eq]
          exact ih (evalSubstVec t1 stepArgs t0)

private def isDelim2Bits {m n : Nat} (e : TieredSubstProg m n) : TieredSubstProg m n :=
  .cases e substConstFalse substConstFalse
    (.cases (.tail e) substConstFalse substConstFalse substConstTrue)

private def headBoolEq {m n : Nat} (a b : TieredSubstProg m n) : TieredSubstProg m n :=
  .cases a substConstFalse
    (.cases b substConstFalse substConstTrue substConstFalse)
    (.cases b substConstFalse substConstFalse substConstTrue)

private def bothSameValidExpr {m n : Nat} (a b : TieredSubstProg m n) : TieredSubstProg m n :=
  substBoolAnd (headBoolEq a b)
    (substBoolAnd (headBoolEq (.tail a) (.tail b)) (substBoolNot (isDelim2Bits a)))

private def isDelimBool : Word → Bool
  | true :: true :: _ => true
  | _ => false

private def bothDelimBool (u v : Word) : Bool :=
  isDelimBool u && isDelimBool v

private def bothValidBool : Word → Word → Bool
  | x0 :: x1 :: _, y0 :: y1 :: _ => (x0 == y0) && (x1 == y1) && !(x0 && x1)
  | _, _ => false

private theorem boolOfWord_isDelim2Bits {m n : Nat} (t1 : Fin m → Word)
    (e : TieredSubstProg m n) (t0 : Fin n → Word) :
    boolOfWord (evalSubst t1 (isDelim2Bits e) t0) = isDelimBool (evalSubst t1 e t0) := by
  rw [isDelim2Bits, evalSubst_cases_eq]
  cases he : evalSubst t1 e t0 with
  | nil => simp [boolOfWord, isDelimBool]
  | cons b0 tl0 =>
      cases b0 with
      | false => simp [boolOfWord, isDelimBool]
      | true =>
          rw [evalSubst_cases_eq, evalSubst_tail_eq, he, List.tail_cons]
          cases tl0 with
          | nil => simp [boolOfWord, isDelimBool]
          | cons b1 _ => cases b1 <;> simp [boolOfWord, isDelimBool]

@[simp] private theorem boolOfWord_singleton (b : Bool) : boolOfWord [b] = b := rfl

private def headBoolEqBool : Word → Word → Bool
  | x :: _, y :: _ => x == y
  | _, _ => false

private theorem boolOfWord_headBoolEq {m n : Nat} (t1 : Fin m → Word)
    (a b : TieredSubstProg m n) (t0 : Fin n → Word) :
    boolOfWord (evalSubst t1 (headBoolEq a b) t0) =
      headBoolEqBool (evalSubst t1 a t0) (evalSubst t1 b t0) := by
  rw [headBoolEq, evalSubst_cases_eq]
  cases ha : evalSubst t1 a t0 with
  | nil => simp [boolOfWord, headBoolEqBool]
  | cons x _ =>
      cases x <;> dsimp only <;> rw [evalSubst_cases_eq] <;>
        cases hb : evalSubst t1 b t0 with
        | nil => simp [boolOfWord, headBoolEqBool]
        | cons y _ => cases y <;> simp [boolOfWord, headBoolEqBool]

private theorem boolOfWord_bothSameValidExpr {m n : Nat} (t1 : Fin m → Word)
    (a b : TieredSubstProg m n) (t0 : Fin n → Word) :
    boolOfWord (evalSubst t1 (bothSameValidExpr a b) t0) =
      bothValidBool (evalSubst t1 a t0) (evalSubst t1 b t0) := by
  rw [bothSameValidExpr, evalSubst_boolAnd, boolOfWord_singleton,
    boolOfWord_headBoolEq, evalSubst_boolAnd, boolOfWord_singleton,
    boolOfWord_headBoolEq, evalSubst_boolNot, boolOfWord_singleton,
    boolOfWord_isDelim2Bits, evalSubst_tail_eq, evalSubst_tail_eq]
  rcases evalSubst t1 a t0 with _ | ⟨x0, _ | ⟨x1, _⟩⟩ <;>
    rcases evalSubst t1 b t0 with _ | ⟨y0, _ | ⟨y1, _⟩⟩ <;>
    (try cases x0) <;> (try cases x1) <;> (try cases y0) <;> (try cases y1) <;>
    rfl

private def envOf6 (u v cap : Word) (ok done : Bool) (ctx : Word) : Fin 6 → Word :=
  Fin.cons u (Fin.cons v (Fin.cons cap (Fin.cons [ok] (Fin.cons [done] (Fin.cons ctx Fin.elim0)))))

private def stepValidBool (u v cap : Word) : Bool :=
  bothValidBool u v && boolOfWord cap

private def advanceBool (u v cap : Word) : Bool :=
  bothDelimBool u v || stepValidBool u v cap

private def symStepTuple (u v cap : Word) (ok done : Bool) :
    Word × Word × Word × Bool × Bool :=
  if done then (u, v, cap, ok, true)
  else if bothDelimBool u v then (u.tail.tail, v.tail.tail, cap, ok, true)
  else if stepValidBool u v cap then (u.tail.tail, v.tail.tail, cap.tail, ok, false)
  else (u, v, cap, false, true)

private def symBothDelimProg : TieredSubstProg 1 6 :=
  substBoolAnd (isDelim2Bits (.param 0)) (isDelim2Bits (.param 1))

private def symStepValidProg : TieredSubstProg 1 6 :=
  substBoolAnd (bothSameValidExpr (.param 0) (.param 1)) (.param 2)

private def symAdvanceProg : TieredSubstProg 1 6 :=
  substBoolOr symBothDelimProg symStepValidProg

private def symStepArgs : SubstArgVec 1 6 6 :=
  let u := TieredSubstProg.param (m := 1) (n := 6) 0
  let v := TieredSubstProg.param (m := 1) (n := 6) 1
  let cap := TieredSubstProg.param (m := 1) (n := 6) 2
  let ok := TieredSubstProg.param (m := 1) (n := 6) 3
  let done := TieredSubstProg.param (m := 1) (n := 6) 4
  let ctx := TieredSubstProg.param (m := 1) (n := 6) 5
  .vcons (substIte done u (substIte symAdvanceProg (.tail (.tail u)) u))
    (.vcons (substIte done v (substIte symAdvanceProg (.tail (.tail v)) v))
      (.vcons (substIte done cap (substIte symStepValidProg (.tail cap) cap))
        (.vcons (substIte done ok (substIte symAdvanceProg ok substConstFalse))
          (.vcons (substIte done done (substIte symStepValidProg substConstFalse substConstTrue))
            (.vcons ctx (.vnil 6))))))

private theorem boolOfWord_symBothDelimProg (t1 : Fin 1 → Word) (u v cap ctx : Word)
    (ok done : Bool) :
    boolOfWord (evalSubst t1 symBothDelimProg (envOf6 u v cap ok done ctx)) = bothDelimBool u v := by
  rw [symBothDelimProg, evalSubst_boolAnd, boolOfWord_singleton, boolOfWord_isDelim2Bits,
    boolOfWord_isDelim2Bits, evalSubst_param_eq, evalSubst_param_eq]
  rfl

private theorem boolOfWord_symStepValidProg (t1 : Fin 1 → Word) (u v cap ctx : Word)
    (ok done : Bool) :
    boolOfWord (evalSubst t1 symStepValidProg (envOf6 u v cap ok done ctx)) = stepValidBool u v cap := by
  rw [symStepValidProg, evalSubst_boolAnd, boolOfWord_singleton, boolOfWord_bothSameValidExpr,
    evalSubst_param_eq, evalSubst_param_eq, evalSubst_param_eq]
  rfl

private theorem boolOfWord_symAdvanceProg (t1 : Fin 1 → Word) (u v cap ctx : Word)
    (ok done : Bool) :
    boolOfWord (evalSubst t1 symAdvanceProg (envOf6 u v cap ok done ctx)) = advanceBool u v cap := by
  rw [symAdvanceProg, evalSubst_boolOr, boolOfWord_singleton,
    boolOfWord_symBothDelimProg, boolOfWord_symStepValidProg]
  rfl

private theorem evalSubstVec_symStepArgs (t1 : Fin 1 → Word) (u v cap ctx : Word)
    (ok done : Bool) :
    evalSubstVec t1 symStepArgs (envOf6 u v cap ok done ctx) =
      let st := symStepTuple u v cap ok done
      envOf6 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ctx := by
  have h2 := boolOfWord_symStepValidProg t1 u v cap ctx ok done
  have h3 := boolOfWord_symAdvanceProg t1 u v cap ctx ok done
  have he0 : envOf6 u v cap ok done ctx 0 = u := rfl
  have he1 : envOf6 u v cap ok done ctx 1 = v := rfl
  have he2 : envOf6 u v cap ok done ctx 2 = cap := rfl
  have he3 : envOf6 u v cap ok done ctx 3 = [ok] := rfl
  have he4 : envOf6 u v cap ok done ctx 4 = [done] := rfl
  have he5 : envOf6 u v cap ok done ctx 5 = ctx := rfl
  have b0 : evalSubst t1 (substIte (.param 4) (.param 0)
      (substIte symAdvanceProg (.tail (.tail (.param 0))) (.param 0)))
      (envOf6 u v cap ok done ctx) = (symStepTuple u v cap ok done).1 := by
    rw [evalSubst_ite, evalSubst_param_eq, he4, boolOfWord_singleton]
    cases done with
    | true => rw [evalSubst_param_eq, he0]; rfl
    | false =>
        rw [evalSubst_ite, h3, evalSubst_tail_eq, evalSubst_tail_eq, evalSubst_param_eq, he0]
        cases hd : bothDelimBool u v <;> cases hs : stepValidBool u v cap <;>
          simp [symStepTuple, advanceBool, hd, hs]
  have b1 : evalSubst t1 (substIte (.param 4) (.param 1)
      (substIte symAdvanceProg (.tail (.tail (.param 1))) (.param 1)))
      (envOf6 u v cap ok done ctx) = (symStepTuple u v cap ok done).2.1 := by
    rw [evalSubst_ite, evalSubst_param_eq, he4, boolOfWord_singleton]
    cases done with
    | true => rw [evalSubst_param_eq, he1]; rfl
    | false =>
        rw [evalSubst_ite, h3, evalSubst_tail_eq, evalSubst_tail_eq, evalSubst_param_eq, he1]
        cases hd : bothDelimBool u v <;> cases hs : stepValidBool u v cap <;>
          simp [symStepTuple, advanceBool, hd, hs]
  have hbd_hs : bothDelimBool u v = true → stepValidBool u v cap = false := fun h => by
    rcases u with _ | ⟨⟨_ | _⟩, _ | ⟨⟨_ | _⟩, _⟩⟩ <;>
      rcases v with _ | ⟨⟨_ | _⟩, _ | ⟨⟨_ | _⟩, _⟩⟩ <;>
      simp_all [bothDelimBool, isDelimBool, stepValidBool, bothValidBool]
  have b2 : evalSubst t1 (substIte (.param 4) (.param 2)
      (substIte symStepValidProg (.tail (.param 2)) (.param 2)))
      (envOf6 u v cap ok done ctx) = (symStepTuple u v cap ok done).2.2.1 := by
    rw [evalSubst_ite, evalSubst_param_eq, he4, boolOfWord_singleton]
    cases done with
    | true => rw [evalSubst_param_eq, he2]; rfl
    | false =>
        rw [evalSubst_ite, h2, evalSubst_tail_eq, evalSubst_param_eq, he2]
        cases hd : bothDelimBool u v <;> cases hs : stepValidBool u v cap
        all_goals try (have hh := hbd_hs hd; rw [hs] at hh; cases hh)
        all_goals simp [symStepTuple, hd, hs]
  have b3 : evalSubst t1 (substIte (.param 4) (.param 3)
      (substIte symAdvanceProg (.param 3) substConstFalse))
      (envOf6 u v cap ok done ctx) = [(symStepTuple u v cap ok done).2.2.2.1] := by
    rw [evalSubst_ite, evalSubst_param_eq, he4, boolOfWord_singleton]
    cases done with
    | true => rw [evalSubst_param_eq, he3]; rfl
    | false =>
        rw [evalSubst_ite, h3, evalSubst_param_eq, evalSubst_constFalse, he3]
        cases hd : bothDelimBool u v <;> cases hs : stepValidBool u v cap <;>
          simp [symStepTuple, advanceBool, hd, hs]
  have b4 : evalSubst t1 (substIte (.param 4) (.param 4)
      (substIte symStepValidProg substConstFalse substConstTrue))
      (envOf6 u v cap ok done ctx) = [(symStepTuple u v cap ok done).2.2.2.2] := by
    rw [evalSubst_ite, evalSubst_param_eq, he4, boolOfWord_singleton]
    cases done with
    | true => rfl
    | false =>
        rw [evalSubst_ite, h2, evalSubst_constFalse, evalSubst_constTrue]
        cases hd : bothDelimBool u v <;> cases hs : stepValidBool u v cap
        all_goals try (have hh := hbd_hs hd; rw [hs] at hh; cases hh)
        all_goals simp [symStepTuple, hd, hs]
  have b5 : evalSubst t1 (.param (m := 1) (n := 6) 5) (envOf6 u v cap ok done ctx) = ctx := by
    rw [evalSubst_param_eq, he5]
  dsimp only [symStepArgs]
  simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq]
  change Fin.cons _ (Fin.cons _ (Fin.cons _ (Fin.cons _ (Fin.cons _ (Fin.cons _ Fin.elim0))))) =
    envOf6 (symStepTuple u v cap ok done).1 (symStepTuple u v cap ok done).2.1
      (symStepTuple u v cap ok done).2.2.1 (symStepTuple u v cap ok done).2.2.2.1
      (symStepTuple u v cap ok done).2.2.2.2 ctx
  rw [b0, b1, b2, b3, b4, b5]
  rfl

private theorem encSymList_nil_append (r : Word) :
    SATTimeSpaceTradeoff.encSymList [] ++ r = true :: true :: r := rfl

private theorem encSymList_cons_append (s : BinaryMachine.Symbol) (tl : List BinaryMachine.Symbol)
    (r : Word) :
    SATTimeSpaceTradeoff.encSymList (s :: tl) ++ r =
      SATTimeSpaceTradeoff.encSym s ++ (SATTimeSpaceTradeoff.encSymList tl ++ r) := by
  simp [SATTimeSpaceTradeoff.encSymList, List.flatMap_cons, List.append_assoc]

private theorem encSym_first2 (s : BinaryMachine.Symbol) (r : Word) :
    ∃ a b, !(a && b) = true ∧ SATTimeSpaceTradeoff.encSym s ++ r = a :: b :: r := by
  rcases s with _ | ⟨_ | _⟩ <;> simp [SATTimeSpaceTradeoff.encSym]

private theorem decSym_eq_some_imp {w rest : Word} {s : BinaryMachine.Symbol}
    (h : SATTimeSpaceTradeoff.decSym w = some (s, rest)) :
    w = SATTimeSpaceTradeoff.encSym s ++ rest := by
  rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [SATTimeSpaceTradeoff.decSym] at h
  cases a <;> cases b <;> simp at h
  all_goals (rcases h with ⟨rfl, rfl⟩; rfl)

private theorem encSymList_eq_true_true_imp_nil {xs : List BinaryMachine.Symbol} {ru u' : Word}
    (h : true :: true :: u' = SATTimeSpaceTradeoff.encSymList xs ++ ru) : xs = [] ∧ u' = ru := by
  cases xs with
  | nil =>
      rw [encSymList_nil_append] at h
      exact ⟨rfl, by injection h with _ h2; injection h2⟩
  | cons s tl =>
      rw [encSymList_cons_append] at h
      obtain ⟨a, b, hab, hs⟩ := encSym_first2 s _
      rw [hs] at h
      injection h with ha hb; injection hb with hb'
      simp [← ha, ← hb'] at hab

private theorem bothDelimBool_encSymList_nil (ru rv : Word) :
    bothDelimBool (SATTimeSpaceTradeoff.encSymList [] ++ ru)
      (SATTimeSpaceTradeoff.encSymList [] ++ rv) = true := rfl

private theorem bothDelimBool_encSymList_cons (s : BinaryMachine.Symbol)
    (tl : List BinaryMachine.Symbol) (ru v : Word) :
    bothDelimBool (SATTimeSpaceTradeoff.encSymList (s :: tl) ++ ru) v = false := by
  rw [encSymList_cons_append]
  obtain ⟨a, b, hab, hs⟩ := encSym_first2 s _
  rw [hs]
  cases a <;> cases b <;> simp [bothDelimBool, isDelimBool] at hab ⊢

private theorem bothValidBool_encSymList_cons (s : BinaryMachine.Symbol)
    (tl₁ tl₂ : List BinaryMachine.Symbol) (ru rv : Word) :
    bothValidBool (SATTimeSpaceTradeoff.encSymList (s :: tl₁) ++ ru)
      (SATTimeSpaceTradeoff.encSymList (s :: tl₂) ++ rv) = true := by
  rcases s with _ | ⟨_ | _⟩ <;>
    simp [SATTimeSpaceTradeoff.encSymList, SATTimeSpaceTradeoff.encSym, List.flatMap_cons,
      List.append_assoc, bothValidBool]

private theorem encSym_head2_eq_imp {s₀ s : BinaryMachine.Symbol} {a b : Bool} {tl : List BinaryMachine.Symbol}
    {u' ru : Word} (hs0 : [a, b] = SATTimeSpaceTradeoff.encSym s₀)
    (hu : a :: b :: u' = SATTimeSpaceTradeoff.encSymList (s :: tl) ++ ru) :
    s = s₀ ∧ u' = SATTimeSpaceTradeoff.encSymList tl ++ ru := by
  rw [encSymList_cons_append] at hu
  rcases s₀ with _ | ⟨_ | _⟩ <;> rcases s with _ | ⟨_ | _⟩ <;>
    simp [SATTimeSpaceTradeoff.encSym] at hs0 hu
  all_goals
    try (rcases hs0 with ⟨rfl, rfl⟩; exact ⟨rfl, hu.2.2⟩)
    try (exfalso; simp_all)

private theorem stepValidBool_replicate_eq_true {u v : Word} {K : Nat}
    (h : stepValidBool u v (List.replicate K true) = true) :
    ∃ a b u' v' K', !(a && b) = true ∧ K = K' + 1 ∧ u = a :: b :: u' ∧ v = a :: b :: v' := by
  cases u with
  | nil => simp [stepValidBool, bothValidBool] at h
  | cons a u1 => cases u1 with
    | nil => simp [stepValidBool, bothValidBool] at h
    | cons b u' => cases v with
      | nil => simp [stepValidBool, bothValidBool] at h
      | cons c v1 => cases v1 with
        | nil => simp [stepValidBool, bothValidBool] at h
        | cons d v' => cases K with
          | zero => simp [stepValidBool, bothValidBool, boolOfWord] at h
          | succ K' =>
              have h1 : a = c ∧ b = d ∧ !(a && b) = true := by
                cases a <;> cases b <;> cases c <;> cases d <;>
                  simp [stepValidBool, bothValidBool, List.replicate_succ] at h ⊢
              exact ⟨a, b, u', v', K', h1.2.2, rfl, rfl, by rw [h1.1, h1.2.1]⟩

private theorem symStepTuple_done (st : Word × Word × Word × Bool × Bool)
    (hst : st.2.2.2.2 = true) :
    symStepTuple st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 = st := by
  rcases st with ⟨a, b, c, d, e⟩
  dsimp only at hst
  subst hst
  rfl

private theorem bothDelimBool_eq_true {u v : Word} (h : bothDelimBool u v = true) :
    ∃ u' v', u = true :: true :: u' ∧ v = true :: true :: v' := by
  cases u with
  | nil => simp [bothDelimBool, isDelimBool] at h
  | cons u0 u1 => cases u1 with
    | nil => simp [bothDelimBool, isDelimBool] at h
    | cons u1 u' => cases v with
      | nil => simp [bothDelimBool, isDelimBool] at h
      | cons v0 v1 => cases v1 with
        | nil => simp [bothDelimBool, isDelimBool] at h
        | cons v1 v' =>
            cases u0 <;> cases u1 <;> cases v0 <;> cases v1 <;>
              simp [bothDelimBool, isDelimBool] at h
            exact ⟨u', v', rfl, rfl⟩

private theorem iter_symStepTuple_spec :
    ∀ (n K : Nat) (u v : Word), K < n →
      let res := Nat.iterate
        (fun st : Word × Word × Word × Bool × Bool => symStepTuple st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2)
        n (u, v, List.replicate K true, true, false)
      (res.2.2.2.1 = true ∧ res.2.2.2.2 = true ↔
        ∃ xs ru rv, xs.length ≤ K ∧
          u = SATTimeSpaceTradeoff.encSymList xs ++ ru ∧
          v = SATTimeSpaceTradeoff.encSymList xs ++ rv) ∧
      (∀ xs ru rv, xs.length ≤ K →
        u = SATTimeSpaceTradeoff.encSymList xs ++ ru →
        v = SATTimeSpaceTradeoff.encSymList xs ++ rv →
        res = (ru, rv, List.replicate (K - xs.length) true, true, true)) := by
  intro n
  induction n with
  | zero => intro K _ _ hK; exact False.elim (Nat.not_lt_zero _ hK)
  | succ n ih =>
      intro K u v hK
      have hdone_stay : ∀ (m : Nat) (st : Word × Word × Word × Bool × Bool), st.2.2.2.2 = true →
          Nat.iterate (fun s => symStepTuple s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) m st = st := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
            intro st hst
            rw [Function.iterate_succ_apply, symStepTuple_done st hst]
            exact ihm st hst
      by_cases hbd : bothDelimBool u v = true
      · rcases bothDelimBool_eq_true hbd with ⟨u', v', rfl, rfl⟩
        have hs1 : symStepTuple (true :: true :: u') (true :: true :: v')
            (List.replicate K true) true false = (u', v', List.replicate K true, true, true) := rfl
        rw [Function.iterate_succ_apply, hs1, hdone_stay n (u', v', List.replicate K true, true, true) rfl]
        refine ⟨⟨fun _ => ⟨[], u', v', Nat.zero_le _, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
        intro xs ru rv _ hu hv
        have hx1 := encSymList_eq_true_true_imp_nil hu
        have hx2 := encSymList_eq_true_true_imp_nil hv
        simp [hx1.1, hx1.2, hx2.2]
      · have hbd_f : bothDelimBool u v = false := Bool.eq_false_iff.mpr hbd
        by_cases hsv : stepValidBool u v (List.replicate K true) = true
        · rcases stepValidBool_replicate_eq_true hsv with ⟨a, b, u', v', K', hab, rfl, rfl, rfl⟩
          have hs_pair : ∃ s0 : BinaryMachine.Symbol, [a, b] = SATTimeSpaceTradeoff.encSym s0 := by
            cases a <;> cases b
            · exact ⟨none, rfl⟩
            · exact ⟨some false, rfl⟩
            · exact ⟨some true, rfl⟩
            · simp at hab
          obtain ⟨s0, hs0⟩ := hs_pair
          have hs_app : ∀ r, SATTimeSpaceTradeoff.encSym s0 ++ r = a :: b :: r := fun r => by
            rw [← hs0]; rfl
          have hs1 : symStepTuple (a :: b :: u') (a :: b :: v')
              (List.replicate (K' + 1) true) true false =
              (u', v', List.replicate K' true, true, false) := by
            simp [symStepTuple, hbd_f, hsv]
          simp only [Function.iterate_succ_apply, hs1]
          have hrec := ih K' u' v' (by omega)
          refine ⟨⟨fun hok => ?_, ?_⟩, fun xs ru rv hlen hu hv => ?_⟩
          · obtain ⟨xs', ru, rv, hlen', hu', hv'⟩ := hrec.1.mp hok
            refine ⟨s0 :: xs', ru, rv, by simp; omega, ?_, ?_⟩
            · rw [encSymList_cons_append, hs_app, hu']
            · rw [encSymList_cons_append, hs_app, hv']
          · rintro ⟨xs, ru, rv, hlen, hu, hv⟩
            cases xs with
            | nil =>
                rw [encSymList_nil_append] at hu
                injection hu with ha hb; injection hb with hb'
                simp [ha, hb'] at hab
            | cons s tl =>
                have h1 := encSym_head2_eq_imp hs0 hu
                have h2 := encSym_head2_eq_imp hs0 hv
                exact hrec.1.mpr ⟨tl, ru, rv, by simp at hlen; omega, h1.2, h2.2⟩
          · cases xs with
            | nil =>
                rw [encSymList_nil_append] at hu
                injection hu with ha hb; injection hb with hb'
                simp [ha, hb'] at hab
            | cons s tl =>
                have h1 := encSym_head2_eq_imp hs0 hu
                have h2 := encSym_head2_eq_imp hs0 hv
                rw [List.length_cons, Nat.add_sub_add_right]
                exact hrec.2 tl ru rv (by simp at hlen; omega) h1.2 h2.2
        · have hsv_f : stepValidBool u v (List.replicate K true) = false := Bool.eq_false_iff.mpr hsv
          have hs1 : symStepTuple u v (List.replicate K true) true false =
              (u, v, List.replicate K true, false, true) := by
            simp [symStepTuple, hbd_f, hsv_f]
          rw [Function.iterate_succ_apply, hs1,
            hdone_stay n (u, v, List.replicate K true, false, true) rfl]
          have hno : ¬ ∃ xs ru rv, xs.length ≤ K ∧
              u = SATTimeSpaceTradeoff.encSymList xs ++ ru ∧
              v = SATTimeSpaceTradeoff.encSymList xs ++ rv := by
            rintro ⟨xs, ru, rv, hlen, hu, hv⟩
            subst hu; subst hv
            cases xs with
            | nil =>
                rw [bothDelimBool_encSymList_nil] at hbd_f
                cases hbd_f
            | cons s tl =>
                have hKpos : 0 < K := Nat.lt_of_lt_of_le (by simp) hlen
                obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hKpos)
                have hbv := bothValidBool_encSymList_cons s tl tl ru rv
                have hcap : boolOfWord (List.replicate (K' + 1) true) = true := rfl
                have hsv_t : stepValidBool (SATTimeSpaceTradeoff.encSymList (s :: tl) ++ ru)
                    (SATTimeSpaceTradeoff.encSymList (s :: tl) ++ rv)
                    (List.replicate (K' + 1) true) = true := by
                  simp [stepValidBool, hbv, hcap]
                rw [hsv_t] at hsv_f
                cases hsv_f
          exact ⟨⟨fun h => Bool.noConfusion h.1, fun hex => False.elim (hno hex)⟩,
            fun xs ru rv hlen hu hv => False.elim (hno ⟨xs, ru, rv, hlen, hu, hv⟩)⟩

private def eqSymListThen (repSDrv : TieredWordProg [1] 0)
    (next : TieredSubstProg 1 6) : TieredSubstProg 1 6 :=
  iterSubst repSDrv next symStepArgs

private theorem evalSubst_eqSymListThen (t1 : Fin 1 → Word) (repSDrv : TieredWordProg [1] 0)
    (next : TieredSubstProg 1 6) {S K : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hKS : K < S) (u v ctx : Word) :
    (∀ xs ru rv, xs.length ≤ K →
      u = SATTimeSpaceTradeoff.encSymList xs ++ ru →
      v = SATTimeSpaceTradeoff.encSymList xs ++ rv →
      evalSubst t1 (eqSymListThen repSDrv next) (envOf6 u v (List.replicate K true) true false ctx) =
        evalSubst t1 next (envOf6 ru rv (List.replicate (K - xs.length) true) true true ctx)) ∧
    ((¬ ∃ xs ru rv, xs.length ≤ K ∧
        u = SATTimeSpaceTradeoff.encSymList xs ++ ru ∧
        v = SATTimeSpaceTradeoff.encSymList xs ++ rv) →
      ∃ ru rv rcap ok done, (ok = false ∨ done = false) ∧
        evalSubst t1 (eqSymListThen repSDrv next) (envOf6 u v (List.replicate K true) true false ctx) =
          evalSubst t1 next (envOf6 ru rv rcap ok done ctx)) := by
  have hlenS : (evalTiered repSDrv (toTier1Env t1)).length = S := by rw [hS, List.length_replicate]
  have hit : ∀ m (a b c : Word) (ok done : Bool),
      Nat.iterate (evalSubstVec t1 symStepArgs) m (envOf6 a b c ok done ctx) =
        let st := Nat.iterate
          (fun s : Word × Word × Word × Bool × Bool => symStepTuple s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
          m (a, b, c, ok, done)
        envOf6 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ctx := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _; rfl
    | succ m ihm =>
        intro a b c ok done
        rw [Function.iterate_succ_apply, evalSubstVec_symStepArgs, ihm]
        rfl
  rw [eqSymListThen, evalSubst_iterSubst, hlenS, hit]
  have hspec := iter_symStepTuple_spec S K u v hKS
  constructor
  · intro xs ru rv hlen hu hv
    rw [hspec.2 xs ru rv hlen hu hv]
  · intro hno
    set st := Nat.iterate
      (fun s : Word × Word × Word × Bool × Bool => symStepTuple s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
      S (u, v, List.replicate K true, true, false)
    have hnot : ¬ (st.2.2.2.1 = true ∧ st.2.2.2.2 = true) := fun h => hno (hspec.1.mp h)
    have hdisj : st.2.2.2.1 = false ∨ st.2.2.2.2 = false := by
      cases hs1 : st.2.2.2.1 <;> cases hs2 : st.2.2.2.2 <;> simp_all
    exact ⟨st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2, hdisj, rfl⟩

private def dropBits {m n : Nat} : Nat → TieredSubstProg m n → TieredSubstProg m n
  | 0, e => e
  | k + 1, e => .tail (dropBits k e)

private theorem evalSubst_dropBits {m n : Nat} (t1 : Fin m → Word) :
    ∀ (k : Nat) (e : TieredSubstProg m n) (t0 : Fin n → Word),
      evalSubst t1 (dropBits k e) t0 = (evalSubst t1 e t0).drop k
  | 0, e, t0 => by simp [dropBits]
  | k + 1, e, t0 => by
      rw [dropBits, evalSubst_tail_eq, evalSubst_dropBits t1 k e t0]
      induction (evalSubst t1 e t0) generalizing k with
      | nil => simp
      | cons _ tl ih =>
          cases k with
          | zero => simp
          | succ k' => simp [List.drop_succ_cons, List.tail_drop]

private def startsWithConst {m n : Nat} : Word → TieredSubstProg m n → TieredSubstProg m n
  | [], _ => substConstTrue
  | false :: ws, e => .cases e substConstFalse (startsWithConst ws (.tail e)) substConstFalse
  | true :: ws, e => .cases e substConstFalse substConstFalse (startsWithConst ws (.tail e))

private theorem boolOfWord_startsWithConst {m n : Nat} (t1 : Fin m → Word) :
    ∀ (w : Word) (e : TieredSubstProg m n) (t0 : Fin n → Word),
      boolOfWord (evalSubst t1 (startsWithConst w e) t0) = true ↔
        ∃ r, evalSubst t1 e t0 = w ++ r
  | [], e, t0 => by
      rw [startsWithConst, evalSubst_constTrue, boolOfWord_singleton]
      exact ⟨fun _ => ⟨evalSubst t1 e t0, rfl⟩, fun _ => rfl⟩
  | false :: ws, e, t0 => by
      rw [startsWithConst, evalSubst_cases_eq]
      cases he : evalSubst t1 e t0 with
      | nil =>
          rw [evalSubst_constFalse, boolOfWord_singleton]
          exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by simp at h⟩
      | cons b tl =>
          cases b with
          | true =>
              rw [evalSubst_constFalse, boolOfWord_singleton]
              exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by simp at h⟩
          | false =>
              have htail : evalSubst t1 (.tail e) t0 = tl := by rw [evalSubst_tail_eq, he, List.tail_cons]
              rw [boolOfWord_startsWithConst t1 ws (.tail e) t0, htail]
              simp
  | true :: ws, e, t0 => by
      rw [startsWithConst, evalSubst_cases_eq]
      cases he : evalSubst t1 e t0 with
      | nil =>
          rw [evalSubst_constFalse, boolOfWord_singleton]
          exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by simp at h⟩
      | cons b tl =>
          cases b with
          | false =>
              rw [evalSubst_constFalse, boolOfWord_singleton]
              exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => by simp at h⟩
          | true =>
              have htail : evalSubst t1 (.tail e) t0 = tl := by rw [evalSubst_tail_eq, he, List.tail_cons]
              rw [boolOfWord_startsWithConst t1 ws (.tail e) t0, htail]
              simp

private def caseUnaryAux {m n : Nat} :
    TieredSubstProg m n → List (TieredSubstProg m n) → TieredSubstProg m n
  | _, [] => substConstFalse
  | e, b0 :: bs => .cases e substConstFalse b0 (caseUnaryAux (.tail e) bs)

private theorem boolOfWord_caseUnaryAux {m n : Nat} (t1 : Fin m → Word) :
    ∀ (bs : List (TieredSubstProg m n)) (e : TieredSubstProg m n) (t0 : Fin n → Word),
      boolOfWord (evalSubst t1 (caseUnaryAux e bs) t0) =
        match parsePspaceUnary (evalSubst t1 e t0) with
        | some (q, _) => if h : q < bs.length then boolOfWord (evalSubst t1 bs[q] t0) else false
        | none => false
  | [], e, t0 => by
      rw [caseUnaryAux, evalSubst_constFalse, boolOfWord_singleton]
      cases parsePspaceUnary (evalSubst t1 e t0) with
      | none => rfl
      | some p => simp
  | b0 :: bs, e, t0 => by
      rw [caseUnaryAux, evalSubst_cases_eq]
      cases he : evalSubst t1 e t0 with
      | nil => simp [parsePspaceUnary, boolOfWord]
      | cons b tl =>
          cases b with
          | false => simp [parsePspaceUnary]
          | true =>
              have htail : evalSubst t1 (.tail e) t0 = tl := by rw [evalSubst_tail_eq, he, List.tail_cons]
              rw [boolOfWord_caseUnaryAux t1 bs (.tail e) t0, htail]
              simp only [parsePspaceUnary]
              cases parsePspaceUnary tl with
              | none => rfl
              | some p =>
                  simp only [Option.map_some, List.length_cons, Nat.succ_lt_succ_iff,
                    List.getElem_cons_succ]

private def caseSym {m n : Nat} (e bNone bFalse bTrue : TieredSubstProg m n) :
    TieredSubstProg m n :=
  .cases e substConstFalse
    (.cases (.tail e) substConstFalse bNone bFalse)
    (.cases (.tail e) substConstFalse bTrue substConstFalse)

private theorem boolOfWord_caseSym {m n : Nat} (t1 : Fin m → Word)
    (e bNone bFalse bTrue : TieredSubstProg m n) (t0 : Fin n → Word) :
    boolOfWord (evalSubst t1 (caseSym e bNone bFalse bTrue) t0) =
      match SATTimeSpaceTradeoff.decSym (evalSubst t1 e t0) with
      | some (none, _) => boolOfWord (evalSubst t1 bNone t0)
      | some (some false, _) => boolOfWord (evalSubst t1 bFalse t0)
      | some (some true, _) => boolOfWord (evalSubst t1 bTrue t0)
      | none => false := by
  rw [caseSym, evalSubst_cases_eq]
  cases he : evalSubst t1 e t0 with
  | nil => simp [SATTimeSpaceTradeoff.decSym, boolOfWord]
  | cons b0 tl0 =>
      cases b0 with
      | false =>
          dsimp only
          rw [evalSubst_cases_eq, evalSubst_tail_eq, he, List.tail_cons]
          cases tl0 with
          | nil => simp [SATTimeSpaceTradeoff.decSym, boolOfWord]
          | cons b1 _ => cases b1 <;> simp [SATTimeSpaceTradeoff.decSym, boolOfWord]
      | true =>
          dsimp only
          rw [evalSubst_cases_eq, evalSubst_tail_eq, he, List.tail_cons]
          cases tl0 with
          | nil => simp [SATTimeSpaceTradeoff.decSym, boolOfWord]
          | cons b1 _ => cases b1 <;> simp [SATTimeSpaceTradeoff.decSym, boolOfWord]

private def eqSymListGuard (repSDrv : TieredWordProg [1] 0)
    (cont : TieredSubstProg 1 6) : TieredSubstProg 1 6 :=
  eqSymListThen repSDrv (substIte (substBoolAnd (.param 3) (.param 4)) cont substConstFalse)

private theorem evalSubst_eqSymListGuard (t1 : Fin 1 → Word) (repSDrv : TieredWordProg [1] 0)
    (cont : TieredSubstProg 1 6) {S K : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hKS : K < S) (u v ctx : Word) :
    (∀ xs ru rv, xs.length ≤ K →
      u = SATTimeSpaceTradeoff.encSymList xs ++ ru →
      v = SATTimeSpaceTradeoff.encSymList xs ++ rv →
      evalSubst t1 (eqSymListGuard repSDrv cont) (envOf6 u v (List.replicate K true) true false ctx) =
        evalSubst t1 cont (envOf6 ru rv (List.replicate (K - xs.length) true) true true ctx)) ∧
    ((¬ ∃ xs ru rv, xs.length ≤ K ∧
        u = SATTimeSpaceTradeoff.encSymList xs ++ ru ∧
        v = SATTimeSpaceTradeoff.encSymList xs ++ rv) →
      evalSubst t1 (eqSymListGuard repSDrv cont) (envOf6 u v (List.replicate K true) true false ctx) =
        [false]) := by
  have heq := evalSubst_eqSymListThen t1 repSDrv
    (substIte (substBoolAnd (.param 3) (.param 4)) cont substConstFalse) hS hKS u v ctx
  constructor
  · intro xs ru rv hlen hu hv
    rw [eqSymListGuard, heq.1 xs ru rv hlen hu hv, evalSubst_ite, evalSubst_boolAnd,
      evalSubst_param_eq, evalSubst_param_eq]
    rfl
  · intro hno
    obtain ⟨ru, rv, rcap, ok, done, hdisj, hst⟩ := heq.2 hno
    rw [eqSymListGuard, hst, evalSubst_ite, evalSubst_boolAnd, evalSubst_param_eq, evalSubst_param_eq]
    have h3 : envOf6 ru rv rcap ok done ctx 3 = [ok] := rfl
    have h4 : envOf6 ru rv rcap ok done ctx 4 = [done] := rfl
    rw [h3, h4, boolOfWord_singleton]
    rcases hdisj with rfl | rfl
    · simp only [boolOfWord_singleton, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        evalSubst_constFalse]
    · simp only [boolOfWord_singleton, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        evalSubst_constFalse]

private def runEqListArgs {n : Nat} (uE vE capE ctxE : TieredSubstProg 1 n) : SubstArgVec 1 n 6 :=
  .vcons uE (.vcons vE (.vcons capE (.vcons substConstTrue (.vcons substConstFalse (.vcons ctxE (.vnil n))))))

private theorem evalSubstVec_runEqListArgs {n : Nat} (t1 : Fin 1 → Word)
    (uE vE capE ctxE : TieredSubstProg 1 n) (t0 : Fin n → Word) :
    evalSubstVec t1 (runEqListArgs uE vE capE ctxE) t0 =
      envOf6 (evalSubst t1 uE t0) (evalSubst t1 vE t0) (evalSubst t1 capE t0)
        true false (evalSubst t1 ctxE t0) := by
  dsimp only [runEqListArgs]
  simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_constTrue, evalSubst_constFalse]
  rfl

private def oneEqListProg {n : Nat} (repSDrv : TieredWordProg [1] 0)
    (uE vE capE : TieredSubstProg 1 n) : TieredSubstProg 1 n :=
  .comp (eqSymListGuard repSDrv substConstTrue) (runEqListArgs uE vE capE (.nil n))

private theorem boolOfWord_oneEqListProg {n : Nat} (t1 : Fin 1 → Word)
    (repSDrv : TieredWordProg [1] 0) {S K : Nat}
    (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true) (hKS : K < S)
    (uE vE capE : TieredSubstProg 1 n) (t0 : Fin n → Word)
    (hcap : evalSubst t1 capE t0 = List.replicate K true) :
    boolOfWord (evalSubst t1 (oneEqListProg repSDrv uE vE capE) t0) = true ↔
      ∃ xs ru rv, xs.length ≤ K ∧
        evalSubst t1 uE t0 = SATTimeSpaceTradeoff.encSymList xs ++ ru ∧
        evalSubst t1 vE t0 = SATTimeSpaceTradeoff.encSymList xs ++ rv := by
  rw [oneEqListProg, evalSubst_comp_eq, evalSubstVec_runEqListArgs, hcap, evalSubst_nil_eq]
  have h := evalSubst_eqSymListGuard t1 repSDrv substConstTrue hS hKS
    (evalSubst t1 uE t0) (evalSubst t1 vE t0) []
  constructor
  · intro hok
    by_contra hno
    rw [h.2 hno, boolOfWord_singleton] at hok
    cases hok
  · rintro ⟨xs, ru, rv, hlen, hu, hv⟩
    rw [h.1 xs ru rv hlen hu hv, evalSubst_constTrue, boolOfWord_singleton]

private def twoEqListsProg {n : Nat} (repSDrv : TieredWordProg [1] 0)
    (uE vE capE : TieredSubstProg 1 n) : TieredSubstProg 1 n :=
  .comp (eqSymListGuard repSDrv (oneEqListProg repSDrv (.param 0) (.param 1) (.param 2)))
    (runEqListArgs uE vE capE (.nil n))

private theorem boolOfWord_twoEqListsProg {n : Nat} (t1 : Fin 1 → Word)
    (repSDrv : TieredWordProg [1] 0) {S K : Nat}
    (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true) (hKS : K < S)
    (uE vE capE : TieredSubstProg 1 n) (t0 : Fin n → Word)
    (hcap : evalSubst t1 capE t0 = List.replicate K true) :
    boolOfWord (evalSubst t1 (twoEqListsProg repSDrv uE vE capE) t0) = true ↔
      ∃ l r ru rv, l.length + r.length ≤ K ∧
        evalSubst t1 uE t0 = SATTimeSpaceTradeoff.encSymList l ++ SATTimeSpaceTradeoff.encSymList r ++ ru ∧
        evalSubst t1 vE t0 = SATTimeSpaceTradeoff.encSymList l ++ SATTimeSpaceTradeoff.encSymList r ++ rv := by
  rw [twoEqListsProg, evalSubst_comp_eq, evalSubstVec_runEqListArgs, hcap, evalSubst_nil_eq]
  have h := evalSubst_eqSymListGuard t1 repSDrv
    (oneEqListProg repSDrv (.param 0) (.param 1) (.param 2)) hS hKS
    (evalSubst t1 uE t0) (evalSubst t1 vE t0) []
  constructor
  · intro hok
    by_cases hex : ∃ l ru₁ rv₁, l.length ≤ K ∧
        evalSubst t1 uE t0 = SATTimeSpaceTradeoff.encSymList l ++ ru₁ ∧
        evalSubst t1 vE t0 = SATTimeSpaceTradeoff.encSymList l ++ rv₁
    · rcases hex with ⟨l, ru₁, rv₁, hl, hu, hv⟩
      rw [h.1 l ru₁ rv₁ hl hu hv] at hok
      have h2 := (boolOfWord_oneEqListProg t1 repSDrv hS (by omega : K - l.length < S)
        (.param 0) (.param 1) (.param 2)
        (envOf6 ru₁ rv₁ (List.replicate (K - l.length) true) true true [])
        (by rw [evalSubst_param_eq]; rfl)).mp hok
      rcases h2 with ⟨r, ru, rv, hr, hru, hrv⟩
      rw [evalSubst_param_eq] at hru hrv
      change ru₁ = _ at hru
      change rv₁ = _ at hrv
      refine ⟨l, r, ru, rv, by omega, ?_, ?_⟩
      · rw [hu, hru, List.append_assoc]
      · rw [hv, hrv, List.append_assoc]
    · rw [h.2 hex, boolOfWord_singleton] at hok
      cases hok
  · rintro ⟨l, r, ru, rv, hlr, hu, hv⟩
    have hl : l.length ≤ K := by omega
    rw [List.append_assoc] at hu hv
    rw [h.1 l _ _ hl hu hv]
    exact (boolOfWord_oneEqListProg t1 repSDrv hS (by omega : K - l.length < S)
      (.param 0) (.param 1) (.param 2)
      (envOf6 (SATTimeSpaceTradeoff.encSymList r ++ ru) (SATTimeSpaceTradeoff.encSymList r ++ rv)
        (List.replicate (K - l.length) true) true true [])
      (by rw [evalSubst_param_eq]; rfl)).mpr
      ⟨r, ru, rv, by omega, by rw [evalSubst_param_eq]; rfl, by rw [evalSubst_param_eq]; rfl⟩

/-! ### Section 5d: Single-Step Transition, Savitch Halving, and `PSPACE` Completeness -/

private inductive StepKind where
  | stay (q' : Nat) (s' : BinaryMachine.Symbol)
  | moveLeft (q' : Nat)
  | moveRight (q' : Nat)

private def classifyStep (p : BinaryMachine.Program) (q₁ : Nat)
    (cur₁ : BinaryMachine.Symbol) : StepKind :=
  match BinaryMachine.lookup p q₁ cur₁ with
  | none => .stay q₁ cur₁
  | some ins =>
      if ins.1 < p.length then
        if ins.2 = 1 then .moveLeft ins.1
        else if ins.2 = 2 then .moveRight ins.1
        else if ins.2 = 3 then .stay ins.1 none
        else if ins.2 = 4 then .stay ins.1 (some false)
        else if ins.2 = 5 then .stay ins.1 (some true)
        else .stay q₁ cur₁
      else .stay q₁ cur₁

private theorem classifyStep_targetQ_lt (p : BinaryMachine.Program) {q₁ : Nat}
    (hq₁ : q₁ < p.length) (cur₁ : BinaryMachine.Symbol) :
    match classifyStep p q₁ cur₁ with
    | .stay q' _ => q' < p.length
    | .moveLeft q' => q' < p.length
    | .moveRight q' => q' < p.length := by
  unfold classifyStep
  cases hl : BinaryMachine.lookup p q₁ cur₁ with
  | none => exact hq₁
  | some ins =>
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte]
        split_ifs <;> assumption
      · simp [hlt, hq₁]

private theorem classifyStep_stepPad_iff (p : BinaryMachine.Program)
    (c₁ c₂ : BinaryMachine.Config) :
    SATTimeSpaceTradeoff.stepPad p c₁ = c₂ ↔
      match classifyStep p c₁.1 c₁.2.2.1 with
      | .stay q' s' => c₂.1 = q' ∧ c₂.2.2.1 = s' ∧ c₂.2.1 = c₁.2.1 ∧ c₂.2.2.2 = c₁.2.2.2
      | .moveLeft q' => c₂.1 = q' ∧ c₂.2.1 = c₁.2.1.tail ∧
          c₂.2.2.1 = c₁.2.1.head?.getD none ∧ c₂.2.2.2 = c₁.2.2.1 :: c₁.2.2.2
      | .moveRight q' => c₂.1 = q' ∧ c₂.2.1 = c₁.2.2.1 :: c₁.2.1 ∧
          c₂.2.2.1 = c₁.2.2.2.head?.getD none ∧ c₂.2.2.2 = c₁.2.2.2.tail := by
  unfold SATTimeSpaceTradeoff.stepPad BinaryMachine.step classifyStep
  rcases c₁ with ⟨q₁, ⟨l₁, cur₁, r₁⟩⟩
  rcases c₂ with ⟨q₂, ⟨l₂, cur₂, r₂⟩⟩
  cases hl : BinaryMachine.lookup p q₁ cur₁ with
  | none =>
      simp only [Option.bind_none, Option.getD_none, Prod.mk.injEq]
      constructor
      · intro h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  | some ins =>
      simp only [Option.bind_some]
      by_cases hlt : ins.1 < p.length
      · simp only [hlt, ↓reduceIte]
        rcases ins with ⟨q', op⟩
        by_cases h1 : op = 1
        · subst h1
          simp only [BinaryMachine.action, ↓reduceIte, Option.map_some, Option.getD_some,
            BinaryMachine.left, Prod.mk.injEq]
          tauto
        · by_cases h2 : op = 2
          · subst h2
            simp only [BinaryMachine.action, h1, ↓reduceIte, Option.map_some, Option.getD_some,
              BinaryMachine.right, Prod.mk.injEq]
            tauto
          · by_cases h3 : op = 3
            · subst h3
              simp only [BinaryMachine.action, h1, h2, ↓reduceIte, Option.map_some, Option.getD_some,
                BinaryMachine.write, Prod.mk.injEq]
              tauto
            · by_cases h4 : op = 4
              · subst h4
                simp only [BinaryMachine.action, h1, h2, h3, ↓reduceIte, Option.map_some,
                  Option.getD_some, BinaryMachine.write, Prod.mk.injEq]
                tauto
              · by_cases h5 : op = 5
                · subst h5
                  simp only [BinaryMachine.action, h1, h2, h3, h4, ↓reduceIte, Option.map_some,
                    Option.getD_some, BinaryMachine.write, Prod.mk.injEq]
                  tauto
                · simp only [BinaryMachine.action, h1, h2, h3, h4, h5, ↓reduceIte, Option.map_none,
                    Option.getD_none, Prod.mk.injEq]
                  constructor
                  · intro h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
                  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [hlt, ↓reduceIte, Option.getD_none, Prod.mk.injEq]
        constructor
        · intro h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩

private def env2 (u v : Word) : Fin 2 → Word := Fin.cons u (Fin.cons v Fin.elim0)

private def stepStayArm (repSDrv capDrv : TieredWordProg [1] 0)
    (q₁ q' : Nat) (s' : BinaryMachine.Symbol) : TieredSubstProg 1 2 :=
  let w₁ := dropBits (q₁ + 3) (.param 0)
  let w₂ := dropBits (q' + 3) (.param 1)
  substBoolAnd (startsWithConst (pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym s') (.param 1))
    (twoEqListsProg repSDrv w₁ w₂ (.tier1 capDrv))

private def leftConsArm (repSDrv : TieredWordProg [1] 0)
    (cur₁ s : BinaryMachine.Symbol) (w₁ rem₂ w₂ capT : TieredSubstProg 1 2) :
    TieredSubstProg 1 2 :=
  let inner := substBoolAnd (startsWithConst (SATTimeSpaceTradeoff.encSym cur₁) (.param 1))
    (oneEqListProg repSDrv (.param 0) (dropBits 2 (.param 1)) (.param 2))
  substBoolAnd (startsWithConst (SATTimeSpaceTradeoff.encSym s) rem₂)
    (.comp (eqSymListGuard repSDrv inner) (runEqListArgs (dropBits 2 w₁) w₂ capT (.nil 2)))

private def stepLeftArm (repSDrv capDrv : TieredWordProg [1] 0)
    (q₁ q' : Nat) (cur₁ : BinaryMachine.Symbol) : TieredSubstProg 1 2 :=
  let w₁ := dropBits (q₁ + 3) (.param 0)
  let rem₂ := dropBits (q' + 1) (.param 1)
  let w₂ := dropBits (q' + 3) (.param 1)
  let capT : TieredSubstProg 1 2 := .tail (.tier1 capDrv)
  let bNil := substBoolAnd (startsWithConst (SATTimeSpaceTradeoff.encSym none) rem₂)
    (substBoolAnd (startsWithConst ([true, true] ++ SATTimeSpaceTradeoff.encSym cur₁) w₂)
      (oneEqListProg repSDrv (dropBits 2 w₁) (dropBits 4 w₂) capT))
  let body := substIte (isDelim2Bits w₁) bNil
    (caseSym w₁
      (leftConsArm repSDrv cur₁ none w₁ rem₂ w₂ capT)
      (leftConsArm repSDrv cur₁ (some false) w₁ rem₂ w₂ capT)
      (leftConsArm repSDrv cur₁ (some true) w₁ rem₂ w₂ capT))
  substBoolAnd (startsWithConst (pspaceUnary q') (.param 1))
    (substBoolAnd (.tier1 capDrv) body)

private def rightCont (repSDrv : TieredWordProg [1] 0)
    (cur₂ : BinaryMachine.Symbol) : TieredSubstProg 1 6 :=
  let bNil := match cur₂ with
    | none => isDelim2Bits (.param 1)
    | some _ => substConstFalse
  let bCons := substBoolAnd (startsWithConst (SATTimeSpaceTradeoff.encSym cur₂) (.param 0))
    (oneEqListProg repSDrv (dropBits 2 (.param 0)) (.param 1) (.param 2))
  substIte (isDelim2Bits (.param 0)) bNil bCons

private def rightArmForSym (repSDrv : TieredWordProg [1] 0)
    (w₁ w₂ capT : TieredSubstProg 1 2) (cur₂ : BinaryMachine.Symbol) : TieredSubstProg 1 2 :=
  .comp (eqSymListGuard repSDrv (rightCont repSDrv cur₂))
    (runEqListArgs w₁ (dropBits 2 w₂) capT (.nil 2))

private def stepRightArm (repSDrv capDrv : TieredWordProg [1] 0)
    (q₁ q' : Nat) (cur₁ : BinaryMachine.Symbol) : TieredSubstProg 1 2 :=
  let w₁ := dropBits (q₁ + 3) (.param 0)
  let rem₂ := dropBits (q' + 1) (.param 1)
  let w₂ := dropBits (q' + 3) (.param 1)
  let capT : TieredSubstProg 1 2 := .tail (.tier1 capDrv)
  let body := caseSym rem₂
    (rightArmForSym repSDrv w₁ w₂ capT none)
    (rightArmForSym repSDrv w₁ w₂ capT (some false))
    (rightArmForSym repSDrv w₁ w₂ capT (some true))
  substBoolAnd (startsWithConst (pspaceUnary q') (.param 1))
    (substBoolAnd (.tier1 capDrv)
      (substBoolAnd (startsWithConst (SATTimeSpaceTradeoff.encSym cur₁) w₂) body))

private def stepArmProg (p : BinaryMachine.Program) (repSDrv capDrv : TieredWordProg [1] 0)
    (q₁ : Nat) (cur₁ : BinaryMachine.Symbol) : TieredSubstProg 1 2 :=
  match classifyStep p q₁ cur₁ with
  | .stay q' s' => stepStayArm repSDrv capDrv q₁ q' s'
  | .moveLeft q' => stepLeftArm repSDrv capDrv q₁ q' cur₁
  | .moveRight q' => stepRightArm repSDrv capDrv q₁ q' cur₁

private def stepOrEqProg (p : BinaryMachine.Program) (repSDrv capDrv : TieredWordProg [1] 0) :
    TieredSubstProg 1 2 :=
  caseUnaryAux (.param 0) ((List.range p.length).map fun q₁ =>
    let rem₁ := dropBits (q₁ + 1) (.param 0)
    caseSym rem₁
      (stepArmProg p repSDrv capDrv q₁ none)
      (stepArmProg p repSDrv capDrv q₁ (some false))
      (stepArmProg p repSDrv capDrv q₁ (some true)))

private theorem isDelimBool_eq_true_iff (w : Word) :
    isDelimBool w = true ↔ ∃ t : Word, w = true :: true :: t := by
  cases w with
  | nil => simp [isDelimBool]
  | cons a tl => cases a with
    | false => simp [isDelimBool]
    | true => cases tl with
      | nil => simp [isDelimBool]
      | cons b t => cases b <;> simp [isDelimBool]

private theorem drop_add_drop (xs : Word) (a b : Nat) :
    xs.drop (a + b) = (xs.drop a).drop b := by
  induction a generalizing xs with
  | zero => simp
  | succ a ih =>
      cases xs with
      | nil => simp
      | cons _ tl =>
          rw [Nat.succ_add, List.drop_succ_cons, List.drop_succ_cons, ih]

private theorem boolOfWord_stepStayArm (t1 : Fin 1 → Word) (repSDrv capDrv : TieredWordProg [1] 0)
    {S : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hcap : evalTiered capDrv (toTier1Env t1) = List.replicate (S - 1) true) (hSpos : 1 ≤ S)
    (q₁ q' : Nat) (cur₁ s' : BinaryMachine.Symbol) (w₁ u v : Word)
    (hu : u = pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁ ++ w₁) :
    boolOfWord (evalSubst t1 (stepStayArm repSDrv capDrv q₁ q' s') (env2 u v)) = true ↔
      ∃ l r ru rv, SATTimeSpaceTradeoff.SpaceBounded S (q₁, (l, cur₁, r)) ∧
        w₁ = SATTimeSpaceTradeoff.encSymList l ++ SATTimeSpaceTradeoff.encSymList r ++ ru ∧
        v = pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym s' ++
          (SATTimeSpaceTradeoff.encSymList l ++ SATTimeSpaceTradeoff.encSymList r ++ rv) := by
  have hlenU : (pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁).length = q₁ + 3 := by
    simp [pspaceUnary_length, SATTimeSpaceTradeoff.encSym_length]
  have hw1 : evalSubst t1 (dropBits (q₁ + 3) (.param 0)) (env2 u v) = w₁ := by
    rw [evalSubst_dropBits, evalSubst_param_eq]
    change u.drop (q₁ + 3) = w₁
    rw [hu, ← hlenU, List.drop_left]
  rw [stepStayArm, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
    boolOfWord_startsWithConst, evalSubst_param_eq]
  change (∃ rv₀, v = pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym s' ++ rv₀) ∧
      boolOfWord (evalSubst t1 (twoEqListsProg repSDrv _ _ _) (env2 u v)) = true ↔ _
  constructor
  · rintro ⟨⟨rv₀, hv₀⟩, htwo⟩
    have hvlen : (pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym s').length = q' + 3 := by
      simp [pspaceUnary_length, SATTimeSpaceTradeoff.encSym_length]
    have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) = rv₀ := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 3) = rv₀
      rw [hv₀, ← hvlen, List.drop_left]
    have ht := (boolOfWord_twoEqListsProg t1 repSDrv hS (by omega : S - 1 < S)
      _ _ _ (env2 u v) (by rw [evalSubst_tier1_eq]; exact hcap)).mp htwo
    rcases ht with ⟨l, r, ru, rv, hlr, hu', hv'⟩
    rw [hw1] at hu'
    rw [hw2] at hv'
    refine ⟨l, r, ru, rv, ?_, hu', ?_⟩
    · unfold SATTimeSpaceTradeoff.SpaceBounded; dsimp only; omega
    · rw [hv₀, hv', List.append_assoc]
  · rintro ⟨l, r, ru, rv, hsb, hw1', hv'⟩
    refine ⟨⟨SATTimeSpaceTradeoff.encSymList l ++ SATTimeSpaceTradeoff.encSymList r ++ rv,
        by simpa [List.append_assoc] using hv'⟩, ?_⟩
    have hvlen : (pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym s').length = q' + 3 := by
      simp [pspaceUnary_length, SATTimeSpaceTradeoff.encSym_length]
    have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) =
        SATTimeSpaceTradeoff.encSymList l ++ SATTimeSpaceTradeoff.encSymList r ++ rv := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 3) = _
      rw [hv', ← hvlen, List.drop_left]
    unfold SATTimeSpaceTradeoff.SpaceBounded at hsb; dsimp only at hsb
    exact (boolOfWord_twoEqListsProg t1 repSDrv hS (by omega : S - 1 < S)
      _ _ _ (env2 u v) (by rw [evalSubst_tier1_eq]; exact hcap)).mpr
      ⟨l, r, ru, rv, by omega, by rw [hw1, hw1'], hw2⟩

private theorem boolOfWord_leftConsArm (t1 : Fin 1 → Word) (repSDrv : TieredWordProg [1] 0)
    {S K : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true) (hKS : K < S)
    (cur₁ s : BinaryMachine.Symbol) (w₁E rem₂E w₂E capTE : TieredSubstProg 1 2)
    (t0 : Fin 2 → Word) {w₁_tail rem₂ w₂ : Word}
    (hw1 : evalSubst t1 w₁E t0 = SATTimeSpaceTradeoff.encSym s ++ w₁_tail)
    (hrem2 : evalSubst t1 rem₂E t0 = rem₂) (hw2 : evalSubst t1 w₂E t0 = w₂)
    (hcap : evalSubst t1 capTE t0 = List.replicate K true) :
    boolOfWord (evalSubst t1 (leftConsArm repSDrv cur₁ s w₁E rem₂E w₂E capTE) t0) = true ↔
      (∃ r₂, rem₂ = SATTimeSpaceTradeoff.encSym s ++ r₂) ∧
      ∃ l' r ru rv, l'.length + r.length ≤ K ∧
        w₁_tail = SATTimeSpaceTradeoff.encSymList l' ++ SATTimeSpaceTradeoff.encSymList r ++ ru ∧
        w₂ = SATTimeSpaceTradeoff.encSymList l' ++
          (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r ++ rv) := by
  have htail : evalSubst t1 (dropBits 2 w₁E) t0 = w₁_tail := by
    rw [evalSubst_dropBits, hw1]
    have hsl : (SATTimeSpaceTradeoff.encSym s).length = 2 := SATTimeSpaceTradeoff.encSym_length s
    rw [← hsl, List.drop_left]
  rw [leftConsArm, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
    boolOfWord_startsWithConst, hrem2]
  refine and_congr Iff.rfl ?_
  rw [evalSubst_comp_eq, evalSubstVec_runEqListArgs, htail, hw2, hcap, evalSubst_nil_eq]
  have h := evalSubst_eqSymListGuard t1 repSDrv
    (substBoolAnd (startsWithConst (SATTimeSpaceTradeoff.encSym cur₁) (.param 1))
      (oneEqListProg repSDrv (.param 0) (dropBits 2 (.param 1)) (.param 2)))
    hS hKS w₁_tail w₂ []
  constructor
  · intro hok
    by_cases hex : ∃ l' ru₁ rv₁, l'.length ≤ K ∧
        w₁_tail = SATTimeSpaceTradeoff.encSymList l' ++ ru₁ ∧
        w₂ = SATTimeSpaceTradeoff.encSymList l' ++ rv₁
    · rcases hex with ⟨l', ru₁, rv₁, hl', hu', hv'⟩
      rw [h.1 l' ru₁ rv₁ hl' hu' hv'] at hok
      rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
        boolOfWord_startsWithConst] at hok
      rcases hok with ⟨⟨rv₂, hrv1⟩, hone⟩
      rw [evalSubst_param_eq] at hrv1
      change rv₁ = SATTimeSpaceTradeoff.encSym cur₁ ++ rv₂ at hrv1
      have hd2 : evalSubst t1 (dropBits 2 (.param 1))
          (envOf6 ru₁ rv₁ (List.replicate (K - l'.length) true) true true []) = rv₂ := by
        rw [evalSubst_dropBits, evalSubst_param_eq]
        change rv₁.drop 2 = rv₂
        rw [hrv1, ← SATTimeSpaceTradeoff.encSym_length cur₁, List.drop_left]
      have h2 := (boolOfWord_oneEqListProg t1 repSDrv hS (by omega : K - l'.length < S)
        (.param 0) (dropBits 2 (.param 1)) (.param 2)
        (envOf6 ru₁ rv₁ (List.replicate (K - l'.length) true) true true [])
        (by rw [evalSubst_param_eq]; rfl)).mp hone
      rcases h2 with ⟨r, ru, rv, hr, hru, hrv⟩
      rw [evalSubst_param_eq] at hru
      change ru₁ = _ at hru
      rw [hd2] at hrv
      refine ⟨l', r, ru, rv, by omega, ?_, ?_⟩
      · rw [hu', hru, List.append_assoc]
      · simp only [hv', hrv1, hrv, List.append_assoc]
    · rw [h.2 hex, boolOfWord_singleton] at hok; cases hok
  · rintro ⟨l', r, ru, rv, hlr, hu', hv'⟩
    have hl' : l'.length ≤ K := by omega
    rw [List.append_assoc] at hu'
    rw [h.1 l' _ _ hl' hu' hv']
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, boolOfWord_startsWithConst]
    refine ⟨⟨SATTimeSpaceTradeoff.encSymList r ++ rv,
      by rw [evalSubst_param_eq]; simp [envOf6, List.append_assoc]⟩, ?_⟩
    have hd2 : evalSubst t1 (dropBits 2 (.param 1))
        (envOf6 (SATTimeSpaceTradeoff.encSymList r ++ ru)
          (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r ++ rv)
          (List.replicate (K - l'.length) true) true true []) =
        SATTimeSpaceTradeoff.encSymList r ++ rv := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r ++ rv).drop 2 = _
      rw [List.append_assoc, ← SATTimeSpaceTradeoff.encSym_length cur₁, List.drop_left]
    exact (boolOfWord_oneEqListProg t1 repSDrv hS (by omega : K - l'.length < S)
      (.param 0) (dropBits 2 (.param 1)) (.param 2)
      (envOf6 (SATTimeSpaceTradeoff.encSymList r ++ ru)
        (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r ++ rv)
        (List.replicate (K - l'.length) true) true true [])
      (by rw [evalSubst_param_eq]; rfl)).mpr
      ⟨r, ru, rv, by omega, by rw [evalSubst_param_eq]; rfl, hd2⟩

private theorem boolOfWord_stepLeftArm (t1 : Fin 1 → Word) (repSDrv capDrv : TieredWordProg [1] 0)
    {S : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hcap : evalTiered capDrv (toTier1Env t1) = List.replicate (S - 1) true) (hSpos : 1 ≤ S)
    (q₁ q' : Nat) (cur₁ : BinaryMachine.Symbol) (w₁ u v : Word)
    (hu : u = pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁ ++ w₁) :
    boolOfWord (evalSubst t1 (stepLeftArm repSDrv capDrv q₁ q' cur₁) (env2 u v)) = true ↔
      ∃ l₁ r₁ ru rv, SATTimeSpaceTradeoff.SpaceBounded S (q₁, (l₁, cur₁, r₁)) ∧
        SATTimeSpaceTradeoff.SpaceBounded S (q', (l₁.tail, l₁.head?.getD none, cur₁ :: r₁)) ∧
        w₁ = SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru ∧
        v = pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym (l₁.head?.getD none) ++
          (SATTimeSpaceTradeoff.encSymList l₁.tail ++
            SATTimeSpaceTradeoff.encSymList (cur₁ :: r₁) ++ rv) := by
  have hlenU : (pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁).length = q₁ + 3 := by
    simp [pspaceUnary_length, SATTimeSpaceTradeoff.encSym_length]
  have hw1 : evalSubst t1 (dropBits (q₁ + 3) (.param 0)) (env2 u v) = w₁ := by
    rw [evalSubst_dropBits, evalSubst_param_eq]
    change u.drop (q₁ + 3) = w₁
    rw [hu, ← hlenU, List.drop_left]
  rw [stepLeftArm, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
    boolOfWord_startsWithConst, evalSubst_param_eq]
  change (∃ r₁₀, v = pspaceUnary q' ++ r₁₀) ∧
      boolOfWord (evalSubst t1 (substBoolAnd (.tier1 capDrv) _) (env2 u v)) = true ↔ _
  constructor
  · rintro ⟨⟨r₁₀, hv₀⟩, hrest⟩
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, evalSubst_tier1_eq, hcap] at hrest
    rcases hrest with ⟨hcapNe, hbody⟩
    have h2S : 2 ≤ S := by
      cases hs2 : S - 1 with
      | zero => rw [hs2] at hcapNe; cases hcapNe
      | succ _ => omega
    have hcapT : evalSubst t1 (.tail (.tier1 capDrv)) (env2 u v) = List.replicate (S - 2) true := by
      rw [evalSubst_tail_eq, evalSubst_tier1_eq, hcap]
      rw [show S - 1 = (S - 2) + 1 by omega, List.replicate_succ, List.tail_cons]
    have hrem2 : evalSubst t1 (dropBits (q' + 1) (.param 1)) (env2 u v) = r₁₀ := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 1) = r₁₀
      rw [hv₀, ← pspaceUnary_length q', List.drop_left]
    rw [evalSubst_ite, boolOfWord_isDelim2Bits, hw1] at hbody
    by_cases hdel : isDelimBool w₁ = true
    · rw [hdel] at hbody
      simp only [↓reduceIte, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
        boolOfWord_startsWithConst, hrem2] at hbody
      rcases hbody with ⟨⟨rv₁, hrv1⟩, ⟨rv₂, hrv2⟩, hone⟩
      rcases (isDelimBool_eq_true_iff w₁).mp hdel with ⟨w₁', hw1'⟩
      have hd2 : evalSubst t1 (dropBits 2 (dropBits (q₁ + 3) (.param 0))) (env2 u v) = w₁' := by
        rw [evalSubst_dropBits, hw1, hw1']; rfl
      have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) =
          r₁₀.drop 2 := by
        rw [evalSubst_dropBits, evalSubst_param_eq]
        change v.drop (q' + 3) = r₁₀.drop 2
        rw [hv₀, show q' + 3 = (pspaceUnary q').length + 2 by simp, drop_add_drop, List.drop_left]
      have hrv2' : r₁₀.drop 2 = [true, true] ++ SATTimeSpaceTradeoff.encSym cur₁ ++ rv₂ := by
        rw [← hw2]; exact hrv2
      have hd4 : evalSubst t1 (dropBits 4 (dropBits (q' + 3) (.param 1))) (env2 u v) = rv₂ := by
        rw [evalSubst_dropBits, hw2, hrv2']
        have hlen4 : ([true, true] ++ SATTimeSpaceTradeoff.encSym cur₁).length = 4 := by
          simp [SATTimeSpaceTradeoff.encSym_length]
        rw [← hlen4, List.drop_left]
      have h1 := (boolOfWord_oneEqListProg t1 repSDrv hS (by omega : S - 2 < S)
        _ _ _ (env2 u v) hcapT).mp hone
      rcases h1 with ⟨r₁, ru, rv, hr₁, hru, hrv⟩
      rw [hd2] at hru; rw [hd4] at hrv
      refine ⟨[], r₁, ru, rv, ?_, ?_, ?_, ?_⟩
      · unfold SATTimeSpaceTradeoff.SpaceBounded
        simp only [List.length_nil]
        omega
      · unfold SATTimeSpaceTradeoff.SpaceBounded
        simp only [List.tail_nil, List.length_nil, List.length_cons]
        omega
      · rw [hw1', hru]
        simp [SATTimeSpaceTradeoff.encSymList, List.append_assoc]
      · have hr10_eq : r₁₀ = SATTimeSpaceTradeoff.encSym none ++ r₁₀.drop 2 := by
          rw [hrv1]; rfl
        rw [hv₀, hr10_eq, hrv2', hrv]
        simp [SATTimeSpaceTradeoff.encSymList, List.flatMap_cons, List.append_assoc]
    · have hdel_f : isDelimBool w₁ = false := Bool.eq_false_iff.mpr hdel
      rw [hdel_f] at hbody
      simp only [Bool.false_eq_true, ↓reduceIte, boolOfWord_caseSym, hw1] at hbody
      cases hd : SATTimeSpaceTradeoff.decSym w₁ with
      | none => rw [hd] at hbody; cases hbody
      | some p0 =>
          rcases p0 with ⟨s, w₁'⟩
          have hw1s : w₁ = SATTimeSpaceTradeoff.encSym s ++ w₁' :=
            decSym_eq_some_imp hd
          have hcase_eq : (match s with
              | none => boolOfWord (evalSubst t1 (leftConsArm repSDrv cur₁ none
                  (dropBits (q₁ + 3) (.param 0)) (dropBits (q' + 1) (.param 1))
                  (dropBits (q' + 3) (.param 1)) (.tail (.tier1 capDrv))) (env2 u v))
              | some false => boolOfWord (evalSubst t1 (leftConsArm repSDrv cur₁ (some false)
                  (dropBits (q₁ + 3) (.param 0)) (dropBits (q' + 1) (.param 1))
                  (dropBits (q' + 3) (.param 1)) (.tail (.tier1 capDrv))) (env2 u v))
              | some true => boolOfWord (evalSubst t1 (leftConsArm repSDrv cur₁ (some true)
                  (dropBits (q₁ + 3) (.param 0)) (dropBits (q' + 1) (.param 1))
                  (dropBits (q' + 3) (.param 1)) (.tail (.tier1 capDrv))) (env2 u v))) =
              true := by
            rcases s with _ | ⟨_ | _⟩ <;> simpa [hd] using hbody
          have hcons : (∃ r₂, r₁₀ = SATTimeSpaceTradeoff.encSym s ++ r₂) ∧
              ∃ l' r₁ ru rv, l'.length + r₁.length ≤ S - 2 ∧
                w₁' = SATTimeSpaceTradeoff.encSymList l' ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru ∧
                r₁₀.drop 2 = SATTimeSpaceTradeoff.encSymList l' ++
                  (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ rv) := by
            have hw2' : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) = r₁₀.drop 2 := by
              rw [evalSubst_dropBits, evalSubst_param_eq]
              change v.drop (q' + 3) = r₁₀.drop 2
              rw [hv₀, show q' + 3 = (pspaceUnary q').length + 2 by simp, drop_add_drop,
                List.drop_left]
            rcases s with _ | ⟨_ | _⟩
            · exact (boolOfWord_leftConsArm t1 repSDrv hS (by omega : S - 2 < S) cur₁ none
                _ _ _ _ (env2 u v) (by rw [hw1, hw1s]) hrem2 hw2' hcapT).mp hcase_eq
            · exact (boolOfWord_leftConsArm t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some false)
                _ _ _ _ (env2 u v) (by rw [hw1, hw1s]) hrem2 hw2' hcapT).mp hcase_eq
            · exact (boolOfWord_leftConsArm t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some true)
                _ _ _ _ (env2 u v) (by rw [hw1, hw1s]) hrem2 hw2' hcapT).mp hcase_eq
          rcases hcons with ⟨⟨r₂, hr₂⟩, l', r₁, ru, rv, hlr, hw1'eq, hw2eq⟩
          have hr2_eq : r₁₀.drop 2 = r₂ := by
            rw [hr₂, ← SATTimeSpaceTradeoff.encSym_length s, List.drop_left]
          refine ⟨s :: l', r₁, ru, rv, ?_, ?_, ?_, ?_⟩
          · unfold SATTimeSpaceTradeoff.SpaceBounded
            simp only [List.length_cons]
            omega
          · unfold SATTimeSpaceTradeoff.SpaceBounded
            simp only [List.length_cons, List.tail_cons]
            omega
          · rw [hw1s, encSymList_cons_append, hw1'eq]
            simp only [List.append_assoc]
          · rw [hv₀, hr₂, ← hr2_eq, hw2eq]
            simp [SATTimeSpaceTradeoff.encSymList, List.flatMap_cons, List.append_assoc]
  · rintro ⟨l₁, r₁, ru, rv, _, hsb2, hw1', hv'⟩
    unfold SATTimeSpaceTradeoff.SpaceBounded at hsb2
    simp only [List.length_cons] at hsb2
    have h2S : 2 ≤ S := by omega
    have hcapNe : boolOfWord (List.replicate (S - 1) true) = true := by
      rw [show S - 1 = (S - 2) + 1 by omega, List.replicate_succ]; rfl
    have hcapT : evalSubst t1 (.tail (.tier1 capDrv)) (env2 u v) = List.replicate (S - 2) true := by
      rw [evalSubst_tail_eq, evalSubst_tier1_eq, hcap, show S - 1 = (S - 2) + 1 by omega,
        List.replicate_succ, List.tail_cons]
    refine ⟨⟨SATTimeSpaceTradeoff.encSym (l₁.head?.getD none) ++
        (SATTimeSpaceTradeoff.encSymList l₁.tail ++
          SATTimeSpaceTradeoff.encSymList (cur₁ :: r₁) ++ rv),
        by simpa [List.append_assoc] using hv'⟩, ?_⟩
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, evalSubst_tier1_eq, hcap]
    refine ⟨hcapNe, ?_⟩
    rw [evalSubst_ite, boolOfWord_isDelim2Bits, hw1]
    cases l₁ with
    | nil =>
        have hw1_del : isDelimBool w₁ = true := by
          rw [hw1']; rfl
        rw [hw1_del]
        simp only [↓reduceIte, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
          boolOfWord_startsWithConst]
        have hrem2 : evalSubst t1 (dropBits (q' + 1) (.param 1)) (env2 u v) =
            SATTimeSpaceTradeoff.encSym none ++ ([true, true] ++ SATTimeSpaceTradeoff.encSym cur₁ ++
              (SATTimeSpaceTradeoff.encSymList r₁ ++ rv)) := by
          rw [evalSubst_dropBits, evalSubst_param_eq]
          change v.drop (q' + 1) = _
          rw [hv']
          simp only [List.head?_nil, Option.getD_none, List.tail_nil, SATTimeSpaceTradeoff.encSymList,
            List.flatMap_nil, List.flatMap_cons, List.nil_append, List.append_assoc]
          rw [← pspaceUnary_length q', List.drop_left]
        have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) =
            [true, true] ++ SATTimeSpaceTradeoff.encSym cur₁ ++
              (SATTimeSpaceTradeoff.encSymList r₁ ++ rv) := by
          rw [evalSubst_dropBits, evalSubst_param_eq]
          change v.drop ((q' + 1) + 2) = _
          rw [drop_add_drop]
          have hv1 : v.drop (q' + 1) = SATTimeSpaceTradeoff.encSym none ++
              ([true, true] ++ SATTimeSpaceTradeoff.encSym cur₁ ++
                (SATTimeSpaceTradeoff.encSymList r₁ ++ rv)) := by
            have h0 := hrem2
            rw [evalSubst_dropBits, evalSubst_param_eq] at h0
            exact h0
          rw [hv1, ← SATTimeSpaceTradeoff.encSym_length none, List.drop_left]
        have hd2 : evalSubst t1 (dropBits 2 (dropBits (q₁ + 3) (.param 0))) (env2 u v) =
            SATTimeSpaceTradeoff.encSymList r₁ ++ ru := by
          rw [evalSubst_dropBits, hw1, hw1']; rfl
        have hd4 : evalSubst t1 (dropBits 4 (dropBits (q' + 3) (.param 1))) (env2 u v) =
            SATTimeSpaceTradeoff.encSymList r₁ ++ rv := by
          rw [evalSubst_dropBits, hw2]
          have hlen4 : ([true, true] ++ SATTimeSpaceTradeoff.encSym cur₁).length = 4 := by
            simp [SATTimeSpaceTradeoff.encSym_length]
          rw [← hlen4, List.drop_left]
        refine ⟨⟨_, by rw [hrem2]⟩, ⟨_, by rw [hw2, List.append_assoc]⟩, ?_⟩
        exact (boolOfWord_oneEqListProg t1 repSDrv hS (by omega : S - 2 < S)
          _ _ _ (env2 u v) hcapT).mpr ⟨r₁, ru, rv, by simp at hsb2; omega, hd2, hd4⟩
    | cons s l' =>
        have hdel_f : isDelimBool w₁ = false := by
          rw [hw1', encSymList_cons_append]
          obtain ⟨a, b, hab, hs⟩ := encSym_first2 s _
          rw [hs]; cases a <;> cases b <;> simp [isDelimBool] at hab ⊢
        rw [hdel_f]
        simp only [Bool.false_eq_true, ↓reduceIte, boolOfWord_caseSym, hw1]
        have hcons_w1 : w₁ = SATTimeSpaceTradeoff.encSym s ++
            (SATTimeSpaceTradeoff.encSymList l' ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru) := by
          rw [hw1', encSymList_cons_append, List.append_assoc]
        have hdec : SATTimeSpaceTradeoff.decSym w₁ =
            some (s, SATTimeSpaceTradeoff.encSymList l' ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru) := by
          rw [hcons_w1, SATTimeSpaceTradeoff.decSym_encSym_append]
        rw [hdec]
        have hrem2 : evalSubst t1 (dropBits (q' + 1) (.param 1)) (env2 u v) =
            SATTimeSpaceTradeoff.encSym s ++ (SATTimeSpaceTradeoff.encSymList l' ++
              (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ rv)) := by
          rw [evalSubst_dropBits, evalSubst_param_eq]
          change v.drop (q' + 1) = _
          rw [hv']
          simp only [List.head?_cons, Option.getD_some, List.tail_cons, SATTimeSpaceTradeoff.encSymList,
            List.flatMap_cons, List.append_assoc]
          rw [← pspaceUnary_length q', List.drop_left]
        have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) =
            SATTimeSpaceTradeoff.encSymList l' ++
              (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ rv) := by
          rw [evalSubst_dropBits, evalSubst_param_eq]
          change v.drop ((q' + 1) + 2) = _
          rw [drop_add_drop]
          have hv1 : v.drop (q' + 1) = SATTimeSpaceTradeoff.encSym s ++
              (SATTimeSpaceTradeoff.encSymList l' ++
                (SATTimeSpaceTradeoff.encSym cur₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ rv)) := by
            have h0 := hrem2
            rw [evalSubst_dropBits, evalSubst_param_eq] at h0
            exact h0
          rw [hv1, ← SATTimeSpaceTradeoff.encSym_length s, List.drop_left]
        rcases s with _ | ⟨_ | _⟩
        · exact (boolOfWord_leftConsArm t1 repSDrv hS (by omega : S - 2 < S) cur₁ none
            _ _ _ _ (env2 u v) (by rw [hw1, hcons_w1]) rfl hw2 hcapT).mpr
            ⟨⟨_, by rw [hrem2]⟩, l', r₁, ru, rv, by simp at hsb2; omega, rfl, rfl⟩
        · exact (boolOfWord_leftConsArm t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some false)
            _ _ _ _ (env2 u v) (by rw [hw1, hcons_w1]) rfl hw2 hcapT).mpr
            ⟨⟨_, by rw [hrem2]⟩, l', r₁, ru, rv, by simp at hsb2; omega, rfl, rfl⟩
        · exact (boolOfWord_leftConsArm t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some true)
            _ _ _ _ (env2 u v) (by rw [hw1, hcons_w1]) rfl hw2 hcapT).mpr
            ⟨⟨_, by rw [hrem2]⟩, l', r₁, ru, rv, by simp at hsb2; omega, rfl, rfl⟩

private theorem boolOfWord_rightCont (t1 : Fin 1 → Word) (repSDrv : TieredWordProg [1] 0)
    {S K : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true) (hKS : K < S)
    (cur₂ : BinaryMachine.Symbol) (a b ctx : Word) :
    boolOfWord (evalSubst t1 (rightCont repSDrv cur₂) (envOf6 a b (List.replicate K true) true true ctx)) =
      true ↔
      ∃ r₁ ru rv, r₁.head?.getD none = cur₂ ∧ r₁.tail.length ≤ K ∧
        a = SATTimeSpaceTradeoff.encSymList r₁ ++ ru ∧
        b = SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv := by
  dsimp only [rightCont]
  rw [evalSubst_ite, boolOfWord_isDelim2Bits]
  have ha0 : evalSubst t1 (.param (m := 1) (n := 6) 0)
      (envOf6 a b (List.replicate K true) true true ctx) = a := evalSubst_param_eq _ _ _
  have hb1 : evalSubst t1 (.param (m := 1) (n := 6) 1)
      (envOf6 a b (List.replicate K true) true true ctx) = b := evalSubst_param_eq _ _ _
  have hcap2 : evalSubst t1 (.param (m := 1) (n := 6) 2)
      (envOf6 a b (List.replicate K true) true true ctx) = List.replicate K true :=
    evalSubst_param_eq _ _ _
  rw [ha0]
  by_cases hdel : isDelimBool a = true
  · rw [hdel]
    simp only [↓reduceIte]
    have ha_del : ∃ a', a = true :: true :: a' := (isDelimBool_eq_true_iff a).mp hdel
    rcases ha_del with ⟨a', ha'⟩
    cases cur₂ with
    | none =>
        rw [boolOfWord_isDelim2Bits, hb1]
        constructor
        · intro hbdel
          have hb_del : ∃ b', b = true :: true :: b' := (isDelimBool_eq_true_iff b).mp hbdel
          rcases hb_del with ⟨b', hb'⟩
          exact ⟨[], a', b', rfl, Nat.zero_le _, ha', hb'⟩
        · rintro ⟨r₁, ru, rv, _, _, ha_eq, hb_eq⟩
          cases r₁ with
          | nil => rw [hb_eq]; rfl
          | cons s _ =>
              rw [ha', encSymList_cons_append] at ha_eq
              obtain ⟨x, y, hxy, hs⟩ := encSym_first2 s _
              rw [hs] at ha_eq
              injection ha_eq with hx hy; injection hy with hy'
              simp [← hx, ← hy'] at hxy
    | some bit =>
        rw [evalSubst_constFalse, boolOfWord_singleton]
        refine ⟨fun h => Bool.noConfusion h, ?_⟩
        rintro ⟨r₁, _, _, hcur, _, ha_eq, _⟩
        cases r₁ with
        | nil => simp at hcur
        | cons s _ =>
            rw [ha', encSymList_cons_append] at ha_eq
            obtain ⟨x, y, hxy, hs⟩ := encSym_first2 s _
            rw [hs] at ha_eq
            injection ha_eq with hx hy; injection hy with hy'
            simp [← hx, ← hy'] at hxy
  · have hdel_f : isDelimBool a = false := Bool.eq_false_iff.mpr hdel
    rw [hdel_f]
    simp only [Bool.false_eq_true, ↓reduceIte, evalSubst_boolAnd, boolOfWord_singleton,
      Bool.and_eq_true, boolOfWord_startsWithConst, ha0]
    constructor
    · rintro ⟨⟨ra, hra⟩, hone⟩
      have ha_drop : evalSubst t1 (dropBits 2 (.param 0))
          (envOf6 a b (List.replicate K true) true true ctx) = ra := by
        rw [evalSubst_dropBits, ha0, hra, ← SATTimeSpaceTradeoff.encSym_length cur₂, List.drop_left]
      have h1 := (boolOfWord_oneEqListProg t1 repSDrv hS hKS _ _ _
        (envOf6 a b (List.replicate K true) true true ctx) hcap2).mp hone
      rcases h1 with ⟨r', ru, rv, hr', hra', hbv⟩
      rw [ha_drop] at hra'; rw [hb1] at hbv
      refine ⟨cur₂ :: r', ru, rv, rfl, hr', ?_, hbv⟩
      rw [hra, hra', encSymList_cons_append]
    · rintro ⟨r₁, ru, rv, hcur, hr₁, ha_eq, hb_eq⟩
      cases r₁ with
      | nil => rw [ha_eq] at hdel_f; cases hdel_f
      | cons s r' =>
          simp only [List.head?_cons, Option.getD_some] at hcur
          subst hcur
          rw [encSymList_cons_append] at ha_eq
          refine ⟨⟨SATTimeSpaceTradeoff.encSymList r' ++ ru, ha_eq⟩, ?_⟩
          have ha_drop : evalSubst t1 (dropBits 2 (.param 0))
              (envOf6 a b (List.replicate K true) true true ctx) =
              SATTimeSpaceTradeoff.encSymList r' ++ ru := by
            rw [evalSubst_dropBits, ha0, ha_eq, ← SATTimeSpaceTradeoff.encSym_length s,
              List.drop_left]
          exact (boolOfWord_oneEqListProg t1 repSDrv hS hKS _ _ _
            (envOf6 a b (List.replicate K true) true true ctx) hcap2).mpr
            ⟨r', ru, rv, by simpa using hr₁, ha_drop, by rw [hb1, hb_eq]; rfl⟩

private theorem boolOfWord_rightArmForSym (t1 : Fin 1 → Word) (repSDrv : TieredWordProg [1] 0)
    {S K : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true) (hKS : K < S)
    (cur₁ cur₂ : BinaryMachine.Symbol) (w₁E w₂E capTE : TieredSubstProg 1 2)
    (t0 : Fin 2 → Word) {w₁ w₂_tail : Word}
    (hw1 : evalSubst t1 w₁E t0 = w₁)
    (hw2 : evalSubst t1 w₂E t0 = SATTimeSpaceTradeoff.encSym cur₁ ++ w₂_tail)
    (hcap : evalSubst t1 capTE t0 = List.replicate K true) :
    boolOfWord (evalSubst t1 (rightArmForSym repSDrv w₁E w₂E capTE cur₂) t0) = true ↔
      ∃ l₁ r₁ ru rv, l₁.length + r₁.tail.length ≤ K ∧ r₁.head?.getD none = cur₂ ∧
        w₁ = SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru ∧
        w₂_tail = SATTimeSpaceTradeoff.encSymList l₁ ++
          SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv := by
  have hd2 : evalSubst t1 (dropBits 2 w₂E) t0 = w₂_tail := by
    rw [evalSubst_dropBits, hw2, ← SATTimeSpaceTradeoff.encSym_length cur₁, List.drop_left]
  rw [rightArmForSym, evalSubst_comp_eq, evalSubstVec_runEqListArgs, hw1, hd2, hcap,
    evalSubst_nil_eq]
  have h := evalSubst_eqSymListGuard t1 repSDrv (rightCont repSDrv cur₂) hS hKS w₁ w₂_tail []
  constructor
  · intro hok
    by_cases hex : ∃ l₁ ru₁ rv₁, l₁.length ≤ K ∧
        w₁ = SATTimeSpaceTradeoff.encSymList l₁ ++ ru₁ ∧
        w₂_tail = SATTimeSpaceTradeoff.encSymList l₁ ++ rv₁
    · rcases hex with ⟨l₁, ru₁, rv₁, hl₁, hu, hv⟩
      rw [h.1 l₁ ru₁ rv₁ hl₁ hu hv] at hok
      have hrc := (boolOfWord_rightCont t1 repSDrv hS (by omega : K - l₁.length < S) cur₂
        ru₁ rv₁ []).mp hok
      rcases hrc with ⟨r₁, ru, rv, hcur, hr₁, hru, hrv⟩
      refine ⟨l₁, r₁, ru, rv, by omega, hcur, ?_, ?_⟩
      · rw [hu, hru, List.append_assoc]
      · rw [hv, hrv, List.append_assoc]
    · rw [h.2 hex, boolOfWord_singleton] at hok; cases hok
  · rintro ⟨l₁, r₁, ru, rv, hlen, hcur, hw1', hw2'⟩
    have hl₁ : l₁.length ≤ K := by omega
    rw [List.append_assoc] at hw1' hw2'
    rw [h.1 l₁ _ _ hl₁ hw1' hw2']
    exact (boolOfWord_rightCont t1 repSDrv hS (by omega : K - l₁.length < S) cur₂ _ _ []).mpr
      ⟨r₁, ru, rv, hcur, by omega, rfl, rfl⟩

private theorem boolOfWord_stepRightArm (t1 : Fin 1 → Word) (repSDrv capDrv : TieredWordProg [1] 0)
    {S : Nat} (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hcap : evalTiered capDrv (toTier1Env t1) = List.replicate (S - 1) true) (hSpos : 1 ≤ S)
    (q₁ q' : Nat) (cur₁ : BinaryMachine.Symbol) (w₁ u v : Word)
    (hu : u = pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁ ++ w₁) :
    boolOfWord (evalSubst t1 (stepRightArm repSDrv capDrv q₁ q' cur₁) (env2 u v)) = true ↔
      ∃ l₁ r₁ ru rv, SATTimeSpaceTradeoff.SpaceBounded S (q₁, (l₁, cur₁, r₁)) ∧
        SATTimeSpaceTradeoff.SpaceBounded S (q', (cur₁ :: l₁, r₁.head?.getD none, r₁.tail)) ∧
        w₁ = SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru ∧
        v = pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym (r₁.head?.getD none) ++
          (SATTimeSpaceTradeoff.encSymList (cur₁ :: l₁) ++
            SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv) := by
  have hlenU : (pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁).length = q₁ + 3 := by
    simp [pspaceUnary_length, SATTimeSpaceTradeoff.encSym_length]
  have hw1 : evalSubst t1 (dropBits (q₁ + 3) (.param 0)) (env2 u v) = w₁ := by
    rw [evalSubst_dropBits, evalSubst_param_eq]
    change u.drop (q₁ + 3) = w₁
    rw [hu, ← hlenU, List.drop_left]
  rw [stepRightArm, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
    boolOfWord_startsWithConst, evalSubst_param_eq]
  change (∃ r₁₀, v = pspaceUnary q' ++ r₁₀) ∧
      boolOfWord (evalSubst t1 (substBoolAnd (.tier1 capDrv) _) (env2 u v)) = true ↔ _
  constructor
  · rintro ⟨⟨r₁₀, hv₀⟩, hrest⟩
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, evalSubst_tier1_eq, hcap] at hrest
    rcases hrest with ⟨hcapNe, hrest⟩
    have h2S : 2 ≤ S := by
      cases hs2 : S - 1 with
      | zero => rw [hs2] at hcapNe; cases hcapNe
      | succ _ => omega
    have hcapT : evalSubst t1 (.tail (.tier1 capDrv)) (env2 u v) = List.replicate (S - 2) true := by
      rw [evalSubst_tail_eq, evalSubst_tier1_eq, hcap, show S - 1 = (S - 2) + 1 by omega,
        List.replicate_succ, List.tail_cons]
    have hrem2 : evalSubst t1 (dropBits (q' + 1) (.param 1)) (env2 u v) = r₁₀ := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 1) = r₁₀
      rw [hv₀, ← pspaceUnary_length q', List.drop_left]
    have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) = r₁₀.drop 2 := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 3) = r₁₀.drop 2
      rw [hv₀, show q' + 3 = (pspaceUnary q').length + 2 by simp, drop_add_drop, List.drop_left]
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, boolOfWord_startsWithConst,
      hw2] at hrest
    rcases hrest with ⟨⟨w₂_tail, hw2_tail⟩, hbody⟩
    rw [boolOfWord_caseSym, hrem2] at hbody
    cases hd : SATTimeSpaceTradeoff.decSym r₁₀ with
    | none => rw [hd] at hbody; cases hbody
    | some p0 =>
        rcases p0 with ⟨cur₂, r₁₀'⟩
        have hr10_eq : r₁₀ = SATTimeSpaceTradeoff.encSym cur₂ ++ r₁₀' :=
          decSym_eq_some_imp hd
        have hw2' : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) =
            SATTimeSpaceTradeoff.encSym cur₁ ++ w₂_tail := by
          rw [hw2, hw2_tail]
        have hcase_eq : (match cur₂ with
            | none => boolOfWord (evalSubst t1 (rightArmForSym repSDrv
                (dropBits (q₁ + 3) (.param 0)) (dropBits (q' + 3) (.param 1))
                (.tail (.tier1 capDrv)) none) (env2 u v))
            | some false => boolOfWord (evalSubst t1 (rightArmForSym repSDrv
                (dropBits (q₁ + 3) (.param 0)) (dropBits (q' + 3) (.param 1))
                (.tail (.tier1 capDrv)) (some false)) (env2 u v))
            | some true => boolOfWord (evalSubst t1 (rightArmForSym repSDrv
                (dropBits (q₁ + 3) (.param 0)) (dropBits (q' + 3) (.param 1))
                (.tail (.tier1 capDrv)) (some true)) (env2 u v))) =
            true := by
          rcases cur₂ with _ | ⟨_ | _⟩ <;> simpa [hd] using hbody
        have hright : ∃ l₁ r₁ ru rv, l₁.length + r₁.tail.length ≤ S - 2 ∧
            r₁.head?.getD none = cur₂ ∧
            w₁ = SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru ∧
            w₂_tail = SATTimeSpaceTradeoff.encSymList l₁ ++
              SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv := by
          rcases cur₂ with _ | ⟨_ | _⟩
          · exact (boolOfWord_rightArmForSym t1 repSDrv hS (by omega : S - 2 < S) cur₁ none
              _ _ _ (env2 u v) hw1 hw2' hcapT).mp hcase_eq
          · exact (boolOfWord_rightArmForSym t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some false)
              _ _ _ (env2 u v) hw1 hw2' hcapT).mp hcase_eq
          · exact (boolOfWord_rightArmForSym t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some true)
              _ _ _ (env2 u v) hw1 hw2' hcapT).mp hcase_eq
        rcases hright with ⟨l₁, r₁, ru, rv, hlen, hcur, hw1', hw2''⟩
        have hr10'_eq : r₁₀.drop 2 = r₁₀' := by
          rw [hr10_eq, ← SATTimeSpaceTradeoff.encSym_length cur₂, List.drop_left]
        refine ⟨l₁, r₁, ru, rv, ?_, ?_, hw1', ?_⟩
        · unfold SATTimeSpaceTradeoff.SpaceBounded; dsimp only
          cases r₁ <;> simp at hlen ⊢ <;> omega
        · unfold SATTimeSpaceTradeoff.SpaceBounded
          simp only [List.length_cons]
          omega
        · rw [hv₀, hr10_eq, ← hr10'_eq, hw2_tail, hw2'', hcur]
          simp [SATTimeSpaceTradeoff.encSymList, List.flatMap_cons, List.append_assoc]
  · rintro ⟨l₁, r₁, ru, rv, _, hsb2, hw1', hv'⟩
    unfold SATTimeSpaceTradeoff.SpaceBounded at hsb2
    simp only [List.length_cons] at hsb2
    have h2S : 2 ≤ S := by omega
    have hcapNe : boolOfWord (List.replicate (S - 1) true) = true := by
      rw [show S - 1 = (S - 2) + 1 by omega, List.replicate_succ]; rfl
    have hcapT : evalSubst t1 (.tail (.tier1 capDrv)) (env2 u v) = List.replicate (S - 2) true := by
      rw [evalSubst_tail_eq, evalSubst_tier1_eq, hcap, show S - 1 = (S - 2) + 1 by omega,
        List.replicate_succ, List.tail_cons]
    have hv₀ : v = pspaceUnary q' ++ (SATTimeSpaceTradeoff.encSym (r₁.head?.getD none) ++
        (SATTimeSpaceTradeoff.encSymList (cur₁ :: l₁) ++
          SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv)) := by
      simpa [List.append_assoc] using hv'
    refine ⟨⟨_, hv₀⟩, ?_⟩
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, evalSubst_tier1_eq, hcap]
    refine ⟨hcapNe, ?_⟩
    have hrem2 : evalSubst t1 (dropBits (q' + 1) (.param 1)) (env2 u v) =
        SATTimeSpaceTradeoff.encSym (r₁.head?.getD none) ++
          (SATTimeSpaceTradeoff.encSymList (cur₁ :: l₁) ++
            SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv) := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 1) = _
      rw [hv₀, ← pspaceUnary_length q', List.drop_left]
    have hw2 : evalSubst t1 (dropBits (q' + 3) (.param 1)) (env2 u v) =
        SATTimeSpaceTradeoff.encSym cur₁ ++ (SATTimeSpaceTradeoff.encSymList l₁ ++
          SATTimeSpaceTradeoff.encSymList r₁.tail ++ rv) := by
      rw [evalSubst_dropBits, evalSubst_param_eq]
      change v.drop (q' + 3) = _
      rw [hv₀, show q' + 3 = (pspaceUnary q' ++ SATTimeSpaceTradeoff.encSym (r₁.head?.getD none)).length
        by simp [pspaceUnary_length, SATTimeSpaceTradeoff.encSym_length],
        ← List.append_assoc, List.drop_left]
      simp [SATTimeSpaceTradeoff.encSymList, List.flatMap_cons, List.append_assoc]
    rw [evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true, boolOfWord_startsWithConst,
      hw2]
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [boolOfWord_caseSym, hrem2, SATTimeSpaceTradeoff.decSym_encSym_append]
    have hrt : r₁.tail.length ≤ r₁.length := by cases r₁ <;> simp
    rcases hcur : r₁.head?.getD none with _ | ⟨_ | _⟩
    · exact (boolOfWord_rightArmForSym t1 repSDrv hS (by omega : S - 2 < S) cur₁ none
        _ _ _ (env2 u v) hw1 hw2 hcapT).mpr
        ⟨l₁, r₁, ru, rv, by omega, hcur, hw1', rfl⟩
    · exact (boolOfWord_rightArmForSym t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some false)
        _ _ _ (env2 u v) hw1 hw2 hcapT).mpr
        ⟨l₁, r₁, ru, rv, by omega, hcur, hw1', rfl⟩
    · exact (boolOfWord_rightArmForSym t1 repSDrv hS (by omega : S - 2 < S) cur₁ (some true)
        _ _ _ (env2 u v) hw1 hw2 hcapT).mpr
        ⟨l₁, r₁, ru, rv, by omega, hcur, hw1', rfl⟩

private theorem boolOfWord_stepOrEqProg (p : BinaryMachine.Program) (t1 : Fin 1 → Word)
    (repSDrv capDrv : TieredWordProg [1] 0) {S : Nat}
    (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hcap : evalTiered capDrv (toTier1Env t1) = List.replicate (S - 1) true)
    (hSpos : 1 ≤ S) (u v : Word) :
    boolOfWord (evalSubst t1 (stepOrEqProg p repSDrv capDrv) (env2 u v)) = true ↔
      ∃ c₁ c₂ ru rv, c₁.1 < p.length ∧ c₂.1 < p.length ∧
        SATTimeSpaceTradeoff.stepPadSpace p S 1 c₁ = some c₂ ∧
        u = encPSpaceCfg c₁ ++ ru ∧ v = encPSpaceCfg c₂ ++ rv := by
  have hu0 : env2 u v 0 = u := rfl
  rw [stepOrEqProg, boolOfWord_caseUnaryAux, evalSubst_param_eq, hu0]
  dsimp only
  constructor
  · intro hok
    cases hu_p : parsePspaceUnary u with
    | none => rw [hu_p] at hok; cases hok
    | some p0 =>
        rcases p0 with ⟨q₁, u₁⟩
        rw [hu_p] at hok
        dsimp only at hok
        split_ifs at hok with hq1'
        · have hq₁ : q₁ < p.length := by simpa using hq1'
          rw [List.getElem_map, List.getElem_range] at hok
          have hu_eq : u = pspaceUnary q₁ ++ u₁ := by
            clear hok; clear * - hu_p
            induction q₁ generalizing u with
            | zero =>
                cases u with
                | nil => cases hu_p
                | cons b tl =>
                    cases b <;> simp [parsePspaceUnary] at hu_p
                    exact congrArg (false :: ·) hu_p
            | succ q₁ ih =>
                cases u with
                | nil => cases hu_p
                | cons b tl =>
                    cases b with
                    | false => simp [parsePspaceUnary] at hu_p
                    | true =>
                        simp only [parsePspaceUnary, Option.map_eq_some_iff, Prod.mk.injEq] at hu_p
                        rcases hu_p with ⟨⟨a, r⟩, har, ha, hr⟩
                        injection ha with ha'
                        subst ha'; subst hr
                        have hih := ih tl har
                        simpa [pspaceUnary, List.replicate_succ] using congrArg (true :: ·) hih
          have hdrop1 : evalSubst t1 (dropBits (q₁ + 1) (.param 0)) (env2 u v) = u₁ := by
            rw [evalSubst_dropBits, evalSubst_param_eq]
            change u.drop (q₁ + 1) = u₁
            rw [hu_eq, ← pspaceUnary_length q₁, List.drop_left]
          rw [boolOfWord_caseSym, hdrop1] at hok
          cases hd : SATTimeSpaceTradeoff.decSym u₁ with
          | none => rw [hd] at hok; cases hok
          | some p1 =>
              rcases p1 with ⟨cur₁, w₁⟩
              have hu1_eq : u₁ = SATTimeSpaceTradeoff.encSym cur₁ ++ w₁ :=
                decSym_eq_some_imp hd
              have hu_full : u = pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁ ++ w₁ := by
                rw [hu_eq, hu1_eq, List.append_assoc]
              have harm : boolOfWord (evalSubst t1 (stepArmProg p repSDrv capDrv q₁ cur₁) (env2 u v)) =
                  true := by
                rcases cur₁ with _ | ⟨_ | _⟩ <;> simpa [hd] using hok
              have hq'lt := classifyStep_targetQ_lt p hq₁ cur₁
              unfold stepArmProg at harm
              cases hcl : classifyStep p q₁ cur₁ with
              | stay q' s' =>
                  rw [hcl] at harm hq'lt
                  have hs := (boolOfWord_stepStayArm t1 repSDrv capDrv hS hcap hSpos q₁ q' cur₁ s'
                    w₁ u v hu_full).mp harm
                  rcases hs with ⟨l₁, r₁, ru, rv, hsb, hw1', hv'⟩
                  let c₁ : BinaryMachine.Config := (q₁, (l₁, cur₁, r₁))
                  let c₂ : BinaryMachine.Config := (q', (l₁, s', r₁))
                  have hstepPad : SATTimeSpaceTradeoff.stepPad p c₁ = c₂ :=
                    (classifyStep_stepPad_iff p c₁ c₂).mpr
                      (by dsimp only [c₁, c₂]; rw [hcl]; exact ⟨rfl, rfl, rfl, rfl⟩)
                  have hsb2 : SATTimeSpaceTradeoff.SpaceBounded S c₂ := hsb
                  have hpad1 : SATTimeSpaceTradeoff.stepPadSpace p S 1 c₁ = some c₂ :=
                    (stepPadSpace_one_iff p S c₁ c₂).mpr ⟨hsb, hsb2, hstepPad⟩
                  refine ⟨c₁, c₂, ru, rv, hq₁, hq'lt, hpad1, ?_, ?_⟩
                  · rw [hu_full, hw1']; simp [encPSpaceCfg, c₁, List.append_assoc]
                  · rw [hv']; simp [encPSpaceCfg, c₂, List.append_assoc]
              | moveLeft q' =>
                  rw [hcl] at harm hq'lt
                  have hs := (boolOfWord_stepLeftArm t1 repSDrv capDrv hS hcap hSpos q₁ q' cur₁
                    w₁ u v hu_full).mp harm
                  rcases hs with ⟨l₁, r₁, ru, rv, hsb1, hsb2, hw1', hv'⟩
                  let c₁ : BinaryMachine.Config := (q₁, (l₁, cur₁, r₁))
                  let c₂ : BinaryMachine.Config := (q', (l₁.tail, l₁.head?.getD none, cur₁ :: r₁))
                  have hstepPad : SATTimeSpaceTradeoff.stepPad p c₁ = c₂ :=
                    (classifyStep_stepPad_iff p c₁ c₂).mpr
                      (by dsimp only [c₁, c₂]; rw [hcl]; exact ⟨rfl, rfl, rfl, rfl⟩)
                  have hpad1 : SATTimeSpaceTradeoff.stepPadSpace p S 1 c₁ = some c₂ :=
                    (stepPadSpace_one_iff p S c₁ c₂).mpr ⟨hsb1, hsb2, hstepPad⟩
                  refine ⟨c₁, c₂, ru, rv, hq₁, hq'lt, hpad1, ?_, ?_⟩
                  · rw [hu_full, hw1']; simp [encPSpaceCfg, c₁, List.append_assoc]
                  · rw [hv']; simp [encPSpaceCfg, c₂, List.append_assoc]
              | moveRight q' =>
                  rw [hcl] at harm hq'lt
                  have hs := (boolOfWord_stepRightArm t1 repSDrv capDrv hS hcap hSpos q₁ q' cur₁
                    w₁ u v hu_full).mp harm
                  rcases hs with ⟨l₁, r₁, ru, rv, hsb1, hsb2, hw1', hv'⟩
                  let c₁ : BinaryMachine.Config := (q₁, (l₁, cur₁, r₁))
                  let c₂ : BinaryMachine.Config := (q', (cur₁ :: l₁, r₁.head?.getD none, r₁.tail))
                  have hstepPad : SATTimeSpaceTradeoff.stepPad p c₁ = c₂ :=
                    (classifyStep_stepPad_iff p c₁ c₂).mpr
                      (by dsimp only [c₁, c₂]; rw [hcl]; exact ⟨rfl, rfl, rfl, rfl⟩)
                  have hpad1 : SATTimeSpaceTradeoff.stepPadSpace p S 1 c₁ = some c₂ :=
                    (stepPadSpace_one_iff p S c₁ c₂).mpr ⟨hsb1, hsb2, hstepPad⟩
                  refine ⟨c₁, c₂, ru, rv, hq₁, hq'lt, hpad1, ?_, ?_⟩
                  · rw [hu_full, hw1']; simp [encPSpaceCfg, c₁, List.append_assoc]
                  · rw [hv']; simp [encPSpaceCfg, c₂, List.append_assoc]
  · rintro ⟨c₁, c₂, ru, rv, hq₁, _, hpad1, hu, hv⟩
    rcases (stepPadSpace_one_iff p S c₁ c₂).mp hpad1 with ⟨hsb1, hsb2, hstepPad⟩
    rcases c₁ with ⟨q₁, ⟨l₁, cur₁, r₁⟩⟩
    rcases c₂ with ⟨q₂, ⟨l₂, cur₂, r₂⟩⟩
    dsimp only at hq₁
    have hparse : parsePspaceUnary u = some (q₁, SATTimeSpaceTradeoff.encSym cur₁ ++
        SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru) := by
      rw [hu]; simp [encPSpaceCfg, List.append_assoc]
    rw [hparse]
    dsimp only
    split_ifs with hq1'
    · rw [List.getElem_map, List.getElem_range]
      have hu_full : u = pspaceUnary q₁ ++ SATTimeSpaceTradeoff.encSym cur₁ ++
          (SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru) := by
        rw [hu]; simp [encPSpaceCfg, List.append_assoc]
      have hdrop1 : evalSubst t1 (dropBits (q₁ + 1) (.param 0)) (env2 u v) =
          SATTimeSpaceTradeoff.encSym cur₁ ++
            (SATTimeSpaceTradeoff.encSymList l₁ ++ SATTimeSpaceTradeoff.encSymList r₁ ++ ru) := by
        rw [evalSubst_dropBits, evalSubst_param_eq]
        change u.drop (q₁ + 1) = _
        rw [hu_full, List.append_assoc, ← pspaceUnary_length q₁, List.drop_left]
      rw [boolOfWord_caseSym, hdrop1, SATTimeSpaceTradeoff.decSym_encSym_append]
      have hmatch : boolOfWord (evalSubst t1 (stepArmProg p repSDrv capDrv q₁ cur₁) (env2 u v)) =
          true := by
        have hcl_iff := (classifyStep_stepPad_iff p (q₁, (l₁, cur₁, r₁)) (q₂, (l₂, cur₂, r₂))).mp hstepPad
        unfold stepArmProg
        cases hcl : classifyStep p q₁ cur₁ with
        | stay q' s' =>
            rw [hcl] at hcl_iff
            rcases hcl_iff with ⟨rfl, rfl, rfl, rfl⟩
            exact (boolOfWord_stepStayArm t1 repSDrv capDrv hS hcap hSpos q₁ q₂ cur₁ cur₂
              _ u v hu_full).mpr ⟨l₂, r₂, ru, rv, hsb1, rfl, by
                rw [hv]; simp [encPSpaceCfg, List.append_assoc]⟩
        | moveLeft q' =>
            rw [hcl] at hcl_iff
            rcases hcl_iff with ⟨rfl, rfl, rfl, rfl⟩
            exact (boolOfWord_stepLeftArm t1 repSDrv capDrv hS hcap hSpos q₁ q₂ cur₁
              _ u v hu_full).mpr ⟨l₁, r₁, ru, rv, hsb1, hsb2, rfl, by
                rw [hv]; simp [encPSpaceCfg, List.append_assoc]⟩
        | moveRight q' =>
            rw [hcl] at hcl_iff
            rcases hcl_iff with ⟨rfl, rfl, rfl, rfl⟩
            exact (boolOfWord_stepRightArm t1 repSDrv capDrv hS hcap hSpos q₁ q₂ cur₁
              _ u v hu_full).mpr ⟨l₁, r₁, ru, rv, hsb1, hsb2, rfl, by
                rw [hv]; simp [encPSpaceCfg, List.append_assoc]⟩
      rcases cur₁ with _ | ⟨_ | _⟩ <;> exact hmatch
    · exfalso; exact hq1' (by simpa using hq₁)

private theorem parsePspaceUnary_eq_some_iff (q : Nat) (u rem : Word) :
    parsePspaceUnary u = some (q, rem) ↔ u = pspaceUnary q ++ rem := by
  constructor
  · intro h
    induction q generalizing u with
    | zero =>
        cases u with
        | nil => cases h
        | cons b tl =>
            cases b <;> simp [parsePspaceUnary] at h
            exact congrArg (false :: ·) h
    | succ q ih =>
        cases u with
        | nil => cases h
        | cons b tl =>
            cases b with
            | false => simp [parsePspaceUnary] at h
            | true =>
                simp only [parsePspaceUnary, Option.map_eq_some_iff, Prod.mk.injEq] at h
                rcases h with ⟨⟨a, r⟩, har, ha, hr⟩
                injection ha with ha'
                subst ha'; subst hr
                have hih := ih tl har
                simpa [pspaceUnary, List.replicate_succ] using congrArg (true :: ·) hih
  · intro hu
    rw [hu, parsePspaceUnary_append]

private def env1 (v : Word) : Fin 1 → Word := Fin.cons v Fin.elim0

private def env3 (u v acc : Word) : Fin 3 → Word :=
  Fin.cons u (Fin.cons v (Fin.cons acc Fin.elim0))

private def symBoolFlag (b : Bool) {m n : Nat} : TieredSubstProg m n :=
  if b then substConstTrue else substConstFalse

private theorem boolOfWord_symBoolFlag {m n : Nat} (b : Bool) (t1 : Fin m → Word) (t0 : Fin n → Word) :
    boolOfWord (evalSubst t1 (symBoolFlag b) t0) = b := by
  cases b <;> simp [symBoolFlag]

private def isAcceptingProg (p : BinaryMachine.Program) : TieredSubstProg 1 1 :=
  caseUnaryAux (.param 0) ((List.range p.length).map fun q =>
    caseSym (dropBits (q + 1) (.param 0))
      (symBoolFlag (BinaryMachine.haltOutput p (q, ([], none, [])) == some true))
      (symBoolFlag (BinaryMachine.haltOutput p (q, ([], some false, [])) == some true))
      (symBoolFlag (BinaryMachine.haltOutput p (q, ([], some true, [])) == some true)))

private theorem haltOutput_tape_indep (p : BinaryMachine.Program) (q : Nat)
    (l₁ r₁ l₂ r₂ : List BinaryMachine.Symbol) (cur : BinaryMachine.Symbol) :
    BinaryMachine.haltOutput p (q, (l₁, cur, r₁)) =
      BinaryMachine.haltOutput p (q, (l₂, cur, r₂)) := rfl

private theorem boolOfWord_isAcceptingProg (p : BinaryMachine.Program) (t1 : Fin 1 → Word) (v : Word) :
    boolOfWord (evalSubst t1 (isAcceptingProg p) (env1 v)) = true ↔
      ∃ q cur rem, q < p.length ∧
        BinaryMachine.haltOutput p (q, ([], cur, [])) = some true ∧
        v = pspaceUnary q ++ SATTimeSpaceTradeoff.encSym cur ++ rem := by
  have hv0 : env1 v 0 = v := rfl
  rw [isAcceptingProg, boolOfWord_caseUnaryAux, evalSubst_param_eq, hv0]
  constructor
  · intro hok
    cases hv_p : parsePspaceUnary v with
    | none => rw [hv_p] at hok; cases hok
    | some p0 =>
        rcases p0 with ⟨q, v₁⟩
        rw [hv_p] at hok
        dsimp only at hok
        split_ifs at hok with hq'
        · have hq : q < p.length := by simpa using hq'
          rw [List.getElem_map, List.getElem_range] at hok
          have hv_eq : v = pspaceUnary q ++ v₁ := (parsePspaceUnary_eq_some_iff q v v₁).mp hv_p
          have hdrop : evalSubst t1 (dropBits (q + 1) (.param 0)) (env1 v) = v₁ := by
            rw [evalSubst_dropBits, evalSubst_param_eq, hv0, hv_eq, ← pspaceUnary_length q,
              List.drop_left]
          rw [boolOfWord_caseSym, hdrop] at hok
          cases hd : SATTimeSpaceTradeoff.decSym v₁ with
          | none => rw [hd] at hok; cases hok
          | some p1 =>
              rcases p1 with ⟨cur, rem⟩
              have hv1_eq : v₁ = SATTimeSpaceTradeoff.encSym cur ++ rem := decSym_eq_some_imp hd
              have hflag : (BinaryMachine.haltOutput p (q, ([], cur, [])) == some true) = true := by
                rcases cur with _ | ⟨_ | _⟩ <;> simpa [hd, boolOfWord_symBoolFlag] using hok
              refine ⟨q, cur, rem, hq, beq_iff_eq.mp hflag, ?_⟩
              rw [hv_eq, hv1_eq, List.append_assoc]
  · rintro ⟨q, cur, rem, hq, hho, hv_eq⟩
    have hv_p : parsePspaceUnary v = some (q, SATTimeSpaceTradeoff.encSym cur ++ rem) := by
      rw [parsePspaceUnary_eq_some_iff, hv_eq, List.append_assoc]
    rw [hv_p]
    dsimp only
    split_ifs with hq'
    · rw [List.getElem_map, List.getElem_range]
      have hdrop : evalSubst t1 (dropBits (q + 1) (.param 0)) (env1 v) =
          SATTimeSpaceTradeoff.encSym cur ++ rem := by
        rw [evalSubst_dropBits, evalSubst_param_eq, hv0, hv_eq, List.append_assoc,
          ← pspaceUnary_length q, List.drop_left]
      rw [boolOfWord_caseSym, hdrop, SATTimeSpaceTradeoff.decSym_encSym_append]
      rcases cur with _ | ⟨_ | _⟩ <;> simp [hho, boolOfWord_symBoolFlag]
    · exfalso; exact hq' (by simpa using hq)

private abbrev recOut0 {m n : Nat} : TieredSubstProg m (n + 2) :=
  .param ⟨0, Nat.zero_lt_succ _⟩

private abbrev recOut1 {m n : Nat} : TieredSubstProg m (n + 2) :=
  .param ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩

private theorem evalSubst_recOut0 {m n : Nat} (t1 : Fin m → Word) (a b : Word) (t0 : Fin n → Word) :
    evalSubst t1 (recOut0 (m := m) (n := n)) (cons2Env a b t0) = a := by
  rw [evalSubst_param_eq]; rfl

private theorem evalSubst_recOut1 {m n : Nat} (t1 : Fin m → Word) (a b : Word) (t0 : Fin n → Word) :
    evalSubst t1 (recOut1 (m := m) (n := n)) (cons2Env a b t0) = b := by
  rw [evalSubst_param_eq]; rfl

private def savitchReachProg (p : BinaryMachine.Program)
    (savitchDrv repSDrv capDrv : TieredWordProg [1] 0) : TieredSubstProg 1 3 :=
  .substRec savitchDrv
    (.comp (stepOrEqProg p repSDrv capDrv) (.vcons (.param 0) (.vcons (.param 1) (.vnil 3))))
    (.vcons (.param 0) (.vcons (.param 2) (.vcons (.nil 3) (.vnil 3))))
    (.vcons (.param 0) (.vcons (.param 1) (.vcons (.cons0 (.param 2)) (.vnil 3))))
    (.vcons (.param 2) (.vcons (.param 1) (.vcons (.nil 3) (.vnil 3))))
    (.vcons (.param 0) (.vcons (.param 1) (.vcons (.cons1 (.param 2)) (.vnil 3))))
    (substBoolAnd recOut0 recOut1)
    (substBoolOr recOut0 recOut1)

private def savitchBlocks (L d : Nat) : Word :=
  (List.replicate d (List.replicate L true ++ [false])).flatten

private theorem evalSubstVec_savitch_sub0f (t1 : Fin 1 → Word) (u v acc : Word) :
    evalSubstVec t1 (.vcons (.param 0) (.vcons (.param 2) (.vcons (.nil 3) (.vnil 3))))
      (env3 u v acc) = env3 u acc [] := by
  simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_nil_eq, evalSubst_param_eq]
  rfl

private theorem evalSubstVec_savitch_sub1f (t1 : Fin 1 → Word) (u v acc : Word) :
    evalSubstVec t1 (.vcons (.param 2) (.vcons (.param 1) (.vcons (.nil 3) (.vnil 3))))
      (env3 u v acc) = env3 acc v [] := by
  simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_nil_eq, evalSubst_param_eq]
  rfl

private theorem evalSubstVec_savitch_sub0t (t1 : Fin 1 → Word) (u v acc : Word) :
    evalSubstVec t1 (.vcons (.param 0) (.vcons (.param 1) (.vcons (.cons0 (.param 2)) (.vnil 3))))
      (env3 u v acc) = env3 u v (false :: acc) := by
  simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_cons0_eq, evalSubst_param_eq]
  rfl

private theorem evalSubstVec_savitch_sub1t (t1 : Fin 1 → Word) (u v acc : Word) :
    evalSubstVec t1 (.vcons (.param 0) (.vcons (.param 1) (.vcons (.cons1 (.param 2)) (.vnil 3))))
      (env3 u v acc) = env3 u v (true :: acc) := by
  simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_cons1_eq, evalSubst_param_eq]
  rfl

private theorem boolOfWord_repTrue_quant {m n : Nat} (t1 : Fin m → Word)
    (drv : TieredWordProg (List.replicate m 1) 0) (base : TieredSubstProg m n)
    (sub0f sub0t sub1f sub1t : SubstArgVec m n n)
    (step0 : TieredSubstProg m (n + 2))
    (mkEnv : Word → Fin n → Word)
    (h0t : ∀ acc, evalSubstVec t1 sub0t (mkEnv acc) = mkEnv (false :: acc))
    (h1t : ∀ acc, evalSubstVec t1 sub1t (mkEnv acc) = mkEnv (true :: acc)) :
    ∀ (k : Nat) (ws acc : Word),
      boolOfWord (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0
        (substBoolOr recOut0 recOut1)
        (List.replicate k true ++ ws) (mkEnv acc)) = true ↔
        ∃ mW : Word, mW.length = k ∧
          boolOfWord (evalSubstRec t1 drv base sub0f sub0t sub1f sub1t step0
            (substBoolOr recOut0 recOut1)
            ws (mkEnv (mW ++ acc))) = true
  | 0, ws, acc => by
      simp only [List.replicate_zero, List.nil_append]
      exact ⟨fun h => ⟨[], rfl, h⟩, by rintro ⟨mW, hmW, h⟩; cases mW <;> simp_all⟩
  | k + 1, ws, acc => by
      simp only [List.replicate_succ, List.cons_append]
      rw [evalSubstRec_true_eq, evalSubst_boolOr, boolOfWord_singleton, Bool.or_eq_true,
        evalSubst_recOut0, evalSubst_recOut1, h0t, h1t,
        boolOfWord_repTrue_quant t1 drv base sub0f sub0t sub1f sub1t step0 mkEnv h0t h1t k ws,
        boolOfWord_repTrue_quant t1 drv base sub0f sub0t sub1f sub1t step0 mkEnv h0t h1t k ws]
      constructor
      · rintro (⟨mW, hmW, h⟩ | ⟨mW, hmW, h⟩)
        · exact ⟨mW ++ [false], by simp [hmW], by simpa [List.append_assoc] using h⟩
        · exact ⟨mW ++ [true], by simp [hmW], by simpa [List.append_assoc] using h⟩
      · rintro ⟨mW, hmW, h⟩
        cases hr : mW.reverse with
        | nil =>
            have : mW = [] := List.reverse_eq_nil_iff.mp hr
            subst this; simp at hmW
        | cons b tl =>
            have hm_eq : mW = tl.reverse ++ [b] := by
              rw [← List.reverse_reverse mW, hr, List.reverse_cons]
            have htl : tl.reverse.length = k := by
              have hl := congrArg List.length hm_eq
              rw [List.length_append, List.length_singleton, List.length_reverse, hmW] at hl
              rw [List.length_reverse]
              omega
            rw [hm_eq, List.append_assoc] at h
            cases b
            · exact Or.inl ⟨tl.reverse, htl, h⟩
            · exact Or.inr ⟨tl.reverse, htl, h⟩

private theorem boolOfWord_savitchReachProg (p : BinaryMachine.Program) (t1 : Fin 1 → Word)
    (savitchDrv repSDrv capDrv : TieredWordProg [1] 0) {S : Nat}
    (hpPos : 0 < p.length)
    (hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true)
    (hcap : evalTiered capDrv (toTier1Env t1) = List.replicate (S - 1) true)
    (hSpos : 1 ≤ S) :
    ∀ (d : Nat) (u v : Word),
      let L := p.length + 2 * S + 5
      boolOfWord (evalSubstRec t1 savitchDrv
        (.comp (stepOrEqProg p repSDrv capDrv) (.vcons (.param 0) (.vcons (.param 1) (.vnil 3))))
        (.vcons (.param 0) (.vcons (.param 2) (.vcons (.nil 3) (.vnil 3))))
        (.vcons (.param 0) (.vcons (.param 1) (.vcons (.cons0 (.param 2)) (.vnil 3))))
        (.vcons (.param 2) (.vcons (.param 1) (.vcons (.nil 3) (.vnil 3))))
        (.vcons (.param 0) (.vcons (.param 1) (.vcons (.cons1 (.param 2)) (.vnil 3))))
        (substBoolAnd recOut0 recOut1)
        (substBoolOr recOut0 recOut1)
        (savitchBlocks L d) (env3 u v [])) = true ↔
        ∃ c₁ c₂ ru rv, c₁.1 < p.length ∧ c₂.1 < p.length ∧
          SATTimeSpaceTradeoff.stepPadSpace p S (2 ^ d) c₁ = some c₂ ∧
          u = encPSpaceCfg c₁ ++ ru ∧ v = encPSpaceCfg c₂ ++ rv
  | 0, u, v => by
      dsimp only [savitchBlocks]
      rw [List.replicate_zero, List.flatten_nil, evalSubstRec_nil_eq, evalSubst_comp_eq]
      have harg : evalSubstVec t1 (.vcons (.param (m := 1) (n := 3) 0) (.vcons (.param 1) (.vnil 3)))
          (env3 u v []) = env2 u v := by
        simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_param_eq]
        rfl
      rw [harg, Nat.pow_zero]
      exact boolOfWord_stepOrEqProg p t1 repSDrv capDrv hS hcap hSpos u v
  | d + 1, u, v => by
      dsimp only
      set L := p.length + 2 * S + 5
      have hblk : savitchBlocks L (d + 1) = List.replicate L true ++ (false :: savitchBlocks L d) := by
        simp [savitchBlocks, List.replicate_succ, List.append_assoc]
      rw [hblk, boolOfWord_repTrue_quant t1 savitchDrv _ _ _ _ _ _ (fun acc => env3 u v acc)
        (evalSubstVec_savitch_sub0t t1 u v) (evalSubstVec_savitch_sub1t t1 u v)]
      have ih := boolOfWord_savitchReachProg p t1 savitchDrv repSDrv capDrv hpPos hS hcap hSpos d
      constructor
      · rintro ⟨mW, hmW, hstep⟩
        rw [List.append_nil, evalSubstRec_false_eq, evalSubst_boolAnd, boolOfWord_singleton,
          Bool.and_eq_true, evalSubstVec_savitch_sub0f, evalSubstVec_savitch_sub1f,
          evalSubst_param_eq, evalSubst_param_eq] at hstep
        rcases (ih u mW).mp hstep.1 with ⟨c₁, mid₁, ru, rm₁, hq1, _, hpad1, hu, hm1⟩
        rcases (ih mW v).mp hstep.2 with ⟨mid₂, c₂, rm₂, rv, _, hq2, hpad2, hm2, hv⟩
        have hmid_eq : mid₁ = mid₂ := by
          have hd1 := decPSpaceCfg_encPSpaceCfg_append mid₁ rm₁
          have hd2 := decPSpaceCfg_encPSpaceCfg_append mid₂ rm₂
          rw [← hm1, hm2] at hd1
          rw [hd1] at hd2
          exact (Prod.mk.inj (Option.some.inj hd2)).1
        subst hmid_eq
        have hpad := (stepPadSpace_pow2_succ p S d c₁ c₂).mpr
          ⟨mid₁, (SATTimeSpaceTradeoff.stepPadSpace_implies_spaceBounded_endpoints p S (2 ^ d) hpad1).2,
            hpad1, hpad2⟩
        exact ⟨c₁, c₂, ru, rv, hq1, hq2, hpad, hu, hv⟩
      · rintro ⟨c₁, c₂, ru, rv, hq1, hq2, hpad, hu, hv⟩
        rcases (stepPadSpace_pow2_succ p S d c₁ c₂).mp hpad with ⟨mid, hsbM, hleft, hright⟩
        obtain ⟨_, _, hexL, _⟩ := SATTimeSpaceTradeoff.stepPadSpace_implies_executes_le p S (2 ^ d) hleft
        have hqM : mid.1 < p.length := executes_lt_prog_len p hpPos hq1 hexL
        have hlenM : (encPSpaceCfg mid).length < L := encPSpaceCfg_length_lt hqM hsbM
        let mW := encPSpaceCfg mid ++ List.replicate (L - (encPSpaceCfg mid).length) false
        refine ⟨mW, by simp [mW]; omega, ?_⟩
        rw [List.append_nil, evalSubstRec_false_eq, evalSubst_boolAnd, boolOfWord_singleton,
          Bool.and_eq_true, evalSubstVec_savitch_sub0f, evalSubstVec_savitch_sub1f,
          evalSubst_param_eq, evalSubst_param_eq]
        exact ⟨(ih u mW).mpr ⟨c₁, mid, ru, List.replicate (L - (encPSpaceCfg mid).length) false,
            hq1, hqM, hleft, hu, rfl⟩,
          (ih mW v).mpr ⟨mid, c₂, List.replicate (L - (encPSpaceCfg mid).length) false, rv,
            hqM, hq2, hright, rfl, hv⟩⟩

private def acceptReachProg (p : BinaryMachine.Program)
    (lCfgDrv savitchDrv repSDrv capDrv : TieredWordProg [1] 0) : TieredSubstProg 1 2 :=
  .substRec lCfgDrv
    (substBoolAnd
      (.comp (isAcceptingProg p) (.vcons (.param 1) (.vnil 2)))
      (.comp (savitchReachProg p savitchDrv repSDrv capDrv)
        (.vcons (.param 0) (.vcons (.param 1) (.vcons (.nil 2) (.vnil 2))))))
    (.vcons (.param 0) (.vcons (.param 1) (.vnil 2)))
    (.vcons (.param 0) (.vcons (.cons0 (.param 1)) (.vnil 2)))
    (.vcons (.param 0) (.vcons (.param 1) (.vnil 2)))
    (.vcons (.param 0) (.vcons (.cons1 (.param 1)) (.vnil 2)))
    substConstFalse
    (substBoolOr recOut0 recOut1)

/-- Closed `TieredSubstProg 1 0` Savitch decider compiled from a `BMPSpaceWitness` specification. -/
def pspaceDeciderProg (p : BinaryMachine.Program)
    (lCfgDrv savitchDrv repSDrv capDrv initDrv : TieredWordProg [1] 0) : TieredSubstProg 1 0 :=
  .comp (acceptReachProg p lCfgDrv savitchDrv repSDrv capDrv)
    (.vcons (.tier1 initDrv) (.vcons (.nil 0) (.vnil 0)))

/-- **Leivant–Marion Savitch Completeness (`bm_pspace_to_tieredSubstRec`):**
Every `BinaryMachine` polynomial-space language `InBM_PSPACE L` is decided by a closed
`TieredSubstProg 1 0` program (`InTieredSubstPSpace L`). -/
theorem bm_pspace_to_tieredSubstRec {L : Word → Bool} (hL : InBM_PSPACE L) :
    InTieredSubstPSpace L := by
  obtain ⟨w⟩ := hL
  obtain ⟨_, _, finalEmpty, _, _, _, hhoEmpty⟩ := w.spec []
  have hpPos : 0 < w.prog.length := Nat.zero_lt_of_lt (haltOutput_lt_prog_len hhoEmpty)
  let c := w.spaceCoeff
  let d := w.spaceDeg
  let tC := w.timeCoeff
  obtain ⟨lCfgDrv, hlCfg⟩ := tier1OfCorePoly _ (core_lCfgDrv w.prog.length c d)
  obtain ⟨savDrv, hSav⟩ := tier1OfCorePoly _ (core_savitchDrv w.prog.length c d tC)
  obtain ⟨repSDrv, hRepS⟩ := tier1OfCorePoly _ (core_repTrue_len c d)
  obtain ⟨capDrv, hCap⟩ := tier1OfCorePoly _ (core_capDrv c d)
  obtain ⟨initDrv, hInit⟩ := tier1OfCorePoly _ core_pspaceInitCfg
  refine ⟨pspaceDeciderProg w.prog lCfgDrv savDrv repSDrv capDrv initDrv, fun x => ?_⟩
  let t1 : Fin 1 → Word := fun _ => x
  let S := c * (x.length + 1) ^ d + x.length + 1
  let Llen := w.prog.length + 2 * S + 5
  let D := max tC 1 * S
  have hSpos : 1 ≤ S := by dsimp only [S]; omega
  have hS : evalTiered repSDrv (toTier1Env t1) = List.replicate S true := hRepS x
  have hcap : evalTiered capDrv (toTier1Env t1) = List.replicate (S - 1) true := by
    have := hCap x
    simpa [S, show c * (x.length + 1) ^ d + x.length + 1 - 1 = c * (x.length + 1) ^ d + x.length by omega]
      using this
  have hlCfgX : evalTiered lCfgDrv (toTier1Env t1) = List.replicate Llen true := by
    simpa [S, Llen] using hlCfg x
  have hSavX : evalTiered savDrv (toTier1Env t1) = savitchBlocks Llen D := by
    simpa [S, Llen, D, savitchBlocks] using hSav x
  have hInitX : evalTiered initDrv (toTier1Env t1) = encPSpaceCfg (BinaryMachine.initial x) := hInit x
  apply Bool.eq_iff_iff.mpr
  have hwb := bm_pspace_witness_iff_stepPadSpace w x
  dsimp only [S, D] at hwb
  rw [hwb]
  rw [pspaceDeciderProg, evalSubst_comp_eq]
  have hargs : evalSubstVec t1 (.vcons (.tier1 initDrv) (.vcons (.nil 0) (.vnil 0))) Fin.elim0 =
      env2 (encPSpaceCfg (BinaryMachine.initial x)) [] := by
    simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_tier1_eq, evalSubst_nil_eq, hInitX]
    rfl
  rw [hargs, acceptReachProg, evalSubst_substRec_eq, hlCfgX]
  have h0t : ∀ acc, evalSubstVec t1
      (.vcons (.param (m := 1) (n := 2) 0) (.vcons (.cons0 (.param 1)) (.vnil 2)))
      (env2 (encPSpaceCfg (BinaryMachine.initial x)) acc) =
      env2 (encPSpaceCfg (BinaryMachine.initial x)) (false :: acc) := fun acc => by
    simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_cons0_eq, evalSubst_param_eq]
    rfl
  have h1t : ∀ acc, evalSubstVec t1
      (.vcons (.param (m := 1) (n := 2) 0) (.vcons (.cons1 (.param 1)) (.vnil 2)))
      (env2 (encPSpaceCfg (BinaryMachine.initial x)) acc) =
      env2 (encPSpaceCfg (BinaryMachine.initial x)) (true :: acc) := fun acc => by
    simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_cons1_eq, evalSubst_param_eq]
    rfl
  have hq := boolOfWord_repTrue_quant t1 lCfgDrv
    (substBoolAnd
      (.comp (isAcceptingProg w.prog) (.vcons (.param 1) (.vnil 2)))
      (.comp (savitchReachProg w.prog savDrv repSDrv capDrv)
        (.vcons (.param 0) (.vcons (.param 1) (.vcons (.nil 2) (.vnil 2))))))
    (.vcons (.param 0) (.vcons (.param 1) (.vnil 2)))
    (.vcons (.param 0) (.vcons (.cons0 (.param 1)) (.vnil 2)))
    (.vcons (.param 0) (.vcons (.param 1) (.vnil 2)))
    (.vcons (.param 0) (.vcons (.cons1 (.param 1)) (.vnil 2)))
    substConstFalse
    (fun acc => env2 (encPSpaceCfg (BinaryMachine.initial x)) acc)
    h0t h1t Llen [] []
  rw [List.append_nil] at hq
  rw [hq]
  simp only [List.append_nil]
  clear hq h0t h1t
  have hreach := boolOfWord_savitchReachProg w.prog t1 savDrv repSDrv capDrv hpPos hS hcap hSpos D
  constructor
  · rintro ⟨mW, hmW, hbase⟩
    rw [evalSubstRec_nil_eq, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
      evalSubst_comp_eq, evalSubst_comp_eq] at hbase
    have haccArg : evalSubstVec t1 (.vcons (.param 1) (.vnil 2))
        (env2 (encPSpaceCfg (BinaryMachine.initial x)) mW) = env1 mW := by
      simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_param_eq]; rfl
    have hsavArg : evalSubstVec t1 (.vcons (.param 0) (.vcons (.param 1) (.vcons (.nil 2) (.vnil 2))))
        (env2 (encPSpaceCfg (BinaryMachine.initial x)) mW) =
        env3 (encPSpaceCfg (BinaryMachine.initial x)) mW [] := by
      simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_nil_eq, evalSubst_param_eq]; rfl
    rw [haccArg, boolOfWord_isAcceptingProg] at hbase
    rw [hsavArg, savitchReachProg, evalSubst_substRec_eq, hSavX] at hbase
    rcases hbase with ⟨⟨q, cur, rem, _, hho, hm_eq⟩, hsav⟩
    rcases (hreach (encPSpaceCfg (BinaryMachine.initial x)) mW).mp hsav with
      ⟨c₁, final, ru, rm, _, hqF, hpad, hinit_eq, hm_final⟩
    have hc1 : c₁ = BinaryMachine.initial x := by
      have hd1 := decPSpaceCfg_encPSpaceCfg_append (BinaryMachine.initial x) []
      have hd2 := decPSpaceCfg_encPSpaceCfg_append c₁ ru
      rw [List.append_nil, hinit_eq] at hd1
      rw [hd1] at hd2
      exact (Prod.mk.inj (Option.some.inj hd2)).1.symm
    subst hc1
    have hsbF : SATTimeSpaceTradeoff.SpaceBounded S final :=
      (SATTimeSpaceTradeoff.stepPadSpace_implies_spaceBounded_endpoints w.prog S (2 ^ D) hpad).2
    have hparseM : parsePspaceUnary mW = some (final.1, SATTimeSpaceTradeoff.encSym final.2.2.1 ++
        (SATTimeSpaceTradeoff.encSymList final.2.1 ++ SATTimeSpaceTradeoff.encSymList final.2.2.2 ++ rm)) := by
      rw [hm_final]; simp [encPSpaceCfg, List.append_assoc]
    have hparseQ : parsePspaceUnary mW = some (q, SATTimeSpaceTradeoff.encSym cur ++ rem) := by
      rw [hm_eq, List.append_assoc, parsePspaceUnary_append]
    rw [hparseQ] at hparseM
    injection Option.some.inj hparseM with hq_eq hsym_eq
    have hdecSym := congrArg SATTimeSpaceTradeoff.decSym hsym_eq
    simp only [SATTimeSpaceTradeoff.decSym_encSym_append, Option.some.injEq, Prod.mk.injEq] at hdecSym
    have hhoF : BinaryMachine.haltOutput w.prog final = some true := by
      rcases final with ⟨fq, ⟨fl, fcur, fr⟩⟩
      dsimp only at hq_eq hdecSym
      rw [haltOutput_tape_indep w.prog fq fl fr [] [], ← hq_eq, ← hdecSym.1]
      exact hho
    exact ⟨final, hsbF, hqF, hhoF, hpad⟩
  · rintro ⟨final, hsbF, hqF, hhoF, hpad⟩
    have hlenF : (encPSpaceCfg final).length < Llen := encPSpaceCfg_length_lt hqF hsbF
    let trail := List.replicate (Llen - (encPSpaceCfg final).length) false
    let mW := encPSpaceCfg final ++ trail
    refine ⟨mW, by simp [mW, trail]; omega, ?_⟩
    rw [evalSubstRec_nil_eq, evalSubst_boolAnd, boolOfWord_singleton, Bool.and_eq_true,
      evalSubst_comp_eq, evalSubst_comp_eq]
    have haccArg : evalSubstVec t1 (.vcons (.param 1) (.vnil 2))
        (env2 (encPSpaceCfg (BinaryMachine.initial x)) mW) = env1 mW := by
      simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_param_eq]; rfl
    have hsavArg : evalSubstVec t1 (.vcons (.param 0) (.vcons (.param 1) (.vcons (.nil 2) (.vnil 2))))
        (env2 (encPSpaceCfg (BinaryMachine.initial x)) mW) =
        env3 (encPSpaceCfg (BinaryMachine.initial x)) mW [] := by
      simp only [evalSubstVec_vcons_eq, evalSubstVec_vnil_eq, evalSubst_nil_eq, evalSubst_param_eq]; rfl
    rw [haccArg, boolOfWord_isAcceptingProg, hsavArg, savitchReachProg, evalSubst_substRec_eq, hSavX]
    refine ⟨⟨final.1, final.2.2.1, SATTimeSpaceTradeoff.encSymList final.2.1 ++
        SATTimeSpaceTradeoff.encSymList final.2.2.2 ++ trail, hqF, ?_, ?_⟩, ?_⟩
    · rcases final with ⟨fq, ⟨fl, fcur, fr⟩⟩
      rw [haltOutput_tape_indep w.prog fq [] [] fl fr]
      exact hhoF
    · simp [mW, encPSpaceCfg, List.append_assoc]
    · have hinitQ : (BinaryMachine.initial x).1 < w.prog.length := hpPos
      exact (hreach (encPSpaceCfg (BinaryMachine.initial x)) mW).mpr
        ⟨BinaryMachine.initial x, final, [], trail, hinitQ, hqF, hpad, by simp, rfl⟩

/-- **Leivant–Marion Tiered `PSPACE` Characterization (`inBM_pspace_iff_tieredSubstRec`):**
A Boolean decision problem `L : Word → Bool` is decidable in deterministic polynomial space
(`InBM_PSPACE L`) if and only if it is computed by a closed `TieredSubstProg 1 0` program
(`InTieredSubstPSpace L`). -/
theorem inBM_pspace_iff_tieredSubstRec (L : Word → Bool) :
    InBM_PSPACE L ↔ InTieredSubstPSpace L :=
  ⟨bm_pspace_to_tieredSubstRec, tieredSubstRec_in_bm_pspace⟩

/-- **Containment of Predicative Tiered Word Recurrence (`inTieredWordComputable_implies_tieredSubstPSpace`):**
Every Boolean predicate decidable at any tier `k : Nat` of Leivant's stratified word recurrence
embeds cleanly into `TieredSubstProg 1 0` (`InTieredSubstPSpace`), placing `FP ⊆ PSPACE`. -/
theorem inTieredWordComputable_implies_tieredSubstPSpace {k : Nat} {L : Word → Bool}
    (hL : InTieredWordComputable k (fun x => [L x])) :
    InTieredSubstPSpace L := by
  have h1 : InTieredWordComputable 1 (fun x => [L x]) := by
    by_cases hk : k = 0
    · subst hk; exact inTieredWordComputable_mono (Nat.zero_le 1) hL
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hbm := (leivant_tiered_word_rec_iff_fp k hk1 (fun x => [L x])).1.mp hL
      exact bmPolyTimeFn_to_inTieredWordComputable_one hbm
  rcases h1 with ⟨p, _, hp⟩
  refine ⟨.tier1 p, fun x => ?_⟩
  have hpx : evalTiered p (toTier1Env (fun _ : Fin 1 => x)) = [L x] := hp x
  rw [evalSubst_tier1_eq]
  erw [hpx]
  rfl

/-- Predicative tiered word recurrence predicates are decidable in `InBM_PSPACE`. -/
theorem inTieredWordComputable_implies_inBM_PSPACE {k : Nat} {L : Word → Bool}
    (hL : InTieredWordComputable k (fun x => [L x])) :
    InBM_PSPACE L :=
  (inBM_pspace_iff_tieredSubstRec L).mpr (inTieredWordComputable_implies_tieredSubstPSpace hL)

/-- **Unified Leivant–Marion (1997) `PSPACE` Synthesis (`leivant_marion_pspace_synthesis`):**
Combines the machine-free characterization `InBM_PSPACE ↔ InTieredSubstPSpace`, the
1-Lipschitz polynomial length bound on simultaneous parameter substitution, and `FP ⊆ PSPACE`
containment for all `k`-tier predicative word recurrence predicates. -/
theorem leivant_marion_pspace_synthesis :
    (∀ L : Word → Bool, InBM_PSPACE L ↔ InTieredSubstPSpace L) ∧
    (∀ {m n : Nat} (e : TieredSubstProg m n),
      ∃ C D : Nat, ∀ (t1 : Fin m → Word) (t0 : Fin n → Word),
        (evalSubst t1 e t0).length ≤ C * (sumWordVec t1 + 1) ^ D + maxWordVec t0) ∧
    (∀ (k : Nat) (L : Word → Bool),
      InTieredWordComputable k (fun x => [L x]) → InTieredSubstPSpace L) :=
  ⟨inBM_pspace_iff_tieredSubstRec,
    fun e => let ⟨C, D, _, h⟩ := tieredSubstRec_poly_output_len e; ⟨C, D, h⟩,
    fun _ _ hL => inTieredWordComputable_implies_tieredSubstPSpace hL⟩

end SavitchCompleteness

end PNP.LeivantMarionTieredPSpace
