/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ConsFreeLogSpaceSimulation
import PNP.PolyTimeTransducerBridge

/-!
# Bottom-Up Memoization for First-Order `CONS`-Free Programs

This module proves that first-order `CONS`-free programs (`InConsFreeFO`) characterize
deterministic polynomial time (`ClockedAlternationCore.InBM_P` and `SecondOrderBoundedArith.InBM_P`),
formalizing Theorem 4 (`CF₁ = P`) of Neil D. Jones (*Journal of Functional Programming*
11(1):55–94, January 2001, `doi:10.1017/S0956796800003889`).

## Main Results

- **`consFreeFO_implies_inBM_P`**: Memoized bottom-up fixed-point evaluation of any `CFProg` over
  all suffix-valid call tuples runs in polynomial time (`CorePolyTimeFn`), yielding
  `InConsFreeFO L → ClockedAlternationCore.InBM_P L`.
- **`inBM_P_implies_consFreeFO`**: Any clocked polynomial-time `BinaryMachine.Program` is simulated
  via step-and-cell recursion on base-`n` suffix counters, yielding
  `ClockedAlternationCore.InBM_P L → InConsFreeFO L`.
- **`consFreeFO_iff_inBM_P`**: Unconditional characterization `InConsFreeFO L ↔ InBM_P L`.
-/

set_option autoImplicit false

namespace PNP.ConsFreePrograms

open PNP.ClockedAlternationCore hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge

/-! ## Section 1: Soundness (`InConsFreeFO → ClockedAlternationCore.InBM_P`) -/

private def encCFVal : (τ : CFBaseTy) → τ.denote → Word
  | .word, v => v
  | .bool, b => [b]

private def encCFEnv : {Γ : List CFBaseTy} → CFEnv Γ → Word
  | [], .nil => []
  | τ :: _, .cons v tl => pairWord (encCFVal τ v) (encCFEnv tl)

private theorem encCFVal_inj : ∀ (τ : CFBaseTy) (a b : τ.denote),
    encCFVal τ a = encCFVal τ b → a = b
  | .word, _, _, h => h
  | .bool, a, b, h => by simpa [encCFVal] using h

private theorem encCFEnv_inj : ∀ {Γ : List CFBaseTy} {ρ₁ ρ₂ : CFEnv Γ},
    encCFEnv ρ₁ = encCFEnv ρ₂ → ρ₁ = ρ₂
  | [], .nil, .nil, _ => rfl
  | τ :: _, .cons v₁ t₁, .cons v₂ t₂, h => by
      have hp := pairWord_inj.mp (by simpa [encCFEnv] using h)
      have hv := encCFVal_inj τ v₁ v₂ hp.1
      have ht := encCFEnv_inj hp.2
      subst hv; subst ht; rfl

private theorem encCFEnv_length_le (w : Word) :
    ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ), IsSuffixEnv w ρ →
      (encCFEnv ρ).length ≤ 3 * Γ.length * (w.length + 1)
  | [], .nil, _ => by simp [encCFEnv]
  | .bool :: Γ, .cons b tl, hρ => by
      have ih := encCFEnv_length_le w tl hρ
      change (pairWord [b] (encCFEnv tl)).length ≤ 3 * (Γ.length + 1) * (w.length + 1)
      rw [pairWord_length, List.length_singleton]
      nlinarith
  | .word :: Γ, .cons v tl, hρ => by
      have ih := encCFEnv_length_le w tl hρ.2
      obtain ⟨j, _, rfl⟩ := hρ.1
      have hv : (w.drop j).length ≤ w.length := by rw [List.length_drop]; omega
      change (pairWord (w.drop j) (encCFEnv tl)).length ≤ 3 * (Γ.length + 1) * (w.length + 1)
      rw [pairWord_length]
      nlinarith

private def encCFOption (τ : CFBaseTy) : Option τ.denote → Word
  | none => []
  | some v => pairWord [true] (encCFVal τ v)

private theorem pairWord_isEmpty_false (a b : Word) : (pairWord a b).isEmpty = false := by
  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil, pairWord_length]
  omega

private theorem encCFOption_isEmpty (τ : CFBaseTy) (o : Option τ.denote) :
    (encCFOption τ o).isEmpty = o.isNone := by
  cases o with
  | none => rfl
  | some v => simp [encCFOption, pairWord_isEmpty_false]

private def decCFVal : (τ : CFBaseTy) → Word → τ.denote
  | .word, u => u
  | .bool, u => u.headD false

private theorem decCFVal_enc (τ : CFBaseTy) (v : τ.denote) :
    decCFVal τ (encCFVal τ v) = v := by
  cases τ <;> rfl

private theorem decCFVal_snd_encCFOption (τ : CFBaseTy) (v : τ.denote) :
    decCFVal τ (sndWord (encCFOption τ (some v))) = v := by
  simp [encCFOption, sndWord_pairWord, decCFVal_enc]

private def envProjWord : (Γ : List CFBaseTy) → Fin Γ.length → Word → Word
  | _ :: _, ⟨0, _⟩, u => fstWord u
  | _ :: Γ, ⟨i + 1, hi⟩, u => envProjWord Γ ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (sndWord u)

private theorem envProjWord_enc :
    ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ) (i : Fin Γ.length),
      envProjWord Γ i (encCFEnv ρ) = encCFVal Γ[i] (ρ.get i)
  | _ :: _, .cons _ _, ⟨0, _⟩ => by simp [envProjWord, encCFEnv, fstWord_pairWord]; rfl
  | _ :: Γ, .cons _ tl, ⟨i + 1, hi⟩ => by
      simp only [envProjWord, encCFEnv, CFEnv.get, sndWord_pairWord]
      exact envProjWord_enc tl ⟨i, Nat.lt_of_succ_lt_succ hi⟩

private theorem core_envProjWord :
    ∀ (Γ : List CFBaseTy) (i : Fin Γ.length), CorePolyTimeFn (envProjWord Γ i)
  | _ :: _, ⟨0, _⟩ => core_fst
  | _ :: Γ, ⟨i + 1, hi⟩ =>
      (core_comp (core_envProjWord Γ ⟨i, Nat.lt_of_succ_lt_succ hi⟩) core_snd).of_eq fun _ => rfl

private def encCFKey (sig : CFSig) (f : Fin sig.length) (argWord : Word) : Word :=
  pairWord (List.replicate f.1 true) argWord

private structure CFTblEntry (sig : CFSig) where
  fn : Fin sig.length
  env : CFEnv sig[fn].1
  val : sig[fn].2.denote

private def CFTblEntry.keyWord {sig : CFSig} (e : CFTblEntry sig) : Word :=
  encCFKey sig e.fn (encCFEnv e.env)

private def CFTblEntry.enc {sig : CFSig} (e : CFTblEntry sig) : Word :=
  pairWord e.keyWord (encCFVal sig[e.fn].2 e.val)

private def encCFTbl {sig : CFSig} : List (CFTblEntry sig) → Word
  | [] => []
  | e :: rest => pairWord e.enc (encCFTbl rest)

private def lookupTblList {sig : CFSig} (f : Fin sig.length) (ρ : CFEnv sig[f].1) :
    List (CFTblEntry sig) → Option sig[f].2.denote
  | [] => none
  | e :: rest =>
      if h : e.fn = f then
        if (h ▸ e.env) = ρ then some (h ▸ e.val) else lookupTblList f ρ rest
      else
        lookupTblList f ρ rest

private def lookupTblStep (_ : Bool) (acc key : Word) : Word :=
  let rem := fstWord acc
  let ans := sndWord acc
  if rem.isEmpty then acc
  else
    let entry := fstWord rem
    let rest := sndWord rem
    if fstWord entry == key then
      if ans.isEmpty then pairWord rest (pairWord [true] (sndWord entry))
      else pairWord rest ans
    else
      pairWord rest ans

private def lookupTblW (key tbl : Word) : Word :=
  sndWord (tbl.foldl (fun a b => lookupTblStep b a key) (pairWord tbl []))

private theorem lookupTblStep_match (sig : CFSig) (f : Fin sig.length) (ρ : CFEnv sig[f].1)
    (e : CFTblEntry sig) :
    (e.keyWord == encCFKey sig f (encCFEnv ρ)) = true ↔
      ∃ h : e.fn = f, (h ▸ e.env) = ρ := by
  constructor
  · intro heq
    have hk := beq_iff_eq.mp heq
    dsimp only [CFTblEntry.keyWord, encCFKey] at hk
    have hp := pairWord_inj.mp hk
    have hfn : e.fn = f := Fin.ext (by
      have := congrArg List.length hp.1
      simpa [List.length_replicate] using this)
    refine ⟨hfn, ?_⟩
    subst hfn
    exact encCFEnv_inj hp.2
  · rintro ⟨hfn, henv⟩
    subst hfn
    cases henv
    simp [CFTblEntry.keyWord, encCFKey]

private theorem foldl_lookupTblStep_done (key : Word) :
    ∀ (xs : List Bool) (ans : Word),
      xs.foldl (fun a b => lookupTblStep b a key) (pairWord [] ans) = pairWord [] ans
  | [], _ => rfl
  | b :: xs, ans => by
      simp only [List.foldl_cons, lookupTblStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
      exact foldl_lookupTblStep_done key xs ans

private theorem foldl_lookupTblStep_some (key ans : Word) (hne : ans.isEmpty = false) :
    ∀ (xs : List Bool) (rem : Word),
      sndWord (xs.foldl (fun a b => lookupTblStep b a key) (pairWord rem ans)) = ans
  | [], rem => by simp [sndWord_pairWord]
  | b :: xs, rem => by
      rw [List.foldl_cons]
      have hstep : lookupTblStep b (pairWord rem ans) key =
          if rem.isEmpty then pairWord rem ans else pairWord (sndWord rem) ans := by
        dsimp only [lookupTblStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        cases rem.isEmpty with
        | true => rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs with hk ha
            · rw [hne] at ha; cases ha
            · rfl
            · rfl
      rw [hstep]
      cases rem.isEmpty <;> simp [foldl_lookupTblStep_some key ans hne]

private theorem encCFTbl_length_ge {sig : CFSig} (entries : List (CFTblEntry sig)) :
    entries.length ≤ (encCFTbl entries).length := by
  induction entries with
  | nil => simp [encCFTbl]
  | cons e rest ih =>
      simp only [List.length_cons, encCFTbl, pairWord_length]
      omega

private theorem lookupTblW_enc {sig : CFSig} (f : Fin sig.length) (ρ : CFEnv sig[f].1) :
    ∀ (entries : List (CFTblEntry sig)) (xs : List Bool),
      entries.length ≤ xs.length →
      sndWord (xs.foldl (fun a b => lookupTblStep b a (encCFKey sig f (encCFEnv ρ)))
        (pairWord (encCFTbl entries) [])) =
        encCFOption sig[f].2 (lookupTblList f ρ entries)
  | [], xs, _ => by
      simp only [encCFTbl, lookupTblList, encCFOption, foldl_lookupTblStep_done, sndWord_pairWord]
  | e :: rest, [], hlen => by simp at hlen
  | e :: rest, b :: xs, hlen => by
      rw [List.foldl_cons]
      have hstep : lookupTblStep b (pairWord (encCFTbl (e :: rest)) [])
          (encCFKey sig f (encCFEnv ρ)) =
          if (e.keyWord == encCFKey sig f (encCFEnv ρ)) = true then
            pairWord (encCFTbl rest) (pairWord [true] (encCFVal sig[e.fn].2 e.val))
          else
            pairWord (encCFTbl rest) [] := by
        dsimp only [lookupTblStep, encCFTbl, CFTblEntry.enc]
        rw [fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_false]
        simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_nil]
      rw [hstep]
      by_cases hk : (e.keyWord == encCFKey sig f (encCFEnv ρ)) = true
      · simp only [hk, ↓reduceIte]
        rw [foldl_lookupTblStep_some _ _ (pairWord_isEmpty_false _ _)]
        obtain ⟨hfn, henv⟩ := (lookupTblStep_match sig f ρ e).mp hk
        subst hfn
        cases henv
        simp [lookupTblList, encCFOption]
      · have hkf : (e.keyWord == encCFKey sig f (encCFEnv ρ)) = false := Bool.eq_false_iff.mpr hk
        simp only [hkf, Bool.false_eq_true, ↓reduceIte]
        have ih := lookupTblW_enc f ρ rest xs (by simp at hlen; omega)
        rw [ih]
        dsimp only [lookupTblList]
        split_ifs with hfn henv
        · exfalso; exact hk ((lookupTblStep_match sig f ρ e).mpr ⟨hfn, henv⟩)
        · rfl
        · rfl

private theorem lookupTblW_eq {sig : CFSig} (f : Fin sig.length) (ρ : CFEnv sig[f].1)
    (entries : List (CFTblEntry sig)) :
    lookupTblW (encCFKey sig f (encCFEnv ρ)) (encCFTbl entries) =
      encCFOption sig[f].2 (lookupTblList f ρ entries) :=
  lookupTblW_enc f ρ entries (encCFTbl entries) (encCFTbl_length_ge entries)

private theorem core_lookupTblW :
    CorePolyTimeFn (fun z => lookupTblW (fstWord z) (sndWord z)) := by
  let Inv : Word → Word → Prop := fun u acc =>
    ∃ rem ans, acc = pairWord rem ans ∧
      rem.length ≤ (sndWord u).length ∧ ans.length ≤ (sndWord u).length + 3
  let step : Bool → Word → Word → Word := fun b acc z => lookupTblStep b acc (fstWord z)
  have haccF : CorePolyTimeFn (fun p : Word => fstWord (fstWord (sndWord p))) :=
    core_fst_of (core_fst_of core_snd)
  have haccS : CorePolyTimeFn (fun p : Word => sndWord (fstWord (sndWord p))) :=
    core_snd_of (core_fst_of core_snd)
  have hkey : CorePolyTimeFn (fun p : Word => fstWord (sndWord (sndWord p))) :=
    core_fst_of (core_snd_of core_snd)
  have hans : CorePolyTimeFn (fun p : Word => sndWord (fstWord (sndWord p))) := haccS
  have hstepFn : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    let rem : Word → Word := fun p => fstWord (fstWord (sndWord p))
    let ans : Word → Word := fun p => sndWord (fstWord (sndWord p))
    let key : Word → Word := fun p => fstWord (sndWord (sndWord p))
    let entry : Word → Word := fun p => fstWord (rem p)
    let rest : Word → Word := fun p => sndWord (rem p)
    have hrem : CorePolyTimeFn rem := haccF
    have hans' : CorePolyTimeFn ans := hans
    have hkey' : CorePolyTimeFn key := hkey
    have hentry : CorePolyTimeFn entry := core_fst_of hrem
    have hrest : CorePolyTimeFn rest := core_snd_of hrem
    refine (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd)
      (core_iteBool (core_eq (core_fst_of hentry) hkey')
        (core_iteBool (core_isNil_of hans')
          (core_pair hrest (core_pair (core_const [true]) (core_snd_of hentry)))
          (core_pair hrest hans'))
        (core_pair hrest hans'))).of_eq fun p => rfl
  have hloop := core_loopBits_bounded core_snd (core_pair core_snd (core_const [])) hstepFn
    Inv 4 1
    (fun u => ⟨sndWord u, [], rfl, le_rfl, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, ans, hacc, hrem, hansLen⟩ => by
      subst hacc
      have hsu : (sndWord u).length ≤ u.length := sndWord_length_le u
      have hbd : (pairWord rem ans).length ≤ 4 * (u.length + 1) ^ 1 := by
        rw [pairWord_length, Nat.pow_one]; omega
      refine ⟨hbd, ?_⟩
      dsimp only [step, lookupTblStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      by_cases he : rem.isEmpty = true
      · simp only [he, ↓reduceIte]; exact ⟨rem, ans, rfl, hrem, hansLen⟩
      · have hef : rem.isEmpty = false := Bool.eq_false_iff.mpr he
        simp only [hef, Bool.false_eq_true, ↓reduceIte]
        have hrest_le : (sndWord rem).length ≤ (sndWord u).length :=
          le_trans (sndWord_length_le _) hrem
        have hent_le : (sndWord (fstWord rem)).length ≤ (sndWord u).length :=
          le_trans (sndWord_length_le _) (le_trans (fstWord_length_le _) hrem)
        split_ifs
        · refine ⟨sndWord rem, pairWord [true] (sndWord (fstWord rem)), rfl, hrest_le, ?_⟩
          rw [pairWord_length, List.length_singleton]; omega
        · exact ⟨sndWord rem, ans, rfl, hrest_le, hansLen⟩
        · exact ⟨sndWord rem, ans, rfl, hrest_le, hansLen⟩)
  exact (core_snd_of hloop).of_eq fun z => rfl

mutual
private def evalCFList {sig : CFSig} (tbl : List (CFTblEntry sig)) :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → CFEnv Γ → Option τ.denote
  | _, _, .nil, _ => some ([] : Word)
  | _, _, .boolLit b, _ => some b
  | _, _, .var i, ρ => some (ρ.get i)
  | _, _, .hd e, ρ => (evalCFList tbl e ρ).map fun (w : Word) => w.headD false
  | _, _, .tl e, ρ => (evalCFList tbl e ρ).map (List.tail : Word → Word)
  | _, _, .isNil e, ρ => (evalCFList tbl e ρ).map (List.isEmpty : Word → Bool)
  | _, _, .ite c t f, ρ =>
      (evalCFList tbl c ρ).bind fun b =>
        if b then evalCFList tbl t ρ else evalCFList tbl f ρ
  | _, _, .call g args, ρ =>
      (evalCFArgsList tbl args ρ).bind fun vs => lookupTblList g vs tbl
termination_by _ _ e _ => sizeOf e
decreasing_by all_goals (simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private def evalCFArgsList {sig : CFSig} (tbl : List (CFTblEntry sig)) :
    {Γ Δ : List CFBaseTy} → CFArgs sig Γ Δ → CFEnv Γ → Option (CFEnv Δ)
  | _, _, .nil, _ => some .nil
  | _, _, .cons e tl, ρ =>
      (evalCFList tbl e ρ).bind fun v =>
        (evalCFArgsList tbl tl ρ).map fun vs => .cons v vs
termination_by _ _ args _ => sizeOf args
decreasing_by all_goals (simp only [CFArgs.cons.sizeOf_spec]; omega)
end

mutual
private def evalCFExprW {sig : CFSig} :
    {Γ : List CFBaseTy} → {τ : CFBaseTy} → CFExpr sig Γ τ → Word → Word
  | _, _, .nil, _ => pairWord [true] []
  | _, _, .boolLit b, _ => pairWord [true] [b]
  | Γ, _, .var i, z => pairWord [true] (envProjWord Γ i (fstWord z))
  | _, _, .hd e, z =>
      let r := evalCFExprW e z
      if r.isEmpty then [] else pairWord [true] [(sndWord r).headD false]
  | _, _, .tl e, z =>
      let r := evalCFExprW e z
      if r.isEmpty then [] else pairWord [true] (sndWord r).tail
  | _, _, .isNil e, z =>
      let r := evalCFExprW e z
      if r.isEmpty then [] else pairWord [true] [(sndWord r).isEmpty]
  | _, _, .ite c t f, z =>
      let rc := evalCFExprW c z
      if rc.isEmpty then []
      else if (sndWord rc).headD false then evalCFExprW t z else evalCFExprW f z
  | _, _, .call g args, z =>
      let ra := evalCFArgsW args z
      if ra.isEmpty then [] else lookupTblW (encCFKey sig g (sndWord ra)) (sndWord z)
termination_by _ _ e _ => sizeOf e
decreasing_by all_goals (simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private def evalCFArgsW {sig : CFSig} :
    {Γ Δ : List CFBaseTy} → CFArgs sig Γ Δ → Word → Word
  | _, _, .nil, _ => pairWord [true] []
  | _, _, .cons e tl, z =>
      let r1 := evalCFExprW e z
      let r2 := evalCFArgsW tl z
      if r1.isEmpty then []
      else if r2.isEmpty then []
      else pairWord [true] (pairWord (sndWord r1) (sndWord r2))
termination_by _ _ args _ => sizeOf args
decreasing_by all_goals (simp only [CFArgs.cons.sizeOf_spec]; omega)
end

mutual
private theorem evalCFExprW_eq {sig : CFSig} (tbl : List (CFTblEntry sig)) :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ),
      evalCFExprW e (pairWord (encCFEnv ρ) (encCFTbl tbl)) =
        encCFOption τ (evalCFList tbl e ρ)
  | _, _, .nil, _ => by rw [evalCFExprW, evalCFList]; rfl
  | _, _, .boolLit _, _ => by rw [evalCFExprW, evalCFList]; rfl
  | _, _, .var i, ρ => by
      rw [evalCFExprW, evalCFList]
      simp [fstWord_pairWord, envProjWord_enc, encCFOption]
  | _, _, .hd e', ρ => by
      have ih := evalCFExprW_eq tbl e' ρ
      rw [evalCFExprW, evalCFList, ih]
      cases h : evalCFList tbl e' ρ with
      | none => rfl
      | some v =>
          simp only [encCFOption, Option.map_some, sndWord_pairWord, pairWord_isEmpty_false,
            Bool.false_eq_true, ↓reduceIte, encCFVal]
  | _, _, .tl e', ρ => by
      have ih := evalCFExprW_eq tbl e' ρ
      rw [evalCFExprW, evalCFList, ih]
      cases h : evalCFList tbl e' ρ with
      | none => rfl
      | some v =>
          simp only [encCFOption, Option.map_some, sndWord_pairWord, pairWord_isEmpty_false,
            Bool.false_eq_true, ↓reduceIte, encCFVal]
  | _, _, .isNil e', ρ => by
      have ih := evalCFExprW_eq tbl e' ρ
      rw [evalCFExprW, evalCFList, ih]
      cases h : evalCFList tbl e' ρ with
      | none => rfl
      | some v =>
          simp only [encCFOption, Option.map_some, sndWord_pairWord, pairWord_isEmpty_false,
            Bool.false_eq_true, ↓reduceIte, encCFVal]
  | _, _, .ite c t f, ρ => by
      have ihc := evalCFExprW_eq tbl c ρ
      have iht := evalCFExprW_eq tbl t ρ
      have ihf := evalCFExprW_eq tbl f ρ
      rw [evalCFExprW, evalCFList, ihc]
      cases hc : evalCFList tbl c ρ with
      | none => rfl
      | some b =>
          simp only [encCFOption, Option.bind_some, sndWord_pairWord, encCFVal, List.headD_cons,
            pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte]
          cases b <;> [exact ihf; exact iht]
  | _, _, .call g args, ρ => by
      have iha := evalCFArgsW_eq tbl args ρ
      rw [evalCFExprW, evalCFList, iha]
      cases ha : evalCFArgsList tbl args ρ with
      | none => rfl
      | some vs =>
          simp only [Option.elim, Option.bind_some, sndWord_pairWord]
          rw [ite_eq_right (fun h => by simp [pairWord_isEmpty_false] at h)]
          exact lookupTblW_eq g vs tbl
termination_by _ _ e _ => sizeOf e
decreasing_by all_goals (simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private theorem evalCFArgsW_eq {sig : CFSig} (tbl : List (CFTblEntry sig)) :
    ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ),
      evalCFArgsW args (pairWord (encCFEnv ρ) (encCFTbl tbl)) =
        (evalCFArgsList tbl args ρ).elim [] fun vs => pairWord [true] (encCFEnv vs)
  | _, _, .nil, _ => by rw [evalCFArgsW, evalCFArgsList]; rfl
  | _, _, .cons e tl, ρ => by
      have ihe := evalCFExprW_eq tbl e ρ
      have ihtl := evalCFArgsW_eq tbl tl ρ
      rw [evalCFArgsW, evalCFArgsList, ihe, ihtl]
      cases evalCFList tbl e ρ with
      | none => rfl
      | some v =>
          simp only [encCFOption, pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte,
            sndWord_pairWord, Option.bind_some]
          cases evalCFArgsList tbl tl ρ with
          | none => rfl
          | some vs =>
              simp only [Option.elim, Option.map_some, sndWord_pairWord, encCFEnv]
              rw [ite_eq_right (fun h => by simp [pairWord_isEmpty_false] at h)]
termination_by _ _ args _ => sizeOf args
decreasing_by all_goals (simp only [CFArgs.cons.sizeOf_spec]; omega)
end

private theorem core_headDFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_iteBool (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq fun x => by
    cases f x <;> rfl

mutual
private theorem core_evalCFExprW_one {sig : CFSig} :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ),
      CorePolyTimeFn (evalCFExprW e)
  | _, _, .nil => (core_const (pairWord [true] [])).of_eq fun _ => by rw [evalCFExprW]
  | _, _, .boolLit b => (core_const (pairWord [true] [b])).of_eq fun _ => by rw [evalCFExprW]
  | Γ, _, .var i =>
      (core_pair (core_const [true]) (core_comp (core_envProjWord Γ i) core_fst)).of_eq fun _ => by
        rw [evalCFExprW]
  | _, _, .hd e' =>
      have ih := core_evalCFExprW_one e'
      (core_iteBool (core_isNil_of ih) (core_const [])
        (core_pair (core_const [true]) (core_headDFalse (core_snd_of ih)))).of_eq fun z => by
        rw [evalCFExprW]
  | _, _, .tl e' =>
      have ih := core_evalCFExprW_one e'
      (core_iteBool (core_isNil_of ih) (core_const [])
        (core_pair (core_const [true]) (core_tailW_of (core_snd_of ih)))).of_eq fun z => by
        rw [evalCFExprW]
  | _, _, .isNil e' =>
      have ih := core_evalCFExprW_one e'
      (core_iteBool (core_isNil_of ih) (core_const [])
        (core_pair (core_const [true]) (core_isNil_of (core_snd_of ih)))).of_eq fun z => by
        rw [evalCFExprW]
  | _, _, .ite c t f =>
      have ihc := core_evalCFExprW_one c
      have iht := core_evalCFExprW_one t
      have ihf := core_evalCFExprW_one f
      (core_iteBool (core_isNil_of ihc) (core_const [])
        (core_iteBool (core_headDFalse (core_snd_of ihc)) iht ihf)).of_eq fun z => by
        rw [evalCFExprW]
  | _, _, .call g args =>
      have ha := core_evalCFArgsW_one args
      (core_iteBool (core_isNil_of ha) (core_const [])
        (core_comp core_lookupTblW
          (core_pair (core_pair (core_const (List.replicate g.1 true)) (core_snd_of ha))
            core_snd))).of_eq fun z => by
        rw [evalCFExprW]
        cases (evalCFArgsW args z).isEmpty <;>
          simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord, encCFKey]
termination_by _ _ e => sizeOf e
decreasing_by all_goals (simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private theorem core_evalCFArgsW_one {sig : CFSig} :
    ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ),
      CorePolyTimeFn (evalCFArgsW args)
  | _, _, .nil => (core_const (pairWord [true] [])).of_eq fun _ => by rw [evalCFArgsW]
  | _, _, .cons e tl =>
      have he := core_evalCFExprW_one e
      have htl := core_evalCFArgsW_one tl
      (core_iteBool (core_isNil_of he) (core_const [])
        (core_iteBool (core_isNil_of htl) (core_const [])
          (core_pair (core_const [true]) (core_pair (core_snd_of he) (core_snd_of htl))))).of_eq
        fun z => by
          rw [evalCFArgsW]
termination_by _ _ args => sizeOf args
decreasing_by all_goals (simp only [CFArgs.cons.sizeOf_spec]; omega)
end

private theorem foldl_tail_eq (a : Word) :
    ∀ (xs : List Bool), xs.foldl (fun rem _ => rem.tail) a = a.drop xs.length
  | [] => by simp
  | _ :: xs => by
      rw [List.foldl_cons, foldl_tail_eq a.tail xs, List.length_cons, List.drop_tail]

private def lenLeW (a b : Word) : Word :=
  [(b.foldl (fun rem _ => rem.tail) a).isEmpty]

private theorem lenLeW_eq (a b : Word) : lenLeW a b = [decide (a.length ≤ b.length)] := by
  dsimp only [lenLeW]
  rw [foldl_tail_eq]
  by_cases h : a.length ≤ b.length <;> simp [h, List.drop_eq_nil_iff]

private theorem core_lenLeW : CorePolyTimeFn (fun z => lenLeW (fstWord z) (sndWord z)) := by
  let Inv : Word → Word → Prop := fun u acc => acc.length ≤ (fstWord u).length
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_tailW_of (core_fst_of core_snd)).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded core_snd core_fst hstep Inv 1 1
    (fun _ => le_rfl)
    (fun u _ acc hacc =>
      ⟨le_trans hacc (le_trans (fstWord_length_le u) (by rw [Nat.one_mul, Nat.pow_one]; omega)),
        by
          dsimp only [Inv, step] at hacc ⊢
          cases acc with
          | nil => exact hacc
          | cons _ tl => simp only [List.length_cons, List.tail_cons] at hacc ⊢; omega⟩)
  exact (core_isNil_of hloop).of_eq fun _ => rfl

private def revPairsAux : Nat → Word → Word → Word
  | 0, acc, _ => acc
  | k + 1, acc, rem => revPairsAux k (pairWord (fstWord rem) acc) (sndWord rem)

private theorem core_revPairsAux (k : Nat) (hacc hrem : Word → Word)
    (ha : CorePolyTimeFn hacc) (hr : CorePolyTimeFn hrem) :
    CorePolyTimeFn (fun x => revPairsAux k (hacc x) (hrem x)) := by
  induction k generalizing hacc hrem with
  | zero => exact ha
  | succ k ih =>
      exact ih (fun x => pairWord (fstWord (hrem x)) (hacc x)) (fun x => sndWord (hrem x))
        (core_pair (core_fst_of hr) ha) (core_snd_of hr)

private theorem isSuffixVal_len_le {w : Word} :
    ∀ {τ : CFBaseTy} {v : τ.denote}, IsSuffixVal w τ v →
      (encCFVal τ v).length ≤ (true :: w).length
  | .bool, _ => fun _ => by simp [encCFVal]
  | .word, _ => fun ⟨j, _, hj⟩ => by
      subst hj
      dsimp only [encCFVal]
      rw [List.length_drop, List.length_cons]
      omega

private theorem evalCFExpr_to_evalCFList_gen {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2) (w : Word)
    (tbl : List (CFTblEntry sig))
    (htbl : ∀ (g : Fin sig.length) (ρ : CFEnv sig[g].1) (v : sig[g].2.denote),
      IsSuffixEnv w ρ → evalCFList tbl (bodies g) ρ = some v → lookupTblList g ρ tbl = some v) :
    (∀ (fuel : Nat) {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ)
      (v : τ.denote), IsSuffixEnv w ρ →
        evalCFExpr bodies fuel e ρ = some v → evalCFList tbl e ρ = some v) ∧
    (∀ (fuel : Nat) {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ)
      (vs : CFEnv Δ), IsSuffixEnv w ρ →
        evalCFArgs bodies fuel args ρ = some vs → evalCFArgsList tbl args ρ = some vs) := by
  suffices h : ∀ (fuel : Nat),
      (∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ) (v : τ.denote),
        IsSuffixEnv w ρ → evalCFExpr bodies fuel e ρ = some v → evalCFList tbl e ρ = some v) ∧
      (∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ) (vs : CFEnv Δ),
        IsSuffixEnv w ρ → evalCFArgs bodies fuel args ρ = some vs → evalCFArgsList tbl args ρ = some vs) by
    exact ⟨fun f => (h f).1, fun f => (h f).2⟩
  intro fuel
  induction fuel with
  | zero =>
      refine ⟨fun e ρ v _ he => by simp [evalCFExpr] at he,
        fun args ρ vs _ ha => by simp [evalCFArgs] at ha⟩
  | succ fuel ih =>
      refine ⟨?_, ?_⟩
      · intro Γ τ e ρ v hρ he
        cases e with
        | nil => simpa [evalCFExpr, evalCFList] using he
        | boolLit b => simpa [evalCFExpr, evalCFList] using he
        | var i => simpa [evalCFExpr, evalCFList] using he
        | hd e' =>
            simp only [evalCFExpr, Option.map_eq_some_iff] at he
            rcases he with ⟨w', hw', rfl⟩
            simp [evalCFList, ih.1 e' ρ w' hρ hw']
        | tl e' =>
            simp only [evalCFExpr, Option.map_eq_some_iff] at he
            rcases he with ⟨w', hw', rfl⟩
            simp [evalCFList, ih.1 e' ρ w' hρ hw']
        | isNil e' =>
            simp only [evalCFExpr, Option.map_eq_some_iff] at he
            rcases he with ⟨w', hw', rfl⟩
            simp [evalCFList, ih.1 e' ρ w' hρ hw']
        | ite c t f =>
            simp only [evalCFExpr, Option.bind_eq_some_iff] at he
            rcases he with ⟨b, hc, hbr⟩
            simp only [evalCFList, ih.1 c ρ b hρ hc, Option.bind_some]
            cases b with
            | true => exact ih.1 t ρ v hρ hbr
            | false => exact ih.1 f ρ v hρ hbr
        | call g args =>
            simp only [evalCFExpr, Option.bind_eq_some_iff] at he
            rcases he with ⟨argVals, hargs, hbody⟩
            have hargSuf : IsSuffixEnv w argVals :=
              consFree_args_are_suffixes bodies w fuel args ρ hρ hargs
            simp only [evalCFList, ih.2 args ρ argVals hρ hargs, Option.bind_some]
            exact htbl g argVals v hargSuf (ih.1 (bodies g) argVals v hargSuf hbody)
      · intro Γ Δ args ρ vs hρ ha
        cases args with
        | nil => simpa [evalCFArgs, evalCFArgsList] using ha
        | cons e tl =>
            simp only [evalCFArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
            rcases ha with ⟨v, hv, vs', hvs', rfl⟩
            simp [evalCFArgsList, ih.1 e ρ v hρ hv, ih.2 tl ρ vs' hρ hvs']

mutual
private theorem evalCFList_mono {sig : CFSig} {tbl₁ tbl₂ : List (CFTblEntry sig)}
    (hsub : ∀ f ρ v, lookupTblList f ρ tbl₁ = some v → lookupTblList f ρ tbl₂ = some v) :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ) (v : τ.denote),
      evalCFList tbl₁ e ρ = some v → evalCFList tbl₂ e ρ = some v
  | _, _, .nil, _, _, h => by simpa [evalCFList] using h
  | _, _, .boolLit _, _, _, h => by simpa [evalCFList] using h
  | _, _, .var _, _, _, h => by simpa [evalCFList] using h
  | _, _, .hd e', ρ, _, h => by
      simp only [evalCFList, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨w', evalCFList_mono hsub e' ρ w' hw', rfl⟩
  | _, _, .tl e', ρ, _, h => by
      simp only [evalCFList, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨w', evalCFList_mono hsub e' ρ w' hw', rfl⟩
  | _, _, .isNil e', ρ, _, h => by
      simp only [evalCFList, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨w', hw', rfl⟩
      exact ⟨w', evalCFList_mono hsub e' ρ w' hw', rfl⟩
  | _, _, .ite c t f, ρ, v, h => by
      simp only [evalCFList, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨b, hc, hbr⟩
      refine ⟨b, evalCFList_mono hsub c ρ b hc, ?_⟩
      cases b with
      | true => exact evalCFList_mono hsub t ρ v hbr
      | false => exact evalCFList_mono hsub f ρ v hbr
  | _, _, .call g args, ρ, v, h => by
      simp only [evalCFList, Option.bind_eq_some_iff] at h ⊢
      rcases h with ⟨vs, hvs, hg⟩
      exact ⟨vs, evalCFArgsList_mono hsub args ρ vs hvs, hsub g vs v hg⟩
termination_by _ _ e _ _ _ => sizeOf e
decreasing_by all_goals (simp only [CFExpr.hd.sizeOf_spec, CFExpr.tl.sizeOf_spec,
  CFExpr.isNil.sizeOf_spec, CFExpr.ite.sizeOf_spec, CFExpr.call.sizeOf_spec]; omega)

private theorem evalCFArgsList_mono {sig : CFSig} {tbl₁ tbl₂ : List (CFTblEntry sig)}
    (hsub : ∀ f ρ v, lookupTblList f ρ tbl₁ = some v → lookupTblList f ρ tbl₂ = some v) :
    ∀ {Γ Δ : List CFBaseTy} (args : CFArgs sig Γ Δ) (ρ : CFEnv Γ) (vs : CFEnv Δ),
      evalCFArgsList tbl₁ args ρ = some vs → evalCFArgsList tbl₂ args ρ = some vs
  | _, _, .nil, _, _, h => by simpa [evalCFArgsList] using h
  | _, _, .cons e tl, ρ, _, h => by
      simp only [evalCFArgsList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      rcases h with ⟨v, hv, vs', hvs', rfl⟩
      exact ⟨v, evalCFList_mono hsub e ρ v hv, vs', evalCFArgsList_mono hsub tl ρ vs' hvs', rfl⟩
termination_by _ _ args _ _ _ => sizeOf args
decreasing_by all_goals (simp only [CFArgs.cons.sizeOf_spec]; omega)
end

private theorem isSuffixEnv_cons_iff {w : Word} {τ : CFBaseTy} {Γ : List CFBaseTy}
    (v : τ.denote) (tl : CFEnv Γ) :
    IsSuffixEnv w (.cons v tl) ↔ IsSuffixVal w τ v ∧ IsSuffixEnv w tl := by
  cases τ <;> simp [IsSuffixEnv, IsSuffixVal]

private theorem lookupTblList_sound {sig : CFSig} (w : Word)
    (tbl : List (CFTblEntry sig))
    (htbl : ∀ e ∈ tbl, IsSuffixVal w sig[e.fn].2 e.val) :
    ∀ (f : Fin sig.length) (ρ : CFEnv sig[f].1) (v : sig[f].2.denote),
      lookupTblList f ρ tbl = some v → IsSuffixVal w sig[f].2 v := by
  induction tbl with
  | nil => intro f ρ v h; simp [lookupTblList] at h
  | cons e rest ih =>
      intro f ρ v h
      dsimp only [lookupTblList] at h
      split_ifs at h with hfn henv
      · subst hfn; cases h
        exact htbl e (by simp)
      · exact ih (fun e' he' => htbl e' (by simp [he'])) f ρ v h
      · exact ih (fun e' he' => htbl e' (by simp [he'])) f ρ v h

mutual
private theorem evalCFList_suffix {sig : CFSig} (w : Word) (tbl : List (CFTblEntry sig))
    (htbl : ∀ e ∈ tbl, IsSuffixVal w sig[e.fn].2 e.val) :
    ∀ {Γ : List CFBaseTy} {τ : CFBaseTy} (e : CFExpr sig Γ τ) (ρ : CFEnv Γ) (v : τ.denote),
      IsSuffixEnv w ρ → evalCFList tbl e ρ = some v → IsSuffixVal w τ v
  | _, _, .nil, _, _, _, h => by simp [evalCFList] at h; subst h; exact isSuffixOf_nil w
  | _, _, .boolLit _, _, _, _, _ => trivial
  | _, _, .var i, ρ, _, hρ, h => by
      simp [evalCFList] at h; subst h; exact isSuffixEnv_get ρ i hρ
  | _, _, .hd _, _, _, _, _ => trivial
  | _, _, .tl e', ρ, _, hρ, h => by
      simp only [evalCFList, Option.map_eq_some_iff] at h
      rcases h with ⟨w', hw', rfl⟩
      exact isSuffixOf_tail (evalCFList_suffix w tbl htbl e' ρ w' hρ hw')
  | _, _, .isNil _, _, _, _, _ => trivial
  | _, _, .ite c t f, ρ, v, hρ, h => by
      simp only [evalCFList, Option.bind_eq_some_iff] at h
      rcases h with ⟨b, _, hbr⟩
      cases b with
      | true => exact evalCFList_suffix w tbl htbl t ρ v hρ hbr
      | false => exact evalCFList_suffix w tbl htbl f ρ v hρ hbr
  | _, _, .call g args, ρ, v, hρ, h => by
      simp only [evalCFList, Option.bind_eq_some_iff] at h
      rcases h with ⟨vs, _, hg⟩
      exact lookupTblList_sound w tbl htbl g vs v hg
termination_by _ _ e _ _ _ _ => sizeOf e
decreasing_by all_goals (simp only [CFExpr.tl.sizeOf_spec, CFExpr.ite.sizeOf_spec]; omega)
end

private def evalSuffixFold (w : Word) {sig : CFSig} {Δ : List CFBaseTy} {τ : CFBaseTy}
    (body : CFExpr sig Δ τ) (tbl : List (CFTblEntry sig)) (f : Fin sig.length)
    (hf : sig[f] = (Δ, τ)) :
    (Γ : List CFBaseTy) → (CFEnv Γ → CFEnv Δ) → List (CFTblEntry sig) → List (CFTblEntry sig)
  | [], κ, acc =>
      let ρ := κ .nil
      match evalCFList tbl body ρ with
      | none => acc
      | some v =>
          if (encCFVal τ v).length ≤ (true :: w).length then ⟨f, hf ▸ ρ, hf ▸ v⟩ :: acc
          else acc
  | .bool :: Γ, κ, acc =>
      let acc₁ := evalSuffixFold w body tbl f hf Γ (fun tl => κ (.cons false tl)) acc
      evalSuffixFold w body tbl f hf Γ (fun tl => κ (.cons true tl)) acc₁
  | .word :: Γ, κ, acc =>
      ((true :: w).foldl (fun (st : Word × List (CFTblEntry sig)) _ =>
        (st.1.tail, evalSuffixFold w body tbl f hf Γ (fun tl => κ (.cons st.1 tl)) st.2)) (w, acc)).2

private def evalSuffixFoldW (Δ : List CFBaseTy) (bodyW : Word → Word) (fIdx : Nat) :
    (Γ : List CFBaseTy) → Word → Word
  | [], z =>
      let w := fstWord z
      let tblOld := fstWord (sndWord z)
      let preW := fstWord (sndWord (sndWord z))
      let acc := sndWord (sndWord (sndWord z))
      let envW := revPairsAux Δ.length [] preW
      let res := bodyW (pairWord envW tblOld)
      if res.isEmpty then acc
      else if (lenLeW (sndWord res) (true :: w)).headD false then
        pairWord (pairWord (pairWord (List.replicate fIdx true) envW) (sndWord res)) acc
      else acc
  | .bool :: Γ, z =>
      let w := fstWord z
      let tblOld := fstWord (sndWord z)
      let preW := fstWord (sndWord (sndWord z))
      let acc := sndWord (sndWord (sndWord z))
      let acc₁ := evalSuffixFoldW Δ bodyW fIdx Γ
        (pairWord w (pairWord tblOld (pairWord (pairWord [false] preW) acc)))
      evalSuffixFoldW Δ bodyW fIdx Γ
        (pairWord w (pairWord tblOld (pairWord (pairWord [true] preW) acc₁)))
  | .word :: Γ, z =>
      let w := fstWord z
      let tblOld := fstWord (sndWord z)
      let preW := fstWord (sndWord (sndWord z))
      let acc := sndWord (sndWord (sndWord z))
      sndWord (sndWord ((true :: w).foldl (fun loopAcc _ =>
        let rem := fstWord loopAcc
        let cur := fstWord (sndWord loopAcc)
        let curTbl := sndWord (sndWord loopAcc)
        if rem.isEmpty then loopAcc
        else
          let nxtTbl := evalSuffixFoldW Δ bodyW fIdx Γ
            (pairWord w (pairWord tblOld (pairWord (pairWord cur preW) curTbl)))
          pairWord rem.tail (pairWord cur.tail nxtTbl)) (pairWord (true :: w) (pairWord w acc))))

private theorem revPairsAux_length_le :
    ∀ (k : Nat) (acc rem : Word),
      (revPairsAux k acc rem).length ≤ acc.length + 3 ^ k * (rem.length + 1)
  | 0, acc, _ => by simp [revPairsAux]
  | k + 1, acc, rem => by
      have ih := revPairsAux_length_le k (pairWord (fstWord rem) acc) (sndWord rem)
      have hf := fstWord_length_le rem
      have hs := sndWord_length_le rem
      have hpw : (pairWord (fstWord rem) acc).length = 2 * (fstWord rem).length + acc.length + 1 :=
        pairWord_length _ _
      have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
      have hpow1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hm1 : 3 ^ k * ((sndWord rem).length + 1) ≤ 3 ^ k * (rem.length + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : 2 * (fstWord rem).length + 1 ≤ 2 * (rem.length + 1) := by omega
      have hm3 : 2 * (rem.length + 1) ≤ 2 * 3 ^ k * (rem.length + 1) := by nlinarith
      dsimp only [revPairsAux]
      nlinarith

private theorem foldl_rem_step_eq (step : Word → Word → Word) :
    ∀ (xs rem : Word) (cur acc : Word),
      xs.length ≤ rem.length →
      sndWord (sndWord (xs.foldl (fun loopAcc _ =>
        let r := fstWord loopAcc
        let c := fstWord (sndWord loopAcc)
        let a := sndWord (sndWord loopAcc)
        if r.isEmpty then loopAcc
        else pairWord r.tail (pairWord c.tail (step c a))) (pairWord rem (pairWord cur acc)))) =
      (xs.foldl (fun (st : Word × Word) _ => (st.1.tail, step st.1 st.2)) (cur, acc)).2
  | [], _, _, _, _ => by simp [sndWord_pairWord]
  | _ :: xs, rem, cur, acc, hlen => by
      have hne : rem.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil]
        simp only [List.length_cons] at hlen; omega
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, hne, Bool.false_eq_true, ↓reduceIte]
      apply foldl_rem_step_eq
      simp only [List.length_cons, List.length_tail] at hlen ⊢
      omega

private theorem evalSuffixFoldW_len_bound (Δ : List CFBaseTy) (bodyW : Word → Word) (fIdx : Nat) :
    ∀ (Γ : List CFBaseTy), ∃ C K : Nat, 1 ≤ C ∧ ∀ z,
      (evalSuffixFoldW Δ bodyW fIdx Γ z).length ≤
        (sndWord (sndWord (sndWord z))).length +
          C * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K
  | [] => by
      refine ⟨4 * 3 ^ Δ.length + 8 * fIdx + 16, 1, by omega, fun z => ?_⟩
      dsimp only [evalSuffixFoldW]
      have hrev := revPairsAux_length_le Δ.length [] (fstWord (sndWord (sndWord z)))
      simp only [List.length_nil, Nat.zero_add] at hrev
      split_ifs with he hlen
      · exact Nat.le_add_right _ _
      · have hle : (sndWord (bodyW (pairWord (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z))))
            (fstWord (sndWord z))))).length ≤ (true :: fstWord z).length := by
          rw [lenLeW_eq] at hlen
          simpa using hlen
        have hlen1 : (pairWord (pairWord (pairWord (List.replicate fIdx true)
            (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z)))))
            (sndWord (bodyW (pairWord (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z))))
              (fstWord (sndWord z))))))
            (sndWord (sndWord (sndWord z)))).length =
            8 * (List.replicate fIdx true).length +
              4 * (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z)))).length +
              2 * (sndWord (bodyW (pairWord (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z))))
                (fstWord (sndWord z))))).length +
              (sndWord (sndWord (sndWord z))).length + 7 := by
          simp only [pairWord_length]; omega
        rw [hlen1, List.length_replicate]
        simp only [List.length_cons] at hle
        rw [Nat.pow_one]
        have hf1 : 1 ≤ (fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1 := by omega
        have h8f : 8 * fIdx ≤ 8 * fIdx * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) :=
          Nat.le_mul_of_pos_right _ hf1
        nlinarith [hrev, hle, hf1, h8f]
      · exact Nat.le_add_right _ _
  | .bool :: Γ => by
      rcases evalSuffixFoldW_len_bound Δ bodyW fIdx Γ with ⟨C', K', hC', ih⟩
      refine ⟨2 * C' * 4 ^ K' + 1, K', by omega, fun z => ?_⟩
      dsimp only [evalSuffixFoldW]
      have h1 := ih (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
        (pairWord (pairWord [false] (fstWord (sndWord (sndWord z))))
          (sndWord (sndWord (sndWord z))))))
      have h2 := ih (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
        (pairWord (pairWord [true] (fstWord (sndWord (sndWord z))))
          (evalSuffixFoldW Δ bodyW fIdx Γ
            (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
              (pairWord (pairWord [false] (fstWord (sndWord (sndWord z))))
                (sndWord (sndWord (sndWord z))))))))))
      simp only [fstWord_pairWord, sndWord_pairWord] at h1 h2
      have hlen_false : (pairWord [false] (fstWord (sndWord (sndWord z)))).length =
          (fstWord (sndWord (sndWord z))).length + 3 := by
        rw [pairWord_length, List.length_singleton]; omega
      have hlen_true : (pairWord [true] (fstWord (sndWord (sndWord z)))).length =
          (fstWord (sndWord (sndWord z))).length + 3 := by
        rw [pairWord_length, List.length_singleton]; omega
      rw [hlen_false] at h1
      rw [hlen_true] at h2
      have hpow : ((fstWord z).length + ((fstWord (sndWord (sndWord z))).length + 3) + 1) ^ K' ≤
          4 ^ K' * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K' := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by omega) K'
      have hmul : C' * ((fstWord z).length + ((fstWord (sndWord (sndWord z))).length + 3) + 1) ^ K' ≤
          C' * 4 ^ K' * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K' := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left C' hpow
      calc
        (evalSuffixFoldW Δ bodyW fIdx Γ _).length
            ≤ (evalSuffixFoldW Δ bodyW fIdx Γ _).length +
                C' * ((fstWord z).length + ((fstWord (sndWord (sndWord z))).length + 3) + 1) ^ K' := h2
        _ ≤ ((sndWord (sndWord (sndWord z))).length +
                C' * ((fstWord z).length + ((fstWord (sndWord (sndWord z))).length + 3) + 1) ^ K') +
              C' * ((fstWord z).length + ((fstWord (sndWord (sndWord z))).length + 3) + 1) ^ K' :=
            Nat.add_le_add_right h1 _
        _ ≤ (sndWord (sndWord (sndWord z))).length +
              (2 * C' * 4 ^ K' + 1) * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K' := by
            have : ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K' ≥ 0 := Nat.zero_le _
            nlinarith [hmul]
  | .word :: Γ => by
      rcases evalSuffixFoldW_len_bound Δ bodyW fIdx Γ with ⟨C', K', hC', ih⟩
      refine ⟨C' * 4 ^ K' + 1, K' + 1, by omega, fun z => ?_⟩
      dsimp only [evalSuffixFoldW]
      set w := fstWord z
      set tblOld := fstWord (sndWord z)
      set preW := fstWord (sndWord (sndWord z))
      set acc := sndWord (sndWord (sndWord z))
      let M : Nat := C' * 4 ^ K' * (w.length + preW.length + 1) ^ K'
      let P : Word → Prop := fun loopAcc =>
        ∃ rem cur curTbl, loopAcc = pairWord rem (pairWord cur curTbl) ∧
          rem.length ≤ w.length + 1 ∧ cur.length ≤ w.length ∧
          curTbl.length + rem.length * M ≤ acc.length + (w.length + 1) * M
      have hbase : P (pairWord (true :: w) (pairWord w acc)) :=
        ⟨true :: w, w, acc, rfl, by simp, le_rfl, le_rfl⟩
      have hfold : ∀ (xs : List Bool) (st : Word), P st →
          P (xs.foldl (fun loopAcc _ =>
            let rem := fstWord loopAcc
            let cur := fstWord (sndWord loopAcc)
            let curTbl := sndWord (sndWord loopAcc)
            if rem.isEmpty then loopAcc
            else
              let nxtTbl := evalSuffixFoldW Δ bodyW fIdx Γ
                (pairWord w (pairWord tblOld (pairWord (pairWord cur preW) curTbl)))
              pairWord rem.tail (pairWord cur.tail nxtTbl)) st) := by
        intro xs
        induction xs with
        | nil => intro st hst; exact hst
        | cons _ xs' ihxs =>
            intro st ⟨rem, cur, curTbl, hst, hrem, hcur, hpot⟩
            apply ihxs
            subst hst
            simp only [fstWord_pairWord, sndWord_pairWord]
            cases hremEmpty : rem.isEmpty with
            | true => exact ⟨rem, cur, curTbl, rfl, hrem, hcur, hpot⟩
            | false =>
                have hrem_pos : 0 < rem.length := by
                  rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil] at hremEmpty
                  exact hremEmpty
                refine ⟨rem.tail, cur.tail, _, rfl, ?_, ?_, ?_⟩
                · simp only [List.length_tail]; omega
                · simp only [List.length_tail]; omega
                · have ihStep := ih (pairWord w (pairWord tblOld (pairWord (pairWord cur preW) curTbl)))
                  simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length] at ihStep
                  have harg_le : w.length + (2 * cur.length + preW.length + 1) + 1 ≤
                      4 * (w.length + preW.length + 1) := by omega
                  have hpow : (w.length + (2 * cur.length + preW.length + 1) + 1) ^ K' ≤
                      4 ^ K' * (w.length + preW.length + 1) ^ K' := by
                    rw [← Nat.mul_pow]
                    exact Nat.pow_le_pow_left harg_le K'
                  have hmul : C' * (w.length + (2 * cur.length + preW.length + 1) + 1) ^ K' ≤ M := by
                    calc C' * (w.length + (2 * cur.length + preW.length + 1) + 1) ^ K'
                        ≤ C' * (4 ^ K' * (w.length + preW.length + 1) ^ K') :=
                          Nat.mul_le_mul_left C' hpow
                      _ = M := (Nat.mul_assoc _ _ _).symm
                  have hstep_le :
                      (evalSuffixFoldW Δ bodyW fIdx Γ
                        (pairWord w (pairWord tblOld (pairWord (pairWord cur preW) curTbl)))).length ≤
                        curTbl.length + M := by omega
                  have hrem_tail : rem.tail.length + 1 = rem.length := by
                    simp only [List.length_tail]; omega
                  rw [← hrem_tail, Nat.add_mul, Nat.one_mul] at hpot
                  omega
      rcases hfold (true :: w) _ hbase with ⟨rem, cur, curTbl, hres, _, _, hpot⟩
      rw [hres, sndWord_pairWord, sndWord_pairWord]
      have hcurTbl : curTbl.length ≤ acc.length + (w.length + 1) * M := by
        have : rem.length * M ≥ 0 := Nat.zero_le _
        omega
      have hM_le : (w.length + 1) * M ≤ (C' * 4 ^ K' + 1) * (w.length + preW.length + 1) ^ (K' + 1) := by
        dsimp only [M]
        rw [Nat.pow_succ, Nat.mul_comm ((w.length + preW.length + 1) ^ K')]
        have h1 : w.length + 1 ≤ w.length + preW.length + 1 := by omega
        have h2 : (w.length + 1) * (C' * 4 ^ K' * (w.length + preW.length + 1) ^ K') ≤
            (w.length + preW.length + 1) * (C' * 4 ^ K' * (w.length + preW.length + 1) ^ K') :=
          Nat.mul_le_mul_right _ h1
        have h3 : (w.length + preW.length + 1) * (C' * 4 ^ K' * (w.length + preW.length + 1) ^ K') ≤
            (C' * 4 ^ K' + 1) * ((w.length + preW.length + 1) * (w.length + preW.length + 1) ^ K') := by
          have : C' * 4 ^ K' ≤ C' * 4 ^ K' + 1 := Nat.le_succ _
          calc (w.length + preW.length + 1) * (C' * 4 ^ K' * (w.length + preW.length + 1) ^ K')
              = (C' * 4 ^ K') * ((w.length + preW.length + 1) * (w.length + preW.length + 1) ^ K') := by ring
            _ ≤ (C' * 4 ^ K' + 1) * ((w.length + preW.length + 1) * (w.length + preW.length + 1) ^ K') :=
                Nat.mul_le_mul_right _ this
        exact le_trans h2 h3
      omega

private theorem core_evalSuffixFoldW (Δ : List CFBaseTy) (bodyW : Word → Word)
    (hbody : CorePolyTimeFn bodyW) (fIdx : Nat) :
    ∀ (Γ : List CFBaseTy), CorePolyTimeFn (evalSuffixFoldW Δ bodyW fIdx Γ)
  | [] => by
      have hw : CorePolyTimeFn fstWord := core_fst
      have htbl : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
      have hpre : CorePolyTimeFn (fun z => fstWord (sndWord (sndWord z))) :=
        core_fst_of (core_snd_of core_snd)
      have hacc : CorePolyTimeFn (fun z => sndWord (sndWord (sndWord z))) :=
        core_snd_of (core_snd_of core_snd)
      have henv : CorePolyTimeFn (fun z => revPairsAux Δ.length [] (fstWord (sndWord (sndWord z)))) :=
        core_revPairsAux Δ.length (fun _ => []) _ (core_const []) hpre
      have hres : CorePolyTimeFn (fun z =>
          bodyW (pairWord (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z))))
            (fstWord (sndWord z)))) :=
        core_comp hbody (core_pair henv htbl)
      have hlen : CorePolyTimeFn (fun z =>
          lenLeW (sndWord (bodyW (pairWord (revPairsAux Δ.length [] (fstWord (sndWord (sndWord z))))
            (fstWord (sndWord z))))) (true :: fstWord z)) :=
        (core_comp core_lenLeW (core_pair (core_snd_of hres) (core_consBit_of hw true))).of_eq
          fun _ => by rw [fstWord_pairWord, sndWord_pairWord]
      exact (core_iteBool (core_isNil_of hres) hacc
        (core_iteBool (core_headDFalse hlen)
          (core_pair (core_pair (core_pair (core_const (List.replicate fIdx true)) henv)
            (core_snd_of hres)) hacc)
          hacc)).of_eq fun _ => rfl
  | .bool :: Γ => by
      have ih := core_evalSuffixFoldW Δ bodyW hbody fIdx Γ
      have hw : CorePolyTimeFn fstWord := core_fst
      have htbl : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
      have hpre : CorePolyTimeFn (fun z => fstWord (sndWord (sndWord z))) :=
        core_fst_of (core_snd_of core_snd)
      have hacc : CorePolyTimeFn (fun z => sndWord (sndWord (sndWord z))) :=
        core_snd_of (core_snd_of core_snd)
      have h1 : CorePolyTimeFn (fun z =>
          evalSuffixFoldW Δ bodyW fIdx Γ
            (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
              (pairWord (pairWord [false] (fstWord (sndWord (sndWord z))))
                (sndWord (sndWord (sndWord z))))))) :=
        core_comp ih (core_pair hw (core_pair htbl (core_pair (core_pair (core_const [false]) hpre) hacc)))
      exact (core_comp ih
        (core_pair hw (core_pair htbl (core_pair (core_pair (core_const [true]) hpre) h1)))).of_eq
        fun _ => rfl
  | .word :: Γ => by
      have ih := core_evalSuffixFoldW Δ bodyW hbody fIdx Γ
      rcases evalSuffixFoldW_len_bound Δ bodyW fIdx Γ with ⟨C', K', hC', hbd⟩
      let M : Word → Nat := fun z =>
        C' * 4 ^ K' * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K'
      let Inv : Word → Word → Prop := fun z loopAcc =>
        ∃ rem cur curTbl, loopAcc = pairWord rem (pairWord cur curTbl) ∧
          rem.length ≤ (fstWord z).length + 1 ∧ cur.length ≤ (fstWord z).length ∧
          curTbl.length + rem.length * M z ≤
            (sndWord (sndWord (sndWord z))).length + ((fstWord z).length + 1) * M z
      let step : Bool → Word → Word → Word := fun _ loopAcc z =>
        let w := fstWord z
        let tblOld := fstWord (sndWord z)
        let preW := fstWord (sndWord (sndWord z))
        let rem := fstWord loopAcc
        let cur := fstWord (sndWord loopAcc)
        let curTbl := sndWord (sndWord loopAcc)
        if rem.isEmpty then loopAcc
        else
          let nxtTbl := evalSuffixFoldW Δ bodyW fIdx Γ
            (pairWord w (pairWord tblOld (pairWord (pairWord cur preW) curTbl)))
          pairWord rem.tail (pairWord cur.tail nxtTbl)
      have hstep : CorePolyTimeFn (fun p =>
          step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
        let loopAcc : Word → Word := fun p => fstWord (sndWord p)
        let z : Word → Word := fun p => sndWord (sndWord p)
        have hloopAcc : CorePolyTimeFn loopAcc := core_fst_of core_snd
        have hz : CorePolyTimeFn z := core_snd_of core_snd
        have hrem : CorePolyTimeFn (fun p => fstWord (loopAcc p)) := core_fst_of hloopAcc
        have hcur : CorePolyTimeFn (fun p => fstWord (sndWord (loopAcc p))) :=
          core_fst_of (core_snd_of hloopAcc)
        have hcurTbl : CorePolyTimeFn (fun p => sndWord (sndWord (loopAcc p))) :=
          core_snd_of (core_snd_of hloopAcc)
        have hw : CorePolyTimeFn (fun p => fstWord (z p)) := core_fst_of hz
        have htbl : CorePolyTimeFn (fun p => fstWord (sndWord (z p))) := core_fst_of (core_snd_of hz)
        have hpre : CorePolyTimeFn (fun p => fstWord (sndWord (sndWord (z p)))) :=
          core_fst_of (core_snd_of (core_snd_of hz))
        have hnxt : CorePolyTimeFn (fun p =>
            evalSuffixFoldW Δ bodyW fIdx Γ
              (pairWord (fstWord (z p)) (pairWord (fstWord (sndWord (z p)))
                (pairWord (pairWord (fstWord (sndWord (loopAcc p)))
                  (fstWord (sndWord (sndWord (z p)))))
                  (sndWord (sndWord (loopAcc p))))))) :=
          core_comp ih (core_pair hw (core_pair htbl (core_pair (core_pair hcur hpre) hcurTbl)))
        exact (core_iteBool (core_isNil_of hrem) hloopAcc
          (core_pair (core_tailW_of hrem) (core_pair (core_tailW_of hcur) hnxt))).of_eq fun _ => rfl
      have hinit : CorePolyTimeFn (fun z =>
          pairWord (true :: fstWord z) (pairWord (fstWord z) (sndWord (sndWord (sndWord z))))) :=
        core_pair (core_consBit_of core_fst true)
          (core_pair core_fst (core_snd_of (core_snd_of core_snd)))
      have hbound : CorePolyTimeFn (fun z => true :: fstWord z) := core_consBit_of core_fst true
      have hloop := core_loopBits_bounded hbound hinit hstep Inv
        (C' * 8 ^ K' + 16) (K' + 1)
        (fun z => ⟨true :: fstWord z, fstWord z, sndWord (sndWord (sndWord z)), rfl,
          by simp, le_rfl, le_rfl⟩)
        (fun z _ loopAcc ⟨rem, cur, curTbl, hacc, hrem, hcur, hpot⟩ => by
          have hw_le : (fstWord z).length ≤ z.length := fstWord_length_le z
          have hpre_le : (fstWord (sndWord (sndWord z))).length ≤ z.length :=
            le_trans (fstWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
          have hacc_le : (sndWord (sndWord (sndWord z))).length ≤ z.length :=
            le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) (sndWord_length_le _))
          have hM_le : ((fstWord z).length + 1) * M z ≤
              C' * 8 ^ K' * (z.length + 1) ^ (K' + 1) := by
            dsimp only [M]
            have h1 : (fstWord z).length + 1 ≤ z.length + 1 := by omega
            have h2 : (fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1 ≤
                2 * (z.length + 1) := by omega
            have h3 : ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K' ≤
                2 ^ K' * (z.length + 1) ^ K' := by
              rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h2 K'
            have h8 : 4 ^ K' * 2 ^ K' = 8 ^ K' := by rw [← Nat.mul_pow]
            have h4 : M z ≤ C' * 8 ^ K' * (z.length + 1) ^ K' := by
              dsimp only [M]
              calc C' * 4 ^ K' * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K'
                  ≤ C' * 4 ^ K' * (2 ^ K' * (z.length + 1) ^ K') := Nat.mul_le_mul_left _ h3
                _ = C' * (4 ^ K' * 2 ^ K') * (z.length + 1) ^ K' := by ring
                _ = C' * 8 ^ K' * (z.length + 1) ^ K' := by rw [h8]
            calc ((fstWord z).length + 1) * M z
                ≤ (z.length + 1) * (C' * 8 ^ K' * (z.length + 1) ^ K') := Nat.mul_le_mul h1 h4
              _ = C' * 8 ^ K' * (z.length + 1) ^ (K' + 1) := by rw [Nat.pow_succ]; ring
          have hcurTbl_le : curTbl.length ≤ z.length + C' * 8 ^ K' * (z.length + 1) ^ (K' + 1) := by
            have : rem.length * M z ≥ 0 := Nat.zero_le _
            omega
          have hpow1_le : 1 ≤ (z.length + 1) ^ (K' + 1) := Nat.one_le_pow _ _ (by omega)
          have hz1_le : z.length ≤ (z.length + 1) ^ (K' + 1) := by
            have : z.length ≤ z.length + 1 := Nat.le_succ _
            have : z.length + 1 ≤ (z.length + 1) ^ (K' + 1) :=
              Nat.le_self_pow (by omega) (z.length + 1)
            omega
          have hbig : loopAcc.length ≤ (C' * 8 ^ K' + 16) * (z.length + 1) ^ (K' + 1) := by
            rw [hacc]
            have hlen_p : (pairWord rem (pairWord cur curTbl)).length =
                2 * rem.length + 2 * cur.length + curTbl.length + 2 := by
              simp only [pairWord_length]; omega
            rw [hlen_p]
            nlinarith
          refine ⟨hbig, ?_⟩
          rw [hacc]
          dsimp only [step]
          simp only [fstWord_pairWord, sndWord_pairWord]
          cases hremEmpty : rem.isEmpty with
          | true => exact ⟨rem, cur, curTbl, rfl, hrem, hcur, hpot⟩
          | false =>
              have hrem_pos : 0 < rem.length := by
                rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil] at hremEmpty
                exact hremEmpty
              refine ⟨rem.tail, cur.tail, _, rfl, ?_, ?_, ?_⟩
              · simp only [List.length_tail]; omega
              · simp only [List.length_tail]; omega
              · have ihStep := hbd (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
                  (pairWord (pairWord cur (fstWord (sndWord (sndWord z)))) curTbl)))
                simp only [fstWord_pairWord, sndWord_pairWord, pairWord_length] at ihStep
                have harg_le : (fstWord z).length + (2 * cur.length +
                    (fstWord (sndWord (sndWord z))).length + 1) + 1 ≤
                    4 * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) := by omega
                have hpow : ((fstWord z).length + (2 * cur.length +
                    (fstWord (sndWord (sndWord z))).length + 1) + 1) ^ K' ≤
                    4 ^ K' * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K' := by
                  rw [← Nat.mul_pow]
                  exact Nat.pow_le_pow_left harg_le K'
                have hmul : C' * ((fstWord z).length + (2 * cur.length +
                    (fstWord (sndWord (sndWord z))).length + 1) + 1) ^ K' ≤ M z := by
                  calc C' * ((fstWord z).length + (2 * cur.length +
                      (fstWord (sndWord (sndWord z))).length + 1) + 1) ^ K'
                      ≤ C' * (4 ^ K' * ((fstWord z).length + (fstWord (sndWord (sndWord z))).length + 1) ^ K') :=
                        Nat.mul_le_mul_left C' hpow
                    _ = M z := (Nat.mul_assoc _ _ _).symm
                have hstep_le :
                    (evalSuffixFoldW Δ bodyW fIdx Γ
                      (pairWord (fstWord z) (pairWord (fstWord (sndWord z))
                        (pairWord (pairWord cur (fstWord (sndWord (sndWord z)))) curTbl)))).length ≤
                      curTbl.length + M z := by omega
                have hrem_tail : rem.tail.length + 1 = rem.length := by
                  simp only [List.length_tail]; omega
                rw [← hrem_tail, Nat.add_mul, Nat.one_mul] at hpot
                omega)
      exact (core_snd_of (core_snd_of hloop)).of_eq fun _ => rfl

private theorem foldl_const_eq_drop {α : Type*} (step : Word → α → α) :
    ∀ (xs : List Bool) (u : Word) (a : α),
      (xs.foldl (fun (st : Word × α) _ => (st.1.tail, step st.1 st.2)) (u, a)).2 =
        (xs.foldl (fun (st : Word × α) _ => (st.1.tail, step st.1 st.2)) (u, a)).2 :=
  fun _ _ _ => rfl

private theorem evalSuffixFold_eq_w {sig : CFSig} (w : Word) (tbl : List (CFTblEntry sig))
    (f : Fin sig.length) (body : CFExpr sig sig[f].1 sig[f].2) :
    ∀ (Γ : List CFBaseTy) (k : Nat), k + Γ.length = sig[f].1.length →
      ∀ (κ : CFEnv Γ → CFEnv sig[f].1) (preW : Word),
        (∀ ρ : CFEnv Γ, revPairsAux k (encCFEnv ρ) preW = encCFEnv (κ ρ)) →
        ∀ (acc : List (CFTblEntry sig)),
          evalSuffixFoldW sig[f].1 (evalCFExprW body) f.1 Γ
            (pairWord w (pairWord (encCFTbl tbl) (pairWord preW (encCFTbl acc)))) =
          encCFTbl (evalSuffixFold w body tbl f rfl Γ κ acc)
  | [], k, hk, κ, preW, hrev, acc => by
      have hk0 : k = sig[f].1.length := by simp at hk; exact hk
      dsimp only [evalSuffixFoldW, evalSuffixFold]
      simp only [fstWord_pairWord, sndWord_pairWord]
      have hpre := hrev .nil
      dsimp only [encCFEnv] at hpre
      rw [← hk0, hpre, evalCFExprW_eq tbl body (κ .nil)]
      cases hval : evalCFList tbl body (κ .nil) with
      | none => rfl
      | some v =>
          dsimp only [encCFOption]
          simp only [pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte,
            sndWord_pairWord, lenLeW_eq, List.headD_cons]
          by_cases hlen : (encCFVal sig[f].2 v).length ≤ (true :: w).length
          · simp only [hlen, decide_true, ↓reduceIte]
            rfl
          · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte]
  | .bool :: Γ, k, hk, κ, preW, hrev, acc => by
      have hk' : (k + 1) + Γ.length = sig[f].1.length := by
        simp only [List.length_cons] at hk; omega
      have hrev0 : ∀ ρ : CFEnv Γ, revPairsAux (k + 1) (encCFEnv ρ) (pairWord [false] preW) =
          encCFEnv (κ (.cons false ρ)) := fun ρ => by
        dsimp only [revPairsAux]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact hrev (.cons false ρ)
      have hrev1 : ∀ ρ : CFEnv Γ, revPairsAux (k + 1) (encCFEnv ρ) (pairWord [true] preW) =
          encCFEnv (κ (.cons true ρ)) := fun ρ => by
        dsimp only [revPairsAux]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact hrev (.cons true ρ)
      dsimp only [evalSuffixFoldW, evalSuffixFold]
      simp only [fstWord_pairWord, sndWord_pairWord]
      rw [evalSuffixFold_eq_w w tbl f body Γ (k + 1) hk' _ (pairWord [false] preW) hrev0 acc]
      exact evalSuffixFold_eq_w w tbl f body Γ (k + 1) hk' _ (pairWord [true] preW) hrev1 _
  | .word :: Γ, k, hk, κ, preW, hrev, acc => by
      have hk' : (k + 1) + Γ.length = sig[f].1.length := by
        simp only [List.length_cons] at hk; omega
      dsimp only [evalSuffixFoldW, evalSuffixFold]
      simp only [fstWord_pairWord, sndWord_pairWord]
      have hstep : ∀ (cur : Word) (curAcc : List (CFTblEntry sig)),
          evalSuffixFoldW sig[f].1 (evalCFExprW body) f.1 Γ
            (pairWord w (pairWord (encCFTbl tbl) (pairWord (pairWord cur preW) (encCFTbl curAcc)))) =
          encCFTbl (evalSuffixFold w body tbl f rfl Γ (fun tl => κ (.cons cur tl)) curAcc) := by
        intro cur curAcc
        apply evalSuffixFold_eq_w w tbl f body Γ (k + 1) hk' _ (pairWord cur preW)
        intro ρ
        dsimp only [revPairsAux]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact hrev (.cons cur ρ)
      let fW : Word → Word → Word := fun cur accW =>
        evalSuffixFoldW sig[f].1 (evalCFExprW body) f.1 Γ
          (pairWord w (pairWord (encCFTbl tbl) (pairWord (pairWord cur preW) accW)))
      rw [foldl_rem_step_eq fW (true :: w) (true :: w) w (encCFTbl acc) le_rfl]
      suffices hfold : ∀ (xs : List Bool) (cur : Word) (curAcc : List (CFTblEntry sig)),
          (xs.foldl (fun (st : Word × Word) _ => (st.1.tail, fW st.1 st.2)) (cur, encCFTbl curAcc)).2 =
            encCFTbl ((xs.foldl (fun (st : Word × List (CFTblEntry sig)) _ =>
              (st.1.tail, evalSuffixFold w body tbl f rfl Γ (fun tl => κ (.cons st.1 tl)) st.2))
              (cur, curAcc)).2) by
        exact hfold (true :: w) w acc
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons _ xs ih =>
          intro cur curAcc
          simp only [List.foldl_cons]
          dsimp only [fW]
          rw [hstep cur curAcc]
          exact ih cur.tail _

private def stepPassList (P : CFProg) (w : Word) (tbl : List (CFTblEntry P.sig)) :
    List (CFTblEntry P.sig) :=
  (List.finRange P.sig.length).foldl (fun acc f =>
    evalSuffixFold w (P.body f) tbl f rfl P.sig[f].1 id acc) []

private def stepPassW (P : CFProg) (w tbl : Word) : Word :=
  (List.finRange P.sig.length).foldl (fun acc f =>
    evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1
      (pairWord w (pairWord tbl (pairWord [] acc)))) []

private theorem stepPassW_eq (P : CFProg) (w : Word) (tbl : List (CFTblEntry P.sig)) :
    stepPassW P w (encCFTbl tbl) = encCFTbl (stepPassList P w tbl) := by
  dsimp only [stepPassW, stepPassList]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (acc : List (CFTblEntry P.sig)),
      fs.foldl (fun accW f =>
        evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1
          (pairWord w (pairWord (encCFTbl tbl) (pairWord [] accW)))) (encCFTbl acc) =
      encCFTbl (fs.foldl (fun accL f =>
        evalSuffixFold w (P.body f) tbl f rfl P.sig[f].1 id accL) acc) by
    exact h (List.finRange P.sig.length) []
  intro fs
  induction fs with
  | nil => intro _; rfl
  | cons f fs ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [evalSuffixFold_eq_w w tbl f (P.body f) P.sig[f].1 0 (Nat.zero_add _) id [] (fun _ => rfl) acc]
      exact ih _

private theorem stepPassW_len_bound (P : CFProg) :
    ∃ C D : Nat, 1 ≤ C ∧ ∀ w tbl, (stepPassW P w tbl).length ≤ C * (w.length + 1) ^ D := by
  dsimp only [stepPassW]
  suffices h : ∀ (fs : List (Fin P.sig.length)), ∃ C D : Nat, 1 ≤ C ∧
      ∀ w tbl acc, (fs.foldl (fun accW f =>
        evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1
          (pairWord w (pairWord tbl (pairWord [] accW)))) acc).length ≤
        acc.length + C * (w.length + 1) ^ D by
    rcases h (List.finRange P.sig.length) with ⟨C, D, hC, hbd⟩
    refine ⟨C, D, hC, fun w tbl => ?_⟩
    simpa using hbd w tbl []
  intro fs
  induction fs with
  | nil => exact ⟨1, 0, le_rfl, fun _ _ _ => by simp⟩
  | cons f fs ih =>
      rcases evalSuffixFoldW_len_bound P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1 with
        ⟨C1, D1, hC1, h1⟩
      rcases ih with ⟨C2, D2, hC2, h2⟩
      refine ⟨C1 + C2, max D1 D2, by omega, fun w tbl acc => ?_⟩
      simp only [List.foldl_cons]
      have ha1 := h1 (pairWord w (pairWord tbl (pairWord [] acc)))
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_nil, Nat.add_zero] at ha1
      have ha2 := h2 w tbl (evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1
        (pairWord w (pairWord tbl (pairWord [] acc))))
      have hp1 : (w.length + 1) ^ D1 ≤ (w.length + 1) ^ max D1 D2 :=
        Nat.pow_le_pow_right (by omega) (le_max_left D1 D2)
      have hp2 : (w.length + 1) ^ D2 ≤ (w.length + 1) ^ max D1 D2 :=
        Nat.pow_le_pow_right (by omega) (le_max_right D1 D2)
      nlinarith [ha1, ha2, hp1, hp2]

private theorem core_stepPassW (P : CFProg) :
    CorePolyTimeFn (fun z => stepPassW P (fstWord z) (sndWord z)) := by
  dsimp only [stepPassW]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (initFn : Word → Word),
      CorePolyTimeFn initFn →
      CorePolyTimeFn (fun z => fs.foldl (fun acc f =>
        evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1
          (pairWord (fstWord z) (pairWord (sndWord z) (pairWord [] acc)))) (initFn z)) by
    exact h (List.finRange P.sig.length) (fun _ => []) (core_const [])
  intro fs
  induction fs with
  | nil => intro initFn hi; exact hi
  | cons f fs ih =>
      intro initFn hi
      have hfold : CorePolyTimeFn (evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1) :=
        core_evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) (core_evalCFExprW_one (P.body f)) f.1 P.sig[f].1
      have hnxt : CorePolyTimeFn (fun z =>
          evalSuffixFoldW P.sig[f].1 (evalCFExprW (P.body f)) f.1 P.sig[f].1
            (pairWord (fstWord z) (pairWord (sndWord z) (pairWord [] (initFn z))))) :=
        core_comp hfold (core_pair core_fst (core_pair core_snd (core_pair (core_const []) hi)))
      exact (ih _ hnxt).of_eq fun _ => by simp only [List.foldl_cons]

private theorem foldl_suffix_preserves {α : Type*} (step : Word → α → α) (Q : α → Prop)
    (hstep : ∀ u a, Q a → Q (step u a)) :
    ∀ (xs : List Bool) (u : Word) (a : α), Q a →
      Q ((xs.foldl (fun (st : Word × α) _ => (st.1.tail, step st.1 st.2)) (u, a)).2)
  | [], _, _, ha => ha
  | _ :: xs, u, a, ha => by
      simp only [List.foldl_cons]
      exact foldl_suffix_preserves step Q hstep xs u.tail (step u a) (hstep u a ha)

private theorem foldl_suffix_visits {α : Type*} (step : Word → α → α)
    (Q : Word → α → Prop) (hmono : ∀ v u a, Q v a → Q v (step u a))
    (hit : ∀ u a, Q u (step u a)) :
    ∀ (xs : List Bool) (u : Word) (a : α) (j : Nat),
      j < xs.length →
      Q (u.drop j) ((xs.foldl (fun (st : Word × α) _ => (st.1.tail, step st.1 st.2)) (u, a)).2)
  | [], _, _, _, hj => by simp at hj
  | _ :: xs, u, a, 0, _ => by
      simp only [List.foldl_cons, List.drop_zero]
      exact foldl_suffix_preserves step (Q u) (hmono u) xs u.tail (step u a) (hit u a)
  | _ :: xs, u, a, j + 1, hj => by
      simp only [List.foldl_cons, List.length_cons] at hj ⊢
      have ih := foldl_suffix_visits step Q hmono hit xs u.tail (step u a) j (by omega)
      simpa [List.drop_tail] using ih

private theorem foldl_isSuffix_preserves {α : Type*} (w : Word) (step : Word → α → α) (Q : α → Prop)
    (hstep : ∀ u a, IsSuffixOf w u → Q a → Q (step u a)) :
    ∀ (xs : List Bool) (u : Word) (a : α), IsSuffixOf w u → Q a →
      Q ((xs.foldl (fun (st : Word × α) _ => (st.1.tail, step st.1 st.2)) (u, a)).2)
  | [], _, _, _, ha => ha
  | _ :: xs, u, a, hu, ha => by
      simp only [List.foldl_cons]
      exact foldl_isSuffix_preserves w step Q hstep xs u.tail (step u a)
        (isSuffixOf_tail hu) (hstep u a hu ha)

private theorem evalSuffixFold_mem_sound {sig : CFSig} (w : Word)
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (tbl : List (CFTblEntry sig)) (htbl : ∀ e ∈ tbl, IsSuffixVal w sig[e.fn].2 e.val)
    (f : Fin sig.length) :
    ∀ (Γ : List CFBaseTy) (κ : CFEnv Γ → CFEnv sig[f].1),
      (∀ ρ, IsSuffixEnv w ρ → IsSuffixEnv w (κ ρ)) →
      ∀ (acc : List (CFTblEntry sig)) (e : CFTblEntry sig),
        e ∈ evalSuffixFold w (bodies f) tbl f rfl Γ κ acc →
          e ∈ acc ∨
            (IsSuffixEnv w e.env ∧ IsSuffixVal w sig[e.fn].2 e.val ∧
              evalCFList tbl (bodies e.fn) e.env = some e.val)
  | [], κ, hκ, acc, e, he => by
      dsimp only [evalSuffixFold] at he
      cases hval : evalCFList tbl (bodies f) (κ .nil) with
      | none => simp [hval] at he; exact Or.inl he
      | some v =>
          simp only [hval] at he
          split_ifs at he
          · simp only [List.mem_cons] at he
            rcases he with rfl | he
            · right
              have hρ : IsSuffixEnv w (κ .nil) := hκ .nil trivial
              exact ⟨hρ, evalCFList_suffix w tbl htbl (bodies f) (κ .nil) v hρ hval, hval⟩
            · exact Or.inl he
          · exact Or.inl he
  | .bool :: Γ, κ, hκ, acc, e, he => by
      dsimp only [evalSuffixFold] at he
      have hκ0 : ∀ ρ, IsSuffixEnv w ρ → IsSuffixEnv w (κ (.cons false ρ)) := fun ρ hρ =>
        hκ (.cons false ρ) ((isSuffixEnv_cons_iff (τ := .bool) false ρ).mpr ⟨trivial, hρ⟩)
      have hκ1 : ∀ ρ, IsSuffixEnv w ρ → IsSuffixEnv w (κ (.cons true ρ)) := fun ρ hρ =>
        hκ (.cons true ρ) ((isSuffixEnv_cons_iff (τ := .bool) true ρ).mpr ⟨trivial, hρ⟩)
      rcases evalSuffixFold_mem_sound w bodies tbl htbl f Γ _ hκ1 _ e he with h1 | h1
      · exact evalSuffixFold_mem_sound w bodies tbl htbl f Γ _ hκ0 acc e h1
      · exact Or.inr h1
  | .word :: Γ, κ, hκ, acc, e, he => by
      dsimp only [evalSuffixFold] at he
      let step : Word → List (CFTblEntry sig) → List (CFTblEntry sig) := fun u st =>
        evalSuffixFold w (bodies f) tbl f rfl Γ (fun tl => κ (.cons u tl)) st
      let Good : List (CFTblEntry sig) → Prop := fun st =>
        ∀ x ∈ st, x ∈ acc ∨
          (IsSuffixEnv w x.env ∧ IsSuffixVal w sig[x.fn].2 x.val ∧
            evalCFList tbl (bodies x.fn) x.env = some x.val)
      have hmono : ∀ u st, IsSuffixOf w u → Good st → Good (step u st) := by
        intro u st hu hst x hx
        rcases evalSuffixFold_mem_sound w bodies tbl htbl f Γ (fun tl => κ (.cons u tl))
          (fun ρ hρ => hκ (.cons u ρ) ((isSuffixEnv_cons_iff (τ := .word) u ρ).mpr ⟨hu, hρ⟩))
          st x hx with h | h
        · exact hst x h
        · exact Or.inr h
      have hfin : Good ((true :: w).foldl (fun (st : Word × List (CFTblEntry sig)) _ =>
          (st.1.tail, step st.1 st.2)) (w, acc)).2 :=
        foldl_isSuffix_preserves w step Good hmono (true :: w) w acc (isSuffixOf_self w)
          (fun x hx => Or.inl hx)
      exact hfin e he

private theorem evalSuffixFold_subset {sig : CFSig} {Δ : List CFBaseTy} {τ : CFBaseTy} (w : Word)
    (body : CFExpr sig Δ τ) (tbl : List (CFTblEntry sig))
    (f : Fin sig.length) (hf : sig[f] = (Δ, τ)) :
    ∀ (Γ : List CFBaseTy) (κ : CFEnv Γ → CFEnv Δ) (acc : List (CFTblEntry sig)),
      ∀ x ∈ acc, x ∈ evalSuffixFold w body tbl f hf Γ κ acc
  | [], _, _, x, hx => by
      dsimp only [evalSuffixFold]
      cases evalCFList tbl body _ <;> simp only [hx]
      split_ifs <;> simp [hx]
  | .bool :: Γ, κ, acc, x, hx => by
      dsimp only [evalSuffixFold]
      exact evalSuffixFold_subset w body tbl f hf Γ _ _ x
        (evalSuffixFold_subset w body tbl f hf Γ _ acc x hx)
  | .word :: Γ, κ, acc, x, hx => by
      dsimp only [evalSuffixFold]
      let step : Word → List (CFTblEntry sig) → List (CFTblEntry sig) := fun u st =>
        evalSuffixFold w body tbl f hf Γ (fun tl => κ (.cons u tl)) st
      have hpres : ∀ u st, (x ∈ st) → (x ∈ step u st) := fun u st h =>
        evalSuffixFold_subset w body tbl f hf Γ _ st x h
      exact foldl_suffix_preserves step (fun st => x ∈ st) hpres (true :: w) w acc hx

private theorem evalSuffixFold_hits {sig : CFSig} (w : Word) (f : Fin sig.length)
    (body : CFExpr sig sig[f].1 sig[f].2)
    (tbl : List (CFTblEntry sig)) (htbl : ∀ e ∈ tbl, IsSuffixVal w sig[e.fn].2 e.val) :
    ∀ (Γ : List CFBaseTy) (κ : CFEnv Γ → CFEnv sig[f].1),
      (∀ ρ, IsSuffixEnv w ρ → IsSuffixEnv w (κ ρ)) →
      ∀ (ρ : CFEnv Γ), IsSuffixEnv w ρ → ∀ (v : sig[f].2.denote),
        evalCFList tbl body (κ ρ) = some v → ∀ (acc : List (CFTblEntry sig)),
        ∃ x ∈ evalSuffixFold w body tbl f rfl Γ κ acc, ∃ h : x.fn = f, (h ▸ x.env) = κ ρ
  | [], κ, hκ, .nil, _, v, hval, acc => by
      dsimp only [evalSuffixFold]
      rw [hval]
      have hsuf : IsSuffixVal w sig[f].2 v :=
        evalCFList_suffix w tbl htbl body (κ .nil) v (hκ .nil trivial) hval
      have hlen : (encCFVal sig[f].2 v).length ≤ (true :: w).length := isSuffixVal_len_le hsuf
      simp only [hlen, ↓reduceIte]
      exact ⟨⟨f, κ .nil, v⟩, List.mem_cons_self, rfl, rfl⟩
  | .bool :: Γ, κ, hκ, .cons b tl, hρ, v, hval, acc => by
      have htl : IsSuffixEnv w tl := (isSuffixEnv_cons_iff b tl).mp hρ |>.2
      dsimp only [evalSuffixFold]
      cases b with
      | false =>
          have hκ0 : ∀ r, IsSuffixEnv w r → IsSuffixEnv w (κ (.cons false r)) := fun r hr =>
            hκ (.cons false r) ((isSuffixEnv_cons_iff (τ := .bool) false r).mpr ⟨trivial, hr⟩)
          rcases evalSuffixFold_hits w f body tbl htbl Γ _ hκ0 tl htl v hval acc with ⟨x, hx, hfn, henv⟩
          exact ⟨x, evalSuffixFold_subset w body tbl f rfl Γ _ _ x hx, hfn, henv⟩
      | true =>
          have hκ1 : ∀ r, IsSuffixEnv w r → IsSuffixEnv w (κ (.cons true r)) := fun r hr =>
            hκ (.cons true r) ((isSuffixEnv_cons_iff (τ := .bool) true r).mpr ⟨trivial, hr⟩)
          exact evalSuffixFold_hits w f body tbl htbl Γ _ hκ1 tl htl v hval _
  | .word :: Γ, κ, hκ, .cons u tl, hρ, v, hval, acc => by
      obtain ⟨hu, htl⟩ := (isSuffixEnv_cons_iff u tl).mp hρ
      rcases hu with ⟨j, hjle, rfl⟩
      dsimp only [evalSuffixFold]
      let step : Word → List (CFTblEntry sig) → List (CFTblEntry sig) := fun s st =>
        evalSuffixFold w body tbl f rfl Γ (fun r => κ (.cons s r)) st
      let Q : Word → List (CFTblEntry sig) → Prop := fun s st =>
        (s = w.drop j) → ∃ x ∈ st, ∃ h : x.fn = f, (h ▸ x.env) = κ (.cons (w.drop j) tl)
      have hmono : ∀ s₀ s₁ st, Q s₀ st → Q s₀ (step s₁ st) := by
        intro s₀ s₁ st hq hs
        rcases hq hs with ⟨x, hx, hfn, henv⟩
        exact ⟨x, evalSuffixFold_subset w body tbl f rfl Γ _ st x hx, hfn, henv⟩
      have hit : ∀ s st, Q s (step s st) := by
        intro s st hs
        subst hs
        have hκs : ∀ r, IsSuffixEnv w r → IsSuffixEnv w (κ (.cons (w.drop j) r)) := fun r hr =>
          hκ (.cons (w.drop j) r) ((isSuffixEnv_cons_iff (τ := .word) (w.drop j) r).mpr ⟨⟨j, hjle, rfl⟩, hr⟩)
        exact evalSuffixFold_hits w f body tbl htbl Γ _ hκs tl htl v hval st
      have hvis := foldl_suffix_visits step Q hmono hit (true :: w) w acc j (by simp; omega)
      exact hvis rfl

private theorem lookupTblList_eq_of_mem {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (tbl : List (CFTblEntry sig))
    (L : List (CFTblEntry sig))
    (hL : ∀ e ∈ L, evalCFList tbl (bodies e.fn) e.env = some e.val)
    (f : Fin sig.length) (ρ : CFEnv sig[f].1)
    (hmem : ∃ e ∈ L, ∃ h : e.fn = f, (h ▸ e.env) = ρ) :
    lookupTblList f ρ L = evalCFList tbl (bodies f) ρ := by
  induction L with
  | nil => rcases hmem with ⟨_, h, _⟩; simp at h
  | cons e rest ih =>
      dsimp only [lookupTblList]
      split_ifs with hfn henv
      · subst hfn; cases henv
        exact (hL e (by simp)).symm
      · apply ih (fun x hx => hL x (by simp [hx]))
        rcases hmem with ⟨x, hx, hfx, hex⟩
        rcases List.mem_cons.mp hx with rfl | hxrest
        · exact absurd hex henv
        · exact ⟨x, hxrest, hfx, hex⟩
      · apply ih (fun x hx => hL x (by simp [hx]))
        rcases hmem with ⟨x, hx, hfx, hex⟩
        rcases List.mem_cons.mp hx with rfl | hxrest
        · exact absurd hfx hfn
        · exact ⟨x, hxrest, hfx, hex⟩

private theorem lookupTblList_none_of_sound {sig : CFSig}
    (bodies : (f : Fin sig.length) → CFExpr sig sig[f].1 sig[f].2)
    (tbl : List (CFTblEntry sig))
    (L : List (CFTblEntry sig))
    (hL : ∀ e ∈ L, evalCFList tbl (bodies e.fn) e.env = some e.val)
    (f : Fin sig.length) (ρ : CFEnv sig[f].1) (v : sig[f].2.denote)
    (hlook : lookupTblList f ρ L = some v) :
    evalCFList tbl (bodies f) ρ = some v := by
  induction L with
  | nil => simp [lookupTblList] at hlook
  | cons e rest ih =>
      dsimp only [lookupTblList] at hlook
      split_ifs at hlook with hfn henv
      · subst hfn; cases henv; cases hlook
        exact hL e (by simp)
      · exact ih (fun x hx => hL x (by simp [hx])) hlook
      · exact ih (fun x hx => hL x (by simp [hx])) hlook

private theorem stepPassList_sound (P : CFProg) (w : Word) (tbl : List (CFTblEntry P.sig))
    (htbl : ∀ e ∈ tbl, IsSuffixVal w P.sig[e.fn].2 e.val) :
    ∀ e ∈ stepPassList P w tbl,
      IsSuffixEnv w e.env ∧ IsSuffixVal w P.sig[e.fn].2 e.val ∧
        evalCFList tbl (P.body e.fn) e.env = some e.val := by
  dsimp only [stepPassList]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (acc : List (CFTblEntry P.sig)),
      (∀ e ∈ acc, IsSuffixEnv w e.env ∧ IsSuffixVal w P.sig[e.fn].2 e.val ∧
        evalCFList tbl (P.body e.fn) e.env = some e.val) →
      ∀ e ∈ fs.foldl (fun st f => evalSuffixFold w (P.body f) tbl f rfl P.sig[f].1 id st) acc,
        IsSuffixEnv w e.env ∧ IsSuffixVal w P.sig[e.fn].2 e.val ∧
          evalCFList tbl (P.body e.fn) e.env = some e.val by
    exact h (List.finRange P.sig.length) [] (fun _ hx => by simp at hx)
  intro fs
  induction fs with
  | nil => intro acc hacc; exact hacc
  | cons f fs ih =>
      intro acc hacc
      apply ih
      intro e he
      rcases evalSuffixFold_mem_sound w P.body tbl htbl f P.sig[f].1 id (fun _ h => h) acc e he with
        h | h
      · exact hacc e h
      · exact h

private theorem stepPassList_foldl_subset (P : CFProg) (w : Word) (tbl : List (CFTblEntry P.sig)) :
    ∀ (fs : List (Fin P.sig.length)) (acc : List (CFTblEntry P.sig)) (x : CFTblEntry P.sig),
      x ∈ acc →
      x ∈ fs.foldl (fun st f => evalSuffixFold w (P.body f) tbl f rfl P.sig[f].1 id st) acc
  | [], _, _, hx => hx
  | f :: fs, acc, x, hx =>
      stepPassList_foldl_subset P w tbl fs _ x
        (evalSuffixFold_subset w (P.body f) tbl f rfl P.sig[f].1 id acc x hx)

private theorem stepPassList_lookup (P : CFProg) (w : Word) (tbl : List (CFTblEntry P.sig))
    (htbl : ∀ e ∈ tbl, IsSuffixVal w P.sig[e.fn].2 e.val)
    (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].1) (hρ : IsSuffixEnv w ρ) :
    lookupTblList f ρ (stepPassList P w tbl) = evalCFList tbl (P.body f) ρ := by
  have hsound := stepPassList_sound P w tbl htbl
  cases hval : evalCFList tbl (P.body f) ρ with
  | some v =>
      suffices h : ∃ e ∈ stepPassList P w tbl, ∃ h : e.fn = f, (h ▸ e.env) = ρ from
        (lookupTblList_eq_of_mem P.body tbl _ (fun e he => (hsound e he).2.2) f ρ h).trans hval
      dsimp only [stepPassList]
      have hf : f ∈ List.finRange P.sig.length := List.mem_finRange f
      suffices hfs : ∀ (fs : List (Fin P.sig.length)) (acc : List (CFTblEntry P.sig)),
          f ∈ fs →
          ∃ x ∈ fs.foldl (fun st g => evalSuffixFold w (P.body g) tbl g rfl P.sig[g].1 id st) acc,
            ∃ h : x.fn = f, (h ▸ x.env) = ρ by
        exact hfs (List.finRange P.sig.length) [] hf
      intro fs
      induction fs with
      | nil => intro _ hmem; simp at hmem
      | cons g gs ih =>
          intro acc hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hgs
          · rcases evalSuffixFold_hits w f (P.body f) tbl htbl P.sig[f].1 id (fun _ h => h)
              ρ hρ v hval acc with ⟨x, hx, hfx, hex⟩
            exact ⟨x, stepPassList_foldl_subset P w tbl gs _ x hx, hfx, hex⟩
          · exact ih _ hgs
  | none =>
      cases hlook : lookupTblList f ρ (stepPassList P w tbl) with
      | none => rfl
      | some v =>
          have h := lookupTblList_none_of_sound P.body tbl _ (fun e he => (hsound e he).2.2) f ρ v hlook
          rw [hval] at h
          cases h

private def tblIter (P : CFProg) (w : Word) : Nat → List (CFTblEntry P.sig)
  | 0 => []
  | n + 1 => stepPassList P w (tblIter P w n)

private theorem tblIter_sound (P : CFProg) (w : Word) :
    ∀ n e, e ∈ tblIter P w n → IsSuffixEnv w e.env ∧ IsSuffixVal w P.sig[e.fn].2 e.val
  | 0, _, he => by simp [tblIter] at he
  | n + 1, e, he =>
      have ih : ∀ x ∈ tblIter P w n, IsSuffixVal w P.sig[x.fn].2 x.val :=
        fun x hx => (tblIter_sound P w n x hx).2
      let hs := stepPassList_sound P w (tblIter P w n) ih e he
      ⟨hs.1, hs.2.1⟩

private theorem lookupTblList_isSuffixEnv {sig : CFSig} (w : Word)
    (tbl : List (CFTblEntry sig)) (htbl : ∀ e ∈ tbl, IsSuffixEnv w e.env)
    (f : Fin sig.length) (ρ : CFEnv sig[f].1) (v : sig[f].2.denote)
    (h : lookupTblList f ρ tbl = some v) : IsSuffixEnv w ρ := by
  induction tbl with
  | nil => simp [lookupTblList] at h
  | cons e rest ih =>
      dsimp only [lookupTblList] at h
      split_ifs at h with hfn henv
      · subst hfn; subst henv; exact htbl e (by simp)
      · exact ih (fun x hx => htbl x (by simp [hx])) h
      · exact ih (fun x hx => htbl x (by simp [hx])) h

private theorem tblIter_mono (P : CFProg) (w : Word) :
    ∀ n (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].1) (v : P.sig[f].2.denote),
      lookupTblList f ρ (tblIter P w n) = some v →
      lookupTblList f ρ (tblIter P w (n + 1)) = some v
  | 0, _, _, _, h => by simp [tblIter, lookupTblList] at h
  | n + 1, f, ρ, v, h => by
      have hρ : IsSuffixEnv w ρ :=
        lookupTblList_isSuffixEnv w (tblIter P w (n + 1))
          (fun x hx => (tblIter_sound P w (n + 1) x hx).1) f ρ v h
      have ihn : ∀ x ∈ tblIter P w n, IsSuffixVal w P.sig[x.fn].2 x.val :=
        fun x hx => (tblIter_sound P w n x hx).2
      have ihn1 : ∀ x ∈ tblIter P w (n + 1), IsSuffixVal w P.sig[x.fn].2 x.val :=
        fun x hx => (tblIter_sound P w (n + 1) x hx).2
      have hsub : ∀ g η u, lookupTblList g η (tblIter P w n) = some u →
          lookupTblList g η (tblIter P w (n + 1)) = some u :=
        fun g η u hgu => tblIter_mono P w n g η u hgu
      change lookupTblList f ρ (stepPassList P w (tblIter P w n)) = some v at h
      change lookupTblList f ρ (stepPassList P w (tblIter P w (n + 1))) = some v
      rw [stepPassList_lookup P w (tblIter P w n) ihn f ρ hρ] at h
      rw [stepPassList_lookup P w (tblIter P w (n + 1)) ihn1 f ρ hρ]
      exact evalCFList_mono hsub (P.body f) ρ v h

private theorem tblIter_mono_le (P : CFProg) (w : Word) :
    ∀ {m n : Nat}, m ≤ n →
      ∀ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].1) (v : P.sig[f].2.denote),
        lookupTblList f ρ (tblIter P w m) = some v →
        lookupTblList f ρ (tblIter P w n) = some v
  | m, n, hmn, f, ρ, v, h => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      induction k with
      | zero => simpa using h
      | succ k ih => exact tblIter_mono P w (m + k) f ρ v (ih (by omega))

private def suffixList (w : Word) : List Word :=
  (List.range (w.length + 1)).map (fun j => w.drop j)

private theorem mem_suffixList_of_isSuffixOf {w u : Word} (h : IsSuffixOf w u) :
    u ∈ suffixList w := by
  rcases h with ⟨j, hj, rfl⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩

private theorem suffixList_length (w : Word) : (suffixList w).length = w.length + 1 := by
  simp [suffixList]

private def suffixEnvList (w : Word) : (Γ : List CFBaseTy) → List (CFEnv Γ)
  | [] => [.nil]
  | .bool :: Γ =>
      (suffixEnvList w Γ).flatMap (fun tl =>
        [(CFEnv.cons false tl : CFEnv (.bool :: Γ)), (CFEnv.cons true tl : CFEnv (.bool :: Γ))])
  | .word :: Γ =>
      (suffixList w).flatMap (fun (u : Word) =>
        (suffixEnvList w Γ).map (fun tl => (CFEnv.cons u tl : CFEnv (.word :: Γ))))

private theorem mem_suffixEnvList_of_isSuffixEnv (w : Word) :
    ∀ {Γ : List CFBaseTy} (ρ : CFEnv Γ), IsSuffixEnv w ρ → ρ ∈ suffixEnvList w Γ
  | [], .nil, _ => by simp [suffixEnvList]
  | .bool :: Γ, .cons b tl, hρ => by
      have htl := (isSuffixEnv_cons_iff b tl).mp hρ |>.2
      refine List.mem_flatMap.mpr ⟨tl, mem_suffixEnvList_of_isSuffixEnv w tl htl, ?_⟩
      cases b <;> simp
  | .word :: Γ, .cons u tl, hρ => by
      obtain ⟨hu, htl⟩ := (isSuffixEnv_cons_iff u tl).mp hρ
      refine List.mem_flatMap.mpr ⟨u, mem_suffixList_of_isSuffixOf hu, ?_⟩
      exact List.mem_map.mpr ⟨tl, mem_suffixEnvList_of_isSuffixEnv w tl htl, rfl⟩

private theorem list_map_const_sum {α : Type*} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private theorem suffixEnvList_length_le (w : Word) :
    ∀ (Γ : List CFBaseTy), (suffixEnvList w Γ).length ≤ (w.length + 2) ^ Γ.length
  | [] => by simp [suffixEnvList]
  | .bool :: Γ => by
      have ih := suffixEnvList_length_le w Γ
      dsimp only [suffixEnvList]
      have hfun : (fun (a : CFEnv Γ) =>
          ([(CFEnv.cons false a : CFEnv (.bool :: Γ)), (CFEnv.cons true a : CFEnv (.bool :: Γ))]).length) =
          fun _ => 2 := funext fun _ => rfl
      rw [List.length_flatMap, hfun, list_map_const_sum, List.length_cons,
        Nat.pow_succ, Nat.mul_comm _ (w.length + 2)]
      nlinarith
  | .word :: Γ => by
      have ih := suffixEnvList_length_le w Γ
      dsimp only [suffixEnvList]
      rw [List.length_flatMap]
      have hmap : ((suffixList w).map (fun (u : Word) =>
          ((suffixEnvList w Γ).map (fun tl => (CFEnv.cons u tl : CFEnv (.word :: Γ)))).length)).sum =
          (suffixList w).length * (suffixEnvList w Γ).length := by
        have hfun : (fun (u : Word) => ((suffixEnvList w Γ).map
            (fun tl => (CFEnv.cons u tl : CFEnv (.word :: Γ)))).length) =
            (fun _ => (suffixEnvList w Γ).length) := by
          funext u; exact List.length_map _
        rw [hfun, list_map_const_sum]
      rw [hmap, suffixList_length, List.length_cons, Nat.pow_succ, Nat.mul_comm _ (w.length + 2)]
      exact Nat.mul_le_mul (by omega) ih

private def maxArity (P : CFProg) : Nat :=
  (List.finRange P.sig.length).foldl (fun m f => max m P.sig[f].1.length) 0

private theorem arity_le_maxArity (P : CFProg) (f : Fin P.sig.length) :
    P.sig[f].1.length ≤ maxArity P := by
  dsimp only [maxArity]
  suffices h : ∀ (fs : List (Fin P.sig.length)) (m : Nat),
      (f ∈ fs ∨ P.sig[f].1.length ≤ m) →
      P.sig[f].1.length ≤ fs.foldl (fun a g => max a P.sig[g].1.length) m by
    exact h (List.finRange P.sig.length) 0 (Or.inl (List.mem_finRange f))
  intro fs
  induction fs with
  | nil => intro m hm; rcases hm with h | h <;> [simp at h; exact h]
  | cons g gs ih =>
      intro m hm
      simp only [List.foldl_cons]
      apply ih
      rcases hm with hmem | hle
      · rcases List.mem_cons.mp hmem with rfl | hgs
        · exact Or.inr (le_max_right _ _)
        · exact Or.inl hgs
      · exact Or.inr (le_trans hle (le_max_left _ _))

private def domainKeys (P : CFProg) (w : Word) : List Word :=
  (List.finRange P.sig.length).flatMap (fun f =>
    (suffixEnvList w P.sig[f].1).map (fun ρ => encCFKey P.sig f (encCFEnv ρ)))

private theorem mem_domainKeys (P : CFProg) (w : Word) (f : Fin P.sig.length)
    (ρ : CFEnv P.sig[f].1) (hρ : IsSuffixEnv w ρ) :
    encCFKey P.sig f (encCFEnv ρ) ∈ domainKeys P w :=
  List.mem_flatMap.mpr ⟨f, List.mem_finRange f,
    List.mem_map.mpr ⟨ρ, mem_suffixEnvList_of_isSuffixEnv w ρ hρ, rfl⟩⟩

private theorem domainKeys_decode (P : CFProg) (w : Word) (keyW : Word)
    (hmem : keyW ∈ domainKeys P w) :
    ∃ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].1),
      IsSuffixEnv w ρ ∧ keyW = encCFKey P.sig f (encCFEnv ρ) := by
  dsimp only [domainKeys] at hmem
  rcases List.mem_flatMap.mp hmem with ⟨f, _, hmap⟩
  rcases List.mem_map.mp hmap with ⟨ρ, hρmem, rfl⟩
  have hρ : IsSuffixEnv w ρ := by
    suffices hs : ∀ {Γ : List CFBaseTy} (η : CFEnv Γ), η ∈ suffixEnvList w Γ → IsSuffixEnv w η from
      hs ρ hρmem
    intro Γ
    induction Γ with
    | nil => intro η hη; simp [suffixEnvList] at hη; subst hη; trivial
    | cons τ Γ ih =>
        intro η hη
        cases τ with
        | bool =>
            rcases List.mem_flatMap.mp hη with ⟨tl, htl, hpair⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
            rcases hpair with rfl | rfl
            · exact (isSuffixEnv_cons_iff (τ := .bool) false tl).mpr ⟨trivial, ih tl htl⟩
            · exact (isSuffixEnv_cons_iff (τ := .bool) true tl).mpr ⟨trivial, ih tl htl⟩
        | word =>
            rcases List.mem_flatMap.mp hη with ⟨u, hu, hmap'⟩
            rcases List.mem_map.mp hmap' with ⟨tl, htl, rfl⟩
            rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
            exact (isSuffixEnv_cons_iff (τ := .word) (w.drop j) tl).mpr
              ⟨⟨j, Nat.lt_succ_iff.mp (List.mem_range.mp hj), rfl⟩, ih tl htl⟩
  exact ⟨f, ρ, hρ, rfl⟩

private theorem domainKeys_length_le (P : CFProg) (w : Word) :
    (domainKeys P w).length ≤ P.sig.length * (w.length + 2) ^ maxArity P := by
  dsimp only [domainKeys]
  rw [List.length_flatMap]
  have hbound : ∀ fs : List (Fin P.sig.length),
      (fs.map (fun f => ((suffixEnvList w P.sig[f].1).map
        (fun ρ => encCFKey P.sig f (encCFEnv ρ))).length)).sum ≤
        fs.length * (w.length + 2) ^ maxArity P := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, List.length_map]
        have hf := suffixEnvList_length_le w P.sig[f].1
        have hp : (w.length + 2) ^ P.sig[f].1.length ≤ (w.length + 2) ^ maxArity P :=
          Nat.pow_le_pow_right (by omega) (arity_le_maxArity P f)
        have hstep : (suffixEnvList w P.sig[f].1).length ≤ (w.length + 2) ^ maxArity P :=
          le_trans hf hp
        have hmul : (fs.length + 1) * (w.length + 2) ^ maxArity P =
            (w.length + 2) ^ maxArity P + fs.length * (w.length + 2) ^ maxArity P := by ring
        rw [hmul]
        exact Nat.add_le_add hstep ih
  simpa only [List.length_finRange] using hbound (List.finRange P.sig.length)

private def entryFn (P : CFProg) : Fin P.sig.length := ⟨0, by dsimp [CFProg.sig]; omega⟩

private def entryEnv (P : CFProg) (w : Word) : CFEnv P.sig[entryFn P].1 :=
  CFEnv.cons w CFEnv.nil

private theorem entryEnv_isSuffix (P : CFProg) (w : Word) : IsSuffixEnv w (entryEnv P w) :=
  ⟨isSuffixOf_self w, trivial⟩

private theorem entryEnv_enc (P : CFProg) (w : Word) : encCFEnv (entryEnv P w) = pairWord w [] :=
  rfl

private theorem tblIter_fixpoint (P : CFProg) (w : Word) :
    ∃ n ≤ P.sig.length * (w.length + 2) ^ maxArity P,
      ∀ (f : Fin P.sig.length) (ρ : CFEnv P.sig[f].1), IsSuffixEnv w ρ →
        (lookupTblList f ρ (tblIter P w n)).isSome =
          (lookupTblList f ρ (tblIter P w (n + 1))).isSome := by
  classical
  let D : Finset Word := (domainKeys P w).toFinset
  let A : Nat → Finset Word := fun n =>
    D.filter (fun keyW => !(lookupTblW keyW (encCFTbl (tblIter P w n))).isEmpty)
  have hmono : ∀ n, A n ⊆ A (n + 1) := by
    intro n keyW hk
    simp only [A, Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    rcases domainKeys_decode P w keyW (List.mem_toFinset.mp hk.1) with ⟨f, ρ, _, rfl⟩
    rw [lookupTblW_eq f ρ (tblIter P w n), encCFOption_isEmpty] at hk
    rw [lookupTblW_eq f ρ (tblIter P w (n + 1)), encCFOption_isEmpty]
    cases hv : lookupTblList f ρ (tblIter P w n) with
    | none => simp [hv] at hk
    | some v => simp [tblIter_mono P w n f ρ v hv]
  have hcard : ∀ n, A n ⊆ D := fun n => Finset.filter_subset _ _
  suffices hfin : ∃ n ≤ D.card, A n = A (n + 1) by
    rcases hfin with ⟨n, hn, heq⟩
    have hD : D.card ≤ P.sig.length * (w.length + 2) ^ maxArity P :=
      le_trans (List.toFinset_card_le _) (domainKeys_length_le P w)
    refine ⟨n, le_trans hn hD, fun f ρ hρ => ?_⟩
    have hkD : encCFKey P.sig f (encCFEnv ρ) ∈ D := by
      simpa [D] using mem_domainKeys P w f ρ hρ
    have hmem : (encCFKey P.sig f (encCFEnv ρ) ∈ A n) ↔
        (encCFKey P.sig f (encCFEnv ρ) ∈ A (n + 1)) := by rw [heq]
    simp only [A, Finset.mem_filter, hkD, true_and] at hmem
    rw [lookupTblW_eq f ρ (tblIter P w n), encCFOption_isEmpty,
      lookupTblW_eq f ρ (tblIter P w (n + 1)), encCFOption_isEmpty] at hmem
    rcases h1 : lookupTblList f ρ (tblIter P w n) with _ | v1 <;>
      rcases h2 : lookupTblList f ρ (tblIter P w (n + 1)) with _ | v2 <;>
      simp [h1, h2] at hmem ⊢
  by_contra hno
  push Not at hno
  have hgrow : ∀ k ≤ D.card + 1, k ≤ (A k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
        have hlt : A k ⊂ A (k + 1) := ssubset_iff_subset_ne.mpr ⟨hmono k, hno k (by omega)⟩
        have hltc := Finset.card_lt_card hlt
        have := ih (by omega)
        omega
  have hbad := le_trans (hgrow (D.card + 1) le_rfl) (Finset.card_le_card (hcard (D.card + 1)))
  omega

private theorem tblIter_complete (P : CFProg) (L : Word → Bool)
    (hcomp : P.Computes L) (w : Word) :
    ∀ B, P.sig.length * (w.length + 2) ^ maxArity P + 1 ≤ B →
      lookupTblList (entryFn P) (entryEnv P w) (tblIter P w B) = some (L w) := by
  intro B hB
  rcases tblIter_fixpoint P w with ⟨n, _, hfix⟩
  have htbl_val : ∀ e ∈ tblIter P w n, IsSuffixVal w P.sig[e.fn].2 e.val :=
    fun e he => (tblIter_sound P w n e he).2
  have heq : ∀ (g : Fin P.sig.length) (η : CFEnv P.sig[g].1) (v : P.sig[g].2.denote),
      IsSuffixEnv w η →
      evalCFList (tblIter P w n) (P.body g) η = some v →
      lookupTblList g η (tblIter P w n) = some v := by
    intro g η v hη heval
    have hn1 : lookupTblList g η (tblIter P w (n + 1)) = some v := by
      dsimp only [tblIter]
      rw [stepPassList_lookup P w (tblIter P w n) htbl_val g η hη]
      exact heval
    have hisSome := hfix g η hη
    rw [hn1, Option.isSome_some] at hisSome
    cases hn0 : lookupTblList g η (tblIter P w n) with
    | none => simp [hn0] at hisSome
    | some v' =>
        have hv' := tblIter_mono P w n g η v' hn0
        rw [hn1] at hv'
        exact hv'.symm
  rcases hcomp w with ⟨fuel, hfuel⟩
  dsimp only [CFProg.eval] at hfuel
  have hbody_eq : evalCFExpr P.body fuel (P.body (entryFn P)) (entryEnv P w) =
      some (L w) := hfuel
  have hlist := (evalCFExpr_to_evalCFList_gen P.body w (tblIter P w n) heq).1 fuel
    (P.body (entryFn P)) (entryEnv P w) (L w) (entryEnv_isSuffix P w) hbody_eq
  have hlookn : lookupTblList (entryFn P) (entryEnv P w) (tblIter P w n) = some (L w) :=
    heq (entryFn P) (entryEnv P w) (L w) (entryEnv_isSuffix P w) hlist
  exact tblIter_mono_le P w (by omega) (entryFn P) (entryEnv P w) (L w) hlookn

private def uPow (C : Nat) : Nat → Word → Word
  | 0, _ => List.replicate C true
  | D + 1, w =>
      sndWord ((true :: true :: w).foldl (fun acc _ =>
        let rem := fstWord acc
        let out := sndWord acc
        if rem.isEmpty then acc
        else pairWord rem.tail (out ++ uPow C D w)) (pairWord (true :: true :: w) []))

private theorem uPow_length (C : Nat) :
    ∀ D w, (uPow C D w).length = C * (w.length + 2) ^ D
  | 0, w => by simp [uPow]
  | D + 1, w => by
      dsimp only [uPow]
      have hfold : ∀ (xs rem : Word) (out : Word), xs.length ≤ rem.length →
          (sndWord (xs.foldl (fun acc _ =>
            let r := fstWord acc
            let o := sndWord acc
            if r.isEmpty then acc
            else pairWord r.tail (o ++ uPow C D w)) (pairWord rem out))).length =
            out.length + xs.length * (uPow C D w).length := by
        intro xs
        induction xs with
        | nil => intro _ out _; simp [sndWord_pairWord]
        | cons _ xs ih =>
            intro rem out hle
            have hne : rem.isEmpty = false := by
              rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil]
              simp only [List.length_cons] at hle; omega
            simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, hne,
              Bool.false_eq_true, ↓reduceIte]
            rw [ih rem.tail (out ++ uPow C D w) (by simp only [List.length_cons, List.length_tail] at hle ⊢; omega)]
            simp only [List.length_append, List.length_cons]
            ring
      rw [hfold (true :: true :: w) (true :: true :: w) [] le_rfl, uPow_length C D w]
      simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.pow_succ]
      ring

private theorem core_uPow (C : Nat) : ∀ D, CorePolyTimeFn (uPow C D)
  | 0 => core_const (List.replicate C true)
  | D + 1 => by
      have ih := core_uPow C D
      let step : Bool → Word → Word → Word := fun _ acc w =>
        let rem := fstWord acc
        let out := sndWord acc
        if rem.isEmpty then acc
        else pairWord rem.tail (out ++ uPow C D w)
      have hstep : CorePolyTimeFn (fun p =>
          step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
        have hrem : CorePolyTimeFn (fun p => fstWord (fstWord (sndWord p))) :=
          core_fst_of (core_fst_of core_snd)
        have hout : CorePolyTimeFn (fun p => sndWord (fstWord (sndWord p))) :=
          core_snd_of (core_fst_of core_snd)
        have hprev : CorePolyTimeFn (fun p => uPow C D (sndWord (sndWord p))) :=
          core_comp ih (core_snd_of core_snd)
        exact (core_iteBool (core_isNil_of hrem) (core_fst_of core_snd)
          (core_pair (core_tailW_of hrem) (core_append hout hprev))).of_eq fun _ => rfl
      let Inv : Word → Word → Prop := fun w acc =>
        ∃ rem out, acc = pairWord rem out ∧ rem.length ≤ w.length + 2 ∧
          out.length + rem.length * (C * (w.length + 2) ^ D) ≤ (w.length + 2) * (C * (w.length + 2) ^ D)
      have hloop := core_loopBits_bounded
        (core_consBit_of (core_consBit_of core_id true) true)
        (core_pair (core_consBit_of (core_consBit_of core_id true) true) (core_const []))
        hstep Inv (C * 2 ^ (D + 1) + 8) (D + 1)
        (fun w => ⟨true :: true :: w, [], rfl, by simp, by simp⟩)
        (fun w _ acc ⟨rem, out, hacc, hrem, hpot⟩ => by
          have hw2_le : w.length + 2 ≤ 2 * (w.length + 1) := by omega
          have hpow_le : (w.length + 2) ^ (D + 1) ≤ 2 ^ (D + 1) * (w.length + 1) ^ (D + 1) := by
            rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hw2_le (D + 1)
          have hmul_pow : (w.length + 2) * (C * (w.length + 2) ^ D) = C * (w.length + 2) ^ (D + 1) := by
            rw [Nat.pow_succ]; ring
          have hout_le : out.length ≤ C * (w.length + 2) ^ (D + 1) := by
            have : rem.length * (C * (w.length + 2) ^ D) ≥ 0 := Nat.zero_le _
            omega
          have hpow1 : 1 ≤ (w.length + 1) ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
          have hw1 : w.length ≤ (w.length + 1) ^ (D + 1) :=
            le_trans (Nat.le_succ _) (Nat.le_self_pow (by omega) (w.length + 1))
          have hbig : acc.length ≤ (C * 2 ^ (D + 1) + 8) * (w.length + 1) ^ (D + 1) := by
            rw [hacc, pairWord_length]
            nlinarith
          refine ⟨hbig, ?_⟩
          rw [hacc]
          dsimp only [step]
          rw [fstWord_pairWord, sndWord_pairWord]
          cases hre : rem.isEmpty with
          | true => exact ⟨rem, out, rfl, hrem, hpot⟩
          | false =>
              have hrem_pos : 0 < rem.length := by
                rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff_ne_nil] at hre
                exact hre
              refine ⟨rem.tail, out ++ uPow C D w, rfl, by simp only [List.length_tail]; omega, ?_⟩
              rw [List.length_append, uPow_length C D w]
              have hrt : rem.tail.length + 1 = rem.length := by simp only [List.length_tail]; omega
              rw [← hrt, Nat.add_mul, Nat.one_mul] at hpot
              omega)
      exact (core_snd_of hloop).of_eq fun _ => rfl

private theorem tblIterW_eq (P : CFProg) (w : Word) (xs : List Bool) :
    xs.foldl (fun tbl _ => stepPassW P w tbl) [] = encCFTbl (tblIter P w xs.length) := by
  suffices h : ∀ (ys : List Bool) (n : Nat),
      ys.foldl (fun tbl _ => stepPassW P w tbl) (encCFTbl (tblIter P w n)) =
        encCFTbl (tblIter P w (n + ys.length)) by
    simpa [tblIter, encCFTbl] using h xs 0
  intro ys
  induction ys with
  | nil => intro n; simp
  | cons _ ys ih =>
      intro n
      simp only [List.foldl_cons, List.length_cons]
      rw [stepPassW_eq P w (tblIter P w n)]
      change ys.foldl (fun tbl _ => stepPassW P w tbl) (encCFTbl (tblIter P w (n + 1))) =
        encCFTbl (tblIter P w (n + (ys.length + 1)))
      rw [ih (n + 1), Nat.add_assoc, Nat.add_comm 1 ys.length]

private def cfBudgetW (P : CFProg) (w : Word) : Word :=
  true :: uPow (P.sig.length + 1) (maxArity P) w

private def cfTblFinalW (P : CFProg) (w : Word) : Word :=
  (cfBudgetW P w).foldl (fun tbl _ => stepPassW P w tbl) []

private theorem core_cfTblFinalW (P : CFProg) : CorePolyTimeFn (cfTblFinalW P) := by
  rcases stepPassW_len_bound P with ⟨Cstep, Dstep, _, hstepBd⟩
  have hbudgetCore : CorePolyTimeFn (cfBudgetW P) :=
    core_consBit_of (core_uPow (P.sig.length + 1) (maxArity P)) true
  let step : Bool → Word → Word → Word := fun _ tbl w => stepPassW P w tbl
  have hstepCore : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_comp (core_stepPassW P) (core_pair (core_snd_of core_snd) (core_fst_of core_snd))).of_eq
      fun p => by dsimp only [step]; rw [fstWord_pairWord, sndWord_pairWord]
  let Inv : Word → Word → Prop := fun w tbl => tbl.length ≤ Cstep * (w.length + 1) ^ Dstep
  exact (core_loopBits_bounded hbudgetCore (core_const []) hstepCore Inv Cstep Dstep
    (fun _ => Nat.zero_le _)
    (fun w _ tbl htbl => ⟨htbl, hstepBd w tbl⟩)).of_eq fun _ => rfl

private def cfEvalW (P : CFProg) (w : Word) : Word :=
  sndWord (lookupTblW (encCFKey P.sig (entryFn P) (encCFEnv (entryEnv P w))) (cfTblFinalW P w))

private theorem core_cfEvalW (P : CFProg) : CorePolyTimeFn (cfEvalW P) := by
  have hkey : CorePolyTimeFn (fun w => encCFKey P.sig (entryFn P) (encCFEnv (entryEnv P w))) :=
    (core_pair (core_const (List.replicate (entryFn P).1 true))
      (core_pair core_id (core_const []))).of_eq fun w => by
      simp [encCFKey, entryEnv_enc]
  have hpair : CorePolyTimeFn (fun w =>
      lookupTblW (encCFKey P.sig (entryFn P) (encCFEnv (entryEnv P w))) (cfTblFinalW P w)) :=
    (core_comp core_lookupTblW (core_pair hkey (core_cfTblFinalW P))).of_eq fun w => by
      rw [fstWord_pairWord, sndWord_pairWord]
  exact (core_snd_of hpair).of_eq fun _ => rfl

/-- Memoized bottom-up fixed-point simulation of a first-order `CONS`-free program
runs in polynomial time on a `BinaryMachine`. -/
theorem consFreeFO_implies_inBM_P {L : Word → Bool} (h : InConsFreeFO L) :
    ClockedAlternationCore.InBM_P L := by
  rcases h with ⟨P, hcomp⟩
  have hevalEq : ∀ w, cfEvalW P w = [L w] := fun w => by
    dsimp only [cfEvalW, cfTblFinalW]
    rw [tblIterW_eq P w (cfBudgetW P w)]
    have hbd : P.sig.length * (w.length + 2) ^ maxArity P + 1 ≤ (cfBudgetW P w).length := by
      dsimp only [cfBudgetW]
      rw [List.length_cons, uPow_length, Nat.add_mul, Nat.one_mul]
      have : 1 ≤ (w.length + 2) ^ maxArity P := Nat.one_le_pow _ _ (by omega)
      omega
    rw [lookupTblW_eq (entryFn P) (entryEnv P w) (tblIter P w (cfBudgetW P w).length)]
    rw [tblIter_complete P L hcomp w (cfBudgetW P w).length hbd]
    dsimp only [encCFOption, encCFVal]
    exact sndWord_pairWord [true] [L w]
  exact (inBM_P_iff_clockedInBM_P L).mp
    ((inBM_P_iff_corePolyTimeFn_singleton L).mpr
      ((core_cfEvalW P).of_eq fun w => hevalEq w))

end PNP.ConsFreePrograms
