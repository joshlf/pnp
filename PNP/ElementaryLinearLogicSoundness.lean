import PNP.ElementaryLinearLogicSoundnessCore

/-!
# Soundness Infrastructure Part I: Polynomial-Time `ELL2` Substitution (`expandBangListW`, `substGenW`)

This module implements and verifies the `CorePolyTimeFn` substitution primitives backing `ELL2`
soundness (`ELL2 ⊆ ELEMENTARY`) on physical 3-symbol `BinaryMachine` transducers:

1. **Unary List Utilities & Exponential Variable Expansion (`listLenW`, `expandBangListW`):**
   Computes length-prefixed exponential binder renamings (`expandBangListAux`) and captures
   variable expansions inside `CorePolyTimeFn`.
2. **Unified Linear & Exponential Traversal (`substGenW`, `substLin0W`, `substLin01W`, `substBang0W`):**
   Verifies a single preorder stack traversal over `encTokens t` computing capture-safe linear
   substitutions (`substLin0`, `substLin01`, `listToLinSubst`) and depth-0 exponential
   substitution (`substBang0`) inside `CorePolyTimeFn`.

Note: Unlike Olivier Laurent's Coq `Yalla` library (which formalizes standard Linear Logic without
elementary time complexity bounds or physical machine simulation), all reduction bounds and
`BinaryMachine` transducers constructed here target Kalmár `ELEMENTARY`.
-/

namespace PNP.ElementaryLinearLogic

open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

section SubstAndExpand

/-- Compute `[(f x).length == (g x).length]` in `CorePolyTimeFn`. -/
theorem core_lenEqW {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [(f x).length == (g x).length]) :=
  (core_eq (core_repTrueLen hf) (core_repTrueLen hg)).of_eq fun x => by
    congr 1
    by_cases h : (f x).length = (g x).length
    · simp only [h, beq_self_eq_true]
    · have hne : List.replicate (f x).length true ≠ List.replicate (g x).length true := fun he =>
        h (by simpa using congr_arg List.length he)
      simp only [beq_false_of_ne h, beq_false_of_ne hne]

/-- Compute unary list length `List.replicate ws.length true` from `encList ws`. -/
def listLenW (xsW : Word) : Word :=
  foldEncListRun (fun _ _ acc => true :: acc) xsW xsW [] (List.replicate (xsW.length + 1) true)

/-- `listLenW` belongs to `CorePolyTimeFn`. -/
theorem core_listLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => listLenW (f x)) := by
  have hbase : CorePolyTimeFn listLenW := by
    let stepFn : Word → Word → Word → Word := fun _ _ acc => true :: acc
    have hstep : CorePolyTimeFn (fun q => stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) :=
      core_consBit_of (core_snd_of core_snd) true
    have hmax : CorePolyTimeFn (fun u => List.replicate ((0 + 1) * (u.length + 1) ^ 1) true) :=
      core_polyBudget_of (core_const []) core_id 1
    refine (core_foldEncList (stepFn := stepFn) core_id (core_const []) hstep hmax).of_eq fun u => ?_
    simp [listLenW, stepFn]
  exact core_comp hbase hf

/-- Specification of `listLenW` on `encList ws`. -/
theorem listLenW_eq (ws : List Word) :
    listLenW (encList ws) = List.replicate ws.length true := by
  unfold listLenW
  rw [foldEncListRun_eq (ws := ws) rfl]
  let maxW := List.replicate ((encList ws).length + 1) true
  have hmax : maxW.length = (encList ws).length + 1 := List.length_replicate
  have hinv : ∀ (as : List Word) (k : Nat),
      k + as.length ≤ (encList ws).length →
      as.foldl (fun a _ => capLen (true :: a) maxW) (List.replicate k true) =
        List.replicate (k + as.length) true := by
    intro as
    induction as with
    | nil => intro k _; simp
    | cons a as ih =>
        intro k hk
        rw [List.foldl_cons]
        have hcap : (true :: List.replicate k true).length ≤ maxW.length := by
          simp only [List.length_cons, List.length_replicate] at hk ⊢
          omega
        rw [capLen_eq_of_le hcap]
        have hsucc : true :: List.replicate k true = List.replicate (k + 1) true :=
          (List.replicate_succ).symm
        rw [hsucc]
        have hres := ih (k + 1) (by simp only [List.length_cons] at hk; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 as.length] using hres
  have hcap0 : ([] : Word).length ≤ maxW.length := by simp
  rw [capLen_eq_of_le hcap0]
  simpa using hinv ws 0 (by simpa using encList_length_ge ws)

/-- Pure exponential environment for depth `d` bang substitution `substBang0 xs body`. -/
def bang0EnvAt (d : Nat) (xs : List Nat) (body : ELLTerm) (k : Nat) :
    Nat ⊕ List Nat × ELLTerm :=
  if k < d then .inl k
  else if k == d then .inr (xs.map (· + d), body)
  else .inl (k - 1)

/-- At depth `0`, `bang0EnvAt 0 xs body` equals `substBang0Env xs body`. -/
theorem bang0EnvAt_zero (xs : List Nat) (body : ELLTerm) :
    bang0EnvAt 0 xs body = substBang0Env xs body := by
  funext k
  cases k with
  | zero => simp [bang0EnvAt, substBang0Env]
  | succ k => simp [bang0EnvAt, substBang0Env]

/-- Lifting `bang0EnvAt d xs body` advances depth from `d` to `d + 1`. -/
theorem liftBangSubst_bang0EnvAt (d : Nat) (xs : List Nat) (body : ELLTerm) :
    liftBangSubst (bang0EnvAt d xs body) = bang0EnvAt (d + 1) xs body := by
  funext k
  cases k with
  | zero => simp [liftBangSubst, bang0EnvAt]
  | succ k =>
      simp only [liftBangSubst, bang0EnvAt]
      by_cases h1 : k < d
      · have h1' : k + 1 < d + 1 := by omega
        simp [h1, h1']
      · by_cases h2 : k = d
        · subst h2
          simp [List.map_map]
        · have h1' : ¬(k + 1 < d + 1) := by omega
          have h2' : (k == d) = false := beq_false_of_ne h2
          have h2'' : (k + 1 == d + 1) = false := beq_false_of_ne (by omega)
          simp only [h1, h1', h2', h2'', ↓reduceIte, Bool.false_eq_true]
          congr 1
          omega

@[simp] private theorem renLin_fun_id (u : ELLTerm) : renLin (fun x => x) u = u := renLin_id u

@[simp] private theorem renBang_fun_id (u : ELLTerm) : renBang (fun x => x) u = u := renBang_id u

@[simp] private theorem renLin_add_zero (u : ELLTerm) : renLin (· + 0) u = u := by
  have h : (· + 0 : Nat → Nat) = id := funext Nat.add_zero
  rw [h]
  exact renLin_id u

@[simp] private theorem renBang_add_zero (u : ELLTerm) : renBang (· + 0) u = u := by
  have h : (· + 0 : Nat → Nat) = id := funext Nat.add_zero
  rw [h]
  exact renBang_id u

/-- Pure linear environment at depth `(dL, dB)` for unified linear substitution. -/
def genLinEnvAt (drop : Bool) (dL dB : Nat) (σ : List ELLTerm) (i : Nat) : ELLTerm :=
  if i < dL then .var i
  else match σ[i - dL]? with
    | some u => renLin (· + dL) (renBang (· + dB) u)
    | none => .var (if drop then i - σ.length else i)

/-- At `(0, 0)` with `drop = true` and `[u]`, `genLinEnvAt` equals `substLin0Env u`. -/
theorem genLinEnvAt_substLin0 (u : ELLTerm) :
    genLinEnvAt true 0 0 [u] = substLin0Env u := by
  funext i
  cases i with
  | zero => simp [genLinEnvAt, substLin0Env]
  | succ i => simp [genLinEnvAt, substLin0Env]

/-- At `(0, 0)` with `drop = true` and `[u, v]`, `genLinEnvAt` equals `substLin01Env u v`. -/
theorem genLinEnvAt_substLin01 (u v : ELLTerm) :
    genLinEnvAt true 0 0 [u, v] = substLin01Env u v := by
  funext i
  rcases i with _ | _ | i
  · simp [genLinEnvAt, substLin01Env]
  · simp [genLinEnvAt, substLin01Env]
  · simp [genLinEnvAt, substLin01Env]

/-- At `(0, 0)` with `drop = false`, `genLinEnvAt` equals `listToLinSubst σ`. -/
theorem genLinEnvAt_listToLinSubst (σ : List ELLTerm) :
    genLinEnvAt false 0 0 σ = listToLinSubst σ := by
  funext i
  simp only [genLinEnvAt, listToLinSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  cases h : σ[i]? with
  | none => rfl
  | some u => simp [Option.getD]

private theorem renLin_renLin_add (a b : Nat) (t : ELLTerm) :
    renLin (· + a) (renLin (· + b) t) = renLin (· + (b + a)) t := by
  rw [renLin_renLin]
  congr 1
  funext x
  omega

private theorem renBang_renBang_add (a b : Nat) (t : ELLTerm) :
    renBang (· + a) (renBang (· + b) t) = renBang (· + (b + a)) t := by
  rw [renBang_renBang]
  congr 1
  funext x
  omega

/-- Linear binder lifting advances `dL` to `dL + 1` in `genLinEnvAt`. -/
theorem liftLinSubst_genLinEnvAt (drop : Bool) (dL dB : Nat) (σ : List ELLTerm) :
    liftLinSubst (genLinEnvAt drop dL dB σ) = genLinEnvAt drop (dL + 1) dB σ := by
  funext i
  cases i with
  | zero => simp [liftLinSubst, genLinEnvAt]
  | succ i =>
      simp only [liftLinSubst, genLinEnvAt]
      by_cases hi : i < dL
      · have hi1 : i + 1 < dL + 1 := by omega
        simp [hi, hi1, renLin]
      · have hi1 : ¬(i + 1 < dL + 1) := by omega
        have hsub : i + 1 - (dL + 1) = i - dL := by omega
        simp only [hi, hi1, hsub, ↓reduceIte]
        cases h : σ[i - dL]? with
        | some u =>
            simp only [renLin_renLin_add]
        | none =>
            have hge : σ.length ≤ i - dL := List.getElem?_eq_none_iff.mp h
            have hle : σ.length ≤ i := by omega
            cases drop
            · simp [renLin]
            · simp only [renLin, ↓reduceIte]
              congr 1
              omega

/-- Pair binder lifting advances `dL` to `dL + 2` in `genLinEnvAt`. -/
theorem liftLinSubst2_genLinEnvAt (drop : Bool) (dL dB : Nat) (σ : List ELLTerm) :
    liftLinSubst2 (genLinEnvAt drop dL dB σ) = genLinEnvAt drop (dL + 2) dB σ := by
  unfold liftLinSubst2
  rw [liftLinSubst_genLinEnvAt, liftLinSubst_genLinEnvAt]

/-- Exponential binder lifting advances `dB` to `dB + 1` in `genLinEnvAt`. -/
theorem shiftBangLinSubst_genLinEnvAt (drop : Bool) (dL dB : Nat) (σ : List ELLTerm) :
    shiftBangLinSubst (genLinEnvAt drop dL dB σ) = genLinEnvAt drop dL (dB + 1) σ := by
  funext i
  simp only [shiftBangLinSubst, genLinEnvAt]
  by_cases hi : i < dL
  · simp [hi, renBang]
  · simp only [hi, ↓reduceIte]
    cases σ[i - dL]? with
    | some u =>
        simp only [renLin_renBang_comm, renBang_renBang_add]
    | none =>
        simp [renBang]

/-- Step helper for `expandBangListW` packing `(listLenW xsW, (ysW, xsW, bodyW, dBW))`. -/
private def expandBangStepFn (u yW acc : Word) : Word :=
  let xsLenW := fstWord u
  let p := sndWord u
  let xsW := fstWord (sndWord p)
  let bodyW := fstWord (sndWord (sndWord p))
  let dBW := sndWord (sndWord (sndWord p))
  let ys'W := fstWord acc
  let sigmaW := fstWord (sndWord acc)
  let offW := sndWord (sndWord acc)
  if yW.length == dBW.length then
    let ys'New := ys'W ++ shiftNatListW xsW [] dBW
    let termW := shiftW [] bodyW [] offW
    let sigmaNew := sigmaW ++ pairWord termW []
    pairWord ys'New (pairWord sigmaNew (offW ++ xsLenW))
  else
    let yOut := if decide (yW.length < dBW.length) then yW else yW.tail
    let ys'New := ys'W ++ pairWord yOut []
    let termW := pairWord (pairWord [] offW) []
    let sigmaNew := sigmaW ++ pairWord termW []
    pairWord ys'New (pairWord sigmaNew (true :: offW))

/-- Polynomial buffer budget for `expandBangListW` (factored out to avoid eager `whnf`). -/
private def expandMaxW (ysW xsW bodyW dBW : Word) : Word :=
  List.replicate ((127 + 1) * ((ysW ++ xsW ++ bodyW ++ dBW).length + 4) ^ 4) true

/-- Compute `(ys', σ)` of `expandBangListAux (bang0EnvAt d xs body) 0 ys` in `CorePolyTimeFn`. -/
def expandBangListW (ysW xsW bodyW dBW : Word) : Word :=
  let p := pairWord ysW (pairWord xsW (pairWord bodyW dBW))
  let u := pairWord (listLenW xsW) p
  let initAcc := pairWord [] (pairWord [] [])
  let maxW := expandMaxW ysW xsW bodyW dBW
  let res := foldEncListRun expandBangStepFn u ysW initAcc maxW
  pairWord (fstWord res) (fstWord (sndWord res))

/-- `expandBangStepFn` belongs to `CorePolyTimeFn`. -/
private theorem core_expandBangStepFn :
    CorePolyTimeFn (fun q =>
      expandBangStepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  let uF : Word → Word := fun q => fstWord q
  let yF : Word → Word := fun q => fstWord (sndWord q)
  let accF : Word → Word := fun q => sndWord (sndWord q)
  have hu := core_fst
  have hy := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  let pF : Word → Word := fun q => sndWord (uF q)
  let xsLenF : Word → Word := fun q => fstWord (uF q)
  let xsF : Word → Word := fun q => fstWord (sndWord (pF q))
  let bodyF : Word → Word := fun q => fstWord (sndWord (sndWord (pF q)))
  let dBF : Word → Word := fun q => sndWord (sndWord (sndWord (pF q)))
  let ys'F : Word → Word := fun q => fstWord (accF q)
  let sigF : Word → Word := fun q => fstWord (sndWord (accF q))
  let offF : Word → Word := fun q => sndWord (sndWord (accF q))
  have hp := core_snd_of hu
  have hxsL := core_fst_of hu
  have hxs := core_fst_of (core_snd_of hp)
  have hbody := core_fst_of (core_snd_of (core_snd_of hp))
  have hdB := core_snd_of (core_snd_of (core_snd_of hp))
  have hys' := core_fst_of hacc
  have hsig := core_fst_of (core_snd_of hacc)
  have hoff := core_snd_of (core_snd_of hacc)
  have hEq := core_lenEqW hy hdB
  have hMatch := core_pair
    (core_append hys' (core_shiftNatList hxs (core_const []) hdB))
    (core_pair
      (core_append hsig (core_pair (core_shiftW (core_const []) hbody (core_const []) hoff) (core_const [])))
      (core_append hoff hxsL))
  have hyOut := core_iteBool (core_ltLen hy hdB) hy (core_tailW_of hy)
  have hMiss := core_pair
    (core_append hys' (core_pair hyOut (core_const [])))
    (core_pair
      (core_append hsig (core_pair (core_pair (core_pair (core_const []) hoff) (core_const [])) (core_const [])))
      (core_consBit_of hoff true))
  exact core_iteBool hEq hMatch hMiss

/-- Packed `CorePolyTimeFn` base theorem for `expandBangListW`. -/
private theorem expandBangListW_coreBase :
    CorePolyTimeFn (fun p =>
      expandBangListW (fstWord p) (fstWord (sndWord p))
        (fstWord (sndWord (sndWord p))) (sndWord (sndWord (sndWord p)))) := by
  let ysF : Word → Word := fun p => fstWord p
  let xsF : Word → Word := fun p => fstWord (sndWord p)
  let bF : Word → Word := fun p => fstWord (sndWord (sndWord p))
  let dF : Word → Word := fun p => sndWord (sndWord (sndWord p))
  have hys := core_fst
  have hxs := core_fst_of core_snd
  have hb := core_fst_of (core_snd_of core_snd)
  have hd := core_snd_of (core_snd_of core_snd)
  have huS := core_snd
  have hysU := core_comp hys huS
  have hxsU := core_comp hxs huS
  have hbU := core_comp hb huS
  have hdU := core_comp hd huS
  let argF : Word → Word := fun u =>
    let p := sndWord u
    ((ysF p ++ xsF p) ++ bF p) ++ dF p ++ List.replicate 3 true
  have harg : CorePolyTimeFn argF :=
    core_append (core_append (core_append (core_append hysU hxsU) hbU) hdU)
      (core_const (List.replicate 3 true))
  have hmax : CorePolyTimeFn (fun u => expandMaxW (ysF (sndWord u)) (xsF (sndWord u))
      (bF (sndWord u)) (dF (sndWord u))) :=
    (core_polyBudget_of (core_const (List.replicate 127 true)) harg 4).of_eq fun u => by
      dsimp only [expandMaxW, argF]
      have hc : (List.replicate 127 true).length + 1 = 127 + 1 := by simp
      have ha : (((ysF (sndWord u) ++ xsF (sndWord u) ++ bF (sndWord u) ++ dF (sndWord u)) ++
          List.replicate 3 true).length + 1) =
          (ysF (sndWord u) ++ xsF (sndWord u) ++ bF (sndWord u) ++ dF (sndWord u)).length + 4 := by
        simp only [List.length_append, List.length_replicate]
      rw [hc, ha]
  have hfold := core_foldEncList hysU (core_const (pairWord [] (pairWord [] [])))
    core_expandBangStepFn hmax
  have hres := core_pair (core_fst_of hfold) (core_fst_of (core_snd_of hfold))
  let uPackF : Word → Word := fun p =>
    pairWord (listLenW (xsF p)) (pairWord (ysF p) (pairWord (xsF p) (pairWord (bF p) (dF p))))
  have huPack : CorePolyTimeFn uPackF :=
    core_pair (core_listLen hxs) (core_pair hys (core_pair hxs (core_pair hb hd)))
  refine (core_comp hres huPack).of_eq fun p => ?_
  dsimp only [uPackF, expandBangListW, ysF, xsF, bF, dF]
  simp only [fstWord_pairWord, sndWord_pairWord]

/-- Composition wrapper for `expandBangListW` in `CorePolyTimeFn`. -/
theorem core_expandBangList {hyFn hxFn hbFn hdFn : Word → Word}
    (hy : CorePolyTimeFn hyFn) (hx : CorePolyTimeFn hxFn)
    (hb : CorePolyTimeFn hbFn) (hd : CorePolyTimeFn hdFn) :
    CorePolyTimeFn (fun x => expandBangListW (hyFn x) (hxFn x) (hbFn x) (hdFn x)) :=
  (core_comp expandBangListW_coreBase (core_pair hy (core_pair hx (core_pair hb hd)))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- Bound on `encNatList (xs.map (· + d))` length. -/
private theorem encNatList_add_length_le (d : Nat) :
    ∀ xs : List Nat, (encNatList (xs.map (· + d))).length ≤ (encNatList xs).length + 2 * xs.length * d
  | [] => by simp [encNatList]
  | x :: xs => by
      have ih := encNatList_add_length_le d xs
      simp only [List.map_cons, encNatList_cons, pairWord_length, List.length_replicate,
        List.length_cons]
      have hmul : 2 * (xs.length + 1) * d = 2 * xs.length * d + 2 * d := by
        rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]
      rw [hmul]
      omega

/-- Shared arithmetic congruence for unary `encTermW_renLin_shift_le` cases. -/
private theorem encTermW_renLin_unary_aux (tok : Word) {a1 b1 off : Nat}
    (h1 : a1 ≤ b1 + 4 * b1 * off) :
    2 * tok.length + a1 + 1 ≤
      (2 * tok.length + b1 + 1) + 4 * (2 * tok.length + b1 + 1) * off := by
  have h42 : 4 * (2 * tok.length) * off = 8 * tok.length * off := by
    rw [← Nat.mul_assoc 4 2, show (4 * 2 : Nat) = 8 from rfl]
  have hmul : 4 * (2 * tok.length + b1 + 1) * off =
      8 * tok.length * off + 4 * b1 * off + 4 * off := by
    rw [Nat.mul_add 4, Nat.mul_add 4, Nat.add_mul, Nat.add_mul, h42, Nat.mul_one]
  rw [hmul]
  omega

/-- Shared arithmetic congruence for binary `encTermW_renLin_shift_le` cases. -/
private theorem encTermW_renLin_binary_aux (tok : Word) {a1 a2 b1 b2 off : Nat}
    (h1 : a1 ≤ b1 + 4 * b1 * off) (h2 : a2 ≤ b2 + 4 * b2 * off) :
    2 * tok.length + (a1 + a2) + 1 ≤
      (2 * tok.length + (b1 + b2) + 1) + 4 * (2 * tok.length + (b1 + b2) + 1) * off := by
  have h42 : 4 * (2 * tok.length) * off = 8 * tok.length * off := by
    rw [← Nat.mul_assoc 4 2, show (4 * 2 : Nat) = 8 from rfl]
  have hmul : 4 * (2 * tok.length + (b1 + b2) + 1) * off =
      8 * tok.length * off + (4 * b1 * off + 4 * b2 * off) + 4 * off := by
    rw [Nat.mul_add 4, Nat.mul_add 4, Nat.mul_add 4, Nat.add_mul, Nat.add_mul, Nat.add_mul, h42,
      Nat.mul_one]
  rw [hmul]
  omega

/-- Bound on encoded length under `renLin (shiftAbove cut off)`. -/
private theorem encTermW_renLin_shift_le (cut off : Nat) :
    ∀ t : ELLTerm,
      (encTermW (renLin (shiftAbove cut off) t)).length ≤
        (encTermW t).length + 4 * (encTermW t).length * off
  | .var i => by
      have hs : shiftAbove cut off i ≤ i + off := by unfold shiftAbove; split_ifs <;> omega
      simp only [renLin, encTermW, encTokens, tokVar, encList_cons, encList_nil,
        pairWord_length, List.length_nil, List.length_replicate]
      have hmul : 2 * off ≤ 4 * (2 * (2 * 0 + i + 1) + 0 + 1) * off :=
        Nat.mul_le_mul_right off (by omega)
      omega
  | .unit => by simp [renLin]
  | .box _ _ => by simp [renLin]
  | .lam t => by
      have ih := encTermW_renLin_shift_le (cut + 1) off t
      simpa [renLin, liftRen_shiftAbove, encTermW, encTokens, encList_cons, pairWord_length] using
        encTermW_renLin_unary_aux tokLam ih
  | .tlam t => by
      have ih := encTermW_renLin_shift_le cut off t
      simpa [renLin, encTermW, encTokens, encList_cons, pairWord_length] using
        encTermW_renLin_unary_aux tokTlam ih
  | .tapp t => by
      have ih := encTermW_renLin_shift_le cut off t
      simpa [renLin, encTermW, encTokens, encList_cons, pairWord_length] using
        encTermW_renLin_unary_aux tokTapp ih
  | .app t u => by
      have iht := encTermW_renLin_shift_le cut off t
      have ihu := encTermW_renLin_shift_le cut off u
      simpa [renLin, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length] using encTermW_renLin_binary_aux tokApp iht ihu
  | .pair t u => by
      have iht := encTermW_renLin_shift_le cut off t
      have ihu := encTermW_renLin_shift_le cut off u
      simpa [renLin, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length] using encTermW_renLin_binary_aux tokPair iht ihu
  | .letPair p t => by
      have ihp := encTermW_renLin_shift_le cut off p
      have iht := encTermW_renLin_shift_le (cut + 2) off t
      simpa [renLin, liftRen2_shiftAbove, encTermW, encTokens, encList_cons, encList_append,
        List.length_append, pairWord_length] using encTermW_renLin_binary_aux tokLetPair ihp iht
  | .letUnit u t => by
      have ihu := encTermW_renLin_shift_le cut off u
      have iht := encTermW_renLin_shift_le cut off t
      simpa [renLin, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length] using encTermW_renLin_binary_aux tokLetUnit ihu iht
  | .letBang e t => by
      have ihe := encTermW_renLin_shift_le cut off e
      have iht := encTermW_renLin_shift_le cut off t
      simpa [renLin, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length] using encTermW_renLin_binary_aux tokLetBang ihe iht

/-- Exact specification of `expandBangListAux (bang0EnvAt d xs body)` output length. -/
private theorem expandBangListAux_bounds (d : Nat) (xs : List Nat) (body : ELLTerm) :
    ∀ (ys : List Nat) (off : Nat),
      let r := expandBangListAux (bang0EnvAt d xs body) off ys
      (encNatList r.1).length ≤ ys.length * ((encNatList xs).length + 2 * xs.length * d + 2) +
          (encNatList ys).length ∧
        (encList (r.2.1.map encTermW)).length ≤
          ys.length * (2 * ((encTermW body).length + 4 * (encTermW body).length *
            (off + ys.length * (xs.length + 1))) + 10 * (off + ys.length * (xs.length + 1)) + 30) ∧
        r.2.2 ≤ off + ys.length * (xs.length + 1)
  | [], off => by simp [expandBangListAux, encNatList]
  | y :: ys, off => by
      dsimp only
      simp only [expandBangListAux]
      have hsplit : bang0EnvAt d xs body y =
          if y < d then .inl y else if y == d then .inr (xs.map (· + d), body) else .inl (y - 1) := rfl
      rw [hsplit]
      by_cases hy : y = d
      · have hne : ¬(y < d) := by omega
        have heq : (y == d) = true := beq_iff_eq.mpr hy
        simp only [hne, heq, ↓reduceIte, List.length_map]
        have ih := expandBangListAux_bounds d xs body ys (off + xs.length)
        dsimp only at ih
        rcases hrec : expandBangListAux (bang0EnvAt d xs body) (off + xs.length) ys with ⟨ys', σ, offF⟩
        rw [hrec] at ih
        dsimp only at ih
        have hxs_len := encNatList_add_length_le d xs
        have hbx_len : (encTermW (renLin (· + off) body)).length ≤
            (encTermW body).length + 4 * (encTermW body).length * off := by
          have hle := encTermW_renLin_shift_le 0 off body
          rwa [shiftAbove_zero] at hle
        refine ⟨?_, ?_, ?_⟩
        · rw [encNatList_append]
          simp only [List.length_append, List.length_cons, encNatList_cons, pairWord_length,
            List.length_replicate]
          have hmul : (ys.length + 1) * ((encNatList xs).length + 2 * xs.length * d + 2) =
              ys.length * ((encNatList xs).length + 2 * xs.length * d + 2) +
                ((encNatList xs).length + 2 * xs.length * d + 2) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hmul]
          omega
        · simp only [List.map_cons, encList_cons, pairWord_length, List.length_cons]
          let O₁ := off + xs.length + ys.length * (xs.length + 1)
          let O₂ := off + (ys.length + 1) * (xs.length + 1)
          have hO : O₁ ≤ O₂ := by
            dsimp only [O₁, O₂]
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hoffO : off ≤ O₂ := by omega
          have hB₁ : (encTermW body).length + 4 * (encTermW body).length * O₁ ≤
              (encTermW body).length + 4 * (encTermW body).length * O₂ := by
            apply Nat.add_le_add_left
            rw [Nat.mul_assoc 4, Nat.mul_assoc 4]
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hO)
          have hB₂ : (encTermW body).length + 4 * (encTermW body).length * off ≤
              (encTermW body).length + 4 * (encTermW body).length * O₂ := by
            apply Nat.add_le_add_left
            rw [Nat.mul_assoc 4, Nat.mul_assoc 4]
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hoffO)
          let K := 2 * ((encTermW body).length + 4 * (encTermW body).length * O₂) + 10 * O₂ + 30
          have hK_ih : (encList (σ.map encTermW)).length ≤ ys.length * K := by
            refine Nat.le_trans ih.2.1 (Nat.mul_le_mul_left ys.length ?_)
            dsimp only [K, O₁, O₂] at hB₁ hO ⊢
            omega
          have hK_head : 2 * (encTermW (renLin (· + off) body)).length + 1 ≤ K := by
            dsimp only [K]
            omega
          have hmul : (ys.length + 1) * K = ys.length * K + K := by rw [Nat.add_mul, Nat.one_mul]
          change _ ≤ (ys.length + 1) * K
          rw [hmul]
          omega
        · simp only [List.length_cons]
          have hmul : (ys.length + 1) * (xs.length + 1) =
              ys.length * (xs.length + 1) + (xs.length + 1) := by rw [Nat.add_mul, Nat.one_mul]
          rw [hmul]
          omega
      · have ih := expandBangListAux_bounds d xs body ys (off + 1)
        dsimp only at ih
        have hne : (y == d) = false := beq_false_of_ne hy
        have hif : (if y < d then Sum.inl y else if (y == d) = true then
            Sum.inr (xs.map (· + d), body) else Sum.inl (y - 1)) =
            Sum.inl (if y < d then y else y - 1) := by
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> rfl
        rw [hif]
        dsimp only
        rcases hrec : expandBangListAux (bang0EnvAt d xs body) (off + 1) ys with ⟨ys', σ, offF⟩
        rw [hrec] at ih
        dsimp only at ih
        refine ⟨?_, ?_, ?_⟩
        · simp only [encNatList_cons, pairWord_length, List.length_replicate, List.length_cons]
          have hle : (if y < d then y else y - 1) ≤ y := by split_ifs <;> omega
          have hmul : (ys.length + 1) * ((encNatList xs).length + 2 * xs.length * d + 2) =
              ys.length * ((encNatList xs).length + 2 * xs.length * d + 2) +
                ((encNatList xs).length + 2 * xs.length * d + 2) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hmul]
          omega
        · simp only [List.map_cons, encList_cons, pairWord_length, List.length_cons]
          let O₁ := off + 1 + ys.length * (xs.length + 1)
          let O₂ := off + (ys.length + 1) * (xs.length + 1)
          have hO : O₁ ≤ O₂ := by
            dsimp only [O₁, O₂]
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hB₁ : (encTermW body).length + 4 * (encTermW body).length * O₁ ≤
              (encTermW body).length + 4 * (encTermW body).length * O₂ := by
            apply Nat.add_le_add_left
            rw [Nat.mul_assoc 4, Nat.mul_assoc 4]
            exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hO)
          let K := 2 * ((encTermW body).length + 4 * (encTermW body).length * O₂) + 10 * O₂ + 30
          have hK_ih : (encList (σ.map encTermW)).length ≤ ys.length * K := by
            refine Nat.le_trans ih.2.1 (Nat.mul_le_mul_left ys.length ?_)
            dsimp only [K, O₁, O₂] at hB₁ hO ⊢
            omega
          have hvar_len : (encTermW (.var off)).length = 2 * off + 3 := by
            simp [encTermW, encTokens, tokVar, encList_cons, encList_nil, pairWord_length]
            omega
          have hK_head : 2 * (2 * off + 3) + 1 ≤ K := by
            dsimp only [K, O₂]
            omega
          have hmul : (ys.length + 1) * K = ys.length * K + K := by rw [Nat.add_mul, Nat.one_mul]
          change _ ≤ (ys.length + 1) * K
          rw [hvar_len, hmul]
          omega
        · simp only [List.length_cons]
          have hmul : (ys.length + 1) * (xs.length + 1) =
              ys.length * (xs.length + 1) + (xs.length + 1) := by rw [Nat.add_mul, Nat.one_mul]
          rw [hmul]
          omega

/-- Specification of `expandBangListW` on encoded inputs. -/
theorem expandBangListW_eq (ys xs : List Nat) (body : ELLTerm) (d : Nat) :
    let r := expandBangListAux (bang0EnvAt d xs body) 0 ys
    expandBangListW (encNatList ys) (encNatList xs) (encTermW body) (List.replicate d true) =
      pairWord (encNatList r.1) (encList (r.2.1.map encTermW)) := by
  unfold expandBangListW
  dsimp only
  have hrem : encNatList ys = encList (ys.map (fun n => List.replicate n true)) := rfl
  have hxsLen : listLenW (encNatList xs) = List.replicate xs.length true := by
    change listLenW (encList (xs.map (fun n => List.replicate n true))) = _
    rw [listLenW_eq, List.length_map]
  rw [foldEncListRun_eq hrem, hxsLen]
  let ysW := encNatList ys
  let xsW := encNatList xs
  let bodyW := encTermW body
  let dBW := List.replicate d true
  let N := (ysW ++ xsW ++ bodyW ++ dBW).length + 4
  let maxW := expandMaxW ysW xsW bodyW dBW
  have hmax_len : maxW.length = 128 * N ^ 4 := by
    simp [maxW, expandMaxW, N]
  have hN_ys : ys.length ≤ N := by
    have h1 : ys.length ≤ ysW.length := by
      simpa [ysW, encNatList, List.length_map] using
        encList_length_ge (ys.map (fun n => List.replicate n true))
    simp only [N, List.length_append]
    omega
  have hN_xs : xs.length ≤ N := by
    have h1 : xs.length ≤ xsW.length := by
      simpa [xsW, encNatList, List.length_map] using
        encList_length_ge (xs.map (fun n => List.replicate n true))
    simp only [N, List.length_append]
    omega
  have hN_b : bodyW.length ≤ N := by simp only [N, List.length_append]; omega
  have hN_d : d ≤ N := by simp only [N, dBW, List.length_append, List.length_replicate]; omega
  have hN_xsW : xsW.length ≤ N := by simp only [N, List.length_append]; omega
  have hN_ysW : ysW.length ≤ N := by simp only [N, List.length_append]; omega
  have hinv : ∀ (as : List Nat) (accYs : List Nat) (accSig : List ELLTerm) (off : Nat),
      (encNatList (accYs ++ (expandBangListAux (bang0EnvAt d xs body) off as).1)).length ≤
        ys.length * (xsW.length + 2 * xs.length * d + 2) + ysW.length →
      (encList ((accSig ++
        (expandBangListAux (bang0EnvAt d xs body) off as).2.1).map encTermW)).length ≤ 32 * N ^ 4 →
      off + as.length * (xs.length + 1) ≤ ys.length * (xs.length + 1) →
      (as.map (fun n => List.replicate n true)).foldl
        (fun a yW => capLen (expandBangStepFn (pairWord (List.replicate xs.length true)
          (pairWord ysW (pairWord xsW (pairWord bodyW dBW)))) yW a) maxW)
        (pairWord (encNatList accYs) (pairWord (encList (accSig.map encTermW)) (List.replicate off true))) =
      pairWord (encNatList (accYs ++ (expandBangListAux (bang0EnvAt d xs body) off as).1))
        (pairWord (encList ((accSig ++
          (expandBangListAux (bang0EnvAt d xs body) off as).2.1).map encTermW))
          (List.replicate (expandBangListAux (bang0EnvAt d xs body) off as).2.2 true)) := by
    intro as
    induction as with
    | nil =>
        intro accYs accSig off _ _ _
        simp [expandBangListAux]
    | cons y as ih =>
        intro accYs accSig off hys_b hsig_b hoff_b
        simp only [List.map_cons, List.foldl_cons, expandBangListAux]
        simp only [expandBangListAux] at hys_b hsig_b
        have hstep_match : expandBangStepFn (pairWord (List.replicate xs.length true)
            (pairWord ysW (pairWord xsW (pairWord bodyW dBW))))
            (List.replicate y true)
            (pairWord (encNatList accYs) (pairWord (encList (accSig.map encTermW))
              (List.replicate off true))) =
            if y = d then
              pairWord (encNatList (accYs ++ xs.map (· + d)))
                (pairWord (encList ((accSig ++ [renLin (· + off) body]).map encTermW))
                  (List.replicate (off + xs.length) true))
            else
              let y' := if y < d then y else y - 1
              pairWord (encNatList (accYs ++ [y']))
                (pairWord (encList ((accSig ++ [ELLTerm.var off]).map encTermW))
                  (List.replicate (off + 1) true)) := by
          unfold expandBangStepFn
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, dBW]
          by_cases hy : y = d
          · have hsn : shiftNatListW xsW [] (List.replicate d true) =
                encNatList (xs.map (shiftAbove 0 d)) := by
              simpa [xsW] using shiftNatListW_eq xs 0 d
            have hsw : shiftW [] bodyW [] (List.replicate off true) =
                encTermW (renLin (shiftAbove 0 off) body) := by
              simpa [bodyW] using shiftW_lin_eq body 0 off
            simp only [hy, beq_self_eq_true, ↓reduceIte, hsn, hsw, shiftAbove_zero]
            rw [encNatList_append]
            simp only [List.map_append, List.map_cons, List.map_nil, encList_append,
              encList_cons, encList_nil]
            congr 2
            rw [← List.replicate_add]
          · have hbeq : (y == d) = false := beq_false_of_ne hy
            simp only [hy, hbeq, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt : y < d
            · rw [decide_eq_true hlt]
              simp only [↓reduceIte, hlt, List.map_append, List.map_cons, List.map_nil,
                encList_append, encList_cons, encList_nil, List.replicate_succ]
              rw [encNatList_append]
              rfl
            · have hypos : 1 ≤ y := by omega
              rw [decide_eq_false hlt]
              simp only [Bool.false_eq_true, ↓reduceIte, hlt, List.map_append, List.map_cons,
                List.map_nil, encList_append, encList_cons, encList_nil, List.replicate_succ]
              have htail : (List.replicate y true).tail = List.replicate (y - 1) true := by
                cases y with
                | zero => omega
                | succ m => rfl
              rw [htail, encNatList_append]
              rfl
        rw [hstep_match]
        have hstep_le : ∀ {A : List Nat} {B : List ELLTerm} {C : Nat},
            (encNatList A).length ≤ ys.length * (xsW.length + 2 * xs.length * d + 2) + ysW.length →
            (encList (B.map encTermW)).length ≤ 32 * N ^ 4 →
            C ≤ ys.length * (xs.length + 1) →
            (pairWord (encNatList A) (pairWord (encList (B.map encTermW)) (List.replicate C true))).length ≤
              maxW.length := by
          intro A B C hA hB hC
          have h1 : ys.length * (xsW.length + 2 * xs.length * d + 2) ≤ N * (N + 2 * N * N + 2) := by
            apply Nat.mul_le_mul hN_ys
            have hxd : 2 * xs.length * d ≤ 2 * N * N :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 hN_xs) hN_d
            omega
          have h2 : N * (N + 2 * N * N + 2) ≤ 4 * N ^ 3 := by
            have hN4 : 4 ≤ N := by
              simp only [N]
              omega
            have hsq : N * N = N ^ 2 := (Nat.pow_two N).symm
            have hcb : N * N ^ 2 = N ^ 3 := by rw [← Nat.pow_succ']
            have h1N : 1 ≤ N := by omega
            have hNN : N ≤ N * N := Nat.le_mul_of_pos_right N h1N
            have h2NN : 2 ≤ N * N := Nat.le_trans (by omega) hNN
            have hinner : N + 2 * N * N + 2 ≤ 4 * N * N := by
              rw [Nat.mul_assoc 2, Nat.mul_assoc 4]
              omega
            calc N * (N + 2 * N * N + 2) ≤ N * (4 * N * N) := Nat.mul_le_mul_left N hinner
              _ = 4 * (N * (N * N)) := by simp [Nat.mul_assoc, Nat.mul_left_comm]
              _ = 4 * N ^ 3 := by rw [hsq, hcb]
          have h3 : C ≤ N * (N + 1) := Nat.le_trans hC (Nat.mul_le_mul hN_ys (by omega))
          have hN4 : 4 ≤ N := by
            simp only [N]
            omega
          have hN3_le_4 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have hN1_le_4 : N ≤ N ^ 4 := Nat.le_self_pow (by omega) _
          have hN2_le_4 : N * (N + 1) ≤ 2 * N ^ 4 := by
            have h11 : N + 1 ≤ 2 * N := by omega
            have hm : N * (N + 1) ≤ 2 * (N * N) := by
              have := Nat.mul_le_mul_left N h11
              rw [Nat.mul_left_comm] at this
              exact this
            have h24 : N * N ≤ N ^ 4 := by
              rw [← Nat.pow_two]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have hA8 : 2 * (encNatList A).length ≤ 10 * N ^ 4 := by
            have h8 : 8 * N ^ 3 ≤ 8 * N ^ 4 := Nat.mul_le_mul_left 8 hN3_le_4
            have h2N : 2 * ysW.length ≤ 2 * N ^ 4 :=
              Nat.mul_le_mul_left 2 (Nat.le_trans hN_ysW hN1_le_4)
            have hA_bound : (encNatList A).length ≤ 4 * N ^ 3 + ysW.length := by omega
            omega
          have hB64 : 2 * (encList (B.map encTermW)).length ≤ 64 * N ^ 4 := by
            calc 2 * (encList (B.map encTermW)).length ≤ 2 * (32 * N ^ 4) := Nat.mul_le_mul_left 2 hB
              _ = 64 * N ^ 4 := by rw [← Nat.mul_assoc 2 32]
          have h1_le : 2 ≤ N ^ 4 := Nat.le_trans (by omega) hN1_le_4
          rw [pairWord_length, pairWord_length, List.length_replicate, hmax_len]
          omega
        have hmul_xs : (as.length + 1) * (xs.length + 1) =
            as.length * (xs.length + 1) + (xs.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp only [List.length_cons, hmul_xs] at hoff_b
        by_cases hy : y = d
        · simp only [hy, bang0EnvAt, lt_self_iff_false, beq_self_eq_true, ↓reduceIte,
            List.length_map] at hys_b hsig_b ⊢
          rcases hrec : expandBangListAux (bang0EnvAt d xs body) (off + xs.length) as with ⟨ys', σ, offF⟩
          rw [hrec] at hys_b hsig_b
          have hys_sub : (encNatList ((accYs ++ xs.map (· + d)) ++ ys')).length ≤
              ys.length * (xsW.length + 2 * xs.length * d + 2) + ysW.length := by
            simpa [List.append_assoc] using hys_b
          have hsig_sub : (encList (((accSig ++ [renLin (· + off) body]) ++ σ).map encTermW)).length ≤
              32 * N ^ 4 := by
            simpa [List.append_assoc] using hsig_b
          have hA_le : (encNatList (accYs ++ xs.map (· + d))).length ≤
              ys.length * (xsW.length + 2 * xs.length * d + 2) + ysW.length := by
            refine Nat.le_trans ?_ hys_sub
            rw [encNatList_append (accYs ++ xs.map (· + d)) ys', List.length_append]
            omega
          have hB_le : (encList ((accSig ++ [renLin (· + off) body]).map encTermW)).length ≤
              32 * N ^ 4 := by
            refine Nat.le_trans ?_ hsig_sub
            simp only [List.map_append, encList_append, List.length_append]
            omega
          have hcap := hstep_le (A := accYs ++ xs.map (· + d))
            (B := accSig ++ [renLin (· + off) body]) (C := off + xs.length) hA_le hB_le (by omega)
          rw [capLen_eq_of_le hcap]
          have hres := ih (accYs ++ xs.map (· + d)) (accSig ++ [renLin (· + off) body]) (off + xs.length)
            (by rw [hrec]; exact hys_sub) (by rw [hrec]; exact hsig_sub) (by omega)
          rw [hrec] at hres
          simpa [List.append_assoc] using hres
        · have hy' : bang0EnvAt d xs body y = .inl (if y < d then y else y - 1) := by
            have hne : (y == d) = false := beq_false_of_ne hy
            simp only [bang0EnvAt, hne, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> rfl
          rw [hy'] at hys_b hsig_b ⊢
          dsimp only at hys_b hsig_b ⊢
          simp only [hy, ↓reduceIte]
          rcases hrec : expandBangListAux (bang0EnvAt d xs body) (off + 1) as with ⟨ys', σ, offF⟩
          rw [hrec] at hys_b hsig_b
          have hys_sub : (encNatList ((accYs ++ [if y < d then y else y - 1]) ++ ys')).length ≤
              ys.length * (xsW.length + 2 * xs.length * d + 2) + ysW.length := by
            simpa [List.append_assoc] using hys_b
          have hsig_sub : (encList (((accSig ++ [ELLTerm.var off]) ++ σ).map encTermW)).length ≤
              32 * N ^ 4 := by
            simpa [List.append_assoc] using hsig_b
          have hA_le : (encNatList (accYs ++ [if y < d then y else y - 1])).length ≤
              ys.length * (xsW.length + 2 * xs.length * d + 2) + ysW.length := by
            refine Nat.le_trans ?_ hys_sub
            rw [encNatList_append (accYs ++ [if y < d then y else y - 1]) ys', List.length_append]
            omega
          have hB_le : (encList ((accSig ++ [ELLTerm.var off]).map encTermW)).length ≤
              32 * N ^ 4 := by
            refine Nat.le_trans ?_ hsig_sub
            simp only [List.map_append, encList_append, List.length_append]
            omega
          have hcap := hstep_le (A := accYs ++ [if y < d then y else y - 1])
            (B := accSig ++ [ELLTerm.var off]) (C := off + 1) hA_le hB_le (by omega)
          rw [capLen_eq_of_le hcap]
          have hres := ih (accYs ++ [if y < d then y else y - 1]) (accSig ++ [ELLTerm.var off]) (off + 1)
            (by rw [hrec]; exact hys_sub) (by rw [hrec]; exact hsig_sub) (by omega)
          rw [hrec] at hres
          simpa [List.append_assoc] using hres
  have hinit_le : (pairWord [] (pairWord [] [])).length ≤ maxW.length := by
    rw [pairWord_length, pairWord_length, List.length_nil, hmax_len]
    have h4 : 4 ≤ N := by simp only [N]; omega
    have hpow : 4 ≤ N ^ 4 := Nat.le_trans h4 (Nat.le_self_pow (by omega) _)
    omega
  change pairWord (fstWord _) (fstWord (sndWord _)) = _
  rw [capLen_eq_of_le hinit_le]
  have hbnds := expandBangListAux_bounds d xs body ys 0
  dsimp only at hbnds
  rcases hres0 : expandBangListAux (bang0EnvAt d xs body) 0 ys with ⟨ys', σ, offF⟩
  rw [hres0] at hbnds
  have hsig_top : (encList (σ.map encTermW)).length ≤ 32 * N ^ 4 := by
    have hO : ys.length * (xs.length + 1) ≤ N * (N + 1) := Nat.mul_le_mul hN_ys (by omega)
    have h11 : N + 1 ≤ 2 * N := by simp only [N]; omega
    have hN1 : 1 ≤ N := by simp only [N]; omega
    have hN2 : N * (N + 1) ≤ 2 * N ^ 2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul_left N h11
      rw [Nat.mul_left_comm] at this
      exact this
    have hB : bodyW.length + 4 * bodyW.length * (0 + ys.length * (xs.length + 1)) ≤
        N + 8 * N ^ 3 := by
      have hm1 : bodyW.length * (ys.length * (xs.length + 1)) ≤ N * (2 * N ^ 2) :=
        Nat.mul_le_mul hN_b (by omega)
      have hm2 : N * (2 * N ^ 2) = 2 * N ^ 3 := by
        rw [Nat.mul_left_comm, ← Nat.pow_succ']
      have hm4 : 4 * (bodyW.length * (ys.length * (xs.length + 1))) ≤ 8 * N ^ 3 := by
        have := Nat.mul_le_mul_left 4 hm1
        rw [hm2, ← Nat.mul_assoc 4 2] at this
        exact this
      rw [Nat.zero_add, Nat.mul_assoc 4]
      omega
    have hK : 2 * (bodyW.length + 4 * bodyW.length * (0 + ys.length * (xs.length + 1))) +
        10 * (0 + ys.length * (xs.length + 1)) + 30 ≤ 32 * N ^ 3 := by
      have hN4 : 4 ≤ N := by simp only [N]; omega
      have h13 : N ≤ N ^ 3 := Nat.le_self_pow (by omega) _
      have h4N2 : 4 * N ^ 2 ≤ N ^ 3 := by
        rw [show N ^ 3 = N * N ^ 2 from by rw [← Nat.pow_succ']]
        exact Nat.mul_le_mul_right (N ^ 2) hN4
      have hconst : 30 ≤ N ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hN4 3)
      have h2B : 2 * (bodyW.length + 4 * bodyW.length * (0 + ys.length * (xs.length + 1))) ≤
          2 * N + 16 * N ^ 3 := by
        have := Nat.mul_le_mul_left 2 hB
        omega
      have h10O : 10 * (0 + ys.length * (xs.length + 1)) ≤ 20 * N ^ 2 := by
        have := Nat.mul_le_mul_left 10 (Nat.le_trans (by omega) hN2)
        omega
      have h2N3 : 2 * N ≤ 2 * N ^ 3 := Nat.mul_le_mul_left 2 h13
      omega
    have hmul : ys.length * (2 * (bodyW.length + 4 * bodyW.length * (0 + ys.length * (xs.length + 1))) +
        10 * (0 + ys.length * (xs.length + 1)) + 30) ≤ N * (32 * N ^ 3) :=
      Nat.mul_le_mul hN_ys hK
    have hp4 : N * (32 * N ^ 3) = 32 * N ^ 4 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    dsimp only [bodyW] at hmul
    exact Nat.le_trans hbnds.2.1 (Nat.le_trans hmul (by rw [hp4]))
  have hfold := hinv ys [] [] 0
    (by simpa [hres0] using hbnds.1)
    (by simpa [hres0] using hsig_top)
    (by omega)
  have hfold' : (ys.map (fun n => List.replicate n true)).foldl
      (fun a yW => capLen (expandBangStepFn (pairWord (List.replicate xs.length true)
        (pairWord ysW (pairWord xsW (pairWord bodyW dBW)))) yW a) maxW)
      (pairWord [] (pairWord [] [])) =
      pairWord (encNatList ys') (pairWord (encList (σ.map encTermW)) (List.replicate offF true)) := by
    simpa [hres0, encNatList] using hfold
  rw [hfold', fstWord_pairWord, sndWord_pairWord, fstWord_pairWord]

/-! ### Unified Linear and Exponential Substitution (`substGenW`) -/

/-- Local non-private bound on `encFrame` length. -/
private theorem local_encFrame_length_le {m dL dB dLM dBM : Nat}
    (hm : m ≤ 2) (hL : dL ≤ dLM) (hB : dB ≤ dBM) :
    (encFrame (m, dL, dB)).length ≤ 2 * dLM + dBM + 6 := by
  simp only [encFrame, mkFrameW, pairWord_length, List.length_replicate]
  omega

/-- Local non-private bound on `encStack` length. -/
private theorem local_encStack_length_le :
    ∀ {fs : List FrameSpec} {dLM dBM : Nat},
      FrameStackBounded fs dLM dBM →
      (encStack fs).length ≤ fs.length * (4 * dLM + 2 * dBM + 13)
  | [], _, _, _ => by simp [encStack]
  | ⟨m, dL, dB⟩ :: gs, dLM, dBM, h => by
      have hg := h (m, dL, dB) List.mem_cons_self
      dsimp only at hg
      have hgs := local_encStack_length_le (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hlen := local_encFrame_length_le hg.1 hg.2.1 hg.2.2
      simp only [encStack, List.map_cons, encList_cons, pairWord_length, List.length_cons] at hgs ⊢
      have hmul : (gs.length + 1) * (4 * dLM + 2 * dBM + 13) =
          gs.length * (4 * dLM + 2 * dBM + 13) + (4 * dLM + 2 * dBM + 13) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul]
      omega

/-- Cons equation for `encStack`. -/
private theorem encStack_cons (f : FrameSpec) (fs : List FrameSpec) :
    encStack (f :: fs) = pairWord (encFrame f) (encStack fs) := rfl

/-- Every term has at least one token. -/
theorem encTokens_pos : ∀ t : ELLTerm, 1 ≤ (encTokens t).length
  | .var _ | .unit | .box _ _ => by simp [encTokens]
  | .lam _ | .tlam _ | .tapp _ => by simp [encTokens]
  | .app _ _ | .pair _ _ | .letPair _ _ | .letUnit _ _ | .letBang _ _ => by
      simp [encTokens]

/-- Every encoded term is a non-empty `Word`. -/
theorem encTermW_ne_nil (t : ELLTerm) : encTermW t ≠ [] := by
  have h1 : 1 ≤ (encTokens t).length := encTokens_pos t
  have h2 : (encTokens t).length ≤ (encTermW t).length := encList_length_ge (encTokens t)
  intro h
  rw [h, List.length_nil] at h2
  omega

/-- Every unary constructor dominates the encoded length of its child term. -/
theorem encTermW_child_lam (t : ELLTerm) : (encTermW t).length ≤ (encTermW (.lam t)).length := by
  simp only [encTermW, encTokens, encList_cons, pairWord_length]
  omega

/-- Every `tlam` dominates the encoded length of its child term. -/
theorem encTermW_child_tlam (t : ELLTerm) : (encTermW t).length ≤ (encTermW (.tlam t)).length := by
  simp only [encTermW, encTokens, encList_cons, pairWord_length]
  omega

/-- Every `tapp` dominates the encoded length of its child term. -/
theorem encTermW_child_tapp (t : ELLTerm) : (encTermW t).length ≤ (encTermW (.tapp t)).length := by
  simp only [encTermW, encTokens, encList_cons, pairWord_length]
  omega

/-- Every `box` dominates the encoded lengths of `encNatList ys` and its body. -/
theorem encTermW_box_parts (ys : List Nat) (body : ELLTerm) :
    (encNatList ys).length ≤ (encTermW (.box ys body)).length ∧
      (encTermW body).length ≤ (encTermW (.box ys body)).length := by
  simp only [encTermW, encTokens, encList_cons, pairWord_length, tokBox]
  omega

/-- Every binary constructor dominates the encoded lengths of both children. -/
theorem encTermW_binary_children (tok : Word) (a b : ELLTerm) :
    (encTermW a).length ≤ (encList (tok :: encTokens a ++ encTokens b)).length ∧
      (encTermW b).length ≤ (encList (tok :: encTokens a ++ encTokens b)).length := by
  simp only [encTermW, encList_cons, encList_append, pairWord_length, List.length_append]
  omega

/-- Bound on `encNatList (xs.map (shiftAbove cut off))` length. -/
private theorem encNatList_shiftAbove_le (cut off : Nat) :
    ∀ xs : List Nat,
      (encNatList (xs.map (shiftAbove cut off))).length ≤ (encNatList xs).length + 2 * xs.length * off
  | [] => by simp [encNatList]
  | x :: xs => by
      have ih := encNatList_shiftAbove_le cut off xs
      have hs : shiftAbove cut off x ≤ x + off := by
        unfold shiftAbove
        split_ifs <;> omega
      simp only [List.map_cons, encNatList_cons, pairWord_length, List.length_replicate,
        List.length_cons]
      have hmul : 2 * (xs.length + 1) * off = 2 * xs.length * off + 2 * off := by
        rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]
      rw [hmul]
      omega

/-- Bound on encoded length under `renBang (shiftAbove cut off)`. -/
theorem encTermW_renBang_shift_le (cut off : Nat) :
    ∀ t : ELLTerm,
      (encTermW (renBang (shiftAbove cut off) t)).length ≤
        (encTermW t).length + 4 * (encTermW t).length * off
  | .var i => by
      simp only [renBang]
      omega
  | .unit => by simp [renBang]
  | .lam t => by
      have ih := encTermW_renBang_shift_le cut off t
      simp only [renBang, encTermW, encTokens, encList_cons, pairWord_length]
      exact encTermW_renLin_unary_aux tokLam ih
  | .app t u => by
      have iht := encTermW_renBang_shift_le cut off t
      have ihu := encTermW_renBang_shift_le cut off u
      simpa [renBang, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length, Nat.add_assoc] using encTermW_renLin_binary_aux tokApp iht ihu
  | .pair t u => by
      have iht := encTermW_renBang_shift_le cut off t
      have ihu := encTermW_renBang_shift_le cut off u
      simpa [renBang, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length, Nat.add_assoc] using encTermW_renLin_binary_aux tokPair iht ihu
  | .letPair p t => by
      have ihp := encTermW_renBang_shift_le cut off p
      have iht := encTermW_renBang_shift_le cut off t
      simpa [renBang, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length, Nat.add_assoc] using encTermW_renLin_binary_aux tokLetPair ihp iht
  | .letUnit u t => by
      have ihu := encTermW_renBang_shift_le cut off u
      have iht := encTermW_renBang_shift_le cut off t
      simpa [renBang, encTermW, encTokens, encList_cons, encList_append, List.length_append,
        pairWord_length, Nat.add_assoc] using encTermW_renLin_binary_aux tokLetUnit ihu iht
  | .letBang e t => by
      have ihe := encTermW_renBang_shift_le cut off e
      have iht := encTermW_renBang_shift_le (cut + 1) off t
      simpa [renBang, liftRen_shiftAbove, encTermW, encTokens, encList_cons, encList_append,
        List.length_append, pairWord_length, Nat.add_assoc] using
        encTermW_renLin_binary_aux tokLetBang ihe iht
  | .tlam t => by
      have ih := encTermW_renBang_shift_le cut off t
      simp only [renBang, encTermW, encTokens, encList_cons, pairWord_length]
      exact encTermW_renLin_unary_aux tokTlam ih
  | .tapp t => by
      have ih := encTermW_renBang_shift_le cut off t
      simp only [renBang, encTermW, encTokens, encList_cons, pairWord_length]
      exact encTermW_renLin_unary_aux tokTapp ih
  | .box ys body => by
      have hys := encNatList_shiftAbove_le cut off ys
      have hys_len : ys.length ≤ (encNatList ys).length := by
        simpa [encNatList, List.length_map] using
          encList_length_ge (ys.map (fun n => List.replicate n true))
      simp only [renBang, encTermW, encTokens, encList_cons, pairWord_length, tokBox,
        List.length_replicate]
      have hys_w : 4 * ys.length * off ≤ 4 * (encNatList ys).length * off := by
        rw [Nat.mul_assoc 4, Nat.mul_assoc 4]
        exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right off hys_len)
      have h22 : 2 * (2 * ys.length * off) = 4 * ys.length * off := by
        rw [← Nat.mul_assoc 2 (2 * ys.length), ← Nat.mul_assoc 2 2, show (2 * 2 : Nat) = 4 from rfl]
      have h48 : 4 * (encNatList ys).length * off ≤ 8 * (encNatList ys).length * off := by
        rw [show (8 : Nat) = 4 + 4 from rfl, Nat.add_mul 4 4, Nat.add_mul]
        omega
      have hmul : 4 * (2 * (20 + (encNatList ys).length + 1) +
          (encList (encTokens body)).length + 1) * off =
          8 * (encNatList ys).length * off + 4 * (encList (encTokens body)).length * off +
            172 * off := by
        have h42 : 4 * (2 * (20 + (encNatList ys).length + 1)) * off =
            8 * (encNatList ys).length * off + 168 * off := by
          rw [show 2 * (20 + (encNatList ys).length + 1) = 2 * (encNatList ys).length + 42 by omega]
          rw [Nat.mul_add 4, Nat.add_mul]
          rw [← Nat.mul_assoc 4 2, show (4 * 2 : Nat) = 8 from rfl]
        rw [Nat.mul_add 4, Nat.mul_add 4, Nat.add_mul, Nat.add_mul, h42, Nat.mul_one]
        omega
      rw [hmul]
      omega

/-- Every `u ∈ σ` satisfies `(encTermW u).length ≤ (encList (σ.map encTermW)).length`. -/
private theorem encTermW_mem_le_encList {σ : List ELLTerm} {u : ELLTerm} (hu : u ∈ σ) :
    (encTermW u).length ≤ (encList (σ.map encTermW)).length := by
  induction σ with
  | nil => cases hu
  | cons a σ ih =>
      simp only [List.mem_cons] at hu
      simp only [List.map_cons, encList_cons, pairWord_length]
      rcases hu with rfl | hmem
      · omega
      · have := ih hmem
        omega

/-- Shared unary multiplicative length bound helper for substitution lemmas. -/
private theorem encSubst_unary_mul {tok : Word} {t t' : ELLTerm} {K : Nat}
    (ih : (encTermW t').length ≤ (encTermW t).length + (encTokens t).length * K) :
    (encList (tok :: encTokens t')).length ≤
      (encList (tok :: encTokens t)).length + (tok :: encTokens t).length * K := by
  simp only [encTermW, encList_cons, pairWord_length, List.length_cons] at ih ⊢
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Shared binary multiplicative length bound helper for substitution lemmas. -/
private theorem encSubst_binary_mul {tok : Word} {a a' b b' : ELLTerm} {K : Nat}
    (iha : (encTermW a').length ≤ (encTermW a).length + (encTokens a).length * K)
    (ihb : (encTermW b').length ≤ (encTermW b).length + (encTokens b).length * K) :
    (encList (tok :: (encTokens a' ++ encTokens b'))).length ≤
      (encList (tok :: (encTokens a ++ encTokens b))).length +
        (tok :: (encTokens a ++ encTokens b)).length * K := by
  simp only [encTermW, encList_cons, encList_append, pairWord_length, List.length_cons,
    List.length_append] at iha ihb ⊢
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  omega

/-- Linear substitution `genLinEnvAt` length bound in terms of token count and `Smax`. -/
theorem encTermW_substLin_genLinEnvAt_le (drop : Bool) (dLM dBM Smax : Nat)
    (σ : List ELLTerm) (hS : ∀ u ∈ σ, (encTermW u).length ≤ Smax) :
    ∀ (dL dB : Nat) (s : ELLTerm),
      dL + 2 * (encTokens s).length ≤ dLM →
      dB + (encTokens s).length ≤ dBM →
      (encTermW (substLin (genLinEnvAt drop dL dB σ) s)).length ≤
        (encTermW s).length + (encTokens s).length * ((1 + 4 * dLM) * (1 + 4 * dBM) * Smax)
  | dL, dB, .var i, hdL, hdB => by
      simp only [substLin, encTokens, List.length_singleton, Nat.one_mul] at hdL hdB ⊢
      unfold genLinEnvAt
      by_cases hi : i < dL
      · simp only [hi, ↓reduceIte]
        omega
      · simp only [hi, ↓reduceIte]
        cases hget : σ[i - dL]? with
        | none =>
            dsimp only
            simp only [encTermW, encTokens, tokVar, encList_cons, encList_nil,
              pairWord_length, List.length_nil, List.length_replicate]
            have hle : (if drop = true then i - σ.length else i) ≤ i := by
              split_ifs <;> omega
            omega
        | some u =>
            dsimp only
            have hu : (encTermW u).length ≤ Smax := hS u (List.mem_of_getElem? hget)
            have hb : (encTermW (renBang (· + dB) u)).length ≤
                (1 + 4 * dBM) * Smax := by
              have h1 := encTermW_renBang_shift_le 0 dB u
              rw [shiftAbove_zero] at h1
              have h4 : 4 * (encTermW u).length * dB ≤ 4 * Smax * dBM :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hu) (by omega)
              have hmul : (1 + 4 * dBM) * Smax = Smax + 4 * Smax * dBM := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 4, Nat.mul_comm dBM Smax,
                  ← Nat.mul_assoc 4]
              omega
            have hl : (encTermW (renLin (· + dL) (renBang (· + dB) u))).length ≤
                (1 + 4 * dLM) * ((1 + 4 * dBM) * Smax) := by
              have h1 := encTermW_renLin_shift_le 0 dL (renBang (· + dB) u)
              rw [shiftAbove_zero] at h1
              have h4 : 4 * (encTermW (renBang (· + dB) u)).length * dL ≤
                  4 * ((1 + 4 * dBM) * Smax) * dLM :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hb) (by omega)
              have hmul : (1 + 4 * dLM) * ((1 + 4 * dBM) * Smax) =
                  (1 + 4 * dBM) * Smax + 4 * ((1 + 4 * dBM) * Smax) * dLM := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 4,
                  Nat.mul_comm dLM ((1 + 4 * dBM) * Smax), ← Nat.mul_assoc 4]
              omega
            rw [Nat.mul_assoc]
            omega
  | _, _, .unit, _, _ | _, _, .box _ _, _, _ => by
      simp only [substLin]
      omega
  | dL, dB, .lam t, hdL, hdB => by
      have ht : (encTokens (.lam t)).length = 1 + (encTokens t).length := by
        simp [encTokens, Nat.add_comm]
      rw [substLin, liftLinSubst_genLinEnvAt]
      exact encSubst_unary_mul (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS
        (dL + 1) dB t (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .tlam t, hdL, hdB => by
      have ht : (encTokens (.tlam t)).length = 1 + (encTokens t).length := by
        simp [encTokens, Nat.add_comm]
      exact encSubst_unary_mul (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS
        dL dB t (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .tapp t, hdL, hdB => by
      have ht : (encTokens (.tapp t)).length = 1 + (encTokens t).length := by
        simp [encTokens, Nat.add_comm]
      exact encSubst_unary_mul (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS
        dL dB t (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .app t u, hdL, hdB => by
      have ht : (encTokens (.app t u)).length = 1 + (encTokens t).length + (encTokens u).length := by
        simp [encTokens, List.length_append]; omega
      have ht1 := encTokens_pos t
      have hu1 := encTokens_pos u
      exact encSubst_binary_mul
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB t
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB u
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .pair t u, hdL, hdB => by
      have ht : (encTokens (.pair t u)).length = 1 + (encTokens t).length + (encTokens u).length := by
        simp [encTokens, List.length_append]; omega
      have ht1 := encTokens_pos t
      have hu1 := encTokens_pos u
      exact encSubst_binary_mul
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB t
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB u
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .letPair p t, hdL, hdB => by
      have ht : (encTokens (.letPair p t)).length = 1 + (encTokens p).length + (encTokens t).length := by
        simp [encTokens, List.length_append]; omega
      have hp1 := encTokens_pos p
      have ht1 := encTokens_pos t
      rw [substLin, liftLinSubst2_genLinEnvAt]
      exact encSubst_binary_mul
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB p
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS (dL + 2) dB t
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .letUnit u t, hdL, hdB => by
      have ht : (encTokens (.letUnit u t)).length = 1 + (encTokens u).length + (encTokens t).length := by
        simp [encTokens, List.length_append]; omega
      have hu1 := encTokens_pos u
      have ht1 := encTokens_pos t
      exact encSubst_binary_mul
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB u
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB t
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
  | dL, dB, .letBang e t, hdL, hdB => by
      have ht : (encTokens (.letBang e t)).length = 1 + (encTokens e).length + (encTokens t).length := by
        simp [encTokens, List.length_append]; omega
      have he1 := encTokens_pos e
      have ht1 := encTokens_pos t
      rw [substLin, shiftBangLinSubst_genLinEnvAt]
      exact encSubst_binary_mul
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL dB e
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))
        (encTermW_substLin_genLinEnvAt_le drop dLM dBM Smax σ hS dL (dB + 1) t
          (by rw [ht] at hdL; omega) (by rw [ht] at hdB; omega))

/-- Arithmetic helper bounding `expandBangListAux` output list and sigma sizes under `M ≥ 64`. -/
private theorem expandBangListAux_bounds_M {M dB : Nat} {xs ys : List Nat} {bodySubst : ELLTerm}
    (hM : 64 ≤ M) (hxsM : (encNatList xs).length ≤ M) (hysM : (encNatList ys).length ≤ M)
    (hbM : (encTermW bodySubst).length ≤ M) (hdB : dB ≤ 2 * M) :
    let r := expandBangListAux (bang0EnvAt dB xs bodySubst) 0 ys
    (encNatList r.1).length ≤ 6 * M ^ 3 ∧ (encList (r.2.1.map encTermW)).length ≤ 32 * M ^ 4 := by
  have hbnds := expandBangListAux_bounds dB xs bodySubst ys 0
  dsimp only at hbnds ⊢
  have hxs_len : xs.length ≤ M := by
    have h1 : xs.length ≤ (encNatList xs).length := by
      simpa [encNatList, List.length_map] using
        encList_length_ge (xs.map (fun n => List.replicate n true))
    omega
  have hys_len : ys.length ≤ M := by
    have h1 : ys.length ≤ (encNatList ys).length := by
      simpa [encNatList, List.length_map] using
        encList_length_ge (ys.map (fun n => List.replicate n true))
    omega
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) _
  have hM13 : M ≤ M ^ 3 := Nat.le_self_pow (by omega) _
  have hM23 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM3 : 4 * M ^ 2 ≤ M ^ 3 := by
    rw [show M ^ 3 = M * M ^ 2 from by rw [← Nat.pow_succ']]
    exact Nat.mul_le_mul_right (M ^ 2) (by omega : 4 ≤ M)
  have h64M2 : 64 * M ^ 2 ≤ M ^ 3 := by
    rw [show M ^ 3 = M * M ^ 2 from by rw [← Nat.pow_succ']]
    exact Nat.mul_le_mul_right (M ^ 2) hM
  refine ⟨?_, ?_⟩
  · have hxd : 2 * xs.length * dB ≤ 4 * M ^ 2 := by
      have h1 : 2 * xs.length * dB ≤ 2 * M * (2 * M) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hxs_len) hdB
      have h2 : 2 * M * (2 * M) = 4 * M ^ 2 := by
        rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm M 2, ← Nat.mul_assoc 2 2]
      omega
    have h1 : ys.length * ((encNatList xs).length + 2 * xs.length * dB + 2) ≤
        M * (M + 4 * M ^ 2 + 2) :=
      Nat.mul_le_mul hys_len (by omega)
    have h2 : M * (M + 4 * M ^ 2 + 2) ≤ 5 * M ^ 3 := by
      have h2M : 2 * M ≤ M ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul_right M (by omega : 2 ≤ M)
      have hinner : M + 4 * M ^ 2 + 2 ≤ 5 * M ^ 2 := by omega
      calc M * (M + 4 * M ^ 2 + 2) ≤ M * (5 * M ^ 2) := Nat.mul_le_mul_left M hinner
        _ = 5 * M ^ 3 := by rw [Nat.mul_left_comm, ← Nat.pow_succ']
    omega
  · have hO : 0 + ys.length * (xs.length + 1) ≤ M * (M + 1) := by
      rw [Nat.zero_add]
      exact Nat.mul_le_mul hys_len (by omega)
    have hM11 : M + 1 ≤ 2 * M := by omega
    have hN2 : M * (M + 1) ≤ 2 * M ^ 2 := by
      rw [Nat.pow_two]
      have := Nat.mul_le_mul_left M hM11
      rw [Nat.mul_left_comm] at this
      exact this
    have hB : (encTermW bodySubst).length +
        4 * (encTermW bodySubst).length * (0 + ys.length * (xs.length + 1)) ≤ M + 8 * M ^ 3 := by
      have hm1 : (encTermW bodySubst).length * (0 + ys.length * (xs.length + 1)) ≤ M * (2 * M ^ 2) :=
        Nat.mul_le_mul hbM (by omega)
      have hm2 : M * (2 * M ^ 2) = 2 * M ^ 3 := by
        rw [Nat.mul_left_comm, ← Nat.pow_succ']
      have hm4 : 4 * ((encTermW bodySubst).length * (0 + ys.length * (xs.length + 1))) ≤ 8 * M ^ 3 := by
        have := Nat.mul_le_mul_left 4 hm1
        rw [hm2, ← Nat.mul_assoc 4 2] at this
        exact this
      rw [Nat.mul_assoc 4]
      omega
    have hconst : 30 ≤ M ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left (by omega : 4 ≤ M) 3)
    have hK : 2 * ((encTermW bodySubst).length +
        4 * (encTermW bodySubst).length * (0 + ys.length * (xs.length + 1))) +
        10 * (0 + ys.length * (xs.length + 1)) + 30 ≤ 32 * M ^ 3 := by
      have h2B : 2 * ((encTermW bodySubst).length +
          4 * (encTermW bodySubst).length * (0 + ys.length * (xs.length + 1))) ≤
          2 * M + 16 * M ^ 3 := by
        have := Nat.mul_le_mul_left 2 hB
        omega
      have h10O : 10 * (0 + ys.length * (xs.length + 1)) ≤ 20 * M ^ 2 := by
        have := Nat.mul_le_mul_left 10 (Nat.le_trans hO hN2)
        omega
      have h20M2 : 20 * M ^ 2 ≤ 5 * M ^ 3 := by omega
      have h2M3 : 2 * M ≤ 2 * M ^ 3 := Nat.mul_le_mul_left 2 hM13
      omega
    have hmul := Nat.mul_le_mul hys_len hK
    have hp4 : M * (32 * M ^ 3) = 32 * M ^ 4 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    omega

/-- Bound on encoded length under `substBangPar (bang0EnvAt dB xs bodySubst)`. -/
theorem encTermW_substBangPar_bang0_le {M : Nat} (xs : List Nat) (bodySubst : ELLTerm)
    (hM : 64 ≤ M) (hxsM : (encNatList xs).length ≤ M) (hbM : (encTermW bodySubst).length ≤ M) :
    ∀ (dB : Nat) (s : ELLTerm),
      (encTermW s).length ≤ M →
      dB + (encTokens s).length ≤ 2 * M →
      (encTermW (substBangPar (bang0EnvAt dB xs bodySubst) s)).length ≤
        (encTermW s).length + (encTokens s).length * (1500 * M ^ 6)
  | _, .var _, _, _ => by
      simp only [substBangPar]
      omega
  | _, .unit, _, _ => by
      simp only [substBangPar]
      omega
  | dB, .box ys body, hsM, hdB => by
      have hbox := encTermW_box_parts ys body
      have hysM : (encNatList ys).length ≤ M := Nat.le_trans hbox.1 hsM
      have hbodyM : (encTermW body).length ≤ M := Nat.le_trans hbox.2 hsM
      have htokB : (encTokens body).length ≤ (encTermW body).length := encList_length_ge (encTokens body)
      have htoks : (encTokens (.box ys body)).length = 1 + (encTokens body).length := by
        simp [encTokens, Nat.add_comm]
      have hdB_le : dB ≤ 2 * M := by rw [htoks] at hdB; omega
      have hbnds := expandBangListAux_bounds_M hM hxsM hysM hbM hdB_le
      dsimp only at hbnds
      rcases hrec : expandBangListAux (bang0EnvAt dB xs bodySubst) 0 ys with ⟨ys', σ, offF⟩
      rw [hrec] at hbnds
      dsimp only at hbnds
      have hS : ∀ u ∈ σ, (encTermW u).length ≤ 32 * M ^ 4 := fun u hu =>
        Nat.le_trans (encTermW_mem_le_encList hu) hbnds.2
      have hlin := encTermW_substLin_genLinEnvAt_le false (2 * M) M (32 * M ^ 4) σ hS 0 0 body
        (by omega) (by omega)
      rw [genLinEnvAt_listToLinSubst] at hlin
      simp only [encTermW] at hlin
      have hW : (1 + 4 * (2 * M)) * (1 + 4 * M) * (32 * M ^ 4) ≤ 1440 * M ^ 6 := by
        have h1 : 1 + 4 * (2 * M) ≤ 9 * M := by omega
        have h2 : 1 + 4 * M ≤ 5 * M := by omega
        have hm1 := Nat.mul_le_mul h1 h2
        have h45 : (9 * M) * (5 * M) = 45 * M ^ 2 := by
          rw [Nat.pow_two, Nat.mul_assoc 9, Nat.mul_left_comm M 5, ← Nat.mul_assoc 9 5]
        have hm2 := Nat.mul_le_mul_right (32 * M ^ 4) (Nat.le_trans hm1 (le_of_eq h45))
        have hp6 : (45 * M ^ 2) * (32 * M ^ 4) = 1440 * M ^ 6 := by
          rw [Nat.mul_assoc 45, Nat.mul_left_comm (M ^ 2) 32, ← Nat.pow_add, ← Nat.mul_assoc 45 32]
        omega
      have hbt : (encTokens body).length * ((1 + 4 * (2 * M)) * (1 + 4 * M) * (32 * M ^ 4)) ≤
          (encTokens body).length * (1440 * M ^ 6) :=
        Nat.mul_le_mul_left (encTokens body).length hW
      have hM36 : M ^ 3 ≤ M ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have h12M3 : 12 * M ^ 3 ≤ 12 * M ^ 6 := Nat.mul_le_mul_left 12 hM36
      have hconst6 : 64 ≤ M ^ 6 := Nat.le_trans hM (Nat.le_self_pow (by omega) _)
      have hbt_plus : (encTokens body).length * (1440 * M ^ 6) + 12 * M ^ 3 + 42 ≤
          ((encTokens body).length + 1) * (1500 * M ^ 6) := by
        have h1 : (encTokens body).length * (1440 * M ^ 6) ≤ (encTokens body).length * (1500 * M ^ 6) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (M ^ 6) (by omega))
        have h2 : 12 * M ^ 3 + 42 ≤ 1500 * M ^ 6 := by omega
        rw [Nat.add_mul, Nat.one_mul]
        omega
      simp only [substBangPar, hrec, encTermW, encTokens, encList_cons, pairWord_length, tokBox,
        List.length_replicate, List.length_cons]
      omega
  | dB, .lam t, hsM, hdB => by
      have ht : (encTokens (.lam t)).length = 1 + (encTokens t).length := by
        simp [encTokens, Nat.add_comm]
      exact encSubst_unary_mul (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
        (Nat.le_trans (encTermW_child_lam t) hsM) (by rw [ht] at hdB; omega))
  | dB, .tlam t, hsM, hdB => by
      have ht : (encTokens (.tlam t)).length = 1 + (encTokens t).length := by
        simp [encTokens, Nat.add_comm]
      exact encSubst_unary_mul (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
        (Nat.le_trans (encTermW_child_tlam t) hsM) (by rw [ht] at hdB; omega))
  | dB, .tapp t, hsM, hdB => by
      have ht : (encTokens (.tapp t)).length = 1 + (encTokens t).length := by
        simp [encTokens, Nat.add_comm]
      exact encSubst_unary_mul (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
        (Nat.le_trans (encTermW_child_tapp t) hsM) (by rw [ht] at hdB; omega))
  | dB, .app t u, hsM, hdB => by
      have hch := encTermW_binary_children tokApp t u
      have ht : (encTokens (.app t u)).length = 1 + (encTokens t).length + (encTokens u).length := by
        simp [encTokens, List.length_append]; omega
      have ht1 := encTokens_pos t
      have hu1 := encTokens_pos u
      exact encSubst_binary_mul
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
          (Nat.le_trans hch.1 hsM) (by rw [ht] at hdB; omega))
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB u
          (Nat.le_trans hch.2 hsM) (by rw [ht] at hdB; omega))
  | dB, .pair t u, hsM, hdB => by
      have hch := encTermW_binary_children tokPair t u
      have ht : (encTokens (.pair t u)).length = 1 + (encTokens t).length + (encTokens u).length := by
        simp [encTokens, List.length_append]; omega
      have ht1 := encTokens_pos t
      have hu1 := encTokens_pos u
      exact encSubst_binary_mul
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
          (Nat.le_trans hch.1 hsM) (by rw [ht] at hdB; omega))
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB u
          (Nat.le_trans hch.2 hsM) (by rw [ht] at hdB; omega))
  | dB, .letPair p t, hsM, hdB => by
      have hch := encTermW_binary_children tokLetPair p t
      have ht : (encTokens (.letPair p t)).length = 1 + (encTokens p).length + (encTokens t).length := by
        simp [encTokens, List.length_append]; omega
      have hp1 := encTokens_pos p
      have ht1 := encTokens_pos t
      exact encSubst_binary_mul
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB p
          (Nat.le_trans hch.1 hsM) (by rw [ht] at hdB; omega))
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
          (Nat.le_trans hch.2 hsM) (by rw [ht] at hdB; omega))
  | dB, .letUnit u t, hsM, hdB => by
      have hch := encTermW_binary_children tokLetUnit u t
      have ht : (encTokens (.letUnit u t)).length = 1 + (encTokens u).length + (encTokens t).length := by
        simp [encTokens, List.length_append]; omega
      have hu1 := encTokens_pos u
      have ht1 := encTokens_pos t
      exact encSubst_binary_mul
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB u
          (Nat.le_trans hch.1 hsM) (by rw [ht] at hdB; omega))
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB t
          (Nat.le_trans hch.2 hsM) (by rw [ht] at hdB; omega))
  | dB, .letBang e t, hsM, hdB => by
      have hch := encTermW_binary_children tokLetBang e t
      have ht : (encTokens (.letBang e t)).length = 1 + (encTokens e).length + (encTokens t).length := by
        simp [encTokens, List.length_append]; omega
      have he1 := encTokens_pos e
      have ht1 := encTokens_pos t
      rw [substBangPar, liftBangSubst_bang0EnvAt]
      exact encSubst_binary_mul
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM dB e
          (Nat.le_trans hch.1 hsM) (by rw [ht] at hdB; omega))
        (encTermW_substBangPar_bang0_le xs bodySubst hM hxsM hbM (dB + 1) t
          (Nat.le_trans hch.2 hsM) (by rw [ht] at hdB; omega))

/-- Unified mode-indexed substitution specification corresponding to `substGenW`. -/
private def substMode (m : Nat) (drop : Bool) (dL dB : Nat) (σ : List ELLTerm)
    (xs : List Nat) (bodySubst : ELLTerm) : ELLTerm → ELLTerm :=
  match m with
  | 0 => substBangPar (bang0EnvAt dB xs bodySubst)
  | 1 => substLin (genLinEnvAt drop dL dB σ)
  | _ => id

/-- Step function for `substGenW` taking `u = (dropW, (xsW, bodyW))`, `tokW`, and
`acc = (outW, (stkW, sigW))`. -/
private def substGenStepFn (u tokW acc : Word) : Word :=
  let cfg := fstWord u
  let dropW := fstWord cfg
  let xsW := fstWord (sndWord cfg)
  let bodyW := sndWord (sndWord cfg)
  let outW := fstWord acc
  let stkW := fstWord (sndWord acc)
  let sigW := sndWord (sndWord acc)
  let f := fstWord stkW
  let mW := fstWord f
  let dLW := fstWord (sndWord f)
  let dBW := sndWord (sndWord f)
  let tagW := fstWord tokW
  let payW := sndWord tokW
  let stk' := stepTermStack stkW tagW
  if mW.isEmpty then
    if tagW.length == 10 then
      let expW := expandBangListW payW xsW bodyW dBW
      let tok' := pairWord tagW (fstWord expW)
      pairWord (outW ++ pairWord tok' []) (pairWord stk' (sndWord expW))
    else
      pairWord (outW ++ pairWord tokW []) (pairWord stk' sigW)
  else if mW.length == 1 then
    if tagW.isEmpty then
      if decide (payW.length < dLW.length) then
        pairWord (outW ++ pairWord tokW []) (pairWord stk' sigW)
      else
        let idxW := payW.drop dLW.length
        let getW := listGetDW idxW sigW []
        if getW.isEmpty then
          let outIdxW := if dropW.isEmpty then payW else payW.drop (listLenW sigW).length
          let tok' := pairWord [] outIdxW
          pairWord (outW ++ pairWord tok' []) (pairWord stk' sigW)
        else
          let shiftedW := shiftW [] (shiftW [true] getW [] dBW) [] dLW
          pairWord (outW ++ shiftedW) (pairWord stk' sigW)
    else
      pairWord (outW ++ pairWord tokW []) (pairWord stk' sigW)
  else
    pairWord (outW ++ pairWord tokW []) (pairWord stk' sigW)

/-- Polynomial buffer budget for `substGenW`. -/
private def substMaxW (dropW initModeW initSigW xsW bodyW tW : Word) : Word :=
  List.replicate
    ((255 + 1) * (((((((dropW ++ initModeW) ++ initSigW) ++ xsW) ++ bodyW) ++ tW).length + 64) ^ 8))
    true

/-- Unified linear and exponential substitution on encoded terms in `CorePolyTimeFn`. -/
def substGenW (dropW initModeW initSigW xsW bodyW tW : Word) : Word :=
  let p := pairWord dropW (pairWord initModeW (pairWord initSigW (pairWord xsW (pairWord bodyW tW))))
  let u := pairWord (pairWord dropW (pairWord xsW bodyW)) p
  let initAcc := pairWord [] (pairWord (pairWord (mkFrameW initModeW [] []) []) initSigW)
  let maxW := substMaxW dropW initModeW initSigW xsW bodyW tW
  fstWord (foldEncListRun substGenStepFn u tW initAcc maxW)

/-- Linear substitution on encoded terms (`m = 1`). -/
def substLinGenW (dropW initSigW tW : Word) : Word :=
  substGenW dropW [true] initSigW [] [] tW

/-- Single depth-0 exponential substitution on encoded terms (`m = 0`). -/
def substBang0W (xsW bodyW tW : Word) : Word :=
  substGenW [] [] [] xsW bodyW tW

/-- `substGenStepFn` belongs to `CorePolyTimeFn`. -/
private theorem core_substGenStepFn :
    CorePolyTimeFn (fun q =>
      substGenStepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
  let uF : Word → Word := fun q => fstWord q
  let tokF : Word → Word := fun q => fstWord (sndWord q)
  let accF : Word → Word := fun q => sndWord (sndWord q)
  have hu := core_fst
  have htok := core_fst_of core_snd
  have hacc := core_snd_of core_snd
  have hcfg := core_fst_of hu
  have hdrop := core_fst_of hcfg
  have hxs := core_fst_of (core_snd_of hcfg)
  have hbody := core_snd_of (core_snd_of hcfg)
  have hout := core_fst_of hacc
  have hstk := core_fst_of (core_snd_of hacc)
  have hsig := core_snd_of (core_snd_of hacc)
  have hf := core_fst_of hstk
  have hm := core_fst_of hf
  have hdL := core_fst_of (core_snd_of hf)
  have hdB := core_snd_of (core_snd_of hf)
  have htag := core_fst_of htok
  have hpay := core_snd_of htok
  have hstk' := core_stepTermStack hstk htag
  have hPass := core_pair (core_append hout (core_pair htok (core_const []))) (core_pair hstk' hsig)
  have hexp := core_expandBangList hpay hxs hbody hdB
  have hBoxMatch := core_pair
    (core_append hout (core_pair (core_pair htag (core_fst_of hexp)) (core_const [])))
    (core_pair hstk' (core_snd_of hexp))
  have hm0Branch := core_iteBool (core_lenEqW htag (core_const (List.replicate 10 true))) hBoxMatch hPass
  have hidx := core_dropLen hdL hpay
  have hget := core_listGetD hidx hsig (core_const [])
  have houtIdx := core_iteBool (core_isNil_of hdrop) hpay (core_dropLen (core_listLen hsig) hpay)
  have hVarMiss := core_pair
    (core_append hout (core_pair (core_pair (core_const []) houtIdx) (core_const [])))
    (core_pair hstk' hsig)
  have hshifted := core_shiftW (core_const [])
    (core_shiftW (core_const [true]) hget (core_const []) hdB) (core_const []) hdL
  have hVarHit := core_pair (core_append hout hshifted) (core_pair hstk' hsig)
  have hVarGe := core_iteBool (core_isNil_of hget) hVarMiss hVarHit
  have hVarBranch := core_iteBool (core_ltLen hpay hdL) hPass hVarGe
  have hm1Branch := core_iteBool (core_isNil_of htag) hVarBranch hPass
  have hmGe1 := core_iteBool (core_lenEqW hm (core_const [true])) hm1Branch hPass
  exact core_iteBool (core_isNil_of hm) hm0Branch hmGe1

/-- Packed `CorePolyTimeFn` base theorem for `substGenW`. -/
private theorem substGenW_coreBase :
    CorePolyTimeFn (fun p =>
      substGenW (fstWord p) (fstWord (sndWord p))
        (fstWord (sndWord (sndWord p)))
        (fstWord (sndWord (sndWord (sndWord p))))
        (fstWord (sndWord (sndWord (sndWord (sndWord p)))))
        (sndWord (sndWord (sndWord (sndWord (sndWord p)))))) := by
  let dF : Word → Word := fun p => fstWord p
  let mF : Word → Word := fun p => fstWord (sndWord p)
  let sF : Word → Word := fun p => fstWord (sndWord (sndWord p))
  let xF : Word → Word := fun p => fstWord (sndWord (sndWord (sndWord p)))
  let bF : Word → Word := fun p => fstWord (sndWord (sndWord (sndWord (sndWord p))))
  let tF : Word → Word := fun p => sndWord (sndWord (sndWord (sndWord (sndWord p))))
  have hd := core_fst
  have hm := core_fst_of core_snd
  have hs := core_fst_of (core_snd_of core_snd)
  have hx := core_fst_of (core_snd_of (core_snd_of core_snd))
  have hb := core_fst_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
  have ht := core_snd_of (core_snd_of (core_snd_of (core_snd_of core_snd)))
  have hpS := core_snd
  have hdP := core_comp hd hpS
  have hmP := core_comp hm hpS
  have hsP := core_comp hs hpS
  have hxP := core_comp hx hpS
  have hbP := core_comp hb hpS
  have htP := core_comp ht hpS
  let argF : Word → Word := fun u =>
    let p := sndWord u
    ((((dF p ++ mF p) ++ sF p) ++ xF p) ++ bF p) ++ tF p ++ List.replicate 63 true
  have harg : CorePolyTimeFn argF :=
    core_append
      (core_append (core_append (core_append (core_append (core_append hdP hmP) hsP) hxP) hbP) htP)
      (core_const (List.replicate 63 true))
  have hmax : CorePolyTimeFn (fun u =>
      let p := sndWord u
      substMaxW (dF p) (mF p) (sF p) (xF p) (bF p) (tF p)) :=
    (core_polyBudget_of (core_const (List.replicate 255 true)) harg 8).of_eq fun u => by
      dsimp only [substMaxW, argF]
      have hc : (List.replicate 255 true).length + 1 = 255 + 1 := by
        rw [List.length_replicate]
      have ha : (((((dF (sndWord u) ++ mF (sndWord u)) ++ sF (sndWord u)) ++
          xF (sndWord u)) ++ bF (sndWord u)) ++ tF (sndWord u) ++ List.replicate 63 true).length + 1 =
          (((((dF (sndWord u) ++ mF (sndWord u)) ++ sF (sndWord u)) ++
            xF (sndWord u)) ++ bF (sndWord u)) ++ tF (sndWord u)).length + 64 := by
        simp only [List.length_append, List.length_replicate]
      rw [hc, ha]
  have hinit : CorePolyTimeFn (fun u =>
      let p := sndWord u
      pairWord [] (pairWord (pairWord (mkFrameW (mF p) [] []) []) (sF p))) :=
    core_pair (core_const [])
      (core_pair (core_pair (core_mkFrame hmP (core_const []) (core_const [])) (core_const [])) hsP)
  have hfold := core_fst_of (core_foldEncList htP hinit core_substGenStepFn hmax)
  let uPackF : Word → Word := fun p =>
    let q := pairWord (dF p) (pairWord (mF p) (pairWord (sF p) (pairWord (xF p) (pairWord (bF p) (tF p)))))
    pairWord (pairWord (dF p) (pairWord (xF p) (bF p))) q
  have hq : CorePolyTimeFn (fun p =>
      pairWord (dF p) (pairWord (mF p) (pairWord (sF p) (pairWord (xF p) (pairWord (bF p) (tF p)))))) :=
    core_pair hd (core_pair hm (core_pair hs (core_pair hx (core_pair hb ht))))
  have huPack : CorePolyTimeFn uPackF :=
    core_pair (core_pair hd (core_pair hx hb)) hq
  refine (core_comp hfold huPack).of_eq fun p => ?_
  dsimp only [uPackF, substGenW, dF, mF, sF, xF, bF, tF]
  simp only [fstWord_pairWord, sndWord_pairWord]

/-- Composition wrapper for `substGenW` in `CorePolyTimeFn`. -/
theorem core_substGen {hd hm hs hx hb ht : Word → Word}
    (cd : CorePolyTimeFn hd) (cm : CorePolyTimeFn hm) (cs : CorePolyTimeFn hs)
    (cx : CorePolyTimeFn hx) (cb : CorePolyTimeFn hb) (ct : CorePolyTimeFn ht) :
    CorePolyTimeFn (fun x => substGenW (hd x) (hm x) (hs x) (hx x) (hb x) (ht x)) :=
  (core_comp substGenW_coreBase
    (core_pair cd (core_pair cm (core_pair cs (core_pair cx (core_pair cb ct)))))).of_eq fun x => by
      simp only [fstWord_pairWord, sndWord_pairWord]

/-- Composition wrapper for `substLinGenW` in `CorePolyTimeFn`. -/
theorem core_substLinGen {hd hs ht : Word → Word}
    (cd : CorePolyTimeFn hd) (cs : CorePolyTimeFn hs) (ct : CorePolyTimeFn ht) :
    CorePolyTimeFn (fun x => substLinGenW (hd x) (hs x) (ht x)) :=
  core_substGen cd (core_const [true]) cs (core_const []) (core_const []) ct

/-- Composition wrapper for `substBang0W` in `CorePolyTimeFn`. -/
theorem core_substBang0 {hx hb ht : Word → Word}
    (cx : CorePolyTimeFn hx) (cb : CorePolyTimeFn hb) (ct : CorePolyTimeFn ht) :
    CorePolyTimeFn (fun x => substBang0W (hx x) (hb x) (ht x)) :=
  core_substGen (core_const []) (core_const []) (core_const []) cx cb ct

/-- Arithmetic helper fitting `(out, stk, sig)` inside `substMaxW`. -/
private theorem substCap_le {M : Nat} {outToks : List Word} {fs : List FrameSpec}
    {σ : List ELLTerm} {maxW : Word}
    (hM : 64 ≤ M) (hmax : maxW.length = 256 * M ^ 8)
    (hout : (encList outToks).length ≤ 4096 * M ^ 7)
    (hfsB : FrameStackBounded fs (2 * M) (2 * M)) (hfsL : fs.length ≤ M + 2)
    (hsig : (encList (σ.map encTermW)).length ≤ 32 * M ^ 4) :
    (pairWord (encList outToks) (pairWord (encStack fs) (encList (σ.map encTermW)))).length ≤
      maxW.length := by
  have hstk := local_encStack_length_le hfsB
  have hM1 : 1 ≤ M := by omega
  have hM1_2 : M ≤ M ^ 2 := Nat.le_self_pow (by omega) _
  have hM2_4 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by omega)
  have hM4_7 : M ^ 4 ≤ M ^ 7 := Nat.pow_le_pow_right hM1 (by omega)
  have hM1_7 : M ≤ M ^ 7 := Nat.le_self_pow (by omega) _
  have hstk_bnd : (encStack fs).length ≤ (M + 2) * (12 * M + 13) := by
    have h1 : 4 * (2 * M) + 2 * (2 * M) + 13 = 12 * M + 13 := by omega
    rw [h1] at hstk
    exact Nat.le_trans hstk (Nat.mul_le_mul_right (12 * M + 13) hfsL)
  have hstk_sq : (encStack fs).length ≤ 26 * M ^ 2 := by
    have h1 : M + 2 ≤ 2 * M := by omega
    have h2 : 12 * M + 13 ≤ 13 * M := by omega
    have h3 : (M + 2) * (12 * M + 13) ≤ (2 * M) * (13 * M) := Nat.mul_le_mul h1 h2
    have h4 : (2 * M) * (13 * M) = 26 * M ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc 2, Nat.mul_left_comm M 13, ← Nat.mul_assoc 2 13]
    omega
  have hstk7 : 4 * (encStack fs).length ≤ 104 * M ^ 7 := by
    have h27 : 26 * M ^ 2 ≤ 26 * M ^ 7 := Nat.mul_le_mul_left 26 (Nat.le_trans hM2_4 hM4_7)
    calc 4 * (encStack fs).length ≤ 4 * (26 * M ^ 7) := Nat.mul_le_mul_left 4 (by omega)
      _ = 104 * M ^ 7 := by rw [← Nat.mul_assoc 4 26]
  have hsig7 : 2 * (encList (σ.map encTermW)).length ≤ 64 * M ^ 7 := by
    have h32 : 32 * M ^ 4 ≤ 32 * M ^ 7 := Nat.mul_le_mul_left 32 hM4_7
    calc 2 * (encList (σ.map encTermW)).length ≤ 2 * (32 * M ^ 7) := Nat.mul_le_mul_left 2 (by omega)
      _ = 64 * M ^ 7 := by rw [← Nat.mul_assoc 2 32]
  have hout7 : 2 * (encList outToks).length ≤ 8192 * M ^ 7 := by
    calc 2 * (encList outToks).length ≤ 2 * (4096 * M ^ 7) := Nat.mul_le_mul_left 2 hout
      _ = 8192 * M ^ 7 := by rw [← Nat.mul_assoc 2 4096]
  have hc7 : 3 ≤ M ^ 7 := Nat.le_trans (by omega) hM1_7
  have h8 : 256 * M ^ 8 ≥ 16384 * M ^ 7 := by
    rw [show M ^ 8 = M * M ^ 7 from by rw [← Nat.pow_succ']]
    have := Nat.mul_le_mul_right (M ^ 7) hM
    omega
  rw [pairWord_length, pairWord_length, hmax]
  omega

/-- Non-variable, non-box single-token step for `substGenStepFn`. -/
private theorem substGenStep_nonVarNonBox {drop : Bool} {xsW bodyW extraW : Word}
    {m dL dB : Nat} (hm : m ≤ 2) {accToks : List Word} {fs : List FrameSpec} {σ : List ELLTerm}
    {tag : Nat} {payW : Word} (htag0 : tag ≠ 0) (htag10 : tag ≠ 10) :
    let u := pairWord (pairWord (if drop then [true] else []) (pairWord xsW bodyW)) extraW
    let tokW := pairWord (List.replicate tag true) payW
    let acc := pairWord (encList accToks) (pairWord (encStack ((m, dL, dB) :: fs))
      (encList (σ.map encTermW)))
    substGenStepFn u tokW acc =
      pairWord (encList (accToks ++ [tokW]))
        (pairWord (encStack (pushFrames tag (m, dL, dB) ++ fs)) (encList (σ.map encTermW))) := by
  unfold substGenStepFn
  simp only [fstWord_pairWord, sndWord_pairWord, encStack_cons]
  have hne0 : (List.replicate tag true).isEmpty = false := by
    cases tag with
    | zero => contradiction
    | succ k => rfl
  have hne10 : ((List.replicate tag true).length == 10) = false := by
    simp only [List.length_replicate]
    exact beq_false_of_ne htag10
  rw [← encStack_cons (m, dL, dB) fs, stepTermStack_eq tag (m, dL, dB) fs]
  simp only [encFrame, mkFrameW, fstWord_pairWord, hne0, hne10, Bool.false_eq_true,
    ↓reduceIte, encList_append, encList_cons, encList_nil]
  rcases m with _ | _ | k
  · have his0 : (List.replicate 0 true).isEmpty = true := rfl
    simp only [his0, ↓reduceIte]
  · have his1 : (List.replicate 1 true).isEmpty = false := rfl
    have hlen1 : ((List.replicate 1 true).length == 1) = true := rfl
    simp only [his1, Bool.false_eq_true, ↓reduceIte, hlen1]
  · have his : (List.replicate (k + 2) true).isEmpty = false := rfl
    have hneq1 : ((List.replicate (k + 2) true).length == 1) = false := by
      simp only [List.length_replicate]
      exact beq_false_of_ne (by omega)
    simp only [his, Bool.false_eq_true, ↓reduceIte, hneq1]

/-- Box-token step for `substGenStepFn`. -/
private theorem substGenStep_box {drop : Bool} {xs ys : List Nat} {bodySubst : ELLTerm}
    {xsW bodyW extraW : Word} {m dL dB : Nat} {accToks : List Word} {fs : List FrameSpec}
    {σ : List ELLTerm} (hxsW : m = 0 → xsW = encNatList xs) (hbW : m = 0 → bodyW = encTermW bodySubst) :
    let u := pairWord (pairWord (if drop then [true] else []) (pairWord xsW bodyW)) extraW
    let acc := pairWord (encList accToks) (pairWord (encStack ((m, dL, dB) :: fs))
      (encList (σ.map encTermW)))
    substGenStepFn u (tokBox ys) acc =
      if m = 0 then
        let r := expandBangListAux (bang0EnvAt dB xs bodySubst) 0 ys
        pairWord (encList (accToks ++ [tokBox r.1]))
          (pairWord (encStack ((1, 0, 0) :: fs)) (encList (r.2.1.map encTermW)))
      else
        pairWord (encList (accToks ++ [tokBox ys]))
          (pairWord (encStack ((2, 0, 0) :: fs)) (encList (σ.map encTermW))) := by
  unfold substGenStepFn
  simp only [tokBox, fstWord_pairWord, sndWord_pairWord, encStack_cons]
  rw [← encStack_cons (m, dL, dB) fs, stepTermStack_eq 10 (m, dL, dB) fs]
  simp only [encFrame, mkFrameW, fstWord_pairWord, sndWord_pairWord, pushFrames, List.cons_append,
    List.nil_append]
  rcases m with _ | _ | k
  · have his0 : (List.replicate 0 true).isEmpty = true := rfl
    have h10 : ((List.replicate 10 true).length == 10) = true := rfl
    simp only [his0, ↓reduceIte, h10]
    rw [hxsW rfl, hbW rfl, expandBangListW_eq ys xs bodySubst dB]
    simp only [fstWord_pairWord, sndWord_pairWord, encList_append, encList_cons, encList_nil]
    rfl
  · have his1 : (List.replicate 1 true).isEmpty = false := rfl
    have hlen1 : ((List.replicate 1 true).length == 1) = true := rfl
    have htag0 : (List.replicate 10 true).isEmpty = false := rfl
    simp only [his1, Bool.false_eq_true, ↓reduceIte, hlen1, htag0, encList_append, encList_cons,
      encList_nil]
    rfl
  · have his : (List.replicate (k + 2) true).isEmpty = false := rfl
    have hneq1 : ((List.replicate (k + 2) true).length == 1) = false := by
      simp only [List.length_replicate]
      exact beq_false_of_ne (by omega)
    simp only [his, Bool.false_eq_true, ↓reduceIte, hneq1, encList_append, encList_cons, encList_nil]
    rfl

/-- Variable-token step for `substGenStepFn`. -/
private theorem substGenStep_var {drop : Bool} {xs : List Nat} {bodySubst : ELLTerm}
    {xsW bodyW extraW : Word} {m dL dB i : Nat} {accToks : List Word} {fs : List FrameSpec}
    {σ : List ELLTerm} :
    let u := pairWord (pairWord (if drop then [true] else []) (pairWord xsW bodyW)) extraW
    let acc := pairWord (encList accToks) (pairWord (encStack ((m, dL, dB) :: fs))
      (encList (σ.map encTermW)))
    substGenStepFn u (tokVar i) acc =
      pairWord (encList (accToks ++ encTokens (substMode m drop dL dB σ xs bodySubst (.var i))))
        (pairWord (encStack fs) (encList (σ.map encTermW))) := by
  unfold substGenStepFn
  simp only [tokVar, fstWord_pairWord, sndWord_pairWord]
  have hstk0 := stepTermStack_eq 0 (m, dL, dB) fs
  rw [List.replicate_zero] at hstk0
  rw [hstk0, encStack_cons]
  simp only [encFrame, mkFrameW, fstWord_pairWord, sndWord_pairWord, pushFrames, List.nil_append]
  rcases m with _ | _ | k
  · have his0 : (List.replicate 0 true).isEmpty = true := rfl
    have h10 : (([] : Word).length == 10) = false := rfl
    simp only [his0, ↓reduceIte, h10, Bool.false_eq_true, substMode, substBangPar, encTokens,
      tokVar, encList_append, encList_cons, encList_nil]
  · have his1 : (List.replicate 1 true).isEmpty = false := rfl
    have h01 : (0 + 1 == 1) = true := rfl
    have htag0 : ([] : Word).isEmpty = true := rfl
    simp only [his1, Bool.false_eq_true, ↓reduceIte, h01, htag0, substMode, substLin,
      genLinEnvAt, List.length_replicate]
    by_cases hi : i < dL
    · rw [decide_eq_true hi]
      simp only [hi, ↓reduceIte, encTokens, tokVar, encList_append, encList_cons, encList_nil]
    · rw [decide_eq_false hi]
      simp only [hi, Bool.false_eq_true, ↓reduceIte]
      have hdrop : (List.replicate i true).drop dL = List.replicate (i - dL) true :=
        List.drop_replicate
      rw [hdrop, listGetDW_eq]
      cases hget : σ[i - dL]? with
      | none =>
          simp only [List.getElem?_map, hget, Option.map_none, Option.getD_none, List.isEmpty_nil,
            ↓reduceIte, encTokens, tokVar, encList_append, encList_cons, encList_nil]
          rw [listLenW_eq, List.length_map, List.drop_replicate, List.length_replicate]
          cases drop <;> rfl
      | some v =>
          have hne : (encTermW v).isEmpty = false := by
            cases hv : encTermW v with
            | nil => exact absurd hv (encTermW_ne_nil v)
            | cons _ _ => rfl
          simp only [List.getElem?_map, hget, Option.map_some, Option.getD_some, hne,
            Bool.false_eq_true, ↓reduceIte]
          have hsb := shiftW_bang_eq v 0 dB
          have hsl := shiftW_lin_eq (renBang (shiftAbove 0 dB) v) 0 dL
          simp only [List.replicate_zero, shiftAbove_zero] at hsb hsl
          rw [hsb, hsl, encTermW, encList_append]
  · have his : (List.replicate (k + 2) true).isEmpty = false := rfl
    have hneq1 : ((List.replicate (k + 2) true).length == 1) = false := by
      simp only [List.length_replicate]
      exact beq_false_of_ne (by omega)
    simp only [his, Bool.false_eq_true, ↓reduceIte, hneq1, substMode, id_eq, encTokens,
      tokVar, encList_append, encList_cons, encList_nil]

/-- Predicate specifying `substGenW` fold over subtree `s`. -/
private def SubstFoldAt (xs : List Nat) (bodySubst : ELLTerm) (xsW bodyW extraW maxW : Word)
    (M : Nat) (s : ELLTerm) : Prop :=
  ∀ (m dL dB : Nat) (drop : Bool) (σ : List ELLTerm) (accToks : List Word) (fs : List FrameSpec),
    64 ≤ M →
    maxW.length = 256 * M ^ 8 →
    (m = 0 → xsW = encNatList xs) →
    (m = 0 → bodyW = encTermW bodySubst) →
    (encNatList xs).length ≤ M →
    (encTermW bodySubst).length ≤ M →
    (encTermW s).length ≤ M →
    m ≤ 2 →
    (m = 0 → drop = false) →
    dL + 2 * (encTokens s).length ≤ 2 * M →
    dB + 2 * (encTokens s).length ≤ 2 * M →
    FrameStackBounded fs (2 * M) (2 * M) →
    fs.length + (encTokens s).length ≤ M →
    (encList (σ.map encTermW)).length ≤ 32 * M ^ 4 →
    (encList accToks).length +
        (encTermW (substMode m drop dL dB σ xs bodySubst s)).length ≤ 4096 * M ^ 7 →
    ∃ σOut : List ELLTerm,
      (m ≠ 0 → σOut = σ) ∧
      (encList (σOut.map encTermW)).length ≤ 32 * M ^ 4 ∧
      (encTokens s).foldl
        (fun a tokW => capLen (substGenStepFn
          (pairWord (pairWord (if drop then [true] else []) (pairWord xsW bodyW)) extraW)
          tokW a) maxW)
        (pairWord (encList accToks)
          (pairWord (encStack ((m, dL, dB) :: fs)) (encList (σ.map encTermW)))) =
      pairWord (encList (accToks ++ encTokens (substMode m drop dL dB σ xs bodySubst s)))
        (pairWord (encStack fs) (encList (σOut.map encTermW)))

/-- Shared unary induction step for `substGenFold_eq`. -/
private theorem substGenFold_unary {xs : List Nat} {bodySubst : ELLTerm}
    {xsW bodyW extraW maxW : Word} {M : Nat} {s t : ELLTerm} {ctor : ELLTerm → ELLTerm}
    {tag dLOff : Nat}
    (htag0 : tag ≠ 0) (htag10 : tag ≠ 10) (hdLOff : dLOff ≤ 1)
    (htok : encTokens s = pairWord (List.replicate tag true) [] :: encTokens t)
    (hpush : ∀ m dL dB, pushFrames tag (m, dL, dB) = [(m, dL + dLOff, dB)])
    (hsm : ∀ m drop dL dB σ,
      substMode m drop dL dB σ xs bodySubst s =
        ctor (substMode m drop (dL + dLOff) dB σ xs bodySubst t))
    (htok_c : ∀ u, encTokens (ctor u) = pairWord (List.replicate tag true) [] :: encTokens u)
    (hch : (encTermW t).length ≤ (encTermW s).length)
    (ih : SubstFoldAt xs bodySubst xsW bodyW extraW maxW M t) :
    SubstFoldAt xs bodySubst xsW bodyW extraW maxW M s := by
  intro m dL dB drop σ accToks fs hM hmax hxsW hbW hxsM hbM hsM hm hdrop0 hdL hdB
    hfsB hfsL hsig hacc
  let tok := pairWord (List.replicate tag true) []
  have ht_len : (encTokens s).length = 1 + (encTokens t).length := by
    rw [htok, List.length_cons]
    omega
  rw [htok, List.foldl_cons]
  have hstep := substGenStep_nonVarNonBox (drop := drop) (xsW := xsW) (bodyW := bodyW)
    (extraW := extraW) (m := m) (dL := dL) (dB := dB) hm (accToks := accToks) (fs := fs) (σ := σ)
    (tag := tag) (payW := []) htag0 htag10
  rw [hpush] at hstep
  dsimp only at hstep
  rw [hstep]
  simp only [List.cons_append, List.nil_append]
  have hfsB' : FrameStackBounded ((m, dL + dLOff, dB) :: fs) (2 * M) (2 * M) := by
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hmem
    · dsimp only
      refine ⟨hm, ?_, ?_⟩
      · rw [ht_len] at hdL
        omega
      · rw [ht_len] at hdB
        omega
    · exact hfsB g hmem
  have hsum : (encTermW (substMode m drop dL dB σ xs bodySubst s)).length =
      (encList [tok]).length +
        (encTermW (substMode m drop (dL + dLOff) dB σ xs bodySubst t)).length := by
    rw [hsm, encTermW, htok_c, encList_cons, encTermW, pairWord_length]
    simp only [tok, encList_cons, encList_nil, pairWord_length, List.length_nil]
    omega
  have hacc' : (encList (accToks ++ [tok])).length +
      (encTermW (substMode m drop (dL + dLOff) dB σ xs bodySubst t)).length ≤ 4096 * M ^ 7 := by
    rw [encList_append, List.length_append]
    omega
  have hout_step : (encList (accToks ++ [tok])).length ≤ 4096 * M ^ 7 := by omega
  have hcap := substCap_le hM hmax hout_step hfsB'
    (by simp only [List.length_cons] at *; rw [ht_len] at hfsL; omega) hsig
  rw [capLen_eq_of_le (by simpa [tok] using hcap)]
  have ih' := ih m (dL + dLOff) dB drop σ (accToks ++ [tok]) fs hM hmax hxsW hbW hxsM hbM
    (Nat.le_trans hch hsM) hm hdrop0 (by rw [ht_len] at hdL; omega)
    (by rw [ht_len] at hdB; omega) hfsB (by rw [ht_len] at hfsL; omega) hsig hacc'
  rcases ih' with ⟨σOut, hσeq, hσb, hfold⟩
  refine ⟨σOut, hσeq, hσb, ?_⟩
  rw [hfold, hsm, htok_c]
  simp only [tok, List.append_assoc, List.cons_append, List.nil_append]

/-- Shared binary induction step for `substGenFold_eq`. -/
private theorem substGenFold_binary {xs : List Nat} {bodySubst : ELLTerm}
    {xsW bodyW extraW maxW : Word} {M : Nat} {s a b : ELLTerm}
    {ctor : ELLTerm → ELLTerm → ELLTerm} {tag dL2 dB2 : Nat}
    (htag0 : tag ≠ 0) (htag10 : tag ≠ 10) (hdL2 : dL2 ≤ 2) (hdB2 : dB2 ≤ 1)
    (htok : encTokens s = pairWord (List.replicate tag true) [] :: (encTokens a ++ encTokens b))
    (hpush : ∀ m dL dB, pushFrames tag (m, dL, dB) = [(m, dL, dB), (m, dL + dL2, dB + dB2)])
    (hsm : ∀ m drop dL dB σ,
      substMode m drop dL dB σ xs bodySubst s =
        ctor (substMode m drop dL dB σ xs bodySubst a)
          (substMode m drop (dL + dL2) (dB + dB2) σ xs bodySubst b))
    (htok_c : ∀ x y,
      encTokens (ctor x y) = pairWord (List.replicate tag true) [] :: (encTokens x ++ encTokens y))
    (hcha : (encTermW a).length ≤ (encTermW s).length)
    (hchb : (encTermW b).length ≤ (encTermW s).length)
    (iha : SubstFoldAt xs bodySubst xsW bodyW extraW maxW M a)
    (ihb : SubstFoldAt xs bodySubst xsW bodyW extraW maxW M b) :
    SubstFoldAt xs bodySubst xsW bodyW extraW maxW M s := by
  intro m dL dB drop σ accToks fs hM hmax hxsW hbW hxsM hbM hsM hm hdrop0 hdL hdB
    hfsB hfsL hsig hacc
  let tok := pairWord (List.replicate tag true) []
  have ht_len : (encTokens s).length = 1 + (encTokens a).length + (encTokens b).length := by
    rw [htok, List.length_cons, List.length_append]
    omega
  have ha1 := encTokens_pos a
  have hb1 := encTokens_pos b
  rw [htok, List.foldl_cons, List.foldl_append]
  have hstep := substGenStep_nonVarNonBox (drop := drop) (xsW := xsW) (bodyW := bodyW)
    (extraW := extraW) (m := m) (dL := dL) (dB := dB) hm (accToks := accToks) (fs := fs) (σ := σ)
    (tag := tag) (payW := []) htag0 htag10
  rw [hpush] at hstep
  dsimp only at hstep
  rw [hstep]
  simp only [List.cons_append, List.nil_append]
  have hfsB2 : FrameStackBounded ((m, dL + dL2, dB + dB2) :: fs) (2 * M) (2 * M) := by
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hmem
    · dsimp only
      refine ⟨hm, ?_, ?_⟩
      · rw [ht_len] at hdL
        omega
      · rw [ht_len] at hdB
        omega
    · exact hfsB g hmem
  have hfsB12 : FrameStackBounded ((m, dL, dB) :: (m, dL + dL2, dB + dB2) :: fs) (2 * M) (2 * M) := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hmem
    · dsimp only
      refine ⟨hm, ?_, ?_⟩
      · rw [ht_len] at hdL
        omega
      · rw [ht_len] at hdB
        omega
    · exact hfsB2 g hmem
  have hsum : (encTermW (substMode m drop dL dB σ xs bodySubst s)).length =
      (encList [tok]).length +
        (encTermW (substMode m drop dL dB σ xs bodySubst a)).length +
        (encTermW (substMode m drop (dL + dL2) (dB + dB2) σ xs bodySubst b)).length := by
    rw [hsm, encTermW, htok_c, encList_cons, encList_append, encTermW, encTermW,
      pairWord_length, List.length_append]
    simp only [tok, encList_cons, encList_nil, pairWord_length, List.length_nil]
    omega
  have hacc1 : (encList (accToks ++ [tok])).length +
      (encTermW (substMode m drop dL dB σ xs bodySubst a)).length ≤ 4096 * M ^ 7 := by
    rw [encList_append, List.length_append]
    omega
  have hout_step : (encList (accToks ++ [tok])).length ≤ 4096 * M ^ 7 := by omega
  have hcap := substCap_le hM hmax hout_step hfsB12
    (by simp only [List.length_cons] at *; rw [ht_len] at hfsL; omega) hsig
  rw [capLen_eq_of_le (by simpa [tok] using hcap)]
  have ih1 := iha m dL dB drop σ (accToks ++ [tok]) ((m, dL + dL2, dB + dB2) :: fs)
    hM hmax hxsW hbW hxsM hbM (Nat.le_trans hcha hsM) hm hdrop0
    (by rw [ht_len] at hdL; omega) (by rw [ht_len] at hdB; omega)
    hfsB2 (by simp only [List.length_cons]; rw [ht_len] at hfsL; omega) hsig hacc1
  rcases ih1 with ⟨σ1, hσ1eq, hσ1b, hfold1⟩
  rw [hfold1]
  have hsm_b : substMode m drop (dL + dL2) (dB + dB2) σ1 xs bodySubst b =
      substMode m drop (dL + dL2) (dB + dB2) σ xs bodySubst b := by
    by_cases hm0 : m = 0
    · subst hm0
      rfl
    · rw [hσ1eq hm0]
  have hacc2 : (encList ((accToks ++ [tok]) ++
      encTokens (substMode m drop dL dB σ xs bodySubst a))).length +
      (encTermW (substMode m drop (dL + dL2) (dB + dB2) σ1 xs bodySubst b)).length ≤
      4096 * M ^ 7 := by
    rw [hsm_b, encList_append, encList_append, List.length_append, List.length_append]
    change (encList accToks).length + (encList [tok]).length +
      (encTermW (substMode m drop dL dB σ xs bodySubst a)).length +
      (encTermW (substMode m drop (dL + dL2) (dB + dB2) σ xs bodySubst b)).length ≤
      4096 * M ^ 7
    omega
  have ih2 := ihb m (dL + dL2) (dB + dB2) drop σ1
    ((accToks ++ [tok]) ++ encTokens (substMode m drop dL dB σ xs bodySubst a)) fs
    hM hmax hxsW hbW hxsM hbM (Nat.le_trans hchb hsM) hm hdrop0
    (by rw [ht_len] at hdL; omega) (by rw [ht_len] at hdB; omega)
    hfsB (by rw [ht_len] at hfsL; omega) hσ1b hacc2
  rcases ih2 with ⟨σ2, hσ2eq, hσ2b, hfold2⟩
  refine ⟨σ2, fun hm0 => by rw [hσ2eq hm0, hσ1eq hm0], hσ2b, ?_⟩
  rw [hfold2, hsm, htok_c, hsm_b]
  simp only [tok, List.append_assoc, List.cons_append, List.nil_append]

/-- Structural invariant for `substGenW` over `encTokens s`. -/
private theorem substGenFold_eq (xs : List Nat) (bodySubst : ELLTerm)
    (xsW bodyW extraW maxW : Word) (M : Nat) :
    ∀ s : ELLTerm, SubstFoldAt xs bodySubst xsW bodyW extraW maxW M s
  | .var i => fun m dL dB drop σ accToks fs hM hmax _ _ _ _ _ _ _ _ _ hfsB hfsL hsig hacc => by
      simp only [encTokens, List.foldl_cons, List.foldl_nil]
      rw [substGenStep_var]
      have hout : (encList (accToks ++ encTokens (substMode m drop dL dB σ xs bodySubst (.var i)))).length ≤
          4096 * M ^ 7 := by
        rw [encList_append, List.length_append]
        simpa [encTermW] using hacc
      have hcap := substCap_le hM hmax hout hfsB
        (by simp only [encTokens, List.length_singleton] at hfsL; omega) hsig
      rw [capLen_eq_of_le hcap]
      exact ⟨σ, fun _ => rfl, hsig, rfl⟩
  | .unit => fun m dL dB drop σ accToks fs hM hmax _ _ _ _ _ hm _ _ _ hfsB hfsL hsig hacc => by
      simp only [encTokens, List.foldl_cons, List.foldl_nil]
      have hstep := substGenStep_nonVarNonBox (drop := drop) (xsW := xsW) (bodyW := bodyW)
        (extraW := extraW) (m := m) (dL := dL) (dB := dB) hm (accToks := accToks) (fs := fs)
        (σ := σ) (tag := 1) (payW := []) (by omega) (by omega)
      simp only [pushFrames, List.nil_append] at hstep
      have hsm : substMode m drop dL dB σ xs bodySubst .unit = .unit := by
        rcases m with _ | _ | _ <;> rfl
      rw [show tokUnit = pairWord (List.replicate 1 true) [] from rfl, hstep]
      have hout : (encList (accToks ++ [tokUnit])).length ≤ 4096 * M ^ 7 := by
        rw [encList_append, List.length_append]
        simpa [hsm, encTermW, encTokens] using hacc
      have hcap := substCap_le hM hmax hout hfsB
        (by simp only [encTokens, List.length_singleton] at hfsL; omega) hsig
      rw [capLen_eq_of_le (by simpa [tokUnit] using hcap), hsm]
      exact ⟨σ, fun _ => rfl, hsig, rfl⟩
  | .lam t => substGenFold_unary (tag := 2) (dLOff := 1) (ctor := ELLTerm.lam)
      (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m drop dL dB σ => by
        rcases m with _ | _ | _
        · rfl
        · simp [substMode, substLin, liftLinSubst_genLinEnvAt]
        · rfl)
      (fun _ => rfl) (encTermW_child_lam t)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
  | .tlam t => substGenFold_unary (tag := 3) (dLOff := 0) (ctor := ELLTerm.tlam)
      (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m _ _ _ _ => by rcases m with _ | _ | _ <;> rfl)
      (fun _ => rfl) (encTermW_child_tlam t)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
  | .tapp t => substGenFold_unary (tag := 4) (dLOff := 0) (ctor := ELLTerm.tapp)
      (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m _ _ _ _ => by rcases m with _ | _ | _ <;> rfl)
      (fun _ => rfl) (encTermW_child_tapp t)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
  | .box ys body => fun m dL dB drop σ accToks fs hM hmax hxsW hbW hxsM hbM hsM hm hdrop0
      hdL hdB hfsB hfsL hsig hacc => by
      have hbox := encTermW_box_parts ys body
      have htoks : (encTokens (.box ys body)).length = 1 + (encTokens body).length := by
        simp [encTokens, Nat.add_comm]
      have hbodyM : (encTermW body).length ≤ M := Nat.le_trans hbox.2 hsM
      have hysM : (encNatList ys).length ≤ M := Nat.le_trans hbox.1 hsM
      simp only [encTokens, List.foldl_cons]
      rw [substGenStep_box hxsW hbW]
      by_cases hm0 : m = 0
      · subst hm0
        have hdropF := hdrop0 rfl
        subst hdropF
        simp only [↓reduceIte]
        have hdB_le : dB ≤ 2 * M := by rw [htoks] at hdB; omega
        have hbnds := expandBangListAux_bounds_M hM hxsM hysM hbM hdB_le
        dsimp only at hbnds
        rcases hrec : expandBangListAux (bang0EnvAt dB xs bodySubst) 0 ys with ⟨ys', σ', offF⟩
        rw [hrec] at hbnds
        dsimp only at hbnds
        have hsm : substMode 0 false dL dB σ xs bodySubst (.box ys body) =
            .box ys' (substMode 1 false 0 0 σ' xs bodySubst body) := by
          simp only [substMode, substBangPar, hrec, genLinEnvAt_listToLinSubst]
        have hfsB' : FrameStackBounded ((1, 0, 0) :: fs) (2 * M) (2 * M) := by
          intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hmem
          · dsimp only
            exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩
          · exact hfsB g hmem
        have hacc' : (encList (accToks ++ [tokBox ys'])).length +
            (encTermW (substMode 1 false 0 0 σ' xs bodySubst body)).length ≤ 4096 * M ^ 7 := by
          rw [encTermW, encList_append, List.length_append, encList_cons, encList_nil,
            pairWord_length, List.length_nil]
          rw [hsm, encTermW, encTokens, encList_cons, pairWord_length] at hacc
          omega
        have hout_step : (encList (accToks ++ [tokBox ys'])).length ≤ 4096 * M ^ 7 := by omega
        have hcap := substCap_le hM hmax hout_step hfsB'
          (by simp only [List.length_cons] at *; omega) hbnds.2
        rw [capLen_eq_of_le hcap]
        have ih := substGenFold_eq xs bodySubst xsW bodyW extraW maxW M body 1 0 0 false σ'
          (accToks ++ [tokBox ys']) fs hM hmax (fun h => by cases h) (fun h => by cases h)
          hxsM hbM hbodyM (by omega) (fun h => by cases h)
          (by rw [htoks] at hdL; omega) (by rw [htoks] at hdB; omega)
          hfsB (by rw [htoks] at hfsL; omega) hbnds.2 hacc'
        rcases ih with ⟨σOut, hσeq, hσb, hfold⟩
        refine ⟨σOut, fun h => absurd rfl h, hσb, ?_⟩
        simpa [List.append_assoc, hsm, encTokens] using hfold
      · simp only [hm0, ↓reduceIte]
        have hsm : substMode m drop dL dB σ xs bodySubst (.box ys body) = .box ys body := by
          rcases m with _ | _ | _
          · contradiction
          · rfl
          · rfl
        have hsub2 : substMode 2 drop 0 0 σ xs bodySubst body = body := rfl
        have hfsB' : FrameStackBounded ((2, 0, 0) :: fs) (2 * M) (2 * M) := by
          intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hmem
          · dsimp only
            exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩
          · exact hfsB g hmem
        have hacc' : (encList (accToks ++ [tokBox ys])).length +
            (encTermW (substMode 2 drop 0 0 σ xs bodySubst body)).length ≤ 4096 * M ^ 7 := by
          rw [hsub2, encTermW, encList_append, List.length_append, encList_cons, encList_nil,
            pairWord_length, List.length_nil]
          rw [hsm, encTermW, encTokens, encList_cons, pairWord_length] at hacc
          omega
        have hout_step : (encList (accToks ++ [tokBox ys])).length ≤ 4096 * M ^ 7 := by omega
        have hcap := substCap_le hM hmax hout_step hfsB'
          (by simp only [List.length_cons] at *; omega) hsig
        rw [capLen_eq_of_le hcap]
        have ih := substGenFold_eq xs bodySubst xsW bodyW extraW maxW M body 2 0 0 drop σ
          (accToks ++ [tokBox ys]) fs hM hmax (fun h => by cases h) (fun h => by cases h)
          hxsM hbM hbodyM (by omega) (fun h => by cases h)
          (by rw [htoks] at hdL; omega) (by rw [htoks] at hdB; omega)
          hfsB (by rw [htoks] at hfsL; omega) hsig hacc'
        rcases ih with ⟨σOut, hσeq, hσb, hfold⟩
        have hσeq' := hσeq (by omega)
        rw [hσeq'] at hσb hfold
        refine ⟨σ, fun _ => rfl, hσb, ?_⟩
        simpa [List.append_assoc, hsm, hsub2, encTokens] using hfold
  | .app t u => substGenFold_binary (tag := 5) (dL2 := 0) (dB2 := 0) (ctor := ELLTerm.app)
      (by omega) (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m _ _ _ _ => by rcases m with _ | _ | _ <;> rfl)
      (fun _ _ => rfl)
      (encTermW_binary_children tokApp t u).1 (encTermW_binary_children tokApp t u).2
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M u)
  | .pair t u => substGenFold_binary (tag := 6) (dL2 := 0) (dB2 := 0) (ctor := ELLTerm.pair)
      (by omega) (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m _ _ _ _ => by rcases m with _ | _ | _ <;> rfl)
      (fun _ _ => rfl)
      (encTermW_binary_children tokPair t u).1 (encTermW_binary_children tokPair t u).2
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M u)
  | .letPair p t => substGenFold_binary (tag := 7) (dL2 := 2) (dB2 := 0) (ctor := ELLTerm.letPair)
      (by omega) (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m drop dL dB σ => by
        rcases m with _ | _ | _
        · rfl
        · simp [substMode, substLin, liftLinSubst2_genLinEnvAt]
        · rfl)
      (fun _ _ => rfl)
      (encTermW_binary_children tokLetPair p t).1 (encTermW_binary_children tokLetPair p t).2
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M p)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
  | .letUnit u t => substGenFold_binary (tag := 8) (dL2 := 0) (dB2 := 0) (ctor := ELLTerm.letUnit)
      (by omega) (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m _ _ _ _ => by rcases m with _ | _ | _ <;> rfl)
      (fun _ _ => rfl)
      (encTermW_binary_children tokLetUnit u t).1 (encTermW_binary_children tokLetUnit u t).2
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M u)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)
  | .letBang e t => substGenFold_binary (tag := 9) (dL2 := 0) (dB2 := 1) (ctor := ELLTerm.letBang)
      (by omega) (by omega) (by omega) (by omega) rfl (fun _ _ _ => rfl)
      (fun m drop dL dB σ => by
        rcases m with _ | _ | _
        · simp [substMode, substBangPar, liftBangSubst_bang0EnvAt]
        · simp [substMode, substLin, shiftBangLinSubst_genLinEnvAt]
        · rfl)
      (fun _ _ => rfl)
      (encTermW_binary_children tokLetBang e t).1 (encTermW_binary_children tokLetBang e t).2
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M e)
      (substGenFold_eq xs bodySubst xsW bodyW extraW maxW M t)

/-- Exact specification of `substLinGenW` on `genLinEnvAt drop 0 0 σ`. -/
theorem substLinGenW_eq (drop : Bool) (σ : List ELLTerm) (t : ELLTerm) :
    substLinGenW (if drop then [true] else []) (encList (σ.map encTermW)) (encTermW t) =
      encTermW (substLin (genLinEnvAt drop 0 0 σ) t) := by
  unfold substLinGenW substGenW
  dsimp only
  let sigW := encList (σ.map encTermW)
  let tW := encTermW t
  let dropW := if drop then [true] else []
  let extraW := pairWord dropW (pairWord [true] (pairWord sigW (pairWord [] (pairWord [] tW))))
  let M := (((((dropW ++ [true]) ++ sigW) ++ []) ++ []) ++ tW).length + 64
  let maxW := substMaxW dropW [true] sigW [] [] tW
  change fstWord (foldEncListRun substGenStepFn (pairWord (pairWord dropW (pairWord [] [])) extraW)
    (encList (encTokens t)) (pairWord [] (pairWord (pairWord (mkFrameW [true] [] []) []) sigW))
    maxW) = encTermW (substLin (genLinEnvAt drop 0 0 σ) t)
  rw [foldEncListRun_eq rfl]
  have hM : 64 ≤ M := by
    simp only [M]
    omega
  have hmax : maxW.length = 256 * M ^ 8 := by
    simp only [maxW, substMaxW, List.length_replicate, M]
  have hsM : tW.length ≤ M := by
    simp only [M, List.length_append]
    omega
  have hsigM : sigW.length ≤ M := by
    simp only [M, List.length_append]
    omega
  have htokM : (encTokens t).length ≤ M := Nat.le_trans (encList_length_ge (encTokens t)) hsM
  have hM1 : 1 ≤ M := by omega
  have hM14 : M ≤ M ^ 4 := Nat.le_self_pow (by omega) _
  have hsig32 : sigW.length ≤ 32 * M ^ 4 := by omega
  have hS : ∀ u ∈ σ, (encTermW u).length ≤ 32 * M ^ 4 := fun u hu =>
    Nat.le_trans (encTermW_mem_le_encList hu) hsig32
  have hlin := encTermW_substLin_genLinEnvAt_le drop (2 * M) (2 * M) (32 * M ^ 4) σ hS 0 0 t
    (by omega) (by omega)
  have hW : (1 + 4 * (2 * M)) * (1 + 4 * (2 * M)) * (32 * M ^ 4) ≤ 2592 * M ^ 6 := by
    have h1 : 1 + 4 * (2 * M) ≤ 9 * M := by omega
    have hm1 := Nat.mul_le_mul h1 h1
    have h81 : (9 * M) * (9 * M) = 81 * M ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc 9, Nat.mul_left_comm M 9, ← Nat.mul_assoc 9 9]
    have hm2 := Nat.mul_le_mul_right (32 * M ^ 4) (Nat.le_trans hm1 (le_of_eq h81))
    have hp6 : (81 * M ^ 2) * (32 * M ^ 4) = 2592 * M ^ 6 := by
      rw [Nat.mul_assoc 81, Nat.mul_left_comm (M ^ 2) 32, ← Nat.pow_add, ← Nat.mul_assoc 81 32]
    exact Nat.le_trans hm2 (le_of_eq hp6)
  have hsub_bnd : (encTermW (substLin (genLinEnvAt drop 0 0 σ) t)).length ≤ 4096 * M ^ 7 := by
    dsimp only [tW] at hsM
    have htW_7 : (encTermW t).length ≤ M ^ 7 := Nat.le_trans hsM (Nat.le_self_pow (by omega) _)
    have hmul : (encTokens t).length * ((1 + 4 * (2 * M)) * (1 + 4 * (2 * M)) * (32 * M ^ 4)) ≤
        M * (2592 * M ^ 6) :=
      Nat.mul_le_mul htokM hW
    have hp7 : M * (2592 * M ^ 6) = 2592 * M ^ 7 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    omega
  have hinit_le : (pairWord [] (pairWord (pairWord (mkFrameW [true] [] []) []) sigW)).length ≤
      maxW.length := by
    have h1 := substCap_le (outToks := []) (fs := [(1, 0, 0)]) (σ := σ) hM hmax
      (by simp [encList])
      (fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        dsimp only
        exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩)
      (by simp only [List.length_singleton]; omega) hsig32
    simpa [encStack, encFrame, encList] using h1
  rw [capLen_eq_of_le hinit_le]
  have hfold := substGenFold_eq [] .unit [] [] extraW maxW M t 1 0 0 drop σ [] [] hM hmax
    (fun h => by cases h) (fun h => by cases h)
    (by simp [encNatList])
    (by simp [encTermW, encTokens, tokUnit, encList_cons, encList_nil, pairWord_length]; omega)
    hsM (by omega) (fun h => by cases h) (by omega) (by omega)
    (fun _ hg => by cases hg) (by simp only [List.length_nil]; omega) hsig32
    (by simpa [encList, substMode] using hsub_bnd)
  rcases hfold with ⟨σOut, _, _, heq⟩
  have heq' : (encTokens t).foldl (fun a tokW => capLen (substGenStepFn
      (pairWord (pairWord dropW (pairWord [] [])) extraW) tokW a) maxW)
      (pairWord [] (pairWord (pairWord (mkFrameW [true] [] []) []) sigW)) =
      pairWord (encTermW (substLin (genLinEnvAt drop 0 0 σ) t))
        (pairWord (encStack []) (encList (σOut.map encTermW))) := by
    simpa [encStack, encFrame, encList, substMode, dropW, sigW, encTermW] using heq
  rw [heq', fstWord_pairWord]

/-- Single linear substitution `substLin0 u t` on encoded terms in `CorePolyTimeFn`. -/
def substLin0W (uW tW : Word) : Word :=
  substLinGenW [true] (pairWord uW []) tW

/-- Composition wrapper for `substLin0W` in `CorePolyTimeFn`. -/
theorem core_substLin0 {hu ht : Word → Word} (cu : CorePolyTimeFn hu) (ct : CorePolyTimeFn ht) :
    CorePolyTimeFn (fun x => substLin0W (hu x) (ht x)) :=
  core_substLinGen (core_const [true]) (core_pair cu (core_const [])) ct

/-- Specification of `substLin0W` on encoded terms. -/
theorem substLin0W_eq (u t : ELLTerm) :
    substLin0W (encTermW u) (encTermW t) = encTermW (substLin0 u t) := by
  have h1 := substLinGenW_eq true [u] t
  simpa [substLin0W, substLin0, genLinEnvAt_substLin0, encList_cons, encList_nil] using h1

/-- Double linear substitution `substLin01 u v t` on encoded terms in `CorePolyTimeFn`. -/
def substLin01W (uW vW tW : Word) : Word :=
  substLinGenW [true] (pairWord uW (pairWord vW [])) tW

/-- Composition wrapper for `substLin01W` in `CorePolyTimeFn`. -/
theorem core_substLin01 {hu hv ht : Word → Word}
    (cu : CorePolyTimeFn hu) (cv : CorePolyTimeFn hv) (ct : CorePolyTimeFn ht) :
    CorePolyTimeFn (fun x => substLin01W (hu x) (hv x) (ht x)) :=
  core_substLinGen (core_const [true]) (core_pair cu (core_pair cv (core_const []))) ct

/-- Specification of `substLin01W` on encoded terms. -/
theorem substLin01W_eq (u v t : ELLTerm) :
    substLin01W (encTermW u) (encTermW v) (encTermW t) = encTermW (substLin01 u v t) := by
  have h1 := substLinGenW_eq true [u, v] t
  simpa [substLin01W, substLin01, genLinEnvAt_substLin01, encList_cons, encList_nil] using h1

/-- Specification of `substBang0W` on encoded terms. -/
theorem substBang0W_eq (xs : List Nat) (body t : ELLTerm) :
    substBang0W (encNatList xs) (encTermW body) (encTermW t) =
      encTermW (substBang0 xs body t) := by
  unfold substBang0W substGenW
  dsimp only
  let xsW := encNatList xs
  let bodyW := encTermW body
  let tW := encTermW t
  let extraW := pairWord [] (pairWord [] (pairWord [] (pairWord xsW (pairWord bodyW tW))))
  let M := ((((([] ++ []) ++ []) ++ xsW) ++ bodyW) ++ tW).length + 64
  let maxW := substMaxW [] [] [] xsW bodyW tW
  change fstWord (foldEncListRun substGenStepFn (pairWord (pairWord [] (pairWord xsW bodyW)) extraW)
    (encList (encTokens t)) (pairWord [] (pairWord (pairWord (mkFrameW [] [] []) []) []))
    maxW) = encTermW (substBang0 xs body t)
  rw [foldEncListRun_eq rfl]
  have hM : 64 ≤ M := by
    simp only [M]
    omega
  have hmax : maxW.length = 256 * M ^ 8 := by
    simp only [maxW, substMaxW, List.length_replicate, M]
  have hxsM : xsW.length ≤ M := by
    simp only [M, List.length_append]
    omega
  have hbM : bodyW.length ≤ M := by
    simp only [M, List.length_append]
    omega
  have hsM : tW.length ≤ M := by
    simp only [M, List.length_append]
    omega
  have htokM : (encTokens t).length ≤ M := Nat.le_trans (encList_length_ge (encTokens t)) hsM
  have hbang := encTermW_substBangPar_bang0_le xs body hM hxsM hbM 0 t hsM (by omega)
  have hM1 : 1 ≤ M := by omega
  have hsub_bnd : (encTermW (substBang0 xs body t)).length ≤ 4096 * M ^ 7 := by
    dsimp only [tW] at hsM
    have htW_7 : (encTermW t).length ≤ M ^ 7 := Nat.le_trans hsM (Nat.le_self_pow (by omega) _)
    have hmul : (encTokens t).length * (1500 * M ^ 6) ≤ M * (1500 * M ^ 6) :=
      Nat.mul_le_mul_right (1500 * M ^ 6) htokM
    have hp7 : M * (1500 * M ^ 6) = 1500 * M ^ 7 := by
      rw [Nat.mul_left_comm, ← Nat.pow_succ']
    rw [substBang0, ← bang0EnvAt_zero]
    omega
  have hinit_le : (pairWord [] (pairWord (pairWord (mkFrameW [] [] []) []) [])).length ≤
      maxW.length := by
    have h1 := substCap_le (outToks := []) (fs := [(0, 0, 0)]) (σ := []) hM hmax
      (by simp [encList])
      (fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        dsimp only
        exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩)
      (by simp only [List.length_singleton]; omega)
      (by simp only [List.map_nil, encList_nil, List.length_nil]; omega)
    simpa [encStack, encFrame, encList] using h1
  rw [capLen_eq_of_le hinit_le]
  have hfold := substGenFold_eq xs body xsW bodyW extraW maxW M t 0 0 0 false [] [] [] hM hmax
    (fun _ => rfl) (fun _ => rfl) hxsM hbM hsM (by omega) (fun _ => rfl) (by omega) (by omega)
    (fun _ hg => by cases hg) (by simp only [List.length_nil]; omega)
    (by simp only [List.map_nil, encList_nil, List.length_nil]; omega)
    (by simpa [encList, substMode, substBang0, bang0EnvAt_zero] using hsub_bnd)
  rcases hfold with ⟨σOut, _, _, heq⟩
  have heq' : (encTokens t).foldl (fun a tokW => capLen (substGenStepFn
      (pairWord (pairWord [] (pairWord xsW bodyW)) extraW) tokW a) maxW)
      (pairWord [] (pairWord (pairWord (mkFrameW [] [] []) []) [])) =
      pairWord (encTermW (substBang0 xs body t))
        (pairWord (encStack []) (encList (σOut.map encTermW))) := by
    simpa [encStack, encFrame, encList, substMode, substBang0, bang0EnvAt_zero, encTermW] using heq
  rw [heq', fstWord_pairWord]

end SubstAndExpand

end PNP.ElementaryLinearLogic
