import PNP.KabanetsImpagliazzoShamirQBF
import PNP.KabanetsImpagliazzoBmEvalCore

/-!
# Unconditional `tvQBF ∈ InBM_NEXP` via Shamir/Shen Witness Trees

This module finishes the proof of `SanthanamMA1LowerBound.tvQBF ∈ InBM_NEXP`:
1. Uniform suffix degree bound `opDegBound_shamirOps_drop_le` (`≤ max 2 f.mass`).
2. Polynomial-time `ValPolyComp` bottom-up verifier (`shamirLeaf`, `shamirBranch`,
   `valShamirRootCheck`, `valShamirPairVerify`).
3. Explicit witness trees `shamirWitnessTree` of bit-length `< 2 ^ ((|y| + 1) ^ 4)`
   and the main membership theorem `tvQBF_inBM_NEXP`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoShamirNEXP

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.KabanetsImpagliazzoWitnessIsolation
open PNP.KabanetsImpagliazzoShamirQBF

private theorem valFst_cons (x y : Val) : valFst (.cons x y) = x := rfl
private theorem valSnd_cons (x y : Val) : valSnd (.cons x y) = y := rfl

private theorem boolToVal_eq_valTrue (b : Bool) : boolToVal b = valTrue ↔ b = true := by
  cases b <;> simp [boolToVal, valTrue]

private theorem boolToVal_inj {a b : Bool} (h : boolToVal a = boolToVal b) : a = b := by
  cases a <;> cases b <;> simp [boolToVal, valTrue] at h ⊢

private theorem wordToVal_inj : Function.Injective wordToVal := by
  intro w1 w2 h
  induction w1 generalizing w2 with
  | nil => cases w2 with | nil => rfl | cons _ _ => cases h
  | cons b bs ih =>
      cases w2 with
      | nil => cases h
      | cons c cs =>
          injection h with hbc hrest
          have h1 : b = c := by cases b <;> cases c <;> simp [boolToVal, valTrue] at hbc ⊢
          subst h1
          exact congrArg _ (ih hrest)

private theorem natToVal_inj : Function.Injective natToVal :=
  fun _ _ h => natBits_injective (wordToVal_inj h)

private theorem encSize_unaryVal_le (n : Nat) : encSize (unaryVal n) ≤ 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      change 1 + 1 + encSize (unaryVal k) ≤ 2 * (k + 1) + 1
      omega

private theorem valAnd_eq_bool (p : Val) : ∃ b : Bool, valAnd p = boolToVal b := by
  dsimp only [valAnd]
  cases valFst p <;> cases valSnd p <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

private theorem valAnd_split_ne {x y : Val} (h : valAnd (.cons x y) ≠ .nil) : x ≠ .nil ∧ y ≠ .nil := by
  cases x with
  | nil => exact absurd rfl h
  | cons _ _ =>
      cases y with
      | nil => exact absurd rfl h
      | cons _ _ => exact ⟨(fun e => by cases e), (fun e => by cases e)⟩

private theorem bool_eq_valTrue_of_ne_nil {x : Val} (hb : ∃ b, x = boolToVal b) (h : x ≠ .nil) :
    x = valTrue := by
  rcases hb with ⟨_ | _, rfl⟩
  · exact absurd rfl h
  · rfl

private theorem valIsWordVal_eq_bool (xs : Val) : ∃ b : Bool, valIsWordVal xs = boolToVal b := by
  have hg : ∀ (u : Val) (acc : Bool), ∃ b : Bool,
      valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (valIsWordBit (valFst a))))
        u (boolToVal acc) .nil = boolToVal b := by
    intro u
    induction u with
    | nil => intro acc; exact ⟨acc, rfl⟩
    | cons h t _ iht =>
        intro acc
        obtain ⟨bh, hbh⟩ := valIsWordBit_eq_bool h
        change ∃ b : Bool, valFoldAux
          (fun a => valAnd (.cons (valFst (valSnd a)) (valIsWordBit (valFst a))))
          t (valAnd (.cons (boolToVal acc) (valIsWordBit h))) .nil = boolToVal b
        rw [hbh, valAnd_bool]
        exact iht (acc && bh)
  exact hg xs true

/-! ## Shamir/Shen Tree Verifier and `tvQBF ∈ InBM_NEXP` -/

section ShamirEvalTree

private theorem mem_drop_range_of_le_lt {n d k : Nat} (hd : d ≤ k) (hk : k < n) :
    k ∈ (List.range n).drop d :=
  List.mem_iff_getElem.mpr
    ⟨k - d, by rw [List.length_drop, List.length_range]; omega, by simp; omega⟩

/-- Uniform suffix degree bound: for `v < i₀`, every suffix `suf` of `shamirOpsFrom i₀ rest`
has `opDegBound suf f v ≤ max 2 f.mass`. -/
private theorem opDegBound_shamirOpsFrom_suffix_le {n : Nat} (f : FiniteSearch.Formula n) :
    ∀ (rest : List Bool) (i v : Nat), v < i →
      ∀ (p suf : List SanthanamMA1LowerBound.ShamirOp),
        p ++ suf = SanthanamMA1LowerBound.shamirOpsFrom i rest →
        SanthanamMA1LowerBound.opDegBound suf f v ≤ max 2 f.mass := by
  intro rest
  induction rest with
  | nil =>
      intro i v _ p suf hp
      have hnil : suf = [] := by
        simp only [SanthanamMA1LowerBound.shamirOpsFrom, List.append_eq_nil_iff] at hp
        exact hp.2
      subst hnil
      exact Nat.le_max_right 2 f.mass
  | cons q rest' ih =>
      intro i v hvi p suf hp
      set L := (List.range (i + 1)).map SanthanamMA1LowerBound.ShamirOp.lin
      set T := SanthanamMA1LowerBound.shamirOpsFrom (i + 1) rest'
      have hform : p ++ suf = SanthanamMA1LowerBound.ShamirOp.quant q i :: (L ++ T) := hp
      cases p with
      | nil =>
          simp only [List.nil_append] at hform
          subst hform
          have hne : i ≠ v := Nat.ne_of_gt hvi
          simp only [SanthanamMA1LowerBound.opDegBound, hne, ↓reduceIte]
          have h1 := SanthanamMA1LowerBound.opDegBound_lin_range (i + 1) v T f (by omega)
          exact le_trans (Nat.mul_le_mul_left 2 h1) (Nat.le_max_left 2 f.mass)
      | cons hd p' =>
          simp only [List.cons_append, List.cons.injEq] at hform
          have hsub : p' ++ suf = L ++ T := hform.2
          have hdrop : suf = (L ++ T).drop p'.length := by
            have h1 := congrArg (List.drop p'.length) hsub
            rwa [List.drop_left] at h1
          by_cases hlt : p'.length ≤ v
          · have hv_lt_L : v < L.length := by simp only [L, List.length_map, List.length_range]; omega
            have hv_split : (L ++ T).drop p'.length =
                ((List.range (i + 1)).drop p'.length).map SanthanamMA1LowerBound.ShamirOp.lin ++ T := by
              rw [List.drop_append_of_le_length (by simp only [L, List.length_map, List.length_range]; omega),
                List.map_drop]
            rw [hdrop, hv_split]
            have hin : v ∈ (List.range (i + 1)).drop p'.length :=
              mem_drop_range_of_le_lt hlt (by omega)
            have hmem : ∀ (xs : List Nat) (ops : List SanthanamMA1LowerBound.ShamirOp),
                v ∈ xs → SanthanamMA1LowerBound.opDegBound
                  (xs.map SanthanamMA1LowerBound.ShamirOp.lin ++ ops) f v = 1 := by
              intro xs ops hxv
              induction xs with
              | nil => cases hxv
              | cons a as iha =>
                  simp only [List.map_cons, List.cons_append, SanthanamMA1LowerBound.opDegBound]
                  by_cases hav : a = v
                  · simp [hav]
                  · have has : v ∈ as := (List.mem_cons.mp hxv).resolve_left (Ne.symm hav)
                    simp [hav, iha has]
            rw [hmem _ _ hin]
            exact le_trans (by decide : 1 ≤ 2) (Nat.le_max_left 2 f.mass)
          · by_cases hltL : p'.length < L.length
            · have hv_split : (L ++ T).drop p'.length =
                  ((List.range (i + 1)).drop p'.length).map SanthanamMA1LowerBound.ShamirOp.lin ++ T := by
                rw [List.drop_append_of_le_length (le_of_lt hltL), List.map_drop]
              rw [hdrop, hv_split]
              have hskip : ∀ (xs : List Nat) (ops : List SanthanamMA1LowerBound.ShamirOp),
                  (∀ j ∈ xs, j ≠ v) → SanthanamMA1LowerBound.opDegBound
                    (xs.map SanthanamMA1LowerBound.ShamirOp.lin ++ ops) f v =
                  SanthanamMA1LowerBound.opDegBound ops f v := by
                intro xs ops hxs
                induction xs with
                | nil => rfl
                | cons a as iha =>
                    simp only [List.map_cons, List.cons_append, SanthanamMA1LowerBound.opDegBound,
                      hxs a List.mem_cons_self, ↓reduceIte]
                    exact iha fun z hz => hxs z (List.mem_cons_of_mem _ hz)
              rw [hskip _ _ (fun j hj => by
                obtain ⟨idx, _, hjeq⟩ := List.getElem_of_mem hj
                simp only [List.getElem_drop, List.getElem_range] at hjeq
                omega)]
              exact ih (i + 1) v (by omega) [] T (List.nil_append _)
            · have hdropT : (L ++ T).drop p'.length = T.drop (p'.length - L.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le (le_of_not_gt hltL), List.nil_append]
              rw [hdrop, hdropT]
              exact ih (i + 1) v (by omega) (T.take (p'.length - L.length))
                (T.drop (p'.length - L.length)) (List.take_append_drop _ _)

private theorem opDegBound_shamirOps_drop_le (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    {stepIdx k : Nat} (hk_lt : stepIdx < (SanthanamMA1LowerBound.shamirOps qs).length)
    (hk_le : stepIdx + 1 ≤ k) :
    let ops := SanthanamMA1LowerBound.shamirOps qs
    SanthanamMA1LowerBound.opDegBound (ops.drop k) f (ops[stepIdx]'hk_lt).var ≤ max 2 f.mass := by
  have hgen : ∀ (rest : List Bool) (i sIdx k' : Nat)
      (hs : sIdx < (SanthanamMA1LowerBound.shamirOpsFrom i rest).length) (hle : sIdx + 1 ≤ k'),
      let ops := SanthanamMA1LowerBound.shamirOpsFrom i rest
      SanthanamMA1LowerBound.opDegBound (ops.drop k') f (ops[sIdx]'hs).var ≤ max 2 f.mass := by
    intro rest
    induction rest with
    | nil => intro _ _ _ hs; exact absurd hs (Nat.not_lt_zero _)
    | cons q rest' ih =>
        intro i sIdx k' hs hle
        dsimp only
        simp only [SanthanamMA1LowerBound.shamirOpsFrom] at hs ⊢
        set L := (List.range (i + 1)).map SanthanamMA1LowerBound.ShamirOp.lin
        set T := SanthanamMA1LowerBound.shamirOpsFrom (i + 1) rest'
        have hkpos : 1 ≤ k' := by omega
        have hdrop : (SanthanamMA1LowerBound.ShamirOp.quant q i :: (L ++ T)).drop k' =
            (L ++ T).drop (k' - 1) := by
          cases k' with | zero => omega | succ m => rfl
        cases sIdx with
        | zero =>
            simp only [List.getElem_cons_zero, SanthanamMA1LowerBound.ShamirOp.var]
            rw [hdrop]
            by_cases hm : k' - 1 ≤ i
            · have hsplit : (L ++ T).drop (k' - 1) =
                  ((List.range (i + 1)).drop (k' - 1)).map SanthanamMA1LowerBound.ShamirOp.lin ++ T := by
                rw [List.drop_append_of_le_length (by simp only [L, List.length_map, List.length_range]; omega),
                  List.map_drop]
              rw [hsplit]
              have hin : i ∈ (List.range (i + 1)).drop (k' - 1) :=
                mem_drop_range_of_le_lt hm (Nat.lt_succ_self i)
              have hmem : ∀ (xs : List Nat) (ops : List SanthanamMA1LowerBound.ShamirOp),
                  i ∈ xs → SanthanamMA1LowerBound.opDegBound
                    (xs.map SanthanamMA1LowerBound.ShamirOp.lin ++ ops) f i = 1 := by
                intro xs ops hxi
                induction xs with
                | nil => cases hxi
                | cons a as iha =>
                    simp only [List.map_cons, List.cons_append, SanthanamMA1LowerBound.opDegBound]
                    by_cases hai : a = i
                    · simp [hai]
                    · simp [hai, iha ((List.mem_cons.mp hxi).resolve_left (Ne.symm hai))]
              rw [hmem _ _ hin]
              exact le_trans (by decide : 1 ≤ 2) (Nat.le_max_left 2 f.mass)
            · have hL_len : L.length ≤ k' - 1 := by simp only [L, List.length_map, List.length_range]; omega
              have hdropT : (L ++ T).drop (k' - 1) = T.drop ((k' - 1) - L.length) := by
                rw [List.drop_append, List.drop_eq_nil_of_le hL_len, List.nil_append]
              rw [hdropT]
              exact opDegBound_shamirOpsFrom_suffix_le f rest' (i + 1) i (Nat.lt_succ_self i)
                (T.take ((k' - 1) - L.length)) (T.drop ((k' - 1) - L.length)) (List.take_append_drop _ _)
        | succ s' =>
            simp only [List.getElem_cons_succ]
            set M := L ++ T
            have hLT : s' < M.length := Nat.lt_of_succ_lt_succ hs
            rw [hdrop]
            have hL_len : L.length = i + 1 := by simp only [L, List.length_map, List.length_range]
            by_cases hsL : s' < L.length
            · have hvar : M[s']'hLT = SanthanamMA1LowerBound.ShamirOp.lin s' := by
                dsimp only [M]
                rw [List.getElem_append_left hsL]
                simp only [L, List.getElem_map, List.getElem_range]
              change SanthanamMA1LowerBound.opDegBound (M.drop (k' - 1)) f (M[s']'hLT).var ≤ max 2 f.mass
              rw [hvar]
              simp only [SanthanamMA1LowerBound.ShamirOp.var]
              by_cases hmL : k' - 1 < L.length
              · have hsplit : M.drop (k' - 1) =
                    ((List.range (i + 1)).drop (k' - 1)).map SanthanamMA1LowerBound.ShamirOp.lin ++ T := by
                  dsimp only [M]
                  rw [List.drop_append_of_le_length (le_of_lt hmL), List.map_drop]
                rw [hsplit]
                have hskip : ∀ (xs : List Nat) (ops : List SanthanamMA1LowerBound.ShamirOp),
                    (∀ j ∈ xs, j ≠ s') → SanthanamMA1LowerBound.opDegBound
                      (xs.map SanthanamMA1LowerBound.ShamirOp.lin ++ ops) f s' =
                    SanthanamMA1LowerBound.opDegBound ops f s' := by
                  intro xs ops hxs
                  induction xs with
                  | nil => rfl
                  | cons a as iha =>
                      simp only [List.map_cons, List.cons_append, SanthanamMA1LowerBound.opDegBound,
                        hxs a List.mem_cons_self, ↓reduceIte]
                      exact iha fun z hz => hxs z (List.mem_cons_of_mem _ hz)
                rw [hskip _ _ (fun j hj => by
                  obtain ⟨idx, _, hjeq⟩ := List.getElem_of_mem hj
                  simp only [List.getElem_drop, List.getElem_range] at hjeq
                  omega)]
                exact opDegBound_shamirOpsFrom_suffix_le f rest' (i + 1) s' (by omega) [] T (List.nil_append _)
              · have hdropT : M.drop (k' - 1) = T.drop ((k' - 1) - L.length) := by
                  dsimp only [M]
                  rw [List.drop_append, List.drop_eq_nil_of_le (le_of_not_gt hmL), List.nil_append]
                rw [hdropT]
                exact opDegBound_shamirOpsFrom_suffix_le f rest' (i + 1) s' (by omega)
                  (T.take ((k' - 1) - L.length)) (T.drop ((k' - 1) - L.length)) (List.take_append_drop _ _)
            · have hsT : s' - L.length < T.length := by
                dsimp only [M] at hLT; simp only [List.length_append] at hLT; omega
              have hget : M[s']'hLT = T[s' - L.length]'hsT := by
                dsimp only [M]
                exact List.getElem_append_right (le_of_not_gt hsL)
              have hdropT : M.drop (k' - 1) = T.drop ((k' - 1) - L.length) := by
                dsimp only [M]
                rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
              change SanthanamMA1LowerBound.opDegBound (M.drop (k' - 1)) f (M[s']'hLT).var ≤ max 2 f.mass
              rw [hget, hdropT]
              exact ih (i + 1) (s' - L.length) (k' - 1 - L.length) hsT (by omega)
  exact hgen qs 0 stepIdx k hk_lt hk_le

private def valOpVar (op : Val) : Val :=
  match valFst op with
  | .nil => valSnd op
  | .cons _ _ => valSnd (valSnd op)

private theorem vp_valOpVar : ValPolyComp valOpVar :=
  vp_ite vp_fst (vp_sndOf vp_snd) vp_snd

private theorem valOpVar_eq (op : SanthanamMA1LowerBound.ShamirOp) :
    valOpVar (shamirOpToVal op) = natToVal op.var := by
  cases op with
  | lin v => rfl
  | quant q v => rfl

private def valEvalOpStep (m op xs r0 r1 : Val) : Val :=
  let v := valOpVar op
  match valFst op with
  | .nil =>
      let xv := valF2Mod (.cons (valListGetDN xs v .nil) m)
      valF2Mod (.cons (valNatXor (.cons (valGFMulM m (valF2Mod (.cons (valNatXor (.cons (natToVal 1) xv)) m)) r0)
        (valGFMulM m xv r1))) m)
  | .cons _ _ =>
      match valFst (valSnd op) with
      | .nil => valGFMulM m r0 r1
      | .cons _ _ =>
          valF2Mod (.cons (valNatXor (.cons (natToVal 1)
            (valGFMulM m (valF2Mod (.cons (valNatXor (.cons (natToVal 1) r0)) m))
              (valF2Mod (.cons (valNatXor (.cons (natToVal 1) r1)) m))))) m)

private theorem vp_valEvalOpStep {m op xs r0 r1 : Val → Val}
    (hm : ValPolyComp m) (hop : ValPolyComp op) (hxs : ValPolyComp xs)
    (hr0 : ValPolyComp r0) (hr1 : ValPolyComp r1) :
    ValPolyComp (fun a => valEvalOpStep (m a) (op a) (xs a) (r0 a) (r1 a)) := by
  let fn : Val → Val := fun a =>
    let mm := m a; let opp := op a; let xss := xs a; let a0 := r0 a; let a1 := r1 a
    let vv := valOpVar opp
    match valFst opp with
    | .nil =>
        let xv := valF2Mod (.cons (valListGetDN xss vv .nil) mm)
        valF2Mod (.cons (valNatXor (.cons (valGFMulM mm (valF2Mod (.cons (valNatXor (.cons (natToVal 1) xv)) mm)) a0)
          (valGFMulM mm xv a1))) mm)
    | .cons _ _ =>
        match valFst (valSnd opp) with
        | .nil => valGFMulM mm a0 a1
        | .cons _ _ =>
            valF2Mod (.cons (valNatXor (.cons (natToVal 1)
              (valGFMulM mm (valF2Mod (.cons (valNatXor (.cons (natToVal 1) a0)) mm))
                (valF2Mod (.cons (valNatXor (.cons (natToVal 1) a1)) mm))))) mm)
  have hxv : ValPolyComp (fun a => valF2Mod (.cons (valListGetDN (xs a) (valOpVar (op a)) .nil) (m a))) :=
    vp_map2 vp_valF2Mod (vp_map3 vp_valListGetDN hxs (vp_comp vp_valOpVar hop) (vp_const .nil)) hm
  have hlin : ValPolyComp (fun a =>
      let mm := m a; let xv := valF2Mod (.cons (valListGetDN (xs a) (valOpVar (op a)) .nil) mm)
      valF2Mod (.cons (valNatXor (.cons
        (valGFMulM mm (valF2Mod (.cons (valNatXor (.cons (natToVal 1) xv)) mm)) (r0 a))
        (valGFMulM mm xv (r1 a)))) mm)) :=
    vp_let hxv (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor
      (vp_map3 vp_valGFMulM (vp_comp hm vp_snd)
        (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1)) vp_fst) (vp_comp hm vp_snd))
        (vp_comp hr0 vp_snd))
      (vp_map3 vp_valGFMulM (vp_comp hm vp_snd) vp_fst (vp_comp hr1 vp_snd))) (vp_comp hm vp_snd))
  have hex : ValPolyComp (fun a =>
      let mm := m a
      valF2Mod (.cons (valNatXor (.cons (natToVal 1)
        (valGFMulM mm (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (r0 a))) mm))
          (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (r1 a))) mm))))) mm)) :=
    vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1))
      (vp_map3 vp_valGFMulM hm
        (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hr0) hm)
        (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hr1) hm))) hm
  exact valPolyComp_congr (fun _ => rfl)
    (vp_ite (vp_fstOf hop) (vp_ite (vp_fstOf (vp_sndOf hop)) hex (vp_map3 vp_valGFMulM hm hr0 hr1)) hlin)

private theorem valEvalOpStep_eq (e : Nat) {n : Nat} (op : SanthanamMA1LowerBound.ShamirOp)
    (xs : List Nat) (hxs : xs.length = n) (r0 r1 : Nat)
    (hr0 : r0 < 2 ^ SanthanamMA1LowerBound.serretDeg e)
    (hr1 : r1 < 2 ^ SanthanamMA1LowerBound.serretDeg e) :
    valEvalOpStep (natToVal (SanthanamMA1LowerBound.serretPoly e)) (shamirOpToVal op)
        (listToVal natToVal xs) (natToVal r0) (natToVal r1) =
      natToVal (match op with
        | .quant false _ => SanthanamMA1LowerBound.gfMul e r0 r1
        | .quant true _ => 1 ^^^ SanthanamMA1LowerBound.gfMul e (1 ^^^ r0) (1 ^^^ r1)
        | .lin v =>
            let xv := SanthanamMA1LowerBound.finGet e (@SanthanamMA1LowerBound.listToFinFun n xs) v
            SanthanamMA1LowerBound.gfMul e (1 ^^^ xv) r0 ^^^ SanthanamMA1LowerBound.gfMul e xv r1) := by
  have h1lt := SanthanamMA1LowerBound.one_lt_serretPow e
  have hpos := SanthanamMA1LowerBound.serretPoly_pos e
  dsimp only [valEvalOpStep]
  rw [valOpVar_eq]
  cases op with
  | quant isEx v =>
      cases isEx with
      | false =>
          change valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal r0) (natToVal r1) = _
          rw [valGFMulM_nat]
      | true =>
          change valF2Mod (.cons (valNatXor (.cons (natToVal 1)
            (valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e))
              (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (natToVal r0)))
                (natToVal (SanthanamMA1LowerBound.serretPoly e))))
              (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (natToVal r1)))
                (natToVal (SanthanamMA1LowerBound.serretPoly e)))))))
            (natToVal (SanthanamMA1LowerBound.serretPoly e))) = _
          rw [valNatXor_nat, valNatXor_nat, valF2Mod_nat hpos, valF2Mod_nat hpos]
          simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
            SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
          rw [SanthanamMA1LowerBound.gfReduce_of_lt e (1 ^^^ r0) (Nat.xor_lt_two_pow h1lt hr0),
            SanthanamMA1LowerBound.gfReduce_of_lt e (1 ^^^ r1) (Nat.xor_lt_two_pow h1lt hr1),
            valGFMulM_nat, valNatXor_nat, valF2Mod_nat hpos]
          simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
            SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
          rw [SanthanamMA1LowerBound.gfReduce_of_lt e _
            (Nat.xor_lt_two_pow h1lt (SanthanamMA1LowerBound.gfMul_lt e _ _))]
  | lin v =>
      have hfin : SanthanamMA1LowerBound.gfReduce e (xs.getD v 0) =
          SanthanamMA1LowerBound.finGet e (@SanthanamMA1LowerBound.listToFinFun n xs) v := by
        dsimp only [SanthanamMA1LowerBound.finGet, SanthanamMA1LowerBound.listToFinFun]
        by_cases hv : v < n
        · simp [hv]
        · have hge : xs.length ≤ v := by omega
          simp [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          exact SanthanamMA1LowerBound.gfReduce_of_lt e 0 (Nat.pow_pos (by decide))
      have hxv_lt : SanthanamMA1LowerBound.finGet e (@SanthanamMA1LowerBound.listToFinFun n xs) v <
          2 ^ SanthanamMA1LowerBound.serretDeg e := SanthanamMA1LowerBound.finGet_lt e _ v
      change valF2Mod (.cons (valNatXor (.cons
          (valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (valF2Mod (.cons (valNatXor (.cons (natToVal 1)
              (valF2Mod (.cons (valListGetDN (listToVal natToVal xs) (natToVal v) .nil)
                (natToVal (SanthanamMA1LowerBound.serretPoly e))))))
              (natToVal (SanthanamMA1LowerBound.serretPoly e))))
            (natToVal r0))
          (valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (valF2Mod (.cons (valListGetDN (listToVal natToVal xs) (natToVal v) .nil)
              (natToVal (SanthanamMA1LowerBound.serretPoly e))))
            (natToVal r1))))
        (natToVal (SanthanamMA1LowerBound.serretPoly e))) = _
      rw [← natToVal_zero, valListGetDN_list, valF2Mod_nat hpos]
      simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
        SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
      rw [hfin, valNatXor_nat, valF2Mod_nat hpos]
      simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
        SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
      rw [SanthanamMA1LowerBound.gfReduce_of_lt e _ (Nat.xor_lt_two_pow h1lt hxv_lt),
        valGFMulM_nat, valGFMulM_nat, valNatXor_nat, valF2Mod_nat hpos]
      simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
        SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
      rw [SanthanamMA1LowerBound.gfReduce_of_lt e _ (Nat.xor_lt_two_pow
        (SanthanamMA1LowerBound.gfMul_lt e _ _) (SanthanamMA1LowerBound.gfMul_lt e _ _))]

private def valEvalPolyStep (m op xs vU r0 r1 : Val) : Val :=
  let j := valOpVar op
  let mm1 := valF2Mod (.cons (natToVal 1) m)
  match valNatEq (.cons j vU) with
  | .cons _ _ =>
      match valFst op with
      | .nil => .cons r0 (.cons (valF2Mod (.cons (valNatXor (.cons r0 r1)) m)) .nil)
      | .cons _ _ =>
          match valFst (valSnd op) with
          | .nil => .cons (valGFMulM m r0 r1) .nil
          | .cons _ _ =>
              .cons (valF2Mod (.cons (valNatXor (.cons (natToVal 1)
                (valGFMulM m (valF2Mod (.cons (valNatXor (.cons (natToVal 1) r0)) m))
                  (valF2Mod (.cons (valNatXor (.cons (natToVal 1) r1)) m))))) m)) .nil
  | .nil =>
      match valFst op with
      | .nil =>
          let xj := valF2Mod (.cons (valListGetDN xs j .nil) m)
          valGFPolyXor m (valGFPolyScale m (valF2Mod (.cons (valNatXor (.cons (natToVal 1) xj)) m)) r0)
            (valGFPolyScale m xj r1)
      | .cons _ _ =>
          match valFst (valSnd op) with
          | .nil => valGFPolyMul m r0 r1
          | .cons _ _ =>
              valGFPolyXor m (.cons mm1 .nil)
                (valGFPolyMul m (valGFPolyXor m (.cons mm1 .nil) r0) (valGFPolyXor m (.cons mm1 .nil) r1))

private theorem vp_valEvalPolyStep {m op xs vU r0 r1 : Val → Val}
    (hm : ValPolyComp m) (hop : ValPolyComp op) (hxs : ValPolyComp xs)
    (hvU : ValPolyComp vU) (hr0 : ValPolyComp r0) (hr1 : ValPolyComp r1) :
    ValPolyComp (fun a => valEvalPolyStep (m a) (op a) (xs a) (vU a) (r0 a) (r1 a)) := by
  have heq : ValPolyComp (fun a =>
      match valFst (op a) with
      | .nil => .cons (r0 a) (.cons (valF2Mod (.cons (valNatXor (.cons (r0 a) (r1 a))) (m a))) .nil)
      | .cons _ _ =>
          match valFst (valSnd (op a)) with
          | .nil => .cons (valGFMulM (m a) (r0 a) (r1 a)) .nil
          | .cons _ _ =>
              .cons (valF2Mod (.cons (valNatXor (.cons (natToVal 1)
                (valGFMulM (m a) (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (r0 a))) (m a)))
                  (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (r1 a))) (m a)))))) (m a))) .nil) :=
    vp_ite (vp_fstOf hop)
      (vp_ite (vp_fstOf (vp_sndOf hop))
        (vp_pair (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1))
          (vp_map3 vp_valGFMulM hm
            (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hr0) hm)
            (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1)) hr1) hm))) hm)
          (vp_const .nil))
        (vp_pair (vp_map3 vp_valGFMulM hm hr0 hr1) (vp_const .nil)))
      (vp_pair hr0 (vp_pair (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor hr0 hr1) hm) (vp_const .nil)))
  have hxj : ValPolyComp (fun a => valF2Mod (.cons (valListGetDN (xs a) (valOpVar (op a)) .nil) (m a))) :=
    vp_map2 vp_valF2Mod (vp_map3 vp_valListGetDN hxs (vp_comp vp_valOpVar hop) (vp_const .nil)) hm
  have hlin_ne : ValPolyComp (fun a =>
      let mm := m a; let xj := valF2Mod (.cons (valListGetDN (xs a) (valOpVar (op a)) .nil) mm)
      valGFPolyXor mm (valGFPolyScale mm (valF2Mod (.cons (valNatXor (.cons (natToVal 1) xj)) mm)) (r0 a))
        (valGFPolyScale mm xj (r1 a))) :=
    vp_let hxj
      (vp_valGFPolyXor (vp_comp hm vp_snd)
        (vp_valGFPolyScale (vp_comp hm vp_snd)
          (vp_map2 vp_valF2Mod (vp_map2 vp_valNatXor (vp_const (natToVal 1)) vp_fst) (vp_comp hm vp_snd))
          (vp_comp hr0 vp_snd))
        (vp_valGFPolyScale (vp_comp hm vp_snd) vp_fst (vp_comp hr1 vp_snd)))
  have hmm1 : ValPolyComp (fun a => .cons (valF2Mod (.cons (natToVal 1) (m a))) .nil) :=
    vp_pair (vp_map2 vp_valF2Mod (vp_const (natToVal 1)) hm) (vp_const .nil)
  have hne : ValPolyComp (fun a =>
      let mm := m a; let mm1 := valF2Mod (.cons (natToVal 1) mm)
      match valFst (op a) with
      | .nil =>
          let xj := valF2Mod (.cons (valListGetDN (xs a) (valOpVar (op a)) .nil) mm)
          valGFPolyXor mm (valGFPolyScale mm (valF2Mod (.cons (valNatXor (.cons (natToVal 1) xj)) mm)) (r0 a))
            (valGFPolyScale mm xj (r1 a))
      | .cons _ _ =>
          match valFst (valSnd (op a)) with
          | .nil => valGFPolyMul mm (r0 a) (r1 a)
          | .cons _ _ =>
              valGFPolyXor mm (.cons mm1 .nil)
                (valGFPolyMul mm (valGFPolyXor mm (.cons mm1 .nil) (r0 a))
                  (valGFPolyXor mm (.cons mm1 .nil) (r1 a)))) :=
    vp_ite (vp_fstOf hop)
      (vp_ite (vp_fstOf (vp_sndOf hop))
        (vp_valGFPolyXor hm hmm1
          (vp_valGFPolyMul hm (vp_valGFPolyXor hm hmm1 hr0) (vp_valGFPolyXor hm hmm1 hr1)))
        (vp_valGFPolyMul hm hr0 hr1))
      hlin_ne
  have hfull := vp_ite (vp_map2 vp_valNatEq (vp_comp vp_valOpVar hop) hvU) heq hne
  refine valPolyComp_congr (fun a => ?_) hfull
  dsimp only [valEvalPolyStep]
  cases valNatEq (.cons (valOpVar (op a)) (vU a)) <;> cases valFst (op a) <;>
    try (cases valFst (valSnd (op a)) <;> rfl)

private def shamirLeaf (a : Val) : Val :=
  let p := valFst a
  let ctx := valSnd a
  let m := valFst ctx
  let r1 := valSnd ctx
  let ops := valFst r1
  let r2 := valSnd r1
  let dU := valFst r2
  let r3 := valSnd r2
  let wLenU := valFst r3
  let r4 := valSnd r3
  let qsLenU := valFst r4
  let r5 := valSnd r4
  let vU := valFst r5
  let f := valSnd r5
  match p with
  | .cons mode (.cons kU xs) =>
      let okHead := valAnd (.cons (valIsWordBit mode) (valAnd (.cons (valIsUnaryVal kU)
        (valAnd (.cons (valNot (valDropBy kU ops)) (valAnd (.cons (valNot (valDropBy ops kU))
          (valAnd (.cons (valNatEq (.cons (valListLen xs) (valListLen qsLenU)))
            (valIsNatVec wLenU xs))))))))))
      match okHead with
      | .nil => .nil
      | .cons _ _ =>
          match mode with
          | .nil =>
              let res := valArithEval m xs f
              match valIsCanonNat wLenU res with
              | .nil => .nil
              | .cons _ _ => .cons .nil (.cons kU (.cons xs res))
          | .cons _ _ =>
              let res := valArithPoly m xs f vU
              let okRes := valAnd (.cons (valNatLe (.cons (valListLen res) (valNatSucc (valListLen dU))))
                (valIsNatVec wLenU res))
              match okRes with
              | .nil => .nil
              | .cons _ _ => .cons valTrue (.cons kU (.cons xs res))
  | _ => .nil

private theorem vp_shamirLeaf : ValPolyComp shamirLeaf := by
  have hm := vp_fstOf vp_snd
  have hops := vp_fstOf (vp_sndOf vp_snd)
  have hdU := vp_fstOf (vp_sndOf (vp_sndOf vp_snd))
  have hwLenU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))
  have hqsLenU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))))
  have hvU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))))
  have hf := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))))
  have hmode := vp_fstOf vp_fst
  have hkU := vp_fstOf (vp_sndOf vp_fst)
  have hxs := vp_sndOf (vp_sndOf vp_fst)
  have hokHead :=
    vp_map2 vp_valAnd (vp_comp vp_valIsWordBit hmode)
      (vp_map2 vp_valAnd (vp_comp vp_valIsUnaryVal hkU)
        (vp_map2 vp_valAnd (vp_comp vp_valNot (vp_map2 vp_valDropBy hkU hops))
          (vp_map2 vp_valAnd (vp_comp vp_valNot (vp_map2 vp_valDropBy hops hkU))
            (vp_map2 vp_valAnd
              (vp_map2 vp_valNatEq (vp_comp vp_valListLen hxs) (vp_comp vp_valListLen hqsLenU))
              (vp_valIsNatVec hwLenU hxs)))))
  have hmodeNil :=
    vp_let (vp_map3 vp_valArithEval hm hxs hf)
      (vp_ite (vp_valIsCanonNat (vp_comp hwLenU vp_snd) vp_fst)
        (vp_pair (vp_const .nil) (vp_pair (vp_comp hkU vp_snd) (vp_pair (vp_comp hxs vp_snd) vp_fst)))
        (vp_const .nil))
  have hmodeCons :=
    vp_let (vp_valArithPoly hm hxs hf hvU)
      (vp_ite (vp_map2 vp_valAnd
          (vp_map2 vp_valNatLe (vp_comp vp_valListLen vp_fst)
            (vp_comp vp_valNatSucc (vp_comp vp_valListLen (vp_comp hdU vp_snd))))
          (vp_valIsNatVec (vp_comp hwLenU vp_snd) vp_fst))
        (vp_pair (vp_const valTrue) (vp_pair (vp_comp hkU vp_snd) (vp_pair (vp_comp hxs vp_snd) vp_fst)))
        (vp_const .nil))
  have hfull := vp_ite vp_fst
    (vp_ite (vp_sndOf vp_fst)
      (vp_ite hokHead (vp_ite hmode hmodeCons hmodeNil) (vp_const .nil))
      (vp_const .nil))
    (vp_const .nil)
  exact valPolyComp_congr (fun a => by
    dsimp only [shamirLeaf]
    cases a with
    | nil => rfl
    | cons p ctx =>
        cases p with
        | nil => rfl
        | cons mode p1 =>
            cases p1 with
            | nil => rfl
            | cons kU xs => rfl) hfull

private def shamirBranch (a : Val) : Val :=
  let tag := valFst a
  let vl := valFst (valSnd a)
  let vr := valFst (valSnd (valSnd a))
  let ctx := valSnd (valSnd (valSnd a))
  let m := valFst ctx
  let r1 := valSnd ctx
  let ops := valFst r1
  let r2 := valSnd r1
  let dU := valFst r2
  let r3 := valSnd r2
  let wLenU := valFst r3
  let r4 := valSnd r3
  let qsLenU := valFst r4
  let r5 := valSnd r4
  let vU := valFst r5
  match tag, vl, vr with
  | .cons mode (.cons kU xs), .cons modeL (.cons kL (.cons xsL resL)),
      .cons modeR (.cons kR (.cons xsR resR)) =>
      match valDropBy kU ops with
      | .nil => .nil
      | .cons op _ =>
          let j := valOpVar op
          let okHead := valAnd (.cons (valIsWordBit mode) (valAnd (.cons (valIsUnaryVal kU)
            (valAnd (.cons (valNatEq (.cons (valListLen xs) (valListLen qsLenU)))
              (valIsNatVec wLenU xs))))))
          let okKidsK := valAnd (.cons (valIsUnaryVal kL)
            (valAnd (.cons (valNatEq (.cons (valListLen kL) (valNatSucc (valListLen kU))))
              (valAnd (.cons (valIsUnaryVal kR)
                (valNatEq (.cons (valListLen kR) (valNatSucc (valListLen kU)))))))))
          let okKidsX := valAnd (.cons (valNatListEq xsL (valListUpdN xs j .nil))
            (valNatListEq xsR (valListUpdN xs j (natToVal 1))))
          let chMode := match mode with
            | .nil => .nil
            | .cons _ _ => match valNatEq (.cons j vU) with | .nil => valTrue | .cons _ _ => .nil
          let okModes := valAnd (.cons (valWordEq (.cons modeL chMode)) (valWordEq (.cons modeR chMode)))
          match valAnd (.cons okHead (valAnd (.cons okKidsK (valAnd (.cons okKidsX okModes))))) with
          | .nil => .nil
          | .cons _ _ =>
              match mode with
              | .nil =>
                  let res := valEvalOpStep m op xs resL resR
                  match valIsCanonNat wLenU res with
                  | .nil => .nil
                  | .cons _ _ => .cons .nil (.cons kU (.cons xs res))
              | .cons _ _ =>
                  let res := valEvalPolyStep m op xs vU resL resR
                  let okRes := valAnd (.cons (valNatLe (.cons (valListLen res) (valNatSucc (valListLen dU))))
                    (valIsNatVec wLenU res))
                  match okRes with
                  | .nil => .nil
                  | .cons _ _ => .cons valTrue (.cons kU (.cons xs res))
  | _, _, _ => .nil

private def shamirBranchCheck (p : Val) : Val :=
  let op := valFst p
  let a := valSnd p
  let tag := valFst a
  let vl := valFst (valSnd a)
  let vr := valFst (valSnd (valSnd a))
  let ctx := valSnd (valSnd (valSnd a))
  let r1 := valSnd ctx
  let r2 := valSnd r1
  let r3 := valSnd r2
  let wLenU := valFst r3
  let r4 := valSnd r3
  let qsLenU := valFst r4
  let r5 := valSnd r4
  let vU := valFst r5
  let mode := valFst tag
  let kU := valFst (valSnd tag)
  let xs := valSnd (valSnd tag)
  let modeL := valFst vl
  let kL := valFst (valSnd vl)
  let xsL := valFst (valSnd (valSnd vl))
  let modeR := valFst vr
  let kR := valFst (valSnd vr)
  let xsR := valFst (valSnd (valSnd vr))
  let j := valOpVar op
  let okHead := valAnd (.cons (valIsWordBit mode) (valAnd (.cons (valIsUnaryVal kU)
    (valAnd (.cons (valNatEq (.cons (valListLen xs) (valListLen qsLenU)))
      (valIsNatVec wLenU xs))))))
  let okKidsK := valAnd (.cons (valIsUnaryVal kL)
    (valAnd (.cons (valNatEq (.cons (valListLen kL) (valNatSucc (valListLen kU))))
      (valAnd (.cons (valIsUnaryVal kR)
        (valNatEq (.cons (valListLen kR) (valNatSucc (valListLen kU)))))))))
  let okKidsX := valAnd (.cons (valNatListEq xsL (valListUpdN xs j .nil))
    (valNatListEq xsR (valListUpdN xs j (natToVal 1))))
  let chMode := match mode with
    | .nil => .nil
    | .cons _ _ => match valNatEq (.cons j vU) with | .nil => valTrue | .cons _ _ => .nil
  let okModes := valAnd (.cons (valWordEq (.cons modeL chMode)) (valWordEq (.cons modeR chMode)))
  valAnd (.cons okHead (valAnd (.cons okKidsK (valAnd (.cons okKidsX okModes)))))

private theorem vp_shamirBranchCheck : ValPolyComp shamirBranchCheck := by
  have hop := vp_fst
  have ha := vp_snd
  have hj := vp_comp vp_valOpVar hop
  have htag := vp_fstOf ha
  have hvl := vp_fstOf (vp_sndOf ha)
  have hvr := vp_fstOf (vp_sndOf (vp_sndOf ha))
  have hctx := vp_sndOf (vp_sndOf (vp_sndOf ha))
  have hwLenU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hctx)))
  have hqsLenU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hctx))))
  have hvU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hctx)))))
  have hmode := vp_fstOf htag
  have hkU := vp_fstOf (vp_sndOf htag)
  have hxs := vp_sndOf (vp_sndOf htag)
  have hmL := vp_fstOf hvl
  have hkL := vp_fstOf (vp_sndOf hvl)
  have hxsL := vp_fstOf (vp_sndOf (vp_sndOf hvl))
  have hmR := vp_fstOf hvr
  have hkR := vp_fstOf (vp_sndOf hvr)
  have hxsR := vp_fstOf (vp_sndOf (vp_sndOf hvr))
  have hokH := vp_map2 vp_valAnd (vp_comp vp_valIsWordBit hmode)
    (vp_map2 vp_valAnd (vp_comp vp_valIsUnaryVal hkU)
      (vp_map2 vp_valAnd (vp_map2 vp_valNatEq (vp_comp vp_valListLen hxs) (vp_comp vp_valListLen hqsLenU))
        (vp_valIsNatVec hwLenU hxs)))
  have hokK := vp_map2 vp_valAnd (vp_comp vp_valIsUnaryVal hkL)
    (vp_map2 vp_valAnd
      (vp_map2 vp_valNatEq (vp_comp vp_valListLen hkL) (vp_comp vp_valNatSucc (vp_comp vp_valListLen hkU)))
      (vp_map2 vp_valAnd (vp_comp vp_valIsUnaryVal hkR)
        (vp_map2 vp_valNatEq (vp_comp vp_valListLen hkR) (vp_comp vp_valNatSucc (vp_comp vp_valListLen hkU)))))
  have hokX := vp_map2 vp_valAnd
    (vp_valNatListEq hxsL (vp_map3 vp_valListUpdN hxs hj (vp_const .nil)))
    (vp_valNatListEq hxsR (vp_map3 vp_valListUpdN hxs hj (vp_const (natToVal 1))))
  have hchM := vp_ite hmode
    (vp_ite (vp_map2 vp_valNatEq hj hvU) (vp_const .nil) (vp_const valTrue)) (vp_const .nil)
  have hokM := vp_map2 vp_valAnd (vp_comp vp_valWordEq (vp_pair hmL hchM))
    (vp_comp vp_valWordEq (vp_pair hmR hchM))
  exact vp_map2 vp_valAnd hokH (vp_map2 vp_valAnd hokK (vp_map2 vp_valAnd hokX hokM))

private def shamirBranchBody (p : Val) : Val :=
  let op := valFst p
  let a := valSnd p
  let tag := valFst a
  let vl := valFst (valSnd a)
  let vr := valFst (valSnd (valSnd a))
  let ctx := valSnd (valSnd (valSnd a))
  let m := valFst ctx
  let r1 := valSnd ctx
  let r2 := valSnd r1
  let dU := valFst r2
  let r3 := valSnd r2
  let wLenU := valFst r3
  let r4 := valSnd r3
  let r5 := valSnd r4
  let vU := valFst r5
  let mode := valFst tag
  let kU := valFst (valSnd tag)
  let xs := valSnd (valSnd tag)
  let resL := valSnd (valSnd (valSnd vl))
  let resR := valSnd (valSnd (valSnd vr))
  match mode with
  | .nil =>
      let res := valEvalOpStep m op xs resL resR
      match valIsCanonNat wLenU res with
      | .nil => .nil
      | .cons _ _ => .cons .nil (.cons kU (.cons xs res))
  | .cons _ _ =>
      let res := valEvalPolyStep m op xs vU resL resR
      let okRes := valAnd (.cons (valNatLe (.cons (valListLen res) (valNatSucc (valListLen dU))))
        (valIsNatVec wLenU res))
      match okRes with
      | .nil => .nil
      | .cons _ _ => .cons valTrue (.cons kU (.cons xs res))

private theorem vp_shamirBranchBody : ValPolyComp shamirBranchBody := by
  have hop := vp_fst
  have ha := vp_snd
  have htag := vp_fstOf ha
  have hvl := vp_fstOf (vp_sndOf ha)
  have hvr := vp_fstOf (vp_sndOf (vp_sndOf ha))
  have hctx := vp_sndOf (vp_sndOf (vp_sndOf ha))
  have hm := vp_fstOf hctx
  have hdU := vp_fstOf (vp_sndOf (vp_sndOf hctx))
  have hwLenU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hctx)))
  have hvU := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hctx)))))
  have hmode := vp_fstOf htag
  have hkU := vp_fstOf (vp_sndOf htag)
  have hxs := vp_sndOf (vp_sndOf htag)
  have hrL := vp_sndOf (vp_sndOf (vp_sndOf hvl))
  have hrR := vp_sndOf (vp_sndOf (vp_sndOf hvr))
  have hmn := vp_let (vp_valEvalOpStep hm hop hxs hrL hrR)
    (vp_ite (vp_valIsCanonNat (vp_comp hwLenU vp_snd) vp_fst)
      (vp_pair (vp_const .nil) (vp_pair (vp_comp hkU vp_snd) (vp_pair (vp_comp hxs vp_snd) vp_fst)))
      (vp_const .nil))
  have hmc := vp_let (vp_valEvalPolyStep hm hop hxs hvU hrL hrR)
    (vp_ite (vp_map2 vp_valAnd
        (vp_map2 vp_valNatLe (vp_comp vp_valListLen vp_fst)
          (vp_comp vp_valNatSucc (vp_comp vp_valListLen (vp_comp hdU vp_snd))))
        (vp_valIsNatVec (vp_comp hwLenU vp_snd) vp_fst))
      (vp_pair (vp_const valTrue) (vp_pair (vp_comp hkU vp_snd) (vp_pair (vp_comp hxs vp_snd) vp_fst)))
      (vp_const .nil))
  exact vp_ite hmode hmc hmn

private theorem shamirBranch_match_eq (mode kU xs mL kL xsL resL mR kR xsR resR ctx op opRest : Val)
    (hdrop : valDropBy kU (valFst (valSnd ctx)) = .cons op opRest) :
    shamirBranch (.cons (.cons mode (.cons kU xs))
      (.cons (.cons mL (.cons kL (.cons xsL resL)))
        (.cons (.cons mR (.cons kR (.cons xsR resR))) ctx))) =
    (let aFull := Val.cons (.cons mode (.cons kU xs))
      (.cons (.cons mL (.cons kL (.cons xsL resL)))
        (.cons (.cons mR (.cons kR (.cons xsR resR))) ctx))
    match shamirBranchCheck (.cons op aFull) with
    | .nil => (.nil : Val)
    | .cons _ _ => shamirBranchBody (.cons op aFull)) := by
  dsimp only [shamirBranch, shamirBranchCheck, shamirBranchBody, valFst_cons, valSnd_cons]
  rw [hdrop]

private theorem vp_shamirBranch : ValPolyComp shamirBranch := by
  have hops := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))
  have hkU := vp_fstOf (vp_sndOf vp_fst)
  have hvl := vp_fstOf vp_snd
  have hvr := vp_fstOf (vp_sndOf vp_snd)
  have hp := vp_pair (vp_fstOf vp_fst) vp_snd
  have hInner := vp_let (vp_map2 vp_valDropBy hkU hops)
    (vp_ite (vp_comp vp_shamirBranchCheck hp) (vp_comp vp_shamirBranchBody hp) (vp_const .nil))
  have hTop :=
    vp_ite vp_fst
      (vp_ite (vp_sndOf vp_fst)
        (vp_ite hvl
          (vp_ite (vp_sndOf hvl)
            (vp_ite (vp_sndOf (vp_sndOf hvl))
              (vp_ite hvr
                (vp_ite (vp_sndOf hvr)
                  (vp_ite (vp_sndOf (vp_sndOf hvr))
                    (vp_ite (vp_map2 vp_valDropBy hkU hops) hInner (vp_const .nil))
                    (vp_const .nil))
                  (vp_const .nil))
                (vp_const .nil))
              (vp_const .nil))
            (vp_const .nil))
          (vp_const .nil))
        (vp_const .nil))
      (vp_const .nil)
  refine valPolyComp_congr (fun a => ?_) hTop
  cases a with
  | nil => dsimp only [shamirBranch, valFst, valSnd]
  | cons tag r1 =>
      cases tag with
      | nil => dsimp only [shamirBranch, valFst, valSnd]
      | cons mode t1 =>
          cases t1 with
          | nil => dsimp only [shamirBranch, valFst, valSnd]
          | cons kU xs =>
              cases r1 with
              | nil => dsimp only [shamirBranch, valFst, valSnd]
              | cons vl r2 =>
                  cases vl with
                  | nil => dsimp only [shamirBranch, valFst, valSnd]
                  | cons mL vl1 =>
                      cases vl1 with
                      | nil => dsimp only [shamirBranch, valFst, valSnd]
                      | cons kL vl2 =>
                          cases vl2 with
                          | nil => dsimp only [shamirBranch, valFst, valSnd]
                          | cons xsL resL =>
                              cases r2 with
                              | nil => dsimp only [shamirBranch, valFst, valSnd]
                              | cons vr ctx =>
                                  cases vr with
                                  | nil => dsimp only [shamirBranch, valFst, valSnd]
                                  | cons mR vr1 =>
                                      cases vr1 with
                                      | nil => dsimp only [shamirBranch, valFst, valSnd]
                                      | cons kR vr2 =>
                                          cases vr2 with
                                          | nil => dsimp only [shamirBranch, valFst, valSnd]
                                          | cons xsR resR =>
                                              dsimp only [valFst_cons, valSnd_cons]
                                              cases hdrop : valDropBy kU (valFst (valSnd ctx)) with
                                              | nil => dsimp only [shamirBranch, valFst_cons, valSnd_cons]; rw [hdrop]
                                              | cons op opRest =>
                                                  dsimp only [valFst_cons, valSnd_cons]
                                                  rw [shamirBranch_match_eq mode kU xs mL kL xsL resL mR kR xsR resR
                                                    ctx op opRest hdrop]
                                                  dsimp only
                                                  cases shamirBranchCheck (.cons op (.cons (.cons mode (.cons kU xs))
                                                    (.cons (.cons mL (.cons kL (.cons xsL resL)))
                                                      (.cons (.cons mR (.cons kR (.cons xsR resR))) ctx)))) <;> rfl

private theorem shamirTree_nodeBound_of_hnode (cv : Val) (B : Nat)
    (hnode : ∀ s : Val, encSize (valTreeRec (fun _ => .nil) shamirLeaf shamirBranch s cv) ≤ B)
    (sub : Val) :
    valTreeBound (fun _ => .nil) shamirLeaf shamirBranch sub cv B := by
  match sub with
  | .nil => exact hnode .nil
  | .cons .nil p => exact hnode (.cons .nil p)
  | .cons (.cons hd l) r =>
      exact ⟨hnode (.cons (.cons hd l) r),
        shamirTree_nodeBound_of_hnode cv B hnode l,
        shamirTree_nodeBound_of_hnode cv B hnode r⟩

private theorem shamirTree_node_bound (tv cv : Val) :
    valTreeBound (fun _ => .nil) shamirLeaf shamirBranch tv cv (64 * encSize (.cons tv cv) ^ 2) := by
  set S := encSize (.cons tv cv)
  have hS : 1 ≤ S := encSize_pos _
  have hS12 : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right S hS
  have h12 : 1 ≤ S ^ 2 := le_trans hS hS12
  have hops_sz : encSize (valFst (valSnd cv)) ≤ S := by
    have h1 : encSize (valFst (valSnd cv)) ≤ encSize (valSnd cv) := by
      cases valSnd cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    have h2 : encSize (valSnd cv) ≤ encSize cv := by
      cases cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    dsimp only [S, encSize]; omega
  have hd_sz : encSize (valFst (valSnd (valSnd cv))) ≤ S := by
    have h1 : encSize (valFst (valSnd (valSnd cv))) ≤ encSize (valSnd (valSnd cv)) := by
      cases valSnd (valSnd cv) with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    have h2 : encSize (valSnd (valSnd cv)) ≤ encSize (valSnd cv) := by
      cases valSnd cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h3 : encSize (valSnd cv) ≤ encSize cv := by
      cases cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    dsimp only [S, encSize]; omega
  have hw_sz : encSize (valFst (valSnd (valSnd (valSnd cv)))) ≤ S := by
    have h1 : encSize (valFst (valSnd (valSnd (valSnd cv)))) ≤ encSize (valSnd (valSnd (valSnd cv))) := by
      cases valSnd (valSnd (valSnd cv)) with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
    have h2 : encSize (valSnd (valSnd (valSnd cv))) ≤ encSize (valSnd (valSnd cv)) := by
      cases valSnd (valSnd cv) with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h3 : encSize (valSnd (valSnd cv)) ≤ encSize (valSnd cv) := by
      cases valSnd cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h4 : encSize (valSnd cv) ≤ encSize cv := by
      cases cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    dsimp only [S, encSize]; omega
  have hqs_sz : encSize (valFst (valSnd (valSnd (valSnd (valSnd cv))))) ≤ S := by
    have h1 : encSize (valFst (valSnd (valSnd (valSnd (valSnd cv))))) ≤
        encSize (valSnd (valSnd (valSnd (valSnd cv)))) := by
      cases valSnd (valSnd (valSnd (valSnd cv))) with
      | nil => exact Nat.le_refl _
      | cons _ _ => simp [valFst, encSize]; omega
    have h2 : encSize (valSnd (valSnd (valSnd (valSnd cv)))) ≤ encSize (valSnd (valSnd (valSnd cv))) := by
      cases valSnd (valSnd (valSnd cv)) with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h3 : encSize (valSnd (valSnd (valSnd cv))) ≤ encSize (valSnd (valSnd cv)) := by
      cases valSnd (valSnd cv) with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h4 : encSize (valSnd (valSnd cv)) ≤ encSize (valSnd cv) := by
      cases valSnd cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    have h5 : encSize (valSnd cv) ≤ encSize cv := by
      cases cv with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
    dsimp only [S, encSize]; omega
  have hops_len : valSpineLen (valFst (valSnd cv)) ≤ S := le_trans (valSpineLen_le_encSize _) hops_sz
  have hd_len : valSpineLen (valFst (valSnd (valSnd cv))) ≤ S := le_trans (valSpineLen_le_encSize _) hd_sz
  have hw_len : valSpineLen (valFst (valSnd (valSnd (valSnd cv)))) ≤ S := le_trans (valSpineLen_le_encSize _) hw_sz
  have hqs_len : valSpineLen (valFst (valSnd (valSnd (valSnd (valSnd cv))))) ≤ S :=
    le_trans (valSpineLen_le_encSize _) hqs_sz
  have hcanon_sz : ∀ wLenU res : Val, valSpineLen wLenU ≤ S →
      valIsCanonNat wLenU res = valTrue → encSize res ≤ 4 * S + 1 := by
    intro wLenU res hw hok
    have hw_eq : ∃ k, k < 2 ^ valSpineLen wLenU ∧ res = natToVal k := by
      have hsub : valIsCanonNat wLenU res = valTrue := hok
      dsimp only [valIsCanonNat] at hsub
      obtain ⟨bw, hbw⟩ := valIsWordVal_eq_bool res
      rw [hbw] at hsub
      cases bw with
      | false => cases hsub
      | true =>
          obtain ⟨w, rfl⟩ := (valIsWordVal_iff res).mp hbw
          rw [valWordToNat_word, natToVal, valWordEq_word] at hsub
          have hdrop : valNot (valDropBy wLenU (wordToVal w)) =
              boolToVal (decide (w.length ≤ valSpineLen wLenU)) := by
            rw [valDropBy_word]
            cases hrem : w.drop (valSpineLen wLenU) with
            | nil =>
                have hle : w.length ≤ valSpineLen wLenU := List.drop_eq_nil_iff.mp hrem
                simp [wordToVal, valNot, valTrue, hle]
            | cons _ _ =>
                have hgt : ¬ w.length ≤ valSpineLen wLenU := fun hle => by
                  rw [List.drop_eq_nil_of_le hle] at hrem; cases hrem
                simp [wordToVal, valNot, boolToVal, hgt]
          rw [hdrop, valAnd_bool, valAnd_bool] at hsub
          simp only [boolToVal_eq_valTrue, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hsub
          refine ⟨SanthanamMA1LowerBound.wordToNat w, Nat.lt_of_lt_of_le
            (SanthanamMA1LowerBound.wordToNat_lt w) (Nat.pow_le_pow_right (by decide) hsub.2), ?_⟩
          rw [natToVal, ← hsub.1]
    obtain ⟨k, hk, rfl⟩ := hw_eq
    exact le_trans (encSize_natToVal_lt_pow k (valSpineLen wLenU) hk) (by omega)
  have hvec_sz : ∀ wLenU v : Val, valSpineLen wLenU ≤ S →
      valIsNatVec wLenU v = valTrue → encSize v ≤ (4 * S + 2) * valSpineLen v + 1 := by
    intro wLenU v hw hok
    have hgen : ∀ u : Val,
        valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (valIsCanonNat (valSnd (valSnd a)) (valFst a))))
          u valTrue wLenU = valTrue →
        encSize u ≤ (4 * S + 2) * valSpineLen u + 1 := by
      have hg2 : ∀ (u : Val) (acc : Bool),
          valFoldAux (fun a => valAnd (.cons (valFst (valSnd a)) (valIsCanonNat (valSnd (valSnd a)) (valFst a))))
            u (boolToVal acc) wLenU = valTrue →
          acc = true ∧ encSize u ≤ (4 * S + 2) * valSpineLen u + 1 := by
        intro u; induction u with
        | nil =>
            intro acc h; cases acc <;> simp [valFoldAux, boolToVal, valTrue, encSize, valSpineLen] at h ⊢
        | cons h t _ iht =>
            intro acc hacc
            obtain ⟨bh, hbh⟩ := valIsCanonNat_eq_bool wLenU h
            change valFoldAux _ t (valAnd (.cons (boolToVal acc) (valIsCanonNat wLenU h))) wLenU =
              valTrue at hacc
            rw [hbh, valAnd_bool] at hacc
            obtain ⟨hand, ht⟩ := iht (acc && bh) hacc
            simp only [Bool.and_eq_true] at hand
            have hhc := hcanon_sz wLenU h hw (hbh.trans (congrArg boolToVal hand.2))
            simp only [encSize, valSpineLen]
            exact ⟨hand.1, by nlinarith⟩
      exact fun u hu => (hg2 u true hu).2
    exact hgen v hok
  have hne : ∀ a b : Val, Val.cons a b ≠ .nil := fun _ _ h => by cases h
  have hnot_b : ∀ v0, ∃ b, valNot v0 = boolToVal b := fun v0 => by
    cases v0 with | nil => exact ⟨true, rfl⟩ | cons _ _ => exact ⟨false, rfl⟩
  have hbase : 1 ≤ 64 * S ^ 2 := by omega
  have hnode : ∀ sub : Val,
      encSize (valTreeRec (fun _ => .nil) shamirLeaf shamirBranch sub cv) ≤ 64 * S ^ 2 := by
    intro sub
    cases sub with
    | nil => exact hbase
    | cons hd r =>
        cases hd with
        | nil =>
            dsimp only [valTreeRec, shamirLeaf, valFst_cons, valSnd_cons]
            cases r with
            | nil => exact hbase
            | cons mode p1 =>
                cases p1 with
                | nil => exact hbase
                | cons kU xs =>
                    dsimp only
                    cases hhead : valAnd (.cons (valIsWordBit mode) (valAnd (.cons (valIsUnaryVal kU)
                        (valAnd (.cons (valNot (valDropBy kU (valFst (valSnd cv))))
                          (valAnd (.cons (valNot (valDropBy (valFst (valSnd cv)) kU))
                            (valAnd (.cons (valNatEq (.cons (valListLen xs)
                                (valListLen (valFst (valSnd (valSnd (valSnd (valSnd cv))))))))
                              (valIsNatVec (valFst (valSnd (valSnd (valSnd cv)))) xs)))))))))) with
                    | nil => exact hbase
                    | cons _ _ =>
                        have h5_b : ∃ b, valNatEq (.cons (valListLen xs)
                            (valListLen (valFst (valSnd (valSnd (valSnd (valSnd cv))))))) = boolToVal b := by
                          rw [valListLen_eq, valListLen_eq, valNatEq_nat]; exact ⟨_, rfl⟩
                        have s1 := valAnd_split_ne (by rw [hhead]; exact hne _ _)
                        have s2 := valAnd_split_ne s1.2
                        have s3 := valAnd_split_ne s2.2
                        have s4 := valAnd_split_ne s3.2
                        have s5 := valAnd_split_ne s4.2
                        have h1 := bool_eq_valTrue_of_ne_nil (valIsWordBit_eq_bool mode) s1.1
                        have h2 := bool_eq_valTrue_of_ne_nil (valIsUnaryVal_eq_bool kU) s2.1
                        have h4 := bool_eq_valTrue_of_ne_nil (hnot_b _) s4.1
                        have h5 := bool_eq_valTrue_of_ne_nil h5_b s5.1
                        have h6 := bool_eq_valTrue_of_ne_nil
                          (valIsNatVec_eq_bool (valFst (valSnd (valSnd (valSnd cv)))) xs) s5.2
                        have hmode_sz : encSize mode ≤ 3 := by
                          obtain ⟨bm, rfl⟩ := (valIsWordBit_iff mode).mp h1
                          cases bm <;> simp [boolToVal, valTrue, encSize]
                        have hk_le : valSpineLen kU ≤ valSpineLen (valFst (valSnd cv)) := by
                          have hdrop : valDropBy (valFst (valSnd cv)) kU = .nil := by
                            cases hd1 : valDropBy (valFst (valSnd cv)) kU with
                            | nil => rfl
                            | cons _ _ => rw [hd1] at h4; cases h4
                          exact (valDropBy_eq_nil_iff _ _).mp hdrop
                        have hk_sz : encSize kU ≤ 2 * S + 1 := by
                          rw [(valIsUnaryVal_iff kU).mp h2]
                          exact le_trans (encSize_unaryVal_le _) (by omega)
                        have hxs_len : valSpineLen xs ≤ S := by
                          rw [valListLen_eq, valListLen_eq, valNatEq_nat, boolToVal_eq_valTrue,
                            decide_eq_true_eq] at h5
                          omega
                        have hxs_sz : encSize xs ≤ (4 * S + 2) * S + 1 :=
                          le_trans (hvec_sz _ xs hw_len h6) (by nlinarith)
                        dsimp only
                        cases hm : mode with
                        | nil =>
                            cases hc : valIsCanonNat (valFst (valSnd (valSnd (valSnd cv))))
                                (valArithEval (valFst cv) xs
                                  (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd cv))))))) with
                            | nil => simp [encSize]; nlinarith
                            | cons _ _ =>
                                have hc_t : valIsCanonNat (valFst (valSnd (valSnd (valSnd cv))))
                                    (valArithEval (valFst cv) xs
                                      (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd cv))))))) = valTrue :=
                                  bool_eq_valTrue_of_ne_nil (valIsCanonNat_eq_bool _ _)
                                    (by rw [hc]; exact hne _ _)
                                have hres_sz := hcanon_sz _ _ hw_len hc_t
                                simp only [encSize]
                                have hnil_sz : encSize (Val.nil) = 1 := rfl
                                nlinarith
                        | cons _ _ =>
                            set res := valArithPoly (valFst cv) xs
                              (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd cv))))))
                              (valFst (valSnd (valSnd (valSnd (valSnd (valSnd cv))))))
                            cases hok_r : valAnd (.cons (valNatLe (.cons (valListLen res)
                                  (valNatSucc (valListLen (valFst (valSnd (valSnd cv)))))))
                                (valIsNatVec (valFst (valSnd (valSnd (valSnd cv)))) res)) with
                            | nil => simp [encSize]; nlinarith
                            | cons _ _ =>
                                have sr := valAnd_split_ne (by rw [hok_r]; exact hne _ _)
                                have hle_b : ∃ b, valNatLe (.cons (valListLen res)
                                    (valNatSucc (valListLen (valFst (valSnd (valSnd cv)))))) = boolToVal b := by
                                  rw [valListLen_eq, valListLen_eq, valNatSucc_nat, valNatLe_nat]; exact ⟨_, rfl⟩
                                have hr1 := bool_eq_valTrue_of_ne_nil hle_b sr.1
                                have hr_le : valSpineLen res ≤ S + 1 := by
                                  rw [valListLen_eq, valListLen_eq, valNatSucc_nat, valNatLe_nat,
                                    boolToVal_eq_valTrue, decide_eq_true_eq] at hr1
                                  omega
                                have hr_v := bool_eq_valTrue_of_ne_nil
                                  (valIsNatVec_eq_bool (valFst (valSnd (valSnd (valSnd cv)))) res) sr.2
                                have hres_sz : encSize res ≤ (4 * S + 2) * (S + 1) + 1 :=
                                  le_trans (hvec_sz _ res hw_len hr_v) (by nlinarith)
                                have hvt : encSize valTrue = 3 := rfl
                                simp only [encSize, hvt]
                                nlinarith
        | cons tag l =>
            dsimp only [valTreeRec, shamirBranch, valFst_cons, valSnd_cons]
            cases htl : valTreeRec (fun _ => .nil) shamirLeaf shamirBranch l cv with
            | nil => simp [encSize]; nlinarith
            | cons modeL pL =>
                cases pL with
                | nil => simp [encSize]; nlinarith
                | cons kL pL2 =>
                    cases pL2 with
                    | nil => simp [encSize]; nlinarith
                    | cons xsL resL =>
                        cases htr : valTreeRec (fun _ => .nil) shamirLeaf shamirBranch r cv with
                        | nil => simp [encSize]; nlinarith
                        | cons modeR pR =>
                            cases pR with
                            | nil => simp [encSize]; nlinarith
                            | cons kR pR2 =>
                                cases pR2 with
                                | nil => simp [encSize]; nlinarith
                                | cons xsR resR =>
                                    cases tag with
                                    | nil => simp [encSize]; nlinarith
                                    | cons mode t1 =>
                                        cases t1 with
                                        | nil => simp [encSize]; nlinarith
                                        | cons kU xs =>
                                            dsimp only
                                            cases hdrop : valDropBy kU (valFst (valSnd cv)) with
                                            | nil => exact hbase
                                            | cons op _ =>
                                                dsimp only
                                                set okHead := valAnd (.cons (valIsWordBit mode)
                                                  (valAnd (.cons (valIsUnaryVal kU)
                                                    (valAnd (.cons (valNatEq (.cons (valListLen xs)
                                                        (valListLen (valFst (valSnd (valSnd (valSnd (valSnd cv))))))))
                                                      (valIsNatVec (valFst (valSnd (valSnd (valSnd cv)))) xs))))))
                                                set okKidsK := valAnd (.cons (valIsUnaryVal kL)
                                                  (valAnd (.cons (valNatEq (.cons (valListLen kL)
                                                      (valNatSucc (valListLen kU))))
                                                    (valAnd (.cons (valIsUnaryVal kR)
                                                      (valNatEq (.cons (valListLen kR)
                                                        (valNatSucc (valListLen kU)))))))))
                                                set okKidsX := valAnd (.cons (valNatListEq xsL
                                                    (valListUpdN xs (valOpVar op) .nil))
                                                  (valNatListEq xsR (valListUpdN xs (valOpVar op) (natToVal 1))))
                                                set chMode : Val := match mode with
                                                  | .nil => .nil
                                                  | .cons _ _ =>
                                                      match valNatEq (.cons (valOpVar op)
                                                        (valFst (valSnd (valSnd (valSnd (valSnd (valSnd cv))))))) with
                                                      | .nil => valTrue
                                                      | .cons _ _ => .nil
                                                set okModes := valAnd (.cons (valWordEq (.cons modeL chMode))
                                                  (valWordEq (.cons modeR chMode)))
                                                cases hok_all : valAnd (.cons okHead (valAnd (.cons okKidsK
                                                    (valAnd (.cons okKidsX okModes))))) with
                                                | nil => simp [encSize]; nlinarith
                                                | cons _ _ =>
                                                    have sa := valAnd_split_ne (by rw [hok_all]; exact hne _ _)
                                                    have hokH_b : ∃ b, okHead = boolToVal b := by
                                                      obtain ⟨b1, h1⟩ := valIsWordBit_eq_bool mode
                                                      obtain ⟨b2, h2⟩ := valIsUnaryVal_eq_bool kU
                                                      have h3 : valNatEq (.cons (valListLen xs)
                                                          (valListLen
                                                            (valFst (valSnd (valSnd (valSnd (valSnd cv))))))) =
                                                          boolToVal (decide (valSpineLen xs =
                                                            valSpineLen
                                                              (valFst (valSnd (valSnd (valSnd (valSnd cv))))))) := by
                                                        rw [valListLen_eq, valListLen_eq, valNatEq_nat]
                                                      obtain ⟨b4, h4⟩ := valIsNatVec_eq_bool _ xs
                                                      dsimp only [okHead]
                                                      rw [h1, h2, h3, h4, valAnd_bool, valAnd_bool, valAnd_bool]
                                                      exact ⟨_, rfl⟩
                                                    have hokH_t := bool_eq_valTrue_of_ne_nil hokH_b sa.1
                                                    dsimp only [okHead] at hokH_t
                                                    have sh1 := valAnd_split_ne (by rw [hokH_t]; exact hne _ _)
                                                    have sh2 := valAnd_split_ne sh1.2
                                                    have sh3 := valAnd_split_ne sh2.2
                                                    have hwb := bool_eq_valTrue_of_ne_nil
                                                      (valIsWordBit_eq_bool mode) sh1.1
                                                    have hu := bool_eq_valTrue_of_ne_nil
                                                      (valIsUnaryVal_eq_bool kU) sh2.1
                                                    have hn_b : ∃ b, valNatEq (.cons (valListLen xs)
                                                        (valListLen
                                                          (valFst (valSnd (valSnd (valSnd (valSnd cv))))))) =
                                                        boolToVal b := by
                                                      rw [valListLen_eq, valListLen_eq, valNatEq_nat]; exact ⟨_, rfl⟩
                                                    have hneX := bool_eq_valTrue_of_ne_nil hn_b sh3.1
                                                    have hvecX := bool_eq_valTrue_of_ne_nil
                                                      (valIsNatVec_eq_bool (valFst (valSnd (valSnd (valSnd cv)))) xs)
                                                      sh3.2
                                                    have hmode_sz : encSize mode ≤ 3 := by
                                                      obtain ⟨bm, rfl⟩ := (valIsWordBit_iff mode).mp hwb
                                                      cases bm <;> simp [boolToVal, valTrue, encSize]
                                                    have hk_lt : valSpineLen kU < valSpineLen (valFst (valSnd cv)) := by
                                                      by_contra hge
                                                      have hle : valSpineLen (valFst (valSnd cv)) ≤ valSpineLen kU := by
                                                        omega
                                                      rw [(valDropBy_eq_nil_iff _ _).mpr hle] at hdrop
                                                      cases hdrop
                                                    have hk_sz : encSize kU ≤ 2 * S + 1 := by
                                                      rw [(valIsUnaryVal_iff kU).mp hu]
                                                      exact le_trans (encSize_unaryVal_le _) (by omega)
                                                    have hxs_len : valSpineLen xs ≤ S := by
                                                      rw [valListLen_eq, valListLen_eq, valNatEq_nat,
                                                        boolToVal_eq_valTrue, decide_eq_true_eq] at hneX
                                                      omega
                                                    have hxs_sz : encSize xs ≤ (4 * S + 2) * S + 1 :=
                                                      le_trans (hvec_sz _ xs hw_len hvecX) (by nlinarith)
                                                    cases hm : mode with
                                                    | nil =>
                                                        cases hc : valIsCanonNat (valFst (valSnd (valSnd (valSnd cv))))
                                                            (valEvalOpStep (valFst cv) op xs resL resR) with
                                                        | nil => simp [encSize]; nlinarith
                                                        | cons _ _ =>
                                                            have hc_t := bool_eq_valTrue_of_ne_nil
                                                              (valIsCanonNat_eq_bool _ _) (by rw [hc]; exact hne _ _)
                                                            have hres_sz := hcanon_sz _ _ hw_len hc_t
                                                            simp only [encSize]
                                                            have hnil_sz : encSize (Val.nil) = 1 := rfl
                                                            nlinarith
                                                    | cons _ _ =>
                                                        set res := valEvalPolyStep (valFst cv) op xs
                                                          (valFst (valSnd (valSnd (valSnd (valSnd (valSnd cv))))))
                                                          resL resR
                                                        cases hok_r : valAnd (.cons (valNatLe (.cons (valListLen res)
                                                              (valNatSucc (valListLen
                                                                (valFst (valSnd (valSnd cv)))))))
                                                            (valIsNatVec
                                                              (valFst (valSnd (valSnd (valSnd cv)))) res)) with
                                                        | nil => simp [encSize]; nlinarith
                                                        | cons _ _ =>
                                                            have sr := valAnd_split_ne (by rw [hok_r]; exact hne _ _)
                                                            have hle_b : ∃ b, valNatLe (.cons (valListLen res)
                                                                (valNatSucc (valListLen
                                                                  (valFst (valSnd (valSnd cv)))))) = boolToVal b := by
                                                              rw [valListLen_eq, valListLen_eq, valNatSucc_nat,
                                                                valNatLe_nat]
                                                              exact ⟨_, rfl⟩
                                                            have hr1 := bool_eq_valTrue_of_ne_nil hle_b sr.1
                                                            have hr_le : valSpineLen res ≤ S + 1 := by
                                                              rw [valListLen_eq, valListLen_eq, valNatSucc_nat,
                                                                valNatLe_nat, boolToVal_eq_valTrue,
                                                                decide_eq_true_eq] at hr1
                                                              omega
                                                            have hr_v := bool_eq_valTrue_of_ne_nil
                                                              (valIsNatVec_eq_bool
                                                                (valFst (valSnd (valSnd (valSnd cv)))) res)
                                                              sr.2
                                                            have hres_sz : encSize res ≤ (4 * S + 2) * (S + 1) + 1 :=
                                                              le_trans (hvec_sz _ res hw_len hr_v) (by nlinarith)
                                                            have hvt : encSize valTrue = 3 := rfl
                                                            simp only [encSize, hvt]
                                                            nlinarith
  exact shamirTree_nodeBound_of_hnode cv (64 * S ^ 2) hnode tv

private theorem valEvalPolyStep_eq_var (e : Nat) {n : Nat}
    (op : SanthanamMA1LowerBound.ShamirOp) (ops : List SanthanamMA1LowerBound.ShamirOp)
    (f : FiniteSearch.Formula n) (xs : List Nat) (_hxs : xs.length = n) (v : Nat)
    (hv : op.var = v) :
    let m := natToVal (SanthanamMA1LowerBound.serretPoly e)
    let r0 := natToVal (SanthanamMA1LowerBound.evalOps e ops f
      (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0))
    let r1 := natToVal (SanthanamMA1LowerBound.evalOps e ops f
      (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1))
    valEvalPolyStep m (shamirOpToVal op) (listToVal natToVal xs) (natToVal v) r0 r1 =
      listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e (op :: ops) f
        (SanthanamMA1LowerBound.listToFinFun xs) v) := by
  have hpos := SanthanamMA1LowerBound.serretPoly_pos e
  have h1lt := SanthanamMA1LowerBound.one_lt_serretPow e
  set c0 := SanthanamMA1LowerBound.evalOps e ops f
    (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0)
  set c1 := SanthanamMA1LowerBound.evalOps e ops f
    (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1)
  have hc0 : c0 < 2 ^ SanthanamMA1LowerBound.serretDeg e := SanthanamMA1LowerBound.evalOps_lt e ops f _
  have hc1 : c1 < 2 ^ SanthanamMA1LowerBound.serretDeg e := SanthanamMA1LowerBound.evalOps_lt e ops f _
  dsimp only [valEvalPolyStep]
  rw [valOpVar_eq, hv, valNatEq_nat, decide_eq_true rfl]
  cases op with
  | lin j =>
      simp only [SanthanamMA1LowerBound.ShamirOp.var] at hv
      subst hv
      change Val.cons (natToVal c0) (Val.cons (valF2Mod (.cons (valNatXor (.cons (natToVal c0) (natToVal c1)))
        (natToVal (SanthanamMA1LowerBound.serretPoly e)))) .nil) = _
      rw [valNatXor_nat, valF2Mod_nat hpos]
      change Val.cons (natToVal c0) (Val.cons (natToVal (SanthanamMA1LowerBound.gfReduce e (c0 ^^^ c1))) .nil) = _
      rw [SanthanamMA1LowerBound.gfReduce_of_lt e _ (Nat.xor_lt_two_pow hc0 hc1)]
      dsimp only [c0, c1]
      simp [SanthanamMA1LowerBound.evalOpsGFPoly, SanthanamMA1LowerBound.ShamirOp.var, listToVal]
  | quant isEx j =>
      simp only [SanthanamMA1LowerBound.ShamirOp.var] at hv
      subst hv
      cases isEx with
      | false =>
          change Val.cons (valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e)) (natToVal c0) (natToVal c1))
            .nil = _
          rw [valGFMulM_nat]
          dsimp only [c0, c1]
          simp [SanthanamMA1LowerBound.evalOpsGFPoly, SanthanamMA1LowerBound.evalOps,
            SanthanamMA1LowerBound.ShamirOp.var, listToVal]
      | true =>
          change Val.cons (valF2Mod (.cons (valNatXor (.cons (natToVal 1)
              (valGFMulM (natToVal (SanthanamMA1LowerBound.serretPoly e))
                (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (natToVal c0)))
                  (natToVal (SanthanamMA1LowerBound.serretPoly e))))
                (valF2Mod (.cons (valNatXor (.cons (natToVal 1) (natToVal c1)))
                  (natToVal (SanthanamMA1LowerBound.serretPoly e)))))))
              (natToVal (SanthanamMA1LowerBound.serretPoly e)))) .nil = _
          rw [valNatXor_nat, valNatXor_nat, valF2Mod_nat hpos, valF2Mod_nat hpos]
          simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
            SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
          rw [SanthanamMA1LowerBound.gfReduce_of_lt e _ (Nat.xor_lt_two_pow h1lt hc0),
            SanthanamMA1LowerBound.gfReduce_of_lt e _ (Nat.xor_lt_two_pow h1lt hc1),
            valGFMulM_nat, valNatXor_nat, valF2Mod_nat hpos]
          simp only [show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
            SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl]
          rw [SanthanamMA1LowerBound.gfReduce_of_lt e _
            (Nat.xor_lt_two_pow h1lt (SanthanamMA1LowerBound.gfMul_lt e _ _))]
          dsimp only [c0, c1]
          simp [SanthanamMA1LowerBound.evalOpsGFPoly, SanthanamMA1LowerBound.evalOps,
            SanthanamMA1LowerBound.ShamirOp.var, listToVal]

private theorem gfPolyXor_mem_lt_aux (e : Nat) (u v : List Nat)
    (hu : ∀ c ∈ u, c < 2 ^ SanthanamMA1LowerBound.serretDeg e)
    (hv : ∀ c ∈ v, c < 2 ^ SanthanamMA1LowerBound.serretDeg e) :
    ∀ c ∈ SanthanamMA1LowerBound.gfPolyXor u v, c < 2 ^ SanthanamMA1LowerBound.serretDeg e := by
  induction u generalizing v with
  | nil =>
      intro c hc
      cases v <;> simp only [SanthanamMA1LowerBound.gfPolyXor] at hc
      · cases hc
      · exact hv c hc
  | cons x xs ih =>
      intro c hc
      cases v with
      | nil => exact hu c hc
      | cons y ys =>
          simp only [SanthanamMA1LowerBound.gfPolyXor, List.mem_cons] at hc
          rcases hc with rfl | htl
          · exact Nat.xor_lt_two_pow (hu x (List.mem_cons_self ..)) (hv y (List.mem_cons_self ..))
          · exact ih ys (fun a ha => hu a (List.mem_cons_of_mem _ ha))
              (fun a ha => hv a (List.mem_cons_of_mem _ ha)) c htl

private theorem valEvalPolyStep_eq_ne (e : Nat) {n : Nat}
    (op : SanthanamMA1LowerBound.ShamirOp) (ops : List SanthanamMA1LowerBound.ShamirOp)
    (f : FiniteSearch.Formula n) (xs : List Nat) (hxs : xs.length = n) (v : Nat)
    (hne : op.var ≠ v) :
    let m := natToVal (SanthanamMA1LowerBound.serretPoly e)
    let p0 := SanthanamMA1LowerBound.evalOpsGFPoly e ops f
      (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0) v
    let p1 := SanthanamMA1LowerBound.evalOpsGFPoly e ops f
      (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1) v
    valEvalPolyStep m (shamirOpToVal op) (listToVal natToVal xs) (natToVal v)
        (listToVal natToVal p0) (listToVal natToVal p1) =
      listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e (op :: ops) f
        (SanthanamMA1LowerBound.listToFinFun xs) v) := by
  have hpos := SanthanamMA1LowerBound.serretPoly_pos e
  have h1lt := SanthanamMA1LowerBound.one_lt_serretPow e
  set p0 := SanthanamMA1LowerBound.evalOpsGFPoly e ops f
    (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0) v
  set p1 := SanthanamMA1LowerBound.evalOpsGFPoly e ops f
    (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1) v
  have hp0 : ∀ c ∈ p0, c < 2 ^ SanthanamMA1LowerBound.serretDeg e :=
    SanthanamMA1LowerBound.evalOpsGFPoly_mem_lt e ops f _ v
  have hp1 : ∀ c ∈ p1, c < 2 ^ SanthanamMA1LowerBound.serretDeg e :=
    SanthanamMA1LowerBound.evalOpsGFPoly_mem_lt e ops f _ v
  have hmm1 : valF2Mod (.cons (natToVal 1) (natToVal (SanthanamMA1LowerBound.serretPoly e))) = natToVal 1 := by
    rw [valF2Mod_nat hpos]
    exact congrArg natToVal (SanthanamMA1LowerBound.gfReduce_of_lt e 1 h1lt)
  have h1m : ∀ c ∈ ([1] : List Nat), c < 2 ^ SanthanamMA1LowerBound.serretDeg e := fun c hc => by
    rcases List.mem_singleton.mp hc with rfl; exact h1lt
  dsimp only [valEvalPolyStep]
  rw [valOpVar_eq, valNatEq_nat, decide_eq_false hne]
  cases op with
  | lin j =>
      simp only [SanthanamMA1LowerBound.ShamirOp.var] at hne ⊢
      have hfin : SanthanamMA1LowerBound.gfReduce e (xs.getD j 0) =
          SanthanamMA1LowerBound.finGet e (@SanthanamMA1LowerBound.listToFinFun n xs) j := by
        dsimp only [SanthanamMA1LowerBound.finGet, SanthanamMA1LowerBound.listToFinFun]
        by_cases hj : j < n
        · simp [hj]
        · have hge : xs.length ≤ j := by omega
          simp [hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          exact SanthanamMA1LowerBound.gfReduce_of_lt e 0 (Nat.pow_pos (by decide))
      set xj := SanthanamMA1LowerBound.finGet e (SanthanamMA1LowerBound.listToFinFun xs) j
      have hxj_lt : xj < 2 ^ SanthanamMA1LowerBound.serretDeg e := SanthanamMA1LowerBound.finGet_lt e _ j
      change valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
          (valGFPolyScale (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (valF2Mod (.cons (valNatXor (.cons (natToVal 1)
              (valF2Mod (.cons (valListGetDN (listToVal natToVal xs) (natToVal j) .nil)
                (natToVal (SanthanamMA1LowerBound.serretPoly e))))))
              (natToVal (SanthanamMA1LowerBound.serretPoly e)))) (listToVal natToVal p0))
          (valGFPolyScale (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (valF2Mod (.cons (valListGetDN (listToVal natToVal xs) (natToVal j) .nil)
              (natToVal (SanthanamMA1LowerBound.serretPoly e)))) (listToVal natToVal p1)) = _
      rw [← natToVal_zero, valListGetDN_list, valF2Mod_nat hpos,
        show SanthanamMA1LowerBound.f2Mod (xs.getD j 0) (SanthanamMA1LowerBound.serretPoly e) =
          SanthanamMA1LowerBound.gfReduce e (xs.getD j 0) from rfl,
        hfin, valNatXor_nat, valF2Mod_nat hpos,
        show ∀ u, SanthanamMA1LowerBound.f2Mod u (SanthanamMA1LowerBound.serretPoly e) =
          SanthanamMA1LowerBound.gfReduce e u from fun _ => rfl,
        SanthanamMA1LowerBound.gfReduce_of_lt e (1 ^^^ xj) (Nat.xor_lt_two_pow h1lt hxj_lt),
        valGFPolyScale_nat, valGFPolyScale_nat,
        valGFPolyXor_nat e _ _
          (fun c hc => by
            simp only [SanthanamMA1LowerBound.gfPolyScale, List.mem_map] at hc
            obtain ⟨t, _, rfl⟩ := hc; exact SanthanamMA1LowerBound.gfMul_lt e _ _)
          (fun c hc => by
            simp only [SanthanamMA1LowerBound.gfPolyScale, List.mem_map] at hc
            obtain ⟨t, _, rfl⟩ := hc; exact SanthanamMA1LowerBound.gfMul_lt e _ _)]
      simp [SanthanamMA1LowerBound.evalOpsGFPoly, SanthanamMA1LowerBound.ShamirOp.var, hne, xj, p0, p1]
  | quant isEx j =>
      simp only [SanthanamMA1LowerBound.ShamirOp.var] at hne ⊢
      cases isEx with
      | false =>
          change valGFPolyMul (natToVal (SanthanamMA1LowerBound.serretPoly e))
            (listToVal natToVal p0) (listToVal natToVal p1) = _
          rw [valGFPolyMul_nat e p0 p1 hp1]
          simp [SanthanamMA1LowerBound.evalOpsGFPoly, SanthanamMA1LowerBound.ShamirOp.var, hne, p0, p1]
      | true =>
          change valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
              (.cons (valF2Mod (.cons (natToVal 1) (natToVal (SanthanamMA1LowerBound.serretPoly e)))) .nil)
              (valGFPolyMul (natToVal (SanthanamMA1LowerBound.serretPoly e))
                (valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
                  (.cons (valF2Mod (.cons (natToVal 1) (natToVal (SanthanamMA1LowerBound.serretPoly e)))) .nil)
                  (listToVal natToVal p0))
                (valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e))
                  (.cons (valF2Mod (.cons (natToVal 1) (natToVal (SanthanamMA1LowerBound.serretPoly e)))) .nil)
                  (listToVal natToVal p1))) = _
          rw [hmm1]
          change valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal [1])
              (valGFPolyMul (natToVal (SanthanamMA1LowerBound.serretPoly e))
                (valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal [1])
                  (listToVal natToVal p0))
                (valGFPolyXor (natToVal (SanthanamMA1LowerBound.serretPoly e)) (listToVal natToVal [1])
                  (listToVal natToVal p1))) = _
          rw [valGFPolyXor_nat e [1] p0 h1m hp0, valGFPolyXor_nat e [1] p1 h1m hp1,
            valGFPolyMul_nat e _ _ (gfPolyXor_mem_lt_aux e [1] p1 h1m hp1),
            valGFPolyXor_nat e [1] _ h1m (SanthanamMA1LowerBound.gfPolyMul_mem_lt e _ _)]
          simp [SanthanamMA1LowerBound.evalOpsGFPoly, SanthanamMA1LowerBound.ShamirOp.var, hne, p0, p1]

private theorem valWordEq_boolToVal (a b : Bool) :
    valWordEq (.cons (boolToVal a) (boolToVal b)) = boolToVal (decide (a = b)) := by
  cases a <;> cases b <;> rfl

private theorem shamirTreeRec_spec (qs : List Bool) (f : FiniteSearch.Formula qs.length) (v : Nat)
    (tree : Val) :
    let e := SanthanamMA1LowerBound.shamirExp f
    let ops := SanthanamMA1LowerBound.shamirOps qs
    let d := max 2 f.mass
    let wLen := SanthanamMA1LowerBound.shamirWordBits f
    let cv := .cons (natToVal (SanthanamMA1LowerBound.serretPoly e))
      (.cons (listToVal shamirOpToVal ops)
        (.cons (unaryVal d) (.cons (unaryVal wLen)
          (.cons (wordToVal qs) (.cons (natToVal v) (formulaToVal f))))))
    valTreeRec (fun _ => .nil) shamirLeaf shamirBranch tree cv = .nil ∨
      ∃ (mode : Bool) (k : Nat) (xs : List Nat) (res : Val),
        k ≤ ops.length ∧ xs.length = qs.length ∧ (∀ x ∈ xs, x < 2 ^ wLen) ∧
        valTreeRec (fun _ => .nil) shamirLeaf shamirBranch tree cv =
          .cons (boolToVal mode) (.cons (unaryVal k) (.cons (listToVal natToVal xs) res)) ∧
        (if mode = false then
          res = natToVal (SanthanamMA1LowerBound.evalOps e (ops.drop k) f
            (SanthanamMA1LowerBound.listToFinFun xs))
        else
          res = listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e (ops.drop k) f
            (SanthanamMA1LowerBound.listToFinFun xs) v)) := by
  intro e ops d wLen cv
  have hne : ∀ a b : Val, Val.cons a b ≠ .nil := fun _ _ h => by cases h
  have hnot_b : ∀ v0, ∃ b, valNot v0 = boolToVal b := fun v0 => by
    cases v0 with | nil => exact ⟨true, rfl⟩ | cons _ _ => exact ⟨false, rfl⟩
  match tree with
  | .nil => exact Or.inl rfl
  | .cons .nil r =>
          dsimp only [valTreeRec, shamirLeaf, valFst_cons, valSnd_cons]
          cases r with
          | nil => exact Or.inl rfl
          | cons mode p1 =>
              cases p1 with
              | nil => exact Or.inl rfl
              | cons kU xsV =>
                  dsimp only [cv, valFst_cons, valSnd_cons]
                  cases hhead : valAnd (.cons (valIsWordBit mode) (valAnd (.cons (valIsUnaryVal kU)
                      (valAnd (.cons (valNot (valDropBy kU (listToVal shamirOpToVal ops)))
                        (valAnd (.cons (valNot (valDropBy (listToVal shamirOpToVal ops) kU))
                          (valAnd (.cons (valNatEq (.cons (valListLen xsV) (valListLen (wordToVal qs))))
                            (valIsNatVec (unaryVal wLen) xsV)))))))))) with
                  | nil => exact Or.inl rfl
                  | cons _ _ =>
                      have s1 := valAnd_split_ne (by rw [hhead]; exact hne _ _)
                      have s2 := valAnd_split_ne s1.2
                      have s3 := valAnd_split_ne s2.2
                      have s4 := valAnd_split_ne s3.2
                      have s5 := valAnd_split_ne s4.2
                      have h1 := bool_eq_valTrue_of_ne_nil (valIsWordBit_eq_bool mode) s1.1
                      have h2 := bool_eq_valTrue_of_ne_nil (valIsUnaryVal_eq_bool kU) s2.1
                      have h3 := bool_eq_valTrue_of_ne_nil (hnot_b _) s3.1
                      have h4 := bool_eq_valTrue_of_ne_nil (hnot_b _) s4.1
                      have h5 := bool_eq_valTrue_of_ne_nil
                        (by rw [valListLen_eq, valListLen_word, valNatEq_nat]; exact ⟨_, rfl⟩) s5.1
                      have h6 := bool_eq_valTrue_of_ne_nil (valIsNatVec_eq_bool (unaryVal wLen) xsV) s5.2
                      obtain ⟨bm, rfl⟩ := (valIsWordBit_iff mode).mp h1
                      have hkU_eq := (valIsUnaryVal_iff kU).mp h2
                      set k := valSpineLen kU
                      have hk_ops : k = ops.length := by
                        have hle1 : ops.length ≤ k := by
                          have hd0 : valDropBy kU (listToVal shamirOpToVal ops) = .nil := by
                            cases hd1 : valDropBy kU (listToVal shamirOpToVal ops) with
                            | nil => rfl
                            | cons _ _ => rw [hd1] at h3; cases h3
                          simpa [valSpineLen_listToVal] using (valDropBy_eq_nil_iff _ _).mp hd0
                        have hle2 : k ≤ ops.length := by
                          have hd0 : valDropBy (listToVal shamirOpToVal ops) kU = .nil := by
                            cases hd1 : valDropBy (listToVal shamirOpToVal ops) kU with
                            | nil => rfl
                            | cons _ _ => rw [hd1] at h4; cases h4
                          simpa [valSpineLen_listToVal] using (valDropBy_eq_nil_iff _ _).mp hd0
                        omega
                      obtain ⟨xs, hxs_mem, rfl⟩ := (valIsNatVec_iff wLen xsV).mp h6
                      have hxs_len : xs.length = qs.length := by
                        rw [valListLen_list, valListLen_word, valNatEq_nat] at h5
                        by_cases hlen : xs.length = qs.length
                        · exact hlen
                        · simp [hlen, boolToVal, valTrue] at h5
                      dsimp only
                      cases bm with
                      | false =>
                          dsimp only [boolToVal]
                          cases hc : valIsCanonNat (unaryVal wLen)
                              (valArithEval (natToVal (SanthanamMA1LowerBound.serretPoly e))
                                (listToVal natToVal xs) (formulaToVal f)) with
                          | nil => exact Or.inl rfl
                          | cons _ _ =>
                              refine Or.inr ⟨false, k, xs, _, by omega, hxs_len, hxs_mem,
                                by rw [hkU_eq], ?_⟩
                              have hdrop_k : ops.drop k = [] := List.drop_eq_nil_of_le (by omega)
                              rw [hdrop_k, valArithEval_formula e xs f]
                              rfl
                      | true =>
                          dsimp only [boolToVal, valTrue]
                          set res := valArithPoly (natToVal (SanthanamMA1LowerBound.serretPoly e))
                            (listToVal natToVal xs) (formulaToVal f) (natToVal v)
                          cases hok_r : valAnd (.cons (valNatLe (.cons (valListLen res)
                                (valNatSucc (valListLen (unaryVal d)))))
                              (valIsNatVec (unaryVal wLen) res)) with
                          | nil => exact Or.inl rfl
                          | cons _ _ =>
                              refine Or.inr ⟨true, k, xs, res, by omega, hxs_len, hxs_mem,
                                by rw [hkU_eq], ?_⟩
                              have hdrop_k : ops.drop k = [] := List.drop_eq_nil_of_le (by omega)
                              dsimp only [res]
                              rw [hdrop_k, valArithPoly_formula e xs f v]
                              rfl
  | .cons (.cons tag l) r =>
          have ihl := shamirTreeRec_spec qs f v l
          have ihr := shamirTreeRec_spec qs f v r
          dsimp only [valTreeRec, shamirBranch, valFst_cons, valSnd_cons]
          rcases ihl with hl | ⟨mL, kL, xsL, resL, hkL, hlenL, hmemL, hl_eq, hresL⟩
          · rw [hl]
            cases tag with
            | nil => exact Or.inl rfl
            | cons _ t1 =>
                cases t1 with
                | nil => exact Or.inl rfl
                | cons _ _ => exact Or.inl rfl
          · rcases ihr with hr | ⟨mR, kR, xsR, resR, hkR, hlenR, hmemR, hr_eq, hresR⟩
            · rw [hl_eq, hr]
              cases tag with
              | nil => exact Or.inl rfl
              | cons _ t1 =>
                  cases t1 with
                  | nil => exact Or.inl rfl
                  | cons _ _ => exact Or.inl rfl
            · rw [hl_eq, hr_eq]
              cases tag with
              | nil => exact Or.inl rfl
              | cons mode t1 =>
                  cases t1 with
                  | nil => exact Or.inl rfl
                  | cons kU xsV =>
                      dsimp only [cv, valFst_cons, valSnd_cons]
                      rw [valDropBy_list]
                      cases hdk : ops.drop (valSpineLen kU) with
                      | nil =>
                          exact Or.inl (by simp only [hdk, listToVal])
                      | cons op rest =>
                          simp only [hdk, listToVal]
                          set okHead := valAnd (.cons (valIsWordBit mode) (valAnd (.cons (valIsUnaryVal kU)
                            (valAnd (.cons (valNatEq (.cons (valListLen xsV) (valListLen (wordToVal qs))))
                              (valIsNatVec (unaryVal wLen) xsV))))))
                          set okKidsK := valAnd (.cons (valIsUnaryVal (unaryVal kL))
                            (valAnd (.cons (valNatEq (.cons (valListLen (unaryVal kL))
                                (valNatSucc (valListLen kU))))
                              (valAnd (.cons (valIsUnaryVal (unaryVal kR))
                                (valNatEq (.cons (valListLen (unaryVal kR)) (valNatSucc (valListLen kU)))))))))
                          set jV := valOpVar (shamirOpToVal op)
                          set okKidsX := valAnd (.cons (valNatListEq (listToVal natToVal xsL)
                              (valListUpdN xsV jV .nil))
                            (valNatListEq (listToVal natToVal xsR) (valListUpdN xsV jV (natToVal 1))))
                          set chMode := match mode with
                            | Val.nil => Val.nil
                            | Val.cons _ _ => match valNatEq (.cons jV (natToVal v)) with
                              | Val.nil => valTrue | Val.cons _ _ => Val.nil
                          set okModes := valAnd (.cons (valWordEq (.cons (boolToVal mL) chMode))
                            (valWordEq (.cons (boolToVal mR) chMode)))
                          cases hok_all : valAnd (.cons okHead (valAnd (.cons okKidsK
                              (valAnd (.cons okKidsX okModes))))) with
                          | nil => exact Or.inl rfl
                          | cons _ _ =>
                              have hand_b : ∀ p : Val, ∃ b, valAnd p = boolToVal b := fun p => by
                                dsimp only [valAnd]
                                cases valFst p <;> cases valSnd p <;>
                                  [exact ⟨false, rfl⟩; exact ⟨false, rfl⟩; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]
                              have hne_all : valAnd (.cons okHead (valAnd (.cons okKidsK
                                  (valAnd (.cons okKidsX okModes))))) ≠ .nil := by
                                rw [hok_all]; exact hne _ _
                              have sa := valAnd_split_ne hne_all
                              have sb := valAnd_split_ne sa.2
                              have sc := valAnd_split_ne sb.2
                              have hpA := bool_eq_valTrue_of_ne_nil (hand_b _) sa.1
                              have hpB := bool_eq_valTrue_of_ne_nil (hand_b _) sb.1
                              have hpC := bool_eq_valTrue_of_ne_nil (hand_b _) sc.1
                              have hpD := bool_eq_valTrue_of_ne_nil (hand_b _) sc.2
                              have hneA : okHead ≠ .nil := by
                                dsimp only [okHead]; rw [hpA]; exact hne _ _
                              dsimp only [okHead] at hneA
                              have sh1 := valAnd_split_ne hneA
                              have sh2 := valAnd_split_ne sh1.2
                              have sh3 := valAnd_split_ne sh2.2
                              have hw1 := bool_eq_valTrue_of_ne_nil (valIsWordBit_eq_bool mode) sh1.1
                              have hu1 := bool_eq_valTrue_of_ne_nil (valIsUnaryVal_eq_bool kU) sh2.1
                              have hn1 := bool_eq_valTrue_of_ne_nil
                                (by rw [valListLen_eq, valListLen_word, valNatEq_nat]; exact ⟨_, rfl⟩) sh3.1
                              have hv1 := bool_eq_valTrue_of_ne_nil (valIsNatVec_eq_bool (unaryVal wLen) xsV) sh3.2
                              obtain ⟨bm, hmode_eq⟩ := (valIsWordBit_iff mode).mp hw1
                              have hkU_eq := (valIsUnaryVal_iff kU).mp hu1
                              set k := valSpineLen kU
                              have hk_lt : k < ops.length := by
                                by_contra hge
                                rw [List.drop_eq_nil_of_le (by omega)] at hdk
                                cases hdk
                              have hrest : ops.drop (k + 1) = rest := by
                                have hsplit := List.drop_eq_getElem_cons hk_lt
                                rw [hsplit] at hdk
                                cases hdk
                                rfl
                              obtain ⟨xs, hxs_mem, hxsV_eq⟩ := (valIsNatVec_iff wLen xsV).mp hv1
                              have hxs_len : xs.length = qs.length := by
                                rw [hxsV_eq, valListLen_list, valListLen_word, valNatEq_nat] at hn1
                                by_cases hlen : xs.length = qs.length
                                · exact hlen
                                · simp [hlen, boolToVal, valTrue] at hn1
                              have hneB : okKidsK ≠ .nil := by
                                dsimp only [okKidsK]; rw [hpB]; exact hne _ _
                              dsimp only [okKidsK] at hneB
                              have sk1 := valAnd_split_ne hneB
                              have sk2 := valAnd_split_ne sk1.2
                              have sk3 := valAnd_split_ne sk2.2
                              have hkL_eq : kL = k + 1 := by
                                have hk2 := bool_eq_valTrue_of_ne_nil
                                  (by simp only [valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatEq_nat]
                                      exact ⟨_, rfl⟩)
                                  sk2.1
                                rw [valListLen_eq, valSpineLen_unaryVal, valListLen_eq,
                                  valNatSucc_nat, valNatEq_nat] at hk2
                                by_cases hk2e : kL = k + 1
                                · exact hk2e
                                · simp [hk2e, k, boolToVal, valTrue] at hk2
                              have hkR_eq : kR = k + 1 := by
                                have hk4 := bool_eq_valTrue_of_ne_nil
                                  (by simp only [valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatEq_nat]
                                      exact ⟨_, rfl⟩)
                                  sk3.2
                                rw [valListLen_eq, valSpineLen_unaryVal, valListLen_eq,
                                  valNatSucc_nat, valNatEq_nat] at hk4
                                by_cases hk4e : kR = k + 1
                                · exact hk4e
                                · simp [hk4e, k, boolToVal, valTrue] at hk4
                              have hjv : jV = natToVal op.var := valOpVar_eq op
                              have hup0 : valListUpdN xsV jV .nil =
                                  listToVal natToVal (SanthanamMA1LowerBound.listUpd xs op.var 0) := by
                                rw [hxsV_eq, hjv, ← natToVal_zero, valListUpdN_list]
                              have hup1 : valListUpdN xsV jV (natToVal 1) =
                                  listToVal natToVal (SanthanamMA1LowerBound.listUpd xs op.var 1) := by
                                rw [hxsV_eq, hjv, valListUpdN_list]
                              have hxsLR : xsL = SanthanamMA1LowerBound.listUpd xs op.var 0 ∧
                                  xsR = SanthanamMA1LowerBound.listUpd xs op.var 1 := by
                                have h0 := hpC
                                rw [hup0, hup1, valNatListEq_list, valNatListEq_list, valAnd_bool] at h0
                                have hce := boolToVal_inj h0
                                rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hce
                                exact hce
                              have hxsL_eq := hxsLR.1
                              have hxsR_eq := hxsLR.2
                              have hfin0 : @Eq (Fin qs.length → Nat) (SanthanamMA1LowerBound.listToFinFun xsL)
                                  (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs)
                                    op.var 0) := by
                                rw [hxsL_eq, SanthanamMA1LowerBound.listToFinFun_listUpd hxs_len op.var 0]
                              have hfin1 : @Eq (Fin qs.length → Nat) (SanthanamMA1LowerBound.listToFinFun xsR)
                                  (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs)
                                    op.var 1) := by
                                rw [hxsR_eq, SanthanamMA1LowerBound.listToFinFun_listUpd hxs_len op.var 1]
                              cases bm with
                              | false =>
                                  have hcm : chMode = boolToVal false := by
                                    dsimp only [chMode]; rw [hmode_eq]; rfl
                                  have hmLR : mL = false ∧ mR = false := by
                                    have h0 := hpD
                                    rw [hcm, valWordEq_boolToVal, valWordEq_boolToVal, valAnd_bool] at h0
                                    have hce := boolToVal_inj h0
                                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hce
                                    exact hce
                                  rw [hmLR.1] at hresL
                                  rw [hmLR.2] at hresR
                                  simp only [↓reduceIte, Bool.true_eq_false] at hresL hresR
                                  rw [hkL_eq, hrest, hfin0] at hresL
                                  rw [hkR_eq, hrest, hfin1] at hresR
                                  have hstep := valEvalOpStep_eq e op xs hxs_len
                                    (SanthanamMA1LowerBound.evalOps e rest f
                                      (SanthanamMA1LowerBound.finUpd
                                        (SanthanamMA1LowerBound.listToFinFun xs) op.var 0))
                                    (SanthanamMA1LowerBound.evalOps e rest f
                                      (SanthanamMA1LowerBound.finUpd
                                        (SanthanamMA1LowerBound.listToFinFun xs) op.var 1))
                                    (SanthanamMA1LowerBound.evalOps_lt e rest f
                                      (SanthanamMA1LowerBound.finUpd
                                        (SanthanamMA1LowerBound.listToFinFun xs) op.var 0))
                                    (SanthanamMA1LowerBound.evalOps_lt e rest f
                                      (SanthanamMA1LowerBound.finUpd
                                        (SanthanamMA1LowerBound.listToFinFun xs) op.var 1))
                                  have hmode_nil : mode = .nil := hmode_eq
                                  simp only [hmode_nil]
                                  cases hc : valIsCanonNat (unaryVal wLen)
                                      (valEvalOpStep (natToVal (SanthanamMA1LowerBound.serretPoly e))
                                        (shamirOpToVal op) xsV resL resR) with
                                  | nil => exact Or.inl rfl
                                  | cons _ _ =>
                                      refine Or.inr ⟨false, k, xs, _, Nat.le_of_lt hk_lt, hxs_len, hxs_mem,
                                        by rw [hkU_eq, hxsV_eq]; rfl, ?_⟩
                                      rw [hresL, hresR, hstep, hdk]
                                      simp only [↓reduceIte]
                                      cases op with
                                      | quant q j => cases q <;> rfl
                                      | lin j => rfl
                              | true =>
                                  have hmode_cons : mode = .cons .nil .nil := hmode_eq
                                  have hmode_valT : mode = valTrue := hmode_eq
                                  by_cases hv : op.var = v
                                  · have hcm : chMode = boolToVal false := by
                                      dsimp only [chMode]
                                      rw [hmode_cons, hjv, valNatEq_nat, hv]
                                      simp [boolToVal]
                                    have hmLR : mL = false ∧ mR = false := by
                                      have h0 := hpD
                                      rw [hcm, valWordEq_boolToVal, valWordEq_boolToVal, valAnd_bool] at h0
                                      have hce := boolToVal_inj h0
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hce
                                      exact hce
                                    rw [hmLR.1] at hresL
                                    rw [hmLR.2] at hresR
                                    simp only [↓reduceIte, Bool.true_eq_false] at hresL hresR
                                    rw [hkL_eq, hrest, hfin0] at hresL
                                    rw [hkR_eq, hrest, hfin1] at hresR
                                    have hstep := valEvalPolyStep_eq_var e op rest f xs hxs_len v hv
                                    simp only [hmode_cons]
                                    set res := valEvalPolyStep (natToVal (SanthanamMA1LowerBound.serretPoly e))
                                      (shamirOpToVal op) xsV (natToVal v) resL resR
                                    cases hok_r : valAnd (.cons (valNatLe (.cons (valListLen res)
                                          (valNatSucc (valListLen (unaryVal d)))))
                                        (valIsNatVec (unaryVal wLen) res)) with
                                    | nil => exact Or.inl rfl
                                    | cons _ _ =>
                                        refine Or.inr ⟨true, k, xs, res, Nat.le_of_lt hk_lt, hxs_len, hxs_mem,
                                          by rw [hkU_eq, hxsV_eq]; rfl, ?_⟩
                                        dsimp only [res]
                                        rw [hxsV_eq, hresL, hresR, hstep, hdk]
                                        rfl
                                  · have hcm : chMode = boolToVal true := by
                                      dsimp only [chMode]
                                      rw [hmode_cons, hjv, valNatEq_nat]
                                      simp [hv, boolToVal, valTrue]
                                    have hmLR : mL = true ∧ mR = true := by
                                      have h0 := hpD
                                      rw [hcm, valWordEq_boolToVal, valWordEq_boolToVal, valAnd_bool] at h0
                                      have hce := boolToVal_inj h0
                                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hce
                                      exact hce
                                    rw [hmLR.1] at hresL
                                    rw [hmLR.2] at hresR
                                    simp only [↓reduceIte, Bool.true_eq_false] at hresL hresR
                                    rw [hkL_eq, hrest, hfin0] at hresL
                                    rw [hkR_eq, hrest, hfin1] at hresR
                                    have hstep := valEvalPolyStep_eq_ne e op rest f xs hxs_len v hv
                                    simp only [hmode_cons]
                                    set res := valEvalPolyStep (natToVal (SanthanamMA1LowerBound.serretPoly e))
                                      (shamirOpToVal op) xsV (natToVal v) resL resR
                                    cases hok_r : valAnd (.cons (valNatLe (.cons (valListLen res)
                                          (valNatSucc (valListLen (unaryVal d)))))
                                        (valIsNatVec (unaryVal wLen) res)) with
                                    | nil => exact Or.inl rfl
                                    | cons _ _ =>
                                        refine Or.inr ⟨true, k, xs, res, Nat.le_of_lt hk_lt, hxs_len, hxs_mem,
                                          by rw [hkU_eq, hxsV_eq]; rfl, ?_⟩
                                        dsimp only [res]
                                        rw [hxsV_eq, hresL, hresR, hstep, hdk]
                                        rfl

end ShamirEvalTree

/-! ## Section 3: Explicit Witness Tree Construction and Size Bounds -/

section ShamirWitnessTree

private def shamirWitnessAux (ops : List SanthanamMA1LowerBound.ShamirOp)
    (v : Nat) : List SanthanamMA1LowerBound.ShamirOp → Nat → Bool → List Nat → Val
  | [], k, mode, xs =>
      .cons .nil (.cons (boolToVal mode) (.cons (unaryVal k) (listToVal natToVal xs)))
  | op :: rest, k, mode, xs =>
      let childMode := match mode with
        | false => false
        | true => decide (op.var ≠ v)
      let l := shamirWitnessAux ops v rest (k + 1) childMode (SanthanamMA1LowerBound.listUpd xs op.var 0)
      let r := shamirWitnessAux ops v rest (k + 1) childMode (SanthanamMA1LowerBound.listUpd xs op.var 1)
      let tag := .cons (boolToVal mode) (.cons (unaryVal k) (listToVal natToVal xs))
      .cons (.cons tag l) r

private theorem shamirWitnessAux_eval (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (stepIdx : Nat) (hstep : stepIdx < (SanthanamMA1LowerBound.shamirOps qs).length) :
    let ops := SanthanamMA1LowerBound.shamirOps qs
    let v := (ops[stepIdx]'hstep).var
    let e := SanthanamMA1LowerBound.shamirExp f
    let d := max 2 f.mass
    let wLen := SanthanamMA1LowerBound.shamirWordBits f
    let cv := .cons (natToVal (SanthanamMA1LowerBound.serretPoly e))
      (.cons (listToVal shamirOpToVal ops)
        (.cons (unaryVal d) (.cons (unaryVal wLen)
          (.cons (wordToVal qs) (.cons (natToVal v) (formulaToVal f))))))
    ∀ (suf : List SanthanamMA1LowerBound.ShamirOp) (k : Nat) (mode : Bool) (xs : List Nat),
      ops.drop k = suf → k ≤ ops.length → (mode = true → stepIdx + 1 ≤ k) →
      xs.length = qs.length → (∀ x ∈ xs, x < 2 ^ wLen) →
      valTreeRec (fun _ => .nil) shamirLeaf shamirBranch (shamirWitnessAux ops v suf k mode xs) cv =
        .cons (boolToVal mode) (.cons (unaryVal k) (.cons (listToVal natToVal xs)
          (if mode = false then
            natToVal (SanthanamMA1LowerBound.evalOps e suf f (SanthanamMA1LowerBound.listToFinFun xs))
          else
            listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e suf f
              (SanthanamMA1LowerBound.listToFinFun xs) v)))) := by
  intro ops v e d wLen cv suf
  have hw0 : 0 < 2 ^ wLen := Nat.pow_pos (by decide)
  have hw1 : 1 < 2 ^ wLen := by
    have hge : 2 ≤ wLen := SanthanamMA1LowerBound.serretDeg_ge_two e
    have hp : 2 ^ 2 ≤ 2 ^ wLen := Nat.pow_le_pow_right (by decide) hge
    omega
  have hcanon_of_lt : ∀ x : Nat, x < 2 ^ wLen → valIsCanonNat (unaryVal wLen) (natToVal x) = valTrue := by
    intro x hx
    dsimp only [valIsCanonNat, natToVal]
    rw [valIsWordVal_word, valWordToNat_word, wordToNat_natBits]
    dsimp only [natToVal]
    rw [valWordEq_word]
    have hdrop : valDropBy (unaryVal wLen) (wordToVal (natBits x)) = .nil := by
      rw [valDropBy_eq_nil_iff, valSpineLen_unaryVal, valSpineLen_wordToVal, natBits_length]
      exact SanthanamMA1LowerBound.bitLen_le_of_lt_pow hx
    rw [hdrop]
    simp [valNot, valTrue, valAnd, valFst_cons, valSnd_cons, boolToVal]
  have hvec_of_all : ∀ us : List Nat, (∀ x ∈ us, x < 2 ^ wLen) →
      valIsNatVec (unaryVal wLen) (listToVal natToVal us) = valTrue := by
    intro us hus
    dsimp only [valIsNatVec]
    rw [valAll_list natToVal _ (fun x => decide (x < 2 ^ wLen)) (unaryVal wLen)]
    · have ha : us.all (fun x => decide (x < 2 ^ wLen)) = true := by
        rw [List.all_eq_true]; exact fun x hx => decide_eq_true (hus x hx)
      rw [ha]; rfl
    · intro x
      dsimp only [valFst_cons, valSnd_cons]
      by_cases hx : x < 2 ^ wLen
      · simp [hx, hcanon_of_lt x hx, valTrue, boolToVal]
      · dsimp only [valIsCanonNat, natToVal]
        rw [valIsWordVal_word, valWordToNat_word, wordToNat_natBits]
        dsimp only [natToVal]
        rw [valWordEq_word]
        have hcons : valDropBy (unaryVal wLen) (wordToVal (natBits x)) ≠ .nil := by
          intro hnil
          rw [valDropBy_eq_nil_iff, valSpineLen_unaryVal, valSpineLen_wordToVal, natBits_length] at hnil
          exact hx (Nat.lt_of_lt_of_le (SanthanamMA1LowerBound.lt_two_pow_bitLen x)
            (Nat.pow_le_pow_right (by decide) hnil))
        cases hd : valDropBy (unaryVal wLen) (wordToVal (natBits x)) with
        | nil => exact absurd hd hcons
        | cons _ _ => simp [valNot, valAnd, valTrue, valFst_cons, valSnd_cons, boolToVal, hx]
  induction suf with
  | nil =>
      intro k mode xs hdrop hk_le hstep_le hxs_len hxs_mem
      have hk_eq : k = ops.length := by
        have := List.drop_eq_nil_iff.mp hdrop
        omega
      dsimp only [shamirWitnessAux, valTreeRec, shamirLeaf, cv, valFst_cons, valSnd_cons]
      have hwb : valIsWordBit (boolToVal mode) = valTrue :=
        (valIsWordBit_iff _).mpr ⟨mode, rfl⟩
      have hu : valIsUnaryVal (unaryVal k) = valTrue :=
        (valIsUnaryVal_iff _).mpr (congrArg unaryVal (valSpineLen_unaryVal k).symm)
      have hnot1 : valNot (valDropBy (unaryVal k) (listToVal shamirOpToVal ops)) = valTrue := by
        have hdn : valDropBy (unaryVal k) (listToVal shamirOpToVal ops) = .nil := by
          rw [valDropBy_eq_nil_iff, valSpineLen_unaryVal, valSpineLen_listToVal]; omega
        rw [hdn]; rfl
      have hnot2 : valNot (valDropBy (listToVal shamirOpToVal ops) (unaryVal k)) = valTrue := by
        have hdn : valDropBy (listToVal shamirOpToVal ops) (unaryVal k) = .nil := by
          rw [valDropBy_eq_nil_iff, valSpineLen_unaryVal, valSpineLen_listToVal]; omega
        rw [hdn]; rfl
      have hlen : valNatEq (.cons (valListLen (listToVal natToVal xs)) (valListLen (wordToVal qs))) = valTrue := by
        rw [valListLen_list, valListLen_word, valNatEq_nat, hxs_len, decide_eq_true rfl]; rfl
      have hvec := hvec_of_all xs hxs_mem
      have hokH : valAnd (.cons (valIsWordBit (boolToVal mode)) (valAnd (.cons (valIsUnaryVal (unaryVal k))
          (valAnd (.cons (valNot (valDropBy (unaryVal k) (listToVal shamirOpToVal ops)))
            (valAnd (.cons (valNot (valDropBy (listToVal shamirOpToVal ops) (unaryVal k)))
              (valAnd (.cons (valNatEq (.cons (valListLen (listToVal natToVal xs))
                  (valListLen (wordToVal qs))))
                (valIsNatVec (unaryVal wLen) (listToVal natToVal xs))))))))))) = valTrue := by
        rw [hwb, hu, hnot1, hnot2, hlen, hvec]; rfl
      rw [hokH]
      try dsimp only
      cases mode with
      | false =>
          dsimp only [boolToVal]
          rw [valArithEval_formula e xs f]
          have hcan := hcanon_of_lt _
            (SanthanamMA1LowerBound.arithEval_lt e f (SanthanamMA1LowerBound.listToFinFun xs))
          rw [hcan]
          rfl
      | true =>
          dsimp only [boolToVal, valTrue]
          rw [valArithPoly_formula e xs f v]
          set p := SanthanamMA1LowerBound.arithPoly e f (SanthanamMA1LowerBound.listToFinFun xs) v
          have hp_len : p.length ≤ d + 1 := by
            change (SanthanamMA1LowerBound.evalOpsGFPoly e [] f (SanthanamMA1LowerBound.listToFinFun xs) v).length ≤
              max 2 f.mass + 1
            have h1 := SanthanamMA1LowerBound.evalOpsGFPoly_length_le e [] f
              (SanthanamMA1LowerBound.listToFinFun xs) v
            change (SanthanamMA1LowerBound.evalOpsGFPoly e [] f
              (SanthanamMA1LowerBound.listToFinFun xs) v).length ≤ f.mass + 1 at h1
            omega
          have hp_mem : ∀ c ∈ p, c < 2 ^ wLen :=
            SanthanamMA1LowerBound.evalOpsGFPoly_mem_lt e [] f (SanthanamMA1LowerBound.listToFinFun xs) v
          have hle_b : valNatLe (.cons (valListLen (listToVal natToVal p))
              (valNatSucc (valListLen (unaryVal d)))) = valTrue := by
            rw [valListLen_list, valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatLe_nat,
              decide_eq_true hp_len]; rfl
          have hp_v := hvec_of_all p hp_mem
          have hok_r : valAnd (.cons (valNatLe (.cons (valListLen (listToVal natToVal p))
                (valNatSucc (valListLen (unaryVal d)))))
              (valIsNatVec (unaryVal wLen) (listToVal natToVal p))) = valTrue := by
            rw [hle_b, hp_v]; rfl
          rw [hok_r]
          rfl
  | cons op rest ih =>
      intro k mode xs hdrop hk_le hstep_le hxs_len hxs_mem
      have hk_lt : k < ops.length := by
        by_contra hge
        rw [List.drop_eq_nil_of_le (by omega)] at hdrop
        cases hdrop
      have hrest : ops.drop (k + 1) = rest := by
        have hsp := List.drop_eq_getElem_cons hk_lt
        rw [hsp] at hdrop
        cases hdrop
        rfl
      set cm := match mode with | false => false | true => decide (op.var ≠ v)
      have hcm_step : cm = true → stepIdx + 1 ≤ k + 1 := fun h => by
        cases mode with
        | false => dsimp only [cm] at h; cases h
        | true => have := hstep_le rfl; omega
      have hxs0_len : (SanthanamMA1LowerBound.listUpd xs op.var 0).length = qs.length := by
        rw [SanthanamMA1LowerBound.listUpd_length, hxs_len]
      have hxs1_len : (SanthanamMA1LowerBound.listUpd xs op.var 1).length = qs.length := by
        rw [SanthanamMA1LowerBound.listUpd_length, hxs_len]
      have hxs0_mem : ∀ x ∈ SanthanamMA1LowerBound.listUpd xs op.var 0, x < 2 ^ wLen :=
        SanthanamMA1LowerBound.listUpd_mem_lt hxs_mem hw0 op.var
      have hxs1_mem : ∀ x ∈ SanthanamMA1LowerBound.listUpd xs op.var 1, x < 2 ^ wLen :=
        SanthanamMA1LowerBound.listUpd_mem_lt hxs_mem hw1 op.var
      have ihL := ih (k + 1) cm (SanthanamMA1LowerBound.listUpd xs op.var 0) hrest hk_lt hcm_step hxs0_len hxs0_mem
      have ihR := ih (k + 1) cm (SanthanamMA1LowerBound.listUpd xs op.var 1) hrest hk_lt hcm_step hxs1_len hxs1_mem
      dsimp only [shamirWitnessAux, valTreeRec, shamirBranch, valFst_cons, valSnd_cons]
      rw [ihL, ihR]
      dsimp only [cv, valFst_cons, valSnd_cons]
      rw [valDropBy_list, valSpineLen_unaryVal, hdrop]
      dsimp only [listToVal]
      have hokH : valAnd (.cons (valIsWordBit (boolToVal mode)) (valAnd (.cons (valIsUnaryVal (unaryVal k))
          (valAnd (.cons (valNatEq (.cons (valListLen (listToVal natToVal xs)) (valListLen (wordToVal qs))))
            (valIsNatVec (unaryVal wLen) (listToVal natToVal xs))))))) = valTrue := by
        have h1 : valIsWordBit (boolToVal mode) = valTrue := (valIsWordBit_iff _).mpr ⟨mode, rfl⟩
        have h2 : valIsUnaryVal (unaryVal k) = valTrue :=
          (valIsUnaryVal_iff _).mpr (congrArg unaryVal (valSpineLen_unaryVal k).symm)
        have h3 : valNatEq (.cons (valListLen (listToVal natToVal xs)) (valListLen (wordToVal qs))) = valTrue := by
          rw [valListLen_list, valListLen_word, valNatEq_nat, hxs_len, decide_eq_true rfl]; rfl
        have h4 := hvec_of_all xs hxs_mem
        rw [h1, h2, h3, h4]; rfl
      have hokK : valAnd (.cons (valIsUnaryVal (unaryVal (k + 1)))
          (valAnd (.cons (valNatEq (.cons (valListLen (unaryVal (k + 1)))
              (valNatSucc (valListLen (unaryVal k)))))
            (valAnd (.cons (valIsUnaryVal (unaryVal (k + 1)))
              (valNatEq (.cons (valListLen (unaryVal (k + 1))) (valNatSucc (valListLen (unaryVal k)))))))))) =
          valTrue := by
        have h1 : valIsUnaryVal (unaryVal (k + 1)) = valTrue :=
          (valIsUnaryVal_iff _).mpr (congrArg unaryVal (valSpineLen_unaryVal (k + 1)).symm)
        have h2 : valNatEq (.cons (valListLen (unaryVal (k + 1)))
            (valNatSucc (valListLen (unaryVal k)))) = valTrue := by
          rw [valListLen_eq, valSpineLen_unaryVal, valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat,
            valNatEq_nat, decide_eq_true rfl]; rfl
        rw [h1, h2]; rfl
      have hjv : valOpVar (shamirOpToVal op) = natToVal op.var := valOpVar_eq op
      have hokX : valAnd (.cons (valNatListEq (listToVal natToVal (SanthanamMA1LowerBound.listUpd xs op.var 0))
            (valListUpdN (listToVal natToVal xs) (valOpVar (shamirOpToVal op)) .nil))
          (valNatListEq (listToVal natToVal (SanthanamMA1LowerBound.listUpd xs op.var 1))
            (valListUpdN (listToVal natToVal xs) (valOpVar (shamirOpToVal op)) (natToVal 1)))) = valTrue := by
        rw [hjv, show (.nil : Val) = natToVal 0 from natToVal_zero.symm, valListUpdN_list, valListUpdN_list,
          valNatListEq_list, valNatListEq_list, decide_eq_true rfl, decide_eq_true rfl]; rfl
      have hcm_eq : (match boolToVal mode with
          | .nil => .nil
          | .cons _ _ => match valNatEq (.cons (valOpVar (shamirOpToVal op)) (natToVal v)) with
            | .nil => valTrue | .cons _ _ => .nil) = boolToVal cm := by
        cases mode with
        | false => rfl
        | true =>
            dsimp only [cm, boolToVal, valTrue]
            rw [hjv, valNatEq_nat]
            by_cases hv : op.var = v
            · simp [hv, boolToVal]
            · simp [hv, boolToVal, valTrue]
      have hokM : valAnd (.cons (valWordEq (.cons (boolToVal cm) (match boolToVal mode with
            | .nil => .nil
            | .cons _ _ => match valNatEq (.cons (valOpVar (shamirOpToVal op)) (natToVal v)) with
              | .nil => valTrue | .cons _ _ => .nil)))
          (valWordEq (.cons (boolToVal cm) (match boolToVal mode with
            | .nil => .nil
            | .cons _ _ => match valNatEq (.cons (valOpVar (shamirOpToVal op)) (natToVal v)) with
              | .nil => valTrue | .cons _ _ => .nil)))) = valTrue := by
        rw [hcm_eq, valWordEq_boolToVal, decide_eq_true rfl]; rfl
      have hok_all : valAnd (.cons (valAnd (.cons (valIsWordBit (boolToVal mode))
            (valAnd (.cons (valIsUnaryVal (unaryVal k))
              (valAnd (.cons (valNatEq (.cons (valListLen (listToVal natToVal xs)) (valListLen (wordToVal qs))))
                (valIsNatVec (unaryVal wLen) (listToVal natToVal xs))))))))
          (valAnd (.cons (valAnd (.cons (valIsUnaryVal (unaryVal (k + 1)))
              (valAnd (.cons (valNatEq (.cons (valListLen (unaryVal (k + 1))) (valNatSucc (valListLen (unaryVal k)))))
                (valAnd (.cons (valIsUnaryVal (unaryVal (k + 1)))
                  (valNatEq (.cons (valListLen (unaryVal (k + 1))) (valNatSucc (valListLen (unaryVal k)))))))))))
            (valAnd (.cons (valAnd (.cons (valNatListEq
                  (listToVal natToVal (SanthanamMA1LowerBound.listUpd xs op.var 0))
                  (valListUpdN (listToVal natToVal xs) (valOpVar (shamirOpToVal op)) .nil))
                (valNatListEq (listToVal natToVal (SanthanamMA1LowerBound.listUpd xs op.var 1))
                  (valListUpdN (listToVal natToVal xs) (valOpVar (shamirOpToVal op)) (natToVal 1)))))
              (valAnd (.cons (valWordEq (.cons (boolToVal cm) (match boolToVal mode with
                  | .nil => .nil
                  | .cons _ _ => match valNatEq (.cons (valOpVar (shamirOpToVal op)) (natToVal v)) with
                    | .nil => valTrue | .cons _ _ => .nil)))
                (valWordEq (.cons (boolToVal cm) (match boolToVal mode with
                  | .nil => .nil
                  | .cons _ _ => match valNatEq (.cons (valOpVar (shamirOpToVal op)) (natToVal v)) with
                    | .nil => valTrue | .cons _ _ => .nil)))))))))) = valTrue := by
        rw [hokH, hokK, hokX, hokM]; rfl
      rw [hok_all]
      try dsimp only
      have hfin0 : SanthanamMA1LowerBound.listToFinFun (SanthanamMA1LowerBound.listUpd xs op.var 0) =
          SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0 :=
        SanthanamMA1LowerBound.listToFinFun_listUpd hxs_len op.var 0
      have hfin1 : SanthanamMA1LowerBound.listToFinFun (SanthanamMA1LowerBound.listUpd xs op.var 1) =
          SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1 :=
        SanthanamMA1LowerBound.listToFinFun_listUpd hxs_len op.var 1
      cases mode with
      | false =>
          dsimp only [cm]
          rw [hfin0, hfin1]
          simp only [↓reduceIte, boolToVal]
          have hstep := valEvalOpStep_eq e op xs hxs_len
            (SanthanamMA1LowerBound.evalOps e rest f
              (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0))
            (SanthanamMA1LowerBound.evalOps e rest f
              (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1))
            (SanthanamMA1LowerBound.evalOps_lt e rest f
              (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 0))
            (SanthanamMA1LowerBound.evalOps_lt e rest f
              (SanthanamMA1LowerBound.finUpd (SanthanamMA1LowerBound.listToFinFun xs) op.var 1))
          rw [hstep]
          have hlt := SanthanamMA1LowerBound.evalOps_lt e (op :: rest) f
            (SanthanamMA1LowerBound.listToFinFun xs)
          cases op with
          | quant q j =>
              cases q <;>
              · dsimp only [SanthanamMA1LowerBound.evalOps, SanthanamMA1LowerBound.ShamirOp.var] at hlt ⊢
                rw [hcanon_of_lt _ hlt]
                rfl
          | lin j =>
              dsimp only [SanthanamMA1LowerBound.evalOps, SanthanamMA1LowerBound.ShamirOp.var] at hlt ⊢
              rw [hcanon_of_lt _ hlt]
              rfl
      | true =>
          dsimp only [boolToVal, valTrue]
          by_cases hv : op.var = v
          · have hcm_f : cm = false := by dsimp only [cm]; simp [hv]
            rw [hcm_f, hfin0, hfin1]
            simp only [eq_self_iff_true, ↓reduceIte]
            rw [valEvalPolyStep_eq_var e op rest f xs hxs_len v hv]
            set p := SanthanamMA1LowerBound.evalOpsGFPoly e (op :: rest) f
              (SanthanamMA1LowerBound.listToFinFun xs) v
            have hp_len : p.length ≤ d + 1 := by
              have h1 := SanthanamMA1LowerBound.evalOpsGFPoly_length_le e (op :: rest) f
                (SanthanamMA1LowerBound.listToFinFun xs) v
              have h2 := opDegBound_shamirOps_drop_le qs f hstep (hstep_le rfl)
              dsimp only at h2
              rw [hdrop] at h2
              exact le_trans h1 (Nat.add_le_add_right h2 1)
            have hp_mem : ∀ c ∈ p, c < 2 ^ wLen :=
              SanthanamMA1LowerBound.evalOpsGFPoly_mem_lt e (op :: rest) f
                (SanthanamMA1LowerBound.listToFinFun xs) v
            have hok_r : valAnd (.cons (valNatLe (.cons (valListLen (listToVal natToVal p))
                  (valNatSucc (valListLen (unaryVal d)))))
                (valIsNatVec (unaryVal wLen) (listToVal natToVal p))) = valTrue := by
              have hle_b : valNatLe (.cons (valListLen (listToVal natToVal p))
                  (valNatSucc (valListLen (unaryVal d)))) = valTrue := by
                rw [valListLen_list, valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatLe_nat,
                  decide_eq_true hp_len]; rfl
              rw [hle_b, hvec_of_all p hp_mem]; rfl
            rw [hok_r]; rfl
          · have hcm_t : cm = true := by dsimp only [cm]; simp [hv]
            rw [hcm_t, hfin0, hfin1]
            simp only [Bool.true_eq_false, ↓reduceIte]
            rw [valEvalPolyStep_eq_ne e op rest f xs hxs_len v hv]
            set p := SanthanamMA1LowerBound.evalOpsGFPoly e (op :: rest) f
              (SanthanamMA1LowerBound.listToFinFun xs) v
            have hp_len : p.length ≤ d + 1 := by
              have h1 := SanthanamMA1LowerBound.evalOpsGFPoly_length_le e (op :: rest) f
                (SanthanamMA1LowerBound.listToFinFun xs) v
              have h2 := opDegBound_shamirOps_drop_le qs f hstep (hstep_le rfl)
              dsimp only at h2
              rw [hdrop] at h2
              exact le_trans h1 (Nat.add_le_add_right h2 1)
            have hp_mem : ∀ c ∈ p, c < 2 ^ wLen :=
              SanthanamMA1LowerBound.evalOpsGFPoly_mem_lt e (op :: rest) f
                (SanthanamMA1LowerBound.listToFinFun xs) v
            have hok_r : valAnd (.cons (valNatLe (.cons (valListLen (listToVal natToVal p))
                  (valNatSucc (valListLen (unaryVal d)))))
                (valIsNatVec (unaryVal wLen) (listToVal natToVal p))) = valTrue := by
              have hle_b : valNatLe (.cons (valListLen (listToVal natToVal p))
                  (valNatSucc (valListLen (unaryVal d)))) = valTrue := by
                rw [valListLen_list, valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatLe_nat,
                  decide_eq_true hp_len]; rfl
              rw [hle_b, hvec_of_all p hp_mem]; rfl
            rw [hok_r]; rfl

private theorem shamirWitnessAux_encSize_le (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (v : Nat) :
    let ops := SanthanamMA1LowerBound.shamirOps qs
    let wLen := SanthanamMA1LowerBound.shamirWordBits f
    let B := 2 * ops.length + (4 * wLen + 2) * qs.length + 12
    ∀ (suf : List SanthanamMA1LowerBound.ShamirOp) (k : Nat) (mode : Bool) (xs : List Nat),
      k + suf.length ≤ ops.length → xs.length = qs.length → (∀ x ∈ xs, x < 2 ^ wLen) →
      encSize (shamirWitnessAux ops v suf k mode xs) + B ≤ 2 ^ suf.length * (2 * B) := by
  intro ops wLen B suf
  induction suf with
  | nil =>
      intro k mode xs hk hxs_len hxs_mem
      have hmode : encSize (boolToVal mode) ≤ 3 := by
        cases mode <;> simp [boolToVal, encSize]
      have hk_sz : encSize (unaryVal k) ≤ 2 * ops.length + 1 :=
        le_trans (encSize_unaryVal_le k) (by simp only [List.length_nil] at hk; omega)
      have hxs_sz : encSize (listToVal natToVal xs) ≤ (4 * wLen + 2) * qs.length + 1 := by
        have h1 := encSize_listToVal_natToVal_le xs wLen hxs_mem
        rw [hxs_len] at h1
        exact h1
      dsimp only [shamirWitnessAux, encSize, List.length_nil]
      simp only [Nat.pow_zero, Nat.one_mul]
      dsimp only [B]
      omega
  | cons op rest ih =>
      intro k mode xs hk hxs_len hxs_mem
      have hk_rest : (k + 1) + rest.length ≤ ops.length := by
        simp only [List.length_cons] at hk; omega
      have hw0 : 0 < 2 ^ wLen := Nat.pow_pos (by decide)
      have hw1 : 1 < 2 ^ wLen := by
        have hge : 2 ≤ wLen := SanthanamMA1LowerBound.serretDeg_ge_two (SanthanamMA1LowerBound.shamirExp f)
        have hp : 2 ^ 2 ≤ 2 ^ wLen := Nat.pow_le_pow_right (by decide) hge
        omega
      set cm := match mode with | false => false | true => decide (op.var ≠ v)
      have h0_len : (SanthanamMA1LowerBound.listUpd xs op.var 0).length = qs.length := by
        rw [SanthanamMA1LowerBound.listUpd_length, hxs_len]
      have h1_len : (SanthanamMA1LowerBound.listUpd xs op.var 1).length = qs.length := by
        rw [SanthanamMA1LowerBound.listUpd_length, hxs_len]
      have h0_mem := SanthanamMA1LowerBound.listUpd_mem_lt hxs_mem hw0 op.var
      have h1_mem := SanthanamMA1LowerBound.listUpd_mem_lt hxs_mem hw1 op.var
      have hmode : encSize (boolToVal mode) ≤ 3 := by
        cases mode <;> simp [boolToVal, encSize]
      have hk_sz : encSize (unaryVal k) ≤ 2 * ops.length + 1 :=
        le_trans (encSize_unaryVal_le k) (by omega)
      have hxs_sz : encSize (listToVal natToVal xs) ≤ (4 * wLen + 2) * qs.length + 1 := by
        have h1 := encSize_listToVal_natToVal_le xs wLen hxs_mem
        rw [hxs_len] at h1
        exact h1
      have htag : 2 + encSize (.cons (boolToVal mode) (.cons (unaryVal k) (listToVal natToVal xs))) ≤ B := by
        dsimp only [encSize, B]; omega
      have hL := ih (k + 1) cm (SanthanamMA1LowerBound.listUpd xs op.var 0) hk_rest h0_len h0_mem
      have hR := ih (k + 1) cm (SanthanamMA1LowerBound.listUpd xs op.var 1) hk_rest h1_len h1_mem
      have henc : encSize (shamirWitnessAux ops v (op :: rest) k mode xs) =
          2 + encSize (.cons (boolToVal mode) (.cons (unaryVal k) (listToVal natToVal xs))) +
            encSize (shamirWitnessAux ops v rest (k + 1) cm (SanthanamMA1LowerBound.listUpd xs op.var 0)) +
            encSize (shamirWitnessAux ops v rest (k + 1) cm (SanthanamMA1LowerBound.listUpd xs op.var 1)) := by
        dsimp only [shamirWitnessAux, encSize, cm]; omega
      have hpow : 2 ^ (op :: rest).length * (2 * B) =
          2 ^ rest.length * (2 * B) + 2 ^ rest.length * (2 * B) := by
        simp only [List.length_cons, Nat.pow_succ]; ring
      omega

/-- Explicit bottom-up Shamir/Shen evaluation tree witness for round `stepIdx` and assignment `xs`. -/
def shamirWitnessTree (qs : List Bool) (_f : FiniteSearch.Formula qs.length)
    (stepIdx : Nat) (xs : List Nat) : Val :=
  let ops := SanthanamMA1LowerBound.shamirOps qs
  let v := (ops.getD stepIdx (.lin 0)).var
  shamirWitnessAux ops v (ops.drop (stepIdx + 1)) (stepIdx + 1) true xs

private theorem shamirWitnessTree_eval (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (stepIdx : Nat) (hstep : stepIdx < (SanthanamMA1LowerBound.shamirOps qs).length)
    (xs : List Nat) (hxs_len : xs.length = qs.length)
    (hxs_mem : ∀ x ∈ xs, x < 2 ^ SanthanamMA1LowerBound.shamirWordBits f) :
    let ops := SanthanamMA1LowerBound.shamirOps qs
    let v := (ops.getD stepIdx (.lin 0)).var
    let e := SanthanamMA1LowerBound.shamirExp f
    let cv := .cons (natToVal (SanthanamMA1LowerBound.serretPoly e))
      (.cons (listToVal shamirOpToVal ops)
        (.cons (unaryVal (max 2 f.mass)) (.cons (unaryVal (SanthanamMA1LowerBound.shamirWordBits f))
          (.cons (wordToVal qs) (.cons (natToVal v) (formulaToVal f))))))
    valTreeRec (fun _ => .nil) shamirLeaf shamirBranch (shamirWitnessTree qs f stepIdx xs) cv =
      .cons valTrue (.cons (unaryVal (stepIdx + 1)) (.cons (listToVal natToVal xs)
        (listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e (ops.drop (stepIdx + 1)) f
          (SanthanamMA1LowerBound.listToFinFun xs) v)))) := by
  intro ops v e cv
  let ops0 := SanthanamMA1LowerBound.shamirOps qs
  have hstep0 : stepIdx < ops0.length := hstep
  have hv_eq : (ops0.getD stepIdx (.lin 0)).var = (ops0[stepIdx]'hstep0).var := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hstep0]; rfl
  have h0 := shamirWitnessAux_eval qs f stepIdx hstep (ops0.drop (stepIdx + 1)) (stepIdx + 1) true xs
    rfl (by omega) (fun _ => Nat.le_refl _) hxs_len hxs_mem
  dsimp only [ops, v, e, cv] at h0 ⊢
  rw [shamirWitnessTree]
  change valTreeRec (fun _ => .nil) shamirLeaf shamirBranch
    (shamirWitnessAux ops0 (ops0.getD stepIdx (.lin 0)).var (ops0.drop (stepIdx + 1)) (stepIdx + 1) true xs) _ = _
  rw [hv_eq]
  simpa [ops0, valTrue, boolToVal] using h0

/-- Upper bound on the tree `encSize` of `shamirWitnessTree`. -/
theorem shamirWitnessTree_encSize_le (qs : List Bool) (f : FiniteSearch.Formula qs.length)
    (stepIdx : Nat) (hstep : stepIdx < (SanthanamMA1LowerBound.shamirOps qs).length)
    (xs : List Nat) (hxs_len : xs.length = qs.length)
    (hxs_mem : ∀ x ∈ xs, x < 2 ^ SanthanamMA1LowerBound.shamirWordBits f) :
    let ops := SanthanamMA1LowerBound.shamirOps qs
    let wLen := SanthanamMA1LowerBound.shamirWordBits f
    let B := 2 * ops.length + (4 * wLen + 2) * qs.length + 12
    encSize (shamirWitnessTree qs f stepIdx xs) ≤ 2 ^ ops.length * (2 * B) := by
  intro ops wLen B
  let v := (ops.getD stepIdx (.lin 0)).var
  have hsum : (stepIdx + 1) + (ops.drop (stepIdx + 1)).length ≤ ops.length := by
    rw [List.length_drop]; dsimp only [ops]; omega
  have h0 := shamirWitnessAux_encSize_le qs f v (ops.drop (stepIdx + 1)) (stepIdx + 1) true xs
    hsum hxs_len hxs_mem
  have hpow : 2 ^ (ops.drop (stepIdx + 1)).length ≤ 2 ^ ops.length :=
    Nat.pow_le_pow_right (by decide) (List.length_drop ▸ Nat.sub_le _ _)
  have hmul := Nat.mul_le_mul_right (2 * B) hpow
  dsimp only [shamirWitnessTree]
  exact le_trans (Nat.le_add_right _ B) (le_trans h0 hmul)

end ShamirWitnessTree

/-! ## Section 4: Root Verifier and `tvQBF ∈ InBM_NEXP` -/

section ShamirNEXPVerifier

/-- Verify a binary `(y, tree)` pair for `tvQBF`, branching between `valQBFVerify` and `shamirBranch`. -/
def valShamirRootCheck (p : Val) : Val :=
  let yVal := valFst p
  let tree := valSnd p
  match valDecodeShamirQuery yVal with
  | .nil => .nil
  | .cons _ payload =>
      let info := valFst payload
      let qs := valFst (valSnd info)
      let f := valFst (valSnd (valSnd info))
      let params := valSnd (valSnd (valSnd info))
      let ops := valFst params
      let dU := valFst (valSnd params)
      let wLenU := valFst (valSnd (valSnd params))
      let m := valSnd (valSnd (valSnd params))
      let qrest := valSnd payload
      let isPoly := valFst qrest
      let stepIdx := valFst (valSnd qrest)
      let xs := valFst (valSnd (valSnd qrest))
      let coeffIdx := valFst (valSnd (valSnd (valSnd qrest)))
      let bitIdx := valSnd (valSnd (valSnd (valSnd qrest)))
      match isPoly with
      | .nil => valQBFVerify qs f tree
      | .cons _ _ =>
          let op0 := valListGetDN ops stepIdx (.cons .nil .nil)
          let vU := valOpVar op0
          let cv := .cons m (.cons ops (.cons dU (.cons wLenU (.cons qs (.cons vU f)))))
          let root := valTreeRec (fun _ => .nil) shamirLeaf shamirBranch tree cv
          match root with
          | .nil => .nil
          | .cons rMode p1 =>
              match p1 with
              | .nil => .nil
              | .cons rkU p2 =>
                  match p2 with
                  | .nil => .nil
                  | .cons rxs rres =>
                      valAnd (.cons rMode
                        (valAnd (.cons (valNatEq (.cons (valListLen rkU) (valNatSucc stepIdx)))
                          (valAnd (.cons (valNatListEq rxs xs)
                            (valListGetDN (valListGetDN rres coeffIdx .nil) bitIdx .nil))))))

/-- `valShamirRootCheck` is `ValPolyComp`. -/
theorem vp_valShamirRootCheck : ValPolyComp valShamirRootCheck := by
  have hdq := vp_comp vp_valDecodeShamirQuery vp_fst
  have hInner :=
    vp_let hdq (by
      have hpayload := vp_sndOf vp_fst
      have hinfo := vp_fstOf hpayload
      have hqs := vp_fstOf (vp_sndOf hinfo)
      have hf := vp_fstOf (vp_sndOf (vp_sndOf hinfo))
      have hparams := vp_sndOf (vp_sndOf (vp_sndOf hinfo))
      have hops := vp_fstOf hparams
      have hdU := vp_fstOf (vp_sndOf hparams)
      have hwLenU := vp_fstOf (vp_sndOf (vp_sndOf hparams))
      have hm := vp_sndOf (vp_sndOf (vp_sndOf hparams))
      have hqrest := vp_sndOf hpayload
      have hisPoly := vp_fstOf hqrest
      have hstepIdx := vp_fstOf (vp_sndOf hqrest)
      have hxs := vp_fstOf (vp_sndOf (vp_sndOf hqrest))
      have hcoeffIdx := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hqrest)))
      have hbitIdx := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hqrest)))
      have htree := vp_sndOf vp_snd
      have hqbf := vp_valQBFVerify hqs hf htree
      have hop0 := vp_map3 vp_valListGetDN hops hstepIdx (vp_const (.cons .nil .nil))
      have hvU := vp_comp vp_valOpVar hop0
      have hcv := vp_pair hm (vp_pair hops (vp_pair hdU (vp_pair hwLenU (vp_pair hqs (vp_pair hvU hf)))))
      have hroot :=
        vp_tree (vp_const .nil) vp_shamirLeaf vp_shamirBranch ⟨64, 2, by decide, shamirTree_node_bound⟩ htree hcv
      have hchkRoot :=
        vp_let hroot (by
          have hrMode := vp_fstOf vp_fst
          have hp1 := vp_sndOf vp_fst
          have hrkU := vp_fstOf hp1
          have hp2 := vp_sndOf hp1
          have hrxs := vp_fstOf hp2
          have hrres := vp_sndOf hp2
          have hsI' := vp_comp hstepIdx vp_snd
          have hxs' := vp_comp hxs vp_snd
          have hcI' := vp_comp hcoeffIdx vp_snd
          have hbI' := vp_comp hbitIdx vp_snd
          have hbit := vp_map3 vp_valListGetDN
            (vp_map3 vp_valListGetDN hrres hcI' (vp_const .nil)) hbI' (vp_const .nil)
          have hbody := vp_map2 vp_valAnd hrMode
            (vp_map2 vp_valAnd
              (vp_map2 vp_valNatEq (vp_comp vp_valListLen hrkU) (vp_comp vp_valNatSucc hsI'))
              (vp_map2 vp_valAnd (vp_valNatListEq hrxs hxs') hbit))
          exact vp_ite vp_fst (vp_ite hp1 (vp_ite hp2 hbody (vp_const .nil)) (vp_const .nil))
            (vp_const .nil))
      exact vp_ite vp_fst (vp_ite hisPoly hchkRoot hqbf) (vp_const .nil))
  refine valPolyComp_congr (fun a => ?_) hInner
  rcases a with _ | ⟨yVal, tree⟩
  · dsimp only [valShamirRootCheck, valFst, valSnd]
    rfl
  · dsimp only [valShamirRootCheck, valFst_cons, valSnd_cons]
    cases valDecodeShamirQuery yVal with
    | nil => rfl
    | cons _ payload =>
        dsimp only [valFst_cons, valSnd_cons]
        cases valFst (valSnd payload) with
        | nil => rfl
        | cons _ _ =>
            dsimp only [valFst_cons, valSnd_cons]
            cases valTreeRec (fun _ => .nil) shamirLeaf shamirBranch tree
                (.cons (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (valFst payload)))))))
                  (.cons (valFst (valSnd (valSnd (valSnd (valFst payload)))))
                    (.cons (valFst (valSnd (valSnd (valSnd (valSnd (valFst payload))))))
                      (.cons (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (valFst payload)))))))
                        (.cons (valFst (valSnd (valFst payload)))
                          (.cons (valOpVar (valListGetDN (valFst (valSnd (valSnd (valSnd (valFst payload)))))
                              (valFst (valSnd (valSnd payload))) (.cons .nil .nil)))
                            (valFst (valSnd (valSnd (valFst payload)))))))))) with
            | nil => rfl
            | cons rMode p1 =>
                dsimp only [valFst_cons, valSnd_cons]
                cases p1 with
                | nil => rfl
                | cons rkU p2 =>
                    dsimp only [valFst_cons, valSnd_cons]
                    cases p2 <;> rfl

/-- `valShamirRootCheck (wordToVal y, tree)` always evaluates to a canonical `boolToVal`. -/
theorem valShamirRootCheck_bool (y : Word) (tree : Val) :
    ∃ b : Bool, valShamirRootCheck (.cons (wordToVal y) tree) = boolToVal b := by
  dsimp only [valShamirRootCheck, valFst_cons, valSnd_cons]
  rw [valDecodeShamirQuery_word]
  cases hdec : SanthanamMA1LowerBound.decodeShamirQuery y with
  | none => exact ⟨false, rfl⟩
  | some Q =>
      dsimp only [optToVal, shamirDecodedToVal, valFst_cons, valSnd_cons]
      cases Q.isPoly with
      | false => exact valQBFVerify_eq_bool _ _ _
      | true =>
          rw [valShamirParams_eq]
          dsimp only [valFst_cons, valSnd_cons, boolToVal, valTrue]
          set ops := SanthanamMA1LowerBound.shamirOps Q.qs
          set e := SanthanamMA1LowerBound.shamirExp Q.f
          have hop0 : valListGetDN (listToVal shamirOpToVal ops) (natToVal Q.stepIdx) (.cons .nil .nil) =
              shamirOpToVal (ops.getD Q.stepIdx (.lin 0)) := by
            have h1 := valListGetDN_list shamirOpToVal ops Q.stepIdx (.lin 0)
            simpa [shamirOpToVal, natToVal_zero] using h1
          rw [hop0, valOpVar_eq]
          set v := (ops.getD Q.stepIdx (.lin 0)).var
          rcases shamirTreeRec_spec Q.qs Q.f v tree with hnil | ⟨mode, k, xs, res, _, _, _, heq, hres⟩
          · rw [hnil]; exact ⟨false, rfl⟩
          · rw [heq]; dsimp only
            cases mode with
            | false =>
                dsimp only [boolToVal]
                exact ⟨false, rfl⟩
            | true =>
                change res = listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e
                  (ops.drop k) Q.f (SanthanamMA1LowerBound.listToFinFun xs) v) at hres
                change ∃ b : Bool, valAnd (.cons valTrue (valAnd (.cons (valNatEq (.cons (valListLen (unaryVal k))
                    (valNatSucc (natToVal Q.stepIdx)))) (valAnd (.cons (valNatListEq (listToVal natToVal xs)
                      (listToVal natToVal Q.xs))
                    (valListGetDN (valListGetDN res (natToVal Q.coeffIdx) .nil)
                      (natToVal Q.bitIdx) .nil)))))) = boolToVal b
                have hgCoeff : ∀ cs : List Nat,
                    valListGetDN (listToVal natToVal cs) (natToVal Q.coeffIdx) .nil =
                      natToVal (cs.getD Q.coeffIdx 0) := fun cs => by
                  have h1 := valListGetDN_list natToVal cs Q.coeffIdx 0
                  simpa [natToVal_zero] using h1
                rw [hres, valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatEq_nat,
                  valNatListEq_list, hgCoeff, valListGetDN_natToVal_testBit,
                  show valTrue = boolToVal true from rfl,
                  valAnd_bool, valAnd_bool, valAnd_bool]
                exact ⟨_, rfl⟩

/-- Completeness of `valShamirRootCheck` using `qbfWitnessTree` or `shamirWitnessTree`. -/
theorem valShamirRootCheck_complete (y : Word) (hy : SanthanamMA1LowerBound.tvQBF y = true) :
    ∃ Q : SanthanamMA1LowerBound.ShamirQuery,
      SanthanamMA1LowerBound.decodeShamirQuery y = some Q ∧
      let tree := if Q.isPoly then shamirWitnessTree Q.qs Q.f Q.stepIdx Q.xs else qbfWitnessTree Q.qs []
      valShamirRootCheck (.cons (wordToVal y) tree) = valTrue := by
  dsimp only [SanthanamMA1LowerBound.tvQBF] at hy
  cases hdec : SanthanamMA1LowerBound.decodeShamirQuery y with
  | none => rw [hdec] at hy; cases hy
  | some Q =>
      rw [hdec] at hy
      dsimp only at hy
      refine ⟨Q, rfl, ?_⟩
      dsimp only
      have hvalid := (SanthanamMA1LowerBound.decodeShamirQuery_sound hdec).2.2
      dsimp only [valShamirRootCheck, valFst_cons, valSnd_cons]
      rw [valDecodeShamirQuery_word, hdec]
      dsimp only [optToVal, shamirDecodedToVal, valFst_cons, valSnd_cons]
      cases hp : Q.isPoly with
      | false =>
          rw [hp] at hy
          exact valQBFVerify_complete Q.qs Q.f (by simpa using hy)
      | true =>
          dsimp only [SanthanamMA1LowerBound.ShamirQuery.Valid] at hvalid
          rw [hp] at hy hvalid
          have hstep : Q.stepIdx < (SanthanamMA1LowerBound.shamirOps Q.qs).length := hvalid.2.2.1
          rw [valShamirParams_eq]
          dsimp only [valFst_cons, valSnd_cons, boolToVal, valTrue]
          set ops := SanthanamMA1LowerBound.shamirOps Q.qs
          set e := SanthanamMA1LowerBound.shamirExp Q.f
          have hop0 : valListGetDN (listToVal shamirOpToVal ops) (natToVal Q.stepIdx) (.cons .nil .nil) =
              shamirOpToVal (ops.getD Q.stepIdx (.lin 0)) := by
            have h1 := valListGetDN_list shamirOpToVal ops Q.stepIdx (.lin 0)
            simpa [shamirOpToVal, natToVal_zero] using h1
          rw [hop0, valOpVar_eq]
          have hev := shamirWitnessTree_eval Q.qs Q.f Q.stepIdx hstep Q.xs hvalid.1 hvalid.2.1
          dsimp only at hev
          simp only [hp, ↓reduceIte]
          dsimp only [ops, e]
          rw [hev]
          dsimp only
          have hbit : (((SanthanamMA1LowerBound.evalOpsGFPoly e (ops.drop (Q.stepIdx + 1)) Q.f
              (SanthanamMA1LowerBound.listToFinFun Q.xs) ((ops.getD Q.stepIdx (.lin 0)).var)).getD
              Q.coeffIdx 0).testBit Q.bitIdx) = true := by
            simpa [hp, ops, e] using hy
          have hgetCoeff : ∀ cs : List Nat,
              valListGetDN (listToVal natToVal cs) (natToVal Q.coeffIdx) .nil =
                natToVal (cs.getD Q.coeffIdx 0) := fun cs => by
            have h1 := valListGetDN_list natToVal cs Q.coeffIdx 0
            simpa [natToVal_zero] using h1
          rw [valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatEq_nat, decide_eq_true rfl,
            valNatListEq_list, decide_eq_true rfl, hgetCoeff, valListGetDN_natToVal_testBit, hbit]
          rfl

/-- Soundness of `valShamirRootCheck` for arbitrary tree witnesses `tree : Val`. -/
theorem valShamirRootCheck_sound (y : Word) (tree : Val)
    (h : valShamirRootCheck (.cons (wordToVal y) tree) = valTrue) :
    SanthanamMA1LowerBound.tvQBF y = true := by
  dsimp only [valShamirRootCheck, valFst_cons, valSnd_cons] at h
  rw [valDecodeShamirQuery_word] at h
  cases hdec : SanthanamMA1LowerBound.decodeShamirQuery y with
  | none => rw [hdec] at h; cases h
  | some Q =>
      rw [hdec] at h
      dsimp only [optToVal, shamirDecodedToVal, valFst_cons, valSnd_cons] at h
      dsimp only [SanthanamMA1LowerBound.tvQBF]
      rw [hdec]
      cases hp : Q.isPoly with
      | false =>
          rw [hp] at h
          dsimp only [boolToVal] at h
          simp only [hp]
          exact valQBFVerify_sound Q.qs Q.f tree h
      | true =>
          rw [hp, valShamirParams_eq] at h
          dsimp only [valFst_cons, valSnd_cons, boolToVal, valTrue] at h
          set ops := SanthanamMA1LowerBound.shamirOps Q.qs
          set e := SanthanamMA1LowerBound.shamirExp Q.f
          have hop0 : valListGetDN (listToVal shamirOpToVal ops) (natToVal Q.stepIdx) (.cons .nil .nil) =
              shamirOpToVal (ops.getD Q.stepIdx (.lin 0)) := by
            have h1 := valListGetDN_list shamirOpToVal ops Q.stepIdx (.lin 0)
            simpa [shamirOpToVal, natToVal_zero] using h1
          rw [hop0, valOpVar_eq] at h
          set v := (ops.getD Q.stepIdx (.lin 0)).var
          rcases shamirTreeRec_spec Q.qs Q.f v tree with hnil | ⟨mode, k, xs, res, _, _, _, heq, hres⟩
          · rw [hnil] at h; cases h
          · rw [heq] at h; dsimp only at h
            cases mode with
            | false =>
                dsimp only [boolToVal] at h
                cases h
            | true =>
                change res = listToVal natToVal (SanthanamMA1LowerBound.evalOpsGFPoly e
                  (ops.drop k) Q.f (SanthanamMA1LowerBound.listToFinFun xs) v) at hres
                change valAnd (.cons valTrue (valAnd (.cons (valNatEq (.cons (valListLen (unaryVal k))
                    (valNatSucc (natToVal Q.stepIdx)))) (valAnd (.cons (valNatListEq (listToVal natToVal xs)
                      (listToVal natToVal Q.xs))
                    (valListGetDN (valListGetDN res (natToVal Q.coeffIdx) .nil)
                      (natToVal Q.bitIdx) .nil)))))) = valTrue at h
                have hgetCoeff : ∀ cs : List Nat,
                    valListGetDN (listToVal natToVal cs) (natToVal Q.coeffIdx) .nil =
                      natToVal (cs.getD Q.coeffIdx 0) := fun cs => by
                  have h1 := valListGetDN_list natToVal cs Q.coeffIdx 0
                  simpa [natToVal_zero] using h1
                rw [hres, valListLen_eq, valSpineLen_unaryVal, valNatSucc_nat, valNatEq_nat,
                  valNatListEq_list, hgetCoeff, valListGetDN_natToVal_testBit,
                  show valTrue = boolToVal true from rfl,
                  valAnd_bool, valAnd_bool, valAnd_bool] at h
                have hb := boolToVal_inj h
                simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hb
                rw [hb.1, hb.2.1] at hb
                simpa [hp, ops, e, v] using hb.2.2

private theorem mass_le_encodeBody_length {n : Nat} (f : FiniteSearch.Formula n) :
    f.mass ≤ (SATCertificate.encodeBody f).length := by
  induction f with
  | var i =>
      simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody, SATCertificate.unary_length]
  | falsum => simp [FiniteSearch.Formula.mass, SATCertificate.encodeBody]
  | conj a b iha ihb =>
      simp only [FiniteSearch.Formula.mass, SATCertificate.encodeBody, List.length_append, List.length_cons,
        List.length_nil]
      omega
  | neg a iha =>
      simp only [FiniteSearch.Formula.mass, SATCertificate.encodeBody, List.length_append, List.length_cons,
        List.length_nil]
      omega

private theorem shamirHdrLen_bounds {qs : List Bool} (f : FiniteSearch.Formula qs.length) :
    6 ≤ SanthanamMA1LowerBound.shamirHdrLen f ∧
      4 * qs.length + 2 * f.mass + 6 ≤ SanthanamMA1LowerBound.shamirHdrLen f := by
  have h1 : 2 ≤ SanthanamMA1LowerBound.shamirBitIdxBits f := by
    have hge : 2 ≤ SanthanamMA1LowerBound.shamirWordBits f :=
      SanthanamMA1LowerBound.serretDeg_ge_two (SanthanamMA1LowerBound.shamirExp f)
    dsimp only [SanthanamMA1LowerBound.shamirBitIdxBits]
    by_contra hlt
    have hp : 2 ^ SanthanamMA1LowerBound.bitLen (SanthanamMA1LowerBound.shamirWordBits f) ≤ 2 ^ 1 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hlt2 := SanthanamMA1LowerBound.lt_two_pow_bitLen (SanthanamMA1LowerBound.shamirWordBits f)
    have h2 : SanthanamMA1LowerBound.shamirWordBits f < 2 :=
      lt_of_lt_of_le hlt2 (le_trans hp (by decide))
    omega
  have henc_len : (SelfReduciblePSPACE.encodeQBF qs f).length =
      2 * qs.length + 1 + (SATCertificate.encodeBody f).length := by
    dsimp only [SelfReduciblePSPACE.encodeQBF]
    rw [List.length_append, List.length_append, SATCertificate.unary_length]
    omega
  have hfw : (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)).length =
      4 * qs.length + 2 * (SATCertificate.encodeBody f).length + 3 := by
    rw [SanthanamMA1LowerBound.frameWord_length, henc_len]
    ring
  have hmass := mass_le_encodeBody_length f
  dsimp only [SanthanamMA1LowerBound.shamirHdrLen]
  rw [hfw]
  omega

private theorem shamirWordBits_le_of_hdr {qs : List Bool} (f : FiniteSearch.Formula qs.length) {N : Nat}
    (hN : SanthanamMA1LowerBound.shamirHdrLen f ≤ N) :
    SanthanamMA1LowerBound.shamirWordBits f ≤ 729 * (N + 1) ^ 9 := by
  have hbd := shamirHdrLen_bounds f
  have h6 : 6 ≤ N := by omega
  have hqs : qs.length ≤ N := by omega
  have hmass : f.mass ≤ N := by omega
  have hops : (SanthanamMA1LowerBound.shamirOps qs).length ≤ (N + 1) ^ 2 :=
    le_trans (SanthanamMA1LowerBound.shamirOps_length_le qs)
      (Nat.pow_le_pow_left (by omega) 2)
  have hub := SanthanamMA1LowerBound.serretExpFor_ub
    (3 * ((SanthanamMA1LowerBound.shamirOps qs).length * max 2 f.mass + 1))
  have hlt := Nat.lt_two_pow_self (n := SanthanamMA1LowerBound.shamirWordBits f)
  change SanthanamMA1LowerBound.shamirWordBits f < 2 ^ SanthanamMA1LowerBound.shamirWordBits f at hlt
  have harg : 3 * ((SanthanamMA1LowerBound.shamirOps qs).length * max 2 f.mass + 1) ≤ 9 * (N + 1) ^ 3 := by
    have hm2 : max 2 f.mass ≤ N + 1 := by omega
    have hmul : (SanthanamMA1LowerBound.shamirOps qs).length * max 2 f.mass ≤ (N + 1) ^ 2 * (N + 1) :=
      Nat.mul_le_mul hops hm2
    have h1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (by omega)
    nlinarith [show (N + 1) ^ 3 = (N + 1) ^ 2 * (N + 1) by ring]
  have hcube : (3 * ((SanthanamMA1LowerBound.shamirOps qs).length * max 2 f.mass + 1)) ^ 3 ≤
      729 * (N + 1) ^ 9 := by
    have hp := Nat.pow_le_pow_left harg 3
    have h7 : (9 * (N + 1) ^ 3) ^ 3 = 729 * (N + 1) ^ 9 := by ring
    omega
  change 2 ^ SanthanamMA1LowerBound.shamirWordBits f ≤
    max 4 ((3 * ((SanthanamMA1LowerBound.shamirOps qs).length * max 2 f.mass + 1)) ^ 3) at hub
  have h1lt : 1 ≤ (N + 1) ^ 9 := Nat.one_le_pow 9 (N + 1) (by omega)
  omega

/-- Combined `ValPolyComp` verifier unpacking `bmPairWord y (valToRPNWord tree)` and running `valShamirRootCheck`. -/
def valShamirPairVerify (w : Val) : Val :=
  let xy := PNP.KabanetsImpagliazzoBmEvalCore.valUnpairDelim w
  valShamirRootCheck (.cons (valFst xy) (valWordToVal (valSnd xy)))

/-- `valShamirPairVerify` is `ValPolyComp`. -/
theorem vp_valShamirPairVerify : ValPolyComp valShamirPairVerify := by
  have h := vp_let PNP.KabanetsImpagliazzoBmEvalCore.vp_valUnpairDelim
    (vp_comp vp_valShamirRootCheck
      (vp_pair (vp_fstOf vp_fst) (vp_comp vp_valWordToVal (vp_sndOf vp_fst))))
  exact valPolyComp_congr (fun _ => rfl) h

/-- Unconditional `tvQBF ∈ InBM_NEXP` via `valShamirPairVerify` and explicit RPN witness trees. -/
theorem tvQBF_inBM_NEXP : WilliamsBinaryInstantiation.InBM_NEXP SanthanamMA1LowerBound.tvQBF := by
  refine valPolyComp_with_witness_to_bm_nexp vp_valShamirPairVerify 4 SanthanamMA1LowerBound.tvQBF
    (fun y w => ?_) (fun y => ?_)
  · dsimp only [valShamirPairVerify]
    rw [PNP.KabanetsImpagliazzoBmEvalCore.valUnpairDelim_bmPairWord]
    dsimp only [valFst_cons, valSnd_cons]
    exact valShamirRootCheck_bool y (valWordToVal (wordToVal w))
  · constructor
    · intro hy
      obtain ⟨Q, hdec, hchk⟩ := valShamirRootCheck_complete y hy
      dsimp only at hchk
      let tree := if Q.isPoly then shamirWitnessTree Q.qs Q.f Q.stepIdx Q.xs else qbfWitnessTree Q.qs []
      let w := valToRPNWord tree
      have hhdr := (SanthanamMA1LowerBound.decodeShamirQuery_sound hdec).2.1
      have hvalid := (SanthanamMA1LowerBound.decodeShamirQuery_sound hdec).2.2
      dsimp only [SanthanamMA1LowerBound.ShamirQuery.Valid] at hvalid
      have hbd := shamirHdrLen_bounds Q.f
      have h6 : 6 ≤ y.length := by omega
      have hqs : Q.qs.length ≤ y.length := by omega
      have hw_len : w.length < 2 ^ ((y.length + 1) ^ 4) := by
        have hrpn := valToRPNWord_length_le tree
        have hpow_le : ∀ n : Nat, n ≤ 2 ^ n := fun n => Nat.le_of_lt (Nat.lt_two_pow_self)
        cases hp : Q.isPoly with
        | false =>
            have htree : tree = qbfWitnessTree Q.qs [] := by simp [tree, hp]
            have hrpn' : w.length ≤ 2 * encSize (qbfWitnessTree Q.qs []) := by
              simpa [w, htree] using hrpn
            have hqbf := qbfWitnessTree_encSize_le Q.qs []
            simp only [List.length_nil, Nat.add_zero] at hqbf
            have henc : encSize (qbfWitnessTree Q.qs []) ≤ 2 ^ (y.length + 1) * (4 * y.length + 8) :=
              le_trans hqbf (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by omega))
            have h4 : 2 * (2 ^ (y.length + 1) * (4 * y.length + 8)) ≤ 2 ^ (5 * y.length + 10) := by
              apply le_of_lt
              calc 2 * (2 ^ (y.length + 1) * (4 * y.length + 8))
                  < 2 ^ (y.length + 2) * 2 ^ (4 * y.length + 8) := by
                      have hlt4 := Nat.lt_two_pow_self (n := 4 * y.length + 8)
                      have hpos := Nat.pow_pos (a := 2) (n := y.length + 1) (by decide)
                      nlinarith [show 2 ^ (y.length + 2) = 2 * 2 ^ (y.length + 1) by rw [Nat.pow_succ]; ring]
                _ = 2 ^ (5 * y.length + 10) := by
                    rw [← Nat.pow_add, show (y.length + 2) + (4 * y.length + 8) = 5 * y.length + 10 by ring]
            have h49 : 49 ≤ (y.length + 1) ^ 2 := by nlinarith
            have hexp : 5 * y.length + 10 < (y.length + 1) ^ 4 := by
              nlinarith [h49, show (y.length + 1) ^ 4 = (y.length + 1) ^ 2 * (y.length + 1) ^ 2 by ring]
            exact lt_of_le_of_lt (le_trans hrpn' (le_trans (Nat.mul_le_mul_left 2 henc) h4))
              (Nat.pow_lt_pow_right (by decide) hexp)
        | true =>
            have htree : tree = shamirWitnessTree Q.qs Q.f Q.stepIdx Q.xs := by simp [tree, hp]
            have hrpn' : w.length ≤ 2 * encSize (shamirWitnessTree Q.qs Q.f Q.stepIdx Q.xs) := by
              simpa [w, htree] using hrpn
            rw [hp] at hvalid
            set ops := SanthanamMA1LowerBound.shamirOps Q.qs
            set wLen := SanthanamMA1LowerBound.shamirWordBits Q.f
            set B := 2 * ops.length + (4 * wLen + 2) * Q.qs.length + 12
            have hsh : encSize (shamirWitnessTree Q.qs Q.f Q.stepIdx Q.xs) ≤ 2 ^ ops.length * (2 * B) := by
              simpa [ops, wLen, B] using
                shamirWitnessTree_encSize_le Q.qs Q.f Q.stepIdx hvalid.2.2.1 Q.xs hvalid.1 hvalid.2.1
            have hops : ops.length ≤ (y.length + 1) ^ 2 :=
              le_trans (SanthanamMA1LowerBound.shamirOps_length_le Q.qs)
                (Nat.pow_le_pow_left (by omega) 2)
            have hwLen : wLen ≤ 729 * (y.length + 1) ^ 9 := shamirWordBits_le_of_hdr Q.f hhdr
            have hB : B ≤ 3000 * (y.length + 1) ^ 10 := by
              have h1 : 1 ≤ (y.length + 1) ^ 10 := Nat.one_le_pow 10 (y.length + 1) (by omega)
              have h2 : (y.length + 1) ^ 2 ≤ (y.length + 1) ^ 10 :=
                Nat.pow_le_pow_right (by omega) (by decide)
              have h3 : (4 * wLen + 2) * Q.qs.length ≤ 2920 * (y.length + 1) ^ 10 := by
                have ha : 4 * wLen + 2 ≤ 2920 * (y.length + 1) ^ 9 := by
                  have h9 : 1 ≤ (y.length + 1) ^ 9 := Nat.one_le_pow 9 (y.length + 1) (by omega)
                  omega
                have hb : Q.qs.length ≤ y.length + 1 := by omega
                calc (4 * wLen + 2) * Q.qs.length
                    ≤ (2920 * (y.length + 1) ^ 9) * (y.length + 1) := Nat.mul_le_mul ha hb
                  _ = 2920 * (y.length + 1) ^ 10 := by rw [Nat.mul_assoc, ← Nat.pow_succ]
              dsimp only [B]; omega
            have hpow10 : (y.length + 1) ^ 10 ≤ 2 ^ (10 * (y.length + 1)) := by
              have h1 := hpow_le (y.length + 1)
              calc (y.length + 1) ^ 10 ≤ (2 ^ (y.length + 1)) ^ 10 := Nat.pow_le_pow_left h1 10
                _ = 2 ^ (10 * (y.length + 1)) := by rw [← Nat.pow_mul]; ring_nf
            have h4B : 4 * B < 2 ^ (10 * y.length + 24) := by
              have h3000 : 4 * 3000 < 2 ^ 14 := by decide
              calc 4 * B ≤ 4 * 3000 * (y.length + 1) ^ 10 := by omega
                _ < 2 ^ 14 * 2 ^ (10 * (y.length + 1)) := by
                    have hp2 := Nat.one_le_pow (10 * (y.length + 1)) 2 (by decide)
                    nlinarith [hpow10]
                _ = 2 ^ (10 * y.length + 24) := by rw [← Nat.pow_add]; ring_nf
            have hops_pow : 2 ^ ops.length ≤ 2 ^ ((y.length + 1) ^ 2) :=
              Nat.pow_le_pow_right (by decide) hops
            have hw_bound : w.length < 2 ^ ((y.length + 1) ^ 2 + 10 * y.length + 24) := by
              calc w.length
                  ≤ 2 * encSize (shamirWitnessTree Q.qs Q.f Q.stepIdx Q.xs) := hrpn'
                _ ≤ 2 * (2 ^ ops.length * (2 * B)) := Nat.mul_le_mul_left 2 hsh
                _ = 2 ^ ops.length * (4 * B) := by ring
                _ < 2 ^ ((y.length + 1) ^ 2) * 2 ^ (10 * y.length + 24) := by
                    have hpos : 0 < 2 ^ ops.length := Nat.pow_pos (by decide)
                    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h4B hpos)
                      (Nat.mul_le_mul_right (2 ^ (10 * y.length + 24)) hops_pow)
                _ = 2 ^ ((y.length + 1) ^ 2 + 10 * y.length + 24) := by rw [← Nat.pow_add, Nat.add_assoc]
            have h49 : 49 ≤ (y.length + 1) ^ 2 := by nlinarith
            have hexp : (y.length + 1) ^ 2 + 10 * y.length + 24 < (y.length + 1) ^ 4 := by
              nlinarith [h49, show (y.length + 1) ^ 4 = (y.length + 1) ^ 2 * (y.length + 1) ^ 2 by ring]
            exact lt_of_lt_of_le hw_bound (Nat.pow_le_pow_right (by decide) (by omega))
      refine ⟨w, hw_len, ?_⟩
      dsimp only [valShamirPairVerify]
      rw [PNP.KabanetsImpagliazzoBmEvalCore.valUnpairDelim_bmPairWord]
      dsimp only [valFst_cons, valSnd_cons, w]
      rw [valWordToVal_rpn]
      exact hchk
    · rintro ⟨w, _, hw⟩
      dsimp only [valShamirPairVerify] at hw
      rw [PNP.KabanetsImpagliazzoBmEvalCore.valUnpairDelim_bmPairWord] at hw
      dsimp only [valFst_cons, valSnd_cons] at hw
      exact valShamirRootCheck_sound y (valWordToVal (wordToVal w)) hw

end ShamirNEXPVerifier

end PNP.KabanetsImpagliazzoShamirNEXP
