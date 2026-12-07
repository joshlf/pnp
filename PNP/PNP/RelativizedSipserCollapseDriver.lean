import PNP.RelativizedSipserCollapseCore

/-!
# Relativized `d`-Layer Inductive Håstad Switching Driver

Completes the arbitrary-depth (`d`-layer) inductive Håstad switching construction on top of
`PNP.RelativizedSipserCollapseCore`:
- Carries a uniform `SipserStageState` invariant across rounds `r = 0 .. d` (`1 ≤ d`),
  simultaneously collapsing inner Sipser quantifier layers, `Σ^b_{r+1}(α)` / `Π^b_{r+1}(α)`
  formula tasks, and `sigmaOracle` calls (`SigLookup`), while preserving exponential row-chunk
  surplus `2 ^ (3 * m) ≤ B_d`.
- Exports `sipser_kpt_collapse` (covering every `d : Nat`, both `d = 0` and `d ≥ 1`, for KPT
  student separation `S^i_2(α) ⊊ T^i_2(α)`) and `sipser_forms_collapse` (covering `d ≥ 1`, for
  bounded-collection separation `T^i_2(α) ⊊ S^{i+1}_2(α)`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedSipserCollapseDriver

open PNP.PV1BoundedArithmetic
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra
open PNP.BussHierarchyWitnessing
open PNP.BussHierarchyBBAndMax
open PNP.RelativizedHastadSwitchingCore
open PNP.RelativizedSipserCollapseCore

private def collectCallsAny : {lvl k : Nat} →
    RelOraclePV1Func_i lvl k → PolyBound → List (SigmaCallTask (lvl - 1))
  | 0, _, _, _ => []
  | _ + 1, _, f, P => collectSigmaCalls f P

private theorem sigSpecOK_base_aux {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat) :
    ∀ {lvl k : Nat} (f : RelOraclePV1Func_i lvl k) (_hlvl : lvl = 0)
      (sig : SigLookup D lvl) (L : Nat), SigSpecOK dec S sig f L
  | _, _, .zero _, _, _, _ | _, _, .proj _, _, _, _ | _, _, .s0, _, _, _
  | _, _, .s1, _, _, _ | _, _, .half, _, _, _ | _, _, .smash, _, _, _
  | _, _, .cond, _, _, _ | _, _, .eqB, _, _, _ | _, _, .leB, _, _, _
  | _, _, .oracle, _, _, _ => by simp [SigSpecOK]
  | _, _, .comp g hs, hlvl, sig, L => by
      dsimp only [SigSpecOK]
      exact ⟨sigSpecOK_base_aux dec S g hlvl sig _,
        fun j => sigSpecOK_base_aux dec S (hs j) hlvl sig L⟩
  | _, _, .lrn b s0 s1 bd, hlvl, sig, L => by
      dsimp only [SigSpecOK]
      exact ⟨sigSpecOK_base_aux dec S b hlvl sig L,
        sigSpecOK_base_aux dec S bd hlvl sig L,
        sigSpecOK_base_aux dec S s0 hlvl sig _,
        sigSpecOK_base_aux dec S s1 hlvl sig _⟩
  | _, _, .sigmaOracle _ _, hlvl, _, _ => by cases hlvl

private theorem sigSpecOK_base {D : Nat} (dec : Nat → Option (Sum Bool (Fin D))) (S : Nat)
    {k : Nat} (f : RelOraclePV1Func_i 0 k) (L : Nat) : SigSpecOK dec S .base f L :=
  sigSpecOK_base_aux dec S f rfl .base L

/-- Correctness specification for Stage-`r` collapsed `sigmaOracle` lookup `sig`. -/
def SigSpecAt (d m rowCount : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) (B : Nat) :
    (r : Nat) → (Nat → Option (Sum Bool (Fin (outerBox d m rowCount r * B)))) →
    SigLookup (outerBox d m rowCount r * B) r → Prop
  | 0, _, _ => True
  | r0 + 1, dec, sig' =>
      ∀ hr : r0 < d,
        ∀ sc ∈ sigmaCallsAbove d topOPVs forms r0 hr,
        ∀ xs bval,
          maxBitLen xs ≤ sc.inMaxBLPoly.eval m →
          bval < 2 ^ ((relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m)) →
          (sig'.get sc.pred xs bval).height ≤
            (stageSwitchPoly d topOPVs forms r0 hr).eval m ∧
          ∀ y : Fin (outerBox d m rowCount (r0 + 1) * B) → Bool,
            (sig'.get sc.pred xs bval).eval y =
              decide (∃ w ≤ bval, evalRelOPV1_i (refOracle dec y) sc.pred (consEnv w xs) ≠ 0)

private theorem sigSpecAt_to_sigmaCallSat {d m rowCount B r0 : Nat} (hr' : r0 < d)
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (dec : Nat → Option (Sum Bool (Fin (outerBox d m rowCount (r0 + 1) * B))))
    (sig : SigLookup (outerBox d m rowCount (r0 + 1) * B) (r0 + 1))
    (hsp : SigSpecAt d m rowCount topOPVs forms B (r0 + 1) dec sig)
    (sc0 : SigmaCallTask r0) (hsc : sc0 ∈ sigmaCallsAbove d topOPVs forms r0 hr') :
    SigmaCallSat dec ((stagePrevDepthPoly d topOPVs forms (r0 + 1)).eval m) sig sc0 m := by
  intro xs bval hxs hbv
  obtain ⟨hh, hev⟩ := hsp hr' sc0 hsc xs bval hxs hbv
  have hleS := stageSwitchPoly_le_stagePrevDepthPoly d topOPVs forms (r0 + 1) r0 hr'
    (Nat.lt_succ_self r0) m
  exact ⟨Nat.le_trans hh hleS, hev⟩

private theorem stage_sigSpecOK {d m rowCount B : Nat}
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    ∀ (r : Nat), r ≤ d →
      ∀ (dec : Nat → Option (Sum Bool (Fin (outerBox d m rowCount r * B))))
        (sig : SigLookup (outerBox d m rowCount r * B) r),
        SigSpecAt d m rowCount topOPVs forms B r dec sig →
        ∀ {k : Nat} (f : RelOraclePV1Func_i r k) (P : PolyBound),
          (∀ (_ : 0 < r) (hr' : r - 1 < d),
            ∀ sc ∈ collectCallsAny f P, sc ∈ sigmaCallsAbove d topOPVs forms (r - 1) hr') →
          SigSpecOK dec ((stagePrevDepthPoly d topOPVs forms r).eval m) sig f (P.eval m)
  | 0, _, dec, .base, _, _, f, P, _ => sigSpecOK_base dec _ f (P.eval m)
  | r0 + 1, hrd, dec, sig, hsp, _, f, P, hcol =>
      sigSpecOK_of_collectSigmaCalls dec _ sig f P m fun sc hsc =>
        sigSpecAt_to_sigmaCallSat (by omega) topOPVs forms dec sig hsp sc
          (hcol (Nat.succ_pos r0) (by omega) sc hsc)

private theorem collectCallsAny_mem_prev_of_sc {d : Nat}
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    ∀ {r : Nat} (_h0 : 0 < r) (hr : r < d) (hr' : r - 1 < d)
      (sc' : SigmaCallTask r), sc' ∈ sigmaCallsAbove d topOPVs forms r hr →
      ∀ (P : PolyBound) (sc0 : SigmaCallTask (r - 1)),
        sc0 ∈ collectCallsAny sc'.pred P →
        P = (sigmaCallToPredTask sc').inMaxBLPoly →
        sc0 ∈ sigmaCallsAbove d topOPVs forms (r - 1) hr'
  | 0, h0, _, _, _, _, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | r0 + 1, _, hr, _, sc', hsc', _, sc0, hmem, rfl => by
      dsimp only [collectCallsAny] at hmem
      have hunf : sigmaCallsAbove d topOPVs forms r0 (by omega) =
          (sigmaCallsAbove d topOPVs forms (r0 + 1) hr).flatMap
            (fun sc1 => let t1 := sigmaCallToPredTask sc1; collectSigmaCalls t1.fn t1.inMaxBLPoly) ++
          (forms (r0 + 1) hr).flatMap
            (fun ft1 => let t1 := formTaskToCheckTask ft1; collectSigmaCalls t1.fn t1.inMaxBLPoly) := by
        rw [sigmaCallsAbove]
        simp only [hr, ↓reduceDIte]
      change sc0 ∈ sigmaCallsAbove d topOPVs forms r0 (by omega)
      rw [hunf]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨sc', hsc', hmem⟩)

private theorem collectCallsAny_mem_prev_of_ft {d : Nat}
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    ∀ {r : Nat} (_h0 : 0 < r) (hr : r < d) (hr' : r - 1 < d)
      (ft : FormTask (r + 1)), ft ∈ forms r hr →
      ∀ (sc0 : SigmaCallTask (r - 1)),
        sc0 ∈ collectCallsAny (formTaskToCheckTask ft).fn (formTaskToCheckTask ft).inMaxBLPoly →
        sc0 ∈ sigmaCallsAbove d topOPVs forms (r - 1) hr'
  | 0, h0, _, _, _, _, _, _ => absurd h0 (Nat.lt_irrefl 0)
  | r0 + 1, _, hr, _, ft, hft, sc0, hmem => by
      dsimp only [collectCallsAny] at hmem
      have hunf : sigmaCallsAbove d topOPVs forms r0 (by omega) =
          (sigmaCallsAbove d topOPVs forms (r0 + 1) hr).flatMap
            (fun sc1 => let t1 := sigmaCallToPredTask sc1; collectSigmaCalls t1.fn t1.inMaxBLPoly) ++
          (forms (r0 + 1) hr).flatMap
            (fun ft1 => let t1 := formTaskToCheckTask ft1; collectSigmaCalls t1.fn t1.inMaxBLPoly) := by
        rw [sigmaCallsAbove]
        simp only [hr, ↓reduceDIte]
      change sc0 ∈ sigmaCallsAbove d topOPVs forms r0 (by omega)
      rw [hunf]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨ft, hft, hmem⟩)

/-- Layer fanout of the thinned coordinate at Stage `r` (`0 ≤ r ≤ d`): `sipserInnerFan m (d - 1)`
at `r = 0`, `sipserInnerFan m (d - r)` for `0 < r < d`, and `2 ^ (4 * m)` at `r = d`. -/
def stageThinnedFan (d m r : Nat) : Nat :=
  if r = 0 then sipserInnerFan m (d - 1)
  else parentFan d m (r - 1)

/-- Positivity of `stageThinnedFan`. -/
theorem stageThinnedFan_pos (d m r : Nat) : 0 < stageThinnedFan d m r := by
  dsimp only [stageThinnedFan]
  split_ifs
  · exact sipserInnerFan_pos _ _
  · exact parentFan_pos d m (r - 1)

/-- Equality `stageThinnedFan d m (r + 1) = parentFan d m r`. -/
@[simp] theorem stageThinnedFan_succ (d m r : Nat) :
    stageThinnedFan d m (r + 1) = parentFan d m r := by
  dsimp only [stageThinnedFan]
  have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
  simp [hne]

/-- Pack the prefix of `L : List Nat` into `Fin (outerBox d m rowCount r)` at Stage `r ≤ d`. -/
def stageOuterPack (d m rowCount : Nat) (hR : 0 < rowCount) (r : Nat) (L : List Nat) :
    Fin (outerBox d m rowCount r) :=
  if hlt : r < d then
    Fin.cast (by dsimp only [outerBox]; simp [hlt])
      (packSipserPrefixList rowCount m hR (d - 1 - r) L)
  else
    Fin.cast (by dsimp only [outerBox]; simp [hlt])
      ⟨L.getD 0 0 % rowCount, Nat.mod_lt _ hR⟩

/-- Extract the active thinned coordinate from `L : List Nat` at Stage `r ≤ d`. -/
def stageCoordAt (d m r : Nat) (L : List Nat) : Fin (stageThinnedFan d m r) :=
  ⟨L.getD (d - r + 1) 0 % stageThinnedFan d m r, Nat.mod_lt _ (stageThinnedFan_pos d m r)⟩

/-- Validity predicate for prefixes of length `k + 2` generated by `runSipserPrefix 0 k true m`. -/
def ValidPrefix (m rowCount k : Nat) (row : Fin rowCount) (col : Fin (2 ^ (4 * m)))
    (L : List Nat) : Prop :=
  L.length = k + 2 ∧ L.getD 0 0 = row.1 ∧ L.getD 1 0 = col.1 ∧
    ∀ j : Fin k, L.getD (j.1 + 2) 0 < sipserInnerFan m j.1

private theorem validPrefix_init {m rowCount : Nat} (row : Fin rowCount) (col : Fin (2 ^ (4 * m))) :
    ValidPrefix m rowCount 0 row col [row.1, col.1] :=
  ⟨rfl, rfl, rfl, fun j => Fin.elim0 j⟩

private theorem validPrefix_snoc {m rowCount k : Nat} {row : Fin rowCount}
    {col : Fin (2 ^ (4 * m))} {L : List Nat} (hv : ValidPrefix m rowCount k row col L)
    (z : Fin (sipserInnerFan m k)) :
    ValidPrefix m rowCount (k + 1) row col (L ++ [z.1]) := by
  rcases hv with ⟨hlen, h0, h1, hzs⟩
  refine ⟨by rw [List.length_append, List.length_singleton, hlen], ?_, ?_, ?_⟩
  · simp only [List.getD, List.getElem?_append_left (by omega : 0 < L.length)]; exact h0
  · simp only [List.getD, List.getElem?_append_left (by omega : 1 < L.length)]; exact h1
  · intro j
    by_cases hj : j.1 < k
    · simp only [List.getD, List.getElem?_append_left (by omega : j.1 + 2 < L.length)]
      exact hzs ⟨j.1, hj⟩
    · have hjk : j.1 = k := by omega
      have hidx : j.1 + 2 = L.length := by omega
      simp only [List.getD, hidx, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      rw [hjk]
      exact z.2

/-- Congruence for `runSipserPrefix` restricted to `ValidPrefix` coordinate lists. -/
theorem runSipserPrefix_valid_congr (rowCount m : Nat) (row : Fin rowCount)
    (col : Fin (2 ^ (4 * m))) :
    ∀ (rem nextIdx : Nat) (isAll : Bool) (L : List Nat),
      ValidPrefix m rowCount nextIdx row col L →
      ∀ (f₁ f₂ : List Nat → Bool),
        (∀ full, ValidPrefix m rowCount (nextIdx + rem) row col full → f₁ full = f₂ full) →
        runSipserPrefix nextIdx rem isAll m L f₁ = runSipserPrefix nextIdx rem isAll m L f₂
  | 0, _, _, _, hv, f₁, f₂, hf => hf _ hv
  | rem + 1, nextIdx, isAll, L, hv, f₁, f₂, hf => by
      dsimp only [runSipserPrefix]
      have hstep : ∀ z : Fin (sipserInnerFan m nextIdx),
          runSipserPrefix (nextIdx + 1) rem (!isAll) m (L ++ [z.1]) f₁ =
            runSipserPrefix (nextIdx + 1) rem (!isAll) m (L ++ [z.1]) f₂ := by
        intro z
        apply runSipserPrefix_valid_congr rowCount m row col rem (nextIdx + 1) (!isAll)
          (L ++ [z.1]) (validPrefix_snoc hv z) f₁ f₂
        intro full hfull
        apply hf full
        simpa only [Nat.add_assoc, Nat.add_comm 1 rem] using hfull
      cases isAll
      · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1; funext z; exact hstep z
      · simp only [↓reduceIte]; congr 1; funext z; exact hstep z

private theorem stageOuterPack_append_eq {d m rowCount r : Nat} (hR : 0 < rowCount) (hr : r < d)
    {row : Fin rowCount} {col : Fin (2 ^ (4 * m))} {L : List Nat}
    (hv : ValidPrefix m rowCount (d - (r + 1)) row col L) (z : Nat) :
    (Fin.cast (outerBox_eq_mul_parentFan hr)
        (stageOuterPack d m rowCount hR r (L ++ [z]))).1 =
      (joinBlockIdx (stageOuterPack d m rowCount hR (r + 1) L)
        (Fin.cast (stageThinnedFan_succ d m r)
          (stageCoordAt d m (r + 1) L))).1 := by
  have hlen : L.length = (d - 1 - r) + 2 := by have := hv.1; omega
  dsimp only [stageOuterPack, stageCoordAt, joinBlockIdx]
  simp only [Fin.val_cast, hr, ↓reduceDIte]
  have hpk := congrArg Fin.val
    (packSipserPrefixList_append_k rowCount m hR (d - 1 - r) L z (by have := hv.1; omega))
  rw [hpk]
  by_cases h1 : r + 1 < d
  · simp only [h1, ↓reduceDIte, Fin.val_cast]
    have hidx : d - 1 - r = (d - 1 - (r + 1)) + 1 := by omega
    have hfan : parentFan d m r = sipserInnerFan m (d - 1 - (r + 1)) := by
      dsimp only [parentFan]; simp [h1, show d - 2 - r = d - 1 - (r + 1) by omega]
    have hstf : stageThinnedFan d m (r + 1) = sipserInnerFan m (d - 1 - (r + 1)) := by
      rw [stageThinnedFan_succ]; exact hfan
    have hpos : (d - (r + 1) + 1) = (d - 1 - (r + 1)) + 2 := by omega
    have hpack_eq : (packSipserPrefixList rowCount m hR (d - 1 - r) L).1 =
        (packSipserPrefixList rowCount m hR (d - 1 - (r + 1)) L).1 *
          sipserInnerFan m (d - 1 - (r + 1)) +
          L.getD (d - (r + 1) + 1) 0 % sipserInnerFan m (d - 1 - (r + 1)) := by
      have hh : (packSipserPrefixList rowCount m hR (d - 1 - r) L).1 =
          (packSipserPrefixList rowCount m hR ((d - 1 - (r + 1)) + 1) L).1 := by
        rw [hidx]
      rw [hh]
      dsimp only [packSipserPrefixList, joinBlockIdx]
      rw [← hpos]
    rw [hpack_eq, hfan, hstf]
  · simp only [h1, ↓reduceDIte, Fin.val_cast]
    have hd0 : d - 1 - r = 0 := by omega
    have hfan : parentFan d m r = 2 ^ (4 * m) := by dsimp only [parentFan]; simp [h1]
    have hstf : stageThinnedFan d m (r + 1) = 2 ^ (4 * m) := by
      rw [stageThinnedFan_succ]; exact hfan
    have hpos : d - (r + 1) + 1 = 1 := by omega
    have hh : (packSipserPrefixList rowCount m hR (d - 1 - r) L).1 =
        (packSipserPrefixList rowCount m hR 0 L).1 := by
      rw [hd0]
    rw [hh]
    dsimp only [packSipserPrefixList, joinBlockIdx]
    rw [hpos, hfan, hstf]

private theorem stageCoordAt_append_eq {d m rowCount r : Nat} (hr : r < d)
    {row : Fin rowCount} {col : Fin (2 ^ (4 * m))} {L : List Nat}
    (hv : ValidPrefix m rowCount (d - (r + 1)) row col L)
    (z : Fin (sipserInnerFan m (d - (r + 1)))) :
    (stageCoordAt d m r (L ++ [z.1])).1 = z.1 := by
  have hlen : L.length = d - r + 1 := by
    have := hv.1; omega
  dsimp only [stageCoordAt]
  have hget : (L ++ [z.1]).getD (d - r + 1) 0 = z.1 := by
    simp only [List.getD, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  rw [hget]
  apply Nat.mod_eq_of_lt
  by_cases hr0 : r = 0
  · subst hr0
    dsimp only [stageThinnedFan]
    simp only [↓reduceIte, show d - 0 - 1 = d - 1 by omega] at z ⊢
    exact z.2
  · dsimp only [stageThinnedFan, parentFan]
    simp only [hr0, ↓reduceIte]
    by_cases h1 : r < d
    · have : (r - 1) + 1 < d := by omega
      simp only [this, ↓reduceIte]
      have hidx : d - 2 - (r - 1) = d - (r + 1) := by omega
      rw [hidx]; exact z.2
    · omega

/-- Stage-`r` tail predicate evaluated after the outer `d - r` Sipser layers. -/
def stageTailFn (d m rowCount r B : Nat) (hR : 0 < rowCount)
    (survEmbed : Fin (outerBox d m rowCount r) → Fin B → Fin (stageThinnedFan d m r))
    (y : Fin (outerBox d m rowCount r * B) → Bool) (L : List Nat) : Bool :=
  let p := stageOuterPack d m rowCount hR r L
  let z := stageCoordAt d m r L
  match (List.finRange B).find? (fun pos => decide (survEmbed p pos = z)) with
  | some pos => y (joinBlockIdx p pos)
  | none => decide ((d - r) % 2 = 1)

/-- Full `d`-layer inductive Håstad switching state carried from `r = 0` to `r = d`. -/
structure SipserStageState (d m rowCount : Nat) (hR : 0 < rowCount) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) (r : Nat) where
  -- Surviving block width at Stage `r`.
  B : Nat
  -- Positivity of `B`.
  hBpos : 0 < B
  -- Inductive lower bound on `B`.
  hBbound :
    (r = 0 → B = sipserInnerFan m (d - 1)) ∧
    (∀ (_h0 : 0 < r) (hr : r - 1 < d),
      parentFan d m (r - 1) / (2 * (32 * (stageWidthPoly d topOPVs forms (r - 1) hr).eval m + 1)) + 1 ≤ B)
  -- Stage-`r` reference oracle decoder.
  dec : Nat → Option (Sum Bool (Fin (outerBox d m rowCount r * B)))
  -- Stage-`r` collapsed `sigmaOracle` lookup table.
  sig : SigLookup (outerBox d m rowCount r * B) r
  -- Correctness of `sig` on all `sigmaCallsAbove` at level `r - 1` (`r > 0`).
  hSigSpec : SigSpecAt d m rowCount topOPVs forms B r dec sig
  -- Collapsed `FormTask` decision trees from prior rounds `l < r`.
  formTrees :
    ∀ (l : Nat) (hl : l < d), l < r →
      (ft : FormTask (l + 1)) → ft ∈ forms l hl →
      (ρ : Fin ft.ctx → Nat) → maxBitLen ρ ≤ ft.inMaxBLPoly.eval m →
      BlockDT (outerBox d m rowCount r * B) Bool
  -- Height and `RelSat` specification of `formTrees`.
  hFormSpec :
    ∀ (l : Nat) (hl : l < d) (hlt : l < r) (ft : FormTask (l + 1)) (hft : ft ∈ forms l hl)
      (ρ : Fin ft.ctx → Nat) (hρ : maxBitLen ρ ≤ ft.inMaxBLPoly.eval m),
      (formTrees l hl hlt ft hft ρ hρ).height ≤ (stageSwitchPoly d topOPVs forms l hl).eval m ∧
      ∀ y : Fin (outerBox d m rowCount r * B) → Bool,
        ((formTrees l hl hlt ft hft ρ hρ).eval y = true ↔
          RelSat (refOracle dec y) ρ ft.form)
  -- Surviving index selection `Fin B → Fin (stageThinnedFan d m r)` per outer block.
  survEmbed : Fin (outerBox d m rowCount r) → Fin B → Fin (stageThinnedFan d m r)
  -- Injectivity of `survEmbed p` for every outer block `p`.
  hSurvInj : ∀ p, Function.Injective (survEmbed p)
  -- Exact bridge between `evalSipserSubGate` and `runSipserPrefix 0 (d - r)` via `stageTailFn`.
  hSipserBridge :
    ∀ (y : Fin (outerBox d m rowCount r * B) → Bool)
      (row : Fin rowCount) (col : Fin (2 ^ (4 * m))),
      evalSipserSubGate (refOracle dec y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
        runSipserPrefix 0 (d - r) true m [row.1, col.1]
          (stageTailFn d m rowCount r B hR survEmbed y)

/-- At layer `d ≥ 1`, coordinate `d + 1` of `sipserDimFan` has size `sipserInnerFan m (d - 1)`. -/
private theorem sipserDimFan_last_eq (d m rowCount : Nat) (hd : 1 ≤ d)
    (hlt : d + 1 < d + 2 := by omega) :
    sipserDimFan d m rowCount ⟨d + 1, hlt⟩ = sipserInnerFan m (d - 1) := by
  obtain ⟨d0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rfl

/-- Initial Stage-`0` state (`1 ≤ d`, `1 ≤ m`) before any Håstad switching rounds. -/
def stageInit (d m rowCount : Nat) (hd : 1 ≤ d) (hm : 1 ≤ m) (hR : 0 < rowCount)
    (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1))) :
    SipserStageState d m rowCount hR topOPVs forms 0 :=
  let B0 := sipserInnerFan m (d - 1)
  let surv0 : Fin (outerBox d m rowCount 0) → Fin B0 → Fin (stageThinnedFan d m 0) :=
    fun _ pos => Fin.cast (by simp [stageThinnedFan, B0]) pos
  let decStep0 : (∀ j : Fin (d + 2), Fin (sipserDimFan d m rowCount j)) →
      Sum Bool (Fin (outerBox d m rowCount 0 * B0)) := fun v =>
    let L := (List.finRange (d + 2)).map fun j => (v j).1
    .inr (joinBlockIdx (stageOuterPack d m rowCount hR 0 L)
      ⟨(v ⟨d + 1, by omega⟩).1,
        Nat.lt_of_lt_of_eq (v ⟨d + 1, by omega⟩).2 (sipserDimFan_last_eq d m rowCount hd)⟩)
  let dec0 : Nat → Option (Sum Bool (Fin (outerBox d m rowCount 0 * B0))) := fun q =>
    (decodeSipserCoord d m rowCount q).map decStep0
  { B := B0
    hBpos := sipserInnerFan_pos m (d - 1)
    hBbound := ⟨fun _ => rfl, fun h0 _ => by omega⟩
    dec := dec0
    sig := .base
    hSigSpec := trivial
    formTrees := fun _ _ hlt => by omega
    hFormSpec := fun _ _ hlt => by omega
    survEmbed := surv0
    hSurvInj := fun _ p₁ p₂ h => by exact Fin.ext (congrArg Fin.val h)
    hSipserBridge := by
      intro y row col
      rw [evalSipserSubGate_eq_runSipserPrefix (refOracle dec0 y) d 0 true m hm (vec2 row.1 col.1)]
      have hvec : finVecToList 2 (vec2 row.1 col.1) = [row.1, col.1] := rfl
      rw [hvec, Nat.sub_zero]
      apply runSipserPrefix_valid_congr rowCount m row col d 0 true [row.1, col.1]
        (validPrefix_init row col)
      intro full hv
      have hlen : full.length = d + 2 := by simpa using hv.1
      let v : ∀ j : Fin (d + 2), Fin (sipserDimFan d m rowCount j) := fun j =>
        ⟨full.getD j.1 0, by
          rcases hv with ⟨_, h0, h1, hzs⟩
          dsimp only [sipserDimFan]
          cases hj0 : j.1 with
          | zero =>
              have hlt := row.2
              simp only [sipserDimFan, hj0, h0, ↓reduceIte]
              exact hlt
          | succ j1 =>
              cases j1 with
              | zero =>
                  have hlt := col.2
                  simp only [sipserDimFan, hj0, h1, ↓reduceIte]
                  exact hlt
              | succ k =>
                  have hk : k < d := by omega
                  have hzk := hzs ⟨k, by omega⟩
                  simp only [sipserDimFan, hj0, Nat.add_sub_cancel, sipserInnerFan] at hzk ⊢
                  exact hzk⟩
      have hpack : packList full = packFin (d + 2) (fun j => (v j).1) := by
        have hget : ∀ (n : Nat) (l : List Nat), l.length = n →
            packList l = packFin n (fun j => l.getD j.1 0) := by
          intro n
          induction n with
          | zero => intro l hl; cases l with | nil => rfl | cons _ _ => cases hl
          | succ n' ih =>
              intro l hl
              cases l with
              | nil => cases hl
              | cons a t =>
                  simp only [List.length_cons] at hl
                  simp only [packList, packFin]
                  congr 1
                  exact ih t (by omega)
        exact hget (d + 2) full hlen
      have hdec : decodeSipserCoord d m rowCount (packList full) = some v := by
        rw [hpack]; exact decodeSipserCoord_packFin d m rowCount v
      have hLfull : ((List.finRange (d + 2)).map fun j => (v j).1) = full := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_finRange]
          dsimp only [v]
          simp [List.getD, List.getElem?_eq_getElem h2]
      have hcoord : (stageCoordAt d m 0 full).1 = (v ⟨d + 1, by omega⟩).1 := by
        dsimp only [stageCoordAt, v]
        have hsub : d - 0 + 1 = d + 1 := by omega
        rw [hsub]
        apply Nat.mod_eq_of_lt
        have hstf : stageThinnedFan d m 0 = sipserInnerFan m (d - 1) := by
          dsimp only [stageThinnedFan]; simp
        rw [hstf]
        exact Nat.lt_of_lt_of_eq (v ⟨d + 1, by omega⟩).2 (sipserDimFan_last_eq d m rowCount hd)
      let pos0 : Fin B0 := ⟨(v ⟨d + 1, by omega⟩).1,
        Nat.lt_of_lt_of_eq (v ⟨d + 1, by omega⟩).2 (sipserDimFan_last_eq d m rowCount hd)⟩
      have hfind : (List.finRange B0).find? (fun pos =>
          decide (surv0 (stageOuterPack d m rowCount hR 0 full) pos = stageCoordAt d m 0 full)) =
          some pos0 := by
        have heqc : stageCoordAt d m 0 full = surv0 (stageOuterPack d m rowCount hR 0 full) pos0 :=
          Fin.ext hcoord
        rw [heqc]
        exact find?_finRange_some_of_inj (surv0 (stageOuterPack d m rowCount hR 0 full))
          (fun p₁ p₂ h => Fin.ext (congrArg Fin.val h)) pos0
      have href_val : refOracle dec0 y (packList full) =
          if y (joinBlockIdx (stageOuterPack d m rowCount hR 0 full) pos0) then 1 else 0 := by
        dsimp only [refOracle, dec0]
        rw [hdec]
        simp only [Option.map, decStep0, hLfull]
        rfl
      dsimp only [stageTailFn]
      simp only [hfind, href_val]
      cases hval : y (joinBlockIdx (stageOuterPack d m rowCount hR 0 full) pos0) <;> simp [hval] }

/-- Construct the `SigmaCallTask` `SplitDNF` list for Round `r < d`. -/
def buildSigmaDNFs {d m rowCount : Nat} (hR : 0 < rowCount)
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (r : Nat) (st : SipserStageState d m rowCount hR topOPVs forms r)
    (sc : SigmaCallTask r) : List (SplitDNF (outerBox d m rowCount r) st.B) :=
  (allTuplesBitLen sc.arity (sc.inMaxBLPoly.eval m)).flatMap fun xs =>
    (List.range (2 ^ ((relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m)))).map fun bval =>
      splitAnyBlockDNF st.hBpos ((List.range (bval + 1)).map fun w =>
        (compileOPV1DT st.dec st.sig sc.pred (consEnv w xs)).map fun v => decide (v ≠ 0))

/-- Construct the `FormTask (r + 1)` `SplitDNF` list for Round `r < d`. -/
def buildFormDNFs {d m rowCount : Nat} (hR : 0 < rowCount)
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (r : Nat) (st : SipserStageState d m rowCount hR topOPVs forms r)
    (ft : FormTask (r + 1)) : List (SplitDNF (outerBox d m rowCount r) st.B) :=
  let ψ := if IsRelSigmaKb (r + 1) ft.form then ft.form else relDualNegK ft.form
  let checkFn := relWitnessCheckOPV1_i r ψ
  let bd := 2 ^ ((relWitBoundPoly2 ψ).eval (ft.inMaxBLPoly.eval m))
  (allTuplesBitLen ft.ctx (ft.inMaxBLPoly.eval m)).map fun ρ =>
    splitAnyBlockDNF st.hBpos ((List.range bd).map fun w =>
      (compileOPV1DT st.dec st.sig checkFn (consEnv w ρ)).map fun v => decide (v ≠ 0))

/-- Collapse `all`/`any` over `Fin N` of an `Option` lookup on an injective `f : Fin B → Fin N`
whose `none` branch equals the identity element `isAll`. -/
private theorem finRange_all_any_of_surv {B N : Nat} (f : Fin B → Fin N)
    (hf : Function.Injective f) (isAll : Bool) (g : Fin B → Bool) (fn : Fin N → Bool)
    (hsome : ∀ z pos, (List.finRange B).find? (fun pos' => decide (f pos' = z)) = some pos → fn z = g pos)
    (hnone : ∀ z, (List.finRange B).find? (fun pos' => decide (f pos' = z)) = none → fn z = isAll) :
    (if isAll = true then (List.finRange N).all fn else (List.finRange N).any fn) =
      if isAll = true then (List.finRange B).all g else (List.finRange B).any g := by
  cases isAll
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and]
    constructor
    · rintro ⟨z, hz⟩
      cases hfd : (List.finRange B).find? (fun pos => decide (f pos = z)) with
      | none => rw [hnone z hfd] at hz; simp at hz
      | some pos =>
          rw [hsome z pos hfd] at hz
          exact ⟨pos, hz⟩
    · rintro ⟨pos, hpos⟩
      refine ⟨f pos, ?_⟩
      rw [hsome (f pos) pos (find?_finRange_some_of_inj f hf pos)]
      exact hpos
  · apply Bool.eq_iff_iff.mpr
    simp only [↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies]
    constructor
    · intro hz pos
      have hfp := hz (f pos)
      rw [hsome (f pos) pos (find?_finRange_some_of_inj f hf pos)] at hfp
      exact hfp
    · intro hpos z
      by_cases hex : ∃ pos : Fin B, f pos = z
      · rcases hex with ⟨pos, rfl⟩
        rw [hsome (f pos) pos (find?_finRange_some_of_inj f hf pos)]
        exact hpos pos
      · exact hnone z (find?_finRange_none_of_not_mem f z hex)

private theorem maxBitLen_eqRec {n₁ n₂ : Nat} (h : n₁ = n₂) (xs : Fin n₁ → Nat) :
    maxBitLen (h ▸ xs) = maxBitLen xs := by
  cases h; rfl

private theorem evalRelOPV1_heq {d : Nat} (α : Nat → Nat) {k₁ k₂ : Nat} (hk : k₁ = k₂)
    (p₁ : RelOraclePV1Func_i d (k₁ + 1)) (p₂ : RelOraclePV1Func_i d (k₂ + 1)) (hp : HEq p₁ p₂)
    (w : Nat) (xs₁ : Fin k₁ → Nat) :
    evalRelOPV1_i α p₁ (consEnv w xs₁) =
      evalRelOPV1_i α p₂ (consEnv w (hk ▸ xs₁)) := by
  cases hk
  cases eq_of_heq hp
  rfl

/-- Advance `SipserStageState` by one Håstad switching round `r → r + 1` (`r < d`). -/
noncomputable def stageStep (d m rowCount : Nat) (_hd : 1 ≤ d) (hm : 2 ≤ m)
    (hRpos : 0 < rowCount) (hRle : rowCount ≤ 2 ^ m)
    (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (hMargin : (masterMarginPolyAux d topOPVs forms d).eval m < 2 ^ (m / 2))
    (r : Nat) (hr : r < d)
    (st : SipserStageState d m rowCount hRpos topOPVs forms r) :
    SipserStageState d m rowCount hRpos topOPVs forms (r + 1) := by
  classical
  let s_r := (stageSwitchPoly d topOPVs forms r hr).eval m
  let w_r := (stageWidthPoly d topOPVs forms r hr).eval m
  let S_prev := (stagePrevDepthPoly d topOPVs forms r).eval m
  let Q_r := 32 * w_r + 1
  let scs := sigmaCallsAbove d topOPVs forms r hr
  let fts := forms r hr
  let Fs_sc : List (SplitDNF (outerBox d m rowCount r) st.B) :=
    scs.flatMap (buildSigmaDNFs hRpos topOPVs forms r st)
  let Fs_ft : List (SplitDNF (outerBox d m rowCount r) st.B) :=
    fts.flatMap (buildFormDNFs hRpos topOPVs forms r st)
  let Fs := Fs_sc ++ Fs_ft
  have hs_ge2 : 2 ≤ s_r := by
    dsimp only [s_r, stageSwitchPoly]
    have h1 := PolyBound.eval_pos
      (PolyBound.const ((sigmaCallsAbove d topOPVs forms r hr).length + (forms r hr).length)) m
    have h2 := PolyBound.eval_pos (stageExponentPoly d topOPVs forms r hr) m
    have hadd := PolyBound.le_eval_add
      (PolyBound.const ((sigmaCallsAbove d topOPVs forms r hr).length + (forms r hr).length))
      (stageExponentPoly d topOPVs forms r hr) m
    exact Nat.le_trans (Nat.add_le_add h1 h2) hadd
  have hw_ge1 : 1 ≤ w_r := PolyBound.eval_pos _ m
  have hQlt : 16 * Q_r < 2 ^ (m / 2) := by
    have hst := stageQPoly_le_masterMarginPolyAux d topOPVs forms d r hr hr m
    have hqle : Q_r ≤ (stageQPoly d topOPVs forms r hr).eval m := by
      dsimp only [Q_r, stageQPoly, w_r]
      have hadd := PolyBound.le_eval_add ((PolyBound.const 31).mul
        (stageWidthPoly d topOPVs forms r hr)) (PolyBound.const 0) m
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hadd
      omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 16 hqle) (Nat.lt_of_le_of_lt hst hMargin)
  have hw_lt : 16 * w_r < 2 ^ (m / 2) := by omega
  have hFs_len : Fs.length ≤ 2 ^ s_r := by
    let E_r := (stageExponentPoly d topOPVs forms r hr).eval m
    have hsc_each : ∀ sc ∈ scs, (buildSigmaDNFs hRpos topOPVs forms r st sc).length ≤ 2 ^ E_r := by
      intro sc hsc
      dsimp only [buildSigmaDNFs]
      rw [flatMap_length_sum]
      let L1 := allTuplesBitLen sc.arity (sc.inMaxBLPoly.eval m)
      let B1 := (relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m)
      have hmap : ((L1.map fun xs => (List.range (2 ^ B1)).length).sum) = L1.length * 2 ^ B1 := by
        have hsum_const : ∀ (Ls : List (Fin sc.arity → Nat)) (c : Nat),
            (Ls.map fun _ => c).sum = Ls.length * c := fun Ls c => by
          induction Ls with
          | nil => simp
          | cons _ _ ih => simp [ih, Nat.add_mul]; omega
        have hconst : (L1.map fun (_ : Fin sc.arity → Nat) => (List.range (2 ^ B1)).length) =
            L1.map fun _ => 2 ^ B1 := List.map_congr_left (fun _ _ => List.length_range)
        rw [hconst, hsum_const]
      have hl1 : L1.length = 2 ^ (sc.arity * sc.inMaxBLPoly.eval m) := allTuplesBitLen_length _ _
      have hexp_mem : ((PolyBound.const sc.arity).mul sc.inMaxBLPoly).add
          ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly) ∈
          (scs.map fun sc => ((PolyBound.const sc.arity).mul sc.inMaxBLPoly).add
            ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly)) ++
          (fts.map fun ft => (PolyBound.const ft.ctx).mul ft.inMaxBLPoly) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨sc, hsc, rfl⟩)
      have hexp_le : sc.arity * sc.inMaxBLPoly.eval m + B1 ≤ E_r := by
        have hm1 : (((PolyBound.const sc.arity).mul sc.inMaxBLPoly).add
            ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly)).eval m ≤ E_r := by
          dsimp only [E_r, stageExponentPoly, scs, fts] at *
          exact le_eval_listMaxPoly hexp_mem m
        have hadd := PolyBound.le_eval_add ((PolyBound.const sc.arity).mul sc.inMaxBLPoly)
          ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly) m
        rw [PolyBound.eval_mul, PolyBound.eval_const] at hadd
        have hcomp := PolyBound.le_eval_comp (relOPV1LenPoly sc.bound) sc.inMaxBLPoly m
        have hmul : sc.arity * sc.inMaxBLPoly.eval m ≤
            (sc.arity + 1) * sc.inMaxBLPoly.eval m := Nat.mul_le_mul_right _ (Nat.le_succ _)
        dsimp only [B1]
        exact Nat.le_trans (Nat.add_le_add hmul hcomp) (Nat.le_trans hadd hm1)
      calc (L1.map fun xs =>
              ((List.range (2 ^ B1)).map fun bval =>
                splitAnyBlockDNF st.hBpos ((List.range (bval + 1)).map fun w =>
                  (compileOPV1DT st.dec st.sig sc.pred (consEnv w xs)).map
                    fun v => decide (v ≠ 0))).length).sum
          = (L1.map fun _ => (List.range (2 ^ B1)).length).sum := by
            congr 1; apply List.map_congr_left; intro _ _; rw [List.length_map]
        _ = 2 ^ (sc.arity * sc.inMaxBLPoly.eval m) * 2 ^ B1 := by rw [hmap, hl1]
        _ = 2 ^ (sc.arity * sc.inMaxBLPoly.eval m + B1) := (Nat.pow_add _ _ _).symm
        _ ≤ 2 ^ E_r := Nat.pow_le_pow_right (by omega) hexp_le
    have hft_each : ∀ ft ∈ fts, (buildFormDNFs hRpos topOPVs forms r st ft).length ≤ 2 ^ E_r := by
      intro ft hft
      dsimp only [buildFormDNFs]
      rw [List.length_map, allTuplesBitLen_length]
      let pft := (PolyBound.const ft.ctx).mul ft.inMaxBLPoly
      have hexp_mem : pft ∈
          (scs.map fun sc => ((PolyBound.const sc.arity).mul sc.inMaxBLPoly).add
            ((relOPV1LenPoly sc.bound).comp sc.inMaxBLPoly)) ++
          (fts.map fun ft => (PolyBound.const ft.ctx).mul ft.inMaxBLPoly) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨ft, hft, rfl⟩)
      have hexp_le : ft.ctx * ft.inMaxBLPoly.eval m ≤ E_r := by
        have hm1 : pft.eval m ≤ E_r := by
          dsimp only [E_r, stageExponentPoly, scs, fts] at *
          exact le_eval_listMaxPoly hexp_mem m
        have hmul : ft.ctx * ft.inMaxBLPoly.eval m ≤ pft.eval m := by
          dsimp only [pft]
          rw [PolyBound.eval_mul, PolyBound.eval_const]
          exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact Nat.le_trans hmul hm1
      exact Nat.pow_le_pow_right (by omega) hexp_le
    have hlen1 := flatMap_length_le_of_bound scs (buildSigmaDNFs hRpos topOPVs forms r st) (2 ^ E_r) hsc_each
    have hlen2 := flatMap_length_le_of_bound fts (buildFormDNFs hRpos topOPVs forms r st) (2 ^ E_r) hft_each
    have hs_bound : scs.length + fts.length + E_r ≤ s_r := by
      dsimp only [s_r, stageSwitchPoly]
      have hadd := PolyBound.le_eval_add
        (PolyBound.const ((sigmaCallsAbove d topOPVs forms r hr).length + (forms r hr).length))
        (stageExponentPoly d topOPVs forms r hr) m
      rw [PolyBound.eval_const] at hadd
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) _) hadd
    calc Fs.length = Fs_sc.length + Fs_ft.length := List.length_append
      _ ≤ scs.length * 2 ^ E_r + fts.length * 2 ^ E_r := Nat.add_le_add hlen1 hlen2
      _ = (scs.length + fts.length) * 2 ^ E_r := (Nat.add_mul _ _ _).symm
      _ ≤ 2 ^ (scs.length + fts.length) * 2 ^ E_r :=
          Nat.mul_le_mul_right _ (le_two_pow_self _)
      _ = 2 ^ (scs.length + fts.length + E_r) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ s_r := Nat.pow_le_pow_right (by omega) hs_bound
  have hFs_width : ∀ F ∈ Fs, IsSplitWidthDNF w_r F := by
    intro F hF
    rcases List.mem_append.mp hF with hF1 | hF2
    · rcases List.mem_flatMap.mp hF1 with ⟨sc, hsc, hFm⟩
      dsimp only [buildSigmaDNFs] at hFm
      rcases List.mem_flatMap.mp hFm with ⟨xs, hxs, hFm2⟩
      rcases List.mem_map.mp hFm2 with ⟨bval, hbval, rfl⟩
      rw [mem_allTuplesBitLen] at hxs
      rw [List.mem_range] at hbval
      apply isSplitWidthDNF_splitAnyBlockDNF
      intro dt hdt
      rcases List.mem_map.mp hdt with ⟨w, hw, rfl⟩
      rw [List.mem_range] at hw
      rw [BlockDT.height_map]
      let t := sigmaCallToPredTask sc
      have hmax : maxBitLen (consEnv w xs) ≤ t.inMaxBLPoly.eval m := by
        rw [maxBitLen_consEnv]
        apply Nat.max_le.mpr
        constructor
        · have hblw : bitLen w ≤ (relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m) :=
            Nat.le_trans (bitLen_mono (by omega : w ≤ bval)) (bitLen_le_iff_lt_two_pow.mpr hbval)
          exact Nat.le_trans hblw (Nat.le_trans (PolyBound.le_eval_comp _ _ m)
            (PolyBound.le_eval_max_right _ _ m))
        · exact Nat.le_trans hxs (PolyBound.le_eval_max_left _ _ m)
      have hok : SigSpecOK st.dec S_prev st.sig sc.pred (t.inMaxBLPoly.eval m) :=
        stage_sigSpecOK topOPVs forms r (Nat.le_of_lt hr) st.dec st.sig st.hSigSpec sc.pred
          t.inMaxBLPoly (fun h0 hr' sc0 hsc0 => collectCallsAny_mem_prev_of_sc topOPVs forms
            h0 hr hr' sc hsc t.inMaxBLPoly sc0 hsc0 rfl)
      have hcomp := (compileOPV1DT_spec st.dec S_prev st.sig sc.pred (consEnv w xs)
        (t.inMaxBLPoly.eval m) hmax hok).1
      have hmemH : (opv1HeightPoly t.fn).comp t.inMaxBLPoly ∈
          (scs.map fun sc' => let t' := sigmaCallToPredTask sc';
            (opv1HeightPoly t'.fn).comp t'.inMaxBLPoly) ++
          (fts.map fun ft' => let t' := formTaskToCheckTask ft';
            (opv1HeightPoly t'.fn).comp t'.inMaxBLPoly) :=
        List.mem_append_left _ (List.mem_map.mpr ⟨sc, hsc, rfl⟩)
      have hleH : (opv1HeightPoly t.fn).eval (t.inMaxBLPoly.eval m) ≤
          (listMaxPoly _).eval m :=
        Nat.le_trans (PolyBound.le_eval_comp _ _ m) (le_eval_listMaxPoly hmemH m)
      have hw_ub : (S_prev + 1) * (opv1HeightPoly sc.pred).eval (t.inMaxBLPoly.eval m) ≤ w_r := by
        dsimp only [w_r, stageWidthPoly]
        rw [PolyBound.eval_mul]
        have hprev_le : S_prev + 1 ≤ ((stagePrevDepthPoly d topOPVs forms r).add (PolyBound.const 0)).eval m := by
          have hadd := PolyBound.le_eval_add (stagePrevDepthPoly d topOPVs forms r) (PolyBound.const 0) m
          rw [PolyBound.eval_const] at hadd; exact hadd
        exact Nat.mul_le_mul hprev_le hleH
      exact Nat.le_trans hcomp hw_ub
    · rcases List.mem_flatMap.mp hF2 with ⟨ft, hft, hFm⟩
      dsimp only [buildFormDNFs] at hFm
      rcases List.mem_map.mp hFm with ⟨ρ, hρ, rfl⟩
      rw [mem_allTuplesBitLen] at hρ
      apply isSplitWidthDNF_splitAnyBlockDNF
      intro dt hdt
      rcases List.mem_map.mp hdt with ⟨w, hw, rfl⟩
      rw [List.mem_range] at hw
      rw [BlockDT.height_map]
      let t := formTaskToCheckTask ft
      let ψ := if IsRelSigmaKb (r + 1) ft.form then ft.form else relDualNegK ft.form
      have hmax : maxBitLen (consEnv w ρ) ≤ t.inMaxBLPoly.eval m := by
        rw [maxBitLen_consEnv]
        apply Nat.max_le.mpr
        constructor
        · exact Nat.le_trans (bitLen_le_iff_lt_two_pow.mpr hw)
            (Nat.le_trans (PolyBound.le_eval_comp _ _ m) (PolyBound.le_eval_max_right _ _ m))
        · exact Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ m)
      have hok : SigSpecOK st.dec S_prev st.sig t.fn (t.inMaxBLPoly.eval m) :=
        stage_sigSpecOK topOPVs forms r (Nat.le_of_lt hr) st.dec st.sig st.hSigSpec t.fn
          t.inMaxBLPoly (fun h0 hr' sc0 hsc0 => collectCallsAny_mem_prev_of_ft topOPVs forms
            h0 hr hr' ft hft sc0 hsc0)
      have hcomp := (compileOPV1DT_spec st.dec S_prev st.sig t.fn (consEnv w ρ)
        (t.inMaxBLPoly.eval m) hmax hok).1
      have hmemH : (opv1HeightPoly t.fn).comp t.inMaxBLPoly ∈
          (scs.map fun sc' => let t' := sigmaCallToPredTask sc';
            (opv1HeightPoly t'.fn).comp t'.inMaxBLPoly) ++
          (fts.map fun ft' => let t' := formTaskToCheckTask ft';
            (opv1HeightPoly t'.fn).comp t'.inMaxBLPoly) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨ft, hft, rfl⟩)
      have hleH : (opv1HeightPoly t.fn).eval (t.inMaxBLPoly.eval m) ≤
          (listMaxPoly _).eval m :=
        Nat.le_trans (PolyBound.le_eval_comp _ _ m) (le_eval_listMaxPoly hmemH m)
      have hw_ub : (S_prev + 1) * (opv1HeightPoly t.fn).eval (t.inMaxBLPoly.eval m) ≤ w_r := by
        dsimp only [w_r, stageWidthPoly]
        rw [PolyBound.eval_mul]
        have hprev_le : S_prev + 1 ≤ ((stagePrevDepthPoly d topOPVs forms r).add (PolyBound.const 0)).eval m := by
          have hadd := PolyBound.le_eval_add (stagePrevDepthPoly d topOPVs forms r) (PolyBound.const 0) m
          rw [PolyBound.eval_const] at hadd; exact hadd
        exact Nat.mul_le_mul hprev_le hleH
      exact Nat.le_trans hcomp hw_ub
  let tHit := 2 ^ (d - 1 - r + 3) * m
  have htHitD : 4 * outerBox d m rowCount r ≤ 2 ^ tHit :=
    four_outerBox_le_exp (by omega) hRle hr
  have htHitB : 16 * w_r * tHit ≤ st.B := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hB0 := st.hBbound.1 hr0
      rw [hB0]
      let X := 2 ^ (d - 1 + 3) * m
      have ht0 : tHit = X := by dsimp only [tHit, X]; rw [hr0]; simp
      rw [ht0]
      have h8 : 8 ≤ 2 ^ (d - 1 + 3) :=
        Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
      have hXge : 8 * m ≤ X := Nat.mul_le_mul_right m h8
      have hXn : X ≤ 2 ^ (X / 2) := n_le_two_pow_half X (by omega)
      have hm2 : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
      calc 16 * w_r * X
          ≤ 2 ^ (m / 2) * 2 ^ (X / 2) := Nat.mul_le_mul (Nat.le_of_lt hw_lt) hXn
        _ ≤ 2 ^ m * 2 ^ (X / 2) := Nat.mul_le_mul_right _ hm2
        _ = 2 ^ (m + X / 2) := (Nat.pow_add _ _ _).symm
        _ ≤ sipserInnerFan m (d - 1) := Nat.pow_le_pow_right (by omega) (by dsimp only [X] at *; omega)
    · have hr' : r - 1 < d := by omega
      have hBprev := st.hBbound.2 hrpos hr'
      have hqPrevLt : 2 * (32 * (stageWidthPoly d topOPVs forms (r - 1) hr').eval m + 1) < 2 ^ (m / 2) := by
        have hst := stageQPoly_le_masterMarginPolyAux d topOPVs forms d (r - 1) hr' hr' m
        have hqle : 32 * (stageWidthPoly d topOPVs forms (r - 1) hr').eval m + 1 ≤
            (stageQPoly d topOPVs forms (r - 1) hr').eval m := by
          dsimp only [stageQPoly]
          have hadd := PolyBound.le_eval_add ((PolyBound.const 31).mul
            (stageWidthPoly d topOPVs forms (r - 1) hr')) (PolyBound.const 0) m
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hadd
          omega
        have h2le16 : 2 * (32 * (stageWidthPoly d topOPVs forms (r - 1) hr').eval m + 1) ≤
            16 * (stageQPoly d topOPVs forms (r - 1) hr').eval m := by omega
        exact Nat.lt_of_le_of_lt h2le16 (Nat.lt_of_le_of_lt hst hMargin)
      have hfan_eq : parentFan d m (r - 1) = sipserInnerFan m (d - 1 - r) := by
        dsimp only [parentFan]
        have hlt1 : r - 1 + 1 < d := by omega
        simp only [hlt1, ↓reduceIte, show d - 2 - (r - 1) = d - 1 - r by omega]
      rw [hfan_eq] at hBprev
      have hwit := width_hit_le_prevFan (k := d - 1 - r) hm hw_lt hqPrevLt (by omega)
      exact Nat.le_trans hwit hBprev
  have hPF : outerBox d m rowCount r = outerBox d m rowCount (r + 1) * parentFan d m r :=
    outerBox_eq_mul_parentFan hr
  let chunkOf : Fin (outerBox d m rowCount (r + 1)) → List (Fin (outerBox d m rowCount r)) :=
    fun p => (List.finRange (parentFan d m r)).map fun z => Fin.cast hPF.symm (joinBlockIdx p z)
  let chunks : List (List (Fin (outerBox d m rowCount r))) :=
    (List.finRange (outerBox d m rowCount (r + 1))).map chunkOf
  have hChunks : ∀ C ∈ chunks, C.Nodup ∧ parentFan d m r ≤ C.length := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨p, _, rfl⟩
    refine ⟨?_, ?_⟩
    · apply List.Nodup.map
      · intro z₁ z₂ heq
        have heqv := congrArg Fin.val heq
        dsimp only [Fin.val_cast] at heqv
        have hjb : joinBlockIdx p z₁ = joinBlockIdx p z₂ := Fin.ext heqv
        have hsp := congrArg (splitBlockIdx (parentFan_pos d m r)) hjb
        rw [splitBlockIdx_joinBlockIdx, splitBlockIdx_joinBlockIdx] at hsp
        exact congrArg Prod.snd hsp
      · exact List.nodup_finRange _
    · simp [chunkOf]
  have hCount : 16 * chunks.length * Q_r ≤ parentFan d m r := by
    have hcl : chunks.length = outerBox d m rowCount (r + 1) := by simp [chunks]
    rw [hcl]
    have hQ3m : 16 * Q_r ≤ 2 ^ (3 * m) := by
      have hmle : m / 2 ≤ 3 * m := by omega
      exact Nat.le_trans (Nat.le_of_lt hQlt) (Nat.pow_le_pow_right (by omega) hmle)
    exact chunk_count_le_parentFan hRle hr hQ3m
  let isPos_r : Bool := decide ((d - 1 - r) % 2 = 1)
  let hexπ := hastad_family_switch_and_survive isPos_r hw_ge1 hs_ge2 (parentFan_pos d m r)
    Fs hFs_width hFs_len htHitD htHitB chunks hChunks hCount
  let π_r := Classical.choose hexπ
  have hπ := Classical.choose_spec hexπ
  have hhit_r := hπ.1
  have hsurv_r := hπ.2.1
  have hsw_r := hπ.2.2
  let Bnext := parentFan d m r / (2 * Q_r) + 1
  have hBnext_pos : 0 < Bnext := Nat.succ_pos _
  let goodCols : Fin (outerBox d m rowCount (r + 1)) → List (Fin (parentFan d m r)) :=
    fun p => (List.finRange (parentFan d m r)).filter fun z =>
      decide (((π_r (Fin.cast hPF.symm (joinBlockIdx p z))).1).1 = 0)
  have hgood_len : ∀ p, Bnext ≤ (goodCols p).length := by
    intro p
    have hCp := hsurv_r (chunkOf p) (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
    have hcl : (chunkOf p).length = parentFan d m r := by simp [chunkOf]
    have hcz : countZeroBlocks π_r (chunkOf p) = (goodCols p).length := by
      dsimp only [countZeroBlocks, chunkOf, goodCols]
      rw [List.filter_map, List.length_map]
      rfl
    rw [hcl, hcz] at hCp
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [Nat.mul_comm]))
  let survNextRaw : Fin (outerBox d m rowCount (r + 1)) → Fin Bnext → Fin (parentFan d m r) :=
    fun p pos => ((goodCols p).take Bnext).get
      ⟨pos.1, by have hglen := hgood_len p; have hpos := pos.2; rw [List.length_take]; omega⟩
  have hsurvRaw_inj : ∀ p, Function.Injective (survNextRaw p) := fun p =>
    survSelect_inj (goodCols p) (nodup_filter_finRange _) (hgood_len p)
  have hsurvRaw_zero : ∀ p pos,
      ((π_r (Fin.cast hPF.symm (joinBlockIdx p (survNextRaw p pos)))).1).1 = 0 := by
    intro p pos
    have hmem_take : survNextRaw p pos ∈ (goodCols p).take Bnext := List.get_mem _ _
    have hmem_good : survNextRaw p pos ∈ goodCols p := List.mem_of_mem_take hmem_take
    have hpred := (List.mem_filter.mp hmem_good).2
    simpa [decide_eq_true_eq] using hpred
  let survNext : Fin (outerBox d m rowCount (r + 1)) → Fin Bnext → Fin (stageThinnedFan d m (r + 1)) :=
    fun p pos => Fin.cast (stageThinnedFan_succ d m r).symm (survNextRaw p pos)
  have hsurvNext_inj : ∀ p, Function.Injective (survNext p) := by
    intro p pos₁ pos₂ heq
    apply hsurvRaw_inj p
    exact Fin.ext (congrArg Fin.val heq)
  let survMap : Fin (outerBox d m rowCount r) → Sum Bool (Fin (outerBox d m rowCount (r + 1) * Bnext)) :=
    fun b =>
      let pz := splitBlockIdx (parentFan_pos d m r) (Fin.cast hPF b)
      match (List.finRange Bnext).find? (fun pos => decide (survNextRaw pz.1 pos = pz.2)) with
      | some pos => .inr (joinBlockIdx pz.1 pos)
      | none => .inl isPos_r
  let step_r : Fin (outerBox d m rowCount r * st.B) →
      Sum Bool (Fin (outerBox d m rowCount (r + 1) * Bnext)) :=
    composeStep (projStep st.hBpos isPos_r π_r) survMap
  let dec_next := composeDec st.dec step_r
  have h_refOracle_step : ∀ (y : Fin (outerBox d m rowCount (r + 1) * Bnext) → Bool),
      refOracle dec_next y =
        refOracle st.dec (fun idx => evalProjVar isPos_r π_r (fun b => sumEval y (survMap b))
          (splitBlockIdx st.hBpos idx).1 (splitBlockIdx st.hBpos idx).2) := by
    intro y
    rw [refOracle_composeDec]
    congr 1; funext idx
    dsimp only [step_r, composeStep]
    cases hps : projStep st.hBpos isPos_r π_r idx with
    | inl c =>
        rw [← sumEval_projStep]
        rw [hps]
        rfl
    | inr b =>
        rw [← sumEval_projStep]
        rw [hps]
        rfl
  -- Build sig_next at level r + 1
  let sigFn : ∀ {k : Nat}, RelOraclePV1Func_i r (k + 1) → (Fin k → Nat) → Nat →
      BlockDT (outerBox d m rowCount (r + 1) * Bnext) Bool := fun {k} pred xs bval =>
    if h : ∃ sc ∈ scs, sc.arity = k ∧ HEq sc.pred pred ∧
        maxBitLen xs ≤ sc.inMaxBLPoly.eval m ∧
        bval < 2 ^ ((relOPV1LenPoly sc.bound).eval (sc.inMaxBLPoly.eval m)) then
      let sc := Classical.choose h
      let xs_sc : Fin sc.arity → Nat := (Classical.choose_spec h).2.1.symm ▸ xs
      let F := splitAnyBlockDNF st.hBpos ((List.range (bval + 1)).map fun w =>
        (compileOPV1DT st.dec st.sig sc.pred (consEnv w xs_sc)).map fun v => decide (v ≠ 0))
      restrictMapDT survMap (switchOne isPos_r s_r F π_r)
    else .leaf false
  have hSigSpec_next : SigSpecAt d m rowCount topOPVs forms Bnext (r + 1) dec_next (.step sigFn) := by
    intro hr1 sc hsc xs bval hxs hbv
    have hex : ∃ sc' ∈ scs, sc'.arity = sc.arity ∧ HEq sc'.pred sc.pred ∧
        maxBitLen xs ≤ sc'.inMaxBLPoly.eval m ∧
        bval < 2 ^ ((relOPV1LenPoly sc'.bound).eval (sc'.inMaxBLPoly.eval m)) :=
      ⟨sc, hsc, rfl, HEq.rfl, hxs, hbv⟩
    let sc' := Classical.choose hex
    have hspec' := Classical.choose_spec hex
    rcases hspec' with ⟨hsc', har', hpred', hxs', hbv'⟩
    let xs' : Fin sc'.arity → Nat := har'.symm ▸ xs
    have hxs_len' : maxBitLen xs' ≤ sc'.inMaxBLPoly.eval m := by
      have heqm : maxBitLen xs' = maxBitLen xs := maxBitLen_eqRec har'.symm xs
      rw [heqm]; exact hxs'
    let F' := splitAnyBlockDNF st.hBpos ((List.range (bval + 1)).map fun w =>
      (compileOPV1DT st.dec st.sig sc'.pred (consEnv w xs')).map fun v => decide (v ≠ 0))
    have hF'mem : F' ∈ Fs := List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨sc', hsc', List.mem_flatMap.mpr
        ⟨xs', (mem_allTuplesBitLen xs').mpr hxs_len', List.mem_map.mpr
          ⟨bval, List.mem_range.mpr hbv', rfl⟩⟩⟩)
    obtain ⟨hsw_h, hsw_ev⟩ := hsw_r F' hF'mem
    have hsig_eq : sigFn sc.pred xs bval = restrictMapDT survMap (switchOne isPos_r s_r F' π_r) := by
      dsimp only [sigFn, F', xs', sc']
      simp only [hex, ↓reduceDIte]
    rw [show (SigLookup.step sigFn).get sc.pred xs bval = sigFn sc.pred xs bval from rfl, hsig_eq]
    refine ⟨Nat.le_trans (height_restrictMapDT_le survMap _) hsw_h, fun y => ?_⟩
    rw [eval_restrictMapDT, hsw_ev, evalSplitDNF_splitAnyBlockDNF, h_refOracle_step y]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    constructor
    · rintro ⟨dt, hdt, hdev⟩
      rcases List.mem_map.mp hdt with ⟨w, hw, rfl⟩
      rw [List.mem_range] at hw
      rw [BlockDT.eval_map, decide_eq_true_eq] at hdev
      let t := sigmaCallToPredTask sc'
      have hmax : maxBitLen (consEnv w xs') ≤ t.inMaxBLPoly.eval m := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (bitLen_mono (by omega : w ≤ bval))
            (Nat.le_trans (bitLen_le_iff_lt_two_pow.mpr hbv')
              (Nat.le_trans (PolyBound.le_eval_comp _ _ m) (PolyBound.le_eval_max_right _ _ m))),
           Nat.le_trans hxs_len' (PolyBound.le_eval_max_left _ _ m)⟩
      have hok : SigSpecOK st.dec S_prev st.sig sc'.pred (t.inMaxBLPoly.eval m) :=
        stage_sigSpecOK topOPVs forms r (Nat.le_of_lt hr) st.dec st.sig st.hSigSpec sc'.pred
          t.inMaxBLPoly (fun h0 hr' sc0 hsc0 => collectCallsAny_mem_prev_of_sc topOPVs forms
            h0 hr hr' sc' hsc' t.inMaxBLPoly sc0 hsc0 rfl)
      have hev_c := (compileOPV1DT_spec st.dec S_prev st.sig sc'.pred (consEnv w xs')
        (t.inMaxBLPoly.eval m) hmax hok).2
        (fun idx => evalProjVar isPos_r π_r (fun b => sumEval y (survMap b))
          (splitBlockIdx st.hBpos idx).1 (splitBlockIdx st.hBpos idx).2)
      rw [hev_c] at hdev
      rw [decide_eq_true_eq]
      refine ⟨w, by omega, ?_⟩
      rw [evalRelOPV1_heq _ har'.symm sc.pred sc'.pred hpred'.symm w xs]
      exact hdev
    · rw [decide_eq_true_eq]
      rintro ⟨w, hw, hne⟩
      refine ⟨_, List.mem_map.mpr ⟨w, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
      rw [BlockDT.eval_map, decide_eq_true_eq]
      let t := sigmaCallToPredTask sc'
      have hmax : maxBitLen (consEnv w xs') ≤ t.inMaxBLPoly.eval m := by
        rw [maxBitLen_consEnv]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (bitLen_mono hw)
            (Nat.le_trans (bitLen_le_iff_lt_two_pow.mpr hbv')
              (Nat.le_trans (PolyBound.le_eval_comp _ _ m) (PolyBound.le_eval_max_right _ _ m))),
           Nat.le_trans hxs_len' (PolyBound.le_eval_max_left _ _ m)⟩
      have hok : SigSpecOK st.dec S_prev st.sig sc'.pred (t.inMaxBLPoly.eval m) :=
        stage_sigSpecOK topOPVs forms r (Nat.le_of_lt hr) st.dec st.sig st.hSigSpec sc'.pred
          t.inMaxBLPoly (fun h0 hr' sc0 hsc0 => collectCallsAny_mem_prev_of_sc topOPVs forms
            h0 hr hr' sc' hsc' t.inMaxBLPoly sc0 hsc0 rfl)
      have hev_c := (compileOPV1DT_spec st.dec S_prev st.sig sc'.pred (consEnv w xs')
        (t.inMaxBLPoly.eval m) hmax hok).2
        (fun idx => evalProjVar isPos_r π_r (fun b => sumEval y (survMap b))
          (splitBlockIdx st.hBpos idx).1 (splitBlockIdx st.hBpos idx).2)
      rw [hev_c, ← evalRelOPV1_heq _ har'.symm sc.pred sc'.pred hpred'.symm w xs]
      exact hne
  -- Build formTrees_next
  let formTreesNextLast : ∀ {l' : Nat}, l' = r →
      (ft' : FormTask (l' + 1)) → (Fin ft'.ctx → Nat) →
      BlockDT (outerBox d m rowCount (r + 1) * Bnext) Bool := fun {l'} heq =>
    match l', heq.symm with
    | _, rfl => fun ft' ρ' =>
        let ψ := if IsRelSigmaKb (r + 1) ft'.form then ft'.form else relDualNegK ft'.form
        let checkFn := relWitnessCheckOPV1_i r ψ
        let bd := 2 ^ ((relWitBoundPoly2 ψ).eval (ft'.inMaxBLPoly.eval m))
        let F := splitAnyBlockDNF st.hBpos ((List.range bd).map fun w =>
          (compileOPV1DT st.dec st.sig checkFn (consEnv w ρ')).map fun v => decide (v ≠ 0))
        let sw := restrictMapDT survMap (switchOne isPos_r s_r F π_r)
        if IsRelSigmaKb (r + 1) ft'.form then sw else sw.map Bool.not
  let formTreesNext : ∀ (l : Nat) (hl : l < d), l < r + 1 →
      (ft : FormTask (l + 1)) → ft ∈ forms l hl →
      (ρ : Fin ft.ctx → Nat) → maxBitLen ρ ≤ ft.inMaxBLPoly.eval m →
      BlockDT (outerBox d m rowCount (r + 1) * Bnext) Bool := fun l hl hlt ft hft ρ hρ =>
    if hlt0 : l < r then
      restrictMapDT step_r (st.formTrees l hl hlt0 ft hft ρ hρ)
    else
      formTreesNextLast (by omega : l = r) ft ρ
  have hFormSpec_next : ∀ (l : Nat) (hl : l < d) (hlt : l < r + 1) (ft : FormTask (l + 1))
      (hft : ft ∈ forms l hl) (ρ : Fin ft.ctx → Nat) (hρ : maxBitLen ρ ≤ ft.inMaxBLPoly.eval m),
      (formTreesNext l hl hlt ft hft ρ hρ).height ≤ (stageSwitchPoly d topOPVs forms l hl).eval m ∧
      ∀ y : Fin (outerBox d m rowCount (r + 1) * Bnext) → Bool,
        ((formTreesNext l hl hlt ft hft ρ hρ).eval y = true ↔
          RelSat (refOracle dec_next y) ρ ft.form) := by
    intro l hl hlt ft hft ρ hρ
    by_cases hlt0 : l < r
    · dsimp only [formTreesNext]
      simp only [hlt0, ↓reduceDIte]
      obtain ⟨hh0, hev0⟩ := st.hFormSpec l hl hlt0 ft hft ρ hρ
      refine ⟨Nat.le_trans (height_restrictMapDT_le step_r _) hh0, fun y => ?_⟩
      rw [eval_restrictMapDT, refOracle_composeDec]
      exact hev0 (fun idx => sumEval y (step_r idx))
    · have heq : l = r := by omega
      subst heq
      let ψ := if IsRelSigmaKb (l + 1) ft.form then ft.form else relDualNegK ft.form
      let checkFn := relWitnessCheckOPV1_i l ψ
      let bd := 2 ^ ((relWitBoundPoly2 ψ).eval (ft.inMaxBLPoly.eval m))
      let F := splitAnyBlockDNF st.hBpos ((List.range bd).map fun w =>
        (compileOPV1DT st.dec st.sig checkFn (consEnv w ρ)).map fun v => decide (v ≠ 0))
      have hFmem : F ∈ Fs := List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨ft, hft, List.mem_map.mpr ⟨ρ, (mem_allTuplesBitLen ρ).mpr hρ, rfl⟩⟩)
      obtain ⟨hsw_h, hsw_ev⟩ := hsw_r F hFmem
      let sw := restrictMapDT survMap (switchOne isPos_r s_r F π_r)
      have hsw_dt_h : sw.height ≤ (stageSwitchPoly d topOPVs forms l hl).eval m :=
        Nat.le_trans (height_restrictMapDT_le survMap _) hsw_h
      have hψ_sig : IsRelSigmaKb (l + 1) ψ = true := by
        dsimp only [ψ]
        by_cases hS : IsRelSigmaKb (l + 1) ft.form = true
        · simp [hS]
        · have hPi : IsRelPiKb (l + 1) ft.form = true := by
            rcases ft.isLevel with h1 | h2
            · exact False.elim (hS h1)
            · exact h2
          simp only [hS, ↓reduceIte]
          exact (isRelDualNegK_class (l + 1) ft.form).2 hPi
      have hsw_ev_iff : ∀ y : Fin (outerBox d m rowCount (l + 1) * Bnext) → Bool,
          (sw.eval y = true ↔ RelSat (refOracle dec_next y) ρ ψ) := by
        intro y
        dsimp only [sw]
        rw [eval_restrictMapDT, hsw_ev, evalSplitDNF_splitAnyBlockDNF, h_refOracle_step y,
          List.any_eq_true]
        let t := formTaskToCheckTask ft
        have hok : SigSpecOK st.dec S_prev st.sig t.fn (t.inMaxBLPoly.eval m) :=
          stage_sigSpecOK topOPVs forms l (Nat.le_of_lt hl) st.dec st.sig st.hSigSpec t.fn
            t.inMaxBLPoly (fun h0 hr' sc0 hsc0 => collectCallsAny_mem_prev_of_ft topOPVs forms
              h0 hl hr' ft hft sc0 hsc0)
        have hev_w : ∀ w < bd,
            (compileOPV1DT st.dec st.sig checkFn (consEnv w ρ)).eval
              (fun idx => evalProjVar isPos_r π_r (fun b => sumEval y (survMap b))
                (splitBlockIdx st.hBpos idx).1 (splitBlockIdx st.hBpos idx).2) =
              evalRelOPV1_i (refOracle dec_next y) checkFn (consEnv w ρ) := by
          intro w hw
          have hmax : maxBitLen (consEnv w ρ) ≤ t.inMaxBLPoly.eval m := by
            rw [maxBitLen_consEnv]
            exact Nat.max_le.mpr
              ⟨Nat.le_trans (bitLen_le_iff_lt_two_pow.mpr hw)
                (Nat.le_trans (PolyBound.le_eval_comp _ _ m) (PolyBound.le_eval_max_right _ _ m)),
               Nat.le_trans hρ (PolyBound.le_eval_max_left _ _ m)⟩
          rw [h_refOracle_step y]
          exact (compileOPV1DT_spec st.dec S_prev st.sig checkFn (consEnv w ρ)
            (t.inMaxBLPoly.eval m) hmax hok).2 _
        constructor
        · rintro ⟨dt, hdt, hdev⟩
          rcases List.mem_map.mp hdt with ⟨w, hw, rfl⟩
          rw [List.mem_range] at hw
          rw [BlockDT.eval_map, decide_eq_true_eq, hev_w w hw] at hdev
          have hwb : relWitnessBoolK (refOracle dec_next y) ρ w ψ = true :=
            (relWitnessBoolK_of_check (refOracle dec_next y) ψ ρ w hψ_sig).mp hdev
          rw [← h_refOracle_step y]
          exact relWitnessBoolK_implies_relSat (refOracle dec_next y) ρ w ψ hwb
        · intro hsat
          rw [← h_refOracle_step y] at hsat
          obtain ⟨w, hw, hwb⟩ := relSat_implies_bounded_witnessBoolK (refOracle dec_next y) ψ ρ hsat
          have hwb_le : maxBitLen ρ ≤ ft.inMaxBLPoly.eval m := hρ
          have hbd_mono : w < bd :=
            Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega)
              ((relWitBoundPoly2 ψ).eval_mono hwb_le))
          refine ⟨_, List.mem_map.mpr ⟨w, List.mem_range.mpr hbd_mono, rfl⟩, ?_⟩
          rw [BlockDT.eval_map, decide_eq_true_eq, hev_w w hbd_mono]
          exact (relWitnessBoolK_of_check (refOracle dec_next y) ψ ρ w hψ_sig).mpr hwb
      have hFT : formTreesNext l hl hlt ft hft ρ hρ =
          if IsRelSigmaKb (l + 1) ft.form then sw else sw.map Bool.not := by
        dsimp only [formTreesNext]
        simp only [Nat.lt_irrefl, ↓reduceDIte]
        rfl
      rw [hFT]
      by_cases hS : IsRelSigmaKb (l + 1) ft.form = true
      · simp only [hS, ↓reduceIte]
        exact ⟨hsw_dt_h, fun y => by
          have heqv := hsw_ev_iff y
          dsimp only [ψ] at heqv
          simp only [hS, ↓reduceIte] at heqv
          exact heqv⟩
      · have hSf : IsRelSigmaKb (l + 1) ft.form = false := Bool.eq_false_iff.mpr hS
        simp only [hSf, Bool.false_eq_true, ↓reduceIte, BlockDT.height_map]
        refine ⟨hsw_dt_h, fun y => ?_⟩
        rw [BlockDT.eval_map]
        have heqv := hsw_ev_iff y
        have hdual : RelSat (refOracle dec_next y) ρ ψ ↔ ¬ RelSat (refOracle dec_next y) ρ ft.form := by
          dsimp only [ψ]; simp only [hSf, Bool.false_eq_true, ↓reduceIte]
          exact relSat_relDualNegK_iff (refOracle dec_next y) ρ ft.form
        cases hse : sw.eval y <;> simp_all
  -- Prove hSipserBridge_next
  have hBridge_next :
      ∀ (y : Fin (outerBox d m rowCount (r + 1) * Bnext) → Bool)
        (row : Fin rowCount) (col : Fin (2 ^ (4 * m))),
        evalSipserSubGate (refOracle dec_next y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
          runSipserPrefix 0 (d - (r + 1)) true m [row.1, col.1]
            (stageTailFn d m rowCount (r + 1) Bnext hRpos survNext y) := by
    intro y row col
    let y_prev : Fin (outerBox d m rowCount r * st.B) → Bool :=
      fun idx => evalProjVar isPos_r π_r (fun b => sumEval y (survMap b))
        (splitBlockIdx st.hBpos idx).1 (splitBlockIdx st.hBpos idx).2
    have hdec_eq : refOracle dec_next y = refOracle st.dec y_prev := h_refOracle_step y
    rw [hdec_eq, st.hSipserBridge y_prev row col]
    have hrem : d - r = (d - (r + 1)) + 1 := by omega
    rw [hrem, runSipserPrefix_snoc (d - (r + 1)) 0 true m [row.1, col.1]]
    apply runSipserPrefix_valid_congr rowCount m row col (d - (r + 1)) 0 true [row.1, col.1]
      (validPrefix_init row col)
    intro L hv
    dsimp only
    let p := stageOuterPack d m rowCount hRpos (r + 1) L
    let col_z := stageCoordAt d m (r + 1) L
    let cz : Fin (parentFan d m r) := Fin.cast (stageThinnedFan_succ d m r) col_z
    let b : Fin (outerBox d m rowCount r) := Fin.cast hPF.symm (joinBlockIdx p cz)
    have hFanEq : sipserInnerFan m (0 + (d - (r + 1))) = stageThinnedFan d m r := by
      dsimp only [stageThinnedFan]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hlt1 : (r - 1) + 1 < d := by omega
        dsimp only [parentFan]
        simp only [hr0, ↓reduceIte, hlt1]
        congr 1; omega
    have hIsAllEq : (if (d - (r + 1)) % 2 = 0 then true else false) = decide ((d - r) % 2 = 1) := by
      have h1 : d - r = (d - (r + 1)) + 1 := by omega
      rw [h1]
      by_cases he : (d - (r + 1)) % 2 = 0
      · simp [he, Nat.add_mod]
      · have ho : (d - (r + 1)) % 2 = 1 := by omega
        simp [ho, Nat.add_mod]
    let f_b : Fin st.B → Fin (sipserInnerFan m (0 + (d - (r + 1)))) :=
      fun pos => Fin.cast hFanEq.symm (st.survEmbed b pos)
    have hf_inj : Function.Injective f_b := by
      intro pos₁ pos₂ heq
      have hval := congrArg Fin.val heq
      simp only [f_b, Fin.val_cast] at hval
      exact st.hSurvInj b (Fin.ext hval)
    have hstep_match : ∀ z : Fin (sipserInnerFan m (0 + (d - (r + 1)))),
        stageTailFn d m rowCount r st.B hRpos st.survEmbed y_prev (L ++ [z.1]) =
          match (List.finRange st.B).find? (fun pos => decide (f_b pos = z)) with
          | some pos => y_prev (joinBlockIdx b pos)
          | none => (if (d - (r + 1)) % 2 = 0 then true else false) := by
      intro z
      dsimp only [stageTailFn]
      have hv' : ValidPrefix m rowCount (d - (r + 1)) row col L := by
        rw [Nat.zero_add] at hv; exact hv
      have hpk := stageOuterPack_append_eq hRpos hr hv' z.1
      have hpb : stageOuterPack d m rowCount hRpos r (L ++ [z.1]) = b := by
        apply Fin.ext
        simpa only [b, Fin.val_cast, p, col_z, cz] using hpk
      have hcd : stageCoordAt d m r (L ++ [z.1]) = Fin.cast hFanEq z := by
        apply Fin.ext
        have hc := stageCoordAt_append_eq hr hv' (Fin.cast (by rw [Nat.zero_add]) z)
        simpa only [Fin.val_cast] using hc
      have hdec_fn : (fun pos : Fin st.B =>
          decide (st.survEmbed b pos = Fin.cast hFanEq z)) =
          (fun pos : Fin st.B => decide (f_b pos = z)) := by
        funext pos
        dsimp only [f_b]
        simp [Fin.ext_iff]
      rw [hpb, hcd, hdec_fn, hIsAllEq]
      cases (List.finRange st.B).find? (fun pos => decide (f_b pos = z)) with
      | some _ => rfl
      | none => rfl
    have hcongr_list :
        (if (if (d - (r + 1)) % 2 = 0 then true else false) = true then
          (List.finRange (sipserInnerFan m (0 + (d - (r + 1))))).all
            (fun z => stageTailFn d m rowCount r st.B hRpos st.survEmbed y_prev (L ++ [z.1]))
        else
          (List.finRange (sipserInnerFan m (0 + (d - (r + 1))))).any
            (fun z => stageTailFn d m rowCount r st.B hRpos st.survEmbed y_prev (L ++ [z.1]))) =
        if (if (d - (r + 1)) % 2 = 0 then true else false) = true then
          (List.finRange st.B).all (fun pos => y_prev (joinBlockIdx b pos))
        else
          (List.finRange st.B).any (fun pos => y_prev (joinBlockIdx b pos)) := by
      exact finRange_all_any_of_surv f_b hf_inj (if (d - (r + 1)) % 2 = 0 then true else false)
        (fun pos => y_prev (joinBlockIdx b pos))
        (fun z => stageTailFn d m rowCount r st.B hRpos st.survEmbed y_prev (L ++ [z.1]))
        (fun z pos h => by rw [hstep_match z, h])
        (fun z h => by rw [hstep_match z, h])
    simp only [Bool.not_true]
    rw [hcongr_list]
    have hyprev_eval : ∀ pos : Fin st.B,
        y_prev (joinBlockIdx b pos) =
          evalProjVar isPos_r π_r (fun b' => sumEval y (survMap b')) b pos := by
      intro pos
      dsimp only [y_prev]
      rw [splitBlockIdx_joinBlockIdx]
    have hsplit_b : splitBlockIdx (parentFan_pos d m r) (Fin.cast hPF b) = (p, cz) := by
      have hjb : Fin.cast hPF b = joinBlockIdx p cz := by
        apply Fin.ext; rfl
      rw [hjb, splitBlockIdx_joinBlockIdx]
    have hfind_surv_eq : (List.finRange Bnext).find? (fun pos => decide (survNext p pos = col_z)) =
        (List.finRange Bnext).find? (fun pos => decide (survNextRaw p pos = cz)) := rfl
    have hisPos_iff : (if (d - (r + 1)) % 2 = 0 then true else false) = !isPos_r := by
      dsimp only [isPos_r]
      have hsub : d - 1 - r = d - (r + 1) := by omega
      rw [hsub]
      by_cases he : (d - (r + 1)) % 2 = 0
      · simp [he]
      · have ho : (d - (r + 1)) % 2 = 1 := by omega
        simp [ho]
    rw [hisPos_iff]
    dsimp only [stageTailFn]
    have hpar_rhs : decide ((d - (r + 1)) % 2 = 1) = isPos_r := by
      dsimp only [isPos_r]
      rw [show d - 1 - r = d - (r + 1) by omega]
    change (if (!isPos_r) = true then
        (List.finRange st.B).all (fun pos => y_prev (joinBlockIdx b pos))
      else
        (List.finRange st.B).any (fun pos => y_prev (joinBlockIdx b pos))) =
      match (List.finRange Bnext).find? (fun pos => decide (survNext p pos = col_z)) with
      | some pos => y (joinBlockIdx p pos)
      | none => decide ((d - (r + 1)) % 2 = 1)
    rw [hfind_surv_eq, hpar_rhs]
    have heval_side : ∀ (isAll_b : Bool) (hpos : isPos_r = !isAll_b),
        (if isPos_r then
          (List.finRange st.B).any (fun pos => y_prev (joinBlockIdx b pos))
        else
          (List.finRange st.B).all (fun pos => y_prev (joinBlockIdx b pos))) =
          match (List.finRange Bnext).find? (fun pos => decide (survNextRaw p pos = cz)) with
          | some pos => y (joinBlockIdx p pos)
          | none => isPos_r := by
      intro _ _
      by_cases hp : isPos_r = true
      · simp only [hp, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        have hany : (List.finRange st.B).any (fun pos => y_prev (joinBlockIdx b pos)) = true ↔
            ∃ pos : Fin st.B, evalProjVar true π_r (fun b' => sumEval y (survMap b')) b pos = true := by
          rw [List.any_eq_true]
          simp only [List.mem_finRange, true_and, hyprev_eval, hp]
        rw [hany, evalProjVar_pos_or π_r (fun b' => sumEval y (survMap b')) b (hhit_r b)]
        by_cases hex : ∃ pos' : Fin Bnext, survNextRaw p pos' = cz
        · rcases hex with ⟨pos', hpos'⟩
          rw [← hpos']
          rw [find?_finRange_some_of_inj (survNextRaw p) (hsurvRaw_inj p) pos']
          have hb_eq : b = Fin.cast hPF.symm (joinBlockIdx p (survNextRaw p pos')) := by
            apply Fin.ext; dsimp only [b]; rw [hpos']
          have hz0 : ((π_r b).1).1 = 0 := by rw [hb_eq]; exact hsurvRaw_zero p pos'
          simp only [hz0, ne_eq, not_true_eq_false, ↓reduceIte]
          have hsmap : survMap b = .inr (joinBlockIdx p pos') := by
            dsimp only [survMap]
            rw [hsplit_b, ← hpos', find?_finRange_some_of_inj (survNextRaw p) (hsurvRaw_inj p) pos']
          rw [hsmap]; rfl
        · rw [find?_finRange_none_of_not_mem (survNextRaw p) cz hex]
          by_cases hnz : ((π_r b).1).1 ≠ 0
          · simp [hnz]
          · simp only [hnz, ↓reduceIte]
            have hsmap : survMap b = .inl isPos_r := by
              dsimp only [survMap]
              rw [hsplit_b, find?_finRange_none_of_not_mem (survNextRaw p) cz hex]
            rw [hsmap, hp]; simp [sumEval]
      · have hpf : isPos_r = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        have hall : (List.finRange st.B).all (fun pos => y_prev (joinBlockIdx b pos)) = true ↔
            ∀ pos : Fin st.B, evalProjVar false π_r (fun b' => sumEval y (survMap b')) b pos = true := by
          rw [List.all_eq_true]
          simp only [List.mem_finRange, true_implies, hyprev_eval, hpf]
        rw [hall, evalProjVar_neg_and π_r (fun b' => sumEval y (survMap b')) b (hhit_r b)]
        by_cases hex : ∃ pos' : Fin Bnext, survNextRaw p pos' = cz
        · rcases hex with ⟨pos', hpos'⟩
          rw [← hpos']
          rw [find?_finRange_some_of_inj (survNextRaw p) (hsurvRaw_inj p) pos']
          have hb_eq : b = Fin.cast hPF.symm (joinBlockIdx p (survNextRaw p pos')) := by
            apply Fin.ext; dsimp only [b]; rw [hpos']
          have hz0 : ((π_r b).1).1 = 0 := by rw [hb_eq]; exact hsurvRaw_zero p pos'
          simp only [hz0, ne_eq, not_true_eq_false, ↓reduceIte]
          have hsmap : survMap b = .inr (joinBlockIdx p pos') := by
            dsimp only [survMap]
            rw [hsplit_b, ← hpos', find?_finRange_some_of_inj (survNextRaw p) (hsurvRaw_inj p) pos']
          rw [hsmap]; rfl
        · rw [find?_finRange_none_of_not_mem (survNextRaw p) cz hex]
          by_cases hnz : ((π_r b).1).1 ≠ 0
          · simp [hnz]
          · simp only [hnz, ↓reduceIte]
            have hsmap : survMap b = .inl isPos_r := by
              dsimp only [survMap]
              rw [hsplit_b, find?_finRange_none_of_not_mem (survNextRaw p) cz hex]
            rw [hsmap, hpf]; simp [sumEval]
    cases his : isPos_r <;> simp only [his, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at *
    · simpa [his] using heval_side true (by simp [his])
    · simpa [his] using heval_side false (by simp [his])
  exact
    { B := Bnext
      hBpos := hBnext_pos
      hBbound := ⟨fun h => False.elim (Nat.succ_ne_zero r h), fun _ _ => le_refl _⟩
      dec := dec_next
      sig := .step sigFn
      hSigSpec := hSigSpec_next
      formTrees := formTreesNext
      hFormSpec := hFormSpec_next
      survEmbed := survNext
      hSurvInj := hsurvNext_inj
      hSipserBridge := hBridge_next }

/-- Iterate `stageInit` and `stageStep` through any round `r ≤ d` (`1 ≤ d`). -/
noncomputable def iterateStages (d m rowCount : Nat) (hd : 1 ≤ d) (hm : 2 ≤ m)
    (hRpos : 0 < rowCount) (hRle : rowCount ≤ 2 ^ m)
    (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (hMargin : (masterMarginPolyAux d topOPVs forms d).eval m < 2 ^ (m / 2)) :
    (r : Nat) → r ≤ d → SipserStageState d m rowCount hRpos topOPVs forms r
  | 0, _ => stageInit d m rowCount hd (Nat.le_trans (by omega : 1 ≤ 2) hm) hRpos topOPVs forms
  | r + 1, hr =>
      stageStep d m rowCount hd hm hRpos hRle topOPVs forms hMargin r (by omega)
        (iterateStages d m rowCount hd hm hRpos hRle topOPVs forms hMargin r (by omega))

/-- Bundled Håstad-collapsed Sipser environment for KPT / `S^i_2(α)` separation at depth
`d = i - 1` (`d : Nat`), compiling all `topOPVs` to `BlockDT`s of height `≤ Hmax < 2 ^ (m / 2)`
while preserving exponential column width `2 ^ (3 * m) ≤ B`. -/
structure SipserKPTWitness (d : Nat) (topOPVs : List (OPV1Task d)) (rowFun : Nat → Nat)
    (extraPoly : PolyBound) where
  -- Selected Sipser width parameter `m ≥ 6`.
  m : Nat
  -- `6 ≤ m` for arithmetic margins and `n_le_two_pow_half`.
  hm : 6 ≤ m
  -- Surviving column width per row (`2 ^ (3 * m) ≤ B`).
  B : Nat
  -- Positivity of `B`.
  hBpos : 0 < B
  -- Exponential column surplus `2 ^ (3 * m) ≤ B`.
  hBsurplus : 2 ^ (3 * m) ≤ B
  -- Uniform height bound across all collapsed `topOPVs` decision trees.
  Hmax : Nat
  -- Sub-exponential height margin `Hmax < 2 ^ (m / 2)`.
  hHmax : Hmax < 2 ^ (m / 2)
  -- Sub-exponential user margin `extraPoly.eval m < 2 ^ (m / 2)`.
  hExtra : extraPoly.eval m < 2 ^ (m / 2)
  -- Reference oracle decoder mapping oracle queries into `Fin (rowFun m * B)`.
  dec : Nat → Option (Sum Bool (Fin (rowFun m * B)))
  -- Injective embedding from surviving columns `Fin B` into full columns `Fin (2 ^ (4 * m))`.
  survEmbed : Fin (rowFun m) → Fin B → Fin (2 ^ (4 * m))
  -- Per-row injectivity of `survEmbed`.
  hSurvInj : ∀ row, Function.Injective (survEmbed row)
  -- Exact `BlockDT` compilation for every `task ∈ topOPVs` on `inMaxBLPoly`-bounded inputs.
  compileTask : ∀ (task : OPV1Task d), task ∈ topOPVs →
    (xs : Fin task.arity → Nat) → maxBitLen xs ≤ task.inMaxBLPoly.eval m →
    BlockDT (rowFun m * B) Nat
  -- Height and semantic specification of `compileTask`.
  hTaskSpec : ∀ (task : OPV1Task d) (ht : task ∈ topOPVs)
      (xs : Fin task.arity → Nat) (hxs : maxBitLen xs ≤ task.inMaxBLPoly.eval m),
    (compileTask task ht xs hxs).height ≤ Hmax ∧
    ∀ y : Fin (rowFun m * B) → Bool,
      (compileTask task ht xs hxs).eval y = evalRelOPV1_i (refOracle dec y) task.fn xs
  -- Exact `0`-layer collapse of `evalSipserSubGate` over `refOracle dec y`.
  hSipserBridge : ∀ (y : Fin (rowFun m * B) → Bool)
      (row : Fin (rowFun m)) (col : Fin (2 ^ (4 * m))),
    evalSipserSubGate (refOracle dec y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
      match (List.finRange B).find? (fun pos => decide (survEmbed row pos = col)) with
      | some pos => y (joinBlockIdx row pos)
      | none => false

/-- Bundled Håstad-collapsed Sipser environment for `T^i_2(α)` vs `S^{i+1}_2(α)` separation at
depth `d ≥ 1` (`rowCount = m + 1`), providing collapsed `BlockDT`s for both `topOPVs` and all
`Σ^b_{l+1}(α)` / `Π^b_{l+1}(α)` formula tasks (`l < d`). -/
structure SipserFormsWitness (d : Nat) (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (extraPoly : PolyBound) where
  -- Selected Sipser width parameter `m ≥ 6`.
  m : Nat
  -- `6 ≤ m` for arithmetic margins and `n_le_two_pow_half`.
  hm : 6 ≤ m
  -- Surviving column width per row (`2 ^ (3 * m) ≤ B`).
  B : Nat
  -- Positivity of `B`.
  hBpos : 0 < B
  -- Exponential column surplus `2 ^ (3 * m) ≤ B`.
  hBsurplus : 2 ^ (3 * m) ≤ B
  -- Uniform height bound across all collapsed `topOPVs` and `forms` decision trees.
  Hmax : Nat
  -- Sub-exponential height margin `Hmax < 2 ^ (m / 2)`.
  hHmax : Hmax < 2 ^ (m / 2)
  -- Sub-exponential user margin `extraPoly.eval m < 2 ^ (m / 2)`.
  hExtra : extraPoly.eval m < 2 ^ (m / 2)
  -- Reference oracle decoder mapping oracle queries into `Fin ((m + 1) * B)`.
  dec : Nat → Option (Sum Bool (Fin ((m + 1) * B)))
  -- Injective embedding from surviving columns `Fin B` into full columns `Fin (2 ^ (4 * m))`.
  survEmbed : Fin (m + 1) → Fin B → Fin (2 ^ (4 * m))
  -- Per-row injectivity of `survEmbed`.
  hSurvInj : ∀ row, Function.Injective (survEmbed row)
  -- Exact `BlockDT` compilation for every `task ∈ topOPVs`.
  compileTask : ∀ (task : OPV1Task d), task ∈ topOPVs →
    (xs : Fin task.arity → Nat) → maxBitLen xs ≤ task.inMaxBLPoly.eval m →
    BlockDT ((m + 1) * B) Nat
  -- Height and semantic specification of `compileTask`.
  hTaskSpec : ∀ (task : OPV1Task d) (ht : task ∈ topOPVs)
      (xs : Fin task.arity → Nat) (hxs : maxBitLen xs ≤ task.inMaxBLPoly.eval m),
    (compileTask task ht xs hxs).height ≤ Hmax ∧
    ∀ y : Fin ((m + 1) * B) → Bool,
      (compileTask task ht xs hxs).eval y = evalRelOPV1_i (refOracle dec y) task.fn xs
  -- Exact `BlockDT` decision trees for every `FormTask` (`l < d`).
  formTree : ∀ (l : Nat) (hl : l < d) (ft : FormTask (l + 1)), ft ∈ forms l hl →
    (ρ : Fin ft.ctx → Nat) → maxBitLen ρ ≤ ft.inMaxBLPoly.eval m →
    BlockDT ((m + 1) * B) Bool
  -- Height and `RelSat` specification of `formTree`.
  hFormSpec : ∀ (l : Nat) (hl : l < d) (ft : FormTask (l + 1)) (hft : ft ∈ forms l hl)
      (ρ : Fin ft.ctx → Nat) (hρ : maxBitLen ρ ≤ ft.inMaxBLPoly.eval m),
    (formTree l hl ft hft ρ hρ).height ≤ Hmax ∧
    ∀ y : Fin ((m + 1) * B) → Bool,
      ((formTree l hl ft hft ρ hρ).eval y = true ↔ RelSat (refOracle dec y) ρ ft.form)
  -- Exact `0`-layer collapse of `evalSipserSubGate` over `refOracle dec y`.
  hSipserBridge : ∀ (y : Fin ((m + 1) * B) → Bool)
      (row : Fin (m + 1)) (col : Fin (2 ^ (4 * m))),
    evalSipserSubGate (refOracle dec y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
      match (List.finRange B).find? (fun pos => decide (survEmbed row pos = col)) with
      | some pos => y (joinBlockIdx row pos)
      | none => false

private theorem six_le_of_seven_lt_half_exp {m : Nat} (h : 7 < 2 ^ (m / 2)) : 6 ≤ m := by
  by_contra hlt
  have hm5 : m ≤ 5 := by omega
  have hdiv : m / 2 ≤ 2 := by omega
  have hpow : 2 ^ (m / 2) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hdiv
  omega

private theorem stage_final_surplus {d m : Nat} (_hm : 6 ≤ m) (hd : 1 ≤ d)
    (topOPVs : List (OPV1Task d)) (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (hMargin : (masterMarginPolyAux d topOPVs forms d).eval m < 2 ^ (m / 2))
    {B : Nat} (hr : d - 1 < d)
    (hB : parentFan d m (d - 1) / (2 * (32 * (stageWidthPoly d topOPVs forms (d - 1) hr).eval m + 1)) + 1 ≤ B) :
    2 ^ (3 * m) ≤ B := by
  have hfan : parentFan d m (d - 1) = 2 ^ (4 * m) := by
    dsimp only [parentFan]
    have hnot : ¬ ((d - 1) + 1 < d) := by omega
    simp [hnot]
  have hst := stageQPoly_le_masterMarginPolyAux d topOPVs forms d (d - 1) hr hr m
  have hqle : 32 * (stageWidthPoly d topOPVs forms (d - 1) hr).eval m + 1 ≤
      (stageQPoly d topOPVs forms (d - 1) hr).eval m := by
    dsimp only [stageQPoly]
    have hadd := PolyBound.le_eval_add ((PolyBound.const 31).mul
      (stageWidthPoly d topOPVs forms (d - 1) hr)) (PolyBound.const 0) m
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hadd
    omega
  have hqlt : 2 * (32 * (stageWidthPoly d topOPVs forms (d - 1) hr).eval m + 1) < 2 ^ m := by
    have hm2 : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)
    have h16 : 2 * (32 * (stageWidthPoly d topOPVs forms (d - 1) hr).eval m + 1) ≤
        16 * (stageQPoly d topOPVs forms (d - 1) hr).eval m := by omega
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt h16 (Nat.lt_of_le_of_lt hst hMargin)) hm2
  rw [hfan] at hB
  have hdiv : 2 ^ (3 * m) ≤ 2 ^ (4 * m) / 2 ^ m := by
    rw [show 4 * m = 3 * m + m by omega, Nat.pow_add, Nat.mul_div_cancel _ (Nat.pow_pos (by omega))]
  have hmono : 2 ^ (4 * m) / 2 ^ m ≤
      2 ^ (4 * m) / (2 * (32 * (stageWidthPoly d topOPVs forms (d - 1) hr).eval m + 1)) :=
    Nat.div_le_div_left (Nat.le_of_lt hqlt) (by omega)
  omega

/-- General `1 ≤ d` collapse theorem producing both collapsed `topOPVs` and collapsed `forms`. -/
theorem sipser_d_layer_collapse_general (d : Nat) (hd : 1 ≤ d)
    (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (rowFun : Nat → Nat) (hR : ∀ m, 0 < rowFun m ∧ rowFun m ≤ 2 ^ m)
    (extraPoly : PolyBound) :
    ∃ (m : Nat) (_hm : 6 ≤ m) (B Hmax : Nat),
      0 < B ∧ 2 ^ (3 * m) ≤ B ∧ Hmax < 2 ^ (m / 2) ∧ extraPoly.eval m < 2 ^ (m / 2) ∧
      ∃ (dec : Nat → Option (Sum Bool (Fin (rowFun m * B))))
        (survEmbed : Fin (rowFun m) → Fin B → Fin (2 ^ (4 * m))),
        (∀ row, Function.Injective (survEmbed row)) ∧
        (∀ (task : OPV1Task d), task ∈ topOPVs →
          (xs : Fin task.arity → Nat) → maxBitLen xs ≤ task.inMaxBLPoly.eval m →
          ∃ dt : BlockDT (rowFun m * B) Nat,
            dt.height ≤ Hmax ∧
            ∀ y : Fin (rowFun m * B) → Bool,
              dt.eval y = evalRelOPV1_i (refOracle dec y) task.fn xs) ∧
        (∀ (l : Nat) (hl : l < d) (ft : FormTask (l + 1)), ft ∈ forms l hl →
          (ρ : Fin ft.ctx → Nat) → maxBitLen ρ ≤ ft.inMaxBLPoly.eval m →
          ∃ dt : BlockDT (rowFun m * B) Bool,
            dt.height ≤ Hmax ∧
            ∀ y : Fin (rowFun m * B) → Bool,
              (dt.eval y = true ↔ RelSat (refOracle dec y) ρ ft.form)) ∧
        (∀ (y : Fin (rowFun m * B) → Bool) (row : Fin (rowFun m)) (col : Fin (2 ^ (4 * m))),
          evalSipserSubGate (refOracle dec y) 0 d true (2 ^ m - 1) (vec2 row.1 col.1) =
            match (List.finRange B).find? (fun pos => decide (survEmbed row pos = col)) with
            | some pos => y (joinBlockIdx row pos)
            | none => false) := by
  let P1 := (masterMarginPolyAux d topOPVs forms d).add (topOPVMaxHeightPoly d topOPVs forms)
  let P2 := P1.add (stagePrevDepthPoly d topOPVs forms d)
  let P3 := P2.add extraPoly
  let Ptotal := P3.add (PolyBound.const 6)
  obtain ⟨m, hm2, hmLt⟩ := poly_lt_half_exp_eventually Ptotal
  dsimp only [Ptotal] at hmLt
  have hadd3 := PolyBound.le_eval_add P3 (PolyBound.const 6) m
  have hadd2 := PolyBound.le_eval_add P2 extraPoly m
  have hadd1 := PolyBound.le_eval_add P1 (stagePrevDepthPoly d topOPVs forms d) m
  have hadd0 := PolyBound.le_eval_add (masterMarginPolyAux d topOPVs forms d)
    (topOPVMaxHeightPoly d topOPVs forms) m
  have hP3lt : P3.eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hadd3) hmLt
  have h6lt : (PolyBound.const 6).eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hadd3) hmLt
  rw [PolyBound.eval_const] at h6lt
  have hm6 : 6 ≤ m := six_le_of_seven_lt_half_exp h6lt
  have hP2lt : P2.eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hadd2) hP3lt
  have hExtraLt : extraPoly.eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hadd2) hP3lt
  have hP1lt : P1.eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hadd1) hP2lt
  have hPrevLt : (stagePrevDepthPoly d topOPVs forms d).eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hadd1) hP2lt
  have hMargin : (masterMarginPolyAux d topOPVs forms d).eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hadd0) hP1lt
  have hTopLt : (topOPVMaxHeightPoly d topOPVs forms).eval m < 2 ^ (m / 2) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hadd0) hP1lt
  have hRpos := (hR m).1
  have hRle := (hR m).2
  let st := iterateStages d m (rowFun m) hd hm2 hRpos hRle topOPVs forms hMargin d (Nat.le_refl d)
  have hOB_eq : outerBox d m (rowFun m) d = rowFun m := by
    dsimp only [outerBox]; simp [Nat.lt_irrefl]
  have hFan_eq : stageThinnedFan d m d = 2 ^ (4 * m) := by
    dsimp only [stageThinnedFan, parentFan]
    have hne : d ≠ 0 := by omega
    have hnot : ¬ (d - 1 + 1 < d) := by omega
    simp [hne, hnot]
  let Hmax := max ((topOPVMaxHeightPoly d topOPVs forms).eval m)
      ((stagePrevDepthPoly d topOPVs forms d).eval m)
  have hHmaxLt : Hmax < 2 ^ (m / 2) := max_lt hTopLt hPrevLt
  have hBsur : 2 ^ (3 * m) ≤ st.B := by
    have hr : d - 1 < d := by omega
    exact stage_final_surplus hm6 hd topOPVs forms hMargin hr (st.hBbound.2 (by omega) hr)
  let dec : Nat → Option (Sum Bool (Fin (rowFun m * st.B))) :=
    fun q => (st.dec q).map fun s => match s with
      | .inl b => .inl b
      | .inr idx => .inr (Fin.cast (by rw [hOB_eq]) idx)
  have href_eq : ∀ y : Fin (rowFun m * st.B) → Bool,
      refOracle dec y = refOracle st.dec (fun idx => y (Fin.cast (by rw [hOB_eq]) idx)) := by
    intro y; funext q
    dsimp only [refOracle, dec]
    cases st.dec q with
    | none => rfl
    | some s => cases s <;> rfl
  let survEmbed : Fin (rowFun m) → Fin st.B → Fin (2 ^ (4 * m)) :=
    fun row pos => Fin.cast hFan_eq (st.survEmbed (Fin.cast hOB_eq.symm row) pos)
  have hSurvInj : ∀ row, Function.Injective (survEmbed row) := by
    intro row p₁ p₂ heq
    apply st.hSurvInj (Fin.cast hOB_eq.symm row)
    exact Fin.ext (by simpa [survEmbed] using congrArg Fin.val heq)
  refine ⟨m, hm6, st.B, Hmax, st.hBpos, hBsur, hHmaxLt, hExtraLt, dec, survEmbed, hSurvInj, ?_, ?_, ?_⟩
  · intro task ht xs hxs
    let S_d := (stagePrevDepthPoly d topOPVs forms d).eval m
    have hok : SigSpecOK st.dec S_d st.sig task.fn (task.inMaxBLPoly.eval m) := by
      apply stage_sigSpecOK topOPVs forms d (Nat.le_refl d) st.dec st.sig st.hSigSpec task.fn
        task.inMaxBLPoly
      intro _ hr sc hsc
      cases d with
      | zero => omega
      | succ d0 =>
          dsimp only [collectCallsAny] at hsc
          have hunf : sigmaCallsAbove (d0 + 1) topOPVs forms d0 hr =
              topOPVs.flatMap (fun t => collectSigmaCalls t.fn t.inMaxBLPoly) := by
            rw [sigmaCallsAbove]
            have hnot : ¬ (d0 + 1 < d0 + 1) := by omega
            simp only [hnot, ↓reduceDIte]
          change sc ∈ sigmaCallsAbove (d0 + 1) topOPVs forms d0 hr
          rw [hunf]
          exact List.mem_flatMap.mpr ⟨task, ht, hsc⟩
    have hcomp := compileOPV1DT_spec st.dec S_d st.sig task.fn xs (task.inMaxBLPoly.eval m) hxs hok
    have hD_eq : outerBox d m (rowFun m) d * st.B = rowFun m * st.B := by rw [hOB_eq]
    let dt := restrictMapDT (fun idx : Fin (outerBox d m (rowFun m) d * st.B) =>
      (.inr (Fin.cast hD_eq idx) : Sum Bool (Fin (rowFun m * st.B))))
      (compileOPV1DT st.dec st.sig task.fn xs)
    refine ⟨dt, ?_, fun y => ?_⟩
    · have hht : (compileOPV1DT st.dec st.sig task.fn xs).height ≤ Hmax := by
        have hmemH : (opv1HeightPoly task.fn).comp task.inMaxBLPoly ∈
            topOPVs.map (fun t => (opv1HeightPoly t.fn).comp t.inMaxBLPoly) :=
          List.mem_map.mpr ⟨task, ht, rfl⟩
        have hleH := Nat.le_trans (PolyBound.le_eval_comp _ _ m) (le_eval_listMaxPoly hmemH m)
        have hprev_le : S_d + 1 ≤ ((stagePrevDepthPoly d topOPVs forms d).add (PolyBound.const 0)).eval m := by
          have hadd := PolyBound.le_eval_add (stagePrevDepthPoly d topOPVs forms d) (PolyBound.const 0) m
          rw [PolyBound.eval_const] at hadd; exact hadd
        have htop : (S_d + 1) * (opv1HeightPoly task.fn).eval (task.inMaxBLPoly.eval m) ≤
            (topOPVMaxHeightPoly d topOPVs forms).eval m := by
          dsimp only [topOPVMaxHeightPoly]
          rw [PolyBound.eval_mul]
          exact Nat.mul_le_mul hprev_le hleH
        exact Nat.le_trans hcomp.1 (Nat.le_trans htop (le_max_left _ _))
      exact Nat.le_trans (height_restrictMapDT_le _ _) hht
    · dsimp only [dt]
      rw [eval_restrictMapDT, href_eq y]
      have hsub : (fun b => sumEval y (.inr (Fin.cast hD_eq b))) =
          fun idx => y (Fin.cast (by rw [hOB_eq]) idx) := by
        funext b; rfl
      rw [hsub, hcomp.2]
  · intro l hl ft hft ρ hρ
    obtain ⟨hh, hev⟩ := st.hFormSpec l hl hl ft hft ρ hρ
    have hD_eq : outerBox d m (rowFun m) d * st.B = rowFun m * st.B := by rw [hOB_eq]
    let dt := restrictMapDT (fun idx : Fin (outerBox d m (rowFun m) d * st.B) =>
      (.inr (Fin.cast hD_eq idx) : Sum Bool (Fin (rowFun m * st.B))))
      (st.formTrees l hl hl ft hft ρ hρ)
    have hleH : (stageSwitchPoly d topOPVs forms l hl).eval m ≤ Hmax :=
      Nat.le_trans (stageSwitchPoly_le_stagePrevDepthPoly d topOPVs forms d l hl hl m) (le_max_right _ _)
    refine ⟨dt, Nat.le_trans (height_restrictMapDT_le _ _) (Nat.le_trans hh hleH), fun y => ?_⟩
    dsimp only [dt]
    rw [eval_restrictMapDT, href_eq y]
    have hsub : (fun b => sumEval y (.inr (Fin.cast hD_eq b))) =
        fun idx => y (Fin.cast (by rw [hOB_eq]) idx) := by
      funext b; rfl
    rw [hsub]
    exact hev _
  · intro y row col
    rw [href_eq y]
    have hbr := st.hSipserBridge (fun idx => y (Fin.cast (by rw [hOB_eq]) idx)) row col
    rw [hbr]
    have h0sub : d - d = 0 := Nat.sub_self d
    rw [h0sub]
    dsimp only [runSipserPrefix, stageTailFn]
    have hpack : stageOuterPack d m (rowFun m) hRpos d [row.1, col.1] = Fin.cast hOB_eq.symm row := by
      apply Fin.ext
      dsimp only [stageOuterPack]
      have hnot : ¬ (d < d) := Nat.lt_irrefl d
      simp only [Fin.val_cast, hnot, ↓reduceDIte]
      exact Nat.mod_eq_of_lt row.2
    have hcoord : stageCoordAt d m d [row.1, col.1] = Fin.cast hFan_eq.symm col := by
      apply Fin.ext
      dsimp only [stageCoordAt]
      rw [h0sub]
      simp only [Fin.val_cast, Nat.zero_add, List.getD, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, hFan_eq]
      exact Nat.mod_eq_of_lt col.2
    rw [hpack, hcoord]
    have hfind : (List.finRange st.B).find? (fun pos =>
        decide (st.survEmbed (Fin.cast hOB_eq.symm row) pos = Fin.cast hFan_eq.symm col)) =
        (List.finRange st.B).find? (fun pos => decide (survEmbed row pos = col)) := by
      congr 1; funext pos
      dsimp only [survEmbed]
      simp [Fin.ext_iff]
    rw [hfind, h0sub]
    cases hfd : (List.finRange st.B).find? (fun pos => decide (survEmbed row pos = col)) with
    | none => simp
    | some pos =>
        simp only
        congr 1

/-- Relativized `d`-layer Håstad collapse theorem for KPT / `S^i_2(α)` separation, supporting
BOTH `d = 0` (`i = 1`, `FP^α`) and `1 ≤ d` (`i ≥ 2`, `FP^{Σᵖ_d(α)}`) uniformly. -/
theorem sipser_kpt_collapse (d : Nat) (topOPVs : List (OPV1Task d))
    (rowFun : Nat → Nat) (hR : ∀ m, 0 < rowFun m ∧ rowFun m ≤ 2 ^ m)
    (extraPoly : PolyBound) :
    Nonempty (SipserKPTWitness d topOPVs rowFun extraPoly) := by
  cases d with
  | zero =>
      let topH := listMaxPoly (topOPVs.map fun t => (opv1HeightPoly t.fn).comp t.inMaxBLPoly)
      let Ptot := (topH.add extraPoly).add (PolyBound.const 6)
      obtain ⟨m, _, hmLt⟩ := poly_lt_half_exp_eventually Ptot
      dsimp only [Ptot] at hmLt
      have h1 := PolyBound.le_eval_add topH extraPoly m
      have h2 := PolyBound.le_eval_add (topH.add extraPoly) (PolyBound.const 6) m
      have h12 : (topH.add extraPoly).eval m < 2 ^ (m / 2) :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h2) hmLt
      have h6lt : (PolyBound.const 6).eval m < 2 ^ (m / 2) :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h2) hmLt
      rw [PolyBound.eval_const] at h6lt
      have hm6 : 6 ≤ m := six_le_of_seven_lt_half_exp h6lt
      have htopLt : topH.eval m < 2 ^ (m / 2) :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) h1) h12
      have hExLt : extraPoly.eval m < 2 ^ (m / 2) :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h1) h12
      let B := 2 ^ (3 * m)
      have hBpos : 0 < B := Nat.pow_pos (by omega)
      let survEmbed : Fin (rowFun m) → Fin B → Fin (2 ^ (4 * m)) := fun _ pos =>
        ⟨pos.1, Nat.lt_of_lt_of_le pos.2 (Nat.pow_le_pow_right (by omega) (by omega))⟩
      have hSurvInj : ∀ row, Function.Injective (survEmbed row) := fun row p₁ p₂ h =>
        Fin.ext (by simpa [survEmbed] using congrArg Fin.val h)
      let decStep : (∀ j : Fin 2, Fin (sipserDimFan 0 m (rowFun m) j)) → Sum Bool (Fin (rowFun m * B)) :=
        fun v =>
          if h : (v 1).1 < B then
            .inr (joinBlockIdx
              ⟨(v 0).1, by have h0 := (v 0).2; simp only [sipserDimFan] at h0; exact h0⟩
              ⟨(v 1).1, h⟩)
          else .inl false
      let dec : Nat → Option (Sum Bool (Fin (rowFun m * B))) := fun q =>
        (decodeSipserCoord 0 m (rowFun m) q).map decStep
      refine ⟨{
        m := m
        hm := hm6
        B := B
        hBpos := hBpos
        hBsurplus := le_refl _
        Hmax := topH.eval m
        hHmax := htopLt
        hExtra := hExLt
        dec := dec
        survEmbed := survEmbed
        hSurvInj := hSurvInj
        compileTask := fun task _ xs _ => compileOPV1DT dec (.base (D := rowFun m * B)) task.fn xs
        hTaskSpec := fun task ht xs hxs => by
          have hok : SigSpecOK dec 0 (.base (D := rowFun m * B)) task.fn (task.inMaxBLPoly.eval m) :=
            sigSpecOK_base dec 0 task.fn (task.inMaxBLPoly.eval m)
          have hcomp := compileOPV1DT_spec dec 0 .base task.fn xs (task.inMaxBLPoly.eval m) hxs hok
          have hmem : (opv1HeightPoly task.fn).comp task.inMaxBLPoly ∈
              topOPVs.map (fun t => (opv1HeightPoly t.fn).comp t.inMaxBLPoly) :=
            List.mem_map.mpr ⟨task, ht, rfl⟩
          have hle := Nat.le_trans (PolyBound.le_eval_comp _ _ m) (le_eval_listMaxPoly hmem m)
          refine ⟨Nat.le_trans hcomp.1 (by simpa using hle), hcomp.2⟩
        hSipserBridge := fun y row col => by
          rw [evalSipserSubGate_eq_runSipserPrefix (refOracle dec y) 0 0 true m (by omega) (vec2 row.1 col.1)]
          have hvec : finVecToList 2 (vec2 row.1 col.1) = [row.1, col.1] := rfl
          rw [hvec]
          dsimp only [runSipserPrefix]
          let v : ∀ j : Fin 2, Fin (sipserDimFan 0 m (rowFun m) j) := fun j =>
            if h0 : j.1 = 0 then
              Fin.cast (by simp [sipserDimFan, h0] : rowFun m = sipserDimFan 0 m (rowFun m) j) row
            else
              have h1 : j.1 = 1 := by omega
              Fin.cast (by simp [sipserDimFan, h1] : 2 ^ (4 * m) = sipserDimFan 0 m (rowFun m) j) col
          have hpack : packList [row.1, col.1] = packFin 2 (fun j => (v j).1) := by
            simp only [packList, packFin, v, ↓reduceDIte, Fin.val_cast]
            have hne : ((1 : Fin 2) : Nat) ≠ 0 := by decide
            simp [hne]
          have hdec : decodeSipserCoord 0 m (rowFun m) (packList [row.1, col.1]) = some v := by
            rw [hpack]; exact decodeSipserCoord_packFin 0 m (rowFun m) v
          have hv1 : (v 1).1 = col.1 := by
            have hne : ((1 : Fin 2) : Nat) ≠ 0 := by decide
            simp [v, hne]
          have hv0 : (v 0).1 = row.1 := by simp [v]
          by_cases hlt : col.1 < B
          · have hv1lt : (v 1).1 < B := by rw [hv1]; exact hlt
            have hrow_eq : (⟨(v 0).1, by
                have h0 := (v 0).2; simp only [sipserDimFan] at h0; exact h0⟩ : Fin (rowFun m)) = row :=
              Fin.ext hv0
            have hsurv_eq : survEmbed row ⟨(v 1).1, hv1lt⟩ = col := by
              apply Fin.ext; exact hv1
            have hfind : (List.finRange B).find? (fun pos => decide (survEmbed row pos = col)) =
                some ⟨(v 1).1, hv1lt⟩ := by
              rw [← hsurv_eq]
              exact find?_finRange_some_of_inj (survEmbed row) (hSurvInj row) _
            have href_val : refOracle dec y (packList [row.1, col.1]) =
                if y (joinBlockIdx row ⟨(v 1).1, hv1lt⟩) then 1 else 0 := by
              dsimp only [refOracle, dec]
              rw [hdec]
              simp only [Option.map, decStep, hv1lt, ↓reduceDIte, hrow_eq]
            simp only [href_val, hfind]
            cases hy : y (joinBlockIdx row ⟨(v 1).1, hv1lt⟩) <;> simp [hy]
          · have hv1nlt : ¬ (v 1).1 < B := by rw [hv1]; exact hlt
            have hnomem : ¬ ∃ pos : Fin B, survEmbed row pos = col := by
              rintro ⟨pos, hpos⟩
              have hval := congrArg Fin.val hpos
              dsimp only [survEmbed] at hval
              omega
            have href_val : refOracle dec y (packList [row.1, col.1]) = 0 := by
              dsimp only [refOracle, dec]
              rw [hdec]
              simp only [Option.map, decStep, hv1nlt, ↓reduceDIte]
              rfl
            simp only [href_val, find?_finRange_none_of_not_mem (survEmbed row) col hnomem]
            decide }⟩
  | succ d0 =>
      let forms : ∀ l' : Nat, l' < d0 + 1 → List (FormTask (l' + 1)) := fun _ _ => []
      rcases sipser_d_layer_collapse_general (d0 + 1) (Nat.succ_pos d0) topOPVs forms rowFun hR extraPoly
        with ⟨m, hm, B, Hmax, hBpos, hBsur, hHmax, hEx, dec, surv, hInj, hTask, _, hBridge⟩
      exact ⟨{
        m := m
        hm := hm
        B := B
        hBpos := hBpos
        hBsurplus := hBsur
        Hmax := Hmax
        hHmax := hHmax
        hExtra := hEx
        dec := dec
        survEmbed := surv
        hSurvInj := hInj
        compileTask := fun task ht xs hxs => Classical.choose (hTask task ht xs hxs)
        hTaskSpec := fun task ht xs hxs => Classical.choose_spec (hTask task ht xs hxs)
        hSipserBridge := hBridge }⟩

/-- Relativized `d`-layer Håstad collapse theorem (`1 ≤ d`, `rowCount = m + 1`) for
`T^i_2(α) ⊊ S^{i+1}_2(α)` separation via `BBΠ^b_i(α)`. -/
theorem sipser_forms_collapse (d : Nat) (hd : 1 ≤ d)
    (topOPVs : List (OPV1Task d))
    (forms : ∀ l' : Nat, l' < d → List (FormTask (l' + 1)))
    (extraPoly : PolyBound) :
    Nonempty (SipserFormsWitness d topOPVs forms extraPoly) := by
  let rowFun : Nat → Nat := fun m => m + 1
  have hR : ∀ m, 0 < rowFun m ∧ rowFun m ≤ 2 ^ m := fun m => by
    refine ⟨Nat.succ_pos m, ?_⟩
    induction m with
    | zero => decide
    | succ k ih =>
        dsimp only [rowFun] at ih ⊢
        have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by omega)
        rw [Nat.pow_succ]; omega
  rcases sipser_d_layer_collapse_general d hd topOPVs forms rowFun hR extraPoly
    with ⟨m, hm, B, Hmax, hBpos, hBsur, hHmax, hEx, dec, surv, hInj, hTask, hForm, hBridge⟩
  exact ⟨{
    m := m
    hm := hm
    B := B
    hBpos := hBpos
    hBsurplus := hBsur
    Hmax := Hmax
    hHmax := hHmax
    hExtra := hEx
    dec := dec
    survEmbed := surv
    hSurvInj := hInj
    compileTask := fun task ht xs hxs => Classical.choose (hTask task ht xs hxs)
    hTaskSpec := fun task ht xs hxs => Classical.choose_spec (hTask task ht xs hxs)
    formTree := fun l hl ft hft ρ hρ => Classical.choose (hForm l hl ft hft ρ hρ)
    hFormSpec := fun l hl ft hft ρ hρ => Classical.choose_spec (hForm l hl ft hft ρ hρ)
    hSipserBridge := hBridge }⟩

end PNP.RelativizedSipserCollapseDriver
