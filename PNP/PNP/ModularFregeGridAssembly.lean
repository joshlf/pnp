/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularFregeGridRefutation

/-!
# 4D-Grid Block Assembly & Depth-`6` `2 ^ (40 · m^{3/2})` `AC⁰`-Frege `gridTseitin` Refutation

Assembles the 3-level `(L3, L2, L1) = (j^3, j^3, 8 · j^2)` block partition of `grid4Graph (j^2)`,
derives `[] ⊢ [l3Formula (b3Grid j hj) true]`, eliminates all edges via `pushElimEdgesList`,
refutes the resulting all-false `l3Formula` via `pushXorFlatEvalFalse`, and establishes
`gridTseitin_ac0PKFrege_depth6_subexp`.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModularFregeGridAssembly

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BussFregePHP
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeRefutations
open PNP.ModularFregeSeparations
open PNP.ModularFregeXorFlatCore
open PNP.ModularFregeGridRefutation

/-! ### Generic Equivalence-Pair Collection -/

private structure PairOut {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (F : AC02Formula n) (bVal : Bool) (bound : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  iLR : Nat
  iRL : Nat
  extra : List (AC0FregeStep n)
  steps_eq : builder.steps = b.steps ++ extra
  extra_le : extra.length ≤ bound
  valid_LR : ac0FregeGet (ac0FregeRun [] builder.steps) iLR = some ⟨[F], [.const bVal]⟩
  valid_RL : ac0FregeGet (ac0FregeRun [] builder.steps) iRL = some ⟨[.const bVal], [F]⟩

private structure PairAccOut {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (mkF : α → AC02Formula n) (mkB : α → Bool)
    (xs : List α) (bound : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  idxs : List (Nat × Nat)
  len_eq : idxs.length = xs.length
  extra : List (AC0FregeStep n)
  steps_eq : builder.steps = b.steps ++ extra
  extra_le : extra.length ≤ bound
  valid_all : ∀ (k : Nat) (hk : k < xs.length),
    ac0FregeGet (ac0FregeRun [] builder.steps) (idxs[k]'(by omega)).1 =
      some ⟨[mkF (xs[k]'hk)], [.const (mkB (xs[k]'hk))]⟩ ∧
    ac0FregeGet (ac0FregeRun [] builder.steps) (idxs[k]'(by omega)).2 =
      some ⟨[.const (mkB (xs[k]'hk))], [mkF (xs[k]'hk)]⟩

private def pushCollectPairs {α : Type} {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (mkF : α → AC02Formula n) (mkB : α → Bool) (perB : Nat)
    (mkOne : ∀ (b0 : AC0FregeBuilder cnf d maxSz) (x : α), PairOut b0 (mkF x) (mkB x) perB) :
    ∀ (xs : List α) (b : AC0FregeBuilder cnf d maxSz),
      PairAccOut b mkF mkB xs (xs.length * perB)
  | [], b =>
      { builder := b
        idxs := []
        len_eq := rfl
        extra := []
        steps_eq := (List.append_nil _).symm
        extra_le := by simp
        valid_all := fun _ hk => by cases hk }
  | x :: xs, b => by
      have o1 := mkOne b x
      have o2 := pushCollectPairs mkF mkB perB mkOne xs o1.builder
      refine {
        builder := o2.builder
        idxs := (o1.iLR, o1.iRL) :: o2.idxs
        len_eq := by simp [o2.len_eq]
        extra := o1.extra ++ o2.extra
        steps_eq := by rw [o2.steps_eq, o1.steps_eq, List.append_assoc]
        extra_le := by
          have h1 := o1.extra_le
          have h2 := o2.extra_le
          simp only [List.length_append, List.length_cons, Nat.succ_mul]
          omega
        valid_all := fun k hk => ?_ }
      cases k with
      | zero =>
        exact ⟨by
          have hg := ac0FregeRun_mono_get o1.builder.steps o2.extra o1.iLR _ o1.valid_LR
          rw [← o2.steps_eq] at hg; exact hg,
        by
          have hg := ac0FregeRun_mono_get o1.builder.steps o2.extra o1.iRL _ o1.valid_RL
          rw [← o2.steps_eq] at hg; exact hg⟩
      | succ k' => exact o2.valid_all k' (Nat.succ_lt_succ_iff.mp hk)

private def pairOfPosTheorem {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (F : AC02Formula n) (hF_nx : F.hasNoXor = true) (hF_d : F.depth ≤ d)
    (hsz : F.size + 4 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iF : Nat)
    (hiF : ac0FregeGet (ac0FregeRun [] b.steps) iF = some ⟨[], [F]⟩) :
    PairOut b F true 3 := by
  have oT := pushConstTrueR (by omega) b
  have oLR := pushStruct [] [.const true] [F] [.const true]
    (fun _ h => by cases h) (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; rfl)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_d)
    (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oT.builder oT.idx oT.valid_get
  have hiF' : ac0FregeGet (ac0FregeRun [] oLR.builder.steps) iF = some ⟨[], [F]⟩ := by
    have hg := ac0FregeRun_mono_get b.steps (oT.extra ++ oLR.extra) iF _ hiF
    rw [← List.append_assoc, ← oT.steps_eq, ← oLR.steps_eq] at hg; exact hg
  have oRL := pushStruct [] [F] [.const true] [F]
    (fun _ h => by cases h) (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; rfl)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oLR.builder iF hiF'
  have hoLR_at : ac0FregeGet (ac0FregeRun [] oRL.builder.steps) oLR.idx =
      some ⟨[F], [.const true]⟩ := by
    have hg := ac0FregeRun_mono_get oLR.builder.steps oRL.extra oLR.idx _ oLR.valid_get
    rw [← oRL.steps_eq] at hg; exact hg
  exact {
    builder := oRL.builder
    iLR := oLR.idx
    iRL := oRL.idx
    extra := oT.extra ++ oLR.extra ++ oRL.extra
    steps_eq := by rw [oRL.steps_eq, oLR.steps_eq, oT.steps_eq]; simp [List.append_assoc]
    extra_le := by
      have h1 := oT.extra_le; have h2 := oLR.extra_le; have h3 := oRL.extra_le
      simp only [List.length_append]; omega
    valid_LR := hoLR_at
    valid_RL := oRL.valid_get }

private def pairOfRefuted {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (F : AC02Formula n) (hF_nx : F.hasNoXor = true) (hF_d : F.depth ≤ d)
    (hsz : F.size + 4 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iF : Nat)
    (hiF : ac0FregeGet (ac0FregeRun [] b.steps) iF = some ⟨[F], []⟩) :
    PairOut b F false 3 := by
  have oLR := pushStruct [F] [] [F] [.const false]
    (fun _ h => h) (fun _ h => by cases h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; rfl)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_d)
    (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    b iF hiF
  have oF := pushConstFalseL (by omega) oLR.builder
  have oRL := pushStruct [.const false] [] [.const false] [F]
    (fun _ h => h) (fun _ h => by cases h)
    (fun _ h => by rcases List.mem_singleton.mp h; rfl)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oF.builder oF.idx oF.valid_get
  have hoLR_at : ac0FregeGet (ac0FregeRun [] oRL.builder.steps) oLR.idx =
      some ⟨[F], [.const false]⟩ := by
    have hg := ac0FregeRun_mono_get oLR.builder.steps (oF.extra ++ oRL.extra) oLR.idx _ oLR.valid_get
    rw [← List.append_assoc, ← oF.steps_eq, ← oRL.steps_eq] at hg; exact hg
  exact {
    builder := oRL.builder
    iLR := oLR.idx
    iRL := oRL.idx
    extra := oLR.extra ++ oF.extra ++ oRL.extra
    steps_eq := by rw [oRL.steps_eq, oF.steps_eq, oLR.steps_eq]; simp [List.append_assoc]
    extra_le := by
      have h1 := oLR.extra_le; have h2 := oF.extra_le; have h3 := oRL.extra_le
      simp only [List.length_append]; omega
    valid_LR := hoLR_at
    valid_RL := oRL.valid_get }

private def pairOfNegXorFlat {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs : List (AC02Formula n))
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hsz : (xorFlat fs true).size + (xorFlat fs false).size +
      4 * (AC02Formula.size.sumSize fs + fs.length) + 12 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iNeg : Nat)
    (hiNeg : ac0FregeGet (ac0FregeRun [] b.steps) iNeg = some ⟨[], [xorFlat fs false]⟩) :
    PairOut b (xorFlat fs true) false (2 ^ (2 * fs.length) * (4 * fs.length + 12) + 8) := by
  have oDL := pushXorFlatDualL hd2 fs true hfs_nx hfs_d hsz b
  have hT_nx : (xorFlat fs true).hasNoXor = true := xorFlat_hasNoXor fs true hfs_nx
  have hF_nx : (xorFlat fs false).hasNoXor = true := xorFlat_hasNoXor fs false hfs_nx
  have hT_d : (xorFlat fs true).depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fs true (D := d - 2) fun f hf => by have := hfs_d f hf; omega) (by omega)
  have hF_d : (xorFlat fs false).depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fs false (D := d - 2) fun f hf => by have := hfs_d f hf; omega) (by omega)
  have hiNeg' : ac0FregeGet (ac0FregeRun [] oDL.builder.steps) iNeg = some ⟨[], [xorFlat fs false]⟩ :=
    BuilderExtends.get ⟨oDL.extra, oDL.steps_eq⟩ hiNeg
  have oW := pushStruct [] [xorFlat fs false] [xorFlat fs true] [xorFlat fs false]
    (fun _ h => by cases h) (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hT_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hT_d)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hF_d)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oDL.builder iNeg hiNeg'
  have hoDL_at : ac0FregeGet (ac0FregeRun [] oW.builder.steps) oDL.idx =
      some ⟨[xorFlat fs true, xorFlat fs false], []⟩ :=
    BuilderExtends.get ⟨oW.extra, oW.steps_eq⟩ (by simpa using oDL.valid_get)
  have oSw := pushStruct [xorFlat fs true, xorFlat fs false] []
    [xorFlat fs false, xorFlat fs true] []
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp h1; exact List.mem_cons_self)
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1; exact hF_nx
      rcases List.mem_singleton.mp h1; exact hT_nx)
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1; exact hF_d
      rcases List.mem_singleton.mp h1; exact hT_d)
    (fun _ h => by cases h)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oW.builder oDL.idx hoDL_at
  have hoW_at : ac0FregeGet (ac0FregeRun [] oSw.builder.steps) oW.idx =
      some ⟨[xorFlat fs true], [xorFlat fs false]⟩ :=
    BuilderExtends.get ⟨oSw.extra, oSw.steps_eq⟩ oW.valid_get
  have oCut := pushCut (xorFlat fs false) [xorFlat fs true] []
    (fun _ h => by rcases List.mem_singleton.mp h; exact hT_d) (fun _ h => by cases h)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oSw.builder oW.idx oSw.idx hoW_at oSw.valid_get
  have hF_pos := xorFlat_size_pos fs false
  have oPr := pairOfRefuted (xorFlat fs true) hT_nx hT_d (by omega) oCut.builder oCut.idx oCut.valid_get
  exact {
    builder := oPr.builder
    iLR := oPr.iLR
    iRL := oPr.iRL
    extra := oDL.extra ++ oW.extra ++ oSw.extra ++ oCut.extra ++ oPr.extra
    steps_eq := by
      rw [oPr.steps_eq, oCut.steps_eq, oSw.steps_eq, oW.steps_eq, oDL.steps_eq]
      simp [List.append_assoc]
    extra_le := by
      have h1 := oDL.extra_le; have h2 := oW.extra_le; have h3 := oSw.extra_le
      have h4 := oCut.extra_le; have h5 := oPr.extra_le
      simp only [List.length_append]
      omega
    valid_LR := oPr.valid_LR
    valid_RL := oPr.valid_RL }

/-! ### 4D-Grid Vertex Partition & Exact Edge Double Counting -/

/-- `2 ≤ j` implies `2 ≤ j ^ 2`. -/
theorem sq_ge_two {j : Nat} (hj : 2 ≤ j) : 2 ≤ j ^ 2 := by
  have h : 2 * 2 ≤ j * j := Nat.mul_le_mul hj hj
  have h4 : 4 ≤ j ^ 2 := by rw [Nat.pow_two]; exact h
  exact Nat.le_trans (by decide : 2 ≤ 4) h4

private def vIndex (j : Nat) (hj : 2 ≤ j) (c b : Fin (j ^ 3)) (a : Fin (j ^ 2)) :
    Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numV :=
  ⟨c.1 * j ^ 5 + b.1 * j ^ 2 + a.1, by
    have hj_pos : 0 < j := by omega
    have hj2 : 0 < j ^ 2 := Nat.pow_pos hj_pos
    have hc : c.1 + 1 ≤ j ^ 3 := c.2
    have hb : b.1 + 1 ≤ j ^ 3 := b.2
    have ha : a.1 < j ^ 2 := a.2
    have hpow5 : j ^ 3 * j ^ 2 = j ^ 5 := by ring
    have hpow8 : j ^ 3 * j ^ 5 = (grid4Graph (j ^ 2) (sq_ge_two hj)).numV := by
      change j ^ 3 * j ^ 5 = (j ^ 2) ^ 4; ring
    have h1 : b.1 * j ^ 2 + a.1 < (b.1 + 1) * j ^ 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (b.1 + 1) * j ^ 2 ≤ j ^ 3 * j ^ 2 := Nat.mul_le_mul_right _ hb
    have h3 : c.1 * j ^ 5 + (b.1 * j ^ 2 + a.1) < (c.1 + 1) * j ^ 5 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (c.1 + 1) * j ^ 5 ≤ j ^ 3 * j ^ 5 := Nat.mul_le_mul_right _ hc
    omega⟩

private def vCoords (j : Nat) (hj : 2 ≤ j)
    (v : Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numV) :
    Fin (j ^ 3) × Fin (j ^ 3) × Fin (j ^ 2) :=
  let hj_pos : 0 < j := by omega
  let hj2_pos : 0 < j ^ 2 := Nat.pow_pos hj_pos
  let hj5_pos : 0 < j ^ 5 := Nat.pow_pos hj_pos
  (⟨v.1 / j ^ 5, (Nat.div_lt_iff_lt_mul hj5_pos).mpr (by
      have hv : v.1 < (j ^ 2) ^ 4 := v.2
      have h : j ^ 3 * j ^ 5 = (j ^ 2) ^ 4 := by ring
      rw [h]; exact hv)⟩,
   ⟨(v.1 % j ^ 5) / j ^ 2, (Nat.div_lt_iff_lt_mul hj2_pos).mpr (by
      have h : j ^ 3 * j ^ 2 = j ^ 5 := by ring
      rw [h]; exact Nat.mod_lt v.1 hj5_pos)⟩,
   ⟨v.1 % j ^ 2, Nat.mod_lt v.1 hj2_pos⟩)

private theorem vCoords_vIndex (j : Nat) (hj : 2 ≤ j) (c b : Fin (j ^ 3)) (a : Fin (j ^ 2)) :
    vCoords j hj (vIndex j hj c b a) = (c, b, a) := by
  have hj_pos : 0 < j := by omega
  have hj2_pos : 0 < j ^ 2 := Nat.pow_pos hj_pos
  have hj5_pos : 0 < j ^ 5 := Nat.pow_pos hj_pos
  have hb_lt : b.1 * j ^ 2 + a.1 < j ^ 5 := by
    have ha := a.2; have hb := b.2
    have h : (b.1 + 1) * j ^ 2 ≤ j ^ 3 * j ^ 2 := Nat.mul_le_mul_right _ hb
    have h2 : j ^ 3 * j ^ 2 = j ^ 5 := by ring
    rw [Nat.add_mul, Nat.one_mul] at h; omega
  have hdiv5 : (c.1 * j ^ 5 + b.1 * j ^ 2 + a.1) / j ^ 5 = c.1 := by
    have h : c.1 * j ^ 5 + b.1 * j ^ 2 + a.1 = (b.1 * j ^ 2 + a.1) + j ^ 5 * c.1 := by ring
    rw [h, Nat.add_mul_div_left _ _ hj5_pos, Nat.div_eq_of_lt hb_lt, Nat.zero_add]
  have hmod5 : (c.1 * j ^ 5 + b.1 * j ^ 2 + a.1) % j ^ 5 = b.1 * j ^ 2 + a.1 := by
    have h : c.1 * j ^ 5 + b.1 * j ^ 2 + a.1 = (b.1 * j ^ 2 + a.1) + j ^ 5 * c.1 := by ring
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
  have hdiv2 : (b.1 * j ^ 2 + a.1) / j ^ 2 = b.1 := by
    have h : b.1 * j ^ 2 + a.1 = a.1 + j ^ 2 * b.1 := by ring
    rw [h, Nat.add_mul_div_left _ _ hj2_pos, Nat.div_eq_of_lt a.2, Nat.zero_add]
  have hmod2 : (b.1 * j ^ 2 + a.1) % j ^ 2 = a.1 := by
    have h : b.1 * j ^ 2 + a.1 = a.1 + j ^ 2 * b.1 := by ring
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
  have hmod2' : (c.1 * j ^ 5 + b.1 * j ^ 2 + a.1) % j ^ 2 = a.1 := by
    have h : c.1 * j ^ 5 + b.1 * j ^ 2 + a.1 = (b.1 * j ^ 2 + a.1) + j ^ 2 * (c.1 * j ^ 3) := by ring
    rw [h, Nat.add_mul_mod_self_left, hmod2]
  ext
  · exact hdiv5
  · dsimp only [vCoords, vIndex]; rw [hmod5, hdiv2]
  · exact hmod2'

private theorem vIndex_vCoords (j : Nat) (hj : 2 ≤ j)
    (v : Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numV) :
    let p := vCoords j hj v
    vIndex j hj p.1 p.2.1 p.2.2 = v := by
  apply Fin.ext
  dsimp only [vCoords, vIndex]
  have h1 : (v.1 % j ^ 5) / j ^ 2 * j ^ 2 + v.1 % j ^ 5 % j ^ 2 = v.1 % j ^ 5 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : v.1 % j ^ 5 % j ^ 2 = v.1 % j ^ 2 := by
    have hd : j ^ 2 ∣ j ^ 5 := ⟨j ^ 3, by ring⟩
    exact Nat.mod_mod_of_dvd v.1 hd
  have h3 : v.1 / j ^ 5 * j ^ 5 + v.1 % j ^ 5 = v.1 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  omega

private theorem count_flatMap_eq {α β : Type} [BEq β] (y : β) (f : α → List β) :
    ∀ xs : List α, (xs.flatMap f).count y = (xs.map fun x => (f x).count y).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, count_flatMap_eq y f xs]

private theorem perm_flatMap_left {α β : Type} (g : α → List β) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.flatMap g).Perm (ys.flatMap g)
  | _, _, List.Perm.nil => List.Perm.nil
  | _, _, List.Perm.cons x h => List.Perm.append_left (g x) (perm_flatMap_left g h)
  | _, _, List.Perm.swap x y l => by
      simp only [List.flatMap_cons]
      have h1 : (g y ++ (g x ++ l.flatMap g)).Perm ((g y ++ g x) ++ l.flatMap g) := by
        rw [List.append_assoc]
      have h2 : (g x ++ (g y ++ l.flatMap g)).Perm ((g x ++ g y) ++ l.flatMap g) := by
        rw [List.append_assoc]
      exact h1.trans ((List.Perm.append_right (l.flatMap g) List.perm_append_comm).trans h2.symm)
  | _, _, List.Perm.trans h1 h2 => (perm_flatMap_left g h1).trans (perm_flatMap_left g h2)

private theorem sum_ite_eq_of_mem_nodup {α : Type} [DecidableEq α] (c : Nat) (x : α) :
    ∀ (xs : List α), xs.Nodup → x ∈ xs → (xs.map fun y => if y = x then c else 0).sum = c
  | [], _, hx => by cases hx
  | y :: ys, hnd, hx => by
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hy : y = x
      · subst hy
        have hz : ∀ (zs : List α), y ∉ zs → (zs.map fun z => if z = y then c else 0).sum = 0 := by
          intro zs hzs; induction zs with
          | nil => rfl
          | cons z zs' ihz =>
            have hne : z ≠ y := fun h => hzs (h ▸ List.mem_cons_self)
            simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, Nat.zero_add]
            exact ihz fun hm => hzs (List.mem_cons_of_mem _ hm)
        simp only [↓reduceIte, hz ys hnd.1, Nat.add_zero]
      · have hys : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
        simp only [hy, ↓reduceIte, Nat.zero_add]
        exact sum_ite_eq_of_mem_nodup c x ys hnd.2 hys

private theorem sum_ite_zero {α : Type} (c : Nat) (P : α → Prop) [DecidablePred P] :
    ∀ (xs : List α), (∀ y ∈ xs, ¬ P y) → (xs.map fun y => if P y then c else 0).sum = 0
  | [], _ => rfl
  | y :: ys, h => by
      have hy : ¬ P y := h y List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, hy, ↓reduceIte, Nat.zero_add]
      exact sum_ite_zero c P ys fun z hz => h z (List.mem_cons_of_mem _ hz)

private def gridVerticesList (j : Nat) (hj : 2 ≤ j) :
    List (Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numV) :=
  (List.finRange (j ^ 3)).flatMap fun c =>
    (List.finRange (j ^ 3)).flatMap fun b =>
      (List.finRange (j ^ 2)).map (vIndex j hj c b)

private theorem gridVerticesList_perm (j : Nat) (hj : 2 ≤ j) :
    (gridVerticesList j hj).Perm (List.finRange (grid4Graph (j ^ 2) (sq_ge_two hj)).numV) := by
  rw [List.perm_iff_count]
  intro v
  have hfr : (List.finRange (grid4Graph (j ^ 2) (sq_ge_two hj)).numV).count v = 1 :=
    (List.nodup_iff_count_eq_one.mp (List.nodup_finRange _)) v (List.mem_finRange v)
  rw [hfr]
  have hcount_map : ∀ (xs : List (Fin (j ^ 2))) (c b : Fin (j ^ 3)),
      (xs.map (vIndex j hj c b)).count v =
        (xs.map (fun a => if vIndex j hj c b a = v then 1 else 0)).sum := fun xs c b => by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.count_cons, beq_iff_eq, List.sum_cons]
      rw [ih]; split_ifs <;> omega
  dsimp only [gridVerticesList]
  rw [count_flatMap_eq]
  have hmap_c : (List.finRange (j ^ 3)).map
      (fun c => ((List.finRange (j ^ 3)).flatMap
        (fun b => (List.finRange (j ^ 2)).map (vIndex j hj c b))).count v) =
      (List.finRange (j ^ 3)).map (fun c => if c = (vCoords j hj v).1 then 1 else 0) := by
    apply List.map_congr_left
    intro c _
    rw [count_flatMap_eq]
    have hmap_b : (List.finRange (j ^ 3)).map
        (fun b => ((List.finRange (j ^ 2)).map (vIndex j hj c b)).count v) =
        (List.finRange (j ^ 3)).map
          (fun b => if c = (vCoords j hj v).1 ∧ b = (vCoords j hj v).2.1 then 1 else 0) := by
      apply List.map_congr_left
      intro b _
      rw [hcount_map]
      have hmap_a : (List.finRange (j ^ 2)).map (fun a => if vIndex j hj c b a = v then 1 else 0) =
          (List.finRange (j ^ 2)).map (fun a =>
            if c = (vCoords j hj v).1 ∧ b = (vCoords j hj v).2.1 ∧ a = (vCoords j hj v).2.2
            then 1 else 0) := by
        apply List.map_congr_left
        intro a _
        have hiff : vIndex j hj c b a = v ↔
            c = (vCoords j hj v).1 ∧ b = (vCoords j hj v).2.1 ∧ a = (vCoords j hj v).2.2 := by
          constructor
          · intro h
            have hc := congrArg (vCoords j hj) h
            rw [vCoords_vIndex] at hc
            exact ⟨congrArg Prod.fst hc, congrArg (fun p => p.2.1) hc, congrArg (fun p => p.2.2) hc⟩
          · rintro ⟨rfl, rfl, rfl⟩
            exact vIndex_vCoords j hj v
        split_ifs
        · rfl
        · exact False.elim (by exact ‹¬ _› (hiff.mp ‹_›))
        · exact False.elim (by exact ‹¬ _› (hiff.mpr ‹_›))
        · rfl
      rw [hmap_a]
      by_cases hcb : c = (vCoords j hj v).1 ∧ b = (vCoords j hj v).2.1
      · simp only [hcb, true_and, ↓reduceIte]
        exact sum_ite_eq_of_mem_nodup 1 _ _ (List.nodup_finRange _) (List.mem_finRange _)
      · simp only [hcb, false_and, ↓reduceIte]
        exact sum_ite_zero 1 _ _ fun _ _ h => hcb ⟨h.1, h.2.1⟩
    rw [hmap_b]
    by_cases hc : c = (vCoords j hj v).1
    · simp only [hc, true_and, ↓reduceIte]
      exact sum_ite_eq_of_mem_nodup 1 _ _ (List.nodup_finRange _) (List.mem_finRange _)
    · simp only [hc, false_and, ↓reduceIte]
      have h0 : ∀ xs : List (Fin (j ^ 3)), (xs.map fun _ => 0).sum = 0 := fun xs => by
        induction xs with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      exact h0 (List.finRange (j ^ 3))
  rw [hmap_c]
  exact sum_ite_eq_of_mem_nodup 1 _ _ (List.nodup_finRange _) (List.mem_finRange _)

private def l1Block (j : Nat) (hj : 2 ≤ j) (c b : Fin (j ^ 3)) :
    List (AC02Formula (grid4Graph (j ^ 2) (sq_ge_two hj)).numE) :=
  ((List.finRange (j ^ 2)).map (vIndex j hj c b)).flatMap
    fun v => (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v).map AC02Formula.var

private def b2Block (j : Nat) (hj : 2 ≤ j) (c : Fin (j ^ 3)) :
    List (List (AC02Formula (grid4Graph (j ^ 2) (sq_ge_two hj)).numE)) :=
  (List.finRange (j ^ 3)).map (l1Block j hj c)

private def b3Grid (j : Nat) (hj : 2 ≤ j) :
    List (List (List (AC02Formula (grid4Graph (j ^ 2) (sq_ge_two hj)).numE))) :=
  (List.finRange (j ^ 3)).map (b2Block j hj)

private theorem length_flatMap_le {α β : Type} (g : α → List β) (B : Nat)
    (hg : ∀ x, (g x).length ≤ B) : ∀ xs : List α, (xs.flatMap g).length ≤ xs.length * B
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := hg x
      have ih := length_flatMap_le g B hg xs
      omega

private theorem b3Grid_len (j : Nat) (hj : 2 ≤ j) : (b3Grid j hj).length ≤ j ^ 3 := by
  simp [b3Grid]

private theorem b2Block_len (j : Nat) (hj : 2 ≤ j) (b2 : List (List (AC02Formula _)))
    (hb2 : b2 ∈ b3Grid j hj) : b2.length ≤ j ^ 3 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb2
  simp [b2Block]

private theorem l1Block_len (j : Nat) (hj : 2 ≤ j) (b2 : List (List (AC02Formula _)))
    (hb2 : b2 ∈ b3Grid j hj) (l1 : List (AC02Formula _)) (hl1 : l1 ∈ b2) :
    l1.length ≤ 8 * j ^ 2 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb2
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl1
  dsimp only [l1Block]
  have hle := length_flatMap_le
    (fun v => (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v).map AC02Formula.var) 8
    (fun v => by rw [List.length_map]; exact grid4_maxDeg_le_8 (j ^ 2) (sq_ge_two hj) v)
    ((List.finRange (j ^ 2)).map (vIndex j hj c b))
  rw [List.length_map, List.length_finRange] at hle
  omega

private theorem b3Grid_atom (j : Nat) (hj : 2 ≤ j) (b2 : List (List (AC02Formula _)))
    (hb2 : b2 ∈ b3Grid j hj) (l1 : List (AC02Formula _)) (hl1 : l1 ∈ b2)
    (f : AC02Formula _) (hf : f ∈ l1) :
    f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb2
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl1
  dsimp only [l1Block] at hf
  obtain ⟨v, _, hf'⟩ := List.mem_flatMap.mp hf
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf'
  exact ⟨rfl, rfl, rfl⟩

private theorem occL3_b3Grid (j : Nat) (hj : 2 ≤ j)
    (e : Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numE) :
    occL3 e (b3Grid j hj) = 2 := by
  have hcount_var : ∀ (es : List (Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numE)),
      occL1 e (es.map AC02Formula.var) = es.count e := fun es => by
    induction es with
    | nil => rfl
    | cons e₀ rest ih =>
      simp only [occL1, List.map_cons, List.sum_cons, List.count_cons, occAtom]
      change (if e₀ = e then 1 else 0) + occL1 e (rest.map AC02Formula.var) = _
      rw [ih]
      by_cases h : e₀ = e
      · subst h; simp [Nat.add_comm]
      · simp [h, beq_false_of_ne h]
  have h_occ1_app : ∀ xs ys : List (AC02Formula (grid4Graph (j ^ 2) (sq_ge_two hj)).numE),
      occL1 e (xs ++ ys) = occL1 e xs + occL1 e ys :=
    fun xs ys => by simp [occL1, List.map_append, List.sum_append]
  have hoc_flat : ∀ (vs : List (Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numV)),
      occL1 e (vs.flatMap fun v => (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v).map AC02Formula.var) =
        (vs.flatMap (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))).count e := fun vs => by
    induction vs with
    | nil => rfl
    | cons v rest ih =>
      simp only [List.flatMap_cons, h_occ1_app, List.count_append]
      rw [hcount_var, ih]
  have hoc2_gen : ∀ (bs : List (Fin (j ^ 3))) (c : Fin (j ^ 3)),
      occL2 e (bs.map (l1Block j hj c)) =
        ((bs.flatMap fun b => ((List.finRange (j ^ 2)).map (vIndex j hj c b)).flatMap
          (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj))))).count e :=
    fun bs c => by
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp only [occL2, List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append]
      change occL1 e (l1Block j hj c b) + occL2 e (rest.map (l1Block j hj c)) = _
      rw [ih]
      dsimp only [l1Block]
      rw [hoc_flat]
  have hoc3_gen : ∀ (cs : List (Fin (j ^ 3))),
      occL3 e (cs.map (b2Block j hj)) =
        ((cs.flatMap fun c => (List.finRange (j ^ 3)).flatMap fun b =>
          (List.finRange (j ^ 2)).map (vIndex j hj c b)).flatMap
          (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))).count e := fun cs => by
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [occL3, List.map_cons, List.sum_cons, List.flatMap_cons, List.flatMap_append,
        List.count_append]
      change occL2 e (b2Block j hj c) + occL3 e (rest.map (b2Block j hj)) = _
      rw [ih]
      dsimp only [b2Block]
      rw [hoc2_gen]
      have hfm : ∀ (xs : List (Fin (j ^ 3)))
          (f : Fin (j ^ 3) → List (Fin (grid4Graph (j ^ 2) (sq_ge_two hj)).numV)),
          ((xs.flatMap f).flatMap (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))) =
            xs.flatMap (fun b => (f b).flatMap (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))) :=
        fun xs f => by induction xs with
        | nil => rfl
        | cons x xs' ihx => simp only [List.flatMap_cons, List.flatMap_append, ihx]
      rw [hfm (List.finRange (j ^ 3)) (fun b => (List.finRange (j ^ 2)).map (vIndex j hj c b))]
  have hoc3 := hoc3_gen (List.finRange (j ^ 3))
  dsimp only [b3Grid]
  rw [hoc3]
  have hperm_e : ((gridVerticesList j hj).flatMap
      (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))).Perm
      ((List.finRange (grid4Graph (j ^ 2) (sq_ge_two hj)).numE).flatMap (List.replicate 2)) :=
    (perm_flatMap_left (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))
      (gridVerticesList_perm j hj)).trans
      (tseitinGraph_incEdges_perm (grid4Graph (j ^ 2) (sq_ge_two hj)))
  change ((gridVerticesList j hj).flatMap
    (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)))).count e = 2
  rw [hperm_e.count_eq, count_flatMap_eq]
  have hrep : (List.finRange (grid4Graph (j ^ 2) (sq_ge_two hj)).numE).map
      (fun e' => (List.replicate 2 e').count e) =
      (List.finRange (grid4Graph (j ^ 2) (sq_ge_two hj)).numE).map
        (fun e' => if e' = e then 2 else 0) := by
    apply List.map_congr_left
    intro e' _
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  rw [hrep]
  exact sum_ite_eq_of_mem_nodup 2 e _
    (List.nodup_finRange (grid4Graph (j ^ 2) (sq_ge_two hj)).numE) (List.mem_finRange e)

/-! ### Charge Parity Lemmas, Non-Empty Vertex Merging, & 3-Level Grid Derivation -/

private theorem head_cons_tail_finRange (m : Nat) (hm : 0 < m) :
    List.finRange m = ⟨0, hm⟩ :: (List.finRange m).tail := by
  cases hfr : List.finRange m with
  | nil =>
    have hl := congrArg List.length hfr
    rw [List.length_finRange, List.length_nil] at hl
    exact False.elim (Nat.ne_of_gt hm hl)
  | cons x xs =>
    have hx0 : x = ⟨0, hm⟩ := by
      have hget := congrArg List.head? hfr.symm
      have hfin : (List.finRange m).head? = some ⟨0, hm⟩ := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hm),
          List.getElem_finRange]
        rfl
      rw [hfin] at hget
      exact Option.some.inj hget
    subst hx0
    rfl

private theorem tail_finRange_ne_zero {m : Nat} (hm : 0 < m) (x : Fin m)
    (hx : x ∈ (List.finRange m).tail) : x.1 ≠ 0 := by
  intro hxz
  have hx0 : x = ⟨0, hm⟩ := Fin.ext hxz
  have hnd := List.nodup_finRange m
  rw [head_cons_tail_finRange m hm, List.nodup_cons] at hnd
  exact hnd.1 (hx0 ▸ hx)

private theorem xorList_grid_vs (j : Nat) (hj : 2 ≤ j) (c b : Fin (j ^ 3)) :
    xorList (grid4OddCharge (j ^ 2) (sq_ge_two hj))
      ((List.finRange (j ^ 2)).map (vIndex j hj c b)) =
      decide (c.1 = 0 ∧ b.1 = 0) := by
  have hj_pos : 0 < j := by omega
  have hj2 : 0 < j ^ 2 := Nat.pow_pos hj_pos
  have hj5 : 0 < j ^ 5 := Nat.pow_pos hj_pos
  have hzero : ∀ (xs : List (Fin (j ^ 2))), (∀ a ∈ xs, a.1 ≠ 0) →
      xorList (grid4OddCharge (j ^ 2) (sq_ge_two hj)) (xs.map (vIndex j hj c b)) = false := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have ha : a.1 ≠ 0 := hxs a List.mem_cons_self
      have hnx : grid4OddCharge (j ^ 2) (sq_ge_two hj) (vIndex j hj c b a) = false := by
        dsimp only [grid4OddCharge, vIndex]
        exact decide_eq_false (by omega)
      rw [List.map_cons, xorList.eq_2, hnx, Bool.false_xor]
      exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  rw [head_cons_tail_finRange (j ^ 2) hj2, List.map_cons, xorList.eq_2,
    hzero _ (fun a ha => tail_finRange_ne_zero hj2 a ha), Bool.xor_false]
  dsimp only [grid4OddCharge, vIndex]
  have hiff : c.1 * j ^ 5 + b.1 * j ^ 2 + 0 = 0 ↔ c.1 = 0 ∧ b.1 = 0 := by
    constructor
    · intro h
      have hc0 : c.1 * j ^ 5 = 0 := by omega
      have hb0 : b.1 * j ^ 2 = 0 := by omega
      exact ⟨(Nat.mul_eq_zero.mp hc0).resolve_right (Nat.ne_of_gt hj5),
        (Nat.mul_eq_zero.mp hb0).resolve_right (Nat.ne_of_gt hj2)⟩
    · rintro ⟨hc, hb⟩; simp [hc, hb]
  by_cases hcb : c.1 = 0 ∧ b.1 = 0
  · have h1 := hiff.mpr hcb
    simp [hcb, h1]
  · have h1 : c.1 * j ^ 5 + b.1 * j ^ 2 + 0 ≠ 0 := fun h => hcb (hiff.mp h)
    rw [decide_eq_false h1, decide_eq_false hcb]

private theorem xorBoolList_singleton_zero (m : Nat) (hm : 0 < m) (flag : Bool) :
    xorBoolList ((List.finRange m).map fun k => decide (flag = true ∧ k.1 = 0)) = flag := by
  have hzero : ∀ (xs : List (Fin m)), (∀ k ∈ xs, k.1 ≠ 0) →
      xorBoolList (xs.map fun k => decide (flag = true ∧ k.1 = 0)) = false := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons k rest ih =>
      have hk : k.1 ≠ 0 := hxs k List.mem_cons_self
      have hkf : decide (flag = true ∧ k.1 = 0) = false := decide_eq_false (by omega)
      simp only [List.map_cons, xorBoolList, hkf, Bool.false_xor]
      exact ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
  rw [head_cons_tail_finRange m hm, List.map_cons, xorBoolList,
    hzero _ (fun k hk => tail_finRange_ne_zero hm k hk), Bool.xor_false]
  cases flag <;> rfl

private theorem xorBoolList_all_false {α : Type} (xs : List α) :
    xorBoolList (xs.map fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, xorBoolList, Bool.false_xor, ih]

private def pushXorFlatOfVerticesAux {d maxSz L1 : Nat} (hd6 : 6 ≤ d)
    (G : TseitinGraph) (ch : Fin G.numV → Bool) (hdeg : ∀ v, (incEdges G v).length ≤ 8)
    (hL1 : 8 ≤ L1)
    (hsz : 16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz) :
    ∀ (vs : List (Fin G.numV)) (acc : List (AC02Formula G.numE)) (bAcc : Bool),
      (∀ f ∈ acc, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) →
      acc.length + 8 * vs.length ≤ L1 →
      ∀ (b : AC0FregeBuilder (tseitinCNF G ch) d maxSz) (iAcc : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) iAcc = some ⟨[], [xorFlat acc bAcc]⟩ →
        BOut b ⟨[], [xorFlat (acc ++ vs.flatMap fun v => (incEdges G v).map AC02Formula.var)
          (xor bAcc (xorList ch vs))]⟩
          (vs.length * (2 ^ L1 * (4 * L1 + 12) + 14344))
  | [], acc, bAcc, _, _, b, iAcc, hiAcc => by
      simp only [List.flatMap_nil, List.append_nil, xorList, Bool.xor_false]
      exact ⟨b, iAcc, [], (List.append_nil _).symm, by simp, hiAcc⟩
  | v :: vs, acc, bAcc, hacc_at, hlen, b, iAcc, hiAcc => by
      let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
      have hS_max : 16 * S1 + 100 ≤ maxSz := hsz
      let esV := incEdges G v
      let fsV := esV.map (AC02Formula.var (n := G.numE))
      have hdegV : esV.length ≤ 8 := hdeg v
      have hfsV_len : fsV.length ≤ 8 := by simp [fsV, hdegV]
      have hfsV_at : ∀ f ∈ fsV, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := fun f hf => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rfl, rfl, rfl⟩
      have h8_S1 : (xorFlat fsV (ch v)).size ≤ S1 := by
        have h1 := xorFlat_size_le fsV (ch v)
        have hs := sumSize_atoms_eq_len fsV fun f hf => (hfsV_at f hf).2.2
        have hp : 2 ^ fsV.length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos (by omega)
        have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize fsV + fsV.length + 1 ≤ 2 * L1 + 2)
        dsimp only [S1]; omega
      have hacc_S1 : (xorFlat acc bAcc).size ≤ S1 := by
        have h1 := xorFlat_size_le acc bAcc
        have hs := sumSize_atoms_eq_len acc fun f hf => (hacc_at f hf).2.2
        have hp : 2 ^ acc.length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos (by omega)
        have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize acc + acc.length + 1 ≤ 2 * L1 + 2)
        dsimp only [S1]; omega
      have hboth_at : ∀ f ∈ acc ++ fsV, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := fun f hf => by
        rcases List.mem_append.mp hf with h1 | h2
        · exact hacc_at f h1
        · exact hfsV_at f h2
      have hboth_len : (acc ++ fsV).length ≤ L1 := by
        simp only [List.length_append, List.length_cons] at hlen ⊢; omega
      have hboth_S1 : (xorFlat (acc ++ fsV) (xor bAcc (ch v))).size ≤ S1 := by
        have h1 := xorFlat_size_le (acc ++ fsV) (xor bAcc (ch v))
        have hs := sumSize_atoms_eq_len (acc ++ fsV) fun f hf => (hboth_at f hf).2.2
        have hp : 2 ^ (acc ++ fsV).length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos hboth_len
        have hm := Nat.mul_le_mul hp
          (by omega : AC02Formula.size.sumSize (acc ++ fsV) + (acc ++ fsV).length + 1 ≤ 2 * L1 + 2)
        dsimp only [S1]; omega
      have h1_S1 : L1 ≤ S1 := by
        have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
        dsimp only [S1]
        exact Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
          (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2))
      have hsuf : ∀ c ∈ parityClausesAux esV (ch v), c ∈ tseitinCNF G ch := fun c hc =>
        List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
      have oV := pushXorFlatOfParityClauses (by omega) esV (ch v) hsuf
        (by
          have : (xorFlat (esV.map AC02Formula.var) (ch v)).size ≤ S1 := h8_S1
          omega)
        b
      have hiAcc' : ac0FregeGet (ac0FregeRun [] oV.builder.steps) iAcc =
          some ⟨[], [xorFlat acc bAcc]⟩ := BuilderExtends.get ⟨oV.extra, oV.steps_eq⟩ hiAcc
      have hsz_A : ∀ tA ∈ xorTerms acc bAcc, AC02Formula.size.sumSize tA +
          2 * (AC02Formula.andList tA).size + (xorFlat fsV (ch v)).size +
          (xorFlat (acc ++ fsV) (xor bAcc (ch v))).size + 10 ≤ maxSz := fun tA htA => by
        have hs := xorTerms_sumSize_le htA
        have ha := sumSize_atoms_eq_len acc fun f hf => (hacc_at f hf).2.2
        have hsz_and : (AC02Formula.andList tA).size = AC02Formula.size.sumSize tA + 1 := size_andList tA
        omega
      have hsz_B : ∀ tA ∈ xorTerms acc bAcc, ∀ tB ∈ xorTerms fsV (ch v),
          AC02Formula.size.sumSize tB + 2 * (AC02Formula.andList (tA ++ tB)).size +
            AC02Formula.size.sumSize tA + (xorFlat (acc ++ fsV) (xor bAcc (ch v))).size + 10 ≤ maxSz :=
        fun tA htA tB htB => by
        have hsA := xorTerms_sumSize_le htA
        have hsB := xorTerms_sumSize_le htB
        have haA := sumSize_atoms_eq_len acc fun f hf => (hacc_at f hf).2.2
        have haB := sumSize_atoms_eq_len fsV fun f hf => (hfsV_at f hf).2.2
        have hsz_and : (AC02Formula.andList (tA ++ tB)).size =
            AC02Formula.size.sumSize tA + AC02Formula.size.sumSize tB + 1 := by
          rw [size_andList, sumSize_append]
        omega
      have oM := pushXorFlatMerge (by omega) acc fsV bAcc (ch v)
        (fun f hf => (hacc_at f hf).1) (fun f hf => (hfsV_at f hf).1)
        (fun f hf => by rw [(hacc_at f hf).2.1]; omega)
        (fun f hf => by rw [(hfsV_at f hf).2.1]; omega)
        hsz_A hsz_B (by omega)
        oV.builder iAcc oV.idx hiAcc' oV.valid_get
      have oRec := pushXorFlatOfVerticesAux hd6 G ch hdeg hL1 hsz vs (acc ++ fsV) (xor bAcc (ch v))
        hboth_at (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
        oM.builder oM.idx oM.valid_get
      have hm_v : 2 ^ esV.length * (4 * esV.length + 24) ≤ 14336 := by
        have hp : 2 ^ esV.length ≤ 2 ^ 8 := Nat.pow_le_pow_right Nat.two_pos hdegV
        have hm := Nat.mul_le_mul hp (by omega : 4 * esV.length + 24 ≤ 4 * 8 + 24)
        exact Nat.le_trans hm (by decide)
      have hm_m : 2 ^ (acc.length + fsV.length) * (4 * (acc.length + fsV.length) + 12) + 8 ≤
          2 ^ L1 * (4 * L1 + 12) + 8 := by
        have hl : acc.length + fsV.length ≤ L1 := by
          rw [← List.length_append]; exact hboth_len
        have hp : 2 ^ (acc.length + fsV.length) ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos hl
        have hm := Nat.mul_le_mul hp (by omega : 4 * (acc.length + fsV.length) + 12 ≤ 4 * L1 + 12)
        omega
      have hle_bd : 2 ^ esV.length * (4 * esV.length + 24) +
          (2 ^ (acc.length + fsV.length) * (4 * (acc.length + fsV.length) + 12) + 8) +
          vs.length * (2 ^ L1 * (4 * L1 + 12) + 14344) ≤
          (v :: vs).length * (2 ^ L1 * (4 * L1 + 12) + 14344) := by
        have hlen_v : (v :: vs).length = vs.length + 1 := List.length_cons
        rw [hlen_v, Nat.add_mul, Nat.one_mul]
        omega
      have hfin := ((oV.seqStep oM).seqStep oRec).weakenBound hle_bd
      have heq_f : acc ++ fsV ++ vs.flatMap (fun w => (incEdges G w).map AC02Formula.var) =
          acc ++ (v :: vs).flatMap (fun w => (incEdges G w).map AC02Formula.var) := by
        simp [fsV, esV, List.flatMap_cons, List.append_assoc]
      have heq_b : xor (xor bAcc (ch v)) (xorList ch vs) = xor bAcc (xorList ch (v :: vs)) := by
        simp [xorList, Bool.xor_assoc]
      rw [heq_f, heq_b] at hfin
      exact hfin

private def pushL1Block {d maxSz : Nat} (j : Nat) (hj : 2 ≤ j) (hd6 : 6 ≤ d)
    (hsz : 16 * (2 ^ (8 * j ^ 2) * (2 * (8 * j ^ 2) + 2) + 2) + 100 ≤ maxSz)
    (c b0 : Fin (j ^ 3))
    (b : AC0FregeBuilder (gridTseitinCNF (j ^ 2) (sq_ge_two hj)) d maxSz) :
    BOut b ⟨[], [xorFlat (l1Block j hj c b0) (decide (c.1 = 0 ∧ b0.1 = 0))]⟩
      (j ^ 2 * (2 ^ (8 * j ^ 2) * (4 * (8 * j ^ 2) + 12) + 14344)) := by
  let L1 := 8 * j ^ 2
  have hj2 : 0 < j ^ 2 := Nat.pow_pos (by omega)
  have h8L1 : 8 ≤ L1 := by
    have : 4 ≤ j ^ 2 := by rw [Nat.pow_two]; nlinarith
    dsimp only [L1]; omega
  let vs := (List.finRange (j ^ 2)).map (vIndex j hj c b0)
  have hfr_eq := head_cons_tail_finRange (j ^ 2) hj2
  let v₀ := vIndex j hj c b0 ⟨0, hj2⟩
  let vsTail := (List.finRange (j ^ 2)).tail.map (vIndex j hj c b0)
  have hvs_eq : vs = v₀ :: vsTail := by
    dsimp only [vs, v₀, vsTail]
    rw [hfr_eq, List.map_cons]
    rfl
  have hlen_tail : vsTail.length = j ^ 2 - 1 := by
    dsimp only [vsTail]
    rw [List.length_map, List.length_tail, List.length_finRange]
  let es₀ := incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v₀
  let fs₀ := es₀.map (AC02Formula.var (n := (grid4Graph (j ^ 2) (sq_ge_two hj)).numE))
  have hdeg₀ : es₀.length ≤ 8 := grid4_maxDeg_le_8 (j ^ 2) (sq_ge_two hj) v₀
  have hfs₀_at : ∀ f ∈ fs₀, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := fun f hf => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf; exact ⟨rfl, rfl, rfl⟩
  have hsuf₀ : ∀ c' ∈ parityClausesAux es₀ (grid4OddCharge (j ^ 2) (sq_ge_two hj) v₀),
      c' ∈ tseitinCNF (grid4Graph (j ^ 2) (sq_ge_two hj)) (grid4OddCharge (j ^ 2) (sq_ge_two hj)) :=
    fun c' hc' => List.mem_flatMap.mpr ⟨v₀, List.mem_finRange v₀, hc'⟩
  have hfs₀_sz : (xorFlat fs₀ (grid4OddCharge (j ^ 2) (sq_ge_two hj) v₀)).size +
      4 * es₀.length + 12 ≤ maxSz := by
    have h1 := xorFlat_size_le fs₀ (grid4OddCharge (j ^ 2) (sq_ge_two hj) v₀)
    have hs := sumSize_atoms_eq_len fs₀ fun f hf => (hfs₀_at f hf).2.2
    have hl0 : fs₀.length ≤ L1 := by simp [fs₀]; omega
    have hp : 2 ^ fs₀.length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos hl0
    have hm := Nat.mul_le_mul hp (by omega :
      AC02Formula.size.sumSize fs₀ + fs₀.length + 1 ≤ 2 * L1 + 2)
    have h16 : 16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz := hsz
    have h_e : es₀.length ≤ L1 := by omega
    omega
  have o0 := pushXorFlatOfParityClauses (by omega) es₀
    (grid4OddCharge (j ^ 2) (sq_ge_two hj) v₀) hsuf₀ hfs₀_sz b
  have oRest := pushXorFlatOfVerticesAux hd6 (grid4Graph (j ^ 2) (sq_ge_two hj))
    (grid4OddCharge (j ^ 2) (sq_ge_two hj)) (grid4_maxDeg_le_8 (j ^ 2) (sq_ge_two hj))
    h8L1 hsz vsTail fs₀ (grid4OddCharge (j ^ 2) (sq_ge_two hj) v₀) hfs₀_at
    (by
      have hlen_fs : fs₀.length ≤ 8 := by simp [fs₀]; exact hdeg₀
      dsimp only [L1]
      omega)
    o0.builder o0.idx o0.valid_get
  have hm₀ : 2 ^ es₀.length * (4 * es₀.length + 24) ≤ 14336 := by
    have hp : 2 ^ es₀.length ≤ 2 ^ 8 := Nat.pow_le_pow_right Nat.two_pos hdeg₀
    have hm := Nat.mul_le_mul hp (by omega : 4 * es₀.length + 24 ≤ 4 * 8 + 24)
    exact Nat.le_trans hm (by decide)
  have hle_bd : 2 ^ es₀.length * (4 * es₀.length + 24) +
      vsTail.length * (2 ^ L1 * (4 * L1 + 12) + 14344) ≤
      j ^ 2 * (2 ^ (8 * j ^ 2) * (4 * (8 * j ^ 2) + 12) + 14344) := by
    have hl : (j ^ 2 - 1) + 1 = j ^ 2 := Nat.sub_add_cancel hj2
    have hmul : 14336 + vsTail.length * (2 ^ L1 * (4 * L1 + 12) + 14344) ≤
        j ^ 2 * (2 ^ L1 * (4 * L1 + 12) + 14344) := by
      rw [hlen_tail]
      calc 14336 + (j ^ 2 - 1) * (2 ^ L1 * (4 * L1 + 12) + 14344)
          ≤ (2 ^ L1 * (4 * L1 + 12) + 14344) +
              (j ^ 2 - 1) * (2 ^ L1 * (4 * L1 + 12) + 14344) := by omega
        _ = ((j ^ 2 - 1) + 1) * (2 ^ L1 * (4 * L1 + 12) + 14344) := by ring
        _ = j ^ 2 * (2 ^ L1 * (4 * L1 + 12) + 14344) := by rw [hl]
    dsimp only [L1] at hmul ⊢
    omega
  have hres := (o0.seqStep oRest).weakenBound hle_bd
  have heq_l : fs₀ ++ vsTail.flatMap
      (fun v => (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v).map AC02Formula.var) =
      l1Block j hj c b0 := by
    dsimp only [l1Block, fs₀, es₀]
    change (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v₀).map AC02Formula.var ++
        vsTail.flatMap (fun v => (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v).map AC02Formula.var) =
      vs.flatMap (fun v => (incEdges (grid4Graph (j ^ 2) (sq_ge_two hj)) v).map AC02Formula.var)
    rw [hvs_eq, List.flatMap_cons]
  have heq_b : xor (grid4OddCharge (j ^ 2) (sq_ge_two hj) v₀)
      (xorList (grid4OddCharge (j ^ 2) (sq_ge_two hj)) vsTail) =
      decide (c.1 = 0 ∧ b0.1 = 0) := by
    have hx := xorList_grid_vs j hj c b0
    change xorList (grid4OddCharge (j ^ 2) (sq_ge_two hj)) vs =
      decide (c.1 = 0 ∧ b0.1 = 0) at hx
    rw [hvs_eq] at hx
    exact hx
  rw [heq_l, heq_b] at hres
  exact hres

private abbrev l1Cost (j : Nat) : Nat :=
  j ^ 2 * (2 ^ (8 * j ^ 2) * (4 * (8 * j ^ 2) + 12) + 14344) +
    (2 ^ (2 * (8 * j ^ 2)) * (4 * (8 * j ^ 2) + 12) + 8)

private def pushB2Block {d maxSz : Nat} (j : Nat) (hj : 2 ≤ j) (hd6 : 6 ≤ d)
    (hsz : 16 * (2 ^ (j ^ 3) * (j ^ 3 * (2 ^ (8 * j ^ 2) * (2 * (8 * j ^ 2) + 2) + 2) +
      j ^ 3 + 1) + 2) + 16 * (2 ^ (8 * j ^ 2) * (2 * (8 * j ^ 2) + 2) + 2) + 100 ≤ maxSz)
    (c : Fin (j ^ 3))
    (b : AC0FregeBuilder (gridTseitinCNF (j ^ 2) (sq_ge_two hj)) d maxSz) :
    BOut b ⟨[], [xorFlat ((b2Block j hj c).map l1Formula) (decide (c.1 = 0))]⟩
      (j ^ 3 * l1Cost j + 4 * j ^ 3 + 2) := by
  let L1 := 8 * j ^ 2
  let L2 := j ^ 3
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
  have h1_S1 : L1 ≤ S1 := by
    have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S1]; exact Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2))
  have h2_S2 : L2 * S1 + L2 + 1 ≤ S2 := by
    have hp : 1 ≤ 2 ^ L2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S2]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have hS_max : 16 * S2 + 16 * S1 + 100 ≤ maxSz := hsz
  have hL1_sz : ∀ b0 : Fin (j ^ 3), (l1Formula (l1Block j hj c b0)).size ≤ S1 := fun b0 =>
    l1Formula_size_le (l1Block j hj c b0)
      (l1Block_len j hj (b2Block j hj c) (List.mem_map_of_mem (List.mem_finRange c)) _
        (List.mem_map_of_mem (List.mem_finRange b0)))
      (fun f hf => (b3Grid_atom j hj (b2Block j hj c) (List.mem_map_of_mem (List.mem_finRange c))
        _ (List.mem_map_of_mem (List.mem_finRange b0)) f hf).2.2)
  have hL1_at : ∀ b0 : Fin (j ^ 3), ∀ f ∈ l1Block j hj c b0,
      f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := fun b0 f hf =>
    b3Grid_atom j hj (b2Block j hj c) (List.mem_map_of_mem (List.mem_finRange c))
      _ (List.mem_map_of_mem (List.mem_finRange b0)) f hf
  have hL1_len : ∀ b0 : Fin (j ^ 3), (l1Block j hj c b0).length ≤ L1 := fun b0 =>
    l1Block_len j hj (b2Block j hj c) (List.mem_map_of_mem (List.mem_finRange c)) _
      (List.mem_map_of_mem (List.mem_finRange b0))
  let mkF : Fin (j ^ 3) → AC02Formula _ := fun b0 => l1Formula (l1Block j hj c b0)
  let mkB : Fin (j ^ 3) → Bool := fun b0 => decide (c.1 = 0 ∧ b0.1 = 0)
  have oCol := pushCollectPairs mkF mkB (l1Cost j)
    (fun bInit b0 => by
      have o1 := pushL1Block j hj hd6 (by omega) c b0 bInit
      by_cases hcb : c.1 = 0 ∧ b0.1 = 0
      · have htrue : decide (c.1 = 0 ∧ b0.1 = 0) = true := decide_eq_true hcb
        have hF_nx : (mkF b0).hasNoXor = true := l1Formula_hasNoXor _ fun f hf => (hL1_at b0 f hf).1
        have hF_d : (mkF b0).depth ≤ d := by
          dsimp only [mkF]
          have := l1Formula_depth_le (l1Block j hj c b0) fun f hf => (hL1_at b0 f hf).2.1
          omega
        have oP := pairOfPosTheorem (mkF b0) hF_nx hF_d
          (by have := hL1_sz b0; dsimp only [mkF]; omega) o1.builder o1.idx
          (Eq.trans o1.valid_get (congrArg
            (fun x => some (⟨[], [xorFlat (l1Block j hj c b0) x]⟩ : AC0Sequent _)) htrue))
        exact (by
          refine {
            builder := oP.builder
            iLR := oP.iLR
            iRL := oP.iRL
            extra := o1.extra ++ oP.extra
            steps_eq := by rw [oP.steps_eq, o1.steps_eq, List.append_assoc]
            extra_le := by
              have h1 := o1.extra_le; have h2 := oP.extra_le
              simp only [List.length_append, l1Cost]
              omega
            valid_LR := Eq.trans oP.valid_LR (congrArg
              (fun x => some (⟨[mkF b0], [.const x]⟩ : AC0Sequent _)) htrue.symm)
            valid_RL := Eq.trans oP.valid_RL (congrArg
              (fun x => some (⟨[.const x], [mkF b0]⟩ : AC0Sequent _)) htrue.symm) })
      · have hfalse : decide (c.1 = 0 ∧ b0.1 = 0) = false := decide_eq_false hcb
        have h1_neg_sz : (xorFlat (l1Block j hj c b0) false).size ≤ S1 := by
          have h1 := xorFlat_size_le (l1Block j hj c b0) false
          have hs := sumSize_atoms_eq_len (l1Block j hj c b0) fun f hf => (hL1_at b0 f hf).2.2
          have hl := hL1_len b0
          rw [hs] at h1
          have hp : 2 ^ (l1Block j hj c b0).length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos hl
          have hm := Nat.mul_le_mul hp (by omega :
            (l1Block j hj c b0).length + (l1Block j hj c b0).length + 1 ≤ 2 * L1 + 2)
          dsimp only [S1]; omega
        have h1_sum : AC02Formula.size.sumSize (l1Block j hj c b0) + (l1Block j hj c b0).length ≤ 2 * L1 := by
          have hs := sumSize_atoms_eq_len (l1Block j hj c b0) fun f hf => (hL1_at b0 f hf).2.2
          have hl := hL1_len b0
          omega
        have oP := pairOfNegXorFlat (by omega) (l1Block j hj c b0)
          (fun f hf => (hL1_at b0 f hf).1) (fun f hf => by rw [(hL1_at b0 f hf).2.1]; omega)
          (by have := hL1_sz b0; dsimp only [l1Formula] at this; omega)
          o1.builder o1.idx
          (Eq.trans o1.valid_get (congrArg
            (fun x => some (⟨[], [xorFlat (l1Block j hj c b0) x]⟩ : AC0Sequent _)) hfalse))
        have hm_b : 2 ^ (2 * (l1Block j hj c b0).length) * (4 * (l1Block j hj c b0).length + 12) + 8 ≤
            2 ^ (2 * L1) * (4 * L1 + 12) + 8 := by
          have hp : 2 ^ (2 * (l1Block j hj c b0).length) ≤ 2 ^ (2 * L1) :=
            Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left 2 (hL1_len b0))
          have hm := Nat.mul_le_mul hp (by have := hL1_len b0; omega :
            4 * (l1Block j hj c b0).length + 12 ≤ 4 * L1 + 12)
          omega
        refine {
          builder := oP.builder
          iLR := oP.iLR
          iRL := oP.iRL
          extra := o1.extra ++ oP.extra
          steps_eq := by rw [oP.steps_eq, o1.steps_eq, List.append_assoc]
          extra_le := by
            have h1 := o1.extra_le; have h2 := oP.extra_le
            simp only [List.length_append, l1Cost]
            dsimp only [L1] at hm_b
            omega
          valid_LR := Eq.trans oP.valid_LR (congrArg
            (fun x => some (⟨[mkF b0], [.const x]⟩ : AC0Sequent _)) hfalse.symm)
          valid_RL := Eq.trans oP.valid_RL (congrArg
            (fun x => some (⟨[.const x], [mkF b0]⟩ : AC0Sequent _)) hfalse.symm) })
    (List.finRange (j ^ 3)) b
  let fs2 := (List.finRange (j ^ 3)).map mkF
  let bs2 := (List.finRange (j ^ 3)).map mkB
  have hfs2_eq : fs2 = (b2Block j hj c).map l1Formula := by
    dsimp only [fs2, b2Block, mkF]
    rw [List.map_map]
    rfl
  have hlen2 : bs2.length = fs2.length := by simp [bs2, fs2]
  have hfs2_nx : ∀ f ∈ fs2, f.hasNoXor = true := fun f hf => by
    obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hf
    exact l1Formula_hasNoXor _ fun g hg => (hL1_at b0 g hg).1
  have hfs2_d : ∀ f ∈ fs2, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hf
    dsimp only [mkF]
    have := l1Formula_depth_le (l1Block j hj c b0) fun g hg => (hL1_at b0 g hg).2.1
    omega
  have hfs2_sz : (xorFlat fs2 (xorBoolList bs2)).size + 2 * AC02Formula.size.sumSize fs2 +
      2 * fs2.length + 10 ≤ maxSz := by
    have hsum : AC02Formula.size.sumSize fs2 ≤ L2 * S1 := by
      have := sumSize_map_le mkF S1 (List.finRange (j ^ 3)) fun b0 _ => hL1_sz b0
      rw [List.length_finRange] at this
      dsimp only [fs2]
      exact this
    have hx_sz : (xorFlat fs2 (xorBoolList bs2)).size ≤ S2 := by
      have h1 := xorFlat_size_le fs2 (xorBoolList bs2)
      have hfl : fs2.length = L2 := by simp [fs2, L2]
      rw [hfl] at h1
      have hm := Nat.mul_le_mul_left (2 ^ L2) (by omega :
        AC02Formula.size.sumSize fs2 + L2 + 1 ≤ L2 * S1 + L2 + 1)
      dsimp only [S2]; omega
    have hfl : fs2.length = L2 := by simp [fs2, L2]
    have hsum2 : AC02Formula.size.sumSize fs2 ≤ S2 := Nat.le_trans hsum (by omega)
    have hfl2 : fs2.length ≤ S2 := by rw [hfl]; omega
    omega
  have oEv := pushXorFlatEvalTrue (by omega) fs2 bs2 hlen2 hfs2_nx hfs2_d hfs2_sz oCol.idxs
    (by rw [oCol.len_eq]; simp [fs2]) oCol.builder
    (fun k hk => by
      have hk' : k < (List.finRange (j ^ 3)).length := by simpa [fs2] using hk
      have hpr := oCol.valid_all k hk'
      simp only [fs2, bs2, List.getElem_map, List.getElem_finRange] at hpr ⊢
      exact hpr)
  have hxor2 : xorBoolList bs2 = decide (c.1 = 0) := by
    have hj3 : 0 < j ^ 3 := Nat.pow_pos (by omega)
    have h := xorBoolList_singleton_zero (j ^ 3) hj3 (decide (c.1 = 0))
    have heq : bs2 = (List.finRange (j ^ 3)).map
        (fun k => decide (decide (c.1 = 0) = true ∧ k.1 = 0)) := by
      dsimp only [bs2]
      apply List.map_congr_left
      intro b0 _
      by_cases hc0 : c.1 = 0 <;> by_cases hb0 : b0.1 = 0 <;> simp [mkB, hc0, hb0]
    rw [heq]
    exact h
  have hres : BOut b ⟨[], [xorFlat ((b2Block j hj c).map l1Formula) (decide (c.1 = 0))]⟩
      (j ^ 3 * l1Cost j + 4 * j ^ 3 + 2) := {
    builder := oEv.builder
    idx := oEv.idx
    extra := oCol.extra ++ oEv.extra
    steps_eq := by rw [oEv.steps_eq, oCol.steps_eq, List.append_assoc]
    extra_le := by
      have h1' : oCol.extra.length ≤ j ^ 3 * l1Cost j :=
        Nat.le_trans oCol.extra_le (by rw [List.length_finRange])
      have hfl : fs2.length = j ^ 3 := by simp [fs2]
      have h2' : oEv.extra.length ≤ 4 * j ^ 3 + 2 :=
        Nat.le_trans oEv.extra_le (by rw [hfl])
      rw [List.length_append]
      omega
    valid_get := Eq.trans oEv.valid_get
      (congrArg (fun f => some (⟨[], [f]⟩ : AC0Sequent _)) (congrArg₂ xorFlat hfs2_eq hxor2)) }
  exact hres

private abbrev l2Cost (j : Nat) : Nat :=
  (j ^ 3 * l1Cost j + 4 * j ^ 3 + 2) + (2 ^ (2 * j ^ 3) * (4 * j ^ 3 + 12) + 8)

private def pushB3Grid {d maxSz : Nat} (j : Nat) (hj : 2 ≤ j) (hd6 : 6 ≤ d)
    (hsz : 16 * (2 ^ (j ^ 3) * (j ^ 3 * (2 ^ (j ^ 3) * (j ^ 3 *
      (2 ^ (8 * j ^ 2) * (2 * (8 * j ^ 2) + 2) + 2) + j ^ 3 + 1) + 2) + j ^ 3 + 1) + 2) +
      16 * (2 ^ (j ^ 3) * (j ^ 3 * (2 ^ (8 * j ^ 2) * (2 * (8 * j ^ 2) + 2) + 2) + j ^ 3 + 1) + 2) +
      16 * (2 ^ (8 * j ^ 2) * (2 * (8 * j ^ 2) + 2) + 2) + 100 ≤ maxSz)
    (b : AC0FregeBuilder (gridTseitinCNF (j ^ 2) (sq_ge_two hj)) d maxSz) :
    BOut b ⟨[], [l3Formula (b3Grid j hj) true]⟩ (j ^ 3 * l2Cost j + 4 * j ^ 3 + 2) := by
  let L1 := 8 * j ^ 2
  let L2 := j ^ 3
  let L3 := j ^ 3
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
  let S3 := 2 ^ L3 * (L3 * S2 + L3 + 1) + 2
  have h1_S1 : L1 ≤ S1 := by
    have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S1]; exact Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2))
  have h2_S2 : L2 * S1 + L2 + 1 ≤ S2 := by
    have hp : 1 ≤ 2 ^ L2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S2]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have h3_S3 : L3 * S2 + L3 + 1 ≤ S3 := by
    have hp : 1 ≤ 2 ^ L3 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S3]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have hS_max : 16 * S3 + 16 * S2 + 16 * S1 + 100 ≤ maxSz := hsz
  have hL2_sz : ∀ c : Fin (j ^ 3), (l2Formula (b2Block j hj c)).size ≤ S2 := fun c =>
    l2Formula_size_le (b2Block j hj c)
      (b2Block_len j hj _ (List.mem_map_of_mem (List.mem_finRange c)))
      (fun l1 hl1 => l1Block_len j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1)
      (fun l1 hl1 f hf => (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1 f hf).2.2)
  have hL1_sum_b2 : ∀ c : Fin (j ^ 3),
      AC02Formula.size.sumSize ((b2Block j hj c).map l1Formula) + (b2Block j hj c).length ≤
        L2 * S1 + L2 := fun c => by
    have h1 := sumSize_map_le l1Formula S1 (b2Block j hj c) fun l1 hl1 =>
      l1Formula_size_le l1 (l1Block_len j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1)
        fun f hf => (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1 f hf).2.2
    have hlen : (b2Block j hj c).length ≤ L2 :=
      b2Block_len j hj _ (List.mem_map_of_mem (List.mem_finRange c))
    have h2 : (b2Block j hj c).length * S1 ≤ L2 * S1 := Nat.mul_le_mul_right S1 hlen
    omega
  let mkF : Fin (j ^ 3) → AC02Formula _ := fun c => l2Formula (b2Block j hj c)
  let mkB : Fin (j ^ 3) → Bool := fun c => decide (c.1 = 0)
  have oCol := pushCollectPairs mkF mkB (l2Cost j)
    (fun bInit c => by
      have o1 := pushB2Block j hj hd6 (by omega) c bInit
      by_cases hc : c.1 = 0
      · have htrue : decide (c.1 = 0) = true := decide_eq_true hc
        have hF_nx : (mkF c).hasNoXor = true := l2Formula_hasNoXor _ fun l1 hl1 f hf =>
          (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1 f hf).1
        have hF_d : (mkF c).depth ≤ d := by
          dsimp only [mkF]
          have := l2Formula_depth_le (b2Block j hj c) fun l1 hl1 f hf =>
            (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1 f hf).2.1
          omega
        have oP := pairOfPosTheorem (mkF c) hF_nx hF_d
          (by have := hL2_sz c; dsimp only [mkF]; omega) o1.builder o1.idx
          (Eq.trans o1.valid_get (congrArg
            (fun x => some (⟨[], [xorFlat ((b2Block j hj c).map l1Formula) x]⟩ : AC0Sequent _)) htrue))
        refine {
          builder := oP.builder
          iLR := oP.iLR
          iRL := oP.iRL
          extra := o1.extra ++ oP.extra
          steps_eq := by rw [oP.steps_eq, o1.steps_eq, List.append_assoc]
          extra_le := by
            have h1 := o1.extra_le; have h2 := oP.extra_le
            simp only [List.length_append, l2Cost]
            omega
          valid_LR := Eq.trans oP.valid_LR (congrArg
            (fun x => some (⟨[mkF c], [.const x]⟩ : AC0Sequent _)) htrue.symm)
          valid_RL := Eq.trans oP.valid_RL (congrArg
            (fun x => some (⟨[.const x], [mkF c]⟩ : AC0Sequent _)) htrue.symm) }
      · have hfalse : decide (c.1 = 0) = false := decide_eq_false hc
        have h_at : ∀ l1 ∈ (b2Block j hj c).map l1Formula, l1.hasNoXor = true := fun l1 hl1 => by
          obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl1
          exact l1Formula_hasNoXor l0 fun f hf =>
            (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l0 hl0 f hf).1
        have h_d : ∀ l1 ∈ (b2Block j hj c).map l1Formula, l1.depth + 2 ≤ d := fun l1 hl1 => by
          obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl1
          have := l1Formula_depth_le l0 fun f hf =>
            (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l0 hl0 f hf).2.1
          omega
        have h_f_sz : (xorFlat ((b2Block j hj c).map l1Formula) false).size ≤ S2 := by
          have h1 := xorFlat_size_le ((b2Block j hj c).map l1Formula) false
          have hs := hL1_sum_b2 c
          have hm_len : ((b2Block j hj c).map l1Formula).length = (b2Block j hj c).length :=
            List.length_map _
          have hlen : ((b2Block j hj c).map l1Formula).length ≤ L2 := by
            rw [hm_len]
            exact b2Block_len j hj _ (List.mem_map_of_mem (List.mem_finRange c))
          have hp : 2 ^ ((b2Block j hj c).map l1Formula).length ≤ 2 ^ L2 :=
            Nat.pow_le_pow_right Nat.two_pos hlen
          have hm := Nat.mul_le_mul hp (by
            have h_eq : ((b2Block j hj c).map l1Formula).length = (b2Block j hj c).length := hm_len
            omega : AC02Formula.size.sumSize ((b2Block j hj c).map l1Formula) +
              ((b2Block j hj c).map l1Formula).length + 1 ≤ L2 * S1 + L2 + 1)
          dsimp only [S2]; omega
        have oP := pairOfNegXorFlat (by omega) ((b2Block j hj c).map l1Formula) h_at h_d
          (by
            have hsum := hL1_sum_b2 c
            rw [List.length_map]
            have hT := hL2_sz c
            dsimp only [l2Formula] at hT
            have h2s : L2 * S1 + L2 + 1 ≤ S2 := h2_S2
            omega)
          o1.builder o1.idx
          (Eq.trans o1.valid_get (congrArg
            (fun x => some (⟨[], [xorFlat ((b2Block j hj c).map l1Formula) x]⟩ : AC0Sequent _)) hfalse))
        have hlen_m : ((b2Block j hj c).map l1Formula).length = j ^ 3 := by simp [b2Block]
        have he2_eq : 2 ^ (2 * ((b2Block j hj c).map l1Formula).length) *
            (4 * ((b2Block j hj c).map l1Formula).length + 12) + 8 =
            2 ^ (2 * j ^ 3) * (4 * j ^ 3 + 12) + 8 := by rw [hlen_m]
        have he1 := o1.extra_le
        have he2 := Nat.le_trans oP.extra_le (Nat.le_of_eq he2_eq)
        refine {
          builder := oP.builder
          iLR := oP.iLR
          iRL := oP.iRL
          extra := o1.extra ++ oP.extra
          steps_eq := by rw [oP.steps_eq, o1.steps_eq, List.append_assoc]
          extra_le := by
            simp only [List.length_append, l2Cost]
            omega
          valid_LR := Eq.trans oP.valid_LR (congrArg
            (fun x => some (⟨[mkF c], [.const x]⟩ : AC0Sequent _)) hfalse.symm)
          valid_RL := Eq.trans oP.valid_RL (congrArg
            (fun x => some (⟨[.const x], [mkF c]⟩ : AC0Sequent _)) hfalse.symm) })
    (List.finRange (j ^ 3)) b
  let fs3 := (List.finRange (j ^ 3)).map mkF
  let bs3 := (List.finRange (j ^ 3)).map mkB
  have hfs3_eq : fs3 = (b3Grid j hj).map l2Formula := by
    dsimp only [fs3, b3Grid, mkF]
    rw [List.map_map]
    rfl
  have hlen3 : bs3.length = fs3.length := by simp [bs3, fs3]
  have hfs3_nx : ∀ f ∈ fs3, f.hasNoXor = true := fun f hf => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
    exact l2Formula_hasNoXor _ fun l1 hl1 g hg =>
      (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1 g hg).1
  have hfs3_d : ∀ f ∈ fs3, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
    dsimp only [mkF]
    have := l2Formula_depth_le (b2Block j hj c) fun l1 hl1 g hg =>
      (b3Grid_atom j hj _ (List.mem_map_of_mem (List.mem_finRange c)) l1 hl1 g hg).2.1
    omega
  have hfs3_sz : (xorFlat fs3 (xorBoolList bs3)).size + 2 * AC02Formula.size.sumSize fs3 +
      2 * fs3.length + 10 ≤ maxSz := by
    have hsum : AC02Formula.size.sumSize fs3 ≤ L3 * S2 := by
      have := sumSize_map_le mkF S2 (List.finRange (j ^ 3)) fun c _ => hL2_sz c
      rw [List.length_finRange] at this
      dsimp only [fs3]
      exact this
    have hx_sz : (xorFlat fs3 (xorBoolList bs3)).size ≤ S3 := by
      have h1 := xorFlat_size_le fs3 (xorBoolList bs3)
      have hfl : fs3.length = L3 := by simp [fs3, L3]
      rw [hfl] at h1
      have hm := Nat.mul_le_mul_left (2 ^ L3) (by omega :
        AC02Formula.size.sumSize fs3 + L3 + 1 ≤ L3 * S2 + L3 + 1)
      dsimp only [S3]; omega
    have hfl : fs3.length = L3 := by simp [fs3, L3]
    have hsum3 : AC02Formula.size.sumSize fs3 ≤ S3 := Nat.le_trans hsum (by omega)
    have hfl3 : fs3.length ≤ S3 := by rw [hfl]; omega
    omega
  have oEv := pushXorFlatEvalTrue (by omega) fs3 bs3 hlen3 hfs3_nx hfs3_d hfs3_sz oCol.idxs
    (by rw [oCol.len_eq]; simp [fs3]) oCol.builder
    (fun k hk => by
      have hk' : k < (List.finRange (j ^ 3)).length := by simpa [fs3] using hk
      have hpr := oCol.valid_all k hk'
      simp only [fs3, bs3, List.getElem_map, List.getElem_finRange] at hpr ⊢
      exact hpr)
  have hxor3 : xorBoolList bs3 = true := by
    have hj3 : 0 < j ^ 3 := Nat.pow_pos (by omega)
    have h := xorBoolList_singleton_zero (j ^ 3) hj3 true
    have heq : bs3 = (List.finRange (j ^ 3)).map
        (fun k => decide (true = true ∧ k.1 = 0)) := by
      dsimp only [bs3]
      apply List.map_congr_left
      intro c _
      by_cases hc : c.1 = 0 <;> simp [mkB, hc]
    rw [heq]
    exact h
  refine {
    builder := oEv.builder
    idx := oEv.idx
    extra := oCol.extra ++ oEv.extra
    steps_eq := by rw [oEv.steps_eq, oCol.steps_eq, List.append_assoc]
    extra_le := by
      have h1' : oCol.extra.length ≤ j ^ 3 * l2Cost j :=
        Nat.le_trans oCol.extra_le (by rw [List.length_finRange])
      have hfl : fs3.length = j ^ 3 := by simp [fs3]
      have h2' : oEv.extra.length ≤ 4 * j ^ 3 + 2 :=
        Nat.le_trans oEv.extra_le (by rw [hfl])
      rw [List.length_append]
      omega
    valid_get := Eq.trans oEv.valid_get
      (congrArg (fun f => some (⟨[], [f]⟩ : AC0Sequent _)) (congrArg₂ xorFlat hfs3_eq hxor3)) }

/-! ### Final All-False Refutation & Subexponential Depth-`6` `gridTseitin` Theorem -/

private def pushConstFalsePair {n : Nat} {cnf : CNF n} {d maxSz : Nat} (hsz : 3 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) : PairOut b (.const false) false 1 :=
  let oAx := pushAx (.const false) rfl (Nat.zero_le d) (by simp [AC02Formula.size]; omega) b
  ⟨oAx.builder, oAx.idx, oAx.idx, oAx.extra, oAx.steps_eq, oAx.extra_le, oAx.valid_get, oAx.valid_get⟩

private def pushRefuteAllFalseL1 {n : Nat} {cnf : CNF n} {d maxSz L1 : Nat}
    (hd6 : 6 ≤ d) (l1 : List (AC02Formula n)) (hlen : l1.length ≤ L1)
    (hcf : ∀ f ∈ l1, f = .const false)
    (hsz : 16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[l1Formula l1], []⟩ (2 ^ L1 * (2 * L1 + 6) + L1 + 2) := by
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  have hS_max : 16 * S1 + 100 ≤ maxSz := hsz
  have h_sz_l1 : (l1Formula l1).size ≤ S1 :=
    l1Formula_size_le l1 hlen fun f hf => by rw [hcf f hf]; rfl
  let mkF : { f : AC02Formula n // f ∈ l1 } → AC02Formula n := fun _ => .const false
  let mkB : { f : AC02Formula n // f ∈ l1 } → Bool := fun _ => false
  have oCol := pushCollectPairs mkF mkB 1
    (fun bInit _ => pushConstFalsePair (by omega) bInit)
    l1.attach b
  let bs := l1.attach.map mkB
  have hlen_bs : bs.length = l1.length := by simp [bs]
  have hnx : ∀ f ∈ l1, f.hasNoXor = true := fun f hf => by rw [hcf f hf]; rfl
  have hd : ∀ f ∈ l1, f.depth + 2 ≤ d := fun f hf => by rw [hcf f hf]; dsimp only [AC02Formula.depth]; omega
  have hsum : AC02Formula.size.sumSize l1 = l1.length :=
    sumSize_atoms_eq_len l1 fun f hf => by rw [hcf f hf]; rfl
  have hxor_f : (!xorBoolList bs) = true := by
    dsimp only [bs, mkB]; rw [xorBoolList_all_false]; rfl
  have oEv := pushXorFlatEvalFalse (by omega) l1 bs hlen_bs hnx hd
    (by
      have h1 : (xorFlat l1 (!xorBoolList bs)).size ≤ S1 := by
        rw [hxor_f]
        dsimp only [l1Formula] at h_sz_l1
        exact h_sz_l1
      have hlen_S1 : l1.length ≤ S1 := by
        have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
        dsimp only [S1]
        exact Nat.le_trans hlen (Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
          (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)))
      omega)
    oCol.idxs (by rw [oCol.len_eq, List.length_attach]) oCol.builder
    (fun k hk => by
      have hk' : k < l1.attach.length := by simpa using hk
      have hpr := oCol.valid_all k hk'
      have hf_eq : mkF (l1.attach[k]'hk') = l1[k]'hk := (hcf (l1[k]'hk) (List.getElem_mem hk)).symm
      have hb_eq : mkB (l1.attach[k]'hk') = bs[k]'(by omega) := by
        simp only [bs, List.getElem_map, List.getElem_attach]
      exact ⟨Eq.trans hpr.1 (congrArg₂ (fun a c => some (⟨[a], [.const c]⟩ : AC0Sequent _)) hf_eq hb_eq),
        Eq.trans hpr.2 (congrArg₂ (fun a c => some (⟨[.const c], [a]⟩ : AC0Sequent _)) hf_eq hb_eq)⟩)
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hlen)
    (by omega : 2 * l1.length + 6 ≤ 2 * L1 + 6)
  refine {
    builder := oEv.builder
    idx := oEv.idx
    extra := oCol.extra ++ oEv.extra
    steps_eq := by rw [oEv.steps_eq, oCol.steps_eq, List.append_assoc]
    extra_le := by
      have h1 := oCol.extra_le; have h2 := oEv.extra_le
      have h_att : l1.attach.length = l1.length := List.length_attach
      rw [List.length_append]
      omega
    valid_get := Eq.trans oEv.valid_get
      (congrArg (fun x => some (⟨[xorFlat l1 x], []⟩ : AC0Sequent _)) hxor_f) }

private def pushRefuteAllFalseL2 {n : Nat} {cnf : CNF n} {d maxSz L1 L2 : Nat}
    (hd6 : 6 ≤ d) (b2 : List (List (AC02Formula n)))
    (hlen2 : b2.length ≤ L2) (hlen1 : ∀ l1 ∈ b2, l1.length ≤ L1)
    (hcf : ∀ l1 ∈ b2, ∀ f ∈ l1, f = .const false)
    (hsz : 16 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[l2Formula b2], []⟩
      (L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 2) := by
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
  have hS_max : 16 * S2 + 16 * S1 + 100 ≤ maxSz := hsz
  let mkF : { l1 : List (AC02Formula n) // l1 ∈ b2 } → AC02Formula n := fun x => l1Formula x.1
  let mkB : { l1 : List (AC02Formula n) // l1 ∈ b2 } → Bool := fun _ => false
  let perB := 2 ^ L1 * (2 * L1 + 6) + L1 + 5
  have oCol := pushCollectPairs mkF mkB perB
    (fun bInit l1 => by
      have o1 := pushRefuteAllFalseL1 hd6 l1.1 (hlen1 l1.1 l1.2) (hcf l1.1 l1.2)
        (by omega) bInit
      have hnx : (l1Formula l1.1).hasNoXor = true :=
        l1Formula_hasNoXor l1.1 fun f hf => by rw [hcf l1.1 l1.2 f hf]; rfl
      have hd : (l1Formula l1.1).depth ≤ d := by
        have := l1Formula_depth_le l1.1 fun f hf => by rw [hcf l1.1 l1.2 f hf]; rfl
        omega
      have hsz1 : (l1Formula l1.1).size ≤ S1 :=
        l1Formula_size_le l1.1 (hlen1 l1.1 l1.2) fun f hf => by rw [hcf l1.1 l1.2 f hf]; rfl
      have oP := pairOfRefuted (mkF l1) hnx hd (by dsimp only [mkF]; omega)
        o1.builder o1.idx o1.valid_get
      exact {
        builder := oP.builder
        iLR := oP.iLR
        iRL := oP.iRL
        extra := o1.extra ++ oP.extra
        steps_eq := by rw [oP.steps_eq, o1.steps_eq, List.append_assoc]
        extra_le := by
          have h1 := o1.extra_le; have h2 := oP.extra_le
          simp only [List.length_append, perB]; omega
        valid_LR := oP.valid_LR
        valid_RL := oP.valid_RL })
    b2.attach b
  let fs := b2.map l1Formula
  let bs := b2.attach.map mkB
  have hlen_bs : bs.length = fs.length := by simp [bs, fs]
  have hnx : ∀ f ∈ fs, f.hasNoXor = true := fun f hf => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
    exact l1Formula_hasNoXor l1 fun g hg => by rw [hcf l1 hl1 g hg]; rfl
  have hd : ∀ f ∈ fs, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
    have := l1Formula_depth_le l1 fun g hg => by rw [hcf l1 hl1 g hg]; rfl
    omega
  have hsum : AC02Formula.size.sumSize fs ≤ L2 * S1 := by
    have := sumSize_map_le l1Formula S1 b2 fun l1 hl1 =>
      l1Formula_size_le l1 (hlen1 l1 hl1) fun g hg => by rw [hcf l1 hl1 g hg]; rfl
    have h2 : b2.length * S1 ≤ L2 * S1 := Nat.mul_le_mul_right S1 hlen2
    dsimp only [fs]; omega
  have hxor_f : (!xorBoolList bs) = true := by
    dsimp only [bs, mkB]; rw [xorBoolList_all_false]; rfl
  have hsz2 : (l2Formula b2).size ≤ S2 :=
    l2Formula_size_le b2 hlen2 hlen1 fun l1 hl1 g hg => by rw [hcf l1 hl1 g hg]; rfl
  have h1_S1 : L1 ≤ S1 := by
    have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S1]; exact Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2))
  have h2_S2 : L2 * S1 + L2 + 1 ≤ S2 := by
    have hp : 1 ≤ 2 ^ L2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S2]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have oEv := pushXorFlatEvalFalse (by omega) fs bs hlen_bs hnx hd
    (by
      have h1 : (xorFlat fs (!xorBoolList bs)).size ≤ S2 := by
        rw [hxor_f]; dsimp only [l2Formula] at hsz2; exact hsz2
      have hsum_S2 : AC02Formula.size.sumSize fs ≤ S2 := Nat.le_trans hsum (by omega)
      have hfl_S2 : fs.length ≤ S2 := by
        have hfl : fs.length ≤ L2 := by simp [fs, hlen2]
        omega
      omega)
    oCol.idxs (by rw [oCol.len_eq, List.length_attach]; simp [fs]) oCol.builder
    (fun k hk => by
      have hk' : k < b2.attach.length := by simpa [fs] using hk
      have hpr := oCol.valid_all k hk'
      simp only [fs, bs, mkF, mkB, List.getElem_map, List.getElem_attach] at hpr ⊢
      exact hpr)
  have hml : b2.length * perB ≤ L2 * perB := Nat.mul_le_mul_right perB hlen2
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (by simp [fs, hlen2] : fs.length ≤ L2))
    (by simp [fs]; omega : 2 * fs.length + 6 ≤ 2 * L2 + 6)
  refine {
    builder := oEv.builder
    idx := oEv.idx
    extra := oCol.extra ++ oEv.extra
    steps_eq := by rw [oEv.steps_eq, oCol.steps_eq, List.append_assoc]
    extra_le := by
      have h1 := oCol.extra_le; have h2 := oEv.extra_le
      have h_att : b2.attach.length = b2.length := List.length_attach
      have h1' : oCol.extra.length ≤ b2.length * perB := by rw [← h_att]; exact h1
      dsimp only [perB] at h1' hml
      rw [List.length_append]
      omega
    valid_get := Eq.trans oEv.valid_get
      (congrArg (fun x => some (⟨[xorFlat fs x], []⟩ : AC0Sequent _)) hxor_f) }

private def pushRefuteAllFalseL3 {n : Nat} {cnf : CNF n} {d maxSz L1 L2 L3 : Nat}
    (hd6 : 6 ≤ d) (b3 : List (List (List (AC02Formula n))))
    (hlen3 : b3.length ≤ L3) (hlen2 : ∀ b2 ∈ b3, b2.length ≤ L2)
    (hlen1 : ∀ b2 ∈ b3, ∀ l1 ∈ b2, l1.length ≤ L1)
    (hcf : ∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f = .const false)
    (hsz : 16 * (2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      L3 + 1) + 2) + 16 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iIn : Nat)
    (hiIn : ac0FregeGet (ac0FregeRun [] b.steps) iIn = some ⟨[], [l3Formula b3 true]⟩) :
    BOut b ⟨[], []⟩
      (L3 * (L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 5) +
        2 ^ L3 * (2 * L3 + 6) + 4) := by
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
  let S3 := 2 ^ L3 * (L3 * S2 + L3 + 1) + 2
  have hS_max : 16 * S3 + 16 * S2 + 16 * S1 + 100 ≤ maxSz := hsz
  let mkF : { b2 : List (List (AC02Formula n)) // b2 ∈ b3 } → AC02Formula n := fun x => l2Formula x.1
  let mkB : { b2 : List (List (AC02Formula n)) // b2 ∈ b3 } → Bool := fun _ => false
  let perB := L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 5
  have oCol := pushCollectPairs mkF mkB perB
    (fun bInit b2 => by
      have o1 := pushRefuteAllFalseL2 hd6 b2.1 (hlen2 b2.1 b2.2) (hlen1 b2.1 b2.2) (hcf b2.1 b2.2)
        (by omega) bInit
      have hnx : (l2Formula b2.1).hasNoXor = true :=
        l2Formula_hasNoXor b2.1 fun l1 hl1 f hf => by rw [hcf b2.1 b2.2 l1 hl1 f hf]; rfl
      have hd : (l2Formula b2.1).depth ≤ d := by
        have := l2Formula_depth_le b2.1 fun l1 hl1 f hf => by rw [hcf b2.1 b2.2 l1 hl1 f hf]; rfl
        omega
      have hsz2 : (l2Formula b2.1).size ≤ S2 :=
        l2Formula_size_le b2.1 (hlen2 b2.1 b2.2) (hlen1 b2.1 b2.2)
          fun l1 hl1 f hf => by rw [hcf b2.1 b2.2 l1 hl1 f hf]; rfl
      have oP := pairOfRefuted (mkF b2) hnx hd (by dsimp only [mkF]; omega)
        o1.builder o1.idx o1.valid_get
      exact {
        builder := oP.builder
        iLR := oP.iLR
        iRL := oP.iRL
        extra := o1.extra ++ oP.extra
        steps_eq := by rw [oP.steps_eq, o1.steps_eq, List.append_assoc]
        extra_le := by
          have h1 := o1.extra_le; have h2 := oP.extra_le
          simp only [List.length_append, perB]; omega
        valid_LR := oP.valid_LR
        valid_RL := oP.valid_RL })
    b3.attach b
  let fs := b3.map l2Formula
  let bs := b3.attach.map mkB
  have hlen_bs : bs.length = fs.length := by simp [bs, fs]
  have hnx : ∀ f ∈ fs, f.hasNoXor = true := fun f hf => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hf
    exact l2Formula_hasNoXor b2 fun l1 hl1 g hg => by rw [hcf b2 hb2 l1 hl1 g hg]; rfl
  have hd : ∀ f ∈ fs, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hf
    have := l2Formula_depth_le b2 fun l1 hl1 g hg => by rw [hcf b2 hb2 l1 hl1 g hg]; rfl
    omega
  have hsum : AC02Formula.size.sumSize fs ≤ L3 * S2 := by
    have := sumSize_map_le l2Formula S2 b3 fun b2 hb2 =>
      l2Formula_size_le b2 (hlen2 b2 hb2) (hlen1 b2 hb2)
        fun l1 hl1 g hg => by rw [hcf b2 hb2 l1 hl1 g hg]; rfl
    have h2 : b3.length * S2 ≤ L3 * S2 := Nat.mul_le_mul_right S2 hlen3
    dsimp only [fs]; omega
  have hxor_f : (!xorBoolList bs) = true := by
    dsimp only [bs, mkB]; rw [xorBoolList_all_false]; rfl
  have hsz3 : (l3Formula b3 true).size ≤ S3 :=
    l3Formula_size_le b3 true hlen3 hlen2 hlen1
      fun b2 hb2 l1 hl1 g hg => by rw [hcf b2 hb2 l1 hl1 g hg]; rfl
  have h1_S1 : L1 ≤ S1 := by
    have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S1]; exact Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2))
  have h2_S2 : L2 * S1 + L2 + 1 ≤ S2 := by
    have hp : 1 ≤ 2 ^ L2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S2]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have h3_S3 : L3 * S2 + L3 + 1 ≤ S3 := by
    have hp : 1 ≤ 2 ^ L3 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S3]; exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have oEv := pushXorFlatEvalFalse (by omega) fs bs hlen_bs hnx hd
    (by
      have h1 : (xorFlat fs (!xorBoolList bs)).size ≤ S3 := by
        rw [hxor_f]; dsimp only [l3Formula] at hsz3; exact hsz3
      have hsum_S3 : AC02Formula.size.sumSize fs ≤ S3 := Nat.le_trans hsum (by omega)
      have hfl_S3 : fs.length ≤ S3 := by
        have hfl : fs.length ≤ L3 := by simp [fs, hlen3]
        omega
      omega)
    oCol.idxs (by rw [oCol.len_eq, List.length_attach]; simp [fs]) oCol.builder
    (fun k hk => by
      have hk' : k < b3.attach.length := by simpa [fs] using hk
      have hpr := oCol.valid_all k hk'
      simp only [fs, bs, mkF, mkB, List.getElem_map, List.getElem_attach] at hpr ⊢
      exact hpr)
  have hiIn' : ac0FregeGet (ac0FregeRun [] oEv.builder.steps) iIn = some ⟨[], [l3Formula b3 true]⟩ := by
    have hg := ac0FregeRun_mono_get b.steps (oCol.extra ++ oEv.extra) iIn _ hiIn
    rw [← List.append_assoc, ← oCol.steps_eq, ← oEv.steps_eq] at hg; exact hg
  have oCut := pushCut (l3Formula b3 true) [] [] (fun _ h => by cases h) (fun _ h => by cases h)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oEv.builder iIn oEv.idx hiIn'
    (Eq.trans oEv.valid_get
      (congrArg (fun x => some (⟨[xorFlat fs x], []⟩ : AC0Sequent _)) hxor_f))
  have hml : b3.length * perB ≤ L3 * perB := Nat.mul_le_mul_right perB hlen3
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (by simp [fs, hlen3] : fs.length ≤ L3))
    (by simp [fs]; omega : 2 * fs.length + 6 ≤ 2 * L3 + 6)
  refine {
    builder := oCut.builder
    idx := oCut.idx
    extra := oCol.extra ++ oEv.extra ++ oCut.extra
    steps_eq := by rw [oCut.steps_eq, oEv.steps_eq, oCol.steps_eq]; simp [List.append_assoc]
    extra_le := by
      have h1 := oCol.extra_le; have h2 := oEv.extra_le; have h3 := oCut.extra_le
      have h_att : b3.attach.length = b3.length := List.length_attach
      have h1' : oCol.extra.length ≤ b3.length * perB := by rw [← h_att]; exact h1
      dsimp only [perB] at h1' hml
      rw [List.length_append, List.length_append]
      omega
    valid_get := oCut.valid_get }

private theorem two_pow_add_self (k : Nat) : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
  rw [Nat.pow_succ]; omega

private theorem two_mul_add_two_le_pow (k : Nat) : 2 * k + 2 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have heq : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [heq, Nat.pow_succ]
    omega

private theorem sixteen_mul_add_twelve_le_pow (k : Nat) (hk : 8 ≤ k) : 16 * k + 12 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h8 : 2 ^ 8 ≤ 2 ^ m := Nat.pow_le_pow_right Nat.two_pos hm
    have hd : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := two_pow_add_self m
    have h16 : 16 ≤ 2 ^ 8 := by decide
    omega

private theorem j_pow_eight_le_pow_two_j3 (j : Nat) (hj : 2 ≤ j) : j ^ 8 ≤ 2 ^ (2 * j ^ 3) := by
  have hj_le : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
  have h1 : j ^ 8 ≤ (2 ^ j) ^ 8 := Nat.pow_le_pow_left hj_le 8
  rw [← Nat.pow_mul] at h1
  have h2 : j * 8 ≤ 2 * j ^ 3 := by
    have hj2 : 4 ≤ j ^ 2 := by rw [Nat.pow_two]; nlinarith
    have hj3 : j ^ 3 = j * j ^ 2 := by ring
    nlinarith
  exact Nat.le_trans h1 (Nat.pow_le_pow_right Nat.two_pos h2)

private theorem grid_maxSz_bound (j : Nat) (hj : 2 ≤ j) :
    let L1 := 8 * j ^ 2
    let L2 := j ^ 3
    let L3 := j ^ 3
    let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
    let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
    let S3 := 2 ^ L3 * (L3 * S2 + L3 + 1) + 2
    16 * S3 + 16 * S2 + 16 * S1 + 100 ≤ 2 ^ (14 * j ^ 3) := by
  intro L1 L2 L3 S1 S2 S3
  have hj3_ge8 : 8 ≤ j ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hj 3)
  have hL1_le : L1 ≤ 4 * j ^ 3 := by
    have : j ^ 3 = j * j ^ 2 := by ring
    dsimp only [L1]; nlinarith
  have hS1_ub : S1 ≤ 2 ^ (8 * j ^ 3 + 3) := by
    have ha := two_mul_add_two_le_pow L1
    have hb : 2 ^ L1 * (2 * L1 + 2) ≤ 2 ^ L1 * 2 ^ (L1 + 2) := Nat.mul_le_mul_left _ ha
    rw [← Nat.pow_add] at hb
    have hpow : 2 ^ (L1 + (L1 + 2)) ≤ 2 ^ (8 * j ^ 3 + 2) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    have h2 : 2 ≤ 2 ^ (8 * j ^ 3 + 2) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have h3 : 2 ^ (8 * j ^ 3 + 2) + 2 ^ (8 * j ^ 3 + 2) = 2 ^ (8 * j ^ 3 + 3) :=
      two_pow_add_self (8 * j ^ 3 + 2)
    dsimp only [S1]; omega
  have hL2_pow : L2 ≤ 2 ^ L2 := Nat.lt_two_pow_self.le
  have hS2_ub : S2 ≤ 2 ^ (10 * j ^ 3 + 5) := by
    have hmul : L2 * S1 ≤ 2 ^ L2 * 2 ^ (8 * j ^ 3 + 3) := Nat.mul_le_mul hL2_pow hS1_ub
    rw [← Nat.pow_add] at hmul
    have hdouble : L2 + (8 * j ^ 3 + 3) = 9 * j ^ 3 + 3 := by dsimp only [L2]; omega
    rw [hdouble] at hmul
    have hsum : L2 + 1 ≤ 2 ^ (9 * j ^ 3 + 3) := by
      have h1 : 1 ≤ 2 ^ (9 * j ^ 3 + 2) := Nat.one_le_pow _ _ (by omega)
      have hle : L2 ≤ 2 ^ (9 * j ^ 3 + 2) :=
        Nat.le_trans hL2_pow (Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L2]; omega))
      have hd : 2 ^ (9 * j ^ 3 + 2) + 2 ^ (9 * j ^ 3 + 2) = 2 ^ (9 * j ^ 3 + 3) :=
        two_pow_add_self (9 * j ^ 3 + 2)
      omega
    have hdbl : 2 ^ (9 * j ^ 3 + 3) + 2 ^ (9 * j ^ 3 + 3) = 2 ^ (9 * j ^ 3 + 4) :=
      two_pow_add_self (9 * j ^ 3 + 3)
    have hp : 2 ^ L2 * (L2 * S1 + L2 + 1) ≤ 2 ^ L2 * 2 ^ (9 * j ^ 3 + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.pow_add] at hp
    have heq : L2 + (9 * j ^ 3 + 4) = 10 * j ^ 3 + 4 := by dsimp only [L2]; omega
    rw [heq] at hp
    have h2 : 2 ≤ 2 ^ (10 * j ^ 3 + 4) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hd : 2 ^ (10 * j ^ 3 + 4) + 2 ^ (10 * j ^ 3 + 4) = 2 ^ (10 * j ^ 3 + 5) :=
      two_pow_add_self (10 * j ^ 3 + 4)
    dsimp only [S2]; omega
  have hS3_ub : S3 ≤ 2 ^ (12 * j ^ 3 + 7) := by
    have hmul : L3 * S2 ≤ 2 ^ L3 * 2 ^ (10 * j ^ 3 + 5) := Nat.mul_le_mul hL2_pow hS2_ub
    rw [← Nat.pow_add] at hmul
    have heq0 : L3 + (10 * j ^ 3 + 5) = 11 * j ^ 3 + 5 := by dsimp only [L3]; omega
    rw [heq0] at hmul
    have hsum : L3 + 1 ≤ 2 ^ (11 * j ^ 3 + 5) := by
      have h1 : 1 ≤ 2 ^ (11 * j ^ 3 + 4) := Nat.one_le_pow _ _ (by omega)
      have hle : L3 ≤ 2 ^ (11 * j ^ 3 + 4) :=
        Nat.le_trans hL2_pow (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have hd : 2 ^ (11 * j ^ 3 + 4) + 2 ^ (11 * j ^ 3 + 4) = 2 ^ (11 * j ^ 3 + 5) :=
        two_pow_add_self (11 * j ^ 3 + 4)
      omega
    have hd : 2 ^ (11 * j ^ 3 + 5) + 2 ^ (11 * j ^ 3 + 5) = 2 ^ (11 * j ^ 3 + 6) :=
      two_pow_add_self (11 * j ^ 3 + 5)
    have hp : 2 ^ L3 * (L3 * S2 + L3 + 1) ≤ 2 ^ L3 * 2 ^ (11 * j ^ 3 + 6) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← Nat.pow_add] at hp
    have heq : L3 + (11 * j ^ 3 + 6) = 12 * j ^ 3 + 6 := by dsimp only [L3]; omega
    rw [heq] at hp
    have h2 : 2 ≤ 2 ^ (12 * j ^ 3 + 6) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hd2 : 2 ^ (12 * j ^ 3 + 6) + 2 ^ (12 * j ^ 3 + 6) = 2 ^ (12 * j ^ 3 + 7) :=
      two_pow_add_self (12 * j ^ 3 + 6)
    dsimp only [S3]; omega
  have hS1_S3 : S1 ≤ 2 ^ (12 * j ^ 3 + 7) :=
    Nat.le_trans hS1_ub (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hS2_S3 : S2 ≤ 2 ^ (12 * j ^ 3 + 7) :=
    Nat.le_trans hS2_ub (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h100 : 100 ≤ 2 ^ (12 * j ^ 3 + 7) :=
    Nat.le_trans (by decide : 100 ≤ 2 ^ 7) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h49 : 16 * S3 + 16 * S2 + 16 * S1 + 100 ≤ 64 * 2 ^ (12 * j ^ 3 + 7) := by omega
  have hpow : 64 * 2 ^ (12 * j ^ 3 + 7) = 2 ^ (12 * j ^ 3 + 13) := by
    have : 64 = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_add]; congr 1; omega
  have hfin : 2 ^ (12 * j ^ 3 + 13) ≤ 2 ^ (14 * j ^ 3) :=
    Nat.pow_le_pow_right Nat.two_pos (by omega)
  omega

private theorem grid_l1Cost_bound (j : Nat) (hj : 2 ≤ j) :
    l1Cost j ≤ 2 ^ (11 * j ^ 3) := by
  let L1 := 8 * j ^ 2
  have hj3_ge8 : 8 ≤ j ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hj 3)
  have hL1_le : L1 ≤ 4 * j ^ 3 := by
    have : j ^ 3 = j * j ^ 2 := by ring
    dsimp only [L1]; nlinarith
  have hpow8 : j ^ 8 ≤ 2 ^ (2 * j ^ 3) := j_pow_eight_le_pow_two_j3 j hj
  have h16 := sixteen_mul_add_twelve_le_pow (j ^ 3) hj3_ge8
  have hp1 : 2 ^ L1 ≤ 2 ^ (4 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos hL1_le
  have hp2 : 2 ^ (2 * L1) ≤ 2 ^ (8 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hc1 : 4 * L1 + 12 ≤ 2 ^ (j ^ 3) := by omega
  have hmul1 : 2 ^ L1 * (4 * L1 + 12) ≤ 2 ^ (4 * j ^ 3) * 2 ^ (j ^ 3) := Nat.mul_le_mul hp1 hc1
  have hmul2 : 2 ^ (2 * L1) * (4 * L1 + 12) ≤ 2 ^ (8 * j ^ 3) * 2 ^ (j ^ 3) :=
    Nat.mul_le_mul hp2 hc1
  rw [← Nat.pow_add] at hmul1 hmul2
  have h5 : 4 * j ^ 3 + j ^ 3 = 5 * j ^ 3 := by omega
  have h9 : 8 * j ^ 3 + j ^ 3 = 9 * j ^ 3 := by omega
  rw [h5] at hmul1; rw [h9] at hmul2
  have h14344 : 14344 ≤ 2 ^ (5 * j ^ 3) :=
    Nat.le_trans (by decide : 14344 ≤ 2 ^ 14) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have ha1 : 2 ^ L1 * (4 * L1 + 12) + 14344 ≤ 2 ^ (6 * j ^ 3) := by
    have hd := two_pow_add_self (5 * j ^ 3)
    have hle : 2 ^ (5 * j ^ 3 + 1) ≤ 2 ^ (6 * j ^ 3) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have hj2_le : j ^ 2 ≤ 2 ^ (2 * j ^ 3) := by
    have h : j ^ 2 ≤ j ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.le_trans h hpow8
  have hmul_a : j ^ 2 * (2 ^ L1 * (4 * L1 + 12) + 14344) ≤ 2 ^ (2 * j ^ 3) * 2 ^ (6 * j ^ 3) :=
    Nat.mul_le_mul hj2_le ha1
  rw [← Nat.pow_add] at hmul_a
  have h8 : 2 * j ^ 3 + 6 * j ^ 3 = 8 * j ^ 3 := by omega
  rw [h8] at hmul_a
  have h8_le : 8 ≤ 2 ^ (9 * j ^ 3) :=
    Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hb1 : 2 ^ (2 * L1) * (4 * L1 + 12) + 8 ≤ 2 ^ (10 * j ^ 3) :=
    Nat.le_trans (Nat.add_le_add hmul2 h8_le)
      (Nat.le_trans (Nat.le_of_eq (two_pow_add_self (9 * j ^ 3)))
        (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  have h8_10 : 2 ^ (8 * j ^ 3) ≤ 2 ^ (10 * j ^ 3) :=
    Nat.pow_le_pow_right Nat.two_pos (by omega)
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hmul_a h8_10) hb1)
    (Nat.le_trans (Nat.le_of_eq (two_pow_add_self (10 * j ^ 3)))
      (Nat.pow_le_pow_right Nat.two_pos (by omega)))

private theorem grid_steps_bound (j : Nat) (hj : 2 ≤ j) (numE : Nat)
    (hnumE : numE ≤ 4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * (j ^ 2 - 1))))) :
    let L1 := 8 * j ^ 2
    let L2 := j ^ 3
    let L3 := j ^ 3
    (j ^ 3 * l2Cost j + 4 * j ^ 3 + 2) +
      numE * (2 * 2 * treeSubstCost L1 L2 L3 + 8) +
      (L3 * (L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 5) +
        2 ^ L3 * (2 * L3 + 6) + 4) + 1 ≤ 2 ^ (18 * j ^ 3) := by
  intro L1 L2 L3
  have hj3_ge8 : 8 ≤ j ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hj 3)
  have hL1_le : L1 ≤ 4 * j ^ 3 := by
    have : j ^ 3 = j * j ^ 2 := by ring
    dsimp only [L1]; nlinarith
  have hpow8 : j ^ 8 ≤ 2 ^ (2 * j ^ 3) := j_pow_eight_le_pow_two_j3 j hj
  have h16 := sixteen_mul_add_twelve_le_pow (j ^ 3) hj3_ge8
  have hj3_pow : j ^ 3 ≤ 2 ^ (j ^ 3) := Nat.lt_two_pow_self.le
  have h_l1c : l1Cost j ≤ 2 ^ (11 * j ^ 3) := grid_l1Cost_bound j hj
  have h_l2c : l2Cost j ≤ 2 ^ (13 * j ^ 3) := by
    have hmul : j ^ 3 * l1Cost j ≤ 2 ^ (j ^ 3) * 2 ^ (11 * j ^ 3) := Nat.mul_le_mul hj3_pow h_l1c
    rw [← Nat.pow_add] at hmul
    have h12 : j ^ 3 + 11 * j ^ 3 = 12 * j ^ 3 := by omega
    rw [h12] at hmul
    have hrem : 4 * j ^ 3 + 2 + (2 ^ (2 * j ^ 3) * (4 * j ^ 3 + 12) + 8) ≤ 2 ^ (12 * j ^ 3) := by
      have hm : 2 ^ (2 * j ^ 3) * (4 * j ^ 3 + 12) ≤ 2 ^ (2 * j ^ 3) * 2 ^ (j ^ 3) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [← Nat.pow_add] at hm
      have h3 : 2 * j ^ 3 + j ^ 3 = 3 * j ^ 3 := by omega
      rw [h3] at hm
      have h3_12 : 2 ^ (3 * j ^ 3) ≤ 2 ^ (11 * j ^ 3) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega)
      have hf : 4 * j ^ 3 + 10 ≤ 2 ^ (11 * j ^ 3) :=
        Nat.le_trans (by omega : 4 * j ^ 3 + 10 ≤ 16 * j ^ 3 + 12)
          (Nat.le_trans h16 (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      have hd := two_pow_add_self (11 * j ^ 3)
      have hle : 2 ^ (11 * j ^ 3 + 1) ≤ 2 ^ (12 * j ^ 3) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega)
      omega
    have hd := two_pow_add_self (12 * j ^ 3)
    have hle : 2 ^ (12 * j ^ 3 + 1) ≤ 2 ^ (13 * j ^ 3) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    dsimp only [l2Cost]; omega
  have h_grid : j ^ 3 * l2Cost j + 4 * j ^ 3 + 2 ≤ 2 ^ (15 * j ^ 3) := by
    have hmul : j ^ 3 * l2Cost j ≤ 2 ^ (j ^ 3) * 2 ^ (13 * j ^ 3) := Nat.mul_le_mul hj3_pow h_l2c
    rw [← Nat.pow_add] at hmul
    have h14 : j ^ 3 + 13 * j ^ 3 = 14 * j ^ 3 := by omega
    rw [h14] at hmul
    have hrem : 4 * j ^ 3 + 2 ≤ 2 ^ (14 * j ^ 3) :=
      Nat.le_trans (by omega : 4 * j ^ 3 + 2 ≤ 16 * j ^ 3 + 12)
        (Nat.le_trans h16 (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    have hd := two_pow_add_self (14 * j ^ 3)
    have hle : 2 ^ (14 * j ^ 3 + 1) ≤ 2 ^ (15 * j ^ 3) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have h_numE : numE ≤ 2 ^ (3 * j ^ 3) := by
    have hle : numE ≤ 4 * j ^ 8 := by
      have h1 : 4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * (j ^ 2 - 1)))) ≤
          4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * j ^ 2))) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))))
      have h2 : 4 * (j ^ 2 * (j ^ 2 * (j ^ 2 * j ^ 2))) = 4 * j ^ 8 := by ring
      omega
    have h4 : 4 * j ^ 8 ≤ 4 * 2 ^ (2 * j ^ 3) := Nat.mul_le_mul_left 4 hpow8
    have heq : 4 * 2 ^ (2 * j ^ 3) = 2 ^ (2 * j ^ 3 + 2) := by
      have : 4 = 2 ^ 2 := by decide
      rw [this, ← Nat.pow_add]; congr 1; omega
    have h3 : 2 ^ (2 * j ^ 3 + 2) ≤ 2 ^ (3 * j ^ 3) :=
      Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have h_cost : 4 * treeSubstCost L1 L2 L3 + 8 ≤ 2 ^ (11 * j ^ 3) := by
    have ht1 : 2 ^ (2 * L1) * (4 * L1 + 12) ≤ 2 ^ (9 * j ^ 3) := by
      have hmul := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 * L1 ≤ 8 * j ^ 3))
        (by omega : 4 * L1 + 12 ≤ 16 * j ^ 3 + 12)
      have hm := Nat.mul_le_mul_left (2 ^ (8 * j ^ 3)) h16
      rw [← Nat.pow_add] at hm
      have heq : 8 * j ^ 3 + j ^ 3 = 9 * j ^ 3 := by omega
      rw [heq] at hm; exact Nat.le_trans hmul hm
    have ht2 : 2 ^ (2 * L2) * (4 * L2 + 12) ≤ 2 ^ (9 * j ^ 3) := by
      have hmul := Nat.mul_le_mul
        (Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L2]; omega : 2 * L2 ≤ 8 * j ^ 3))
        (by dsimp only [L2]; omega : 4 * L2 + 12 ≤ 16 * j ^ 3 + 12)
      have hm := Nat.mul_le_mul_left (2 ^ (8 * j ^ 3)) h16
      rw [← Nat.pow_add] at hm
      have heq : 8 * j ^ 3 + j ^ 3 = 9 * j ^ 3 := by omega
      rw [heq] at hm; exact Nat.le_trans hmul hm
    have ht3 : 2 ^ L1 * (32 * L1 + 100) ≤ 2 ^ (9 * j ^ 3) := by
      have hc : 32 * L1 + 100 ≤ 16 * (16 * j ^ 3 + 12) := by omega
      have hc2 : 16 * (16 * j ^ 3 + 12) ≤ 2 ^ 4 * 2 ^ (j ^ 3) := Nat.mul_le_mul_left 16 h16
      rw [← Nat.pow_add] at hc2
      have hp : 2 ^ L1 ≤ 2 ^ (4 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos hL1_le
      have hmul := Nat.mul_le_mul hp (Nat.le_trans hc hc2)
      rw [← Nat.pow_add] at hmul
      exact Nat.le_trans hmul (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have ht4 : 2 ^ L2 * (32 * L2 + 100) ≤ 2 ^ (9 * j ^ 3) := by
      have hc : 32 * L2 + 100 ≤ 16 * (16 * j ^ 3 + 12) := by dsimp only [L2]; omega
      have hc2 : 16 * (16 * j ^ 3 + 12) ≤ 2 ^ 4 * 2 ^ (j ^ 3) := Nat.mul_le_mul_left 16 h16
      rw [← Nat.pow_add] at hc2
      have hp : 2 ^ L2 ≤ 2 ^ (4 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L2]; omega)
      have hmul := Nat.mul_le_mul hp (Nat.le_trans hc hc2)
      rw [← Nat.pow_add] at hmul
      exact Nat.le_trans hmul (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have ht5 : 2 ^ L3 * (6 * L3 + 8) ≤ 2 ^ (9 * j ^ 3) := by
      have hp : 2 ^ L3 ≤ 2 ^ (8 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L3]; omega)
      have hc : 6 * L3 + 8 ≤ 2 ^ (j ^ 3) := by dsimp only [L3]; omega
      have hmul := Nat.mul_le_mul hp hc
      rw [← Nat.pow_add] at hmul
      have heq : 8 * j ^ 3 + j ^ 3 = 9 * j ^ 3 := by omega
      rw [heq] at hmul; exact hmul
    have h64 : 64 ≤ 2 ^ (9 * j ^ 3) :=
      Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hsum : treeSubstCost L1 L2 L3 ≤ 8 * 2 ^ (9 * j ^ 3) := by
      dsimp only [treeSubstCost]; omega
    have h4 : 4 * treeSubstCost L1 L2 L3 + 8 ≤ 32 * 2 ^ (9 * j ^ 3) + 8 := by omega
    have h8_9 : 8 ≤ 2 ^ (9 * j ^ 3) :=
      Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have h64_9 : 32 * 2 ^ (9 * j ^ 3) + 8 ≤ 2 ^ 6 * 2 ^ (9 * j ^ 3) := by omega
    rw [← Nat.pow_add] at h64_9
    exact Nat.le_trans h4 (Nat.le_trans h64_9 (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  have h_elim : numE * (2 * 2 * treeSubstCost L1 L2 L3 + 8) ≤ 2 ^ (14 * j ^ 3) := by
    have hmul := Nat.mul_le_mul h_numE (by omega : 2 * 2 * treeSubstCost L1 L2 L3 + 8 ≤ 2 ^ (11 * j ^ 3))
    rw [← Nat.pow_add] at hmul
    have heq : 3 * j ^ 3 + 11 * j ^ 3 = 14 * j ^ 3 := by omega
    rw [heq] at hmul; exact hmul
  have h_ref : L3 * (L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 5) +
      2 ^ L3 * (2 * L3 + 6) + 4 ≤ 2 ^ (14 * j ^ 3) := by
    have hp1 : 2 ^ L1 * (2 * L1 + 6) + L1 + 5 ≤ 2 ^ (6 * j ^ 3) := by
      have h1 : 2 ^ L1 * (2 * L1 + 6) ≤ 2 ^ (4 * j ^ 3) * (16 * j ^ 3 + 12) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hL1_le) (by omega)
      have hm := Nat.mul_le_mul_left (2 ^ (4 * j ^ 3)) h16
      rw [← Nat.pow_add] at hm
      have heq : 4 * j ^ 3 + j ^ 3 = 5 * j ^ 3 := by omega
      rw [heq] at hm
      have hrem : L1 + 5 ≤ 2 ^ (5 * j ^ 3) :=
        Nat.le_trans (by omega : L1 + 5 ≤ 16 * j ^ 3 + 12)
          (Nat.le_trans h16 (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      have hd := two_pow_add_self (5 * j ^ 3)
      have hle : 2 ^ (5 * j ^ 3 + 1) ≤ 2 ^ (6 * j ^ 3) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega)
      omega
    have hp2 : 2 ^ L2 * (2 * L2 + 6) + 5 ≤ 2 ^ (6 * j ^ 3) := by
      have h2 : 2 ^ L2 * (2 * L2 + 6) ≤ 2 ^ L2 * 2 ^ (j ^ 3) :=
        Nat.mul_le_mul_left _ (by dsimp only [L2]; omega)
      rw [← Nat.pow_add] at h2
      have h2_le : 2 ^ (L2 + j ^ 3) ≤ 2 ^ (5 * j ^ 3) :=
        Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L2]; omega)
      have h5_le : 5 ≤ 2 ^ (5 * j ^ 3) :=
        Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have hd := two_pow_add_self (5 * j ^ 3)
      have hle : 2 ^ (5 * j ^ 3 + 1) ≤ 2 ^ (6 * j ^ 3) :=
        Nat.pow_le_pow_right Nat.two_pos (by omega)
      omega
    have hm2 : L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) ≤ 2 ^ (7 * j ^ 3) := by
      have h1 : L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) ≤ 2 ^ (j ^ 3) * 2 ^ (6 * j ^ 3) :=
        Nat.mul_le_mul hj3_pow hp1
      rw [← Nat.pow_add] at h1
      have heq : j ^ 3 + 6 * j ^ 3 = 7 * j ^ 3 := by omega
      rw [heq] at h1; exact h1
    have hm3 : L3 * (L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 5) ≤
        2 ^ (9 * j ^ 3) := by
      have h6_7 : 2 ^ (6 * j ^ 3) ≤ 2 ^ (7 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
      have hd := two_pow_add_self (7 * j ^ 3)
      have h7_8 : 2 ^ (7 * j ^ 3 + 1) ≤ 2 ^ (8 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
      have h1 : L3 * (L2 * (2 ^ L1 * (2 * L1 + 6) + L1 + 5) + 2 ^ L2 * (2 * L2 + 6) + 5) ≤
          2 ^ (j ^ 3) * 2 ^ (8 * j ^ 3) :=
        Nat.mul_le_mul hj3_pow (by omega)
      rw [← Nat.pow_add] at h1
      have heq : j ^ 3 + 8 * j ^ 3 = 9 * j ^ 3 := by omega
      rw [heq] at h1; exact h1
    have hp3 : 2 ^ L3 * (2 * L3 + 6) + 4 ≤ 2 ^ (9 * j ^ 3) := by
      have h2 : 2 ^ L3 * (2 * L3 + 6) ≤ 2 ^ L3 * 2 ^ (j ^ 3) :=
        Nat.mul_le_mul_left _ (by dsimp only [L3]; omega)
      rw [← Nat.pow_add] at h2
      have h2_le : 2 ^ (L3 + j ^ 3) ≤ 2 ^ (8 * j ^ 3) :=
        Nat.pow_le_pow_right Nat.two_pos (by dsimp only [L3]; omega)
      have h4_le : 4 ≤ 2 ^ (8 * j ^ 3) :=
        Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos (by omega))
      have hd := two_pow_add_self (8 * j ^ 3)
      have hle : 2 ^ (8 * j ^ 3 + 1) ≤ 2 ^ (9 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
      omega
    have hd := two_pow_add_self (9 * j ^ 3)
    have hle : 2 ^ (9 * j ^ 3 + 1) ≤ 2 ^ (14 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    omega
  have h14_15 : 2 ^ (14 * j ^ 3) ≤ 2 ^ (15 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h1_15 : 1 ≤ 2 ^ (15 * j ^ 3) := Nat.one_le_pow _ _ (by omega)
  have hsum4 : 2 ^ (15 * j ^ 3) + 2 ^ (14 * j ^ 3) + 2 ^ (14 * j ^ 3) + 1 ≤ 4 * 2 ^ (15 * j ^ 3) := by
    omega
  have h4eq : 4 * 2 ^ (15 * j ^ 3) = 2 ^ (15 * j ^ 3 + 2) := by
    have : 4 = 2 ^ 2 := by decide
    rw [this, ← Nat.pow_add]; congr 1; omega
  have hfin : 2 ^ (15 * j ^ 3 + 2) ≤ 2 ^ (18 * j ^ 3) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  omega

/-- **Depth-`6` Subexponential `2^{40 · m^{3/2}}` `AC⁰`-Frege Refutation of `gridTseitin`
(`[propext, Quot.sound]`):**
Constructs an explicit depth-`6`, XOR-free sequent `AC⁰`-Frege refutation (`ac0PKFregeSystem 6`)
of `gridTseitinCNF (j ^ 2) (sq_ge_two hj)` of symbol size `≤ 2 ^ (40 * j ^ 3)` (`m = j ^ 2`,
strictly beating the `2 ^ (m ^ 2 / 4096) = 2 ^ (j ^ 4 / 4096)` DAG Resolution lower bound). -/
def gridTseitin_ac0PKFrege_depth6_subexp (j : Nat) (hj : 2 ≤ j) :
    { π : AC0FregeRefutation (gridTseitinCNF (j ^ 2) (sq_ge_two hj)) 6 //
      π.symbolSize ≤ 2 ^ (40 * j ^ 3) } := by
  let hm := sq_ge_two hj
  let G := grid4Graph (j ^ 2) hm
  let cnf := gridTseitinCNF (j ^ 2) hm
  let L1 := 8 * j ^ 2
  let L2 := j ^ 3
  let L3 := j ^ 3
  let maxSz := 2 ^ (14 * j ^ 3)
  have hj3_ge8 : 8 ≤ j ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hj 3)
  have hS_max := grid_maxSz_bound j hj
  let b0 : AC0FregeBuilder cnf 6 maxSz := AC0FregeBuilder.empty cnf 6 maxSz
  have oGrid := pushB3Grid j hj (by omega) hS_max b0
  let es := List.finRange G.numE
  have hall_occ : ∀ e ∈ es, occL3 e (b3Grid j hj) % 2 = 0 ∧ occL3 e (b3Grid j hj) ≤ 2 := fun e _ => by
    rw [occL3_b3Grid j hj e]; exact ⟨rfl, Nat.le_refl 2⟩
  have oElim := pushElimEdgesList (by omega) es (b3Grid j hj) true (List.nodup_finRange G.numE)
    hall_occ (b3Grid_len j hj) (b2Block_len j hj) (l1Block_len j hj) (b3Grid_atom j hj)
    hS_max oGrid.builder oGrid.idx oGrid.valid_get
  let b3Final := elimListL3 es (b3Grid j hj)
  have hfinal_occ0 : ∀ e : Fin G.numE, occL3 e b3Final = 0 := fun e =>
    occL3_elimListL3_mem es (b3Grid j hj) e (List.mem_finRange e)
  have hfinal_cf : ∀ b2 ∈ b3Final, ∀ l1 ∈ b2, ∀ f ∈ l1, f = .const false := by
    have h0 : ∀ (e : Fin G.numE), occL3 e b3Final = 0 := hfinal_occ0
    have h_is_atom : ∀ b2 ∈ b3Final, ∀ l1 ∈ b2, ∀ f ∈ l1,
        (∃ v : Fin G.numE, f = .var v) ∨ f = .const false := by
      suffices hgen : ∀ (es' : List (Fin G.numE)) (t : List (List (List (AC02Formula G.numE)))),
          (∀ b2 ∈ t, ∀ l1 ∈ b2, ∀ f ∈ l1, (∃ v : Fin G.numE, f = .var v) ∨ f = .const false) →
          ∀ b2 ∈ elimListL3 es' t, ∀ l1 ∈ b2, ∀ f ∈ l1,
            (∃ v : Fin G.numE, f = .var v) ∨ f = .const false by
        apply hgen es (b3Grid j hj)
        intro b2 hb2 l1 hl1 f hf
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb2
        obtain ⟨b', _, rfl⟩ := List.mem_map.mp hl1
        dsimp only [l1Block] at hf
        obtain ⟨v, _, hf'⟩ := List.mem_flatMap.mp hf
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hf'
        exact Or.inl ⟨e, rfl⟩
      intro es'
      induction es' with
      | nil => intro t ht; exact ht
      | cons e₀ rest ih =>
        intro t ht
        apply ih
        intro b2 hb2 l1 hl1 f hf
        obtain ⟨b0', hb0', rfl⟩ := List.mem_map.mp hb2
        obtain ⟨l0', hl0', rfl⟩ := List.mem_map.mp hl1
        obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
        rcases ht b0' hb0' l0' hl0' f0 hf0 with ⟨v, rfl⟩ | rfl
        · dsimp only [elimAtom]
          split_ifs
          · exact Or.inr rfl
          · exact Or.inl ⟨v, rfl⟩
        · exact Or.inr rfl
    have hmem_occ : ∀ (e : Fin G.numE), ∀ b2 ∈ b3Final, ∀ l1 ∈ b2,
        .var e ∈ l1 → 0 < occL3 e b3Final := by
      intro e b2 hb2 l1 hl1 hmem
      have h1 : ∀ xs : List (AC02Formula G.numE), .var e ∈ xs → 0 < occL1 e xs := by
        intro xs hx
        induction xs with
        | nil => cases hx
        | cons x rest ih =>
          simp only [occL1, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hx with rfl | hm
          · simp [occAtom]
          · have := ih hm; unfold occL1 at this; omega
      have h2 : ∀ bs : List (List (AC02Formula G.numE)), l1 ∈ bs → 0 < occL2 e bs := by
        intro bs hbs
        induction bs with
        | nil => cases hbs
        | cons x rest ih =>
          simp only [occL2, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hbs with rfl | hm
          · exact Nat.lt_of_lt_of_le (h1 l1 hmem) (Nat.le_add_right _ _)
          · have := ih hm; unfold occL2 at this; omega
      have h3 : ∀ ts : List (List (List (AC02Formula G.numE))), b2 ∈ ts → 0 < occL3 e ts := by
        intro ts hts
        induction ts with
        | nil => cases hts
        | cons x rest ih =>
          simp only [occL3, List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hts with rfl | hm
          · exact Nat.lt_of_lt_of_le (h2 b2 hl1) (Nat.le_add_right _ _)
          · have := ih hm; unfold occL3 at this; omega
      exact h3 b3Final hb2
    intro b2 hb2 l1 hl1 f hf
    rcases h_is_atom b2 hb2 l1 hl1 f hf with ⟨v, rfl⟩ | rfl
    · exact False.elim (Nat.ne_of_gt (hmem_occ v b2 hb2 l1 hl1 hf) (h0 v))
    · rfl
  have hfin_len3 : b3Final.length ≤ L3 := by
    have : ∀ (es' : List (Fin G.numE)) (t : List (List (List (AC02Formula G.numE)))),
        (elimListL3 es' t).length = t.length := fun es' => by
      induction es' with
      | nil => intro t; rfl
      | cons e₀ rest ih => intro t; dsimp only [elimListL3]; rw [ih]; simp [elimL3]
    rw [this]; exact b3Grid_len j hj
  have hfin_len2 : ∀ b2 ∈ b3Final, b2.length ≤ L2 := by
    have : ∀ (es' : List (Fin G.numE)) (t : List (List (List (AC02Formula G.numE)))),
        (∀ b2 ∈ t, b2.length ≤ L2) → ∀ b2 ∈ elimListL3 es' t, b2.length ≤ L2 := fun es' => by
      induction es' with
      | nil => intro t ht; exact ht
      | cons e₀ rest ih =>
        intro t ht; apply ih
        intro b2 hb2; obtain ⟨b0', hb0', rfl⟩ := List.mem_map.mp hb2
        simp [elimL2, ht b0' hb0']
    exact this es (b3Grid j hj) (b2Block_len j hj)
  have hfin_len1 : ∀ b2 ∈ b3Final, ∀ l1 ∈ b2, l1.length ≤ L1 := by
    have : ∀ (es' : List (Fin G.numE)) (t : List (List (List (AC02Formula G.numE)))),
        (∀ b2 ∈ t, ∀ l1 ∈ b2, l1.length ≤ L1) →
        ∀ b2 ∈ elimListL3 es' t, ∀ l1 ∈ b2, l1.length ≤ L1 := fun es' => by
      induction es' with
      | nil => intro t ht; exact ht
      | cons e₀ rest ih =>
        intro t ht; apply ih
        intro b2 hb2 l1 hl1
        obtain ⟨b0', hb0', rfl⟩ := List.mem_map.mp hb2
        obtain ⟨l0', hl0', rfl⟩ := List.mem_map.mp hl1
        simp [elimL1, ht b0' hb0' l0' hl0']
    exact this es (b3Grid j hj) (l1Block_len j hj)
  have oRef := pushRefuteAllFalseL3 (by omega) b3Final hfin_len3 hfin_len2 hfin_len1 hfinal_cf
    hS_max oElim.builder oElim.idx oElim.valid_get
  have hvFin : (AC0FregeStep.struct oRef.idx ([] : List (AC02Formula G.numE)) []).isValid
      cnf (ac0FregeRun [] oRef.builder.steps) = true := by
    have hv := oRef.valid_get
    dsimp only [AC0FregeStep.isValid, ac0FregeGet] at hv ⊢
    rw [hv]
    rfl
  have hmax_pos : 1 ≤ maxSz := Nat.one_le_pow _ _ (by omega)
  obtain ⟨⟨bFin, iFin⟩, hFin_steps, hFin_idx, hFin_get⟩ := oRef.builder.push
    (.struct oRef.idx [] []) hvFin (Nat.zero_le 6) (by
      show AC02Formula.size.sumSize ([] : List (AC02Formula G.numE)) +
        AC02Formula.size.sumSize ([] : List (AC02Formula G.numE)) + 1 ≤ maxSz
      dsimp only [AC02Formula.size.sumSize]
      omega)
  let h_all := (oGrid.seqStep oElim).seqStep oRef
  have hne : bFin.steps ≠ [] := by
    rw [hFin_steps]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : ac0FregeGet (ac0FregeRun [] bFin.steps) (bFin.steps.length - 1) = some ⟨[], []⟩ := by
    have hlen : bFin.steps.length = oRef.builder.steps.length + 1 := by
      rw [hFin_steps, List.length_append, List.length_singleton]
    rw [hlen, Nat.add_sub_cancel, ← hFin_idx]
    exact hFin_get
  refine ⟨bFin.toDerivation hne hlast, ?_⟩
  have hsym := bFin.toDerivation_symbolSize_le hne hlast
  have htot : bFin.steps.length = h_all.extra.length + 1 := by
    rw [hFin_steps, List.length_append, List.length_singleton]
    have hs : h_all.builder.steps = b0.steps ++ h_all.extra := h_all.steps_eq
    change oRef.builder.steps = [] ++ h_all.extra at hs
    rw [hs, List.nil_append]
  have ha := h_all.extra_le
  dsimp only [L1, L2, L3] at ha
  have hbd_steps : bFin.steps.length ≤ 2 ^ (18 * j ^ 3) := by
    have hgb := grid_steps_bound j hj es.length (by
      rw [List.length_finRange]; dsimp only [G, grid4Graph, grid4NumE]; exact Nat.le_refl _)
    dsimp only at hgb
    omega
  have hprod : bFin.steps.length * maxSz ≤ 2 ^ (18 * j ^ 3) * 2 ^ (14 * j ^ 3) :=
    Nat.mul_le_mul_right maxSz hbd_steps
  dsimp only [maxSz] at hprod
  rw [← Nat.pow_add] at hprod
  have h32 : 18 * j ^ 3 + 14 * j ^ 3 = 32 * j ^ 3 := by omega
  rw [h32] at hprod
  have h1 : 1 ≤ 2 ^ (32 * j ^ 3) := Nat.one_le_pow _ _ (by omega)
  have hd := two_pow_add_self (32 * j ^ 3)
  have hfin : 2 ^ (32 * j ^ 3 + 1) ≤ 2 ^ (40 * j ^ 3) :=
    Nat.pow_le_pow_right Nat.two_pos (by omega)
  omega

end PNP.ModularFregeGridAssembly

