/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ModularFregeXorFlatCore

/-!
# Depth-`6` Subexponential `AC⁰`-Frege Refutations of `gridTseitin`

Formalizes the 3-level XOR-free `xorFlat` parity refutation and explicit depth-`6`,
subexponential (`2^{O(m^{3/2})}`) pure `AC⁰`-Frege (`AC0FregeDerivation`) refutation of
`gridTseitinCNF (j ^ 2) _` (`gridTseitin_ac0PKFrege_depth6_subexp`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ModularFregeGridRefutation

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

/-! ### `xorFlat` Negation Duality & Signed-Flip Lifting Combinators -/

private structure XorConflict {n : Nat} (fs t s : List (AC02Formula n)) where
  atom : AC02Formula n
  atom_mem : atom ∈ fs
  dual_mem : (atom ∈ t ∧ .neg atom ∈ s) ∨ (.neg atom ∈ t ∧ atom ∈ s)

private def findXorConflict {n : Nat} :
    ∀ (fs : List (AC02Formula n)) (b1 b2 : Bool) (t s : List (AC02Formula n)),
      b1 = !b2 → t ∈ xorTerms fs b1 → s ∈ xorTerms fs b2 → XorConflict fs t s
  | [], b1, b2, _, _, hne, ht, hs => False.elim (by
      cases b1 <;> cases b2 <;> simp [xorTerms] at hne ht hs)
  | _ :: _, _, _, [], _, _, ht, _ => False.elim (by
      simp only [xorTerms, List.mem_append, List.mem_map] at ht
      rcases ht with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq)
  | _ :: _, _, _, _ :: _, [], _, _, hs => False.elim (by
      simp only [xorTerms, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;> cases heq)
  | f :: fs, b1, b2, x :: t', y :: s', hne, ht, hs =>
      if hx : x = f then
        have ht' : t' ∈ xorTerms fs (!b1) := by
          simp only [xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
          · cases heq
            exact hu
          · cases heq
            exact False.elim (formula_ne_neg f hx.symm)
        if hy : y = f then
          have hs' : s' ∈ xorTerms fs (!b2) := by
            simp only [xorTerms, List.mem_append, List.mem_map] at hs
            rcases hs with ⟨u, hu, heq⟩ | ⟨_, _, heq⟩
            · cases heq
              exact hu
            · cases heq
              exact False.elim (formula_ne_neg f hy.symm)
          let r := findXorConflict fs (!b1) (!b2) t' s' (by rw [hne, Bool.not_not]) ht' hs'
          { atom := r.atom
            atom_mem := List.mem_cons_of_mem _ r.atom_mem
            dual_mem := by
              rcases r.dual_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
              · exact Or.inr ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩ }
        else
          have hy_neg : y = .neg f := by
            simp only [xorTerms, List.mem_append, List.mem_map] at hs
            rcases hs with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
            · cases heq
              exact False.elim (hy rfl)
            · cases heq
              rfl
          { atom := f
            atom_mem := List.mem_cons_self
            dual_mem := Or.inl ⟨by rw [hx]; exact List.mem_cons_self, by rw [hy_neg]; exact List.mem_cons_self⟩ }
      else
        have hx_neg : x = .neg f := by
          simp only [xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
          · cases heq
            exact False.elim (hx rfl)
          · cases heq
            rfl
        have ht' : t' ∈ xorTerms fs b1 := by
          simp only [xorTerms, List.mem_append, List.mem_map] at ht
          rcases ht with ⟨_, _, heq⟩ | ⟨u, hu, heq⟩
          · cases heq
            exact False.elim (hx rfl)
          · cases heq
            exact hu
        if hy : y = f then
          { atom := f
            atom_mem := List.mem_cons_self
            dual_mem := Or.inr ⟨by rw [hx_neg]; exact List.mem_cons_self, by rw [hy]; exact List.mem_cons_self⟩ }
        else
          have hs' : s' ∈ xorTerms fs b2 := by
            simp only [xorTerms, List.mem_append, List.mem_map] at hs
            rcases hs with ⟨_, _, heq⟩ | ⟨u, hu, heq⟩
            · cases heq
              exact False.elim (hy rfl)
            · cases heq
              exact hu
          let r := findXorConflict fs b1 b2 t' s' hne ht' hs'
          { atom := r.atom
            atom_mem := List.mem_cons_of_mem _ r.atom_mem
            dual_mem := by
              rcases r.dual_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
              · exact Or.inr ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩ }

private theorem xorTerms_elem_hasNoXor {n : Nat} {fs t : List (AC02Formula n)} {b : Bool}
    (ht : t ∈ xorTerms fs b) (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true) :
    ∀ y ∈ t, y.hasNoXor = true := fun y hy => by
  obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy <;> rw [hxf] <;> exact hfs_nx f hf

private theorem xorTerms_elem_depth_le {n d : Nat} {fs t : List (AC02Formula n)} {b : Bool}
    (ht : t ∈ xorTerms fs b) (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d) :
    ∀ y ∈ t, y.depth + 1 ≤ d := fun y hy => by
  obtain ⟨f, hf, hxf | hxf⟩ := xorTerms_mem_elem ht hy
  · rw [hxf]; have := hfs_d f hf; omega
  · rw [hxf]; dsimp only [AC02Formula.depth]; have := hfs_d f hf; omega

private theorem xorTerms_elem_depth_le' {n d : Nat} {fs t : List (AC02Formula n)} {b : Bool}
    (ht : t ∈ xorTerms fs b) (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d) :
    ∀ y ∈ t, y.depth ≤ d := fun y hy =>
  Nat.le_trans (Nat.le_succ _) (xorTerms_elem_depth_le ht hfs_d y hy)

private theorem xorTerms_map_hasNoXor {n : Nat} {fs : List (AC02Formula n)} (b : Bool)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true) :
    ∀ x ∈ (xorTerms fs b).map AC02Formula.andList, x.hasNoXor = true := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  exact hasNoXor_andList_of t (xorTerms_elem_hasNoXor ht hfs_nx)

/-- Derive mutual refutation `xorFlat fs bBool, xorFlat fs (!bBool) ⊢`. -/
def pushXorFlatDualL {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs : List (AC02Formula n)) (bBool : Bool)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hsz : (xorFlat fs bBool).size + (xorFlat fs (!bBool)).size +
      4 * (AC02Formula.size.sumSize fs + fs.length) + 12 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[xorFlat fs bBool, xorFlat fs (!bBool)], []⟩
      (2 ^ (2 * fs.length) * (4 * fs.length + 12) + 2) := by
  have hnb_nx : (xorFlat fs (!bBool)).hasNoXor = true := xorFlat_hasNoXor fs (!bBool) hfs_nx
  have hnb_d : (xorFlat fs (!bBool)).depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fs (!bBool) (D := d - 2) fun f hf => by have := hfs_d f hf; omega)
      (by omega)
  have hElim1 := pushXorFlatElim hd2 fs [xorFlat fs (!bBool)] [] bBool
    (2 ^ fs.length * (2 * fs.length + 5) + 2)
    hfs_nx (fun _ h => by rcases List.mem_singleton.mp h; exact hnb_nx) (fun _ h => by cases h)
    hfs_d (fun _ h => by rcases List.mem_singleton.mp h; exact hnb_d) (fun _ h => by cases h)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
      omega)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    b
    (fun b0 _ t => by
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfs_nx
      have ht_d := xorTerms_elem_depth_le' t.2 hfs_d
      have hs_t := xorTerms_sumSize_le t.2
      have hElim2 := pushXorFlatElim hd2 fs t.1 [] (!bBool) 4
        hfs_nx ht_nx (fun _ h => by cases h) hfs_d ht_d (fun _ h => by cases h)
        (fun s hs => by
          have hs' := xorTerms_sumSize_le hs
          dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
          omega)
        (by dsimp only [AC02Formula.size.sumSize]; omega)
        b0
        (fun b1 _ s => by
          have hs_nx := xorTerms_elem_hasNoXor s.2 hfs_nx
          have hs_d := xorTerms_elem_depth_le' s.2 hfs_d
          have hst_nx : ∀ y ∈ s.1 ++ t.1, y.hasNoXor = true := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact hs_nx y h1
            · exact ht_nx y h2
          have hst_d : ∀ y ∈ s.1 ++ t.1, y.depth ≤ d := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact hs_d y h1
            · exact ht_d y h2
          let cf := findXorConflict fs bBool (!bBool) t.1 s.1 (by cases bBool <;> rfl) t.2 s.2
          have ha_nx := hfs_nx cf.atom cf.atom_mem
          have ha_d : cf.atom.depth + 2 ≤ d := hfs_d cf.atom cf.atom_mem
          have ha_sz : cf.atom.size ≤ AC02Formula.size.sumSize fs := sumSize_mem_le fs cf.atom_mem
          have ha_in : cf.atom ∈ s.1 ++ t.1 := by
            rcases cf.dual_mem with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact List.mem_append_right _ h1
            · exact List.mem_append_left _ h2
          have hna_in : .neg cf.atom ∈ s.1 ++ t.1 := by
            rcases cf.dual_mem with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact List.mem_append_left _ h2
            · exact List.mem_append_right _ h1
          have o1 := pushAx cf.atom ha_nx (by omega) (by omega) b1
          have o2 := pushNegL cf.atom [cf.atom] [] (by omega)
            (fun _ h => by rcases List.mem_singleton.mp h; omega) (fun _ h => by cases h)
            (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
            o1.builder o1.idx o1.valid_get
          have o3 := pushStruct [.neg cf.atom, cf.atom] [] (s.1 ++ t.1) []
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hna_in
              · rcases List.mem_singleton.mp hz'
                exact ha_in)
            (fun _ h => by cases h) hst_nx (fun _ h => by cases h) hst_d (fun _ h => by cases h)
            (by
              have hs' := xorTerms_sumSize_le s.2
              dsimp only [AC02Formula.size.sumSize]
              rw [sumSize_append]
              omega)
            o2.builder o2.idx o2.valid_get
          exact ((o1.seqStep o2).seqStep o3).weakenBound (by omega))
      have o4 := pushStruct (xorFlat fs (!bBool) :: t.1) [] (t.1 ++ [xorFlat fs (!bBool)]) []
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_left _ hz')
        (fun _ h => by cases h)
        (fun y hy => by
          rcases List.mem_append.mp hy with h1 | h2
          · exact ht_nx y h1
          · rcases List.mem_singleton.mp h2
            exact hnb_nx)
        (fun _ h => by cases h)
        (fun y hy => by
          rcases List.mem_append.mp hy with h1 | h2
          · exact ht_d y h1
          · rcases List.mem_singleton.mp h2
            exact hnb_d)
        (fun _ h => by cases h)
        (by dsimp only [AC02Formula.size.sumSize]; rw [sumSize_append]; dsimp only [AC02Formula.size.sumSize]; omega)
        hElim2.builder hElim2.idx hElim2.valid_get
      refine (hElim2.seqStep o4).weakenBound ?_
      have hl := xorTerms_len_le fs (!bBool)
      have hm := Nat.mul_le_mul hl (by omega : 4 + 2 * fs.length + 1 ≤ 2 * fs.length + 5)
      omega)
  refine hElim1.weakenBound ?_
  have hl := xorTerms_len_le fs bBool
  have hbound : 2 ^ fs.length * (2 * fs.length + 5) + 2 + 2 * fs.length + 1 ≤
      2 ^ fs.length * (4 * fs.length + 12) := by
    have hp : 1 ≤ 2 ^ fs.length := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hm := Nat.mul_le_mul hl hbound
  have heq : 2 ^ fs.length * (2 ^ fs.length * (4 * fs.length + 12)) =
      2 ^ (2 * fs.length) * (4 * fs.length + 12) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.two_mul]
  omega

private def pushXorFlatPrependLit {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (sign : Bool) (f : AC02Formula n) (fs : List (AC02Formula n)) (bBool : Bool)
    (hf_nx : f.hasNoXor = true) (hfs_nx : ∀ x ∈ fs, x.hasNoXor = true)
    (hf_d : f.depth + 2 ≤ d) (hfs_d : ∀ x ∈ fs, x.depth + 2 ≤ d)
    (hsz : (xorFlat (f :: fs) bBool).size + (xorFlat fs (if sign then !bBool else bBool)).size +
      3 * (AC02Formula.size.sumSize (f :: fs) + fs.length + 2) + 8 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) :
    BOut b ⟨[xorFlat fs (if sign then !bBool else bBool), if sign then f else .neg f],
      [xorFlat (f :: fs) bBool]⟩ (2 ^ fs.length * (4 * fs.length + 12) + 2) := by
  let litF := if sign then f else .neg f
  let bSub := if sign then !bBool else bBool
  let goalF := xorFlat (f :: fs) bBool
  have hlit_nx : litF.hasNoXor = true := by dsimp only [litF]; cases sign <;> exact hf_nx
  have hlit_d : litF.depth + 1 ≤ d := by
    dsimp only [litF]
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true, AC02Formula.depth] <;> omega
  have hlit_sz : litF.size ≤ f.size + 1 := by
    dsimp only [litF]
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true, AC02Formula.size] <;> omega
  have hfs_nx' : ∀ x ∈ f :: fs, x.hasNoXor = true := List.forall_mem_cons.mpr ⟨hf_nx, hfs_nx⟩
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor (f :: fs) bBool hfs_nx'
  have hgoal_d : goalF.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le (f :: fs) bBool (D := d - 2) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hfs_d x hx'; omega) (by omega)
  have hxs_nx := xorTerms_map_hasNoXor (fs := f :: fs) bBool hfs_nx'
  have hElim := pushXorFlatElim hd2 fs [litF] [goalF] bSub (2 * fs.length + 5)
    hfs_nx (fun _ h => by rcases List.mem_singleton.mp h; exact hlit_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_nx)
    hfs_d (fun _ h => by rcases List.mem_singleton.mp h; omega)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      dsimp only [goalF]
      simp only [AC02Formula.size, AC02Formula.size.sumSize] at hsz hs hlit_sz ⊢
      omega)
    (by dsimp only [goalF, bSub, AC02Formula.size.sumSize] at hsz ⊢; omega)
    b
    (fun b0 _ t => by
      have ht'_mem : litF :: t.1 ∈ xorTerms (f :: fs) bBool := by
        dsimp only [litF, bSub] at *
        cases sign
        · simp only [Bool.false_eq_true, ite_false, xorTerms, List.mem_append, List.mem_map]
          right
          exact ⟨t.1, t.2, rfl⟩
        · simp only [ite_true, xorTerms, List.mem_append, List.mem_map]
          left
          exact ⟨t.1, t.2, rfl⟩
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfs_nx
      have hΓ_nx' : ∀ y ∈ t.1 ++ [litF], y.hasNoXor = true := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact ht_nx y h1
        · rcases List.mem_singleton.mp h2; exact hlit_nx
      have hΓ_d' : ∀ y ∈ t.1 ++ [litF], y.depth ≤ d := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact xorTerms_elem_depth_le' t.2 hfs_d y h1
        · rcases List.mem_singleton.mp h2; omega
      have hts_d' : ∀ y ∈ litF :: t.1, y.depth + 1 ≤ d := fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hlit_d
        · exact xorTerms_elem_depth_le t.2 hfs_d y hy'
      have hs_t := xorTerms_sumSize_le t.2
      have op1 := pushPackAndListWith (by omega) (litF :: t.1) (t.1 ++ [litF]) [] 2
        hts_d' hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
        (by simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
        b0
        (fun b1 _ x => by
          have hx_in : x.1 ∈ t.1 ++ [litF] := by
            rcases List.mem_cons.mp x.2 with h1 | h2
            · rw [h1]; exact List.mem_append_right _ List.mem_cons_self
            · exact List.mem_append_left _ h2
          exact pushAxStruct x.1 (t.1 ++ [litF]) [] hx_in (hΓ_nx' x.1 hx_in)
            hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
            (by
              have := sumSize_mem_le (t.1 ++ [litF]) hx_in
              simp only [sumSize_append, AC02Formula.size.sumSize] at this hsz ⊢
              omega)
            (by
              have := sumSize_mem_le (t.1 ++ [litF]) hx_in
              simp only [sumSize_append, AC02Formula.size.sumSize] at this hsz ⊢
              omega)
            b1)
      have op2 := pushOrRFind (.andList (litF :: t.1)) ((xorTerms (f :: fs) bBool).map .andList)
        (t.1 ++ [litF]) [] (List.mem_map_of_mem ht'_mem) hxs_nx hgoal_d hΓ_d'
        (fun _ h => by cases h)
        (by
          dsimp only [xorFlat] at hsz
          simp only [goalF, sumSize_append, AC02Formula.size.sumSize] at hsz ⊢
          omega)
        op1.builder op1.idx op1.valid_get
      exact (op1.seqStep op2).weakenBound (by
        rw [List.length_cons, xorTerms_mem_len t.2]
        omega))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fs bSub
  have hm := Nat.mul_le_mul hl (by omega : 2 * fs.length + 5 + 2 * fs.length + 1 ≤ 4 * fs.length + 12)
  omega

private theorem xorFlat_tail_size_le {n : Nat} (f : AC02Formula n)
    (fs : List (AC02Formula n)) (b : Bool) :
    (xorFlat fs (!b)).size ≤ (xorFlat (f :: fs) b).size := by
  have h1 : ∀ (g : AC02Formula n) (xs : List (List (AC02Formula n))),
      AC02Formula.size.sumSize (xs.map AC02Formula.andList) ≤
        AC02Formula.size.sumSize ((xs.map (g :: ·)).map AC02Formula.andList) := by
    intro g xs
    induction xs with
    | nil => simp [AC02Formula.size.sumSize]
    | cons x xs ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size]
        omega
  dsimp only [xorFlat, xorTerms, AC02Formula.size]
  rw [List.map_append, sumSize_append]
  have := h1 f (xorTerms fs (!b))
  omega

private theorem xorFlat_tail_same_size_le {n : Nat} (f : AC02Formula n)
    (fs : List (AC02Formula n)) (b : Bool) :
    (xorFlat fs b).size ≤ (xorFlat (f :: fs) b).size := by
  have h1 : ∀ (g : AC02Formula n) (xs : List (List (AC02Formula n))),
      AC02Formula.size.sumSize (xs.map AC02Formula.andList) ≤
        AC02Formula.size.sumSize ((xs.map (g :: ·)).map AC02Formula.andList) := by
    intro g xs
    induction xs with
    | nil => simp [AC02Formula.size.sumSize]
    | cons x xs ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size]
        omega
  dsimp only [xorFlat, xorTerms, AC02Formula.size]
  rw [List.map_append, sumSize_append]
  have := h1 (.neg f) (xorTerms fs b)
  omega

private theorem xorFlat_tail_sum_size_le {n : Nat} (f : AC02Formula n)
    (fs : List (AC02Formula n)) (b : Bool) :
    (xorFlat fs (!b)).size + (xorFlat fs b).size ≤ (xorFlat (f :: fs) b).size + 1 := by
  have h1 : ∀ (g : AC02Formula n) (xs : List (List (AC02Formula n))),
      AC02Formula.size.sumSize (xs.map AC02Formula.andList) ≤
        AC02Formula.size.sumSize ((xs.map (g :: ·)).map AC02Formula.andList) := by
    intro g xs
    induction xs with
    | nil => simp [AC02Formula.size.sumSize]
    | cons x xs ih =>
        simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size]
        omega
  dsimp only [xorFlat, xorTerms, AC02Formula.size]
  rw [List.map_append, sumSize_append]
  have ha := h1 f (xorTerms fs (!b))
  have hb := h1 (.neg f) (xorTerms fs b)
  omega

private theorem mem_pair {α : Type _} {x a b : α} (h : x ∈ [a, b]) : x = a ∨ x = b := by
  rcases List.mem_cons.mp h with rfl | h1
  · exact Or.inl rfl
  · exact Or.inr (List.mem_singleton.mp h1)

private theorem forall_nil {α : Type _} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => by cases h

private theorem forall_single {α : Type _} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ [a], P x := fun _ h => by
  rcases List.mem_singleton.mp h; exact ha

private theorem forall_pair {α : Type _} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ [a, b], P x := fun _ h => by
  rcases mem_pair h with rfl | rfl <;> assumption

private theorem forall_triple {α : Type _} {P : α → Prop} {a b c : α}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x := fun _ h => by
  rcases List.mem_cons.mp h with rfl | h1
  · exact ha
  · exact forall_pair hb hc _ h1

private theorem forall_cons2 {α : Type _} {P : α → Prop} {a b : α} {xs : List α}
    (ha : P a) (hb : P b) (hxs : ∀ x ∈ xs, P x) : ∀ x ∈ a :: b :: xs, P x := fun x h => by
  rcases List.mem_cons.mp h with rfl | h1
  · exact ha
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact hb
    · exact hxs x h2

private theorem forall_cons3 {α : Type _} {P : α → Prop} {a b c : α} {xs : List α}
    (ha : P a) (hb : P b) (hc : P c) (hxs : ∀ x ∈ xs, P x) :
    ∀ x ∈ a :: b :: c :: xs, P x :=
  List.forall_mem_cons.mpr ⟨ha, forall_cons2 hb hc hxs⟩

private theorem forall_quad {α : Type _} {P : α → Prop} {a b c d : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) : ∀ x ∈ [a, b, c, d], P x :=
  List.forall_mem_cons.mpr ⟨ha, forall_triple hb hc hd⟩

private theorem forall_insert_mid {α : Type _} {P : α → Prop} {pfx sfx : List α} {a : α}
    (hp : ∀ x ∈ pfx, P x) (ha : P a) (hs : ∀ x ∈ sfx, P x) : ∀ x ∈ pfx ++ a :: sfx, P x := fun x h => by
  rcases List.mem_append.mp h with h1 | h2
  · exact hp x h1
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact ha
    · exact hs x h3

private theorem bout_get_mono {n : Nat} {cnf : CNF n} {d maxSz k : Nat}
    {b b₂ : AC0FregeBuilder cnf d maxSz} {S : AC0Sequent n}
    (o : BOut b S k) (ex : List (AC0FregeStep n)) (heq : b₂.steps = o.builder.steps ++ ex) :
    ac0FregeGet (ac0FregeRun [] b₂.steps) o.idx = some S := by
  rw [heq]; exact ac0FregeRun_mono_get o.builder.steps ex o.idx _ o.valid_get

private theorem bout_get_mono0 {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    {b b₂ : AC0FregeBuilder cnf d maxSz} {i0 : Nat} {S : AC0Sequent n}
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some S)
    (ex : List (AC0FregeStep n)) (heq : b₂.steps = b.steps ++ ex) :
    ac0FregeGet (ac0FregeRun [] b₂.steps) i0 = some S := by
  rw [heq]; exact ac0FregeRun_mono_get b.steps ex i0 _ hi0

private theorem sumSize_1_3_le {n : Nat} (a b c d : AC02Formula n) :
    AC02Formula.size.sumSize [a] + AC02Formula.size.sumSize [b, c, d] + 1 ≤
      a.size + b.size + c.size + d.size + 1 := by
  dsimp only [AC02Formula.size.sumSize]; omega

private theorem sumSize_2_2_le {n : Nat} (a b c d : AC02Formula n) :
    AC02Formula.size.sumSize [a, b] + AC02Formula.size.sumSize [c, d] + 1 ≤
      a.size + b.size + c.size + d.size + 1 := by
  dsimp only [AC02Formula.size.sumSize]; omega

private theorem sumSize_2_2_swap_le {n : Nat} (a b c d : AC02Formula n) :
    AC02Formula.size.sumSize [a, b] + AC02Formula.size.sumSize [c, d] + 1 ≤
      b.size + a.size + c.size + d.size + 1 := by
  dsimp only [AC02Formula.size.sumSize]; omega

private theorem sumSize_1_2_le {n : Nat} (a b c : AC02Formula n) :
    AC02Formula.size.sumSize [a] + AC02Formula.size.sumSize [b, c] + 1 ≤
      a.size + b.size + c.size + 1 := by
  dsimp only [AC02Formula.size.sumSize]; omega

private def pushXorFlatDualRBranch {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (φ f1 f2 gB gNB : AC02Formula n)
    (hφ_nx : φ.hasNoXor = true)
    (hf1_nx : f1.hasNoXor = true) (hf2_nx : f2.hasNoXor = true)
    (hgB_nx : gB.hasNoXor = true) (hgNB_nx : gNB.hasNoXor = true)
    (hφ_d : φ.depth ≤ d)
    (hf1_d : f1.depth ≤ d) (hf2_d : f2.depth ≤ d)
    (hgB_d : gB.depth ≤ d) (hgNB_d : gNB.depth ≤ d)
    (hsz1 : φ.size + f1.size + f2.size + gB.size + 1 ≤ maxSz)
    (hsz2 : φ.size + f2.size + gB.size + gNB.size + 1 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iIH iP1 iP2 : Nat)
    (hiIH : ac0FregeGet (ac0FregeRun [] b.steps) iIH = some ⟨[φ], [f1, f2]⟩)
    (hiP1 : ac0FregeGet (ac0FregeRun [] b.steps) iP1 = some ⟨[f1, φ], [gB]⟩)
    (hiP2 : ac0FregeGet (ac0FregeRun [] b.steps) iP2 = some ⟨[f2, φ], [gNB]⟩) :
    BOut b ⟨[φ], [gB, gNB]⟩ 6 := by
  have w1 := pushStruct [φ] [f1, f2] [φ] [f1, f2, gB] (fun _ h => h)
    (fun _ hz => by
      rcases mem_pair hz with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (forall_single hφ_nx) (forall_triple hf1_nx hf2_nx hgB_nx)
    (forall_single hφ_d) (forall_triple hf1_d hf2_d hgB_d)
    (Nat.le_trans (sumSize_1_3_le φ f1 f2 gB) hsz1) b iIH hiIH
  have w2 := pushStruct [f1, φ] [gB] [f1, φ] [f2, gB] (fun _ h => h)
    (fun _ h => List.mem_cons_of_mem _ h)
    (forall_pair hf1_nx hφ_nx) (forall_pair hf2_nx hgB_nx)
    (forall_pair hf1_d hφ_d) (forall_pair hf2_d hgB_d)
    (Nat.le_trans (sumSize_2_2_le f1 φ f2 gB) (by omega))
    w1.builder iP1 (BuilderExtends.get ⟨w1.extra, w1.steps_eq⟩ hiP1)
  have hw1_at := bout_get_mono w1 w2.extra w2.steps_eq
  have c1 := pushCut f1 [φ] [f2, gB]
    (forall_single hφ_d) (forall_pair hf2_d hgB_d)
    (Nat.le_trans (sumSize_1_2_le φ f2 gB) (by omega))
    w2.builder w1.idx w2.idx hw1_at w2.valid_get
  have w3 := pushStruct [φ] [f2, gB] [φ] [f2, gB, gNB] (fun _ h => h)
    (fun _ hz => by
      rcases mem_pair hz with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (forall_single hφ_nx) (forall_triple hf2_nx hgB_nx hgNB_nx)
    (forall_single hφ_d) (forall_triple hf2_d hgB_d hgNB_d)
    (Nat.le_trans (sumSize_1_3_le φ f2 gB gNB) hsz2)
    c1.builder c1.idx c1.valid_get
  have w4 := pushStruct [f2, φ] [gNB] [f2, φ] [gB, gNB] (fun _ h => h)
    (fun _ h => List.mem_cons_of_mem _ h)
    (forall_pair hf2_nx hφ_nx) (forall_pair hgB_nx hgNB_nx)
    (forall_pair hf2_d hφ_d) (forall_pair hgB_d hgNB_d)
    (Nat.le_trans (sumSize_2_2_swap_le f2 φ gB gNB) hsz2)
    w3.builder iP2 (BuilderExtends.get ⟨w1.extra ++ w2.extra ++ c1.extra ++ w3.extra, by
      rw [w3.steps_eq, c1.steps_eq, w2.steps_eq, w1.steps_eq]
      simp only [List.append_assoc]⟩ hiP2)
  have hw3_at := bout_get_mono w3 w4.extra w4.steps_eq
  have c2 := pushCut f2 [φ] [gB, gNB]
    (forall_single hφ_d) (forall_pair hgB_d hgNB_d)
    (Nat.le_trans (sumSize_1_2_le φ gB gNB) (by omega))
    w4.builder w3.idx w4.idx hw3_at w4.valid_get
  exact ((((w1.seqStep w2).seqStep c1).seqStep w3).seqStep (w4.seqStep c2)).weakenBound (by omega)

private theorem dualR_cons_extra_le (k a b c d1 e1 j1 j2 k1 l1 m1 : Nat)
    (ha : a ≤ 2 ^ k * (16 * k + 64))
    (hb : b ≤ 1) (hc : c ≤ 2 ^ k * (4 * k + 12) + 2) (hd1 : d1 ≤ 2 ^ k * (4 * k + 12) + 2)
    (he1 : e1 ≤ 6) (hj1 : j1 ≤ 2 ^ k * (4 * k + 12) + 2) (hj2 : j2 ≤ 2 ^ k * (4 * k + 12) + 2)
    (hk1 : k1 ≤ 6) (hl1 : l1 ≤ 6) (hm1 : m1 ≤ 6) :
    a + b + c + d1 + e1 + j1 + j2 + k1 + l1 + m1 ≤ 2 ^ (k + 1) * (16 * (k + 1) + 64) := by
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ, Nat.mul_two, Nat.add_mul]
  nlinarith

private def pushXorFlatDualRPos {n : Nat} {cnf : CNF n} {d maxSz : Nat} (hd2 : 2 ≤ d)
    (f : AC02Formula n) (fs : List (AC02Formula n)) (bBool : Bool)
    (hfs_nx : ∀ g ∈ f :: fs, g.hasNoXor = true)
    (hfs_d : ∀ g ∈ f :: fs, g.depth + 2 ≤ d)
    (hsz : 2 * ((xorFlat (f :: fs) bBool).size + (xorFlat (f :: fs) (!bBool)).size) +
      3 * (AC02Formula.size.sumSize (f :: fs) + (f :: fs).length) + 16 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz)
    (oIH : BOut b ⟨[], [xorFlat fs (!bBool), xorFlat fs (!(!bBool))]⟩
      (2 ^ fs.length * (16 * fs.length + 64))) :
    { out : BOut oIH.builder ⟨[f], [xorFlat (f :: fs) bBool, xorFlat (f :: fs) (!bBool)]⟩
        (2 ^ fs.length * (8 * fs.length + 24) + 11) //
      out.extra.length ≤ 1 + 2 * (2 ^ fs.length * (4 * fs.length + 12) + 2) + 6 } := by
  have hf_nx := hfs_nx f List.mem_cons_self
  have hfs'_nx : ∀ x ∈ fs, x.hasNoXor = true := fun x hx => hfs_nx x (List.mem_cons_of_mem _ hx)
  have hf_d := hfs_d f List.mem_cons_self
  have hfs'_d : ∀ x ∈ fs, x.depth + 2 ≤ d := fun x hx => hfs_d x (List.mem_cons_of_mem _ hx)
  have ht1 := xorFlat_tail_size_le f fs bBool
  have ht2 := xorFlat_tail_size_le f fs (!bBool)
  have hsum1 := xorFlat_tail_sum_size_le f fs bBool
  have hsum2 := xorFlat_tail_sum_size_le f fs (!bBool)
  have hpos1 := xorFlat_size_pos (f :: fs) bBool
  have hpos2 := xorFlat_size_pos (f :: fs) (!bBool)
  have hnb_inv : (!(!bBool)) = bBool := Bool.not_not bBool
  rw [hnb_inv] at ht2 hsum2
  let gB := xorFlat (f :: fs) bBool
  let gNB := xorFlat (f :: fs) (!bBool)
  let fB := xorFlat fs bBool
  let fNB := xorFlat fs (!bBool)
  have hgB_nx : gB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs_nx
  have hgNB_nx : gNB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs_nx
  have hgB_d : gB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs_d x hx; omega) (by omega)
  have hgNB_d : gNB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs_d x hx; omega) (by omega)
  have hfB_nx : fB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs'_nx
  have hfNB_nx : fNB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs'_nx
  have hfB_d : fB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs'_d x hx; omega) (by omega)
  have hfNB_d : fNB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs'_d x hx; omega) (by omega)
  have hf_sz_le : f.size ≤ AC02Formula.size.sumSize (f :: fs) :=
    by dsimp only [AC02Formula.size.sumSize]; omega
  let oIHs := pushStruct [] [fNB, fB] [f] [fNB, fB] (fun _ h => by cases h) (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hf_nx)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h2
      · exact hfNB_nx
      · rcases List.mem_singleton.mp h2
        exact hfB_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; omega)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h2
      · exact hfNB_d
      · rcases List.mem_singleton.mp h2
        exact hfB_d)
    (by dsimp only [fNB, fB, AC02Formula.size.sumSize]; omega)
    oIH.builder oIH.idx (by simpa [fNB, fB, hnb_inv] using oIH.valid_get)
  let pTF := pushXorFlatPrependLit hd2 true f fs bBool hf_nx hfs'_nx hf_d hfs'_d
    (by simp only [ite_true]; dsimp only [AC02Formula.size.sumSize, List.length_cons] at hsz ⊢; omega)
    oIHs.builder
  let pTT := pushXorFlatPrependLit hd2 true f fs (!bBool) hf_nx hfs'_nx hf_d hfs'_d
    (by simp only [ite_true, hnb_inv]; dsimp only [AC02Formula.size.sumSize, List.length_cons] at hsz ⊢; omega)
    pTF.builder
  have hpTF_at : ac0FregeGet (ac0FregeRun [] pTT.builder.steps) pTF.idx = some ⟨[fNB, f], [gB]⟩ := by
    have hg := ac0FregeRun_mono_get pTF.builder.steps pTT.extra pTF.idx _
      (by simpa [fNB, gB] using pTF.valid_get)
    rw [← pTT.steps_eq] at hg
    exact hg
  have hoIHs_at : ac0FregeGet (ac0FregeRun [] pTT.builder.steps) oIHs.idx = some ⟨[f], [fNB, fB]⟩ := by
    have hg := ac0FregeRun_mono_get oIHs.builder.steps (pTF.extra ++ pTT.extra) oIHs.idx _ oIHs.valid_get
    rw [← List.append_assoc, ← pTF.steps_eq, ← pTT.steps_eq] at hg
    exact hg
  let oT := pushXorFlatDualRBranch f fNB fB gB gNB hf_nx hfNB_nx hfB_nx hgB_nx hgNB_nx
    (by omega) hfNB_d hfB_d hgB_d hgNB_d
    (by dsimp only [fNB, fB, gB, AC02Formula.size.sumSize] at hsz ⊢; omega)
    (by dsimp only [fB, gB, gNB, AC02Formula.size.sumSize] at hsz ⊢; omega)
    pTT.builder oIHs.idx pTF.idx pTT.idx hoIHs_at hpTF_at (by simpa [fB, gNB, hnb_inv] using pTT.valid_get)
  have h1 := oIHs.extra_le
  have h2 := pTF.extra_le
  have h3 := pTT.extra_le
  have h4 := oT.extra_le
  have h2x : 2 * (2 ^ fs.length * (4 * fs.length + 12)) = 2 ^ fs.length * (8 * fs.length + 24) := by ring
  exact ⟨(((oIHs.seqStep pTF).seqStep pTT).seqStep oT).weakenBound (by omega), by
    dsimp only [BOut.weakenBound, BOut.seqStep]
    simp only [List.length_append]
    omega⟩

private def pushXorFlatDualRStep {n : Nat} {cnf : CNF n} {d maxSz : Nat} (hd2 : 2 ≤ d)
    (f : AC02Formula n) (fs : List (AC02Formula n)) (bBool : Bool)
    (hfs_nx : ∀ g ∈ f :: fs, g.hasNoXor = true)
    (hfs_d : ∀ g ∈ f :: fs, g.depth + 2 ≤ d)
    (hsz : 2 * ((xorFlat (f :: fs) bBool).size + (xorFlat (f :: fs) (!bBool)).size) +
      3 * (AC02Formula.size.sumSize (f :: fs) + (f :: fs).length) + 16 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz)
    (oIH : BOut b ⟨[], [xorFlat fs (!bBool), xorFlat fs (!(!bBool))]⟩
      (2 ^ fs.length * (16 * fs.length + 64))) :
    BOut b ⟨[], [xorFlat (f :: fs) bBool, xorFlat (f :: fs) (!bBool)]⟩
      (2 ^ (f :: fs).length * (16 * (f :: fs).length + 64)) := by
  have hf_nx := hfs_nx f List.mem_cons_self
  have hfs'_nx : ∀ x ∈ fs, x.hasNoXor = true := fun x hx => hfs_nx x (List.mem_cons_of_mem _ hx)
  have hf_d := hfs_d f List.mem_cons_self
  have hfs'_d : ∀ x ∈ fs, x.depth + 2 ≤ d := fun x hx => hfs_d x (List.mem_cons_of_mem _ hx)
  have ht1 := xorFlat_tail_size_le f fs bBool
  have ht2 := xorFlat_tail_size_le f fs (!bBool)
  have hsum1 := xorFlat_tail_sum_size_le f fs bBool
  have hsum2 := xorFlat_tail_sum_size_le f fs (!bBool)
  have hpos1 := xorFlat_size_pos (f :: fs) bBool
  have hpos2 := xorFlat_size_pos (f :: fs) (!bBool)
  have hnb_inv : (!(!bBool)) = bBool := Bool.not_not bBool
  rw [hnb_inv] at ht2 hsum2
  let gB := xorFlat (f :: fs) bBool
  let gNB := xorFlat (f :: fs) (!bBool)
  let fB := xorFlat fs bBool
  let fNB := xorFlat fs (!bBool)
  have hgB_nx : gB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs_nx
  have hgNB_nx : gNB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs_nx
  have hgB_d : gB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs_d x hx; omega) (by omega)
  have hgNB_d : gNB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs_d x hx; omega) (by omega)
  have hfB_nx : fB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs'_nx
  have hfNB_nx : fNB.hasNoXor = true := xorFlat_hasNoXor _ _ hfs'_nx
  have hfB_d : fB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs'_d x hx; omega) (by omega)
  have hfNB_d : fNB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le _ _ (D := d - 2) fun x hx => by have := hfs'_d x hx; omega) (by omega)
  have hf_sz_le : f.size ≤ AC02Formula.size.sumSize (f :: fs) :=
    by dsimp only [AC02Formula.size.sumSize]; omega
  have hPos := pushXorFlatDualRPos hd2 f fs bBool hfs_nx hfs_d hsz b oIH
  have oT := hPos.1
  have sF := pushStruct [] [fNB, fB] [.neg f] [fB, fNB] forall_nil
    (fun _ hz => by
      rcases mem_pair hz with rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self)
    (forall_single hf_nx) (forall_pair hfB_nx hfNB_nx)
    (forall_single (by dsimp only [AC02Formula.depth]; omega)) (forall_pair hfB_d hfNB_d)
    (by dsimp only [fB, fNB, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
    oT.builder oIH.idx (BuilderExtends.get ⟨oT.extra, oT.steps_eq⟩
      (by simpa [fNB, fB, hnb_inv] using oIH.valid_get))
  have pFF := pushXorFlatPrependLit hd2 false f fs bBool hf_nx hfs'_nx hf_d hfs'_d
    (by
      simp only [Bool.false_eq_true, ite_false]
      dsimp only [AC02Formula.size.sumSize, List.length_cons] at hsz ⊢
      omega)
    sF.builder
  have pFT := pushXorFlatPrependLit hd2 false f fs (!bBool) hf_nx hfs'_nx hf_d hfs'_d
    (by
      simp only [Bool.false_eq_true, ite_false, hnb_inv]
      dsimp only [AC02Formula.size.sumSize, List.length_cons] at hsz ⊢
      omega)
    pFF.builder
  have hpFF_at : ac0FregeGet (ac0FregeRun [] pFT.builder.steps) pFF.idx = some ⟨[fB, .neg f], [gB]⟩ := by
    have hg := ac0FregeRun_mono_get pFF.builder.steps pFT.extra pFF.idx _
      (by simpa [fB, gB] using pFF.valid_get)
    rw [← pFT.steps_eq] at hg
    exact hg
  have hsF_at := bout_get_mono sF (pFF.extra ++ pFT.extra) (by
    rw [pFT.steps_eq, pFF.steps_eq]; simp only [List.append_assoc])
  have oF := pushXorFlatDualRBranch (.neg f) fB fNB gB gNB hf_nx hfB_nx hfNB_nx hgB_nx hgNB_nx
    (by dsimp only [AC02Formula.depth]; omega) hfB_d hfNB_d hgB_d hgNB_d
    (by dsimp only [fB, fNB, gB, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
    (by dsimp only [fNB, gB, gNB, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
    pFT.builder sF.idx pFF.idx pFT.idx hsF_at hpFF_at (by simpa [fNB, gNB] using pFT.valid_get)
  have oAx := pushAx f hf_nx (by omega) (by omega) oF.builder
  have oNr := pushNegR f [] [f] (by omega) forall_nil
    (forall_single (by omega))
    (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
    oAx.builder oAx.idx oAx.valid_get
  have wNr := pushStruct [] [.neg f, f] [] [f, .neg f, gB, gNB] (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_singleton.mp h1
        exact List.mem_cons_self)
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · exact hf_nx
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hf_nx
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hgB_nx
          · rcases List.mem_singleton.mp h3
            exact hgNB_nx)
    (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · dsimp only [AC02Formula.depth]
          omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hgB_d
          · rcases List.mem_singleton.mp h3
            exact hgNB_d)
    (by dsimp only [gB, gNB, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
    oNr.builder oNr.idx oNr.valid_get
  have wT := pushStruct [f] [gB, gNB] [f] [.neg f, gB, gNB] (fun _ h => h)
    (fun _ h => List.mem_cons_of_mem _ h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hf_nx)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · exact hf_nx
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hgB_nx
        · rcases List.mem_singleton.mp h2
          exact hgNB_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; omega)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · dsimp only [AC02Formula.depth]
        omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hgB_d
        · rcases List.mem_singleton.mp h2
          exact hgNB_d)
    (by dsimp only [gB, gNB, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
    wNr.builder oT.idx (BuilderExtends.get
      ⟨sF.extra ++ pFF.extra ++ pFT.extra ++ oF.extra ++ oAx.extra ++ oNr.extra ++ wNr.extra, by
        rw [wNr.steps_eq, oNr.steps_eq, oAx.steps_eq, oF.steps_eq, pFT.steps_eq, pFF.steps_eq, sF.steps_eq]
        simp [List.append_assoc]⟩ oT.valid_get)
  have hwNr_at : ac0FregeGet (ac0FregeRun [] wT.builder.steps) wNr.idx =
      some ⟨[], [f, .neg f, gB, gNB]⟩ := by
    have hg := ac0FregeRun_mono_get wNr.builder.steps wT.extra wNr.idx _ wNr.valid_get
    rw [← wT.steps_eq] at hg
    exact hg
  have cT := pushCut f [] [.neg f, gB, gNB] (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · dsimp only [AC02Formula.depth]
        omega
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact hgB_d
        · rcases List.mem_singleton.mp h2
          exact hgNB_d)
    (by dsimp only [gB, gNB, AC02Formula.size, AC02Formula.size.sumSize] at hsz ⊢; omega)
    wT.builder wNr.idx wT.idx hwNr_at wT.valid_get
  have hoF_at : ac0FregeGet (ac0FregeRun [] cT.builder.steps) oF.idx = some ⟨[.neg f], [gB, gNB]⟩ := by
    have hg := ac0FregeRun_mono_get oF.builder.steps
      (oAx.extra ++ oNr.extra ++ wNr.extra ++ wT.extra ++ cT.extra) oF.idx _ oF.valid_get
    rw [← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc,
      ← oAx.steps_eq, ← oNr.steps_eq, ← wNr.steps_eq, ← wT.steps_eq, ← cT.steps_eq] at hg
    exact hg
  have cF := pushCut (.neg f) [] [gB, gNB] (fun _ h => by cases h)
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · exact hgB_d
      · rcases List.mem_singleton.mp h1
        exact hgNB_d)
    (by dsimp only [gB, gNB, AC02Formula.size.sumSize] at hsz ⊢; omega)
    cT.builder cT.idx oF.idx cT.valid_get hoF_at
  have oRest := (((((((((sF.seqStep pFF).seqStep pFT).seqStep oF).seqStep oAx).seqStep oNr).seqStep
    wNr).seqStep wT).seqStep cT).seqStep cF)
  refine ((oIH.seqStep oT).seqStep oRest).weakenBound ?_
  have h2x : 2 * (2 ^ fs.length * (4 * fs.length + 12)) = 2 ^ fs.length * (8 * fs.length + 24) := by ring
  have hsum := dualR_cons_extra_le fs.length
    (2 ^ fs.length * (16 * fs.length + 64)) 1
    (2 ^ fs.length * (4 * fs.length + 12) + 2)
    (2 ^ fs.length * (4 * fs.length + 12) + 2) 6
    (2 ^ fs.length * (4 * fs.length + 12) + 2)
    (2 ^ fs.length * (4 * fs.length + 12) + 2) 6 6 6
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  simp only [List.length_cons]
  omega

private def pushXorFlatDualR {n : Nat} {cnf : CNF n} {d maxSz : Nat} (hd2 : 2 ≤ d) :
    ∀ (fs : List (AC02Formula n)) (bBool : Bool),
      (∀ f ∈ fs, f.hasNoXor = true) →
      (∀ f ∈ fs, f.depth + 2 ≤ d) →
      (2 * ((xorFlat fs bBool).size + (xorFlat fs (!bBool)).size) +
        3 * (AC02Formula.size.sumSize fs + fs.length) + 16 ≤ maxSz) →
      (b : AC0FregeBuilder cnf d maxSz) →
      BOut b ⟨[], [xorFlat fs bBool, xorFlat fs (!bBool)]⟩
        (2 ^ fs.length * (16 * fs.length + 64))
  | [], bBool, _, _, hsz, b => by
      have hxs_nx : ∀ x ∈ (xorTerms ([] : List (AC02Formula n)) false).map AC02Formula.andList,
          x.hasNoXor = true := by
        intro x hx
        simp [xorTerms] at hx
        subst hx
        rfl
      have h0_d : (xorFlat ([] : List (AC02Formula n)) false).depth ≤ d := by
        have hz : (xorFlat ([] : List (AC02Formula n)) false).depth ≤ 2 := by
          simp [xorFlat, xorTerms, AC02Formula.depth, AC02Formula.depth.maxDepth]
        omega
      have h_v : (AC0FregeStep.andR (n := n) [] [] [] []).isValid cnf (ac0FregeRun [] b.steps) = true := rfl
      have h_d : (AC0FregeStep.andR (n := n) [] [] [] []).sequent.depth ≤ d :=
        seq_depth_le [] [.andList []] (fun _ h => by cases h) fun _ h => by
          rcases List.mem_singleton.mp h
          have hz : (AC02Formula.andList ([] : List (AC02Formula n))).depth ≤ 1 := by
            simp [AC02Formula.depth, AC02Formula.depth.maxDepth]
          omega
      have h_s : (AC0FregeStep.andR (n := n) [] [] [] []).sequent.size ≤ maxSz := by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size, AC02Formula.size.sumSize]
        omega
      have o1 := BOut.ofPush b (.andR (n := n) [] [] [] []) h_v h_d h_s
      have o2 := pushOrRFind (.andList []) ((xorTerms ([] : List (AC02Formula n)) false).map .andList)
        [] [] (by simp [xorTerms]) hxs_nx h0_d forall_nil forall_nil
        (by
          simp only [AC02Formula.size.sumSize]
          cases bBool <;> simp only [Bool.not_true, Bool.not_false] at hsz ⊢ <;>
            dsimp only [xorFlat] at hsz ⊢ <;> omega)
        o1.builder o1.idx o1.valid_get
      have hfl_nx : (xorFlat ([] : List (AC02Formula n)) bBool).hasNoXor = true :=
        xorFlat_hasNoXor [] bBool forall_nil
      have hnl_nx : (xorFlat ([] : List (AC02Formula n)) (!bBool)).hasNoXor = true :=
        xorFlat_hasNoXor [] (!bBool) forall_nil
      have hfl_d : (xorFlat ([] : List (AC02Formula n)) bBool).depth ≤ d :=
        Nat.le_trans (xorFlat_depth_le [] bBool forall_nil) (by omega)
      have hnl_d : (xorFlat ([] : List (AC02Formula n)) (!bBool)).depth ≤ d :=
        Nat.le_trans (xorFlat_depth_le [] (!bBool) forall_nil) (by omega)
      have o3 := pushStruct [] [xorFlat [] false] [] [xorFlat [] bBool, xorFlat [] (!bBool)]
        forall_nil
        (fun _ hz => by
          rcases List.mem_singleton.mp hz
          cases bBool
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self)
        forall_nil (forall_pair hfl_nx hnl_nx) forall_nil (forall_pair hfl_d hnl_d)
        (by
          dsimp only [AC02Formula.size.sumSize]
          cases bBool <;> simp only [Bool.not_true, Bool.not_false] at hsz ⊢ <;> omega)
        o2.builder o2.idx o2.valid_get
      exact ((o1.seqStep o2).seqStep o3).weakenBound (by simp)
  | f :: fs, bBool, hfs_nx, hfs_d, hsz, b =>
      have ht1 := xorFlat_tail_size_le f fs bBool
      have ht2 := xorFlat_tail_size_le f fs (!bBool)
      have hsum1 := xorFlat_tail_sum_size_le f fs bBool
      have hsum2 := xorFlat_tail_sum_size_le f fs (!bBool)
      have hpos1 := xorFlat_size_pos (f :: fs) bBool
      have hpos2 := xorFlat_size_pos (f :: fs) (!bBool)
      have hnb_inv : (!(!bBool)) = bBool := Bool.not_not bBool
      have hsub_sz : 2 * ((xorFlat fs (!bBool)).size + (xorFlat fs (!(!bBool))).size) +
          3 * (AC02Formula.size.sumSize fs + fs.length) + 16 ≤ maxSz := by
        rw [hnb_inv] at ht2 hsum2 ⊢
        simp only [AC02Formula.size.sumSize, List.length_cons] at hsz
        omega
      pushXorFlatDualRStep hd2 f fs bBool hfs_nx hfs_d hsz b
        (pushXorFlatDualR hd2 fs (!bBool)
          (fun x hx => hfs_nx x (List.mem_cons_of_mem _ hx))
          (fun x hx => hfs_d x (List.mem_cons_of_mem _ hx))
          hsub_sz b)

private def pushXorFlatFlipOne {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (A B : AC02Formula n) (pfx sfx Γ₀ : List (AC02Formula n)) (bBool : Bool)
    (hA_nx : A.hasNoXor = true) (hB_nx : B.hasNoXor = true)
    (hp_nx : ∀ f ∈ pfx, f.hasNoXor = true) (hs_nx : ∀ f ∈ sfx, f.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hA_d : A.depth + 2 ≤ d) (hB_d : B.depth + 2 ≤ d)
    (hp_d : ∀ f ∈ pfx, f.depth + 2 ≤ d) (hs_d : ∀ f ∈ sfx, f.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d)
    (hsz_max : (xorFlat (pfx ++ A :: sfx) bBool).size + (xorFlat (pfx ++ B :: sfx) (!bBool)).size +
      3 * (AC02Formula.size.sumSize (pfx ++ B :: sfx) + pfx.length + sfx.length + 1) +
      3 * (AC02Formula.size.sumSize (pfx ++ A :: sfx) + pfx.length + sfx.length + 1) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iNeg iDisj : Nat)
    (hiNeg : ac0FregeGet (ac0FregeRun [] b.steps) iNeg = some ⟨A :: B :: Γ₀, []⟩)
    (hiDisj : ac0FregeGet (ac0FregeRun [] b.steps) iDisj = some ⟨Γ₀, [A, B]⟩) :
    BOut b ⟨xorFlat (pfx ++ A :: sfx) bBool :: Γ₀, [xorFlat (pfx ++ B :: sfx) (!bBool)]⟩
      (2 ^ (pfx.length + 1 + sfx.length) * (5 * (pfx.length + 1 + sfx.length) + 8) + 2) := by
  let fsA := pfx ++ A :: sfx
  let fsB := pfx ++ B :: sfx
  let goalF := xorFlat fsB (!bBool)
  have hsz_exp : (xorFlat fsA bBool).size + (xorFlat fsB (!bBool)).size +
      3 * (AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 1) +
      3 * (AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
        pfx.length + sfx.length + 1) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    dsimp only [fsA, fsB]
    simp only [sumSize_append, AC02Formula.size.sumSize] at hsz_max ⊢
    omega
  have hfsA_nx : ∀ f ∈ fsA, f.hasNoXor = true := forall_insert_mid hp_nx hA_nx hs_nx
  have hfsB_nx : ∀ f ∈ fsB, f.hasNoXor = true := forall_insert_mid hp_nx hB_nx hs_nx
  have hfsA_d : ∀ f ∈ fsA, f.depth + 2 ≤ d := forall_insert_mid hp_d hA_d hs_d
  have hfsB_d : ∀ f ∈ fsB, f.depth + 2 ≤ d := forall_insert_mid hp_d hB_d hs_d
  have hgoal_nx : goalF.hasNoXor = true := xorFlat_hasNoXor fsB (!bBool) hfsB_nx
  have hgoal_d : goalF.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fsB (!bBool) (D := d - 2) fun f hf => by have := hfsB_d f hf; omega)
      (by omega)
  have hxsB_nx := xorTerms_map_hasNoXor (fs := fsB) (!bBool) hfsB_nx
  have hlenA : fsA.length = pfx.length + 1 + sfx.length := by simp [fsA]; omega
  have hElim := pushXorFlatElim hd2 fsA Γ₀ [goalF] bBool (3 * (pfx.length + 1 + sfx.length) + 5)
    hfsA_nx hΓ_nx (forall_single hgoal_nx) hfsA_d hΓ_d (forall_single hgoal_d)
    (fun t ht => by
      have hs := xorTerms_sumSize_le ht
      simp only [goalF, fsA, List.length_append, List.length_cons, sumSize_append,
        AC02Formula.size.sumSize, AC02Formula.size] at hs ⊢
      omega)
    (by dsimp only [goalF, fsA, fsB, AC02Formula.size.sumSize]; omega)
    b
    (fun b0 hext t => by
      have ht_nx := xorTerms_elem_hasNoXor t.2 hfsA_nx
      have hΓ_nx' : ∀ y ∈ t.1 ++ Γ₀, y.hasNoXor = true := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact ht_nx y h1
        · exact hΓ_nx y h2
      have hΓ_d' : ∀ y ∈ t.1 ++ Γ₀, y.depth ≤ d := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact xorTerms_elem_depth_le' t.2 hfsA_d y h1
        · exact hΓ_d y h2
      match xorTermsReplaceAt A B pfx sfx bBool t.1 t.2 with
      | Sum.inl pos =>
        let t' := pos.t1 ++ .neg B :: pos.t2
        have ht'_mem : t' ∈ xorTerms fsB (!bBool) := pos.mem_neg_g
        have ht'_d := xorTerms_elem_depth_le ht'_mem hfsB_d
        have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
          have h1 := xorTerms_mem_len ht'_mem; simp only [fsB, List.length_append, List.length_cons] at h1; omega
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + B.size + 1 + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le ht'_mem
          simp only [t', fsB, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize, AC02Formula.size] at hs
          omega
        have hsz_t : AC02Formula.size.sumSize t.1 ≤
            AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le t.2
          simp only [fsA, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          omega
        have hA_in : A ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        have op1 := pushPackAndListWith (by omega) t' (t.1 ++ Γ₀) [] 3
          ht'_d hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
          (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
          b0
          (fun b1 hext1 x => by
            by_cases hxB : x.1 = .neg B
            · have s0 := pushStruct (A :: B :: Γ₀) [] (B :: A :: Γ₀) []
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | h1
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
                (fun _ h => by cases h)
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | h1
                  · exact hB_nx
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · exact hA_nx
                    · exact hΓ_nx z h2)
                (fun _ h => by cases h)
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | h1
                  · omega
                  · rcases List.mem_cons.mp h1 with rfl | h2
                    · omega
                    · exact hΓ_d z h2)
                (fun _ h => by cases h)
                (by dsimp only [AC02Formula.size.sumSize]; omega)
                b1 iNeg ((hext.trans hext1).get hiNeg)
              have s1 := pushNegR B (A :: Γ₀) [] (by omega)
                (fun z hz => by rcases List.mem_cons.mp hz with rfl | h1; omega; exact hΓ_d z h1)
                (fun _ h => by cases h)
                (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
                s0.builder s0.idx s0.valid_get
              have s2 := pushStruct (A :: Γ₀) [.neg B] (t.1 ++ Γ₀) [x.1]
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | h1
                  · exact hA_in
                  · exact List.mem_append_right _ h1)
                (fun _ h => by rw [hxB]; exact h) hΓ_nx'
                (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; exact hB_nx)
                hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; dsimp only [AC02Formula.depth]; omega)
                (by rw [hxB]; simp only [sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
                s1.builder s1.idx s1.valid_get
              exact ((s0.seqStep s1).seqStep s2).weakenBound (by omega)
            · have hx_in_t : x.1 ∈ t.1 := by
                have hm := x.2
                dsimp only [t'] at hm
                rw [pos.eq_pos]
                rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_append_left _ h1
                · rcases List.mem_cons.mp h2 with hxb | h3
                  · exact False.elim (hxB hxb)
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
              exact (pushAxStruct x.1 (t.1 ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
                (ht_nx x.1 hx_in_t) hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
                (by have := sumSize_mem_le t.1 hx_in_t; omega)
                (by have := sumSize_mem_le t.1 hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]
                    omega)
                b1).weakenBound (by omega))
        have op2 := pushOrRFind (.andList t') ((xorTerms fsB (!bBool)).map .andList)
          (t.1 ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsB_nx hgoal_d hΓ_d'
          (fun _ h => by cases h)
          (by dsimp only [xorFlat, fsB] at hsz_exp; simp only [fsB, sumSize_append, AC02Formula.size.sumSize]; omega)
          op1.builder op1.idx op1.valid_get
        exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega)
      | Sum.inr pos =>
        let t' := pos.t1 ++ B :: pos.t2
        have ht'_mem : t' ∈ xorTerms fsB (!bBool) := pos.mem_g
        have ht'_d := xorTerms_elem_depth_le ht'_mem hfsB_d
        have hlen_t' : t'.length = pfx.length + 1 + sfx.length := by
          have h1 := xorTerms_mem_len ht'_mem; simp only [fsB, List.length_append, List.length_cons] at h1; omega
        have hsz_t' : AC02Formula.size.sumSize pos.t1 + B.size + AC02Formula.size.sumSize pos.t2 ≤
            AC02Formula.size.sumSize pfx + B.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le ht'_mem
          simp only [t', fsB, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          omega
        have hsz_t : AC02Formula.size.sumSize t.1 ≤
            AC02Formula.size.sumSize pfx + A.size + AC02Formula.size.sumSize sfx +
              pfx.length + sfx.length + 1 := by
          have hs := xorTerms_sumSize_le t.2
          simp only [fsA, List.length_append, List.length_cons, sumSize_append,
            AC02Formula.size.sumSize] at hs
          omega
        have hnA_in : .neg A ∈ t.1 ++ Γ₀ :=
          List.mem_append_left _ (pos.eq_pos ▸ List.mem_append_right _ List.mem_cons_self)
        have op1 := pushPackAndListWith (by omega) t' (t.1 ++ Γ₀) [] 2
          ht'_d hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
          (by simp only [t', sumSize_append, AC02Formula.size, AC02Formula.size.sumSize]; omega)
          b0
          (fun b1 hext1 x => by
            by_cases hxB : x.1 = B
            · have s1 := pushNegL A Γ₀ [B] (by omega) hΓ_d
                (fun _ h => by rcases List.mem_singleton.mp h; omega)
                (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
                b1 iDisj ((hext.trans hext1).get hiDisj)
              have s2 := pushStruct (.neg A :: Γ₀) [B] (t.1 ++ Γ₀) [x.1]
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | h1
                  · exact hnA_in
                  · exact List.mem_append_right _ h1)
                (fun _ h => by rw [hxB]; exact h) hΓ_nx'
                (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; exact hB_nx)
                hΓ_d' (fun _ h => by rcases List.mem_singleton.mp h; rw [hxB]; omega)
                (by rw [hxB]; simp only [sumSize_append, AC02Formula.size.sumSize]; omega)
                s1.builder s1.idx s1.valid_get
              exact (s1.seqStep s2).weakenBound (by omega)
            · have hx_in_t : x.1 ∈ t.1 := by
                have hm := x.2
                dsimp only [t'] at hm
                rw [pos.eq_pos]
                rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_append_left _ h1
                · rcases List.mem_cons.mp h2 with hxb | h3
                  · exact False.elim (hxB hxb)
                  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h3)
              exact pushAxStruct x.1 (t.1 ++ Γ₀) [] (List.mem_append_left _ hx_in_t)
                (ht_nx x.1 hx_in_t) hΓ_nx' (fun _ h => by cases h) hΓ_d' (fun _ h => by cases h)
                (by have := sumSize_mem_le t.1 hx_in_t; omega)
                (by have := sumSize_mem_le t.1 hx_in_t; simp only [sumSize_append, AC02Formula.size.sumSize]
                    omega)
                b1)
        have op2 := pushOrRFind (.andList t') ((xorTerms fsB (!bBool)).map .andList)
          (t.1 ++ Γ₀) [] (List.mem_map_of_mem ht'_mem) hxsB_nx hgoal_d hΓ_d'
          (fun _ h => by cases h)
          (by dsimp only [xorFlat, fsB] at hsz_exp; simp only [fsB, sumSize_append, AC02Formula.size.sumSize]; omega)
          op1.builder op1.idx op1.valid_get
        exact (op1.seqStep op2).weakenBound (by rw [hlen_t']; omega))
  refine hElim.weakenBound ?_
  have hl := xorTerms_len_le fsA bBool
  rw [hlenA] at hl ⊢
  have hm := Nat.mul_le_mul hl (by omega :
    3 * (pfx.length + 1 + sfx.length) + 5 + 2 * (pfx.length + 1 + sfx.length) + 1 ≤
      5 * (pfx.length + 1 + sfx.length) + 8)
  omega

private structure DualPairOut {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (A B : AC02Formula n) (Γ₀ : List (AC02Formula n))
    (bound : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  iNeg : Nat
  iDisj : Nat
  extra : List (AC0FregeStep n)
  steps_eq : builder.steps = b.steps ++ extra
  extra_le : extra.length ≤ bound
  valid_neg : ac0FregeGet (ac0FregeRun [] builder.steps) iNeg = some ⟨A :: B :: Γ₀, []⟩
  valid_disj : ac0FregeGet (ac0FregeRun [] builder.steps) iDisj = some ⟨Γ₀, [A, B]⟩

private def DualPairOut.toBOutNeg {n : Nat} {cnf : CNF n} {d maxSz bound : Nat}
    {b : AC0FregeBuilder cnf d maxSz} {A B : AC02Formula n} {Γ₀ : List (AC02Formula n)}
    (dp : DualPairOut b A B Γ₀ bound) : BOut b ⟨A :: B :: Γ₀, []⟩ bound :=
  ⟨dp.builder, dp.iNeg, dp.extra, dp.steps_eq, dp.extra_le, dp.valid_neg⟩

private def pushXorFlatDualFromEquiv {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (A : AC02Formula n) (fs : List (AC02Formula n)) (bBool : Bool)
    (Γ₀ : List (AC02Formula n))
    (hA_nx : A.hasNoXor = true) (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hA_d : A.depth ≤ d) (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d)
    (hsz : A.size + 2 * ((xorFlat fs bBool).size + (xorFlat fs (!bBool)).size) +
      4 * (AC02Formula.size.sumSize fs + fs.length) + AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iAB iBA : Nat)
    (hiAB : ac0FregeGet (ac0FregeRun [] b.steps) iAB = some ⟨A :: Γ₀, [xorFlat fs (!bBool)]⟩)
    (hiBA : ac0FregeGet (ac0FregeRun [] b.steps) iBA = some ⟨xorFlat fs (!bBool) :: Γ₀, [A]⟩) :
    DualPairOut b A (xorFlat fs bBool) Γ₀
      (2 ^ (2 * fs.length) * (4 * fs.length + 12) + 2 ^ fs.length * (16 * fs.length + 64) + 8) := by
  let B := xorFlat fs bBool
  let nB := xorFlat fs (!bBool)
  have hB_nx : B.hasNoXor = true := xorFlat_hasNoXor fs bBool hfs_nx
  have hnB_nx : nB.hasNoXor = true := xorFlat_hasNoXor fs (!bBool) hfs_nx
  have hB_d : B.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fs bBool (D := d - 2) fun f hf => by have := hfs_d f hf; omega) (by omega)
  have hnB_d : nB.depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fs (!bBool) (D := d - 2) fun f hf => by have := hfs_d f hf; omega) (by omega)
  have oDL := pushXorFlatDualL hd2 fs bBool hfs_nx hfs_d (by omega) b
  have wAB := pushStruct (A :: Γ₀) [nB] (A :: B :: Γ₀) [nB]
    (fun _ hz => by
      rcases List.mem_cons.mp hz with rfl | h1
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
    (fun _ h => h)
    (forall_cons2 hA_nx hB_nx hΓ_nx) (forall_single hnB_nx)
    (forall_cons2 hA_d hB_d hΓ_d) (forall_single hnB_d)
    (by dsimp only [B, nB, AC02Formula.size.sumSize]; omega)
    oDL.builder iAB (BuilderExtends.get ⟨oDL.extra, oDL.steps_eq⟩ hiAB)
  have wDL := pushStruct [B, nB] [] (nB :: A :: B :: Γ₀) []
    (fun _ hz => by
      rcases mem_pair hz with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self)
    (fun _ h => by cases h)
    (forall_cons3 hnB_nx hA_nx hB_nx hΓ_nx)
    forall_nil
    (forall_cons3 hnB_d hA_d hB_d hΓ_d)
    forall_nil
    (by dsimp only [B, nB, AC02Formula.size.sumSize]; omega)
    wAB.builder oDL.idx (BuilderExtends.get ⟨wAB.extra, wAB.steps_eq⟩ oDL.valid_get)
  have hwAB_at := bout_get_mono wAB wDL.extra wDL.steps_eq
  have cNeg := pushCut nB (A :: B :: Γ₀) []
    (forall_cons2 hA_d hB_d hΓ_d) forall_nil
    (by dsimp only [B, nB, AC02Formula.size.sumSize]; omega)
    wDL.builder wAB.idx wDL.idx hwAB_at wDL.valid_get
  have oDR := pushXorFlatDualR hd2 fs bBool hfs_nx hfs_d (by omega) cNeg.builder
  have wDR := pushStruct [] [B, nB] Γ₀ [nB, A, B] (fun _ h => by cases h)
    (fun _ hz => by
      rcases mem_pair hz with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self)
    hΓ_nx (forall_triple hnB_nx hA_nx hB_nx)
    hΓ_d (forall_triple hnB_d hA_d hB_d)
    (by dsimp only [B, nB, AC02Formula.size.sumSize]; omega)
    oDR.builder oDR.idx oDR.valid_get
  have wBA := pushStruct (nB :: Γ₀) [A] (nB :: Γ₀) [A, B] (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact List.mem_cons_self)
    (List.forall_mem_cons.mpr ⟨hnB_nx, hΓ_nx⟩) (forall_pair hA_nx hB_nx)
    (List.forall_mem_cons.mpr ⟨hnB_d, hΓ_d⟩) (forall_pair hA_d hB_d)
    (by dsimp only [B, nB, AC02Formula.size.sumSize]; omega)
    wDR.builder iBA (BuilderExtends.get
      ⟨oDL.extra ++ wAB.extra ++ wDL.extra ++ cNeg.extra ++ oDR.extra ++ wDR.extra, by
        rw [wDR.steps_eq, oDR.steps_eq, cNeg.steps_eq, wDL.steps_eq, wAB.steps_eq, oDL.steps_eq]
        simp only [List.append_assoc]⟩ hiBA)
  have hwDR_at := bout_get_mono wDR wBA.extra wBA.steps_eq
  have cDisj := pushCut nB Γ₀ [A, B] hΓ_d (forall_pair hA_d hB_d)
    (by dsimp only [B, nB, AC02Formula.size.sumSize]; omega)
    wBA.builder wDR.idx wBA.idx hwDR_at wBA.valid_get
  have hcNeg_at := bout_get_mono cNeg (oDR.extra ++ wDR.extra ++ wBA.extra ++ cDisj.extra) (by
    rw [cDisj.steps_eq, wBA.steps_eq, wDR.steps_eq, oDR.steps_eq]
    simp only [List.append_assoc])
  exact {
    builder := cDisj.builder
    iNeg := cNeg.idx
    iDisj := cDisj.idx
    extra := oDL.extra ++ wAB.extra ++ wDL.extra ++ cNeg.extra ++ oDR.extra ++
      wDR.extra ++ wBA.extra ++ cDisj.extra
    steps_eq := by
      rw [cDisj.steps_eq, wBA.steps_eq, wDR.steps_eq, oDR.steps_eq,
        cNeg.steps_eq, wDL.steps_eq, wAB.steps_eq, oDL.steps_eq]
      simp only [List.append_assoc]
    extra_le := by
      have h1 := oDL.extra_le; have h2 := wAB.extra_le; have h3 := wDL.extra_le
      have h4 := cNeg.extra_le; have h5 := oDR.extra_le; have h6 := wDR.extra_le
      have h7 := wBA.extra_le; have h8 := cDisj.extra_le
      simp only [List.length_append]
      omega
    valid_neg := hcNeg_at
    valid_disj := cDisj.valid_get }

/-! ### 3-Level XOR-Free Tree Combinators (`l1Formula`, `l2Formula`, `l3Formula`) -/

/-- Level-`1` flat parity formula asserting `XOR(l1) = true`. -/
def l1Formula {n : Nat} (l1 : List (AC02Formula n)) : AC02Formula n :=
  xorFlat l1 true

/-- Level-`2` flat parity formula over a list of `L1` blocks. -/
def l2Formula {n : Nat} (b2 : List (List (AC02Formula n))) : AC02Formula n :=
  xorFlat (b2.map l1Formula) true

/-- Level-`3` flat parity formula over a list of `L2` superblocks with polarity `b3Bool`. -/
def l3Formula {n : Nat} (b3 : List (List (List (AC02Formula n)))) (b3Bool : Bool) : AC02Formula n :=
  xorFlat (b3.map l2Formula) b3Bool

/-- `l1Formula l1` is XOR-free whenever every element of `l1` is XOR-free. -/
theorem l1Formula_hasNoXor {n : Nat} (l1 : List (AC02Formula n))
    (h : ∀ f ∈ l1, f.hasNoXor = true) : (l1Formula l1).hasNoXor = true :=
  xorFlat_hasNoXor l1 true h

/-- `l1Formula l1` has alternation depth at most `2` over depth-`0` formulas. -/
theorem l1Formula_depth_le {n : Nat} (l1 : List (AC02Formula n))
    (h : ∀ f ∈ l1, f.depth = 0) : (l1Formula l1).depth ≤ 2 :=
  xorFlat_depth_le l1 true fun f hf => by rw [h f hf]

/-- `l2Formula b2` is XOR-free whenever every leaf formula in `b2` is XOR-free. -/
theorem l2Formula_hasNoXor {n : Nat} (b2 : List (List (AC02Formula n)))
    (h : ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true) : (l2Formula b2).hasNoXor = true :=
  xorFlat_hasNoXor (b2.map l1Formula) true fun x hx => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hx
    exact l1Formula_hasNoXor l1 (h l1 hl1)

/-- `l2Formula b2` has alternation depth at most `4` over depth-`0` formulas. -/
theorem l2Formula_depth_le {n : Nat} (b2 : List (List (AC02Formula n)))
    (h : ∀ l1 ∈ b2, ∀ f ∈ l1, f.depth = 0) : (l2Formula b2).depth ≤ 4 :=
  xorFlat_depth_le (b2.map l1Formula) true fun x hx => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hx
    exact l1Formula_depth_le l1 (h l1 hl1)

/-- `l3Formula b3 bBool` is XOR-free whenever every leaf formula in `b3` is XOR-free. -/
theorem l3Formula_hasNoXor {n : Nat} (b3 : List (List (List (AC02Formula n)))) (bBool : Bool)
    (h : ∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true) :
    (l3Formula b3 bBool).hasNoXor = true :=
  xorFlat_hasNoXor (b3.map l2Formula) bBool fun x hx => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hx
    exact l2Formula_hasNoXor b2 (h b2 hb2)

/-- `l3Formula b3 bBool` has alternation depth at most `6` over depth-`0` formulas. -/
theorem l3Formula_depth_le {n : Nat} (b3 : List (List (List (AC02Formula n)))) (bBool : Bool)
    (h : ∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.depth = 0) :
    (l3Formula b3 bBool).depth ≤ 6 :=
  xorFlat_depth_le (b3.map l2Formula) bBool fun x hx => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hx
    exact l2Formula_depth_le b2 (h b2 hb2)

/-- Total symbol size of a list of unit-size formulas equals its length. -/
theorem sumSize_atoms_eq_len {n : Nat} (l1 : List (AC02Formula n))
    (h : ∀ f ∈ l1, f.size = 1) : AC02Formula.size.sumSize l1 = l1.length := by
  induction l1 with
  | nil => rfl
  | cons f fs ih =>
      simp only [AC02Formula.size.sumSize, List.length_cons]
      rw [h f List.mem_cons_self, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
      omega

/-- Size bound for `l1Formula l1` when `l1.length ≤ L1`. -/
theorem l1Formula_size_le {n L1 : Nat} (l1 : List (AC02Formula n))
    (hlen : l1.length ≤ L1) (hsz : ∀ f ∈ l1, f.size = 1) :
    (l1Formula l1).size ≤ 2 ^ L1 * (2 * L1 + 2) + 2 := by
  have h1 := xorFlat_size_le l1 true
  have hs := sumSize_atoms_eq_len l1 hsz
  have hp : 2 ^ l1.length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos hlen
  have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize l1 + l1.length + 1 ≤ 2 * L1 + 2)
  dsimp only [l1Formula]
  omega

/-- Upper bound on `sumSize (xs.map fn)` from per-element size bound `M`. -/
theorem sumSize_map_le {α : Type} {n : Nat} (fn : α → AC02Formula n) (M : Nat)
    (xs : List α) (h : ∀ x ∈ xs, (fn x).size ≤ M) :
    AC02Formula.size.sumSize (xs.map fn) ≤ xs.length * M := by
  induction xs with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
      simp only [List.map_cons, AC02Formula.size.sumSize, List.length_cons]
      have h0 := h x List.mem_cons_self
      have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hm : (xs.length + 1) * M = xs.length * M + M := by ring
      omega

/-- Size bound for `l2Formula b2`. -/
theorem l2Formula_size_le {n L1 L2 : Nat} (b2 : List (List (AC02Formula n)))
    (hlen2 : b2.length ≤ L2)
    (hlen1 : ∀ l1 ∈ b2, l1.length ≤ L1)
    (hsz : ∀ l1 ∈ b2, ∀ f ∈ l1, f.size = 1) :
    (l2Formula b2).size ≤ 2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2 := by
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  have h1 := xorFlat_size_le (b2.map l1Formula) true
  have hs := sumSize_map_le l1Formula S1 b2 fun l1 hl1 =>
    l1Formula_size_le l1 (hlen1 l1 hl1) (hsz l1 hl1)
  have hml : (b2.map l1Formula).length = b2.length := by simp
  have hp : 2 ^ b2.length ≤ 2 ^ L2 := Nat.pow_le_pow_right Nat.two_pos hlen2
  have hmul_b : b2.length * S1 ≤ L2 * S1 := Nat.mul_le_mul_right S1 hlen2
  have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize (b2.map l1Formula) + b2.length + 1 ≤
    L2 * S1 + L2 + 1)
  rw [hml] at h1
  dsimp only [l2Formula]
  dsimp only [S1] at hm
  omega

/-- Size bound for `l3Formula b3 bBool`. -/
theorem l3Formula_size_le {n L1 L2 L3 : Nat} (b3 : List (List (List (AC02Formula n)))) (bBool : Bool)
    (hlen3 : b3.length ≤ L3)
    (hlen2 : ∀ b2 ∈ b3, b2.length ≤ L2)
    (hlen1 : ∀ b2 ∈ b3, ∀ l1 ∈ b2, l1.length ≤ L1)
    (hsz : ∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.size = 1) :
    (l3Formula b3 bBool).size ≤
      2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) + L3 + 1) + 2 := by
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
  have h1 := xorFlat_size_le (b3.map l2Formula) bBool
  have hs := sumSize_map_le l2Formula S2 b3 fun b2 hb2 =>
    l2Formula_size_le b2 (hlen2 b2 hb2) (hlen1 b2 hb2) (hsz b2 hb2)
  have hml : (b3.map l2Formula).length = b3.length := by simp
  have hp : 2 ^ b3.length ≤ 2 ^ L3 := Nat.pow_le_pow_right Nat.two_pos hlen3
  have hmul_b : b3.length * S2 ≤ L3 * S2 := Nat.mul_le_mul_right S2 hlen3
  have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize (b3.map l2Formula) + b3.length + 1 ≤
    L3 * S2 + L3 + 1)
  rw [hml] at h1
  dsimp only [l3Formula]
  dsimp only [S2] at hm
  dsimp only [S1] at hm
  omega

private structure EquivPairOut {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (b : AC0FregeBuilder cnf d maxSz) (A B : AC02Formula n) (bound : Nat) where
  builder : AC0FregeBuilder cnf d maxSz
  iAB : Nat
  iBA : Nat
  extra : List (AC0FregeStep n)
  steps_eq : builder.steps = b.steps ++ extra
  extra_le : extra.length ≤ bound
  valid_AB : ac0FregeGet (ac0FregeRun [] builder.steps) iAB = some ⟨[A], [B]⟩
  valid_BA : ac0FregeGet (ac0FregeRun [] builder.steps) iBA = some ⟨[B], [A]⟩

private def pushXorEquivOfDerived {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (hd2 : 2 ≤ d) (fs : List (AC02Formula n)) (target : Bool)
    (hfs_nx : ∀ f ∈ fs, f.hasNoXor = true)
    (hfs_d : ∀ f ∈ fs, f.depth + 2 ≤ d)
    (hsz : (xorFlat fs true).size + (xorFlat fs false).size +
      4 * (AC02Formula.size.sumSize fs + fs.length) + 14 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (i0 : Nat)
    (hi0 : ac0FregeGet (ac0FregeRun [] b.steps) i0 = some ⟨[], [xorFlat fs target]⟩) :
    EquivPairOut b (xorFlat fs true) (.const target)
      (2 ^ (2 * fs.length) * (4 * fs.length + 12) + 8) := by
  have hT_nx : (xorFlat fs true).hasNoXor = true := xorFlat_hasNoXor fs true hfs_nx
  have hT_d : (xorFlat fs true).depth ≤ d :=
    Nat.le_trans (xorFlat_depth_le fs true (D := d - 2) fun f hf => by have := hfs_d f hf; omega) (by omega)
  have hT_sz : (xorFlat fs true).size ≤ maxSz := by omega
  cases target
  · have oDL := pushXorFlatDualL hd2 fs true hfs_nx hfs_d (by simp only [Bool.not_true]; omega) b
    have hi0' := bout_get_mono0 hi0 oDL.extra oDL.steps_eq
    have wF := pushStruct [] [xorFlat fs false] [xorFlat fs true] [xorFlat fs false]
      forall_nil (fun _ h => h) (forall_single hT_nx) (forall_single (xorFlat_hasNoXor fs false hfs_nx))
      (forall_single hT_d)
      (forall_single (Nat.le_trans (xorFlat_depth_le fs false (D := d - 2) fun f hf => by
        have := hfs_d f hf; omega) (by omega)))
      (by dsimp only [AC02Formula.size.sumSize]; omega)
      oDL.builder i0 hi0'
    have hoDL_at : ac0FregeGet (ac0FregeRun [] wF.builder.steps) oDL.idx =
        some ⟨[xorFlat fs true, xorFlat fs false], []⟩ := by
      have hg := ac0FregeRun_mono_get oDL.builder.steps wF.extra oDL.idx _
        (by simpa [Bool.not_true] using oDL.valid_get)
      rw [← wF.steps_eq] at hg; exact hg
    have wDL := pushStruct [xorFlat fs true, xorFlat fs false] []
      [xorFlat fs false, xorFlat fs true] []
      (fun _ hz => by
        rcases mem_pair hz with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      forall_nil
      (forall_pair (xorFlat_hasNoXor fs false hfs_nx) hT_nx) forall_nil
      (forall_pair (Nat.le_trans (xorFlat_depth_le fs false (D := d - 2) fun f hf => by
        have := hfs_d f hf; omega) (by omega)) hT_d)
      forall_nil
      (by dsimp only [AC02Formula.size.sumSize]; omega)
      wF.builder oDL.idx hoDL_at
    have hwF_at := bout_get_mono wF wDL.extra wDL.steps_eq
    have oCut := pushCut (xorFlat fs false) [xorFlat fs true] []
      (forall_single hT_d) forall_nil
      (by dsimp only [AC02Formula.size.sumSize]; omega)
      wDL.builder wF.idx wDL.idx hwF_at wDL.valid_get
    have oAB := pushStruct [xorFlat fs true] [] [xorFlat fs true] [.const false]
      (fun _ h => h) forall_nil (forall_single hT_nx) (forall_single rfl)
      (forall_single hT_d) (forall_single (Nat.zero_le d))
      (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      oCut.builder oCut.idx oCut.valid_get
    have oCf := pushConstFalseL (by omega) oAB.builder
    have oBA := pushStruct [.const false] [] [.const false] [xorFlat fs true]
      (fun _ h => h) forall_nil (forall_single rfl) (forall_single hT_nx)
      (forall_single (Nat.zero_le d)) (forall_single hT_d)
      (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      oCf.builder oCf.idx oCf.valid_get
    have hoAB_at := bout_get_mono oAB (oCf.extra ++ oBA.extra) (by
      rw [oBA.steps_eq, oCf.steps_eq]; simp only [List.append_assoc])
    exact {
      builder := oBA.builder
      iAB := oAB.idx
      iBA := oBA.idx
      extra := oDL.extra ++ wF.extra ++ wDL.extra ++ oCut.extra ++ oAB.extra ++ oCf.extra ++ oBA.extra
      steps_eq := by
        rw [oBA.steps_eq, oCf.steps_eq, oAB.steps_eq, oCut.steps_eq, wDL.steps_eq, wF.steps_eq, oDL.steps_eq]
        simp only [List.append_assoc]
      extra_le := by
        have h1 := oDL.extra_le; have h2 := wF.extra_le; have h3 := wDL.extra_le
        have h4 := oCut.extra_le; have h5 := oAB.extra_le; have h6 := oCf.extra_le
        have h7 := oBA.extra_le
        simp only [List.length_append]
        omega
      valid_AB := hoAB_at
      valid_BA := oBA.valid_get }
  · have oCt := pushConstTrueR (by omega) b
    have oAB := pushStruct [] [.const true] [xorFlat fs true] [.const true]
      forall_nil (fun _ h => h) (forall_single hT_nx) (forall_single rfl)
      (forall_single hT_d) (forall_single (Nat.zero_le d))
      (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      oCt.builder oCt.idx oCt.valid_get
    have hi0' := bout_get_mono0 hi0 (oCt.extra ++ oAB.extra) (by
      rw [oAB.steps_eq, oCt.steps_eq]; simp only [List.append_assoc])
    have oBA := pushStruct [] [xorFlat fs true] [.const true] [xorFlat fs true]
      forall_nil (fun _ h => h) (forall_single rfl) (forall_single hT_nx)
      (forall_single (Nat.zero_le d)) (forall_single hT_d)
      (by dsimp only [AC02Formula.size, AC02Formula.size.sumSize]; omega)
      oAB.builder i0 hi0'
    have hoAB_at := bout_get_mono oAB oBA.extra oBA.steps_eq
    exact {
      builder := oBA.builder
      iAB := oAB.idx
      iBA := oBA.idx
      extra := oCt.extra ++ oAB.extra ++ oBA.extra
      steps_eq := by rw [oBA.steps_eq, oAB.steps_eq, oCt.steps_eq]; simp only [List.append_assoc]
      extra_le := by
        have h1 := oCt.extra_le
        have h2 := oAB.extra_le
        have h3 := oBA.extra_le
        simp only [List.length_append]
        have hp : 1 ≤ 2 ^ (2 * fs.length) * (4 * fs.length + 12) := by
          have := Nat.one_le_pow (2 * fs.length) 2 (by omega)
          nlinarith
        omega
      valid_AB := hoAB_at
      valid_BA := oBA.valid_get }

private theorem mul2_pow_bound_16 (L : Nat) :
    2 * (2 ^ L * (5 * L + 8)) ≤ 2 ^ L * (16 * L + 64) := by
  have h : 2 * (2 ^ L * (5 * L + 8)) = 2 ^ L * (2 * (5 * L + 8)) := by ring
  rw [h]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem mul2_pow_bound_32 (L : Nat) :
    2 * (2 ^ L * (6 * L + 8)) ≤ 2 ^ L * (32 * L + 100) := by
  have h : 2 * (2 ^ L * (6 * L + 8)) = 2 ^ L * (2 * (6 * L + 8)) := by ring
  rw [h]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem stepBound_caseTrue_exact (L1 L2 L3 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 : Nat)
    (h1 : n1 ≤ 2 ^ L1 * (5 * L1 + 8) + 2)
    (h2 : n2 ≤ 2 ^ L1 * (5 * L1 + 8) + 2)
    (h3 : n3 ≤ 2 ^ (2 * L1) * (4 * L1 + 12) + 2 ^ L1 * (16 * L1 + 64) + 8)
    (h4 : n4 ≤ 1)
    (h5 : n5 ≤ 1)
    (h6 : n6 ≤ 2 ^ L2 * (5 * L2 + 8) + 2)
    (h7 : n7 ≤ 2 ^ L2 * (5 * L2 + 8) + 2)
    (h8 : n8 ≤ 2 ^ (2 * L2) * (4 * L2 + 12) + 2 ^ L2 * (16 * L2 + 64) + 8)
    (h9 : n9 ≤ 2 ^ L3 * (5 * L3 + 8) + 2)
    (h10 : n10 ≤ 2) :
    n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 ≤
      2 ^ (2 * L1) * (4 * L1 + 12) + 2 ^ (2 * L2) * (4 * L2 + 12) +
        2 ^ L1 * (32 * L1 + 100) + 2 ^ L2 * (32 * L2 + 100) +
        2 ^ L3 * (6 * L3 + 8) + 64 := by
  have hm1 : 2 * (2 ^ L1 * (5 * L1 + 8)) + 2 ^ L1 * (16 * L1 + 64) ≤ 2 ^ L1 * (32 * L1 + 100) := by
    have hsum : 2 * (2 ^ L1 * (5 * L1 + 8)) + 2 ^ L1 * (16 * L1 + 64) = 2 ^ L1 * (26 * L1 + 80) := by ring
    have hle : 2 ^ L1 * (26 * L1 + 80) ≤ 2 ^ L1 * (32 * L1 + 100) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hm2 : 2 * (2 ^ L2 * (5 * L2 + 8)) + 2 ^ L2 * (16 * L2 + 64) ≤ 2 ^ L2 * (32 * L2 + 100) := by
    have hsum : 2 * (2 ^ L2 * (5 * L2 + 8)) + 2 ^ L2 * (16 * L2 + 64) = 2 ^ L2 * (26 * L2 + 80) := by ring
    have hle : 2 ^ L2 * (26 * L2 + 80) ≤ 2 ^ L2 * (32 * L2 + 100) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hp3 : 2 ^ L3 * (5 * L3 + 8) ≤ 2 ^ L3 * (6 * L3 + 8) := Nat.mul_le_mul_left _ (by omega)
  omega

private def pushTreeSubstFinishL3 {n : Nat} {cnf : CNF n} {d maxSz : Nat}
    (Γ₀ : List (AC02Formula n)) (fA fB : AC02Formula n)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true)
    (hfA_nx : fA.hasNoXor = true) (hfB_nx : fB.hasNoXor = true)
    (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d) (hfA_d : fA.depth ≤ d) (hfB_d : fB.depth ≤ d)
    (hsz : AC02Formula.size.sumSize Γ₀ + fA.size + fB.size + 1 ≤ maxSz)
    {b0 : AC0FregeBuilder cnf d maxSz} {k : Nat}
    (o3F : BOut b0 ⟨fA :: Γ₀, [fB]⟩ k) (iIn : Nat)
    (hiIn : ac0FregeGet (ac0FregeRun [] o3F.builder.steps) iIn = some ⟨Γ₀, [fA]⟩) :
    BOut o3F.builder ⟨Γ₀, [fB]⟩ 2 := by
  have oW := pushStruct Γ₀ [fA] Γ₀ [fA, fB] (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; exact List.mem_cons_self)
    hΓ_nx (forall_pair hfA_nx hfB_nx) hΓ_d (forall_pair hfA_d hfB_d)
    (by dsimp only [AC02Formula.size.sumSize]; omega) o3F.builder iIn hiIn
  have ho3F_at := bout_get_mono o3F oW.extra oW.steps_eq
  have oCut := pushCut fA Γ₀ [fB] hΓ_d (forall_single hfB_d)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oW.builder oW.idx o3F.idx oW.valid_get ho3F_at
  exact oW.seqStep oCut

private theorem pow_mul_mono_8 {a₁ a₂ k : Nat} (ha : a₁ ≤ a₂) :
    2 ^ a₁ * (k * a₁ + 8) ≤ 2 ^ a₂ * (k * a₂ + 8) :=
  Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos ha) (by have := Nat.mul_le_mul_left k ha; omega)

private def pushTreeSubstDispatch {n : Nat} {cnf : CNF n} {d maxSz L1 L2 L3 S1 S2 S3 : Nat}
    (hd6 : 6 ≤ d) (hsig : Bool) (b3Bool : Bool) (Γ₀ l1A l1B : List (AC02Formula n))
    (pfx2 sfx2 : List (List (AC02Formula n))) (pfx3 sfx3 : List (List (List (AC02Formula n))))
    (h1_S1 : L1 ≤ S1) (h2_S2 : L2 * S1 + L2 + 1 ≤ S2) (h3_S3 : L3 * S2 + L3 + 1 ≤ S3)
    (hS_max : 16 * S3 + 16 * S2 + 16 * S1 + 100 ≤ maxSz)
    (hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true) (hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d)
    (hΓ_sz : AC02Formula.size.sumSize Γ₀ ≤ 2)
    (hl1B_len : l1B.length ≤ L1)
    (hl1B_at : ∀ f ∈ l1B, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1)
    (h1A_nx : (l1Formula l1A).hasNoXor = true) (h1B_nx : (l1Formula l1B).hasNoXor = true)
    (h1A_d : (l1Formula l1A).depth + 2 ≤ d) (h1B_d : (l1Formula l1B).depth + 2 ≤ d)
    (hp2_nx : ∀ f ∈ pfx2.map l1Formula, f.hasNoXor = true)
    (hs2_nx : ∀ f ∈ sfx2.map l1Formula, f.hasNoXor = true)
    (hp2_d : ∀ f ∈ pfx2.map l1Formula, f.depth + 2 ≤ d)
    (hs2_d : ∀ f ∈ sfx2.map l1Formula, f.depth + 2 ≤ d)
    (hb2B_at : ∀ l1 ∈ pfx2 ++ l1B :: sfx2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1)
    (h2A_nx : (l2Formula (pfx2 ++ l1A :: sfx2)).hasNoXor = true)
    (h2B_nx : (l2Formula (pfx2 ++ l1B :: sfx2)).hasNoXor = true)
    (h2A_d : (l2Formula (pfx2 ++ l1A :: sfx2)).depth + 2 ≤ d)
    (h2B_d : (l2Formula (pfx2 ++ l1B :: sfx2)).depth + 2 ≤ d)
    (hp3_nx : ∀ f ∈ pfx3.map l2Formula, f.hasNoXor = true)
    (hs3_nx : ∀ f ∈ sfx3.map l2Formula, f.hasNoXor = true)
    (hp3_d : ∀ f ∈ pfx3.map l2Formula, f.depth + 2 ≤ d)
    (hs3_d : ∀ f ∈ sfx3.map l2Formula, f.depth + 2 ≤ d)
    (h3A_nx : (l3Formula (pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3) b3Bool).hasNoXor = true)
    (h3B_nx : (l3Formula (pfx3 ++ (pfx2 ++ l1B :: sfx2) :: sfx3) (xor b3Bool hsig)).hasNoXor = true)
    (h3A_d : (l3Formula (pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3) b3Bool).depth ≤ d)
    (h3B_d : (l3Formula (pfx3 ++ (pfx2 ++ l1B :: sfx2) :: sfx3) (xor b3Bool hsig)).depth ≤ d)
    (hb2A_len : (pfx2 ++ l1A :: sfx2).length ≤ L2) (hb2B_len : (pfx2 ++ l1B :: sfx2).length ≤ L2)
    (hb3A_len : (pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3).length ≤ L3)
    (hL1A_sz : (l1Formula l1A).size ≤ S1) (hL1B_sz : (l1Formula l1B).size ≤ S1)
    (hL1B_f_sz : (xorFlat l1B false).size ≤ S1)
    (hL2A_sz : (l2Formula (pfx2 ++ l1A :: sfx2)).size ≤ S2)
    (hL2B_sz : (l2Formula (pfx2 ++ l1B :: sfx2)).size ≤ S2)
    (hL2B_f_sz : (xorFlat ((pfx2 ++ l1B :: sfx2).map l1Formula) false).size ≤ S2)
    (hL2A_sum : AC02Formula.size.sumSize ((pfx2 ++ l1A :: sfx2).map l1Formula) +
      (pfx2 ++ l1A :: sfx2).length ≤ L2 * S1 + L2)
    (hL2B_sum : AC02Formula.size.sumSize ((pfx2 ++ l1B :: sfx2).map l1Formula) +
      (pfx2 ++ l1B :: sfx2).length ≤ L2 * S1 + L2)
    (hL3A_sz : (l3Formula (pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3) b3Bool).size ≤ S3)
    (hL3B_sz : (l3Formula (pfx3 ++ (pfx2 ++ l1B :: sfx2) :: sfx3) (xor b3Bool hsig)).size ≤ S3)
    (hL3A_sum : AC02Formula.size.sumSize ((pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3).map l2Formula) +
      (pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3).length ≤ L3 * S2 + L3)
    (hL3B_sum : AC02Formula.size.sumSize ((pfx3 ++ (pfx2 ++ l1B :: sfx2) :: sfx3).map l2Formula) +
      (pfx3 ++ (pfx2 ++ l1B :: sfx2) :: sfx3).length ≤ L3 * S2 + L3)
    (b : AC0FregeBuilder cnf d maxSz) (iIn : Nat)
    (hiIn : ac0FregeGet (ac0FregeRun [] b.steps) iIn =
      some ⟨Γ₀, [l3Formula (pfx3 ++ (pfx2 ++ l1A :: sfx2) :: sfx3) b3Bool]⟩)
    (o1Fw : BOut b ⟨l1Formula l1A :: Γ₀, [xorFlat l1B (xor true hsig)]⟩ (2 ^ L1 * (5 * L1 + 8) + 2))
    (o1Bw : BOut o1Fw.builder ⟨xorFlat l1B (xor true hsig) :: Γ₀, [l1Formula l1A]⟩
      (2 ^ L1 * (5 * L1 + 8) + 2)) :
    BOut b ⟨Γ₀, [l3Formula (pfx3 ++ (pfx2 ++ l1B :: sfx2) :: sfx3) (xor b3Bool hsig)]⟩
      (2 ^ (2 * L1) * (4 * L1 + 12) + 2 ^ (2 * L2) * (4 * L2 + 12) +
        2 ^ L1 * (32 * L1 + 100) + 2 ^ L2 * (32 * L2 + 100) + 2 ^ L3 * (6 * L3 + 8) + 64) := by
  let b2A := pfx2 ++ l1A :: sfx2
  let b2B := pfx2 ++ l1B :: sfx2
  let b3A := pfx3 ++ b2A :: sfx3
  let b3B := pfx3 ++ b2B :: sfx3
  have ho1F_at := bout_get_mono o1Fw o1Bw.extra o1Bw.steps_eq
  have hmap2A : pfx2.map l1Formula ++ l1Formula l1A :: sfx2.map l1Formula = b2A.map l1Formula := by simp [b2A]
  have hmap2B : pfx2.map l1Formula ++ l1Formula l1B :: sfx2.map l1Formula = b2B.map l1Formula := by simp [b2B]
  have hmap3A : pfx3.map l2Formula ++ l2Formula b2A :: sfx3.map l2Formula = b3A.map l2Formula := by simp [b3A]
  have hmap3B : pfx3.map l2Formula ++ l2Formula b2B :: sfx3.map l2Formula = b3B.map l2Formula := by simp [b3B]
  have hl2_len : (pfx2.map l1Formula).length + 1 + (sfx2.map l1Formula).length = b2A.length := by
    simp only [b2A, List.length_map, List.length_append, List.length_cons]; omega
  have hl2_lenB : (pfx2.map l1Formula).length + 1 + (sfx2.map l1Formula).length = b2B.length := by
    simp only [b2B, List.length_map, List.length_append, List.length_cons]; omega
  have hl3_len : (pfx3.map l2Formula).length + 1 + (sfx3.map l2Formula).length = b3A.length := by
    simp only [b3A, List.length_map, List.length_append, List.length_cons]; omega
  have hl3_lenB : (pfx3.map l2Formula).length + 1 + (sfx3.map l2Formula).length = b3B.length := by
    simp only [b3B, List.length_map, List.length_append, List.length_cons]; omega
  have hl2_le : (pfx2.map l1Formula).length + 1 + (sfx2.map l1Formula).length ≤ L2 := hl2_len ▸ hb2A_len
  have hl3_le : (pfx3.map l2Formula).length + 1 + (sfx3.map l2Formula).length ≤ L3 := hl3_len ▸ hb3A_len
  cases hsig
  · simp only [Bool.xor_false] at h3B_nx h3B_d hL3B_sz ⊢
    have h_l2_sz : (xorFlat (pfx2.map l1Formula ++ l1Formula l1A :: sfx2.map l1Formula) true).size +
        (xorFlat (pfx2.map l1Formula ++ l1Formula l1B :: sfx2.map l1Formula) true).size +
        3 * (AC02Formula.size.sumSize (pfx2.map l1Formula ++ l1Formula l1B :: sfx2.map l1Formula) +
          (pfx2.map l1Formula).length + (sfx2.map l1Formula).length + 1) +
        3 * (AC02Formula.size.sumSize (pfx2.map l1Formula ++ l1Formula l1A :: sfx2.map l1Formula) +
          (pfx2.map l1Formula).length + (sfx2.map l1Formula).length + 1) +
        AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
      rw [hmap2A, hmap2B]; simp only [List.length_map]
      have hl_a : pfx2.length + sfx2.length + 1 = b2A.length := by simp [b2A]; omega
      have hl_b : pfx2.length + sfx2.length + 1 = b2B.length := by simp [b2B]; omega
      have h2A : (xorFlat (b2A.map l1Formula) true).size ≤ S2 := hL2A_sz
      have h2B : (xorFlat (b2B.map l1Formula) true).size ≤ S2 := hL2B_sz
      dsimp only [b2A, b2B] at hl_a hl_b h2A h2B ⊢
      omega
    have o2F := pushXorFlatSubstOne (by omega) (l1Formula l1A) (l1Formula l1B)
      (pfx2.map l1Formula) (sfx2.map l1Formula) Γ₀ true
      h1A_nx h1B_nx hp2_nx hs2_nx hΓ_nx h1A_d h1B_d hp2_d hs2_d hΓ_d h_l2_sz
      o1Bw.builder o1Fw.idx o1Bw.idx ho1F_at o1Bw.valid_get
    have o2B := pushXorFlatSubstOne (by omega) (l1Formula l1B) (l1Formula l1A)
      (pfx2.map l1Formula) (sfx2.map l1Formula) Γ₀ true
      h1B_nx h1A_nx hp2_nx hs2_nx hΓ_nx h1B_d h1A_d hp2_d hs2_d hΓ_d (by omega)
      o2F.builder o1Bw.idx o1Fw.idx
      (BuilderExtends.get ⟨o2F.extra, o2F.steps_eq⟩ o1Bw.valid_get)
      (BuilderExtends.get ⟨o2F.extra, o2F.steps_eq⟩ ho1F_at)
    have ho2F_at : ac0FregeGet (ac0FregeRun [] o2B.builder.steps) o2F.idx =
        some ⟨l2Formula b2A :: Γ₀, [l2Formula b2B]⟩ := by
      have hg := ac0FregeRun_mono_get o2F.builder.steps o2B.extra o2F.idx _
        (by simpa [l2Formula, hmap2A, hmap2B] using o2F.valid_get)
      rw [← o2B.steps_eq] at hg; exact hg
    have h_l3_sz : (xorFlat (pfx3.map l2Formula ++ l2Formula b2A :: sfx3.map l2Formula) b3Bool).size +
        (xorFlat (pfx3.map l2Formula ++ l2Formula b2B :: sfx3.map l2Formula) b3Bool).size +
        3 * (AC02Formula.size.sumSize (pfx3.map l2Formula ++ l2Formula b2B :: sfx3.map l2Formula) +
          (pfx3.map l2Formula).length + (sfx3.map l2Formula).length + 1) +
        3 * (AC02Formula.size.sumSize (pfx3.map l2Formula ++ l2Formula b2A :: sfx3.map l2Formula) +
          (pfx3.map l2Formula).length + (sfx3.map l2Formula).length + 1) +
        AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
      rw [hmap3A, hmap3B]; simp only [List.length_map]
      have hl_a : pfx3.length + sfx3.length + 1 = b3A.length := by simp [b3A]; omega
      have hl_b : pfx3.length + sfx3.length + 1 = b3B.length := by simp [b3B]; omega
      have h3A : (xorFlat (b3A.map l2Formula) b3Bool).size ≤ S3 := hL3A_sz
      have h3B : (xorFlat (b3B.map l2Formula) b3Bool).size ≤ S3 := hL3B_sz
      dsimp only [b3A, b3B, b2A, b2B] at hl_a hl_b h3A h3B ⊢
      omega
    have o3F := pushXorFlatSubstOne (by omega) (l2Formula b2A) (l2Formula b2B)
      (pfx3.map l2Formula) (sfx3.map l2Formula) Γ₀ b3Bool
      h2A_nx h2B_nx hp3_nx hs3_nx hΓ_nx h2A_d h2B_d hp3_d hs3_d hΓ_d h_l3_sz
      o2B.builder o2F.idx o2B.idx ho2F_at (by simpa [l2Formula, hmap2A, hmap2B] using o2B.valid_get)
    have hiIn_at := bout_get_mono0 hiIn (o1Fw.extra ++ o1Bw.extra ++ o2F.extra ++ o2B.extra ++ o3F.extra) (by
      rw [o3F.steps_eq, o2B.steps_eq, o2F.steps_eq, o1Bw.steps_eq, o1Fw.steps_eq]
      simp only [List.append_assoc])
    let o3F_clean : BOut o2B.builder ⟨l3Formula b3A b3Bool :: Γ₀, [l3Formula b3B b3Bool]⟩
        (2 ^ L3 * (6 * L3 + 8) + 2) :=
      ⟨o3F.builder, o3F.idx, o3F.extra, o3F.steps_eq,
        Nat.le_trans o3F.extra_le (by have := pow_mul_mono_8 (k := 6) hl3_le; omega),
        by simpa [l3Formula, hmap3A, hmap3B] using o3F.valid_get⟩
    have oL3 := pushTreeSubstFinishL3 Γ₀ (l3Formula b3A b3Bool) (l3Formula b3B b3Bool)
      hΓ_nx h3A_nx h3B_nx hΓ_d h3A_d h3B_d
      (by have h3A : (l3Formula b3A b3Bool).size ≤ S3 := hL3A_sz
          have h3B : (l3Formula b3B b3Bool).size ≤ S3 := hL3B_sz
          omega)
      o3F_clean iIn hiIn_at
    have ho2_bd : 2 ^ ((pfx2.map l1Formula).length + 1 + (sfx2.map l1Formula).length) *
        (6 * ((pfx2.map l1Formula).length + 1 + (sfx2.map l1Formula).length) + 8) + 2 ≤
        2 ^ L2 * (6 * L2 + 8) + 2 := by
      have := pow_mul_mono_8 (k := 6) hl2_le; omega
    let h_step := ((((((o1Fw.seqStep o1Bw).seqStep (o2F.weakenBound ho2_bd)).seqStep
      (o2B.weakenBound ho2_bd)).seqStep o3F_clean).seqStep oL3))
    have h2_1 : 2 * (2 ^ L1 * (5 * L1 + 8)) ≤ 2 ^ L1 * (32 * L1 + 100) := by
      have hsum : 2 * (2 ^ L1 * (5 * L1 + 8)) = 2 ^ L1 * (10 * L1 + 16) := by ring
      rw [hsum]; exact Nat.mul_le_mul_left _ (by omega)
    have h2_2 : 2 * (2 ^ L2 * (6 * L2 + 8)) ≤ 2 ^ L2 * (32 * L2 + 100) := mul2_pow_bound_32 L2
    exact h_step.weakenBound (by omega)
  · simp only [Bool.xor_true] at h3B_nx h3B_d hL3B_sz ⊢
    have h_d1_sz : (l1Formula l1A).size + 2 * ((xorFlat l1B true).size + (xorFlat l1B false).size) +
        4 * (AC02Formula.size.sumSize l1B + l1B.length) + AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
      have hsum : AC02Formula.size.sumSize l1B + l1B.length ≤ 2 * L1 := by
        have := sumSize_atoms_eq_len l1B fun f hf => (hl1B_at f hf).2.2; omega
      have h1Bt : (xorFlat l1B true).size ≤ S1 := hL1B_sz
      omega
    have o1D := pushXorFlatDualFromEquiv (by omega) (l1Formula l1A) l1B true Γ₀
      h1A_nx (fun f hf => (hl1B_at f hf).1) hΓ_nx (by omega)
      (fun f hf => by rw [(hl1B_at f hf).2.1]; omega) hΓ_d h_d1_sz
      o1Bw.builder o1Fw.idx o1Bw.idx ho1F_at o1Bw.valid_get
    have o1Ds := pushStruct (l1Formula l1A :: l1Formula l1B :: Γ₀) [] (l1Formula l1B :: l1Formula l1A :: Γ₀) []
      (fun _ hz => by
        rcases List.mem_cons.mp hz with rfl | h1
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))
      forall_nil (forall_cons2 h1B_nx h1A_nx hΓ_nx) forall_nil
      (forall_cons2 (by omega) (by omega) hΓ_d) forall_nil
      (by dsimp only [AC02Formula.size.sumSize]; omega)
      o1D.builder o1D.iNeg o1D.valid_neg
    have o1Dd := pushStruct Γ₀ [l1Formula l1A, l1Formula l1B] Γ₀ [l1Formula l1B, l1Formula l1A]
      (fun _ h => h)
      (fun _ hz => by
        rcases mem_pair hz with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      hΓ_nx (forall_pair h1B_nx h1A_nx) hΓ_d (forall_pair (by omega) (by omega))
      (by dsimp only [AC02Formula.size.sumSize]; omega)
      o1Ds.builder o1D.iDisj (BuilderExtends.get ⟨o1Ds.extra, o1Ds.steps_eq⟩ o1D.valid_disj)
    have h_l2_flip_sz : (xorFlat (pfx2.map l1Formula ++ l1Formula l1A :: sfx2.map l1Formula) true).size +
        (xorFlat (pfx2.map l1Formula ++ l1Formula l1B :: sfx2.map l1Formula) false).size +
        3 * (AC02Formula.size.sumSize (pfx2.map l1Formula ++ l1Formula l1B :: sfx2.map l1Formula) +
          (pfx2.map l1Formula).length + (sfx2.map l1Formula).length + 1) +
        3 * (AC02Formula.size.sumSize (pfx2.map l1Formula ++ l1Formula l1A :: sfx2.map l1Formula) +
          (pfx2.map l1Formula).length + (sfx2.map l1Formula).length + 1) +
        AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
      rw [hmap2A, hmap2B]; simp only [List.length_map]
      have hl_a : pfx2.length + sfx2.length + 1 = b2A.length := by simp [b2A]; omega
      have hl_b : pfx2.length + sfx2.length + 1 = b2B.length := by simp [b2B]; omega
      have h2A : (xorFlat (b2A.map l1Formula) true).size ≤ S2 := hL2A_sz
      have h2B : (xorFlat (b2B.map l1Formula) false).size ≤ S2 := hL2B_f_sz
      dsimp only [b2A, b2B] at hl_a hl_b h2A h2B ⊢
      omega
    have ho1D_neg_at := bout_get_mono0 o1D.valid_neg (o1Ds.extra ++ o1Dd.extra) (by
      rw [o1Dd.steps_eq, o1Ds.steps_eq]; simp only [List.append_assoc])
    have ho1D_disj_at := bout_get_mono0 o1D.valid_disj (o1Ds.extra ++ o1Dd.extra) (by
      rw [o1Dd.steps_eq, o1Ds.steps_eq]; simp only [List.append_assoc])
    have ho1Ds_at := bout_get_mono o1Ds o1Dd.extra o1Dd.steps_eq
    have o2F := pushXorFlatFlipOne (by omega) (l1Formula l1A) (l1Formula l1B)
      (pfx2.map l1Formula) (sfx2.map l1Formula) Γ₀ true
      h1A_nx h1B_nx hp2_nx hs2_nx hΓ_nx h1A_d h1B_d hp2_d hs2_d hΓ_d h_l2_flip_sz
      o1Dd.builder o1D.iNeg o1D.iDisj ho1D_neg_at ho1D_disj_at
    have o2B := pushXorFlatFlipOne (by omega) (l1Formula l1B) (l1Formula l1A)
      (pfx2.map l1Formula) (sfx2.map l1Formula) Γ₀ false
      h1B_nx h1A_nx hp2_nx hs2_nx hΓ_nx h1B_d h1A_d hp2_d hs2_d hΓ_d
      (by simp only [Bool.not_false]; omega)
      o2F.builder o1Ds.idx o1Dd.idx
      (BuilderExtends.get ⟨o2F.extra, o2F.steps_eq⟩ ho1Ds_at)
      (BuilderExtends.get ⟨o2F.extra, o2F.steps_eq⟩ o1Dd.valid_get)
    have ho2F_at : ac0FregeGet (ac0FregeRun [] o2B.builder.steps) o2F.idx =
        some ⟨l2Formula b2A :: Γ₀, [xorFlat (b2B.map l1Formula) false]⟩ := by
      have hg := ac0FregeRun_mono_get o2F.builder.steps o2B.extra o2F.idx _
        (by simpa [l2Formula, hmap2A, hmap2B] using o2F.valid_get)
      rw [← o2B.steps_eq] at hg; exact hg
    have ho2B_at : ac0FregeGet (ac0FregeRun [] o2B.builder.steps) o2B.idx =
        some ⟨xorFlat (b2B.map l1Formula) false :: Γ₀, [l2Formula b2A]⟩ := by
      simpa [l2Formula, hmap2A, hmap2B] using o2B.valid_get
    have h_d2_sz : (l2Formula b2A).size +
        2 * ((xorFlat (b2B.map l1Formula) true).size + (xorFlat (b2B.map l1Formula) false).size) +
        4 * (AC02Formula.size.sumSize (b2B.map l1Formula) + (b2B.map l1Formula).length) +
        AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
      rw [List.length_map]
      have h2A : (l2Formula b2A).size ≤ S2 := hL2A_sz
      have h2B_t : (xorFlat (b2B.map l1Formula) true).size ≤ S2 := hL2B_sz
      have h2B_f : (xorFlat (b2B.map l1Formula) false).size ≤ S2 := hL2B_f_sz
      dsimp only [b2A, b2B] at h2A h2B_t h2B_f ⊢
      omega
    have o2D := pushXorFlatDualFromEquiv (by omega) (l2Formula b2A) (b2B.map l1Formula) true Γ₀
      h2A_nx (fun f hf => by
        obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
        exact l1Formula_hasNoXor l1 fun g hg => (hb2B_at l1 hl1 g hg).1)
      hΓ_nx (by dsimp only [b2A]; omega)
      (fun f hf => by
        obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
        have := l1Formula_depth_le l1 fun g hg => (hb2B_at l1 hl1 g hg).2.1
        omega)
      hΓ_d h_d2_sz o2B.builder o2F.idx o2B.idx ho2F_at ho2B_at
    have h_l3_flip_sz : (xorFlat (pfx3.map l2Formula ++ l2Formula b2A :: sfx3.map l2Formula) b3Bool).size +
        (xorFlat (pfx3.map l2Formula ++ l2Formula b2B :: sfx3.map l2Formula) (!b3Bool)).size +
        3 * (AC02Formula.size.sumSize (pfx3.map l2Formula ++ l2Formula b2B :: sfx3.map l2Formula) +
          (pfx3.map l2Formula).length + (sfx3.map l2Formula).length + 1) +
        3 * (AC02Formula.size.sumSize (pfx3.map l2Formula ++ l2Formula b2A :: sfx3.map l2Formula) +
          (pfx3.map l2Formula).length + (sfx3.map l2Formula).length + 1) +
        AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
      rw [hmap3A, hmap3B]; simp only [List.length_map]
      have hl_a : pfx3.length + sfx3.length + 1 = b3A.length := by simp [b3A]; omega
      have hl_b : pfx3.length + sfx3.length + 1 = b3B.length := by simp [b3B]; omega
      have h3A : (xorFlat (b3A.map l2Formula) b3Bool).size ≤ S3 := hL3A_sz
      have h3B : (xorFlat (b3B.map l2Formula) (!b3Bool)).size ≤ S3 := hL3B_sz
      dsimp only [b3A, b3B, b2A, b2B] at hl_a hl_b h3A h3B ⊢
      omega
    have o3F := pushXorFlatFlipOne (by omega) (l2Formula b2A) (l2Formula b2B)
      (pfx3.map l2Formula) (sfx3.map l2Formula) Γ₀ b3Bool
      h2A_nx h2B_nx hp3_nx hs3_nx hΓ_nx h2A_d h2B_d hp3_d hs3_d hΓ_d h_l3_flip_sz
      o2D.builder o2D.iNeg o2D.iDisj o2D.valid_neg o2D.valid_disj
    have hiIn_at := bout_get_mono0 hiIn
      (o1Fw.extra ++ o1Bw.extra ++ o1D.extra ++ o1Ds.extra ++ o1Dd.extra ++
        o2F.extra ++ o2B.extra ++ o2D.extra ++ o3F.extra) (by
      rw [o3F.steps_eq, o2D.steps_eq, o2B.steps_eq, o2F.steps_eq,
        o1Dd.steps_eq, o1Ds.steps_eq, o1D.steps_eq, o1Bw.steps_eq, o1Fw.steps_eq]
      simp only [List.append_assoc])
    let o3F_clean : BOut o2D.builder ⟨l3Formula b3A b3Bool :: Γ₀, [l3Formula b3B (!b3Bool)]⟩
        (2 ^ ((pfx3.map l2Formula).length + 1 + (sfx3.map l2Formula).length) *
          (5 * ((pfx3.map l2Formula).length + 1 + (sfx3.map l2Formula).length) + 8) + 2) :=
      ⟨o3F.builder, o3F.idx, o3F.extra, o3F.steps_eq, o3F.extra_le, by
        simpa [l3Formula, hmap3A, hmap3B] using o3F.valid_get⟩
    have oL3 := pushTreeSubstFinishL3 Γ₀ (l3Formula b3A b3Bool) (l3Formula b3B (!b3Bool))
      hΓ_nx h3A_nx h3B_nx hΓ_d h3A_d h3B_d
      (by have h3A : (l3Formula b3A b3Bool).size ≤ S3 := hL3A_sz
          have h3B : (l3Formula b3B (!b3Bool)).size ≤ S3 := hL3B_sz
          omega)
      o3F_clean iIn hiIn_at
    let h_step := (((((((((o1Fw.seqStep o1Bw).seqStep o1D.toBOutNeg).seqStep o1Ds).seqStep o1Dd).seqStep
      o2F).seqStep o2B).seqStep o2D.toBOutNeg).seqStep o3F_clean).seqStep oL3)
    have h_m1d1 := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 * l1B.length ≤ 2 * L1))
      (by omega : 4 * l1B.length + 12 ≤ 4 * L1 + 12)
    have h_m1d2 := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hl1B_len)
      (by omega : 16 * l1B.length + 64 ≤ 16 * L1 + 64)
    have h_m2 := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hl2_le)
      (by omega : 5 * ((pfx2.map l1Formula).length + 1 + (sfx2.map l1Formula).length) + 8 ≤ 5 * L2 + 8)
    have h_len2B : (b2B.map l1Formula).length ≤ L2 := by rw [List.length_map]; exact hb2B_len
    have h_m2d1 := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_left 2 h_len2B))
      (by omega : 4 * (b2B.map l1Formula).length + 12 ≤ 4 * L2 + 12)
    have h_m2d2 := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos h_len2B)
      (by omega : 16 * (b2B.map l1Formula).length + 64 ≤ 16 * L2 + 64)
    have h_m3 := Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos hl3_le)
      (by omega : 5 * ((pfx3.map l2Formula).length + 1 + (sfx3.map l2Formula).length) + 8 ≤ 5 * L3 + 8)
    have h_len_sum : h_step.extra.length =
        o1Fw.extra.length + o1Bw.extra.length + o1D.toBOutNeg.extra.length + o1Ds.extra.length +
          o1Dd.extra.length + o2F.extra.length + o2B.extra.length + o2D.toBOutNeg.extra.length +
          o3F_clean.extra.length + oL3.extra.length := by
      dsimp only [h_step, BOut.seqStep]; simp only [List.length_append]
    have h_bd : h_step.extra.length ≤
        2 ^ (2 * L1) * (4 * L1 + 12) + 2 ^ (2 * L2) * (4 * L2 + 12) +
          2 ^ L1 * (32 * L1 + 100) + 2 ^ L2 * (32 * L2 + 100) + 2 ^ L3 * (6 * L3 + 8) + 64 :=
      Nat.le_trans (Nat.le_of_eq h_len_sum) (stepBound_caseTrue_exact L1 L2 L3
        o1Fw.extra.length o1Bw.extra.length o1D.toBOutNeg.extra.length o1Ds.extra.length o1Dd.extra.length
        o2F.extra.length o2B.extra.length o2D.toBOutNeg.extra.length o3F_clean.extra.length oL3.extra.length
        o1Fw.extra_le o1Bw.extra_le
        (Nat.le_trans o1D.toBOutNeg.extra_le (by have := o1D.extra_le; omega))
        o1Ds.extra_le o1Dd.extra_le
        (Nat.le_trans o2F.extra_le (by omega))
        (Nat.le_trans o2B.extra_le (by omega))
        (Nat.le_trans o2D.toBOutNeg.extra_le (by have := o2D.extra_le; omega))
        (Nat.le_trans o3F_clean.extra_le (by omega))
        oL3.extra_le)
    exact ⟨h_step.builder, h_step.idx, h_step.extra, h_step.steps_eq, h_bd, h_step.valid_get⟩

private def pushTreeSubstStep {n : Nat} {cnf : CNF n} {d maxSz L1 L2 L3 : Nat}

    (hd6 : 6 ≤ d) (e : Fin n) (hsig : Bool)
    (pfx3 sfx3 : List (List (List (AC02Formula n))))
    (pfx2 sfx2 : List (List (AC02Formula n)))
    (pfx1 sfx1 : List (AC02Formula n))
    (b3Bool : Bool)
    (hb3_len : (pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3).length ≤ L3)
    (hb2_len : ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3, b2.length ≤ L2)
    (hb1_len : ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3,
      ∀ l1 ∈ b2, l1.length ≤ L1)
    (hatom : ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3,
      ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1)
    (hsz_max : 16 * (2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      L3 + 1) + 2) + 16 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iIn : Nat)
    (hiIn : ac0FregeGet (ac0FregeRun [] b.steps) iIn =
      some ⟨[if hsig then .var e else .neg (.var e)],
        [l3Formula (pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3) b3Bool]⟩) :
    BOut b ⟨[if hsig then .var e else .neg (.var e)],
        [l3Formula (pfx3 ++ (pfx2 ++ (pfx1 ++ .const false :: sfx1) :: sfx2) :: sfx3)
          (xor b3Bool hsig)]⟩
      (2 ^ (2 * L1) * (4 * L1 + 12) + 2 ^ (2 * L2) * (4 * L2 + 12) +
        2 ^ L1 * (32 * L1 + 100) + 2 ^ L2 * (32 * L2 + 100) +
        2 ^ L3 * (6 * L3 + 8) + 64) := by
  let litE := if hsig then AC02Formula.var e else AC02Formula.neg (.var e)
  let Γ₀ := [litE]
  let l1A := pfx1 ++ .var e :: sfx1
  let l1B := pfx1 ++ .const false :: sfx1
  let b2A := pfx2 ++ l1A :: sfx2
  let b2B := pfx2 ++ l1B :: sfx2
  let b3A := pfx3 ++ b2A :: sfx3
  let b3B := pfx3 ++ b2B :: sfx3
  let S1 := 2 ^ L1 * (2 * L1 + 2) + 2
  let S2 := 2 ^ L2 * (L2 * S1 + L2 + 1) + 2
  let S3 := 2 ^ L3 * (L3 * S2 + L3 + 1) + 2
  have h1_S1 : L1 ≤ S1 := by
    have hp : 1 ≤ 2 ^ L1 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S1]
    exact Nat.le_trans (by omega : L1 ≤ 2 * L1 + 2)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2))
  have h2_S2 : L2 * S1 + L2 + 1 ≤ S2 := by
    have hp : 1 ≤ 2 ^ L2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S2]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have h3_S3 : L3 * S2 + L3 + 1 ≤ S3 := by
    have hp : 1 ≤ 2 ^ L3 := Nat.one_le_pow _ _ (by omega)
    dsimp only [S3]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hp) (Nat.le_add_right _ 2)
  have hS_max : 16 * S3 + 16 * S2 + 16 * S1 + 100 ≤ maxSz := hsz_max
  have hl1A_len : l1A.length ≤ L1 :=
    hb1_len b2A (List.mem_append_right _ List.mem_cons_self) l1A (List.mem_append_right _ List.mem_cons_self)
  have hl1B_len : l1B.length ≤ L1 := by
    have hlen : l1B.length = l1A.length := by simp [l1A, l1B]
    omega
  have hb2A_len : b2A.length ≤ L2 := hb2_len b2A (List.mem_append_right _ List.mem_cons_self)
  have hb2B_len : b2B.length ≤ L2 := by
    have hlen : b2B.length = b2A.length := by simp [b2A, b2B]
    omega
  have hb3A_len : b3A.length ≤ L3 := hb3_len
  have hb3B_len : b3B.length ≤ L3 := by
    have hlen : b3B.length = b3A.length := by simp [b3A, b3B]
    omega
  have hp1_nx : ∀ f ∈ pfx1, f.hasNoXor = true := fun f hf =>
    (hatom b2A (List.mem_append_right _ List.mem_cons_self) l1A
      (List.mem_append_right _ List.mem_cons_self) f (List.mem_append_left _ hf)).1
  have hs1_nx : ∀ f ∈ sfx1, f.hasNoXor = true := fun f hf =>
    (hatom b2A (List.mem_append_right _ List.mem_cons_self) l1A
      (List.mem_append_right _ List.mem_cons_self) f (List.mem_append_right _ (List.mem_cons_of_mem _ hf))).1
  have hp1_d0 : ∀ f ∈ pfx1, f.depth = 0 := fun f hf =>
    (hatom b2A (List.mem_append_right _ List.mem_cons_self) l1A
      (List.mem_append_right _ List.mem_cons_self) f (List.mem_append_left _ hf)).2.1
  have hs1_d0 : ∀ f ∈ sfx1, f.depth = 0 := fun f hf =>
    (hatom b2A (List.mem_append_right _ List.mem_cons_self) l1A
      (List.mem_append_right _ List.mem_cons_self) f (List.mem_append_right _ (List.mem_cons_of_mem _ hf))).2.1
  have hl1A_at : ∀ f ∈ l1A, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 :=
    hatom b2A (List.mem_append_right _ List.mem_cons_self) l1A (List.mem_append_right _ List.mem_cons_self)
  have hl1B_at : ∀ f ∈ l1B, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 :=
    forall_insert_mid (fun f hf => hl1A_at f (List.mem_append_left _ hf)) ⟨rfl, rfl, rfl⟩
      (fun f hf => hl1A_at f (List.mem_append_right _ (List.mem_cons_of_mem _ hf)))
  have hb2A_at : ∀ l1 ∈ b2A, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 :=
    hatom b2A (List.mem_append_right _ List.mem_cons_self)
  have hb2B_at : ∀ l1 ∈ b2B, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 :=
    forall_insert_mid (fun l1 hl1 => hb2A_at l1 (List.mem_append_left _ hl1)) hl1B_at
      (fun l1 hl1 => hb2A_at l1 (List.mem_append_right _ (List.mem_cons_of_mem _ hl1)))
  have hb2A_l1len : ∀ l1 ∈ b2A, l1.length ≤ L1 :=
    hb1_len b2A (List.mem_append_right _ List.mem_cons_self)
  have hb2B_l1len : ∀ l1 ∈ b2B, l1.length ≤ L1 :=
    forall_insert_mid (fun l1 hl1 => hb2A_l1len l1 (List.mem_append_left _ hl1)) hl1B_len
      (fun l1 hl1 => hb2A_l1len l1 (List.mem_append_right _ (List.mem_cons_of_mem _ hl1)))
  have hb3A_l1len : ∀ b2 ∈ b3A, ∀ l1 ∈ b2, l1.length ≤ L1 := hb1_len
  have hb3B_l1len : ∀ b2 ∈ b3B, ∀ l1 ∈ b2, l1.length ≤ L1 :=
    forall_insert_mid (fun b2 hb2 => hb3A_l1len b2 (List.mem_append_left _ hb2)) hb2B_l1len
      (fun b2 hb2 => hb3A_l1len b2 (List.mem_append_right _ (List.mem_cons_of_mem _ hb2)))
  have hb3A_l2len : ∀ b2 ∈ b3A, b2.length ≤ L2 := hb2_len
  have hb3B_l2len : ∀ b2 ∈ b3B, b2.length ≤ L2 :=
    forall_insert_mid (fun b2 hb2 => hb3A_l2len b2 (List.mem_append_left _ hb2)) hb2B_len
      (fun b2 hb2 => hb3A_l2len b2 (List.mem_append_right _ (List.mem_cons_of_mem _ hb2)))
  have hb3A_at : ∀ b2 ∈ b3A, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := hatom
  have hb3B_at : ∀ b2 ∈ b3B, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 :=
    forall_insert_mid (fun b2 hb2 => hb3A_at b2 (List.mem_append_left _ hb2)) hb2B_at
      (fun b2 hb2 => hb3A_at b2 (List.mem_append_right _ (List.mem_cons_of_mem _ hb2)))
  have hΓ_nx : ∀ x ∈ Γ₀, x.hasNoXor = true := fun x hx => by
    rcases List.mem_singleton.mp hx; dsimp only [litE]; cases hsig <;> rfl
  have hΓ_d : ∀ x ∈ Γ₀, x.depth ≤ d := fun x hx => by
    rcases List.mem_singleton.mp hx; dsimp only [litE]; cases hsig <;> simp [AC02Formula.depth]
  have hΓ_sz : AC02Formula.size.sumSize Γ₀ ≤ 2 := by
    dsimp only [Γ₀, litE, AC02Formula.size.sumSize]; cases hsig <;> simp [AC02Formula.size]
  have hL1A_sz : (l1Formula l1A).size ≤ S1 :=
    l1Formula_size_le l1A hl1A_len fun f hf => (hl1A_at f hf).2.2
  have hL1B_sz : (l1Formula l1B).size ≤ S1 :=
    l1Formula_size_le l1B hl1B_len fun f hf => (hl1B_at f hf).2.2
  have hL1B_f_sz : (xorFlat l1B false).size ≤ S1 := by
    have h1 := xorFlat_size_le l1B false
    have hs := sumSize_atoms_eq_len l1B fun f hf => (hl1B_at f hf).2.2
    have hp : 2 ^ l1B.length ≤ 2 ^ L1 := Nat.pow_le_pow_right Nat.two_pos hl1B_len
    have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize l1B + l1B.length + 1 ≤ 2 * L1 + 2)
    dsimp only [S1]; omega
  have hL2A_sz : (l2Formula b2A).size ≤ S2 :=
    l2Formula_size_le b2A hb2A_len hb2A_l1len fun l1 hl1 f hf => (hb2A_at l1 hl1 f hf).2.2
  have hL2B_sz : (l2Formula b2B).size ≤ S2 :=
    l2Formula_size_le b2B hb2B_len hb2B_l1len fun l1 hl1 f hf => (hb2B_at l1 hl1 f hf).2.2
  have hL2B_f_sz : (xorFlat (b2B.map l1Formula) false).size ≤ S2 := by
    have h1 := xorFlat_size_le (b2B.map l1Formula) false
    have hs := sumSize_map_le l1Formula S1 b2B fun l1 hl1 =>
      l1Formula_size_le l1 (hb2B_l1len l1 hl1) fun f hf => (hb2B_at l1 hl1 f hf).2.2
    have hml : (b2B.map l1Formula).length = b2B.length := by simp
    have hp : 2 ^ b2B.length ≤ 2 ^ L2 := Nat.pow_le_pow_right Nat.two_pos hb2B_len
    have hmul_b : b2B.length * S1 ≤ L2 * S1 := Nat.mul_le_mul_right S1 hb2B_len
    have hm := Nat.mul_le_mul hp (by omega : AC02Formula.size.sumSize (b2B.map l1Formula) + b2B.length + 1 ≤
      L2 * S1 + L2 + 1)
    rw [hml] at h1; dsimp only [S2]; omega
  have hL3A_sz : (l3Formula b3A b3Bool).size ≤ S3 :=
    l3Formula_size_le b3A b3Bool hb3A_len hb3A_l2len hb3A_l1len
      fun b2 hb2 l1 hl1 f hf => (hb3A_at b2 hb2 l1 hl1 f hf).2.2
  have hL3B_sz : (l3Formula b3B (xor b3Bool hsig)).size ≤ S3 :=
    l3Formula_size_le b3B (xor b3Bool hsig) hb3B_len hb3B_l2len hb3B_l1len
      fun b2 hb2 l1 hl1 f hf => (hb3B_at b2 hb2 l1 hl1 f hf).2.2
  have h1A_nx : (l1Formula l1A).hasNoXor = true := l1Formula_hasNoXor l1A fun f hf => (hl1A_at f hf).1
  have h1B_nx : (l1Formula l1B).hasNoXor = true := l1Formula_hasNoXor l1B fun f hf => (hl1B_at f hf).1
  have h1A_d : (l1Formula l1A).depth + 2 ≤ d := by
    have := l1Formula_depth_le l1A fun f hf => (hl1A_at f hf).2.1; omega
  have h1B_d : (l1Formula l1B).depth + 2 ≤ d := by
    have := l1Formula_depth_le l1B fun f hf => (hl1B_at f hf).2.1; omega
  have h2A_nx : (l2Formula b2A).hasNoXor = true := l2Formula_hasNoXor b2A fun l1 hl1 f hf => (hb2A_at l1 hl1 f hf).1
  have h2B_nx : (l2Formula b2B).hasNoXor = true := l2Formula_hasNoXor b2B fun l1 hl1 f hf => (hb2B_at l1 hl1 f hf).1
  have h2A_d : (l2Formula b2A).depth + 2 ≤ d := by
    have := l2Formula_depth_le b2A fun l1 hl1 f hf => (hb2A_at l1 hl1 f hf).2.1; omega
  have h2B_d : (l2Formula b2B).depth + 2 ≤ d := by
    have := l2Formula_depth_le b2B fun l1 hl1 f hf => (hb2B_at l1 hl1 f hf).2.1; omega
  have h3B_d : (l3Formula b3B (xor b3Bool hsig)).depth ≤ d := by
    have := l3Formula_depth_le b3B (xor b3Bool hsig) fun b2 hb2 l1 hl1 f hf => (hb3B_at b2 hb2 l1 hl1 f hf).2.1
    omega
  have hp2_nx : ∀ f ∈ pfx2.map l1Formula, f.hasNoXor = true := fun f hf => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
    exact l1Formula_hasNoXor l1 fun g hg => (hb2A_at l1 (List.mem_append_left _ hl1) g hg).1
  have hs2_nx : ∀ f ∈ sfx2.map l1Formula, f.hasNoXor = true := fun f hf => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
    exact l1Formula_hasNoXor l1 fun g hg =>
      (hb2A_at l1 (List.mem_append_right _ (List.mem_cons_of_mem _ hl1)) g hg).1
  have hp2_d : ∀ f ∈ pfx2.map l1Formula, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
    have := l1Formula_depth_le l1 fun g hg => (hb2A_at l1 (List.mem_append_left _ hl1) g hg).2.1
    omega
  have hs2_d : ∀ f ∈ sfx2.map l1Formula, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hf
    have := l1Formula_depth_le l1 fun g hg =>
      (hb2A_at l1 (List.mem_append_right _ (List.mem_cons_of_mem _ hl1)) g hg).2.1
    omega
  have hp3_nx : ∀ f ∈ pfx3.map l2Formula, f.hasNoXor = true := fun f hf => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hf
    exact l2Formula_hasNoXor b2 fun l1 hl1 g hg => (hb3A_at b2 (List.mem_append_left _ hb2) l1 hl1 g hg).1
  have hs3_nx : ∀ f ∈ sfx3.map l2Formula, f.hasNoXor = true := fun f hf => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hf
    exact l2Formula_hasNoXor b2 fun l1 hl1 g hg =>
      (hb3A_at b2 (List.mem_append_right _ (List.mem_cons_of_mem _ hb2)) l1 hl1 g hg).1
  have hp3_d : ∀ f ∈ pfx3.map l2Formula, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hf
    have := l2Formula_depth_le b2 fun l1 hl1 g hg => (hb3A_at b2 (List.mem_append_left _ hb2) l1 hl1 g hg).2.1
    omega
  have hs3_d : ∀ f ∈ sfx3.map l2Formula, f.depth + 2 ≤ d := fun f hf => by
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp hf
    have := l2Formula_depth_le b2 fun l1 hl1 g hg =>
      (hb3A_at b2 (List.mem_append_right _ (List.mem_cons_of_mem _ hb2)) l1 hl1 g hg).2.1
    omega
  have hL1sum : AC02Formula.size.sumSize l1A + pfx1.length + sfx1.length + 3 ≤ 3 * L1 + 3 := by
    have h1 := sumSize_atoms_eq_len l1A fun f hf => (hl1A_at f hf).2.2
    have h2 : pfx1.length + sfx1.length ≤ l1A.length := by simp [l1A]
    omega
  have hL2A_sum : AC02Formula.size.sumSize (b2A.map l1Formula) + b2A.length ≤ L2 * S1 + L2 := by
    have h1 := sumSize_map_le l1Formula S1 b2A fun l1 hl1 =>
      l1Formula_size_le l1 (hb2A_l1len l1 hl1) fun f hf => (hb2A_at l1 hl1 f hf).2.2
    have h2 : b2A.length * S1 ≤ L2 * S1 := Nat.mul_le_mul_right S1 hb2A_len
    omega
  have hL2B_sum : AC02Formula.size.sumSize (b2B.map l1Formula) + b2B.length ≤ L2 * S1 + L2 := by
    have h1 := sumSize_map_le l1Formula S1 b2B fun l1 hl1 =>
      l1Formula_size_le l1 (hb2B_l1len l1 hl1) fun f hf => (hb2B_at l1 hl1 f hf).2.2
    have h2 : b2B.length * S1 ≤ L2 * S1 := Nat.mul_le_mul_right S1 hb2B_len
    omega
  have hL3A_sum : AC02Formula.size.sumSize (b3A.map l2Formula) + b3A.length ≤ L3 * S2 + L3 := by
    have h1 := sumSize_map_le l2Formula S2 b3A fun b2 hb2 =>
      l2Formula_size_le b2 (hb3A_l2len b2 hb2) (hb3A_l1len b2 hb2) fun l1 hl1 f hf =>
        (hb3A_at b2 hb2 l1 hl1 f hf).2.2
    have h2 : b3A.length * S2 ≤ L3 * S2 := Nat.mul_le_mul_right S2 hb3A_len
    omega
  have hL3B_sum : AC02Formula.size.sumSize (b3B.map l2Formula) + b3B.length ≤ L3 * S2 + L3 := by
    have h1 := sumSize_map_le l2Formula S2 b3B fun b2 hb2 =>
      l2Formula_size_le b2 (hb3B_l2len b2 hb2) (hb3B_l1len b2 hb2) fun l1 hl1 f hf =>
        (hb3B_at b2 hb2 l1 hl1 f hf).2.2
    have h2 : b3B.length * S2 ≤ L3 * S2 := Nat.mul_le_mul_right S2 hb3B_len
    omega
  have h_l1_sz : (xorFlat l1A true).size + (xorFlat l1B (xor true hsig)).size +
      3 * (AC02Formula.size.sumSize l1A + pfx1.length + sfx1.length + 3) +
      AC02Formula.size.sumSize Γ₀ + 20 ≤ maxSz := by
    have hb : (xorFlat l1B (xor true hsig)).size ≤ S1 := by
      cases hsig
      · exact hL1B_sz
      · exact hL1B_f_sz
    have ha : (xorFlat l1A true).size ≤ S1 := hL1A_sz
    omega
  have o1F := pushXorFlatSubstAtL1 (by omega) e hsig pfx1 sfx1 Γ₀ true List.mem_cons_self
    hp1_nx hs1_nx hΓ_nx (fun f hf => by rw [hp1_d0 f hf]; omega) (fun f hf => by rw [hs1_d0 f hf]; omega)
    hΓ_d h_l1_sz b
  have o1B := pushXorFlatSubstAtL1Bwd (by omega) e hsig pfx1 sfx1 Γ₀ true List.mem_cons_self
    hp1_nx hs1_nx hΓ_nx (fun f hf => by rw [hp1_d0 f hf]; omega) (fun f hf => by rw [hs1_d0 f hf]; omega)
    hΓ_d h_l1_sz o1F.builder
  have ho1F_at : ac0FregeGet (ac0FregeRun [] o1B.builder.steps) o1F.idx =
      some ⟨xorFlat l1A true :: Γ₀, [xorFlat l1B (xor true hsig)]⟩ := by
    have hg := ac0FregeRun_mono_get o1F.builder.steps o1B.extra o1F.idx _ o1F.valid_get
    rw [← o1B.steps_eq] at hg; exact hg
  have hl1_len_sum : pfx1.length + 1 + sfx1.length ≤ L1 := by
    have h : pfx1.length + 1 + sfx1.length = l1A.length := by simp [l1A]; omega
    omega
  have ho1_bd : 2 ^ (pfx1.length + 1 + sfx1.length) * (5 * (pfx1.length + 1 + sfx1.length) + 8) + 2 ≤
      2 ^ L1 * (5 * L1 + 8) + 2 := by
    have := pow_mul_mono_8 (k := 5) hl1_len_sum; omega
  have h3A_nx : (l3Formula b3A b3Bool).hasNoXor = true :=
    l3Formula_hasNoXor _ _ fun b2 hb2 l1 hl1 f hf => (hb3A_at b2 hb2 l1 hl1 f hf).1
  have h3B_nx : (l3Formula b3B (xor b3Bool hsig)).hasNoXor = true :=
    l3Formula_hasNoXor _ _ fun b2 hb2 l1 hl1 f hf => (hb3B_at b2 hb2 l1 hl1 f hf).1
  have h3A_d : (l3Formula b3A b3Bool).depth ≤ d := by
    have := l3Formula_depth_le b3A b3Bool fun b2 hb2 l1 hl1 f hf => (hb3A_at b2 hb2 l1 hl1 f hf).2.1
    omega
  let o1Fw : BOut b ⟨l1Formula l1A :: Γ₀, [xorFlat l1B (xor true hsig)]⟩ (2 ^ L1 * (5 * L1 + 8) + 2) :=
    ⟨o1F.builder, o1F.idx, o1F.extra, o1F.steps_eq, Nat.le_trans o1F.extra_le ho1_bd,
      by dsimp only [l1Formula]; exact o1F.valid_get⟩
  let o1Bw : BOut o1Fw.builder ⟨xorFlat l1B (xor true hsig) :: Γ₀, [l1Formula l1A]⟩
      (2 ^ L1 * (5 * L1 + 8) + 2) :=
    ⟨o1B.builder, o1B.idx, o1B.extra, o1B.steps_eq, Nat.le_trans o1B.extra_le ho1_bd,
      by dsimp only [l1Formula]; exact o1B.valid_get⟩
  have hres := pushTreeSubstDispatch hd6 hsig b3Bool Γ₀ l1A l1B pfx2 sfx2 pfx3 sfx3
    h1_S1 h2_S2 h3_S3 hS_max hΓ_nx hΓ_d hΓ_sz hl1B_len hl1B_at
    h1A_nx h1B_nx h1A_d h1B_d hp2_nx hs2_nx hp2_d hs2_d hb2B_at
    h2A_nx h2B_nx h2A_d h2B_d hp3_nx hs3_nx hp3_d hs3_d h3A_nx h3B_nx h3A_d h3B_d
    hb2A_len hb2B_len hb3A_len hL1A_sz hL1B_sz hL1B_f_sz
    hL2A_sz hL2B_sz hL2B_f_sz hL2A_sum hL2B_sum hL3A_sz hL3B_sz hL3A_sum hL3B_sum
    b iIn (by simpa [Γ₀, litE, b3A] using hiIn) o1Fw o1Bw
  exact hres

/-! ### Exact Variable-Occurrence Counting & Edge-Substitution Elimination (`pushElimEdge`) -/

/-- Indicator for whether formula `f` is atom `.var e`. -/
def occAtom {n : Nat} (e : Fin n) : AC02Formula n → Nat
  | .var v => if v = e then 1 else 0
  | _ => 0

/-- Count occurrences of `.var e` in a level-`1` list. -/
def occL1 {n : Nat} (e : Fin n) (l1 : List (AC02Formula n)) : Nat :=
  (l1.map (occAtom e)).sum

/-- Count occurrences of `.var e` in a level-`2` list. -/
def occL2 {n : Nat} (e : Fin n) (b2 : List (List (AC02Formula n))) : Nat :=
  (b2.map (occL1 e)).sum

/-- Count occurrences of `.var e` in a level-`3` tree. -/
def occL3 {n : Nat} (e : Fin n) (b3 : List (List (List (AC02Formula n)))) : Nat :=
  (b3.map (occL2 e)).sum

/-- Replace `.var e` with `.const false` at the atom level. -/
def elimAtom {n : Nat} (e : Fin n) : AC02Formula n → AC02Formula n
  | .var v => if v = e then .const false else .var v
  | f => f

/-- Replace all occurrences of `.var e` with `.const false` in a level-`1` list. -/
def elimL1 {n : Nat} (e : Fin n) (l1 : List (AC02Formula n)) : List (AC02Formula n) :=
  l1.map (elimAtom e)

/-- Replace all occurrences of `.var e` with `.const false` in a level-`2` list. -/
def elimL2 {n : Nat} (e : Fin n) (b2 : List (List (AC02Formula n))) :
    List (List (AC02Formula n)) :=
  b2.map (elimL1 e)

/-- Replace all occurrences of `.var e` with `.const false` in a level-`3` tree. -/
def elimL3 {n : Nat} (e : Fin n) (b3 : List (List (List (AC02Formula n)))) :
    List (List (List (AC02Formula n))) :=
  b3.map (elimL2 e)

private theorem elimAtom_atom {n : Nat} (e : Fin n) {f : AC02Formula n}
    (hf : f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) :
    (elimAtom e f).hasNoXor = true ∧ (elimAtom e f).depth = 0 ∧ (elimAtom e f).size = 1 := by
  cases f with
  | var v =>
    dsimp only [elimAtom]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | const _ | neg _ | andList _ | orList _ | xorList _ => exact hf

private theorem elimL1_atom {n : Nat} (e : Fin n) {l1 : List (AC02Formula n)}
    (h : ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) :
    ∀ f ∈ elimL1 e l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact elimAtom_atom e (h g hg)

private theorem elimL2_atom {n : Nat} (e : Fin n) {b2 : List (List (AC02Formula n))}
    (h : ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) :
    ∀ l1 ∈ elimL2 e b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := by
  intro l1 hl1
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl1
  exact elimL1_atom e (h l0 hl0)

/-- Atom invariants are preserved under `elimL3`. -/
theorem elimL3_atom {n : Nat} (e : Fin n) {b3 : List (List (List (AC02Formula n)))}
    (h : ∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) :
    ∀ b2 ∈ elimL3 e b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := by
  intro b2 hb2
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb2
  exact elimL2_atom e (h b0 hb0)

private theorem occL1_append {n : Nat} (e : Fin n) (xs ys : List (AC02Formula n)) :
    occL1 e (xs ++ ys) = occL1 e xs + occL1 e ys := by
  simp [occL1, List.map_append, List.sum_append]

private theorem occL2_append {n : Nat} (e : Fin n) (xs ys : List (List (AC02Formula n))) :
    occL2 e (xs ++ ys) = occL2 e xs + occL2 e ys := by
  simp [occL2, List.map_append, List.sum_append]

private theorem occL3_append {n : Nat} (e : Fin n) (xs ys : List (List (List (AC02Formula n)))) :
    occL3 e (xs ++ ys) = occL3 e xs + occL3 e ys := by
  simp [occL3, List.map_append, List.sum_append]

private theorem elimL1_eq_self_of_occ_zero {n : Nat} (e : Fin n) :
    ∀ (l1 : List (AC02Formula n)), occL1 e l1 = 0 → elimL1 e l1 = l1
  | [], _ => rfl
  | f :: fs, h => by
      simp only [occL1, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
      have hf : elimAtom e f = f := by
        cases f with
        | var v =>
          dsimp only [occAtom] at h
          have hne : v ≠ e := fun hve => by simp [hve] at h
          simp [elimAtom, hne]
        | const _ | neg _ | andList _ | orList _ | xorList _ => rfl
      simp only [elimL1, List.map_cons, hf]
      exact congrArg (f :: ·) (elimL1_eq_self_of_occ_zero e fs h.2)

private theorem elimL2_eq_self_of_occ_zero {n : Nat} (e : Fin n) :
    ∀ (b2 : List (List (AC02Formula n))), occL2 e b2 = 0 → elimL2 e b2 = b2
  | [], _ => rfl
  | l1 :: b2', h => by
      simp only [occL2, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
      simp only [elimL2, List.map_cons, elimL1_eq_self_of_occ_zero e l1 h.1]
      exact congrArg (l1 :: ·) (elimL2_eq_self_of_occ_zero e b2' h.2)

private theorem elimL3_eq_self_of_occ_zero {n : Nat} (e : Fin n) :
    ∀ (b3 : List (List (List (AC02Formula n)))), occL3 e b3 = 0 → elimL3 e b3 = b3
  | [], _ => rfl
  | b2 :: b3', h => by
      simp only [occL3, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
      simp only [elimL3, List.map_cons, elimL2_eq_self_of_occ_zero e b2 h.1]
      exact congrArg (b2 :: ·) (elimL3_eq_self_of_occ_zero e b3' h.2)

private structure FirstVar1 {n : Nat} (e : Fin n) (l1 : List (AC02Formula n)) where
  pfx1 : List (AC02Formula n)
  sfx1 : List (AC02Formula n)
  eq_l1 : l1 = pfx1 ++ .var e :: sfx1

private structure FirstVar2 {n : Nat} (e : Fin n) (b2 : List (List (AC02Formula n))) where
  pfx2 : List (List (AC02Formula n))
  sfx2 : List (List (AC02Formula n))
  pfx1 : List (AC02Formula n)
  sfx1 : List (AC02Formula n)
  eq_b2 : b2 = pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2

private structure FirstVar3 {n : Nat} (e : Fin n) (b3 : List (List (List (AC02Formula n)))) where
  pfx3 : List (List (List (AC02Formula n)))
  sfx3 : List (List (List (AC02Formula n)))
  pfx2 : List (List (AC02Formula n))
  sfx2 : List (List (AC02Formula n))
  pfx1 : List (AC02Formula n)
  sfx1 : List (AC02Formula n)
  eq_b3 : b3 = pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3

private def findFirstVar1 {n : Nat} (e : Fin n) :
    ∀ (l1 : List (AC02Formula n)), 0 < occL1 e l1 → FirstVar1 e l1
  | [], h => False.elim (by simp [occL1] at h)
  | f :: fs, h =>
      match hf : f with
      | .var v =>
        if hve : v = e then
          { pfx1 := [], sfx1 := fs, eq_l1 := by simp [hve] }
        else
          have hfs : 0 < occL1 e fs := by
            simp only [occL1, List.map_cons, List.sum_cons, hf, occAtom, hve, ↓reduceIte, Nat.zero_add] at h
            exact h
          let r := findFirstVar1 e fs hfs
          { pfx1 := .var v :: r.pfx1, sfx1 := r.sfx1, eq_l1 := by simp [r.eq_l1] }
      | .const _ | .neg _ | .andList _ | .orList _ | .xorList _ =>
          have hfs : 0 < occL1 e fs := by
            simp only [occL1, List.map_cons, List.sum_cons, hf, occAtom, Nat.zero_add] at h
            exact h
          let r := findFirstVar1 e fs hfs
          { pfx1 := f :: r.pfx1, sfx1 := r.sfx1, eq_l1 := by simp [hf, r.eq_l1] }

private def findFirstVar2 {n : Nat} (e : Fin n) :
    ∀ (b2 : List (List (AC02Formula n))), 0 < occL2 e b2 → FirstVar2 e b2
  | [], h => False.elim (by simp [occL2] at h)
  | l1 :: b2', h =>
      if h1 : 0 < occL1 e l1 then
        let r := findFirstVar1 e l1 h1
        { pfx2 := [], sfx2 := b2', pfx1 := r.pfx1, sfx1 := r.sfx1, eq_b2 := by simp [r.eq_l1] }
      else
        have h1 : occL1 e l1 = 0 := by omega
        have h2 : 0 < occL2 e b2' := by
          simp only [occL2, List.map_cons, List.sum_cons, h1, Nat.zero_add] at h
          exact h
        let r := findFirstVar2 e b2' h2
        { pfx2 := l1 :: r.pfx2, sfx2 := r.sfx2, pfx1 := r.pfx1, sfx1 := r.sfx1,
          eq_b2 := by simp [r.eq_b2] }

private def findFirstVar3 {n : Nat} (e : Fin n) :
    ∀ (b3 : List (List (List (AC02Formula n)))), 0 < occL3 e b3 → FirstVar3 e b3
  | [], h => False.elim (by simp [occL3] at h)
  | b2 :: b3', h =>
      if h2 : 0 < occL2 e b2 then
        let r := findFirstVar2 e b2 h2
        { pfx3 := [], sfx3 := b3', pfx2 := r.pfx2, sfx2 := r.sfx2,
          pfx1 := r.pfx1, sfx1 := r.sfx1, eq_b3 := by simp [r.eq_b2] }
      else
        have h2z : occL2 e b2 = 0 := by omega
        have h3 : 0 < occL3 e b3' := by
          simp only [occL3, List.map_cons, List.sum_cons, h2z, Nat.zero_add] at h
          exact h
        let r := findFirstVar3 e b3' h3
        { pfx3 := b2 :: r.pfx3, sfx3 := r.sfx3, pfx2 := r.pfx2, sfx2 := r.sfx2,
          pfx1 := r.pfx1, sfx1 := r.sfx1, eq_b3 := by simp [r.eq_b3] }

private theorem occL3_replace_one {n : Nat} (e : Fin n)
    (pfx3 sfx3 : List (List (List (AC02Formula n))))
    (pfx2 sfx2 : List (List (AC02Formula n)))
    (pfx1 sfx1 : List (AC02Formula n)) :
    occL3 e (pfx3 ++ (pfx2 ++ (pfx1 ++ .const false :: sfx1) :: sfx2) :: sfx3) + 1 =
      occL3 e (pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3) := by
  simp only [occL3, occL2, occL1, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons, occAtom, ↓reduceIte]
  omega

private theorem elimL3_replace_one {n : Nat} (e : Fin n)
    (pfx3 sfx3 : List (List (List (AC02Formula n))))
    (pfx2 sfx2 : List (List (AC02Formula n)))
    (pfx1 sfx1 : List (AC02Formula n)) :
    elimL3 e (pfx3 ++ (pfx2 ++ (pfx1 ++ .const false :: sfx1) :: sfx2) :: sfx3) =
      elimL3 e (pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3) := by
  simp only [elimL3, elimL2, elimL1, List.map_append, List.map_cons, elimAtom, ↓reduceIte]

private theorem xor_parity_step (b hsig : Bool) (k : Nat) :
    xor (xor b hsig) (if hsig then decide (k % 2 = 1) else false) =
      xor b (if hsig then decide ((k + 1) % 2 = 1) else false) := by
  cases hsig
  · simp
  · cases b <;> cases hk : decide (k % 2 = 1) with
    | false =>
      have hk0 : k % 2 = 0 := by
        have := decide_eq_false_iff_not.mp hk; omega
      have hk1 : decide ((k + 1) % 2 = 1) = true := decide_eq_true (by omega)
      simp [hk1]
    | true =>
      have hk1 : k % 2 = 1 := of_decide_eq_true hk
      have hk2 : decide ((k + 1) % 2 = 1) = false := decide_eq_false (by omega)
      simp [hk2]

/-- Step-count cost of a single tree-substitution step (`pushTreeSubstStep`). -/
abbrev treeSubstCost (L1 L2 L3 : Nat) : Nat :=
  2 ^ (2 * L1) * (4 * L1 + 12) + 2 ^ (2 * L2) * (4 * L2 + 12) +
    2 ^ L1 * (32 * L1 + 100) + 2 ^ L2 * (32 * L2 + 100) +
    2 ^ L3 * (6 * L3 + 8) + 64

private theorem tree_replace_hb2_len {n L2 : Nat} {e : Fin n}
    {pfx3 sfx3 : List (List (List (AC02Formula n)))} {pfx2 sfx2 : List (List (AC02Formula n))}
    {pfx1 sfx1 : List (AC02Formula n)}
    (hb2 : ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3, b2.length ≤ L2) :
    ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .const false :: sfx1) :: sfx2) :: sfx3, b2.length ≤ L2 :=
  forall_insert_mid (fun b2 h => hb2 b2 (List.mem_append_left _ h))
    (by have h := hb2 _ (List.mem_append_right _ List.mem_cons_self); simpa using h)
    (fun b2 h => hb2 b2 (List.mem_append_right _ (List.mem_cons_of_mem _ h)))

private theorem tree_replace_hb1_len {n L1 : Nat} {e : Fin n}
    {pfx3 sfx3 : List (List (List (AC02Formula n)))} {pfx2 sfx2 : List (List (AC02Formula n))}
    {pfx1 sfx1 : List (AC02Formula n)}
    (hb1 : ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3,
      ∀ l1 ∈ b2, l1.length ≤ L1) :
    ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .const false :: sfx1) :: sfx2) :: sfx3,
      ∀ l1 ∈ b2, l1.length ≤ L1 :=
  forall_insert_mid (fun b2 h => hb1 b2 (List.mem_append_left _ h))
    (forall_insert_mid (fun l1 h => hb1 _ (List.mem_append_right _ List.mem_cons_self) l1 (List.mem_append_left _ h))
      (by have h := hb1 _ (List.mem_append_right _ List.mem_cons_self) _
            (List.mem_append_right _ List.mem_cons_self)
          simpa using h)
      (fun l1 h =>
        hb1 _ (List.mem_append_right _ List.mem_cons_self) l1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
    (fun b2 h => hb1 b2 (List.mem_append_right _ (List.mem_cons_of_mem _ h)))

private theorem tree_replace_hatom {n : Nat} {e : Fin n}
    {pfx3 sfx3 : List (List (List (AC02Formula n)))} {pfx2 sfx2 : List (List (AC02Formula n))}
    {pfx1 sfx1 : List (AC02Formula n)}
    (hat : ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .var e :: sfx1) :: sfx2) :: sfx3,
      ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) :
    ∀ b2 ∈ pfx3 ++ (pfx2 ++ (pfx1 ++ .const false :: sfx1) :: sfx2) :: sfx3,
      ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 :=
  let hm := hat _ (List.mem_append_right _ List.mem_cons_self)
  let hm1 := hm _ (List.mem_append_right _ List.mem_cons_self)
  forall_insert_mid (fun b2 h => hat b2 (List.mem_append_left _ h))
    (forall_insert_mid (fun l1 h => hm l1 (List.mem_append_left _ h))
      (forall_insert_mid (fun f h => hm1 f (List.mem_append_left _ h)) ⟨rfl, rfl, rfl⟩
        (fun f h => hm1 f (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
      (fun l1 h => hm l1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))))
    (fun b2 h => hat b2 (List.mem_append_right _ (List.mem_cons_of_mem _ h)))

private def pushElimVarOne {n : Nat} {cnf : CNF n} {d maxSz L1 L2 L3 : Nat}
    (hd6 : 6 ≤ d) (e : Fin n) (hsig : Bool) :
    ∀ (k : Nat) (b3 : List (List (List (AC02Formula n)))) (b3Bool : Bool),
      occL3 e b3 = k →
      b3.length ≤ L3 →
      (∀ b2 ∈ b3, b2.length ≤ L2) →
      (∀ b2 ∈ b3, ∀ l1 ∈ b2, l1.length ≤ L1) →
      (∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) →
      16 * (2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
        L3 + 1) + 2) + 16 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
        16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (iIn : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) iIn =
          some ⟨[if hsig then .var e else .neg (.var e)], [l3Formula b3 b3Bool]⟩ →
        BOut b ⟨[if hsig then .var e else .neg (.var e)],
          [l3Formula (elimL3 e b3) (xor b3Bool (if hsig then decide (k % 2 = 1) else false))]⟩
          (k * treeSubstCost L1 L2 L3)
  | 0, b3, b3Bool, hk, _, _, _, _, _, b, iIn, hiIn => by
      have heq := elimL3_eq_self_of_occ_zero e b3 hk
      have hpar : (if hsig then decide ((0 : Nat) % 2 = 1) else false) = false := by
        cases hsig <;> rfl
      rw [heq, hpar, Bool.xor_false]
      exact ⟨b, iIn, [], (List.append_nil _).symm, Nat.zero_le _, hiIn⟩
  | k + 1, b3, b3Bool, hk, hb3_len, hb2_len, hb1_len, hatom, hsz_max, b, iIn, hiIn => by
      let fv := findFirstVar3 e b3 (by omega)
      let b3' := fv.pfx3 ++ (fv.pfx2 ++ (fv.pfx1 ++ .const false :: fv.sfx1) :: fv.sfx2) :: fv.sfx3
      have hb3_len' : (fv.pfx3 ++ (fv.pfx2 ++ (fv.pfx1 ++ .var e :: fv.sfx1) :: fv.sfx2) ::
          fv.sfx3).length ≤ L3 := by rw [← fv.eq_b3]; exact hb3_len
      have hb2_len' : ∀ b2 ∈ fv.pfx3 ++ (fv.pfx2 ++ (fv.pfx1 ++ .var e :: fv.sfx1) :: fv.sfx2) ::
          fv.sfx3, b2.length ≤ L2 := by rw [← fv.eq_b3]; exact hb2_len
      have hb1_len' : ∀ b2 ∈ fv.pfx3 ++ (fv.pfx2 ++ (fv.pfx1 ++ .var e :: fv.sfx1) :: fv.sfx2) ::
          fv.sfx3, ∀ l1 ∈ b2, l1.length ≤ L1 := by rw [← fv.eq_b3]; exact hb1_len
      have hatom' : ∀ b2 ∈ fv.pfx3 ++ (fv.pfx2 ++ (fv.pfx1 ++ .var e :: fv.sfx1) :: fv.sfx2) ::
          fv.sfx3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1 := by
        rw [← fv.eq_b3]; exact hatom
      have hiIn' : ac0FregeGet (ac0FregeRun [] b.steps) iIn =
          some ⟨[if hsig then .var e else .neg (.var e)],
            [l3Formula (fv.pfx3 ++ (fv.pfx2 ++ (fv.pfx1 ++ .var e :: fv.sfx1) :: fv.sfx2) ::
              fv.sfx3) b3Bool]⟩ := by
        rw [← fv.eq_b3]; exact hiIn
      have oStep := pushTreeSubstStep hd6 e hsig fv.pfx3 fv.sfx3 fv.pfx2 fv.sfx2 fv.pfx1 fv.sfx1
        b3Bool hb3_len' hb2_len' hb1_len' hatom' hsz_max b iIn hiIn'
      have hocc' : occL3 e b3' = k := by
        have h1 := occL3_replace_one e fv.pfx3 fv.sfx3 fv.pfx2 fv.sfx2 fv.pfx1 fv.sfx1
        rw [← fv.eq_b3] at h1
        dsimp only [b3']
        omega
      have hb3'_len : b3'.length ≤ L3 := by
        have h1 : b3'.length = b3.length := by
          rw [fv.eq_b3]; simp [b3']
        omega
      have hb2'_len := tree_replace_hb2_len hb2_len'
      have hb1'_len := tree_replace_hb1_len hb1_len'
      have hatom'' := tree_replace_hatom hatom'
      have oRec := pushElimVarOne hd6 e hsig k b3' (xor b3Bool hsig) hocc'
        hb3'_len hb2'_len hb1'_len hatom'' hsz_max oStep.builder oStep.idx oStep.valid_get
      have heq_elim : elimL3 e b3' = elimL3 e b3 := by
        have h1 := elimL3_replace_one e fv.pfx3 fv.sfx3 fv.pfx2 fv.sfx2 fv.pfx1 fv.sfx1
        rw [← fv.eq_b3] at h1
        exact h1
      have hpar := xor_parity_step b3Bool hsig k
      have hle_bd : treeSubstCost L1 L2 L3 + k * treeSubstCost L1 L2 L3 ≤
          (k + 1) * treeSubstCost L1 L2 L3 := by
        rw [Nat.succ_mul k]
        omega
      have hcomb := (oStep.seqStep oRec).weakenBound hle_bd
      rw [heq_elim, hpar] at hcomb
      exact hcomb

private def pushElimEdge {n : Nat} {cnf : CNF n} {d maxSz L1 L2 L3 : Nat}
    (hd6 : 6 ≤ d) (e : Fin n) (K : Nat)
    (b3 : List (List (List (AC02Formula n)))) (b3Bool : Bool)
    (heven : occL3 e b3 % 2 = 0) (hleK : occL3 e b3 ≤ K)
    (hb3_len : b3.length ≤ L3)
    (hb2_len : ∀ b2 ∈ b3, b2.length ≤ L2)
    (hb1_len : ∀ b2 ∈ b3, ∀ l1 ∈ b2, l1.length ≤ L1)
    (hatom : ∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1)
    (hsz_max : 16 * (2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      L3 + 1) + 2) + 16 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
      16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz)
    (b : AC0FregeBuilder cnf d maxSz) (iIn : Nat)
    (hiIn : ac0FregeGet (ac0FregeRun [] b.steps) iIn = some ⟨[], [l3Formula b3 b3Bool]⟩) :
    BOut b ⟨[], [l3Formula (elimL3 e b3) b3Bool]⟩ (2 * K * treeSubstCost L1 L2 L3 + 8) := by
  have hS3 : (l3Formula b3 b3Bool).size ≤
      2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) + L3 + 1) + 2 :=
    l3Formula_size_le b3 b3Bool hb3_len hb2_len hb1_len fun b2 hb2 l1 hl1 f hf => (hatom b2 hb2 l1 hl1 f hf).2.2
  have hb3'_len : (elimL3 e b3).length ≤ L3 := by simp [elimL3, hb3_len]
  have hb2'_len : ∀ b2 ∈ elimL3 e b3, b2.length ≤ L2 := fun b2 hb2 => by
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb2
    simp [elimL2, hb2_len b0 hb0]
  have hb1'_len : ∀ b2 ∈ elimL3 e b3, ∀ l1 ∈ b2, l1.length ≤ L1 := fun b2 hb2 l1 hl1 => by
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb2
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl1
    simp [elimL1, hb1_len b0 hb0 l0 hl0]
  have hatom' := elimL3_atom e hatom
  have hS3_elim : (l3Formula (elimL3 e b3) b3Bool).size ≤
      2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) + L3 + 1) + 2 :=
    l3Formula_size_le (elimL3 e b3) b3Bool hb3'_len hb2'_len hb1'_len
      fun b2 hb2 l1 hl1 f hf => (hatom' b2 hb2 l1 hl1 f hf).2.2
  have hL3_nx : (l3Formula b3 b3Bool).hasNoXor = true :=
    l3Formula_hasNoXor b3 b3Bool fun b2 hb2 l1 hl1 f hf => (hatom b2 hb2 l1 hl1 f hf).1
  have hL3_d : (l3Formula b3 b3Bool).depth ≤ d := by
    have := l3Formula_depth_le b3 b3Bool fun b2 hb2 l1 hl1 f hf => (hatom b2 hb2 l1 hl1 f hf).2.1
    omega
  have hL3_elim_nx : (l3Formula (elimL3 e b3) b3Bool).hasNoXor = true :=
    l3Formula_hasNoXor (elimL3 e b3) b3Bool fun b2 hb2 l1 hl1 f hf => (hatom' b2 hb2 l1 hl1 f hf).1
  have hL3_elim_d : (l3Formula (elimL3 e b3) b3Bool).depth ≤ d := by
    have := l3Formula_depth_le (elimL3 e b3) b3Bool
      fun b2 hb2 l1 hl1 f hf => (hatom' b2 hb2 l1 hl1 f hf).2.1
    omega
  have oW1 := pushStruct [] [l3Formula b3 b3Bool] [.var e] [l3Formula b3 b3Bool]
    (fun _ h => by cases h) (fun _ h => h)
    (fun _ h => by rcases List.mem_singleton.mp h; rfl)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hL3_nx)
    (fun _ h => by rcases List.mem_singleton.mp h; exact Nat.zero_le d)
    (fun _ h => by rcases List.mem_singleton.mp h; exact hL3_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    b iIn hiIn
  have oE1 := pushElimVarOne hd6 e true (occL3 e b3) b3 b3Bool rfl hb3_len hb2_len hb1_len hatom
    hsz_max oW1.builder oW1.idx (by simpa using oW1.valid_get)
  have hpar_f : decide (occL3 e b3 % 2 = 1) = false := decide_eq_false (by omega)
  have oE1' : BOut oW1.builder ⟨[.var e], [l3Formula (elimL3 e b3) b3Bool]⟩
      (occL3 e b3 * treeSubstCost L1 L2 L3) := by
    simpa [hpar_f] using oE1
  have hiIn_2 := bout_get_mono0 hiIn (oW1.extra ++ oE1'.extra) (by
    rw [oE1'.steps_eq, oW1.steps_eq]; simp only [List.append_assoc])
  have oW2 := pushStruct [] [l3Formula b3 b3Bool] [.neg (.var e)] [l3Formula b3 b3Bool]
    forall_nil (fun _ h => h) (forall_single rfl) (forall_single hL3_nx)
    (forall_single (by simp [AC02Formula.depth])) (forall_single hL3_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oE1'.builder iIn hiIn_2
  have oE2 := pushElimVarOne hd6 e false (occL3 e b3) b3 b3Bool rfl hb3_len hb2_len hb1_len hatom
    hsz_max oW2.builder oW2.idx (by simpa using oW2.valid_get)
  have oE2' : BOut oW2.builder ⟨[.neg (.var e)], [l3Formula (elimL3 e b3) b3Bool]⟩
      (occL3 e b3 * treeSubstCost L1 L2 L3) := by
    simpa using oE2
  have oAx := pushAx (.var e) rfl (Nat.zero_le d) (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oE2'.builder
  have oNegR := pushNegR (.var e) [] [.var e] (by dsimp only [AC02Formula.depth]; omega)
    forall_nil (forall_single (Nat.zero_le d))
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oAx.builder oAx.idx oAx.valid_get
  have oWkLem := pushStruct [] [.neg (.var e), .var e] []
    [.var e, .neg (.var e), l3Formula (elimL3 e b3) b3Bool]
    forall_nil
    (fun _ hz => by
      rcases mem_pair hz with rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self)
    forall_nil (forall_triple rfl rfl hL3_elim_nx)
    forall_nil (forall_triple (Nat.zero_le d) (by simp [AC02Formula.depth]) hL3_elim_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oNegR.builder oNegR.idx oNegR.valid_get
  have hoE1_at := bout_get_mono oE1' (oW2.extra ++ oE2'.extra ++ oAx.extra ++ oNegR.extra ++ oWkLem.extra) (by
    rw [oWkLem.steps_eq, oNegR.steps_eq, oAx.steps_eq, oE2'.steps_eq, oW2.steps_eq]
    simp only [List.append_assoc])
  have oWE1 := pushStruct [.var e] [l3Formula (elimL3 e b3) b3Bool] [.var e]
    [.neg (.var e), l3Formula (elimL3 e b3) b3Bool]
    (fun _ h => h) (fun _ h => by rcases List.mem_singleton.mp h; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (forall_single rfl) (forall_pair rfl hL3_elim_nx)
    (forall_single (Nat.zero_le d)) (forall_pair (by simp [AC02Formula.depth]) hL3_elim_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oWkLem.builder oE1'.idx hoE1_at
  have hoWkLem_at := bout_get_mono oWkLem oWE1.extra oWE1.steps_eq
  have oCut1 := pushCut (.var e) [] [.neg (.var e), l3Formula (elimL3 e b3) b3Bool]
    forall_nil (forall_pair (by simp [AC02Formula.depth]) hL3_elim_d)
    (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
    oWE1.builder oWkLem.idx oWE1.idx hoWkLem_at oWE1.valid_get
  have hoE2_at := bout_get_mono oE2' (oAx.extra ++ oNegR.extra ++ oWkLem.extra ++ oWE1.extra ++ oCut1.extra) (by
    rw [oCut1.steps_eq, oWE1.steps_eq, oWkLem.steps_eq, oNegR.steps_eq, oAx.steps_eq]
    simp only [List.append_assoc])
  have oCut2 := pushCut (.neg (.var e)) [] [l3Formula (elimL3 e b3) b3Bool]
    forall_nil (forall_single hL3_elim_d)
    (by dsimp only [AC02Formula.size.sumSize]; omega)
    oCut1.builder oCut1.idx oE2'.idx oCut1.valid_get hoE2_at
  have h_step := ((((((((oW1.seqStep oE1').seqStep oW2).seqStep oE2').seqStep oAx).seqStep
    oNegR).seqStep oWkLem).seqStep oWE1).seqStep oCut1).seqStep oCut2
  have hmul : 2 * occL3 e b3 ≤ 2 * K := Nat.mul_le_mul_left 2 hleK
  have hmul2 : occL3 e b3 * treeSubstCost L1 L2 L3 + occL3 e b3 * treeSubstCost L1 L2 L3 ≤
      2 * K * treeSubstCost L1 L2 L3 := by
    have h1 : occL3 e b3 * treeSubstCost L1 L2 L3 + occL3 e b3 * treeSubstCost L1 L2 L3 =
        (2 * occL3 e b3) * treeSubstCost L1 L2 L3 := by ring
    have h2 : (2 * occL3 e b3) * treeSubstCost L1 L2 L3 ≤ (2 * K) * treeSubstCost L1 L2 L3 :=
      Nat.mul_le_mul_right _ hmul
    exact Nat.le_trans (Nat.le_of_eq h1) h2
  refine h_step.weakenBound (by have h_all := h_step.extra_le; omega)

/-- Eliminate all variables in `es` from a level-`3` tree. -/
def elimListL3 {n : Nat} :
    List (Fin n) → List (List (List (AC02Formula n))) → List (List (List (AC02Formula n)))
  | [], b3 => b3
  | e :: es, b3 => elimListL3 es (elimL3 e b3)

private theorem occAtom_elimAtom_ne {n : Nat} {e e' : Fin n} (hne : e' ≠ e) (f : AC02Formula n) :
    occAtom e' (elimAtom e f) = occAtom e' f := by
  cases f with
  | var v =>
    dsimp only [elimAtom]
    by_cases hve : v = e
    · subst hve; simp [occAtom, hne.symm]
    · simp [hve, occAtom]
  | const _ | neg _ | andList _ | orList _ | xorList _ => rfl

private theorem occL3_elimL3_ne {n : Nat} {e e' : Fin n} (hne : e' ≠ e) :
    ∀ (b3 : List (List (List (AC02Formula n)))), occL3 e' (elimL3 e b3) = occL3 e' b3 := by
  have h1 : ∀ (l1 : List (AC02Formula n)), occL1 e' (elimL1 e l1) = occL1 e' l1 := by
    intro l1; induction l1 with
    | nil => rfl
    | cons f fs ih =>
      simp only [elimL1, occL1, List.map_cons, List.sum_cons]
      rw [occAtom_elimAtom_ne hne f]
      exact congrArg (_ + ·) ih
  have h2 : ∀ (b2 : List (List (AC02Formula n))), occL2 e' (elimL2 e b2) = occL2 e' b2 := by
    intro b2; induction b2 with
    | nil => rfl
    | cons l1 rest ih =>
      simp only [elimL2, occL2, List.map_cons, List.sum_cons]
      rw [h1 l1]
      exact congrArg (_ + ·) ih
  intro b3; induction b3 with
  | nil => rfl
  | cons b2 rest ih =>
    simp only [elimL3, occL3, List.map_cons, List.sum_cons]
    rw [h2 b2]
    exact congrArg (_ + ·) ih

private theorem occL3_elimL3_self {n : Nat} (e : Fin n) :
    ∀ (b3 : List (List (List (AC02Formula n)))), occL3 e (elimL3 e b3) = 0 := by
  have h1 : ∀ (l1 : List (AC02Formula n)), occL1 e (elimL1 e l1) = 0 := by
    intro l1; induction l1 with
    | nil => rfl
    | cons f fs ih =>
      simp only [elimL1, occL1, List.map_cons, List.sum_cons]
      have ha : occAtom e (elimAtom e f) = 0 := by
        cases f with
        | var v =>
          dsimp only [elimAtom]
          split_ifs with hve
          · rfl
          · simp [occAtom, hve]
        | const _ | neg _ | andList _ | orList _ | xorList _ => rfl
      rw [ha, Nat.zero_add]; exact ih
  have h2 : ∀ (b2 : List (List (AC02Formula n))), occL2 e (elimL2 e b2) = 0 := by
    intro b2; induction b2 with
    | nil => rfl
    | cons l1 rest ih =>
      simp only [elimL2, occL2, List.map_cons, List.sum_cons, h1 l1, Nat.zero_add]; exact ih
  intro b3; induction b3 with
  | nil => rfl
  | cons b2 rest ih =>
    simp only [elimL3, occL3, List.map_cons, List.sum_cons, h2 b2, Nat.zero_add]; exact ih

private theorem occL3_elimListL3_of_zero {n : Nat} :
    ∀ (es : List (Fin n)) (b3 : List (List (List (AC02Formula n)))) (e : Fin n),
      occL3 e b3 = 0 → occL3 e (elimListL3 es b3) = 0
  | [], _, _, h => h
  | e₀ :: es, b3, e, h => by
      dsimp only [elimListL3]
      by_cases he : e = e₀
      · subst he
        exact occL3_elimListL3_of_zero es (elimL3 e b3) e (occL3_elimL3_self e b3)
      · exact occL3_elimListL3_of_zero es (elimL3 e₀ b3) e (by rw [occL3_elimL3_ne he, h])

/-- Every eliminated variable has `0` occurrences in `elimListL3 es b3`. -/
theorem occL3_elimListL3_mem {n : Nat} :
    ∀ (es : List (Fin n)) (b3 : List (List (List (AC02Formula n)))) (e : Fin n),
      e ∈ es → occL3 e (elimListL3 es b3) = 0
  | [], _, _, h => by cases h
  | e₀ :: es, b3, e, h => by
      dsimp only [elimListL3]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact occL3_elimListL3_of_zero es (elimL3 e b3) e (occL3_elimL3_self e b3)
      · exact occL3_elimListL3_mem es (elimL3 e₀ b3) e hmem

/-- Eliminate a list of variables from a level-`3` tree inside `AC0FregeBuilder`. -/
def pushElimEdgesList {n : Nat} {cnf : CNF n} {d maxSz L1 L2 L3 K : Nat}
    (hd6 : 6 ≤ d) :
    ∀ (es : List (Fin n)) (b3 : List (List (List (AC02Formula n)))) (b3Bool : Bool),
      es.Nodup →
      (∀ e ∈ es, occL3 e b3 % 2 = 0 ∧ occL3 e b3 ≤ K) →
      b3.length ≤ L3 →
      (∀ b2 ∈ b3, b2.length ≤ L2) →
      (∀ b2 ∈ b3, ∀ l1 ∈ b2, l1.length ≤ L1) →
      (∀ b2 ∈ b3, ∀ l1 ∈ b2, ∀ f ∈ l1, f.hasNoXor = true ∧ f.depth = 0 ∧ f.size = 1) →
      16 * (2 ^ L3 * (L3 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
        L3 + 1) + 2) + 16 * (2 ^ L2 * (L2 * (2 ^ L1 * (2 * L1 + 2) + 2) + L2 + 1) + 2) +
        16 * (2 ^ L1 * (2 * L1 + 2) + 2) + 100 ≤ maxSz →
      ∀ (b : AC0FregeBuilder cnf d maxSz) (iIn : Nat),
        ac0FregeGet (ac0FregeRun [] b.steps) iIn = some ⟨[], [l3Formula b3 b3Bool]⟩ →
        BOut b ⟨[], [l3Formula (elimListL3 es b3) b3Bool]⟩
          (es.length * (2 * K * treeSubstCost L1 L2 L3 + 8))
  | [], b3, b3Bool, _, _, _, _, _, _, _, b, iIn, hiIn =>
      ⟨b, iIn, [], (List.append_nil _).symm, by simp, hiIn⟩
  | e :: es, b3, b3Bool, hnd, hall, hb3_len, hb2_len, hb1_len, hatom, hsz_max, b, iIn, hiIn => by
      rw [List.nodup_cons] at hnd
      have he_p := hall e List.mem_cons_self
      have o1 := pushElimEdge hd6 e K b3 b3Bool he_p.1 he_p.2 hb3_len hb2_len hb1_len hatom
        hsz_max b iIn hiIn
      have hb3'_len : (elimL3 e b3).length ≤ L3 := by simp [elimL3, hb3_len]
      have hb2'_len : ∀ b2 ∈ elimL3 e b3, b2.length ≤ L2 := fun b2 hb2 => by
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb2
        simp [elimL2, hb2_len b0 hb0]
      have hb1'_len : ∀ b2 ∈ elimL3 e b3, ∀ l1 ∈ b2, l1.length ≤ L1 := fun b2 hb2 l1 hl1 => by
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb2
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl1
        simp [elimL1, hb1_len b0 hb0 l0 hl0]
      have hatom' := elimL3_atom e hatom
      have hall' : ∀ e' ∈ es, occL3 e' (elimL3 e b3) % 2 = 0 ∧ occL3 e' (elimL3 e b3) ≤ K :=
        fun e' he' => by
        have hne : e' ≠ e := fun heq => hnd.1 (heq ▸ he')
        rw [occL3_elimL3_ne hne]
        exact hall e' (List.mem_cons_of_mem _ he')
      have o2 := pushElimEdgesList hd6 es (elimL3 e b3) b3Bool hnd.2 hall'
        hb3'_len hb2'_len hb1'_len hatom' hsz_max o1.builder o1.idx o1.valid_get
      exact (o1.seqStep o2).weakenBound (by
        simp only [List.length_cons, Nat.succ_mul]
        omega)

end PNP.ModularFregeGridRefutation
