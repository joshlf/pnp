/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeepInferenceCalculusOfStructuresCore
import PNP.BruscoliGuglielmiSKSEquivFrege
import PNP.BatcherMonotoneThresholdProofs
import PNP.MonotoneVsNonMonotoneProofsAtlas

/-!
# Jeřábek (2009): Quasipolynomial Cut-Elimination for Deep Inference (`SKS ≤_{qp} KS⁺`)

This module mechanizes Emil Jeřábek's quasipolynomial simulation of full propositional deep
inference (`SKS`) by the cut-free analytic deep-inference system `KS⁺ = KS + ac↑` (atomic
co-contraction without atomic cut `ai↑` or atomic co-weakening `aw↑`), following:

- Emil Jeřábek, *"Proof complexity of the cut-free calculus of structures"*,
  *Journal of Logic and Computation* 19(2):323–339, 2009 (`doi:10.1093/logcom/exn054`).

## Architectural Overview

1. **Atomic-Cut Deferral & Pure-Literal Pruning (Section 1):**
   Every `SKSProof φ` first expands `aw↑`/`ac↑` via atomic cut `ai↑`, then defers all atomic cuts
   to the top level in pure `KS` (`tt ⊢_{KS} φ ∨ ⋁_{v ∈ vs} (v ∧ ¬v)`). A single-pass partial
   assignment in pure `KS` eliminates every cut variable missing either polarity in `φ`, yielding a
   deduplicated cut list `vs'` where every `v ∈ vs'` satisfies `1 ≤ φ.occPos v ∧ 1 ≤ φ.occNeg v`.
2. **Unit-Free Divide-and-Conquer Monotone Threshold Formulas (Section 2):**
   Over a balanced binary leaf tree `T : VarTree` of height `≤ ⌊log₂ |vs'|⌋ + 1`, we define
   unit-free monotone threshold formulas `ksTH T t` (`1 ≤ t ≤ T.leaves`) containing zero constants
   `tt`/`ff`, of quasipolynomial size `≤ (2 * (T.leaves + 1)) ^ (T.height + 1)`, and prove their
   exact weight semantics matching `BatcherMonotoneThreshold.countTrue`.
3. **Jeřábek's Cut-Free Analytic `KS⁺` Slicing (Section 3):**
   Using ONLY `KS + ac↑` (zero `ai↑` and zero `aw↑`), we prove the three key threshold lemmas:
   - Monotonicity shift (`ksPlus_th_shift`): `v ∧ T_t ⊢_{KS⁺} v ∨ T_{t+1}`
   - Extraction (`ksPlus_th_extract`): `T_t ⊢_{KS⁺} v ∨ T^{−v}_t`
   - Insertion (`ksPlus_th_insert`): `v ∧ T^{−v}_t ⊢_{KS⁺} T_{t+1}`
   Replaying the deferred pure-`KS` proof under the slice substitution `σ_t` (`¬v ↦ T^{−v}_t`)
   produces `T_t ⊢_{KS⁺} φ ∨ T_{t+1}` for `0 ≤ t < k`, while the pure-literal invariant discharges
   the top slice `T_k ⊢_{KS⁺} φ` using `ac↑` alone (zero `aw↑`). Telescoping `t = 0 → … → k`
   yields `jerabek_ksPlus_quasipoly_simulates_sks` and `jerabek_ksPlus_quasipoly_simulates_frege`.
4. **Frege / `LK` Corollaries & Concrete `PHP_n` Quasipolynomial `KS⁺` Proof (Section 4):**
   Composing `jerabek_ksPlus_quasipoly_simulates_sks` with `sks_p_simulates_dagFrege`,
   `sks_p_simulates_lk`, and Buss's polynomial `LK` proof of `PHP_n` (`php_buss_lk_poly_proof`)
   yields `jerabek_ksPlus_quasipoly_simulates_dagFrege`, `jerabek_ksPlus_quasipoly_simulates_lk`,
   and explicit quasipolynomial cut-free `KS⁺` proofs of `PHP_n` (`php_ksPlus_quasipoly_proof`).
   The companion module `PNP.DeepInferenceProofComplexityAtlas` establishes the matching exponential
   lower bound for cut-free DAG Gentzen `LK` on `PHP_n` and assembles the full 4-regime atlas.

## Literature Note on Pure `KS` vs. `KS⁺ = KS + ac↑`

Jeřábek (2009) works in `KSg + c↑` (generalized switch/medial/contraction plus co-contraction),
which is polynomially equivalent to our atomic `KS⁺ = KS + ac↑` (zero `ai↑`, zero `aw↑`). Whether
pure `KS` *without* `ac↑` quasipolynomially simulates `SKS`/Frege remains a major open problem
(Jeřábek 2009; Bruscoli–Guglielmi–Gundersen–Parigot 2010/2016; Das 2015).
-/

set_option linter.unusedSimpArgs false

namespace PNP.JerabekCutFreeKS

open PNP.DeepInference
open PNP.BruscoliGuglielmi
open PNP.MonotoneSequentMLK
open PNP.MonotoneVsNonMonotoneProofsAtlas
open PNP.FregeTreeAndDepth
open PNP.BatcherMonotoneThreshold

/-! ## Section 2: Unit-Free Divide-and-Conquer Monotone Threshold Formulas (`VarTree` & `ksTH`) -/
private theorem nat_log2_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b
  | a, b, h => by
      rw [Nat.log2_def a, Nat.log2_def b]
      split
      · split
        · exact Nat.add_le_add_right (nat_log2_mono (Nat.div_le_div_right h)) 1
        · omega
      · exact Nat.zero_le _

/-- Non-empty binary leaf tree over propositional variable indices. -/
inductive VarTree where
  | leaf (v : Nat)
  | node (l r : VarTree)
  deriving DecidableEq, Repr

namespace VarTree

/-- Number of leaves of a `VarTree` (always `≥ 1`). -/
def leaves : VarTree → Nat
  | .leaf _ => 1
  | .node l r => l.leaves + r.leaves

/-- Every `VarTree` has at least one leaf. -/
theorem leaves_pos : ∀ T : VarTree, 1 ≤ T.leaves
  | .leaf _ => Nat.le_refl 1
  | .node l r => by
      have hl := leaves_pos l; have hr := leaves_pos r; dsimp only [leaves]; omega

/-- Binary tree height (`0` for a single leaf). -/
def height : VarTree → Nat
  | .leaf _ => 0
  | .node l r => 1 + max l.height r.height

/-- In-order list of leaf variables in `T`. -/
def toList : VarTree → List Nat
  | .leaf v => [v]
  | .node l r => l.toList ++ r.toList

/-- Length of `T.toList` equals `T.leaves`. -/
theorem length_toList : ∀ T : VarTree, T.toList.length = T.leaves
  | .leaf _ => rfl
  | .node l r => by
      simp only [toList, leaves, List.length_append, length_toList l, length_toList r]

/-- Fuel-bounded balanced `VarTree` constructor (structural recursion on `fuel`). -/
def ofListAux : Nat → List Nat → VarTree
  | 0, vs => match vs with | v :: _ => .leaf v | [] => .leaf 0
  | _ + 1, [] => .leaf 0
  | _ + 1, [v] => .leaf v
  | fuel + 1, a :: b :: rest =>
      let full := a :: b :: rest
      let mid := full.length / 2
      .node (ofListAux fuel (full.take mid)) (ofListAux fuel (full.drop mid))

/-- Balanced `VarTree` construction from a non-empty list of variable indices. -/
def ofList (vs : List Nat) (_hne : vs ≠ []) : VarTree :=
  ofListAux vs.length vs
private theorem toList_ofListAux :
    ∀ (fuel : Nat) (vs : List Nat), vs ≠ [] → vs.length ≤ fuel → (ofListAux fuel vs).toList = vs
  | 0, vs, hne, hlen => by
      cases vs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | fuel + 1, [], hne, _ => absurd rfl hne
  | fuel + 1, [v], _, _ => rfl
  | fuel + 1, a :: b :: rest, _, hlen => by
      dsimp only [ofListAux, toList]
      set full := a :: b :: rest
      set mid := full.length / 2
      have hlen2 : 2 ≤ full.length := by simp [full]
      have hmid_lt : mid < full.length := by dsimp only [mid]; omega
      have hmid_pos : 0 < mid := by dsimp only [mid]; omega
      have h1ne : full.take mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hmid_lt)] at this; simp at this; omega
      have h2ne : full.drop mid ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
      have hlen' : full.length ≤ fuel + 1 := hlen
      have h1len : (full.take mid).length ≤ fuel := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hmid_lt)]
        dsimp only [mid]; omega
      have h2len : (full.drop mid).length ≤ fuel := by
        rw [List.length_drop]
        dsimp only [mid]; omega
      rw [toList_ofListAux fuel _ h1ne h1len, toList_ofListAux fuel _ h2ne h2len,
        List.take_append_drop]

/-- `ofList vs hne` preserves the exact leaf sequence `vs`. -/
theorem toList_ofList (vs : List Nat) (hne : vs ≠ []) :
    (ofList vs hne).toList = vs :=
  toList_ofListAux vs.length vs hne (Nat.le_refl _)
private theorem height_ofListAux_le :
    ∀ (fuel : Nat) (vs : List Nat), vs ≠ [] → vs.length ≤ fuel →
      (ofListAux fuel vs).height ≤ Nat.log2 (vs.length - 1) + 1
  | 0, vs, hne, hlen => by
      cases vs with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hlen
  | fuel + 1, [], hne, _ => absurd rfl hne
  | fuel + 1, [v], _, _ => by simp [ofListAux, height]
  | fuel + 1, [a, b], _, _ => by cases fuel <;> simp [ofListAux, height]
  | fuel + 1, a :: b :: c :: rest, _, hlen => by
      dsimp only [ofListAux, height]
      set full := a :: b :: c :: rest
      set mid := full.length / 2
      have hlen3 : 3 ≤ full.length := by simp [full]
      have hlen' : full.length ≤ fuel + 1 := hlen
      have hmid_lt : mid < full.length := by dsimp only [mid]; omega
      have h1ne : full.take mid ≠ [] := by
        intro h; have := congrArg List.length h
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hmid_lt)] at this; simp at this; omega
      have h2ne : full.drop mid ≠ [] := by
        intro h; have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
      have h1len : (full.take mid).length = mid := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hmid_lt)]
      have h2len : (full.drop mid).length = full.length - mid := List.length_drop
      have ih1 := height_ofListAux_le fuel (full.take mid) h1ne (by
        rw [h1len]; dsimp only [mid]; omega)
      have ih2 := height_ofListAux_le fuel (full.drop mid) h2ne (by
        rw [h2len]; dsimp only [mid]; omega)
      rw [h1len] at ih1; rw [h2len] at ih2
      have hlog : Nat.log2 (full.length - 1) = Nat.log2 ((full.length - 1) / 2) + 1 := by
        rw [Nat.log2_def (full.length - 1)]
        have hge : 2 ≤ full.length - 1 := by omega
        simp [hge]
      have hm1 : Nat.log2 (mid - 1) ≤ Nat.log2 ((full.length - 1) / 2) :=
        nat_log2_mono (by dsimp only [mid]; omega)
      have hm2 : Nat.log2 (full.length - mid - 1) ≤ Nat.log2 ((full.length - 1) / 2) :=
        nat_log2_mono (by dsimp only [mid]; omega)
      have hEqLen : (a :: b :: c :: rest).length = full.length := rfl
      rw [hEqLen, hlog]
      omega

/-- Exact logarithmic height bound: `(ofList vs hne).height ≤ Nat.log2 (vs.length - 1) + 1`. -/
theorem height_ofList_le_sub (vs : List Nat) (hne : vs ≠ []) :
    (ofList vs hne).height ≤ Nat.log2 (vs.length - 1) + 1 :=
  height_ofListAux_le vs.length vs hne (Nat.le_refl _)

/-- Balanced height bound: `(ofList vs hne).height ≤ Nat.log2 vs.length + 1`. -/
theorem height_ofList_le (vs : List Nat) (hne : vs ≠ []) :
    (ofList vs hne).height ≤ Nat.log2 vs.length + 1 :=
  Nat.le_trans (height_ofList_le_sub vs hne)
    (Nat.add_le_add_right (nat_log2_mono (Nat.sub_le _ 1)) 1)

/-- Erase one occurrence of leaf `v` from `T`, returning `none` iff `T = .leaf v`. -/
def eraseLeaf (v : Nat) : VarTree → Option VarTree
  | .leaf u => if u = v then none else some (.leaf u)
  | .node l r =>
      if v ∈ l.toList then
        match eraseLeaf v l with
        | none => some r
        | some l' => some (.node l' r)
      else
        match eraseLeaf v r with
        | none => some l
        | some r' => some (.node l r')

/-- When `v ∈ T.toList`, `eraseLeaf v T` returns `none` iff `T.leaves = 1` (so `T = .leaf v`),
and otherwise returns `some T'` with `T'.leaves + 1 = T.leaves`, `T'.height ≤ T.height`, and
`T'.toList.Perm (T.toList.erase v)`. -/
theorem eraseLeaf_spec (v : Nat) :
    ∀ (T : VarTree), v ∈ T.toList → T.toList.Nodup →
      match T.eraseLeaf v with
      | none => T = .leaf v
      | some T' =>
          T'.leaves + 1 = T.leaves ∧
          T'.height ≤ T.height ∧
          T'.toList.Nodup ∧
          (∀ u, u ∈ T'.toList ↔ u ∈ T.toList ∧ u ≠ v) ∧
          (∀ α : Nat → Bool,
            countTrue (T.toList.map α) = countTrue (T'.toList.map α) + if α v then 1 else 0)
  | .leaf u, hmem, _ => by
      have hu : u = v := by simp [toList] at hmem; exact hmem.symm
      subst hu; simp [eraseLeaf]
  | .node l r, hmem, hnd => by
      dsimp only [toList] at hmem hnd
      have hndL : l.toList.Nodup := (List.nodup_append.mp hnd).1
      have hndR : r.toList.Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ a ∈ l.toList, ∀ b ∈ r.toList, a ≠ b := (List.nodup_append.mp hnd).2.2
      dsimp only [eraseLeaf]
      by_cases hL : v ∈ l.toList
      · simp only [hL, ↓reduceIte]
        have hvNotR : v ∉ r.toList := fun hr => hdisj v hL v hr rfl
        have ih := eraseLeaf_spec v l hL hndL
        cases hEl : l.eraseLeaf v with
        | none =>
            rw [hEl] at ih; subst ih
            refine ⟨by simp [leaves]; omega, by simp [height], hndR, ?_, ?_⟩
            · intro u; simp only [toList, List.mem_append, List.mem_singleton]
              exact ⟨fun h => ⟨Or.inr h, fun heq => hvNotR (heq ▸ h)⟩,
                fun ⟨h, hne⟩ => h.elim (fun heq => absurd heq hne) id⟩
            · intro α
              simp only [toList, List.map_append, List.map_cons, List.map_nil, List.singleton_append,
                countTrue]
              cases α v <;> simp [Nat.add_comm]
        | some l' =>
            rw [hEl] at ih
            obtain ⟨hl_lv, hl_ht, hl_nd, hl_mem, hl_cnt⟩ := ih
            refine ⟨by dsimp only [leaves]; omega, by dsimp only [height]; omega, ?_, ?_, ?_⟩
            · exact List.nodup_append.mpr ⟨hl_nd, hndR,
                fun x hx y hy => hdisj x (hl_mem x |>.mp hx).1 y hy⟩
            · intro u; simp only [toList, List.mem_append, hl_mem]
              exact ⟨fun h => h.elim (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩)
                  (fun hr => ⟨Or.inr hr, fun heq => hvNotR (heq ▸ hr)⟩),
                fun ⟨h, hne⟩ => h.elim (fun hl => Or.inl ⟨hl, hne⟩) Or.inr⟩
            · intro α
              simp only [toList, List.map_append]
              have happ : ∀ xs ys : List Bool, countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
                intro xs ys; induction xs with
                | nil => simp [countTrue]
                | cons b xs' ihx => cases b with | false => simp [countTrue, ihx] | true => simp [countTrue, ihx]; omega
              rw [happ, happ, hl_cnt α]; omega
      · simp only [hL, ↓reduceIte]
        have hR : v ∈ r.toList := (List.mem_append.mp hmem).resolve_left hL
        have ih := eraseLeaf_spec v r hR hndR
        cases hEr : r.eraseLeaf v with
        | none =>
            rw [hEr] at ih; subst ih
            refine ⟨by simp [leaves], by simp [height], hndL, ?_, ?_⟩
            · intro u; simp only [toList, List.mem_append, List.mem_singleton]
              exact ⟨fun h => ⟨Or.inl h, fun heq => hL (heq ▸ h)⟩,
                fun ⟨h, hne⟩ => h.elim id (fun heq => absurd heq hne)⟩
            · intro α
              simp only [toList, List.map_append, List.map_cons, List.map_nil]
              have happ : ∀ xs ys : List Bool, countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
                intro xs ys; induction xs with
                | nil => simp [countTrue]
                | cons b xs' ihx => cases b with | false => simp [countTrue, ihx] | true => simp [countTrue, ihx]; omega
              rw [happ]; cases α v <;> simp [countTrue]
        | some r' =>
            rw [hEr] at ih
            obtain ⟨hr_lv, hr_ht, hr_nd, hr_mem, hr_cnt⟩ := ih
            refine ⟨by dsimp only [leaves]; omega, by dsimp only [height]; omega, ?_, ?_, ?_⟩
            · exact List.nodup_append.mpr ⟨hndL, hr_nd,
                fun x hx y hy => hdisj x hx y (hr_mem y |>.mp hy).1⟩
            · intro u; simp only [toList, List.mem_append, hr_mem]
              exact ⟨fun h => h.elim (fun hl => ⟨Or.inl hl, fun heq => hL (heq ▸ hl)⟩)
                  (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩),
                fun ⟨h, hne⟩ => h.elim Or.inl (fun hr => Or.inr ⟨hr, hne⟩)⟩
            · intro α
              simp only [toList, List.map_append]
              have happ : ∀ xs ys : List Bool, countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
                intro xs ys; induction xs with
                | nil => simp [countTrue]
                | cons b xs' ihx => cases b with | false => simp [countTrue, ihx] | true => simp [countTrue, ihx]; omega
              rw [happ, happ, hr_cnt α]; omega

end VarTree

/-- Unit-free non-empty disjunction of a list of formulas (defaults to `.ff` only on `[]`). -/
def bigOrNE : List KSForm → KSForm
  | [] => .ff
  | [x] => x
  | x :: y :: rest => .or x (bigOrNE (y :: rest))

/-- Semantic evaluation of `bigOrNE`: agrees with `xs.any (KSForm.eval α)` for all `xs`. -/
theorem eval_bigOrNE (α : Nat → Bool) :
    ∀ xs : List KSForm, (bigOrNE xs).eval α = xs.any (KSForm.eval α)
  | [] => rfl
  | [x] => by simp [bigOrNE]
  | x :: y :: rest => by
      simp only [bigOrNE, KSForm.eval, List.any_cons, eval_bigOrNE α (y :: rest)]

/-- Size bound for `bigOrNE`: `(bigOrNE xs).size ≤ KSForm.listSize xs + xs.length + 1`. -/
theorem size_bigOrNE_le : ∀ xs : List KSForm,
    (bigOrNE xs).size ≤ KSForm.listSize xs + xs.length + 1
  | [] => by simp [bigOrNE, KSForm.size]
  | [x] => by simp [bigOrNE, KSForm.listSize]; omega
  | x :: y :: rest => by
      have ih := size_bigOrNE_le (y :: rest)
      simp only [bigOrNE, KSForm.size, KSForm.listSize, List.length_cons] at ih ⊢; omega

/-- Helper: list of split integers `[lo, lo + 1, ..., hi]` (empty if `hi < lo`). -/
def natRangeIncl (lo hi : Nat) : List Nat :=
  (List.range (hi + 1 - lo)).map (· + lo)

/-- Membership characterization of `natRangeIncl lo hi`. -/
theorem mem_natRangeIncl {lo hi a : Nat} : a ∈ natRangeIncl lo hi ↔ lo ≤ a ∧ a ≤ hi := by
  simp only [natRangeIncl, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨a - lo, by omega, by omega⟩

/-- Length of `natRangeIncl lo hi`. -/
theorem length_natRangeIncl (lo hi : Nat) : (natRangeIncl lo hi).length = hi + 1 - lo := by
  simp [natRangeIncl]

/-- **Unit-Free Divide-and-Conquer Monotone Threshold Formula (`ksTH T t`):**
defined for every `T : VarTree` and `1 ≤ t ≤ T.leaves`, with ZERO `tt` or `ff` constants inside!
- At `T = .leaf v`: `.pos v`.
- At `T = .node l r`: disjunction over all valid splits `a ∈ [t - r.leaves, min t l.leaves]` of
  `ksTH r t` (when `a = 0`), `ksTH l t` (when `a = t`), or `ksTH l a ∧ ksTH r (t - a)` (when `1 ≤ a < t`). -/
def ksTH : VarTree → Nat → KSForm
  | .leaf v, _ => .pos v
  | .node l r, t =>
      let lo := t - r.leaves
      let hi := min t l.leaves
      bigOrNE ((natRangeIncl lo hi).map fun a =>
        if a = 0 then ksTH r t
        else if a = t then ksTH l t
        else .and (ksTH l a) (ksTH r (t - a)))

/-- Threshold formula `ksTH0 T t` extending `ksTH` with `ksTH0 T 0 = .tt`. -/
def ksTH0 (T : VarTree) (t : Nat) : KSForm :=
  if t = 0 then .tt else ksTH T t

/-- Optional-tree threshold formula `ksTH0Opt o t` (`none` represents the empty leaf set,
whose `t = 0` threshold is `.tt`). -/
def ksTH0Opt (o : Option VarTree) (t : Nat) : KSForm :=
  match o with
  | none => .tt
  | some T => ksTH0 T t

/-- Exact top-slice identity: `ksTH (.node l r) (l.leaves + r.leaves) = .and (ksTH l l.leaves) (ksTH r r.leaves)`. -/
theorem ksTH_top_node (l r : VarTree) :
    ksTH (.node l r) (l.leaves + r.leaves) = .and (ksTH l l.leaves) (ksTH r r.leaves) := by
  have hl := l.leaves_pos
  have hr := r.leaves_pos
  have hlo : l.leaves + r.leaves - r.leaves = l.leaves := by omega
  have hhi : min (l.leaves + r.leaves) l.leaves = l.leaves := Nat.min_eq_right (by omega)
  dsimp only [ksTH]
  rw [hlo, hhi]
  have hrng : natRangeIncl l.leaves l.leaves = [l.leaves] := by
    simp [natRangeIncl]
  rw [hrng]
  simp only [List.map_cons, List.map_nil, bigOrNE]
  have hne0 : l.leaves ≠ 0 := by omega
  have hnet : l.leaves ≠ l.leaves + r.leaves := by omega
  simp only [hne0, hnet, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Exact weight semantics of `ksTH T t` for `1 ≤ t ≤ T.leaves`, matching `countTrue`. -/
theorem eval_ksTH_iff (α : Nat → Bool) :
    ∀ (T : VarTree) (t : Nat), 1 ≤ t → t ≤ T.leaves →
      ((ksTH T t).eval α = true ↔ t ≤ countTrue (T.toList.map α))
  | .leaf v, t, h1, h2 => by
      have ht : t = 1 := by dsimp only [VarTree.leaves] at h2; omega
      subst ht; simp only [ksTH, KSForm.eval, VarTree.toList, List.map_cons, List.map_nil, countTrue]
      cases α v <;> simp
  | .node l r, t, h1, h2 => by
      dsimp only [VarTree.leaves] at h2
      dsimp only [ksTH]
      rw [eval_bigOrNE, List.any_eq_true]
      have happ : countTrue ((VarTree.node l r).toList.map α) =
          countTrue (l.toList.map α) + countTrue (r.toList.map α) := by
        simp only [VarTree.toList, List.map_append]
        have h : ∀ xs ys : List Bool, countTrue (xs ++ ys) = countTrue xs + countTrue ys := by
          intro xs ys; induction xs with
          | nil => simp [countTrue]
          | cons b xs' ihx => cases b with
              | false => simp [countTrue, ihx]
              | true => simp [countTrue, ihx]; omega
        exact h _ _
      have hcntL : countTrue (l.toList.map α) ≤ l.leaves := by
        rw [← l.length_toList, ← List.length_map (f := α)]
        have h : ∀ xs : List Bool, countTrue xs ≤ xs.length := by
          intro xs; induction xs with
          | nil => exact Nat.le_refl 0
          | cons b xs' ih => cases b with
              | false => simp [countTrue]; omega
              | true => simp [countTrue]; omega
        exact h _
      have hcntR : countTrue (r.toList.map α) ≤ r.leaves := by
        rw [← r.length_toList, ← List.length_map (f := α)]
        have h : ∀ xs : List Bool, countTrue xs ≤ xs.length := by
          intro xs; induction xs with
          | nil => exact Nat.le_refl 0
          | cons b xs' ih => cases b with
              | false => simp [countTrue]; omega
              | true => simp [countTrue]; omega
        exact h _
      have ht0 : t ≠ 0 := by omega
      rw [happ]
      constructor
      · rintro ⟨f, hf, hev⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
        obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte] at hev
          have hr := (eval_ksTH_iff α r t h1 (by omega)).mp hev; omega
        · by_cases hat : a = t
          · simp only [ha0, ↓reduceIte] at hev; simp only [hat, ↓reduceIte] at hev
            have hl := (eval_ksTH_iff α l t h1 (by omega)).mp hev; omega
          · simp only [ha0, hat, ↓reduceIte, KSForm.eval, Bool.and_eq_true] at hev
            have hl := (eval_ksTH_iff α l a (by omega) (by omega)).mp hev.1
            have hr := (eval_ksTH_iff α r (t - a) (by omega) (by omega)).mp hev.2
            omega
      · intro hsum
        let a := min t (countTrue (l.toList.map α))
        have ha_mem : a ∈ natRangeIncl (t - r.leaves) (min t l.leaves) :=
          mem_natRangeIncl.mpr ⟨by dsimp only [a]; omega, by dsimp only [a]; omega⟩
        refine ⟨_, List.mem_map.mpr ⟨a, ha_mem, rfl⟩, ?_⟩
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte]
          exact (eval_ksTH_iff α r t h1 (by dsimp only [a] at ha0; omega)).mpr
            (by dsimp only [a] at ha0; omega)
        · by_cases hat : a = t
          · rw [hat]; simp only [ht0, ↓reduceIte]
            exact (eval_ksTH_iff α l t h1 (by dsimp only [a] at hat; omega)).mpr
              (by dsimp only [a] at hat; omega)
          · simp only [ha0, hat, ↓reduceIte, KSForm.eval, Bool.and_eq_true]
            exact ⟨(eval_ksTH_iff α l a (by omega) (by dsimp only [a]; omega)).mpr
                (by dsimp only [a]; omega),
              (eval_ksTH_iff α r (t - a) (by dsimp only [a] at hat; omega)
                (by dsimp only [a] at ha0 hat; omega)).mpr
                (by dsimp only [a] at ha0 hat; omega)⟩

/-- Quasipolynomial size bound for `ksTH T t`: `(ksTH T t).size ≤ (4 * (T.leaves + 1)) ^ (T.height + 1)`. -/
theorem size_ksTH_le :
    ∀ (T : VarTree) (t : Nat), 1 ≤ t → t ≤ T.leaves →
      (ksTH T t).size ≤ (4 * (T.leaves + 1)) ^ (T.height + 1)
  | .leaf v, _, _, _ => by
      simp [ksTH, KSForm.size, VarTree.leaves, VarTree.height]
  | .node l r, t, h1, h2 => by
      dsimp only [ksTH, VarTree.leaves, VarTree.height] at h2 ⊢
      have ht0 : t ≠ 0 := by omega
      set lo := t - r.leaves
      set hi := min t l.leaves
      set H := max l.height r.height
      set N := l.leaves + r.leaves + 1
      have hB : ∀ a ∈ natRangeIncl lo hi,
          (if a = 0 then ksTH r t else if a = t then ksTH l t else .and (ksTH l a) (ksTH r (t - a))).size ≤
            2 * (4 * N) ^ (H + 1) + 1 := by
        intro a ha
        obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
        have hPowL : (4 * (l.leaves + 1)) ^ (l.height + 1) ≤ (4 * N) ^ (H + 1) :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.le_max_left _ _) 1))
        have hPowR : (4 * (r.leaves + 1)) ^ (r.height + 1) ≤ (4 * N) ^ (H + 1) :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
        by_cases ha0 : a = 0
        · simp only [ha0, ↓reduceIte]
          have hr := size_ksTH_le r t h1 (by omega)
          omega
        · by_cases hat : a = t
          · simp only [ha0, ↓reduceIte]; simp only [hat, ↓reduceIte]
            have hl := size_ksTH_le l t h1 (by omega)
            omega
          · simp only [ha0, hat, ↓reduceIte, KSForm.size]
            have hl := size_ksTH_le l a (by omega) (by omega)
            have hr := size_ksTH_le r (t - a) (by omega) (by omega)
            omega
      have hlistSz : ∀ (xs : List Nat) (f : Nat → KSForm) (M : Nat),
          (∀ x ∈ xs, (f x).size ≤ M) → KSForm.listSize (xs.map f) ≤ xs.length * M := by
        intro xs f M hM; induction xs with
        | nil => simp [KSForm.listSize]
        | cons x rs ihr =>
            have hx := hM x List.mem_cons_self
            have hr := ihr (fun y hy => hM y (List.mem_cons_of_mem _ hy))
            simp only [List.map_cons, KSForm.listSize, List.length_cons, Nat.add_mul, Nat.one_mul]
            omega
      have h1' := size_bigOrNE_le ((natRangeIncl lo hi).map fun a =>
        if a = 0 then ksTH r t else if a = t then ksTH l t else .and (ksTH l a) (ksTH r (t - a)))
      have h2' := hlistSz (natRangeIncl lo hi)
        (fun a => if a = 0 then ksTH r t else if a = t then ksTH l t else .and (ksTH l a) (ksTH r (t - a)))
        (2 * (4 * N) ^ (H + 1) + 1) hB
      rw [List.length_map] at h1'
      rw [length_natRangeIncl] at h1' h2'
      have hlen_le : hi + 1 - lo ≤ N := by dsimp only [hi, lo, N]; omega
      have hpow_pos : 1 ≤ (4 * N) ^ (H + 1) := Nat.pow_pos (by omega)
      have hmul : (hi + 1 - lo) * (2 * (4 * N) ^ (H + 1) + 1) ≤ N * (3 * (4 * N) ^ (H + 1)) :=
        Nat.mul_le_mul hlen_le (by omega)
      have hstep : N * (3 * (4 * N) ^ (H + 1)) + N + 1 ≤ (4 * N) ^ (H + 2) := by
        rw [Nat.pow_succ (4 * N) (H + 1), Nat.mul_comm ((4 * N) ^ (H + 1)) (4 * N)]
        have heq1 : N * (3 * (4 * N) ^ (H + 1)) = 3 * N * (4 * N) ^ (H + 1) := by ring
        have heq2 : 4 * N * (4 * N) ^ (H + 1) = 3 * N * (4 * N) ^ (H + 1) + N * (4 * N) ^ (H + 1) := by
          ring
        have hN2 : N + 1 ≤ N * (4 * N) ^ (H + 1) := by
          have h4N : 2 ≤ (4 * N) ^ (H + 1) := Nat.le_trans (by omega : 2 ≤ 4 * N)
            (Nat.le_self_pow (Nat.succ_ne_zero H) (4 * N))
          have hm := Nat.mul_le_mul_left N h4N
          dsimp only [N] at hm ⊢; omega
        omega
      have hexp : 1 + H + 1 = H + 2 := by omega
      rw [hexp]
      omega

/-- Size bound for `ksTH0 T t` (`0 ≤ t ≤ T.leaves`). -/
theorem size_ksTH0_le (T : VarTree) (t : Nat) (ht : t ≤ T.leaves) :
    (ksTH0 T t).size ≤ (4 * (T.leaves + 1)) ^ (T.height + 1) := by
  dsimp only [ksTH0]
  by_cases h0 : t = 0
  · simp only [h0, ↓reduceIte, KSForm.size]; exact Nat.pow_pos (by omega)
  · simp only [h0, ↓reduceIte]; exact size_ksTH_le T t (by omega) ht

/-- Size bound for `ksTH0Opt o t` when `o = some T'` satisfies `T'.leaves ≤ L`, `T'.height ≤ H`, `t ≤ T'.leaves`. -/
theorem size_ksTH0Opt_le (o : Option VarTree) (t L H : Nat)
    (h : ∀ T', o = some T' → T'.leaves ≤ L ∧ T'.height ≤ H ∧ t ≤ T'.leaves) :
    (ksTH0Opt o t).size ≤ (4 * (L + 1)) ^ (H + 1) := by
  cases o with
  | none =>
      dsimp only [ksTH0Opt, KSForm.size]; exact Nat.pow_pos (by omega)
  | some T' =>
      obtain ⟨hL, hH, ht⟩ := h T' rfl
      exact Nat.le_trans (size_ksTH0_le T' t ht)
        (Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hH 1)))

/-! ## Section 3: Jeřábek's Cut-Free Analytic `KS⁺` Threshold Slicing (`SKS ≤_{qp} KS⁺`) -/

/-- Convenience abbreviation for the threshold size bound `(4 * (T.leaves + 1)) ^ (T.height + 1)`. -/
def thBound (T : VarTree) : Nat := (4 * (T.leaves + 1)) ^ (T.height + 1)
private theorem thBound_pos (T : VarTree) : 4 ≤ thBound T := by
  have h1 : 4 * (T.leaves + 1) ≤ thBound T :=
    Nat.le_self_pow (Nat.succ_ne_zero T.height) (4 * (T.leaves + 1))
  omega
private theorem thBound_child_left (l r : VarTree) :
    4 * (l.leaves + r.leaves + 1) * thBound l ≤ thBound (.node l r) := by
  dsimp only [thBound, VarTree.leaves, VarTree.height]
  have h1 : (4 * (l.leaves + 1)) ^ (l.height + 1) ≤
      (4 * (l.leaves + r.leaves + 1)) ^ (max l.height r.height + 1) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.le_max_left _ _) 1))
  have hm := Nat.mul_le_mul_left (4 * (l.leaves + r.leaves + 1)) h1
  have hexp : 1 + max l.height r.height + 1 = (max l.height r.height + 1) + 1 := by omega
  conv_rhs => rw [hexp, Nat.pow_succ, Nat.mul_comm]
  exact hm
private theorem thBound_child_right (l r : VarTree) :
    4 * (l.leaves + r.leaves + 1) * thBound r ≤ thBound (.node l r) := by
  dsimp only [thBound, VarTree.leaves, VarTree.height]
  have h1 : (4 * (r.leaves + 1)) ^ (r.height + 1) ≤
      (4 * (l.leaves + r.leaves + 1)) ^ (max l.height r.height + 1) :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
  have hm := Nat.mul_le_mul_left (4 * (l.leaves + r.leaves + 1)) h1
  have hexp : 1 + max l.height r.height + 1 = (max l.height r.height + 1) + 1 := by omega
  conv_rhs => rw [hexp, Nat.pow_succ, Nat.mul_comm]
  exact hm

/-- Single disjunct of `ksTH (.node l r) t` at split index `a`. -/
def thTerm (l r : VarTree) (t a : Nat) : KSForm :=
  if a = 0 then ksTH r t
  else if a = t then ksTH l t
  else .and (ksTH l a) (ksTH r (t - a))
private theorem ksTH_node_eq (l r : VarTree) (t : Nat) :
    ksTH (.node l r) t = bigOrNE ((natRangeIncl (t - r.leaves) (min t l.leaves)).map (thTerm l r t)) := rfl
private theorem listSize_map_ksTH_le (l r : VarTree) (t : Nat) (h1 : 1 ≤ t)
    (h2 : t ≤ l.leaves + r.leaves) :
    let lo := t - r.leaves
    let hi := min t l.leaves
    let terms := (natRangeIncl lo hi).map (thTerm l r t)
    KSForm.listSize terms + terms.length + 1 ≤ thBound (.node l r) := by
  intro lo hi terms
  set H := max l.height r.height
  set N := l.leaves + r.leaves + 1
  have ht0 : t ≠ 0 := by omega
  have hB : ∀ a ∈ natRangeIncl lo hi,
      (thTerm l r t a).size ≤ 2 * (4 * N) ^ (H + 1) + 1 := by
    intro a ha
    dsimp only [thTerm]
    obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
    have hPowL : (4 * (l.leaves + 1)) ^ (l.height + 1) ≤ (4 * N) ^ (H + 1) :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.le_max_left _ _) 1))
    have hPowR : (4 * (r.leaves + 1)) ^ (r.height + 1) ≤ (4 * N) ^ (H + 1) :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (Nat.le_max_right _ _) 1))
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte]; have hr := size_ksTH_le r t h1 (by omega); omega
    · by_cases hat : a = t
      · simp only [ha0, ↓reduceIte]; simp only [hat, ↓reduceIte]
        have hl := size_ksTH_le l t h1 (by omega); omega
      · simp only [ha0, hat, ↓reduceIte, KSForm.size]
        have hl := size_ksTH_le l a (by omega) (by omega)
        have hr := size_ksTH_le r (t - a) (by omega) (by omega); omega
  have hlistSz : ∀ (xs : List Nat) (f : Nat → KSForm) (M : Nat),
      (∀ x ∈ xs, (f x).size ≤ M) → KSForm.listSize (xs.map f) ≤ xs.length * M := by
    intro xs f M hM; induction xs with
    | nil => simp [KSForm.listSize]
    | cons x rs ihr =>
        have hx := hM x List.mem_cons_self
        have hr := ihr (fun y hy => hM y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, KSForm.listSize, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  have h2' := hlistSz (natRangeIncl lo hi) (thTerm l r t)
    (2 * (4 * N) ^ (H + 1) + 1) hB
  have hlen : terms.length = hi + 1 - lo := by
    dsimp only [terms]; rw [List.length_map, length_natRangeIncl]
  rw [length_natRangeIncl] at h2'
  have hlen_le : hi + 1 - lo ≤ N := by dsimp only [hi, lo, N]; omega
  have hpow_pos : 1 ≤ (4 * N) ^ (H + 1) := Nat.pow_pos (by omega)
  have hmul : (hi + 1 - lo) * (2 * (4 * N) ^ (H + 1) + 1) ≤ N * (3 * (4 * N) ^ (H + 1)) :=
    Nat.mul_le_mul hlen_le (by omega)
  have hstep : N * (3 * (4 * N) ^ (H + 1)) + N + 1 ≤ (4 * N) ^ (H + 2) := by
    rw [Nat.pow_succ (4 * N) (H + 1), Nat.mul_comm ((4 * N) ^ (H + 1)) (4 * N)]
    have heq1 : N * (3 * (4 * N) ^ (H + 1)) = 3 * N * (4 * N) ^ (H + 1) := by ring
    have heq2 : 4 * N * (4 * N) ^ (H + 1) = 3 * N * (4 * N) ^ (H + 1) + N * (4 * N) ^ (H + 1) := by ring
    have hN2 : N + 1 ≤ N * (4 * N) ^ (H + 1) := by
      have h4N : 2 ≤ (4 * N) ^ (H + 1) := Nat.le_trans (by omega : 2 ≤ 4 * N)
        (Nat.le_self_pow (Nat.succ_ne_zero H) (4 * N))
      have hm := Nat.mul_le_mul_left N h4N
      dsimp only [N] at hm ⊢; omega
    omega
  dsimp only [thBound, VarTree.leaves, VarTree.height]
  have hexp : 1 + H + 1 = H + 2 := by omega
  change KSForm.listSize terms + terms.length + 1 ≤ (4 * N) ^ (1 + H + 1)
  rw [hexp, hlen]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add h2' hlen_le) 1)
    (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hmul N) 1) hstep)

/-- Pure-`KS` membership weakening into a unit-free disjunction `bigOrNE xs`. -/
theorem ks_bigOrNE_weak_mem {frag : CoSFrag} (x : KSForm) :
    ∀ (xs : List KSForm), x ∈ xs →
      ∃ d : CoSDeriv frag x (bigOrNE xs),
        d.stepCount ≤ 4 * (KSForm.listSize xs + xs.length) ∧
        d.maxFormSize ≤ 2 * (KSForm.listSize xs + xs.length) + 4
  | [], h => by cases h
  | [y], h => by
      have rfl' := List.mem_singleton.mp h; subst rfl'
      refine ⟨.refl x, Nat.zero_le _, ?_⟩
      simp [bigOrNE, CoSDeriv.maxFormSize, KSForm.listSize]; omega
  | y :: z :: rest, h => by
      have hszRest := size_bigOrNE_le (z :: rest)
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨ks_weak_orR x (bigOrNE (z :: rest)), ?_, ?_⟩
        · exact Nat.le_trans (stepCount_ks_weak_orR (frag := frag) x (bigOrNE (z :: rest)))
            (by have hxpos := x.size_pos; simp only [KSForm.listSize, List.length_cons] at hszRest ⊢; omega)
        · exact Nat.le_trans (maxFormSize_ks_weak_orR (frag := frag) x (bigOrNE (z :: rest)))
            (by simp only [KSForm.listSize, List.length_cons] at hszRest ⊢; omega)
      · obtain ⟨dRest, hSc, hMf⟩ := ks_bigOrNE_weak_mem x (z :: rest) hmem
        let dW := ks_weak_orL (frag := frag) y (bigOrNE (z :: rest))
        refine ⟨dRest.trans dW, ?_, ?_⟩
        · have ht := CoSDeriv.stepCount_trans dRest dW
          have hs : dW.stepCount ≤ 2 * y.size + 2 := stepCount_ks_weak_orL y _
          have hypos := y.size_pos
          exact Nat.le_trans (Nat.le_of_eq ht)
            (Nat.le_trans (Nat.add_le_add hSc hs)
              (by simp only [KSForm.listSize, List.length_cons] at hszRest ⊢; omega))
        · have ht := CoSDeriv.maxFormSize_trans dRest dW
          have hm : dW.maxFormSize ≤ y.size + (bigOrNE (z :: rest)).size + 1 :=
            maxFormSize_ks_weak_orL y _
          exact Nat.le_trans (Nat.le_of_eq ht)
            (Nat.max_le.mpr ⟨Nat.le_trans hMf (by simp only [KSForm.listSize, List.length_cons]; omega),
              Nat.le_trans hm (by simp only [KSForm.listSize, List.length_cons] at hszRest ⊢; omega)⟩)

/-- Accumulator helper for `ks_bigOrNE_fold`: contracts each disjunct into `B` eagerly so `B`
never accumulates across the list. -/
private theorem ks_bigOrNE_fold_acc {frag : CoSFrag} (B : KSForm) (S M : Nat) :
    ∀ (xs : List KSForm), xs ≠ [] →
      (∀ x ∈ xs, ∃ d : CoSDeriv frag x B, d.stepCount ≤ S ∧ d.maxFormSize ≤ M) →
      ∃ d : CoSDeriv frag (.or B (bigOrNE xs)) B,
        d.stepCount ≤ xs.length * (S + 6 * B.size + 2) ∧
        d.maxFormSize ≤ KSForm.listSize xs + xs.length + M + 2 * B.size + 6
  | [], hne, _ => absurd rfl hne
  | [x], _, hall => by
      obtain ⟨dx, hsx, hmx⟩ := hall x List.mem_cons_self
      let dC := ks_general_contr (frag := frag) B
      refine ⟨(dx.inCtx (.orR B .hole)).trans dC, ?_, ?_⟩
      · have ht := CoSDeriv.stepCount_trans (dx.inCtx (.orR B .hole)) dC
        have hi := CoSDeriv.stepCount_inCtx (.orR B .hole) dx
        have hc : dC.stepCount ≤ 6 * B.size := stepCount_ks_general_contr B
        exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (· + dC.stepCount) hi)))
          (Nat.le_trans (Nat.add_le_add hsx hc) (by simp only [List.length_singleton, Nat.one_mul]; omega))
      · have ht := CoSDeriv.maxFormSize_trans (dx.inCtx (.orR B .hole)) dC
        have hi := CoSDeriv.maxFormSize_inCtx (.orR B .hole) dx
        have hc : dC.maxFormSize ≤ 2 * B.size + 1 := maxFormSize_ks_general_contr B
        exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (max · dC.maxFormSize) hi)))
          (Nat.max_le.mpr ⟨by simp only [KSCtx.size, KSForm.listSize, List.length_singleton]; omega,
            Nat.le_trans hc (by omega)⟩)
  | x :: y :: rest, _, hall => by
      obtain ⟨dx, hsx, hmx⟩ := hall x List.mem_cons_self
      obtain ⟨dRest, hsR, hmR⟩ := ks_bigOrNE_fold_acc B S M (y :: rest) (List.cons_ne_nil _ _)
        (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      let R := bigOrNE (y :: rest)
      have hRsz : R.size ≤ KSForm.listSize (y :: rest) + (y :: rest).length + 1 :=
        size_bigOrNE_le (y :: rest)
      let d1 : CoSDeriv frag (.or B (.or x R)) (.or (.or B x) R) :=
        ksStep (.orAssocR B x R) rfl
      let d2 : CoSDeriv frag (.or (.or B x) R) (.or (.or B B) R) :=
        dx.inCtx (.orL (.orR B .hole) R)
      let d3 : CoSDeriv frag (.or (.or B B) R) (.or B R) :=
        (ks_general_contr B).inCtx (.orL .hole R)
      refine ⟨d1.trans (d2.trans (d3.trans dRest)), ?_, ?_⟩
      · have ht1 := CoSDeriv.stepCount_trans d1 (d2.trans (d3.trans dRest))
        have ht2 := CoSDeriv.stepCount_trans d2 (d3.trans dRest)
        have ht3 := CoSDeriv.stepCount_trans d3 dRest
        have h1 : d1.stepCount = 1 := rfl
        have h2 : d2.stepCount = dx.stepCount := CoSDeriv.stepCount_inCtx _ _
        have h3 : d3.stepCount ≤ 6 * B.size := by
          dsimp only [d3]; rw [CoSDeriv.stepCount_inCtx]; exact stepCount_ks_general_contr B
        exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg _ (ht2.trans (congrArg _ ht3)))))
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsR ⊢; omega)
      · have ht1 := CoSDeriv.maxFormSize_trans d1 (d2.trans (d3.trans dRest))
        have ht2 := CoSDeriv.maxFormSize_trans d2 (d3.trans dRest)
        have ht3 := CoSDeriv.maxFormSize_trans d3 dRest
        have h1 : d1.maxFormSize ≤ B.size + x.size + R.size + 2 := by
          dsimp only [d1, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill,
            CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
        have h2 : d2.maxFormSize = B.size + 1 + R.size + 1 + dx.maxFormSize := by
          dsimp only [d2]; rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size]
        have h3 : d3.maxFormSize ≤ R.size + 1 + (2 * B.size + 1) := by
          dsimp only [d3]; rw [CoSDeriv.maxFormSize_inCtx]
          have hc := maxFormSize_ks_general_contr (frag := frag) B
          simp only [KSCtx.size]; omega
        have hxpos := x.size_pos
        have hxle : x.size ≤ M := Nat.le_trans dx.start_size_le_maxFormSize hmx
        exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg _ (ht2.trans (congrArg _ ht3)))))
          (by simp only [KSForm.listSize, List.length_cons] at hRsz hmR ⊢; omega)

/-- Pure-`KS` elimination of a non-empty `bigOrNE xs` into any common target `B`. -/
theorem ks_bigOrNE_fold {frag : CoSFrag} (B : KSForm) (S M : Nat) :
    ∀ (xs : List KSForm), xs ≠ [] →
      (∀ x ∈ xs, ∃ d : CoSDeriv frag x B, d.stepCount ≤ S ∧ d.maxFormSize ≤ M) →
      ∃ d : CoSDeriv frag (bigOrNE xs) B,
        d.stepCount ≤ xs.length * (S + 6 * B.size + 2) ∧
        d.maxFormSize ≤ KSForm.listSize xs + xs.length + M + 2 * B.size + 6
  | [], hne, _ => absurd rfl hne
  | [x], _, hall => by
      obtain ⟨dx, hsx, hmx⟩ := hall x List.mem_cons_self
      exact ⟨dx, Nat.le_trans hsx (by simp only [List.length_singleton, Nat.one_mul]; omega),
        Nat.le_trans hmx (by simp only [KSForm.listSize, List.length_singleton]; omega)⟩
  | x :: y :: rest, _, hall => by
      obtain ⟨dx, hsx, hmx⟩ := hall x List.mem_cons_self
      obtain ⟨dAcc, hsA, hmA⟩ := ks_bigOrNE_fold_acc B S M (y :: rest) (List.cons_ne_nil _ _)
        (fun z hz => hall z (List.mem_cons_of_mem _ hz))
      let R := bigOrNE (y :: rest)
      have hRsz : R.size ≤ KSForm.listSize (y :: rest) + (y :: rest).length + 1 :=
        size_bigOrNE_le (y :: rest)
      refine ⟨(dx.inCtx (.orL .hole R)).trans dAcc, ?_, ?_⟩
      · have ht := CoSDeriv.stepCount_trans (dx.inCtx (.orL .hole R)) dAcc
        have hi := CoSDeriv.stepCount_inCtx (.orL .hole R) dx
        exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (· + dAcc.stepCount) hi)))
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsA ⊢; omega)
      · have ht := CoSDeriv.maxFormSize_trans (dx.inCtx (.orL .hole R)) dAcc
        have hi := CoSDeriv.maxFormSize_inCtx (.orL .hole R) dx
        have hxpos := x.size_pos
        exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (max · dAcc.maxFormSize) hi)))
          (by simp only [KSCtx.size, KSForm.listSize, List.length_cons] at hRsz hmA ⊢; omega)

/-- Distributivity of `pos v ∧ _` over `∨` in cut-free analytic `KS⁺` (uses ONLY `ac↑`, ZERO `ai↑`/`aw↑`). -/
theorem ksPlus_dist_pos_or (v : Nat) (A B : KSForm) :
    ∃ d : CoSDeriv .ksPlus (.and (.pos v) (.or A B)) (.or (.and (.pos v) A) (.and (.pos v) B)),
      d.stepCount ≤ 14 ∧ d.maxFormSize ≤ A.size + B.size + 6 := by
  -- `v ∧ (A ∨ B) ⊢_{ac↑} (v ∧ v) ∧ (A ∨ B) ⊢ v ∧ (v ∧ (A ∨ B)) ⊢ v ∧ ((v ∧ A) ∨ B)
  --  ⊢ v ∧ (B ∨ (v ∧ A)) ⊢ (v ∧ B) ∨ (v ∧ A) ⊢ (v ∧ A) ∨ (v ∧ B)`
  let p := KSForm.pos v
  let d1 : CoSDeriv .ksPlus (.and p (.or A B)) (.and (.and p p) (.or A B)) :=
    (CoSDeriv.single (.acUpPos v) rfl).inCtx (.andL .hole (.or A B))
  let d2 : CoSDeriv .ksPlus (.and (.and p p) (.or A B)) (.and p (.and p (.or A B))) :=
    ksStep (.andAssocL p p (.or A B)) rfl
  let d3 : CoSDeriv .ksPlus (.and p (.and p (.or A B))) (.and p (.or (.and p A) B)) :=
    (ksSwitchR p A B).inCtx (.andR p .hole)
  let d4 : CoSDeriv .ksPlus (.and p (.or (.and p A) B)) (.and p (.or B (.and p A))) :=
    (ksStep (.orComm (.and p A) B) rfl).inCtx (.andR p .hole)
  let d5 : CoSDeriv .ksPlus (.and p (.or B (.and p A))) (.or (.and p B) (.and p A)) :=
    ksSwitchR p B (.and p A)
  let d6 : CoSDeriv .ksPlus (.or (.and p B) (.and p A)) (.or (.and p A) (.and p B)) :=
    ksStep (.orComm (.and p B) (.and p A)) rfl
  refine ⟨d1.trans (d2.trans (d3.trans (d4.trans (d5.trans d6)))), ?_, ?_⟩
  · dsimp only [d1, d2, d3, d4, d5, d6, ksSwitchR, ksStep, CoSDeriv.single]
    simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]; omega
  · dsimp only [d1, d2, d3, d4, d5, d6, p, ksSwitchR, ksStep, CoSDeriv.single]
    simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
      KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega

/-- Distributivity of `pos v ∧ _` over any non-empty `bigOrNE xs` in `KS⁺`. -/
theorem ksPlus_dist_pos_bigOrNE (v : Nat) :
    ∀ (xs : List KSForm), xs ≠ [] →
      ∃ d : CoSDeriv .ksPlus (.and (.pos v) (bigOrNE xs))
          (bigOrNE (xs.map fun x => .and (.pos v) x)),
        d.stepCount ≤ 14 * xs.length ∧
        d.maxFormSize ≤ KSForm.listSize xs + 4 * xs.length + 6
  | [], hne => absurd rfl hne
  | [x], _ => ⟨.refl _, Nat.zero_le _, by simp [bigOrNE, CoSDeriv.maxFormSize, KSForm.size, KSForm.listSize]; omega⟩
  | x :: y :: rest, _ => by
      obtain ⟨d1, hs1, hm1⟩ := ksPlus_dist_pos_or v x (bigOrNE (y :: rest))
      obtain ⟨dR, hsR, hmR⟩ := ksPlus_dist_pos_bigOrNE v (y :: rest) (List.cons_ne_nil _ _)
      refine ⟨d1.trans (dR.inCtx (.orR (.and (.pos v) x) .hole)), ?_, ?_⟩
      · have ht := CoSDeriv.stepCount_trans d1 (dR.inCtx (.orR (.and (.pos v) x) .hole))
        have hi := CoSDeriv.stepCount_inCtx (.orR (.and (.pos v) x) .hole) dR
        exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (d1.stepCount + ·) hi)))
          (by simp only [List.length_cons] at hsR ⊢; omega)
      · have ht := CoSDeriv.maxFormSize_trans d1 (dR.inCtx (.orR (.and (.pos v) x) .hole))
        have hi := CoSDeriv.maxFormSize_inCtx (.orR (.and (.pos v) x) .hole) dR
        have hszR := size_bigOrNE_le (y :: rest)
        exact Nat.le_trans (Nat.le_of_eq (ht.trans (congrArg (max d1.maxFormSize) hi)))
          (by simp only [KSCtx.size, KSForm.size, KSForm.listSize, List.length_cons] at hm1 hmR hszR ⊢
              omega)

/-- Pure-`KS` extraction of a single leaf `pos v` from the top conjunction `ksTH T T.leaves`. -/
theorem ks_top_extract_leaf (v : Nat) :
    ∀ (T T' : VarTree), v ∈ T.toList → T.toList.Nodup → T.eraseLeaf v = some T' →
      ∃ d : CoSDeriv .ksPlus (ksTH T T.leaves) (.and (.pos v) (ksTH T' T'.leaves)),
        d.stepCount ≤ 4 * T.leaves ∧
        d.maxFormSize ≤ 4 * T.leaves
  | .leaf u, T', hmem, _, her => by
      have hu : u = v := by simp [VarTree.toList] at hmem; exact hmem.symm
      subst hu; simp [VarTree.eraseLeaf] at her
  | .node l r, T', hmem, hnd, her => by
      dsimp only [VarTree.toList] at hmem hnd
      have hndL := (List.nodup_append.mp hnd).1
      have hndR := (List.nodup_append.mp hnd).2.1
      have htop_sz : ∀ U : VarTree, (ksTH U U.leaves).size = 2 * U.leaves - 1 := by
        intro U; induction U with
        | leaf u => simp [ksTH, VarTree.leaves, KSForm.size]
        | node a b iha ihb =>
            have ha := a.leaves_pos; have hb := b.leaves_pos
            dsimp only [VarTree.leaves]
            rw [ksTH_top_node, KSForm.size, iha, ihb]; omega
      dsimp only [VarTree.leaves]
      rw [ksTH_top_node]
      dsimp only [VarTree.eraseLeaf] at her
      by_cases hL : v ∈ l.toList
      · simp only [hL, ↓reduceIte] at her
        cases hEl : l.eraseLeaf v with
        | none =>
            rw [hEl] at her; injection her with hEq; subst hEq
            have hlEq : l = .leaf v := by
              have hs := VarTree.eraseLeaf_spec v l hL hndL; rw [hEl] at hs; exact hs
            subst hlEq
            refine ⟨.refl _, Nat.zero_le _, ?_⟩
            have hr := htop_sz r; have hrp := r.leaves_pos
            simp only [ksTH, CoSDeriv.maxFormSize, KSForm.size, VarTree.leaves]; omega
        | some l' =>
            rw [hEl] at her; injection her with hEq; subst hEq
            have hlSpec := VarTree.eraseLeaf_spec v l hL hndL; rw [hEl] at hlSpec
            obtain ⟨dL, hsL, hmL⟩ := ks_top_extract_leaf v l l' hL hndL hEl
            dsimp only [VarTree.leaves]; rw [ksTH_top_node]
            let dA := ksStep (frag := .ksPlus) (.andAssocL (.pos v) (ksTH l' l'.leaves) (ksTH r r.leaves)) rfl
            refine ⟨(dL.inCtx (.andL .hole (ksTH r r.leaves))).trans dA, ?_, ?_⟩
            · rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
              have hA : dA.stepCount = 1 := rfl
              have hrp := r.leaves_pos; omega
            · rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx]
              have hl' := htop_sz l'; have hr' := htop_sz r; have hrp := r.leaves_pos
              have hA : dA.maxFormSize ≤ 2 * l'.leaves + 2 * r.leaves + 2 := by
                dsimp only [dA, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill,
                  CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
              simp only [KSCtx.size]; omega
      · simp only [hL, ↓reduceIte] at her
        have hR : v ∈ r.toList := (List.mem_append.mp hmem).resolve_left hL
        cases hEr : r.eraseLeaf v with
        | none =>
            rw [hEr] at her; injection her with hEq; subst hEq
            have hrEq : r = .leaf v := by
              have hs := VarTree.eraseLeaf_spec v r hR hndR; rw [hEr] at hs; exact hs
            subst hrEq
            refine ⟨ksStep (.andComm (ksTH l l.leaves) (.pos v)) rfl, ?_, ?_⟩
            · have hlp := l.leaves_pos
              simp only [ksStep, CoSDeriv.single, CoSDeriv.stepCount, VarTree.leaves]; omega
            · have hl' := htop_sz l; have hlp := l.leaves_pos
              simp only [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill,
                CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size, VarTree.leaves, ksTH] at hl' ⊢
              omega
        | some r' =>
            rw [hEr] at her; injection her with hEq; subst hEq
            have hrSpec := VarTree.eraseLeaf_spec v r hR hndR; rw [hEr] at hrSpec
            obtain ⟨dR, hsR, hmR⟩ := ks_top_extract_leaf v r r' hR hndR hEr
            dsimp only [VarTree.leaves]; rw [ksTH_top_node]
            -- `L ∧ R ⊢ L ∧ (v ∧ R') ⊢ (v ∧ R') ∧ L ⊢ v ∧ (R' ∧ L) ⊢ v ∧ (L ∧ R')`
            let L := ksTH l l.leaves; let R' := ksTH r' r'.leaves
            let d1 := dR.inCtx (.andR L .hole)
            let d2 : CoSDeriv .ksPlus (.and L (.and (.pos v) R')) (.and (.and (.pos v) R') L) :=
              ksStep (.andComm L (.and (.pos v) R')) rfl
            let d3 : CoSDeriv .ksPlus (.and (.and (.pos v) R') L) (.and (.pos v) (.and R' L)) :=
              ksStep (.andAssocL (.pos v) R' L) rfl
            let d4 : CoSDeriv .ksPlus (.and (.pos v) (.and R' L)) (.and (.pos v) (.and L R')) :=
              (ksStep (.andComm R' L) rfl).inCtx (.andR (.pos v) .hole)
            refine ⟨d1.trans (d2.trans (d3.trans d4)), ?_, ?_⟩
            · rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans]
              have h1 : d1.stepCount = dR.stepCount := CoSDeriv.stepCount_inCtx _ _
              have h2 : d2.stepCount = 1 := rfl
              have h3 : d3.stepCount = 1 := rfl
              have h4 : d4.stepCount = 1 := CoSDeriv.stepCount_inCtx _ _
              have hlp := l.leaves_pos; omega
            · rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_trans]
              have hLsz : L.size = 2 * l.leaves - 1 := htop_sz l
              have hR'sz : R'.size = 2 * r'.leaves - 1 := htop_sz r'
              have h1 : d1.maxFormSize = L.size + dR.maxFormSize + 1 := by
                dsimp only [d1]; rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size]; omega
              have h234 : max d2.maxFormSize (max d3.maxFormSize d4.maxFormSize) ≤
                  L.size + R'.size + 3 := by
                dsimp only [d2, d3, d4, ksStep, CoSDeriv.single]
                simp only [CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size,
                  CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
              have hlp := l.leaves_pos; omega
private theorem ks_thTerm_to_pair (l r : VarTree) (t a : Nat) (ht : 1 ≤ t) (ha : a ≤ t) :
    ∃ d : CoSDeriv .ksPlus (thTerm l r t a) (.and (ksTH0 l a) (ksTH0 r (t - a))),
      d.stepCount ≤ 2 ∧
      d.maxFormSize ≤ (ksTH0 l a).size + (ksTH0 r (t - a)).size + 2 := by
  have ht0 : t ≠ 0 := by omega
  by_cases ha0 : a = 0
  · subst ha0
    have hL : thTerm l r t 0 = ksTH r t := by simp [thTerm]
    have hR1 : ksTH0 l 0 = .tt := rfl
    have hR2 : ksTH0 r (t - 0) = ksTH r t := by simp [ksTH0, ht0]
    rw [hL, hR1, hR2]
    exact ⟨(ksStep (.andUnitIntro (ksTH r t)) rfl).trans (ksStep (.andComm (ksTH r t) .tt) rfl),
      by simp [ksStep, CoSDeriv.single],
      by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]; omega⟩
  · by_cases hat : a = t
    · subst hat
      have hL : thTerm l r a a = ksTH l a := by simp [thTerm, ha0]
      have hR1 : ksTH0 l a = ksTH l a := by simp [ksTH0, ha0]
      have hR2 : ksTH0 r (a - a) = .tt := by simp [ksTH0]
      rw [hL, hR1, hR2]
      exact ⟨ksStep (.andUnitIntro (ksTH l a)) rfl,
        by simp [ksStep, CoSDeriv.single],
        by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]; omega⟩
    · have hta : t - a ≠ 0 := by omega
      have hL : thTerm l r t a = .and (ksTH l a) (ksTH r (t - a)) := by simp [thTerm, ha0, hat]
      have hR1 : ksTH0 l a = ksTH l a := by simp [ksTH0, ha0]
      have hR2 : ksTH0 r (t - a) = ksTH r (t - a) := by simp [ksTH0, hta]
      rw [hL, hR1, hR2]
      exact ⟨.refl _, Nat.zero_le _, by simp [CoSDeriv.maxFormSize, KSForm.size]⟩
private theorem ks_pair_to_thTerm (l r : VarTree) (t a : Nat) (ht : 1 ≤ t) (ha : a ≤ t) :
    ∃ d : CoSDeriv .ksPlus (.and (ksTH0 l a) (ksTH0 r (t - a))) (thTerm l r t a),
      d.stepCount ≤ 2 ∧
      d.maxFormSize ≤ (ksTH0 l a).size + (ksTH0 r (t - a)).size + 2 := by
  have ht0 : t ≠ 0 := by omega
  by_cases ha0 : a = 0
  · subst ha0
    have hL : thTerm l r t 0 = ksTH r t := by simp [thTerm]
    have hR1 : ksTH0 l 0 = .tt := rfl
    have hR2 : ksTH0 r (t - 0) = ksTH r t := by simp [ksTH0, ht0]
    rw [hL, hR1, hR2]
    exact ⟨(ksStep (.andComm .tt (ksTH r t)) rfl).trans (ksStep (.andUnitElim (ksTH r t)) rfl),
      by simp [ksStep, CoSDeriv.single],
      by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]; omega⟩
  · by_cases hat : a = t
    · subst hat
      have hL : thTerm l r a a = ksTH l a := by simp [thTerm, ha0]
      have hR1 : ksTH0 l a = ksTH l a := by simp [ksTH0, ha0]
      have hR2 : ksTH0 r (a - a) = .tt := by simp [ksTH0]
      rw [hL, hR1, hR2]
      exact ⟨ksStep (.andUnitElim (ksTH l a)) rfl,
        by simp [ksStep, CoSDeriv.single],
        by simp [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSForm.size]; omega⟩
    · have hta : t - a ≠ 0 := by omega
      have hL : thTerm l r t a = .and (ksTH l a) (ksTH r (t - a)) := by simp [thTerm, ha0, hat]
      have hR1 : ksTH0 l a = ksTH l a := by simp [ksTH0, ha0]
      have hR2 : ksTH0 r (t - a) = ksTH r (t - a) := by simp [ksTH0, hta]
      rw [hL, hR1, hR2]
      exact ⟨.refl _, Nat.zero_le _, by simp [CoSDeriv.maxFormSize, KSForm.size]⟩

/-- Pure-`KS` leaf-to-threshold-1 weakening: if `v ∈ T.toList`, then `pos v ⊢_{KS⁺} ksTH T 1`. -/
private theorem ks_pos_to_th1 (v : Nat) :
    ∀ (T : VarTree), v ∈ T.toList →
      ∃ d : CoSDeriv .ksPlus (.pos v) (ksTH T 1),
        d.stepCount ≤ 16 * thBound T ∧
        d.maxFormSize ≤ 4 * thBound T
  | .leaf u, hmem => by
      have hu : u = v := by simp [VarTree.toList] at hmem; exact hmem.symm
      subst hu
      have hb := thBound_pos (.leaf u)
      exact ⟨.refl _, Nat.zero_le _, by simp [ksTH, CoSDeriv.maxFormSize, KSForm.size]; omega⟩
  | .node l r, hmem => by
      have hlp := l.leaves_pos; have hrp := r.leaves_pos
      have hTermsSz := listSize_map_ksTH_le l r 1 (Nat.le_refl 1) (by omega)
      have hN := thBound_pos (.node l r)
      rcases List.mem_append.mp hmem with hL | hR
      · obtain ⟨dL, hsL, hmL⟩ := ks_pos_to_th1 v l hL
        have hmem1 : ksTH l 1 ∈ (natRangeIncl (1 - r.leaves) (min 1 l.leaves)).map (thTerm l r 1) := by
          refine List.mem_map.mpr ⟨1, mem_natRangeIncl.mpr ⟨by omega, by omega⟩, ?_⟩
          simp [thTerm]
        obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (ksTH l 1) _ hmem1
        have hchL : 4 * (l.leaves + r.leaves + 1) * thBound l ≤ thBound (.node l r) :=
          thBound_child_left l r
        have hLle : 12 * thBound l ≤ thBound (.node l r) := by
          have := Nat.mul_le_mul_right (thBound l) (by omega : 12 ≤ 4 * (l.leaves + r.leaves + 1))
          omega
        refine ⟨dL.trans dW, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dL dW)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dL dW)) (by omega)
      · obtain ⟨dR, hsR, hmR⟩ := ks_pos_to_th1 v r hR
        have hmem0 : ksTH r 1 ∈ (natRangeIncl (1 - r.leaves) (min 1 l.leaves)).map (thTerm l r 1) := by
          refine List.mem_map.mpr ⟨0, mem_natRangeIncl.mpr ⟨by omega, by omega⟩, ?_⟩
          simp [thTerm]
        obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (ksTH r 1) _ hmem0
        have hchR : 4 * (l.leaves + r.leaves + 1) * thBound r ≤ thBound (.node l r) :=
          thBound_child_right l r
        have hRle : 12 * thBound r ≤ thBound (.node l r) := by
          have := Nat.mul_le_mul_right (thBound r) (by omega : 12 ≤ 4 * (l.leaves + r.leaves + 1))
          omega
        refine ⟨dR.trans dW, ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dR dW)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dR dW)) (by omega)
private theorem ks_arith_shift_step {N X B sc1 sc2 sc3 : Nat}
    (hN : 3 ≤ N) (hX : 4 ≤ X) (hB : 4 * N * X ≤ B)
    (h1 : sc1 ≤ 14 * N) (h2 : sc2 ≤ N * (64 * X ^ 2 + 24 * B + 40)) (h3 : sc3 = sc1 + sc2) :
    sc3 ≤ 64 * B ^ 2 := by
  have hBX : X ≤ B := by
    have : 1 * X ≤ 4 * N * X := Nat.mul_le_mul_right X (by omega)
    omega
  have hBN : N ≤ B := by
    have : N * 1 ≤ (4 * N) * X := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsq1 : (4 * N * X) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  have hNX2 : 64 * N * X ^ 2 ≤ 4 * (4 * N * X) ^ 2 := by
    have hEq : 4 * (4 * N * X) ^ 2 = 64 * N * N * X ^ 2 := by ring
    have hmul : 64 * N * X ^ 2 ≤ 64 * N * N * X ^ 2 := by
      have : 64 * N * 1 ≤ 64 * N * N := Nat.mul_le_mul_left (64 * N) (by omega)
      have := Nat.mul_le_mul_right (X ^ 2) this
      simpa [Nat.mul_one] using this
    omega
  have hNB : N * (24 * B + 40) ≤ 34 * B ^ 2 := by
    have h1' : 24 * B + 40 ≤ 34 * B := by omega
    have h2' : N * (34 * B) ≤ B * (34 * B) := Nat.mul_le_mul_right (34 * B) hBN
    have h3' : B * (34 * B) = 34 * B ^ 2 := by ring
    exact Nat.le_trans (Nat.mul_le_mul_left N h1') (by omega)
  have h14 : 14 * N ≤ B ^ 2 := by
    have hB2 : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right B (by omega)
    have h4 : 4 * 4 * N ≤ B := by
      have := Nat.mul_le_mul_left (4 * N) hX
      have : 4 * 4 * N = 4 * N * 4 := by ring
      omega
    omega
  have hdist : N * (64 * X ^ 2 + 24 * B + 40) = 64 * N * X ^ 2 + N * (24 * B + 40) := by ring
  omega

/-- **Lemma M (`ksPlus_th_shift` — Monotonicity Shift in `KS⁺`, ZERO `ai↑`, ZERO `aw↑`):**
for any `VarTree` `T`, variable `v`, and `0 ≤ t < T.leaves`,
`pos v ∧ ksTH0 T t ⊢_{KS⁺} pos v ∨ ksTH T (t + 1)` in size polynomial in `thBound T`. -/
theorem ksPlus_th_shift (v : Nat) :
    ∀ (T : VarTree) (t : Nat), t < T.leaves →
      ∃ d : CoSDeriv .ksPlus (.and (.pos v) (ksTH0 T t)) (.or (.pos v) (ksTH T (t + 1))),
        d.stepCount ≤ 64 * (thBound T) ^ 2 ∧
        d.maxFormSize ≤ 16 * thBound T
  | T, 0, hlt => by
      have hSz : (ksTH T 1).size ≤ thBound T := size_ksTH_le T 1 (Nat.le_refl 1) hlt
      have hB := thBound_pos T
      let d1 : CoSDeriv .ksPlus (.and (.pos v) .tt) (.pos v) := ksStep (.andUnitElim (.pos v)) rfl
      let d2 : CoSDeriv .ksPlus (.pos v) (.or (.pos v) (ksTH T 1)) := ks_weak_orR (.pos v) (ksTH T 1)
      refine ⟨d1.trans d2, ?_, ?_⟩
      · have hs2 : d2.stepCount ≤ 2 * (ksTH T 1).size + 1 := stepCount_ks_weak_orR (.pos v) _
        have h1 : d1.stepCount = 1 := rfl
        have hsq : thBound T ≤ (thBound T) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans d1 d2)) (by omega)
      · have hm2 : d2.maxFormSize ≤ (KSForm.pos v).size + (ksTH T 1).size + 1 :=
          maxFormSize_ks_weak_orR (.pos v) _
        have h1 : d1.maxFormSize = 3 := rfl
        exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans d1 d2)) (by
          simp only [KSForm.size] at hm2; omega)
  | .leaf u, t + 1, hlt => by simp [VarTree.leaves] at hlt
  | .node l r, t + 1, hlt => by
      have hlp := l.leaves_pos; have hrp := r.leaves_pos
      dsimp only [VarTree.leaves] at hlt
      set t' := t + 1
      have ht'1 : 1 ≤ t' := by omega
      have ht'le : t' ≤ l.leaves + r.leaves := by omega
      have ht'1le : t' + 1 ≤ l.leaves + r.leaves := by omega
      have hksEq : ksTH0 (.node l r) t' = ksTH (.node l r) t' := by
        dsimp only [ksTH0, t']; rfl
      rw [hksEq, ksTH_node_eq l r t']
      set lo := t' - r.leaves
      set hi := min t' l.leaves
      set terms := (natRangeIncl lo hi).map (thTerm l r t')
      have hTermsNe : terms ≠ [] := by
        intro h; have := congrArg List.length h
        dsimp only [terms] at this; rw [List.length_map, length_natRangeIncl] at this
        simp only [List.length_nil] at this; dsimp only [lo, hi] at this; omega
      have hTermsLen : terms.length ≤ l.leaves + r.leaves + 1 := by
        dsimp only [terms]; rw [List.length_map, length_natRangeIncl]; dsimp only [lo, hi]; omega
      have hTermsSz : KSForm.listSize terms + terms.length + 1 ≤ thBound (.node l r) :=
        listSize_map_ksTH_le l r t' ht'1 ht'le
      have hTgtTermsSz := listSize_map_ksTH_le l r (t' + 1) (by omega) ht'1le
      have hTgtSz : (ksTH (.node l r) (t' + 1)).size ≤ thBound (.node l r) :=
        size_ksTH_le (.node l r) (t' + 1) (by omega) ht'1le
      obtain ⟨dDist, hsDist, hmDist⟩ := ksPlus_dist_pos_bigOrNE v terms hTermsNe
      set N := l.leaves + r.leaves + 1
      set X := max (thBound l) (thBound r)
      set B := thBound (.node l r)
      have hXpos : 4 ≤ X := Nat.le_trans (thBound_pos l) (Nat.le_max_left _ _)
      have hBX : 4 * N * X ≤ B := by
        dsimp only [X, B, N]
        rcases Nat.le_total (thBound l) (thBound r) with hlr | hrl
        · rw [Nat.max_eq_right hlr]; exact thBound_child_right l r
        · rw [Nat.max_eq_left hrl]; exact thBound_child_left l r
      have hBpos : 4 ≤ B := thBound_pos (.node l r)
      -- Handle each disjunct `pos v ∧ thTerm l r t' a`
      have hEach : ∀ f ∈ terms.map (fun x => KSForm.and (.pos v) x),
          ∃ d : CoSDeriv .ksPlus f (.or (.pos v) (ksTH (.node l r) (t' + 1))),
            d.stepCount ≤ 64 * X ^ 2 + 16 * B + 20 ∧
            d.maxFormSize ≤ 3 * B + 16 * X + 16 := by
        intro f hf
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
        have hLa : (ksTH0 l a).size ≤ X :=
          Nat.le_trans (size_ksTH0_le l a (by dsimp only [hi] at hhi; omega)) (Nat.le_max_left _ _)
        have hRb : (ksTH0 r (t' - a)).size ≤ X :=
          Nat.le_trans (size_ksTH0_le r (t' - a) (by dsimp only [lo] at hlo; omega)) (Nat.le_max_right _ _)
        obtain ⟨dPair, hsPair, hmPair⟩ := ks_thTerm_to_pair l r t' a ht'1 (by dsimp only [hi] at hhi; omega)
        by_cases haL : a < l.leaves
        · obtain ⟨dIH, hsIH, hmIH⟩ := ksPlus_th_shift v l a haL
          have hthL1 : (ksTH l (a + 1)).size ≤ X :=
            Nat.le_trans (size_ksTH_le l (a + 1) (by omega) (by omega)) (Nat.le_max_left _ _)
          have hmemTgt : thTerm l r (t' + 1) (a + 1) ∈
              (natRangeIncl (t' + 1 - r.leaves) (min (t' + 1) l.leaves)).map (thTerm l r (t' + 1)) :=
            List.mem_map.mpr ⟨a + 1, mem_natRangeIncl.mpr
              ⟨by dsimp only [lo] at hlo; omega, by omega⟩, rfl⟩
          obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l r (t' + 1) (a + 1) (by omega)
            (by dsimp only [hi] at hhi; omega)
          have hEqR : t' + 1 - (a + 1) = t' - a := by omega
          have hEqL : ksTH0 l (a + 1) = ksTH l (a + 1) := by simp [ksTH0]
          obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus)
            (thTerm l r (t' + 1) (a + 1)) _ hmemTgt
          -- Chain: `v ∧ thTerm ⊢ v ∧ (La ∧ Rb) ⊢ (v ∧ La) ∧ Rb ⊢ (v ∨ L_{a+1}) ∧ Rb
          --         ⊢ (L_{a+1} ∨ v) ∧ Rb ⊢ (L_{a+1} ∧ Rb) ∨ v ⊢ v ∨ (L_{a+1} ∧ Rb) ⊢ v ∨ thTerm ⊢ v ∨ T_{t'+1}`
          let La := ksTH0 l a; let Rb := ksTH0 r (t' - a); let La1 := ksTH l (a + 1)
          let d1 := dPair.inCtx (.andR (.pos v) .hole)
          let d2 : CoSDeriv .ksPlus (.and (.pos v) (.and La Rb)) (.and (.and (.pos v) La) Rb) :=
            ksStep (.andAssocR (.pos v) La Rb) rfl
          let d3 := dIH.inCtx (.andL .hole Rb)
          let d4 : CoSDeriv .ksPlus (.and (.or (.pos v) La1) Rb) (.or (.pos v) (.and La1 Rb)) :=
            ((ksStep (.orComm (.pos v) La1) rfl).inCtx (.andL .hole Rb)).trans <|
            (ksStep (.switch La1 (.pos v) Rb) rfl).trans <|
            ksStep (.orComm (.and La1 Rb) (.pos v)) rfl
          let dBack' : CoSDeriv .ksPlus (.and La1 Rb) (thTerm l r (t' + 1) (a + 1)) :=
            (CoSDeriv.castEq (by rw [hEqL, hEqR])).trans dBack
          let d5 := (dBack'.trans dW).inCtx (.orR (.pos v) .hole)
          refine ⟨d1.trans (d2.trans (d3.trans (d4.trans d5))), ?_, ?_⟩
          · have ht1 := CoSDeriv.stepCount_trans d1 (d2.trans (d3.trans (d4.trans d5)))
            have ht2 := CoSDeriv.stepCount_trans d2 (d3.trans (d4.trans d5))
            have ht3 := CoSDeriv.stepCount_trans d3 (d4.trans d5)
            have ht4 := CoSDeriv.stepCount_trans d4 d5
            have h1 : d1.stepCount = dPair.stepCount := CoSDeriv.stepCount_inCtx _ _
            have h2 : d2.stepCount = 1 := rfl
            have h3 : d3.stepCount = dIH.stepCount := CoSDeriv.stepCount_inCtx _ _
            have h4 : d4.stepCount = 3 := rfl
            have h5 : d5.stepCount = dBack.stepCount + dW.stepCount := by
              dsimp only [d5, dBack']
              rw [CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans,
                CoSDeriv.stepCount_castEq]; omega
            have hX2 : (thBound l) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_left _ _) 2
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg _ (ht2.trans
              (congrArg _ (ht3.trans (congrArg _ ht4))))))) (by omega)
          · have ht1 := CoSDeriv.maxFormSize_trans d1 (d2.trans (d3.trans (d4.trans d5)))
            have ht2 := CoSDeriv.maxFormSize_trans d2 (d3.trans (d4.trans d5))
            have ht3 := CoSDeriv.maxFormSize_trans d3 (d4.trans d5)
            have ht4 := CoSDeriv.maxFormSize_trans d4 d5
            have h1 : d1.maxFormSize = 2 + dPair.maxFormSize := by
              dsimp only [d1]; rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size, KSForm.size]
            have h2 : d2.maxFormSize ≤ La.size + Rb.size + 4 := by
              dsimp only [d2, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill,
                CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
            have h3 : d3.maxFormSize = Rb.size + 1 + dIH.maxFormSize := by
              dsimp only [d3]; rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size]
            have h4 : d4.maxFormSize ≤ La1.size + Rb.size + 4 := by
              dsimp only [d4, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]; omega
            have h5 : d5.maxFormSize ≤ 2 + max (La1.size + Rb.size + 2) dW.maxFormSize := by
              dsimp only [d5, dBack']
              rw [CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize_trans,
                CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
              have hEqLsz : (ksTH0 l (a + 1)).size = La1.size := congrArg KSForm.size hEqL
              have hEqRsz : (ksTH0 r (t' + 1 - (a + 1))).size = Rb.size :=
                congrArg (fun k => (ksTH0 r k).size) hEqR
              simp only [KSCtx.size, KSForm.size] at hmBack ⊢; omega
            have hXl : thBound l ≤ X := Nat.le_max_left _ _
            have hXB : X ≤ B := by
              have := Nat.mul_le_mul_right X (by omega : 1 ≤ 4 * N); omega
            dsimp only [La, Rb, La1] at h2 h3 h4 h5
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg _ (ht2.trans
              (congrArg _ (ht3.trans (congrArg _ ht4))))))) (by omega)
        · have hbR : t' - a < r.leaves := by omega
          obtain ⟨dIH, hsIH, hmIH⟩ := ksPlus_th_shift v r (t' - a) hbR
          have hthR1 : (ksTH r (t' - a + 1)).size ≤ X :=
            Nat.le_trans (size_ksTH_le r (t' - a + 1) (by omega) (by omega)) (Nat.le_max_right _ _)
          have hmemTgt : thTerm l r (t' + 1) a ∈
              (natRangeIncl (t' + 1 - r.leaves) (min (t' + 1) l.leaves)).map (thTerm l r (t' + 1)) :=
            List.mem_map.mpr ⟨a, mem_natRangeIncl.mpr
              ⟨by omega, by dsimp only [hi] at hhi; omega⟩, rfl⟩
          obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l r (t' + 1) a (by omega)
            (by dsimp only [hi] at hhi; omega)
          have hEqR : t' + 1 - a = t' - a + 1 := by dsimp only [hi] at hhi; omega
          have hEqR0 : ksTH0 r (t' + 1 - a) = ksTH r (t' - a + 1) := by
            rw [hEqR]; simp [ksTH0]
          obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus)
            (thTerm l r (t' + 1) a) _ hmemTgt
          -- `v ∧ thTerm ⊢ v ∧ (La ∧ Rb) ⊢ La ∧ (v ∧ Rb) ⊢ La ∧ (v ∨ R_{b+1}) ⊢ v ∨ (La ∧ R_{b+1}) ⊢ v ∨ T_{t'+1}`
          let La := ksTH0 l a; let Rb := ksTH0 r (t' - a); let Rb1 := ksTH r (t' - a + 1)
          let d1 := dPair.inCtx (.andR (.pos v) .hole)
          let d2 : CoSDeriv .ksPlus (.and (.pos v) (.and La Rb)) (.and La (.and (.pos v) Rb)) :=
            (ksStep (.andAssocR (.pos v) La Rb) rfl).trans <|
            ((ksStep (.andComm (.pos v) La) rfl).inCtx (.andL .hole Rb)).trans <|
            ksStep (.andAssocL La (.pos v) Rb) rfl
          let d3 := dIH.inCtx (.andR La .hole)
          let d4 : CoSDeriv .ksPlus (.and La (.or (.pos v) Rb1)) (.or (.pos v) (.and La Rb1)) :=
            ((ksStep (.orComm (.pos v) Rb1) rfl).inCtx (.andR La .hole)).trans <|
            (ksSwitchR La Rb1 (.pos v)).trans <|
            ksStep (.orComm (.and La Rb1) (.pos v)) rfl
          let dBack' : CoSDeriv .ksPlus (.and La Rb1) (thTerm l r (t' + 1) a) :=
            (CoSDeriv.castEq (by rw [hEqR0])).trans dBack
          let d5 := (dBack'.trans dW).inCtx (.orR (.pos v) .hole)
          refine ⟨d1.trans (d2.trans (d3.trans (d4.trans d5))), ?_, ?_⟩
          · have ht1 := CoSDeriv.stepCount_trans d1 (d2.trans (d3.trans (d4.trans d5)))
            have ht2 := CoSDeriv.stepCount_trans d2 (d3.trans (d4.trans d5))
            have ht3 := CoSDeriv.stepCount_trans d3 (d4.trans d5)
            have ht4 := CoSDeriv.stepCount_trans d4 d5
            have h1 : d1.stepCount = dPair.stepCount := CoSDeriv.stepCount_inCtx _ _
            have h2 : d2.stepCount = 3 := rfl
            have h3 : d3.stepCount = dIH.stepCount := CoSDeriv.stepCount_inCtx _ _
            have h4 : d4.stepCount ≤ 8 := by
              dsimp only [d4, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]
              omega
            have h5 : d5.stepCount = dBack.stepCount + dW.stepCount := by
              dsimp only [d5, dBack']
              rw [CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans,
                CoSDeriv.stepCount_castEq]; omega
            have hX2 : (thBound r) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_right _ _) 2
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg _ (ht2.trans
              (congrArg _ (ht3.trans (congrArg _ ht4))))))) (by omega)
          · have ht1 := CoSDeriv.maxFormSize_trans d1 (d2.trans (d3.trans (d4.trans d5)))
            have ht2 := CoSDeriv.maxFormSize_trans d2 (d3.trans (d4.trans d5))
            have ht3 := CoSDeriv.maxFormSize_trans d3 (d4.trans d5)
            have ht4 := CoSDeriv.maxFormSize_trans d4 d5
            have h1 : d1.maxFormSize = 2 + dPair.maxFormSize := by
              dsimp only [d1]; rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size, KSForm.size]
            have h2 : d2.maxFormSize ≤ La.size + Rb.size + 4 := by
              dsimp only [d2, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]; omega
            have h3 : d3.maxFormSize = La.size + 1 + dIH.maxFormSize := by
              dsimp only [d3]; rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size]
            have h4 : d4.maxFormSize ≤ La.size + Rb1.size + 4 := by
              dsimp only [d4, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]; omega
            have h5 : d5.maxFormSize ≤ 2 + max (La.size + Rb1.size + 2) dW.maxFormSize := by
              dsimp only [d5, dBack']
              rw [CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize_trans,
                CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
              have hEqRsz : (ksTH0 r (t' + 1 - a)).size = Rb1.size := congrArg KSForm.size hEqR0
              dsimp only [La] at hmBack ⊢
              simp only [KSCtx.size, KSForm.size] at hmBack ⊢; omega
            have hXr : thBound r ≤ X := Nat.le_max_right _ _
            have hXB : X ≤ B := by
              have := Nat.mul_le_mul_right X (by omega : 1 ≤ 4 * N); omega
            dsimp only [La, Rb, Rb1] at h2 h3 h4 h5
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg _ (ht2.trans
              (congrArg _ (ht3.trans (congrArg _ ht4))))))) (by omega)
      have hMapNe : terms.map (fun x => KSForm.and (.pos v) x) ≠ [] := by
        intro h; exact hTermsNe (List.map_eq_nil_iff.mp h)
      obtain ⟨dFold, hsFold, hmFold⟩ := ks_bigOrNE_fold (.or (.pos v) (ksTH (.node l r) (t' + 1)))
        (64 * X ^ 2 + 16 * B + 20) (3 * B + 16 * X + 16)
        (terms.map fun x => .and (.pos v) x) hMapNe hEach
      refine ⟨dDist.trans dFold, ?_, ?_⟩
      · rw [CoSDeriv.stepCount_trans]
        rw [List.length_map] at hsFold
        have hFold' : dFold.stepCount ≤ N * (64 * X ^ 2 + 24 * B + 40) := by
          have h1 : (64 * X ^ 2 + 16 * B + 20) + 6 * (KSForm.or (.pos v) (ksTH (.node l r) (t' + 1))).size + 2 ≤
              64 * X ^ 2 + 24 * B + 40 := by
            simp only [KSForm.size]; omega
          exact Nat.le_trans hsFold (Nat.mul_le_mul hTermsLen h1)
        exact ks_arith_shift_step (by omega) hXpos hBX (by omega) hFold' rfl
      · rw [CoSDeriv.maxFormSize_trans]
        have hMapSz : KSForm.listSize (terms.map fun x => KSForm.and (.pos v) x) =
            KSForm.listSize terms + 2 * terms.length := by
          have hgen : ∀ xs : List KSForm,
              KSForm.listSize (xs.map fun x => KSForm.and (.pos v) x) =
                KSForm.listSize xs + 2 * xs.length := by
            intro xs; induction xs with
            | nil => rfl
            | cons y ys ihy => simp [KSForm.listSize, KSForm.size, ihy]; omega
          exact hgen terms
        have hMapLen : (terms.map fun x => KSForm.and (.pos v) x).length = terms.length :=
          List.length_map _
        have hNleB : 12 * X ≤ B := by
          have := Nat.mul_le_mul_right X (by omega : 12 ≤ 4 * N); omega
        have hNleB2 : 4 * N ≤ B := by
          have := Nat.mul_le_mul_left (4 * N) (by omega : 1 ≤ X); omega
        have hLenN : terms.length ≤ N := hTermsLen
        rw [hMapSz, hMapLen] at hmFold
        simp only [KSForm.size] at hmFold
        omega
private theorem thBound_mono {L₁ L₂ H₁ H₂ : Nat} (hL : L₁ ≤ L₂) (hH : H₁ ≤ H₂) :
    (4 * (L₁ + 1)) ^ (H₁ + 1) ≤ (4 * (L₂ + 1)) ^ (H₂ + 1) :=
  Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
private theorem ks_arith_extract_step {N X B sc : Nat}
    (hN : 3 ≤ N) (hX : 4 ≤ X) (hB : 4 * N * X ≤ B)
    (h1 : sc ≤ N * (128 * X ^ 2 + 24 * B + 60)) :
    sc ≤ 128 * B ^ 2 := by
  have hBN : N ≤ B := by
    have : N * 1 ≤ (4 * N) * X := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hsq : (4 * N * X) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hB 2
  have hNX2 : 128 * N * X ^ 2 ≤ 8 * (4 * N * X) ^ 2 := by
    have hEq : 8 * (4 * N * X) ^ 2 = 128 * N * N * X ^ 2 := by ring
    have hmul : 128 * N * X ^ 2 ≤ 128 * N * N * X ^ 2 := by
      have := Nat.mul_le_mul_right (X ^ 2) (Nat.mul_le_mul_left (128 * N) (by omega : 1 ≤ N))
      simpa [Nat.mul_one] using this
    omega
  have hNB : N * (24 * B + 60) ≤ 39 * B ^ 2 := by
    have hB4 : 4 ≤ B := by
      have : 4 * 3 * 4 ≤ 4 * N * X := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN) hX
      omega
    have h1' : 24 * B + 60 ≤ 39 * B := by omega
    have h2' : N * (39 * B) ≤ B * (39 * B) := Nat.mul_le_mul_right (39 * B) hBN
    have h3' : B * (39 * B) = 39 * B ^ 2 := by ring
    exact Nat.le_trans (Nat.mul_le_mul_left N h1') (by omega)
  have hdist : N * (128 * X ^ 2 + 24 * B + 60) = 128 * N * X ^ 2 + N * (24 * B + 60) := by ring
  omega
private theorem ksPlus_th_extract_right (v : Nat) (l r : VarTree) (t : Nat)
    (hL : v ∉ l.toList) (hR : v ∈ r.toList) (hndR : r.toList.Nodup)
    (hlt : t + 1 < l.leaves + r.leaves)
    (ihR : ∀ t₀ < r.leaves, ∃ d : CoSDeriv .ksPlus (ksTH0 r t₀) (.or (.pos v) (ksTH0Opt (r.eraseLeaf v) t₀)),
      d.stepCount ≤ 128 * (thBound r) ^ 2 ∧ d.maxFormSize ≤ 32 * thBound r) :
    ∃ d : CoSDeriv .ksPlus (ksTH0 (.node l r) (t + 1))
        (.or (.pos v) (ksTH0Opt ((VarTree.node l r).eraseLeaf v) (t + 1))),
      d.stepCount ≤ 128 * (thBound (.node l r)) ^ 2 ∧ d.maxFormSize ≤ 32 * thBound (.node l r) := by
  have hlp := l.leaves_pos; have hrp := r.leaves_pos
  set t' := t + 1
  have ht'1 : 1 ≤ t' := by omega
  have ht'le : t' ≤ l.leaves + r.leaves := by omega
  set lo := t' - r.leaves; set hi := min t' l.leaves; set terms := (natRangeIncl lo hi).map (thTerm l r t')
  have hTermsNe : terms ≠ [] := by
    intro h; have := congrArg List.length h; dsimp only [terms] at this
    rw [List.length_map, length_natRangeIncl] at this
    simp only [List.length_nil] at this; dsimp only [lo, hi] at this; omega
  have hTermsLen : terms.length ≤ l.leaves + r.leaves + 1 := by
    dsimp only [terms]; rw [List.length_map, length_natRangeIncl]; dsimp only [lo, hi]; omega
  have hTermsSz : KSForm.listSize terms + terms.length + 1 ≤ thBound (.node l r) :=
    listSize_map_ksTH_le l r t' ht'1 ht'le
  set N := l.leaves + r.leaves + 1; set X := max (thBound l) (thBound r); set B := thBound (.node l r)
  have hXpos : 4 ≤ X := Nat.le_trans (thBound_pos l) (Nat.le_max_left _ _)
  have hBpos : 4 ≤ B := thBound_pos (.node l r)
  have hBX : 4 * N * X ≤ B := by
    dsimp only [X, B, N]; rcases Nat.le_total (thBound l) (thBound r) with hlr | hrl
    · rw [Nat.max_eq_right hlr]; exact thBound_child_right l r
    · rw [Nat.max_eq_left hrl]; exact thBound_child_left l r
  have h12X : 12 * X ≤ B := by have := Nat.mul_le_mul_right X (by omega : 12 ≤ 4 * N); omega
  have hksEq : ksTH0 (.node l r) t' = bigOrNE terms := by
    change (if t' = 0 then .tt else ksTH (.node l r) t') = _; simp [t', ksTH_node_eq, terms, lo, hi]
  rw [hksEq]
  have hErNode : (VarTree.node l r).eraseLeaf v =
      match r.eraseLeaf v with | none => some l | some r' => some (.node l r') := by
    simp [VarTree.eraseLeaf, hL]
  rw [hErNode]
  cases hEr : r.eraseLeaf v with
  | none =>
      have hrEq : r = .leaf v := by
        have hs := VarTree.eraseLeaf_spec v r hR hndR; rw [hEr] at hs; exact hs
      subst hrEq
      have ht'L : t' ≤ l.leaves := by dsimp only [VarTree.leaves] at hlt; omega
      have hTgtEq : ksTH0Opt (some l) t' = ksTH l t' := by simp [ksTH0Opt, ksTH0, t']
      rw [hTgtEq]
      have hLsz : (ksTH l t').size ≤ X :=
        Nat.le_trans (size_ksTH_le l t' ht'1 ht'L) (Nat.le_max_left _ _)
      have hEach : ∀ f ∈ terms, ∃ d : CoSDeriv .ksPlus f (.or (.pos v) (ksTH l t')),
          d.stepCount ≤ 128 * X ^ 2 + 16 * B + 20 ∧ d.maxFormSize ≤ 4 * B + 16 * X + 16 := by
        intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
        obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
        have haGe : t' - 1 ≤ a := by dsimp only [lo, VarTree.leaves] at hlo; omega
        have haLe : a ≤ t' := by dsimp only [hi] at hhi; omega
        by_cases hat : a = t'
        · rw [hat]
          have hEq : thTerm l (.leaf v) t' t' = ksTH l t' := by simp [thTerm, show t' ≠ 0 by omega]
          rw [hEq]
          refine ⟨ks_weak_orL (.pos v) (ksTH l t'), ?_, ?_⟩
          · exact Nat.le_trans (stepCount_ks_weak_orL (.pos v) _)
              (by simp only [KSForm.size]; omega)
          · exact Nat.le_trans (maxFormSize_ks_weak_orL (.pos v) _)
              (by simp only [KSForm.size]; omega)
        · have haEq : a = t' - 1 := by omega
          rw [haEq]
          by_cases ht1 : t' = 1
          · have hEq : thTerm l (.leaf v) t' (t' - 1) = .pos v := by simp [thTerm, ht1, ksTH]
            rw [hEq]
            refine ⟨ks_weak_orR (.pos v) (ksTH l t'), ?_, ?_⟩
            · have hX2 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
              exact Nat.le_trans (stepCount_ks_weak_orR (.pos v) _) (by omega)
            · exact Nat.le_trans (maxFormSize_ks_weak_orR (.pos v) _)
                (by simp only [KSForm.size]; omega)
          · have hEq : thTerm l (.leaf v) t' (t' - 1) = .and (ksTH0 l (t' - 1)) (.pos v) := by
              simp [thTerm, show t' - 1 ≠ 0 by omega, show t' - 1 ≠ t' by omega, ksTH, ksTH0]
            rw [hEq]
            obtain ⟨dS, hsS, hmS⟩ := ksPlus_th_shift v l (t' - 1) (by omega)
            have hSub : t' - 1 + 1 = t' := by omega
            have hXl : thBound l ≤ X := Nat.le_max_left _ _
            have hX2 : (thBound l) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hXl 2
            have hL1sz : (ksTH0 l (t' - 1)).size ≤ X :=
              Nat.le_trans (size_ksTH0_le l (t' - 1) (by omega)) (Nat.le_max_left _ _)
            let dC : CoSDeriv .ksPlus (.and (ksTH0 l (t' - 1)) (.pos v)) (.and (.pos v) (ksTH0 l (t' - 1))) :=
              ksStep (.andComm (ksTH0 l (t' - 1)) (.pos v)) rfl
            refine ⟨dC.trans (dS.trans (CoSDeriv.castEq (by rw [hSub]))), ?_, ?_⟩
            · dsimp only [dC, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq, CoSDeriv.stepCount]
              omega
            · dsimp only [dC, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq,
                CoSDeriv.maxFormSize, KSCtx.fill, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
              have hEnd := dS.end_size_le_maxFormSize; simp only [KSForm.size] at hEnd ⊢; omega
      obtain ⟨dF, hsF, hmF⟩ := ks_bigOrNE_fold (.or (.pos v) (ksTH l t'))
        (128 * X ^ 2 + 16 * B + 20) (4 * B + 16 * X + 16) terms hTermsNe hEach
      refine ⟨dF, ?_, ?_⟩
      · have h1 : (128 * X ^ 2 + 16 * B + 20) + 6 * (KSForm.or (.pos v) (ksTH l t')).size + 2 ≤
            128 * X ^ 2 + 24 * B + 60 := by simp only [KSForm.size]; omega
        exact ks_arith_extract_step (by omega) hXpos hBX
          (Nat.le_trans hsF (Nat.mul_le_mul hTermsLen h1))
      · simp only [KSForm.size] at hmF; omega
  | some r' =>
      have hrp' := r'.leaves_pos
      have hrSpec := VarTree.eraseLeaf_spec v r hR hndR; rw [hEr] at hrSpec
      have hTgtB : thBound (.node l r') ≤ B := by
        dsimp only [B, thBound, VarTree.leaves, VarTree.height]
        exact thBound_mono (by omega) (by omega)
      have hTgtTermsSz : KSForm.listSize ((natRangeIncl (t' - r'.leaves) (min t' l.leaves)).map
          (thTerm l r' t')) + ((natRangeIncl (t' - r'.leaves) (min t' l.leaves)).map
          (thTerm l r' t')).length + 1 ≤ B :=
        Nat.le_trans (listSize_map_ksTH_le l r' t' ht'1 (by omega)) hTgtB
      have hTgtEq : ksTH0Opt (some (.node l r')) t' = ksTH (.node l r') t' := by
        simp [ksTH0Opt, ksTH0, t']
      rw [hTgtEq]
      have hTgtSz : (ksTH (.node l r') t').size ≤ B :=
        Nat.le_trans (size_ksTH_le (.node l r') t' ht'1 (by dsimp only [VarTree.leaves]; omega)) hTgtB
      have hEach : ∀ f ∈ terms, ∃ d : CoSDeriv .ksPlus f (.or (.pos v) (ksTH (.node l r') t')),
          d.stepCount ≤ 128 * X ^ 2 + 16 * B + 40 ∧ d.maxFormSize ≤ 5 * B + 32 * X + 24 := by
        intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
        obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
        have hLa : (ksTH0 l a).size ≤ X :=
          Nat.le_trans (size_ksTH0_le l a (by dsimp only [hi] at hhi; omega)) (Nat.le_max_left _ _)
        have hRb : (ksTH0 r (t' - a)).size ≤ X :=
          Nat.le_trans (size_ksTH0_le r (t' - a) (by dsimp only [lo] at hlo; omega)) (Nat.le_max_right _ _)
        obtain ⟨dPair, hsPair, hmPair⟩ := ks_thTerm_to_pair l r t' a ht'1 (by dsimp only [hi] at hhi; omega)
        by_cases hbR : t' - a < r.leaves
        · obtain ⟨dIH0, hsIH, hmIH⟩ := ihR (t' - a) hbR
          let dIH : CoSDeriv .ksPlus (ksTH0 r (t' - a)) (.or (.pos v) (ksTH0 r' (t' - a))) :=
            dIH0.trans (CoSDeriv.castEq (by simp [hEr, ksTH0Opt]))
          have hR'b : (ksTH0 r' (t' - a)).size ≤ X := by
            have h1 := size_ksTH0_le r' (t' - a) (by omega)
            have h2 : thBound r' ≤ thBound r := thBound_mono (by omega) hrSpec.2.1
            exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_max_right _ _))
          obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l r' t' a ht'1 (by dsimp only [hi] at hhi; omega)
          have hmemT : thTerm l r' t' a ∈
              (natRangeIncl (t' - r'.leaves) (min t' l.leaves)).map (thTerm l r' t') :=
            List.mem_map.mpr ⟨a, mem_natRangeIncl.mpr ⟨by omega, hhi⟩, rfl⟩
          obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (thTerm l r' t' a) _ hmemT
          let La := ksTH0 l a; let Rb' := ksTH0 r' (t' - a)
          let dSw : CoSDeriv .ksPlus (.and La (.or (.pos v) Rb')) (.or (.pos v) (.and La Rb')) :=
            ((ksStep (.orComm (.pos v) Rb') rfl).inCtx (.andR La .hole)).trans <|
            (ksSwitchR La Rb' (.pos v)).trans <|
            ksStep (.orComm (.and La Rb') (.pos v)) rfl
          let dTail : CoSDeriv .ksPlus (.or (.pos v) (.and La Rb'))
              (.or (.pos v) (ksTH (.node l r') t')) :=
            (dBack.trans dW).inCtx (.orR (.pos v) .hole)
          let dAll := dPair.trans ((dIH.inCtx (.andR La .hole)).trans (dSw.trans dTail))
          refine ⟨dAll, ?_, ?_⟩
          · have hX2 : (thBound r) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_right _ _) 2
            have h1 := CoSDeriv.stepCount_trans dPair ((dIH.inCtx (.andR La .hole)).trans (dSw.trans dTail))
            have h2 := CoSDeriv.stepCount_trans (dIH.inCtx (.andR La .hole)) (dSw.trans dTail)
            have h3 := CoSDeriv.stepCount_trans dSw dTail
            have hSwS : dSw.stepCount ≤ 8 := by
              dsimp only [dSw, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]; omega
            have hIn1 : (dIH.inCtx (.andR La .hole)).stepCount = dIH0.stepCount := by
              rw [CoSDeriv.stepCount_inCtx]; dsimp only [dIH]
              rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
            have hTailS : dTail.stepCount = dBack.stepCount + dW.stepCount :=
              (CoSDeriv.stepCount_inCtx _ _).trans (CoSDeriv.stepCount_trans _ _)
            exact Nat.le_trans (Nat.le_of_eq (h1.trans (congrArg _ (h2.trans (congrArg _ h3))))) (by omega)
          · have hXr : thBound r ≤ X := Nat.le_max_right _ _
            have hSwM : dSw.maxFormSize ≤ La.size + Rb'.size + 4 := by
              dsimp only [dSw, ksSwitchR, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]; omega
            have h1 := CoSDeriv.maxFormSize_trans dPair ((dIH.inCtx (.andR La .hole)).trans (dSw.trans dTail))
            have h2 := CoSDeriv.maxFormSize_trans (dIH.inCtx (.andR La .hole)) (dSw.trans dTail)
            have h3 := CoSDeriv.maxFormSize_trans dSw dTail
            have hIhm : dIH.maxFormSize = dIH0.maxFormSize := by
              dsimp only [dIH]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
              have hEnd := dIH0.end_size_le_maxFormSize; omega
            have hIn1 : (dIH.inCtx (.andR La .hole)).maxFormSize = La.size + 1 + dIH0.maxFormSize := by
              rw [CoSDeriv.maxFormSize_inCtx, hIhm]; simp [KSCtx.size]
            have hTailM : dTail.maxFormSize = 2 + max dBack.maxFormSize dW.maxFormSize := by
              have hA := CoSDeriv.maxFormSize_inCtx (KSCtx.orR (.pos v) .hole) (dBack.trans dW)
              have hB := CoSDeriv.maxFormSize_trans dBack dW
              change (CoSDeriv.inCtx (KSCtx.orR (.pos v) .hole) (dBack.trans dW)).maxFormSize = _
              rw [hA, hB]; simp [KSCtx.size, KSForm.size]
            dsimp only [La, Rb'] at h1 h2 h3 hSwM hIn1 ⊢
            exact Nat.le_trans (Nat.le_of_eq (h1.trans (congrArg _ (h2.trans (congrArg _ h3))))) (by omega)
        · have hbEq : t' - a = r.leaves := by dsimp only [lo] at hlo; omega
          have haL : a < l.leaves := by omega
          obtain ⟨dTop, hsTop, hmTop⟩ := ks_top_extract_leaf v r r' hR hndR hEr
          obtain ⟨dSh, hsSh, hmSh⟩ := ksPlus_th_shift v l a haL
          have hRtop : ksTH0 r (t' - a) = ksTH r r.leaves := by
            rw [hbEq]; simp [ksTH0, show r.leaves ≠ 0 by omega]
          have hR'top : ksTH0 r' (t' - (a + 1)) = ksTH r' r'.leaves := by
            have hsub : t' - (a + 1) = r'.leaves := by omega
            rw [hsub]; simp [ksTH0, show r'.leaves ≠ 0 by omega]
          have hL1eq : ksTH0 l (a + 1) = ksTH l (a + 1) := by simp [ksTH0]
          have hR'sz : (ksTH r' r'.leaves).size ≤ X := by
            have h1 := size_ksTH_le r' r'.leaves (by omega) (Nat.le_refl _)
            have h2 : thBound r' ≤ thBound r := thBound_mono (by omega) hrSpec.2.1
            exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_max_right _ _))
          have hL1sz : (ksTH l (a + 1)).size ≤ X :=
            Nat.le_trans (size_ksTH_le l _ (by omega) (by omega)) (Nat.le_max_left _ _)
          obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l r' t' (a + 1) ht'1 (by omega)
          have hmemT : thTerm l r' t' (a + 1) ∈
              (natRangeIncl (t' - r'.leaves) (min t' l.leaves)).map (thTerm l r' t') :=
            List.mem_map.mpr ⟨a + 1, mem_natRangeIncl.mpr ⟨by omega, by omega⟩, rfl⟩
          obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (thTerm l r' t' (a + 1)) _ hmemT
          let La := ksTH0 l a; let La1 := ksTH l (a + 1); let R' := ksTH r' r'.leaves
          let d1 : CoSDeriv .ksPlus (thTerm l r t' a) (.and La (.and (.pos v) R')) :=
            dPair.trans (((CoSDeriv.castEq hRtop).trans dTop).inCtx (.andR La .hole))
          let d2 : CoSDeriv .ksPlus (.and La (.and (.pos v) R')) (.and (.and (.pos v) La) R') :=
            (ksStep (.andAssocR La (.pos v) R') rfl).trans
              ((ksStep (.andComm La (.pos v)) rfl).inCtx (.andL .hole R'))
          let d3 : CoSDeriv .ksPlus (.and (.or (.pos v) La1) R') (.or (.pos v) (.and La1 R')) :=
            ((ksStep (.orComm (.pos v) La1) rfl).inCtx (.andL .hole R')).trans <|
            (ksStep (.switch La1 (.pos v) R') rfl).trans <|
            ksStep (.orComm (.and La1 R') (.pos v)) rfl
          let d4 : CoSDeriv .ksPlus (.and La1 R') (ksTH (.node l r') t') :=
            (CoSDeriv.castEq (by rw [hL1eq, hR'top])).trans (dBack.trans dW)
          let dAll := d1.trans (d2.trans ((dSh.inCtx (.andL .hole R')).trans
            (d3.trans (d4.inCtx (.orR (.pos v) .hole)))))
          refine ⟨dAll, ?_, ?_⟩
          · have hX2 : (thBound l) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_left _ _) 2
            have hrlX : 4 * r.leaves ≤ X := by
              have h1 : 4 * (r.leaves + 1) ≤ thBound r :=
                Nat.le_self_pow (Nat.succ_ne_zero _) _
              have h2 : thBound r ≤ X := Nat.le_max_right _ _; omega
            have hX2' : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
            have h1s : d1.stepCount = dPair.stepCount + dTop.stepCount := by
              dsimp only [d1]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
                CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
            have h2s : d2.stepCount = 2 := rfl
            have h3s : d3.stepCount = 3 := rfl
            have h4s : d4.stepCount = dBack.stepCount + dW.stepCount := by
              have hA := CoSDeriv.stepCount_trans (CoSDeriv.castEq (by rw [hL1eq, hR'top]))
                (dBack.trans dW)
              have hB := CoSDeriv.stepCount_trans dBack dW
              change (CoSDeriv.trans (CoSDeriv.castEq (by rw [hL1eq, hR'top])) (dBack.trans dW)).stepCount = _
              rw [hA, CoSDeriv.stepCount_castEq, hB]; omega
            have hsAll : dAll.stepCount = d1.stepCount + (d2.stepCount +
                (dSh.stepCount + (d3.stepCount + d4.stepCount))) := by
              dsimp only [dAll]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
            omega
          · have hXl : thBound l ≤ X := Nat.le_max_left _ _
            have hrlX : 4 * r.leaves ≤ X := by
              have h1 : 4 * (r.leaves + 1) ≤ thBound r :=
                Nat.le_self_pow (Nat.succ_ne_zero _) _
              have h2 : thBound r ≤ X := Nat.le_max_right _ _; omega
            have h2m : d2.maxFormSize ≤ La.size + R'.size + 4 := by
              dsimp only [d2, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]; omega
            have h3m : d3.maxFormSize ≤ La1.size + R'.size + 4 := by
              dsimp only [d3, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                CoSLocalRule.concl, KSForm.size]; omega
            have h4m : d4.maxFormSize ≤ max (La1.size + R'.size + 2) dW.maxFormSize := by
              have htA := CoSDeriv.maxFormSize_trans (CoSDeriv.castEq (by rw [hL1eq, hR'top]))
                (dBack.trans dW)
              have htB := CoSDeriv.maxFormSize_trans dBack dW
              change (CoSDeriv.trans (CoSDeriv.castEq (by rw [hL1eq, hR'top])) (dBack.trans dW)).maxFormSize ≤ _
              rw [htA, CoSDeriv.maxFormSize_castEq, htB]
              have h1 := congrArg KSForm.size hL1eq
              have h2 := congrArg KSForm.size hR'top
              dsimp only [La1, R'] at h1 h2 ⊢
              simp only [KSForm.size] at h1 h2 hmBack ⊢; omega
            dsimp only [dAll, d1]
            simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
              CoSDeriv.maxFormSize_castEq, KSCtx.size, KSForm.size]
            dsimp only [La, La1, R'] at h2m h3m h4m ⊢; omega
      obtain ⟨dF, hsF, hmF⟩ := ks_bigOrNE_fold (.or (.pos v) (ksTH (.node l r') t'))
        (128 * X ^ 2 + 16 * B + 40) (5 * B + 32 * X + 24) terms hTermsNe hEach
      refine ⟨dF, ?_, ?_⟩
      · have h1 : (128 * X ^ 2 + 16 * B + 40) + 6 * (KSForm.or (.pos v) (ksTH (.node l r') t')).size + 2 ≤
            128 * X ^ 2 + 24 * B + 60 := by simp only [KSForm.size]; omega
        exact ks_arith_extract_step (by omega) hXpos hBX
          (Nat.le_trans hsF (Nat.mul_le_mul hTermsLen h1))
      · simp only [KSForm.size] at hmF; omega

/-- **Lemma A (`ksPlus_th_extract` — Variable Extraction in `KS⁺`, ZERO `ai↑`, ZERO `aw↑`):**
for any `v ∈ T.toList` (`T.toList.Nodup`) and `0 ≤ t < T.leaves`,
`ksTH0 T t ⊢_{KS⁺} pos v ∨ ksTH0Opt (T.eraseLeaf v) t`. -/
theorem ksPlus_th_extract (v : Nat) :
    ∀ (T : VarTree) (t : Nat), v ∈ T.toList → T.toList.Nodup → t < T.leaves →
      ∃ d : CoSDeriv .ksPlus (ksTH0 T t) (.or (.pos v) (ksTH0Opt (T.eraseLeaf v) t)),
        d.stepCount ≤ 128 * (thBound T) ^ 2 ∧
        d.maxFormSize ≤ 32 * thBound T
  | T, 0, _, _, _ => by
      have h0 : ksTH0Opt (T.eraseLeaf v) 0 = .tt := by cases T.eraseLeaf v <;> rfl
      rw [h0]; change ∃ d : CoSDeriv .ksPlus .tt (.or (.pos v) .tt), _
      have hB := thBound_pos T
      have hsq : thBound T ≤ (thBound T) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨ks_weak_orL (.pos v) .tt, ?_, ?_⟩
      · exact Nat.le_trans (stepCount_ks_weak_orL (.pos v) .tt) (by simp [KSForm.size]; omega)
      · exact Nat.le_trans (maxFormSize_ks_weak_orL (.pos v) .tt) (by simp [KSForm.size]; omega)
  | .leaf u, t + 1, _, _, hlt => by simp [VarTree.leaves] at hlt
  | .node l r, t + 1, hmem, hnd, hlt => by
      have hlp := l.leaves_pos; have hrp := r.leaves_pos
      dsimp only [VarTree.leaves] at hlt
      have ⟨hndL, hndR, hDisj⟩ := List.nodup_append.mp hnd
      set t' := t + 1
      have ht'1 : 1 ≤ t' := by omega
      have ht'le : t' ≤ l.leaves + r.leaves := by omega
      set lo := t' - r.leaves; set hi := min t' l.leaves
      set terms := (natRangeIncl lo hi).map (thTerm l r t')
      have hTermsNe : terms ≠ [] := by
        intro h; have := congrArg List.length h
        dsimp only [terms] at this; rw [List.length_map, length_natRangeIncl] at this
        simp only [List.length_nil] at this; dsimp only [lo, hi] at this; omega
      have hTermsLen : terms.length ≤ l.leaves + r.leaves + 1 := by
        dsimp only [terms]; rw [List.length_map, length_natRangeIncl]; dsimp only [lo, hi]; omega
      have hTermsSz : KSForm.listSize terms + terms.length + 1 ≤ thBound (.node l r) :=
        listSize_map_ksTH_le l r t' ht'1 ht'le
      set N := l.leaves + r.leaves + 1
      set X := max (thBound l) (thBound r)
      set B := thBound (.node l r)
      have hXpos : 4 ≤ X := Nat.le_trans (thBound_pos l) (Nat.le_max_left _ _)
      have hBpos : 4 ≤ B := thBound_pos (.node l r)
      have hBX : 4 * N * X ≤ B := by
        dsimp only [X, B, N]
        rcases Nat.le_total (thBound l) (thBound r) with hlr | hrl
        · rw [Nat.max_eq_right hlr]; exact thBound_child_right l r
        · rw [Nat.max_eq_left hrl]; exact thBound_child_left l r
      have h12X : 12 * X ≤ B := by
        have := Nat.mul_le_mul_right X (by omega : 12 ≤ 4 * N); omega
      have hksEq : ksTH0 (.node l r) t' = bigOrNE terms := by
        change (if t' = 0 then .tt else ksTH (.node l r) t') = _; simp [t', ksTH_node_eq, terms, lo, hi]
      rw [hksEq]
      by_cases hL : v ∈ l.toList
      · have hErNode : (VarTree.node l r).eraseLeaf v =
            match l.eraseLeaf v with | none => some r | some l' => some (.node l' r) := by
          simp [VarTree.eraseLeaf, hL]
        rw [hErNode]
        cases hEl : l.eraseLeaf v with
        | none =>
            have hlEq : l = .leaf v := by
              have hs := VarTree.eraseLeaf_spec v l hL hndL; rw [hEl] at hs; exact hs
            subst hlEq
            have ht'R : t' ≤ r.leaves := by dsimp only [VarTree.leaves] at hlt; omega
            have hTgtEq : ksTH0Opt (some r) t' = ksTH r t' := by simp [ksTH0Opt, ksTH0, t']
            rw [hTgtEq]
            have hRsz : (ksTH r t').size ≤ X :=
              Nat.le_trans (size_ksTH_le r t' ht'1 ht'R) (Nat.le_max_right _ _)
            have hEach : ∀ f ∈ terms, ∃ d : CoSDeriv .ksPlus f (.or (.pos v) (ksTH r t')),
                d.stepCount ≤ 128 * X ^ 2 + 16 * B + 20 ∧ d.maxFormSize ≤ 4 * B + 16 * X + 16 := by
              intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
              obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
              have haLe1 : a ≤ 1 := by dsimp only [hi, VarTree.leaves] at hhi; omega
              by_cases ha0 : a = 0
              · subst ha0
                have hEq : thTerm (.leaf v) r t' 0 = ksTH r t' := by simp [thTerm]
                rw [hEq]
                refine ⟨ks_weak_orL (.pos v) (ksTH r t'), ?_, ?_⟩
                · exact Nat.le_trans (stepCount_ks_weak_orL (.pos v) _)
                    (by simp only [KSForm.size]; omega)
                · exact Nat.le_trans (maxFormSize_ks_weak_orL (.pos v) _)
                    (by simp only [KSForm.size]; omega)
              · have ha1 : a = 1 := by omega
                subst ha1
                by_cases ht1 : t' = 1
                · have hEq : thTerm (.leaf v) r t' 1 = .pos v := by simp [thTerm, ht1, ksTH]
                  rw [hEq]
                  refine ⟨ks_weak_orR (.pos v) (ksTH r t'), ?_, ?_⟩
                  · have hX2 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
                    exact Nat.le_trans (stepCount_ks_weak_orR (.pos v) _) (by omega)
                  · exact Nat.le_trans (maxFormSize_ks_weak_orR (.pos v) _)
                      (by simp only [KSForm.size]; omega)
                · have hEq : thTerm (.leaf v) r t' 1 = .and (.pos v) (ksTH0 r (t' - 1)) := by
                    simp [thTerm, ht1, Ne.symm ht1, ksTH, ksTH0, show t' - 1 ≠ 0 by omega]
                  rw [hEq]
                  obtain ⟨dS, hsS, hmS⟩ := ksPlus_th_shift v r (t' - 1) (by omega)
                  have hSub : t' - 1 + 1 = t' := by omega
                  have hXr : thBound r ≤ X := Nat.le_max_right _ _
                  have hX2 : (thBound r) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hXr 2
                  refine ⟨dS.trans (CoSDeriv.castEq (by rw [hSub])), ?_, ?_⟩
                  · rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                  · rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
                    have hEnd := dS.end_size_le_maxFormSize; simp only [KSForm.size] at hEnd ⊢; omega
            obtain ⟨dF, hsF, hmF⟩ := ks_bigOrNE_fold (.or (.pos v) (ksTH r t'))
              (128 * X ^ 2 + 16 * B + 20) (4 * B + 16 * X + 16) terms hTermsNe hEach
            refine ⟨dF, ?_, ?_⟩
            · have h1 : (128 * X ^ 2 + 16 * B + 20) + 6 * (KSForm.or (.pos v) (ksTH r t')).size + 2 ≤
                  128 * X ^ 2 + 24 * B + 60 := by simp only [KSForm.size]; omega
              exact ks_arith_extract_step (by omega) hXpos hBX
                (Nat.le_trans hsF (Nat.mul_le_mul hTermsLen h1))
            · simp only [KSForm.size] at hmF; omega
        | some l' =>
            have hlp' := l'.leaves_pos
            have hlSpec := VarTree.eraseLeaf_spec v l hL hndL; rw [hEl] at hlSpec
            have hTgtB : thBound (.node l' r) ≤ B := by
              dsimp only [B, thBound, VarTree.leaves, VarTree.height]
              exact thBound_mono (by omega) (by omega)
            have hTgtTermsSz : KSForm.listSize ((natRangeIncl (t' - r.leaves) (min t' l'.leaves)).map
                (thTerm l' r t')) + ((natRangeIncl (t' - r.leaves) (min t' l'.leaves)).map
                (thTerm l' r t')).length + 1 ≤ B :=
              Nat.le_trans (listSize_map_ksTH_le l' r t' ht'1 (by omega)) hTgtB
            have hTgtEq : ksTH0Opt (some (.node l' r)) t' = ksTH (.node l' r) t' := by
              simp [ksTH0Opt, ksTH0, t']
            rw [hTgtEq]
            have hTgtSz : (ksTH (.node l' r) t').size ≤ B :=
              Nat.le_trans (size_ksTH_le (.node l' r) t' ht'1 (by dsimp only [VarTree.leaves]; omega)) hTgtB
            have hEach : ∀ f ∈ terms, ∃ d : CoSDeriv .ksPlus f (.or (.pos v) (ksTH (.node l' r) t')),
                d.stepCount ≤ 128 * X ^ 2 + 16 * B + 40 ∧ d.maxFormSize ≤ 5 * B + 32 * X + 24 := by
              intro f hf; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
              obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
              have hLa : (ksTH0 l a).size ≤ X :=
                Nat.le_trans (size_ksTH0_le l a (by dsimp only [hi] at hhi; omega)) (Nat.le_max_left _ _)
              have hRb : (ksTH0 r (t' - a)).size ≤ X :=
                Nat.le_trans (size_ksTH0_le r (t' - a) (by dsimp only [lo] at hlo; omega)) (Nat.le_max_right _ _)
              obtain ⟨dPair, hsPair, hmPair⟩ := ks_thTerm_to_pair l r t' a ht'1 (by dsimp only [hi] at hhi; omega)
              by_cases haL : a < l.leaves
              · obtain ⟨dIH0, hsIH, hmIH⟩ := ksPlus_th_extract v l a hL hndL haL
                let dIH : CoSDeriv .ksPlus (ksTH0 l a) (.or (.pos v) (ksTH0 l' a)) :=
                  dIH0.trans (CoSDeriv.castEq (by simp [hEl, ksTH0Opt]))
                have hL'a : (ksTH0 l' a).size ≤ X := by
                  have h1 := size_ksTH0_le l' a (by omega)
                  have h2 : thBound l' ≤ thBound l := thBound_mono (by omega) hlSpec.2.1
                  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_max_left _ _))
                obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l' r t' a ht'1 (by dsimp only [hi] at hhi; omega)
                have hmemT : thTerm l' r t' a ∈
                    (natRangeIncl (t' - r.leaves) (min t' l'.leaves)).map (thTerm l' r t') :=
                  List.mem_map.mpr ⟨a, mem_natRangeIncl.mpr ⟨hlo, by dsimp only [hi] at hhi; omega⟩, rfl⟩
                obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (thTerm l' r t' a) _ hmemT
                let La' := ksTH0 l' a; let Rb := ksTH0 r (t' - a)
                let dSw : CoSDeriv .ksPlus (.and (.or (.pos v) La') Rb) (.or (.pos v) (.and La' Rb)) :=
                  ((ksStep (.orComm (.pos v) La') rfl).inCtx (.andL .hole Rb)).trans <|
                  (ksStep (.switch La' (.pos v) Rb) rfl).trans <|
                  ksStep (.orComm (.and La' Rb) (.pos v)) rfl
                let dTail : CoSDeriv .ksPlus (.or (.pos v) (.and La' Rb))
                    (.or (.pos v) (ksTH (.node l' r) t')) :=
                  (dBack.trans dW).inCtx (.orR (.pos v) .hole)
                let dAll := dPair.trans ((dIH.inCtx (.andL .hole Rb)).trans (dSw.trans dTail))
                refine ⟨dAll, ?_, ?_⟩
                · have hX2 : (thBound l) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_left _ _) 2
                  have h1 := CoSDeriv.stepCount_trans dPair ((dIH.inCtx (.andL .hole Rb)).trans (dSw.trans dTail))
                  have h2 := CoSDeriv.stepCount_trans (dIH.inCtx (.andL .hole Rb)) (dSw.trans dTail)
                  have h3 := CoSDeriv.stepCount_trans dSw dTail
                  have hSwS : dSw.stepCount = 3 := rfl
                  have hIn1 : (dIH.inCtx (.andL .hole Rb)).stepCount = dIH0.stepCount := by
                    rw [CoSDeriv.stepCount_inCtx]; dsimp only [dIH]
                    rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                  have hTailS : dTail.stepCount = dBack.stepCount + dW.stepCount :=
                    (CoSDeriv.stepCount_inCtx _ _).trans (CoSDeriv.stepCount_trans _ _)
                  exact Nat.le_trans (Nat.le_of_eq (h1.trans (congrArg _ (h2.trans (congrArg _ h3))))) (by omega)
                · have hXl : thBound l ≤ X := Nat.le_max_left _ _
                  have hSwM : dSw.maxFormSize ≤ La'.size + Rb.size + 4 := by
                    dsimp only [dSw, ksStep, CoSDeriv.single]
                    simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                      CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                      CoSLocalRule.concl, KSForm.size]; omega
                  have h1 := CoSDeriv.maxFormSize_trans dPair ((dIH.inCtx (.andL .hole Rb)).trans (dSw.trans dTail))
                  have h2 := CoSDeriv.maxFormSize_trans (dIH.inCtx (.andL .hole Rb)) (dSw.trans dTail)
                  have h3 := CoSDeriv.maxFormSize_trans dSw dTail
                  have hIhm : dIH.maxFormSize = dIH0.maxFormSize := by
                    dsimp only [dIH]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
                    have hEnd := dIH0.end_size_le_maxFormSize; omega
                  have hIn1 : (dIH.inCtx (.andL .hole Rb)).maxFormSize = Rb.size + 1 + dIH0.maxFormSize := by
                    rw [CoSDeriv.maxFormSize_inCtx, hIhm]; simp [KSCtx.size]
                  have hTailM : dTail.maxFormSize = 2 + max dBack.maxFormSize dW.maxFormSize := by
                    have hA := CoSDeriv.maxFormSize_inCtx (KSCtx.orR (.pos v) .hole) (dBack.trans dW)
                    have hB := CoSDeriv.maxFormSize_trans dBack dW
                    change (CoSDeriv.inCtx (KSCtx.orR (.pos v) .hole) (dBack.trans dW)).maxFormSize = _
                    rw [hA, hB]; simp [KSCtx.size, KSForm.size]
                  dsimp only [La', Rb] at h1 h2 h3 hSwM hIn1 ⊢
                  exact Nat.le_trans (Nat.le_of_eq (h1.trans (congrArg _ (h2.trans (congrArg _ h3))))) (by omega)
              · have haEq : a = l.leaves := by dsimp only [hi] at hhi; omega
                subst haEq
                have hbR : t' - l.leaves < r.leaves := by omega
                obtain ⟨dTop, hsTop, hmTop⟩ := ks_top_extract_leaf v l l' hL hndL hEl
                obtain ⟨dSh, hsSh, hmSh⟩ := ksPlus_th_shift v r (t' - l.leaves) hbR
                have hLtop : ksTH0 l l.leaves = ksTH l l.leaves := by simp [ksTH0, show l.leaves ≠ 0 by omega]
                have hL'top : ksTH0 l' l'.leaves = ksTH l' l'.leaves := by
                  simp [ksTH0, show l'.leaves ≠ 0 by omega]
                have hR1eq : ksTH0 r (t' - l'.leaves) = ksTH r (t' - l.leaves + 1) := by
                  have hsub : t' - l'.leaves = t' - l.leaves + 1 := by omega
                  rw [hsub]; simp [ksTH0]
                have hL'sz : (ksTH l' l'.leaves).size ≤ X := by
                  have h1 := size_ksTH_le l' l'.leaves (by omega) (Nat.le_refl _)
                  have h2 : thBound l' ≤ thBound l := thBound_mono (by omega) hlSpec.2.1
                  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_max_left _ _))
                have hR1sz : (ksTH r (t' - l.leaves + 1)).size ≤ X :=
                  Nat.le_trans (size_ksTH_le r _ (by omega) (by omega)) (Nat.le_max_right _ _)
                obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l' r t' l'.leaves ht'1
                  (by dsimp only [hi] at hhi; omega)
                have hmemT : thTerm l' r t' l'.leaves ∈
                    (natRangeIncl (t' - r.leaves) (min t' l'.leaves)).map (thTerm l' r t') :=
                  List.mem_map.mpr ⟨l'.leaves, mem_natRangeIncl.mpr
                    ⟨by omega, by dsimp only [hi] at hhi; omega⟩, rfl⟩
                obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (thTerm l' r t' l'.leaves) _ hmemT
                let L' := ksTH l' l'.leaves; let Rb := ksTH0 r (t' - l.leaves)
                let Rb1 := ksTH r (t' - l.leaves + 1)
                let d1 : CoSDeriv .ksPlus (thTerm l r t' l.leaves) (.and (.and (.pos v) L') Rb) :=
                  dPair.trans (((CoSDeriv.castEq hLtop).trans dTop).inCtx (.andL .hole Rb))
                let d2 : CoSDeriv .ksPlus (.and (.and (.pos v) L') Rb) (.and L' (.and (.pos v) Rb)) :=
                  ((ksStep (.andComm (.pos v) L') rfl).inCtx (.andL .hole Rb)).trans
                    (ksStep (.andAssocL L' (.pos v) Rb) rfl)
                let d3 : CoSDeriv .ksPlus (.and L' (.or (.pos v) Rb1)) (.or (.pos v) (.and L' Rb1)) :=
                  ((ksStep (.orComm (.pos v) Rb1) rfl).inCtx (.andR L' .hole)).trans <|
                  (ksSwitchR L' Rb1 (.pos v)).trans <|
                  ksStep (.orComm (.and L' Rb1) (.pos v)) rfl
                let d4 : CoSDeriv .ksPlus (.and L' Rb1) (ksTH (.node l' r) t') :=
                  (CoSDeriv.castEq (by rw [hL'top, hR1eq])).trans (dBack.trans dW)
                let dAll := d1.trans (d2.trans ((dSh.inCtx (.andR L' .hole)).trans
                  (d3.trans (d4.inCtx (.orR (.pos v) .hole)))))
                refine ⟨dAll, ?_, ?_⟩
                · have hX2 : (thBound r) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_right _ _) 2
                  have hllX : 4 * l.leaves ≤ X := by
                    have h1 : 4 * (l.leaves + 1) ≤ thBound l :=
                      Nat.le_self_pow (Nat.succ_ne_zero _) _
                    have h2 : thBound l ≤ X := Nat.le_max_left _ _; omega
                  have hX2' : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
                  have h3s : d3.stepCount ≤ 8 := by
                    dsimp only [d3, ksSwitchR, ksStep, CoSDeriv.single]
                    simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]; omega
                  have h1s : d1.stepCount = dPair.stepCount + dTop.stepCount := by
                    dsimp only [d1]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
                      CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                  have h2s : d2.stepCount = 2 := rfl
                  have h4s : d4.stepCount = dBack.stepCount + dW.stepCount := by
                    have hA := CoSDeriv.stepCount_trans (CoSDeriv.castEq (by rw [hL'top, hR1eq]))
                      (dBack.trans dW)
                    have hB := CoSDeriv.stepCount_trans dBack dW
                    change (CoSDeriv.trans (CoSDeriv.castEq (by rw [hL'top, hR1eq])) (dBack.trans dW)).stepCount = _
                    rw [hA, CoSDeriv.stepCount_castEq, hB]; omega
                  have hsAll : dAll.stepCount = d1.stepCount + (d2.stepCount +
                      (dSh.stepCount + (d3.stepCount + d4.stepCount))) := by
                    dsimp only [dAll]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
                  omega
                · have hXr : thBound r ≤ X := Nat.le_max_right _ _
                  have hllX : 4 * l.leaves ≤ X := by
                    have h1 : 4 * (l.leaves + 1) ≤ thBound l :=
                      Nat.le_self_pow (Nat.succ_ne_zero _) _
                    have h2 : thBound l ≤ X := Nat.le_max_left _ _; omega
                  have h2m : d2.maxFormSize ≤ L'.size + Rb.size + 4 := by
                    dsimp only [d2, ksStep, CoSDeriv.single]
                    simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                      CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                      CoSLocalRule.concl, KSForm.size]; omega
                  have h3m : d3.maxFormSize ≤ L'.size + Rb1.size + 4 := by
                    dsimp only [d3, ksSwitchR, ksStep, CoSDeriv.single]
                    simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                      CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                      CoSLocalRule.concl, KSForm.size]; omega
                  have h4m : d4.maxFormSize ≤ max (L'.size + Rb1.size + 2) dW.maxFormSize := by
                    have htA := CoSDeriv.maxFormSize_trans (CoSDeriv.castEq (by rw [hL'top, hR1eq]))
                      (dBack.trans dW)
                    have htB := CoSDeriv.maxFormSize_trans dBack dW
                    change (CoSDeriv.trans (CoSDeriv.castEq (by rw [hL'top, hR1eq])) (dBack.trans dW)).maxFormSize ≤ _
                    rw [htA, CoSDeriv.maxFormSize_castEq, htB]
                    have h1 := congrArg KSForm.size hL'top
                    have h2 := congrArg KSForm.size hR1eq
                    dsimp only [L', Rb1] at h1 h2 ⊢
                    simp only [KSForm.size] at h1 h2 hmBack ⊢; omega
                  dsimp only [dAll, d1]
                  simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                    CoSDeriv.maxFormSize_castEq, KSCtx.size, KSForm.size]
                  dsimp only [L', Rb, Rb1] at h2m h3m h4m ⊢; omega
            obtain ⟨dF, hsF, hmF⟩ := ks_bigOrNE_fold (.or (.pos v) (ksTH (.node l' r) t'))
              (128 * X ^ 2 + 16 * B + 40) (5 * B + 32 * X + 24) terms hTermsNe hEach
            refine ⟨dF, ?_, ?_⟩
            · have h1 : (128 * X ^ 2 + 16 * B + 40) + 6 * (KSForm.or (.pos v) (ksTH (.node l' r) t')).size + 2 ≤
                  128 * X ^ 2 + 24 * B + 60 := by simp only [KSForm.size]; omega
              exact ks_arith_extract_step (by omega) hXpos hBX
                (Nat.le_trans hsF (Nat.mul_le_mul hTermsLen h1))
            · simp only [KSForm.size] at hmF; omega
      · rw [← hksEq]
        exact ksPlus_th_extract_right v l r t hL ((List.mem_append.mp hmem).resolve_left hL) hndR hlt
          (fun t₀ ht₀ => ksPlus_th_extract v r t₀ ((List.mem_append.mp hmem).resolve_left hL) hndR ht₀)

/-- **Lemma B (`ksPlus_th_insert` — Variable Insertion in `KS⁺`, ZERO `ai↑`, ZERO `aw↑`):**
for any `v ∈ T.toList` (`T.toList.Nodup`) and `0 ≤ t < T.leaves`,
`pos v ∧ ksTH0Opt (T.eraseLeaf v) t ⊢_{KS⁺} ksTH T (t + 1)`. -/
theorem ksPlus_th_insert (v : Nat) :
    ∀ (T : VarTree) (t : Nat), v ∈ T.toList → T.toList.Nodup → t < T.leaves →
      ∃ d : CoSDeriv .ksPlus (.and (.pos v) (ksTH0Opt (T.eraseLeaf v) t)) (ksTH T (t + 1)),
        d.stepCount ≤ 64 * (thBound T) ^ 2 ∧
        d.maxFormSize ≤ 16 * thBound T
  | T, 0, hmem, _, _ => by
      have h0 : ksTH0Opt (T.eraseLeaf v) 0 = .tt := by cases T.eraseLeaf v <;> rfl
      rw [h0]
      obtain ⟨d1, hs1, hm1⟩ := ks_pos_to_th1 v T hmem
      have hB := thBound_pos T
      have hsq : thBound T ≤ (thBound T) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨(ksStep (.andUnitElim (.pos v)) rfl).trans d1, ?_, ?_⟩
      · simp only [CoSDeriv.stepCount_trans, ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega
      · simp only [CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
          KSCtx.fill, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
  | .leaf u, t + 1, _, _, hlt => by simp [VarTree.leaves] at hlt
  | .node l r, t + 1, hmem, hnd, hlt => by
      have hlp := l.leaves_pos; have hrp := r.leaves_pos
      dsimp only [VarTree.leaves] at hlt
      have ⟨hndL, hndR, _⟩ := List.nodup_append.mp hnd
      set t' := t + 1
      have ht'1 : 1 ≤ t' := by omega
      have ht'1le : t' + 1 ≤ l.leaves + r.leaves := by omega
      set N := l.leaves + r.leaves + 1
      set X := max (thBound l) (thBound r)
      set B := thBound (.node l r)
      have hXpos : 4 ≤ X := Nat.le_trans (thBound_pos l) (Nat.le_max_left _ _)
      have hBpos : 4 ≤ B := thBound_pos (.node l r)
      have hBX : 4 * N * X ≤ B := by
        dsimp only [X, B, N]
        rcases Nat.le_total (thBound l) (thBound r) with hlr | hrl
        · rw [Nat.max_eq_right hlr]; exact thBound_child_right l r
        · rw [Nat.max_eq_left hrl]; exact thBound_child_left l r
      have h12X : 12 * X ≤ B := by
        have := Nat.mul_le_mul_right X (by omega : 12 ≤ 4 * N); omega
      have h4N : 4 * N ≤ B := by
        have := Nat.mul_le_mul_left (4 * N) (by omega : 1 ≤ X); omega
      have hTgtTermsSz := listSize_map_ksTH_le l r (t' + 1) (by omega) ht'1le
      have hTgtSz : (ksTH (.node l r) (t' + 1)).size ≤ B :=
        size_ksTH_le (.node l r) (t' + 1) (by omega) ht'1le
      by_cases hL : v ∈ l.toList
      · have hErNode : (VarTree.node l r).eraseLeaf v =
            match l.eraseLeaf v with | none => some r | some l' => some (.node l' r) := by
          simp [VarTree.eraseLeaf, hL]
        rw [hErNode]
        cases hEl : l.eraseLeaf v with
        | none =>
            have hlEq : l = .leaf v := by
              have hs := VarTree.eraseLeaf_spec v l hL hndL; rw [hEl] at hs; exact hs
            subst hlEq
            dsimp only [VarTree.leaves] at hlt
            have hSrc : ksTH0Opt (some r) t' = ksTH r t' := by simp [ksTH0Opt, ksTH0, t']
            rw [hSrc]
            have hTgtTerms' : KSForm.listSize ((natRangeIncl (t' + 1 - r.leaves)
                (min (t' + 1) (VarTree.leaf v).leaves)).map (thTerm (.leaf v) r (t' + 1))) +
                ((natRangeIncl (t' + 1 - r.leaves) (min (t' + 1) (VarTree.leaf v).leaves)).map
                  (thTerm (.leaf v) r (t' + 1))).length + 1 ≤ B :=
              listSize_map_ksTH_le (.leaf v) r (t' + 1) (by omega)
                (by dsimp only [VarTree.leaves]; omega)
            have hmem1 : .and (.pos v) (ksTH r t') ∈
                (natRangeIncl (t' + 1 - r.leaves) (min (t' + 1) (VarTree.leaf v).leaves)).map
                  (thTerm (.leaf v) r (t' + 1)) := by
              refine List.mem_map.mpr ⟨1, mem_natRangeIncl.mpr ⟨by omega, by simp [VarTree.leaves]⟩, ?_⟩
              simp [thTerm, ksTH, show (1 : Nat) ≠ t' + 1 by omega]
            obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (.and (.pos v) (ksTH r t')) _ hmem1
            have hsq : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
            exact ⟨dW, Nat.le_trans hsW (by omega), Nat.le_trans hmW (by omega)⟩
        | some l' =>
            have hlSpec := VarTree.eraseLeaf_spec v l hL hndL; rw [hEl] at hlSpec
            have hSrcB : thBound (.node l' r) ≤ B := by
              dsimp only [B, thBound, VarTree.leaves, VarTree.height]; exact thBound_mono (by omega) (by omega)
            have hSrcEq : ksTH0Opt (some (.node l' r)) t' = ksTH (.node l' r) t' := by
              simp [ksTH0Opt, ksTH0, t']
            rw [hSrcEq, ksTH_node_eq]
            set terms := (natRangeIncl (t' - r.leaves) (min t' l'.leaves)).map (thTerm l' r t')
            have hTermsNe : terms ≠ [] := by
              intro h; have := congrArg List.length h
              dsimp only [terms] at this; rw [List.length_map, length_natRangeIncl] at this
              simp only [List.length_nil] at this; omega
            have hTermsLen : terms.length ≤ N := by
              dsimp only [terms, N]; rw [List.length_map, length_natRangeIncl]; omega
            have hTermsSz : KSForm.listSize terms + terms.length + 1 ≤ B :=
              Nat.le_trans (listSize_map_ksTH_le l' r t' ht'1 (by omega)) hSrcB
            obtain ⟨dDist, hsDist, hmDist⟩ := ksPlus_dist_pos_bigOrNE v terms hTermsNe
            have hEach : ∀ f ∈ terms.map (fun x => KSForm.and (.pos v) x),
                ∃ d : CoSDeriv .ksPlus f (ksTH (.node l r) (t' + 1)),
                  d.stepCount ≤ 64 * X ^ 2 + 16 * B + 20 ∧ d.maxFormSize ≤ 3 * B + 16 * X + 16 := by
              intro f hf
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
              obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
              have hL'a : (ksTH0 l' a).size ≤ X :=
                Nat.le_trans (size_ksTH0_le l' a (by omega))
                  (Nat.le_trans (thBound_mono (by omega) hlSpec.2.1) (Nat.le_max_left _ _))
              have hRb : (ksTH0 r (t' - a)).size ≤ X :=
                Nat.le_trans (size_ksTH0_le r (t' - a) (by omega)) (Nat.le_max_right _ _)
              obtain ⟨dPair, hsPair, hmPair⟩ := ks_thTerm_to_pair l' r t' a ht'1 (by omega)
              obtain ⟨dIH0, hsIH, hmIH⟩ := ksPlus_th_insert v l a hL hndL (by omega)
              let dIH : CoSDeriv .ksPlus (.and (.pos v) (ksTH0 l' a)) (ksTH l (a + 1)) :=
                (CoSDeriv.castEq (by simp [hEl, ksTH0Opt])).trans dIH0
              have hL1 : (ksTH l (a + 1)).size ≤ X :=
                Nat.le_trans (size_ksTH_le l (a + 1) (by omega) (by omega)) (Nat.le_max_left _ _)
              obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l r (t' + 1) (a + 1) (by omega) (by omega)
              have hmemT : thTerm l r (t' + 1) (a + 1) ∈
                  (natRangeIncl (t' + 1 - r.leaves) (min (t' + 1) l.leaves)).map (thTerm l r (t' + 1)) :=
                List.mem_map.mpr ⟨a + 1, mem_natRangeIncl.mpr ⟨by omega, by omega⟩, rfl⟩
              obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (thTerm l r (t' + 1) (a + 1)) _ hmemT
              have hEqL : ksTH0 l (a + 1) = ksTH l (a + 1) := by simp [ksTH0]
              have hEqR : t' + 1 - (a + 1) = t' - a := by omega
              let L'a := ksTH0 l' a; let Rb := ksTH0 r (t' - a); let La1 := ksTH l (a + 1)
              let dBack' : CoSDeriv .ksPlus (.and La1 Rb) (thTerm l r (t' + 1) (a + 1)) :=
                (CoSDeriv.castEq (by rw [hEqL, hEqR])).trans dBack
              let dAll := (dPair.inCtx (.andR (.pos v) .hole)).trans <|
                (ksStep (.andAssocR (.pos v) L'a Rb) rfl).trans <|
                (dIH.inCtx (.andL .hole Rb)).trans (dBack'.trans dW)
              refine ⟨dAll, ?_, ?_⟩
              · have hX2 : (thBound l) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_left _ _) 2
                have hIHs : dIH.stepCount = dIH0.stepCount := by
                  dsimp only [dIH]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                have hs1 := CoSDeriv.stepCount_trans (dPair.inCtx (.andR (.pos v) .hole))
                  ((ksStep (.andAssocR (.pos v) L'a Rb) rfl).trans
                    ((dIH.inCtx (.andL .hole Rb)).trans (dBack'.trans dW)))
                have hs2 := CoSDeriv.stepCount_trans (ksStep (.andAssocR (.pos v) L'a Rb) rfl)
                  ((dIH.inCtx (.andL .hole Rb)).trans (dBack'.trans dW))
                have hs3 := CoSDeriv.stepCount_trans (dIH.inCtx (.andL .hole Rb)) (dBack'.trans dW)
                have hs4 := CoSDeriv.stepCount_trans dBack' dW
                have hs5 : dBack'.stepCount = dBack.stepCount := by
                  dsimp only [dBack']; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                have hInP := CoSDeriv.stepCount_inCtx (KSCtx.andR (.pos v) .hole) dPair
                have hInI := CoSDeriv.stepCount_inCtx (KSCtx.andL .hole Rb) dIH
                have hAs : (ksStep (frag := .ksPlus) (.andAssocR (.pos v) L'a Rb) rfl).stepCount = 1 := rfl
                exact Nat.le_trans (Nat.le_of_eq (hs1.trans (congrArg _ (hs2.trans (congrArg _
                  (hs3.trans (congrArg _ hs4))))))) (by omega)
              · have hXl : thBound l ≤ X := Nat.le_max_left _ _
                have hIHm : dIH.maxFormSize = dIH0.maxFormSize := by
                  dsimp only [dIH]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
                  have hStart := dIH0.start_size_le_maxFormSize
                  have hEqSz : (KSForm.and (.pos v) (ksTH0 l' a)).size =
                      (KSForm.and (.pos v) (ksTH0Opt (l.eraseLeaf v) a)).size := by simp [hEl, ksTH0Opt]
                  omega
                have h1 := congrArg KSForm.size hEqL
                have h2 := congrArg (fun k => (ksTH0 r k).size) hEqR
                have hm1 := CoSDeriv.maxFormSize_trans (dPair.inCtx (.andR (.pos v) .hole))
                  ((ksStep (.andAssocR (.pos v) L'a Rb) rfl).trans
                    ((dIH.inCtx (.andL .hole Rb)).trans (dBack'.trans dW)))
                have hm2 := CoSDeriv.maxFormSize_trans (ksStep (.andAssocR (.pos v) L'a Rb) rfl)
                  ((dIH.inCtx (.andL .hole Rb)).trans (dBack'.trans dW))
                have hm3 := CoSDeriv.maxFormSize_trans (dIH.inCtx (.andL .hole Rb)) (dBack'.trans dW)
                have hm4 := CoSDeriv.maxFormSize_trans dBack' dW
                have hm5 : dBack'.maxFormSize ≤ La1.size + Rb.size + 2 := by
                  dsimp only [dBack']; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
                  simp only [KSForm.size] at h1 h2 hmBack ⊢; dsimp only [La1, Rb]; omega
                have hInP : (dPair.inCtx (.andR (.pos v) .hole)).maxFormSize = 2 + dPair.maxFormSize := by
                  rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size, KSForm.size]
                have hInI : (dIH.inCtx (.andL .hole Rb)).maxFormSize = Rb.size + 1 + dIH0.maxFormSize := by
                  rw [CoSDeriv.maxFormSize_inCtx, hIHm]; simp [KSCtx.size]
                have hAsM : (ksStep (frag := .ksPlus) (.andAssocR (.pos v) L'a Rb) rfl).maxFormSize ≤
                    L'a.size + Rb.size + 4 := by
                  simp [ksStep, CoSDeriv.single, KSForm.size]; omega
                dsimp only [L'a, Rb, La1] at hm1 hm2 hm3 hm4 hm5 hInI hAsM ⊢
                exact Nat.le_trans (Nat.le_of_eq (hm1.trans (congrArg _ (hm2.trans (congrArg _
                  (hm3.trans (congrArg _ hm4))))))) (by omega)
            have hMapNe : terms.map (fun x => KSForm.and (.pos v) x) ≠ [] := by
              intro h; exact hTermsNe (List.map_eq_nil_iff.mp h)
            obtain ⟨dFold, hsFold, hmFold⟩ := ks_bigOrNE_fold (ksTH (.node l r) (t' + 1))
              (64 * X ^ 2 + 16 * B + 20) (3 * B + 16 * X + 16)
              (terms.map fun x => .and (.pos v) x) hMapNe hEach
            refine ⟨dDist.trans dFold, ?_, ?_⟩
            · rw [CoSDeriv.stepCount_trans]; rw [List.length_map] at hsFold
              have hFold' : dFold.stepCount ≤ N * (64 * X ^ 2 + 24 * B + 40) :=
                Nat.le_trans hsFold (Nat.mul_le_mul hTermsLen (by omega))
              exact ks_arith_shift_step (by omega) hXpos hBX (by omega) hFold' rfl
            · rw [CoSDeriv.maxFormSize_trans]
              have hMapSz : KSForm.listSize (terms.map fun x => KSForm.and (.pos v) x) =
                  KSForm.listSize terms + 2 * terms.length := by
                have hgen : ∀ xs : List KSForm,
                    KSForm.listSize (xs.map fun x => KSForm.and (.pos v) x) =
                      KSForm.listSize xs + 2 * xs.length := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons y ys ihy => simp [KSForm.listSize, KSForm.size, ihy]; omega
                exact hgen terms
              have hMapLen : (terms.map fun x => KSForm.and (.pos v) x).length = terms.length :=
                List.length_map _
              rw [hMapSz, hMapLen] at hmFold; omega
      · have hR : v ∈ r.toList := (List.mem_append.mp hmem).resolve_left hL
        have hErNode : (VarTree.node l r).eraseLeaf v =
            match r.eraseLeaf v with | none => some l | some r' => some (.node l r') := by
          simp [VarTree.eraseLeaf, hL]
        rw [hErNode]
        cases hEr : r.eraseLeaf v with
        | none =>
            have hrEq : r = .leaf v := by
              have hs := VarTree.eraseLeaf_spec v r hR hndR; rw [hEr] at hs; exact hs
            subst hrEq
            dsimp only [VarTree.leaves] at hlt
            have hSrc : ksTH0Opt (some l) t' = ksTH l t' := by simp [ksTH0Opt, ksTH0, t']
            rw [hSrc]
            have hTgtTerms' : KSForm.listSize ((natRangeIncl (t' + 1 - (VarTree.leaf v).leaves)
                (min (t' + 1) l.leaves)).map (thTerm l (.leaf v) (t' + 1))) +
                ((natRangeIncl (t' + 1 - (VarTree.leaf v).leaves) (min (t' + 1) l.leaves)).map
                  (thTerm l (.leaf v) (t' + 1))).length + 1 ≤ B :=
              listSize_map_ksTH_le l (.leaf v) (t' + 1) (by omega)
                (by dsimp only [VarTree.leaves]; omega)
            have hLsz : (ksTH l t').size ≤ X :=
              Nat.le_trans (size_ksTH_le l t' ht'1 (by omega)) (Nat.le_max_left _ _)
            have hmemT : .and (ksTH l t') (.pos v) ∈
                (natRangeIncl (t' + 1 - (VarTree.leaf v).leaves) (min (t' + 1) l.leaves)).map
                  (thTerm l (.leaf v) (t' + 1)) := by
              refine List.mem_map.mpr ⟨t', mem_natRangeIncl.mpr
                ⟨by simp [VarTree.leaves], by omega⟩, ?_⟩
              simp [thTerm, ksTH, show t' ≠ 0 by omega, show t' ≠ t' + 1 by omega]
            obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (.and (ksTH l t') (.pos v)) _ hmemT
            have hsq : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
            refine ⟨(ksStep (.andComm (.pos v) (ksTH l t')) rfl).trans dW, ?_, ?_⟩
            · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans _ dW))
                (by simp only [ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega)
            · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans _ dW))
                (by simp only [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill,
                      CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega)
        | some r' =>
            have hrSpec := VarTree.eraseLeaf_spec v r hR hndR; rw [hEr] at hrSpec
            have hSrcB : thBound (.node l r') ≤ B := by
              dsimp only [B, thBound, VarTree.leaves, VarTree.height]; exact thBound_mono (by omega) (by omega)
            have hSrcEq : ksTH0Opt (some (.node l r')) t' = ksTH (.node l r') t' := by
              simp [ksTH0Opt, ksTH0, t']
            rw [hSrcEq, ksTH_node_eq]
            set terms := (natRangeIncl (t' - r'.leaves) (min t' l.leaves)).map (thTerm l r' t')
            have hTermsNe : terms ≠ [] := by
              intro h; have := congrArg List.length h
              dsimp only [terms] at this; rw [List.length_map, length_natRangeIncl] at this
              simp only [List.length_nil] at this; omega
            have hTermsLen : terms.length ≤ N := by
              dsimp only [terms, N]; rw [List.length_map, length_natRangeIncl]; omega
            have hTermsSz : KSForm.listSize terms + terms.length + 1 ≤ B :=
              Nat.le_trans (listSize_map_ksTH_le l r' t' ht'1 (by omega)) hSrcB
            obtain ⟨dDist, hsDist, hmDist⟩ := ksPlus_dist_pos_bigOrNE v terms hTermsNe
            have hEach : ∀ f ∈ terms.map (fun x => KSForm.and (.pos v) x),
                ∃ d : CoSDeriv .ksPlus f (ksTH (.node l r) (t' + 1)),
                  d.stepCount ≤ 64 * X ^ 2 + 16 * B + 20 ∧ d.maxFormSize ≤ 3 * B + 16 * X + 16 := by
              intro f hf
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hf
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
              obtain ⟨hlo, hhi⟩ := mem_natRangeIncl.mp ha
              have hLa : (ksTH0 l a).size ≤ X :=
                Nat.le_trans (size_ksTH0_le l a (by omega)) (Nat.le_max_left _ _)
              have hR'b : (ksTH0 r' (t' - a)).size ≤ X :=
                Nat.le_trans (size_ksTH0_le r' (t' - a) (by omega))
                  (Nat.le_trans (thBound_mono (by omega) hrSpec.2.1) (Nat.le_max_right _ _))
              obtain ⟨dPair, hsPair, hmPair⟩ := ks_thTerm_to_pair l r' t' a ht'1 (by omega)
              obtain ⟨dIH0, hsIH, hmIH⟩ := ksPlus_th_insert v r (t' - a) hR hndR (by omega)
              let dIH : CoSDeriv .ksPlus (.and (.pos v) (ksTH0 r' (t' - a))) (ksTH r (t' - a + 1)) :=
                (CoSDeriv.castEq (by simp [hEr, ksTH0Opt])).trans dIH0
              have hR1 : (ksTH r (t' - a + 1)).size ≤ X :=
                Nat.le_trans (size_ksTH_le r (t' - a + 1) (by omega) (by omega)) (Nat.le_max_right _ _)
              obtain ⟨dBack, hsBack, hmBack⟩ := ks_pair_to_thTerm l r (t' + 1) a (by omega) (by omega)
              have hmemT : thTerm l r (t' + 1) a ∈
                  (natRangeIncl (t' + 1 - r.leaves) (min (t' + 1) l.leaves)).map (thTerm l r (t' + 1)) :=
                List.mem_map.mpr ⟨a, mem_natRangeIncl.mpr ⟨by omega, by omega⟩, rfl⟩
              obtain ⟨dW, hsW, hmW⟩ := ks_bigOrNE_weak_mem (frag := .ksPlus) (thTerm l r (t' + 1) a) _ hmemT
              have hEqR : t' + 1 - a = t' - a + 1 := by omega
              have hEqR0 : ksTH0 r (t' + 1 - a) = ksTH r (t' - a + 1) := by rw [hEqR]; simp [ksTH0]
              let La := ksTH0 l a; let R'b := ksTH0 r' (t' - a); let Rb1 := ksTH r (t' - a + 1)
              let d2 : CoSDeriv .ksPlus (.and (.pos v) (.and La R'b)) (.and La (.and (.pos v) R'b)) :=
                (ksStep (.andAssocR (.pos v) La R'b) rfl).trans <|
                ((ksStep (.andComm (.pos v) La) rfl).inCtx (.andL .hole R'b)).trans <|
                ksStep (.andAssocL La (.pos v) R'b) rfl
              let dBack' : CoSDeriv .ksPlus (.and La Rb1) (thTerm l r (t' + 1) a) :=
                (CoSDeriv.castEq (by rw [hEqR0])).trans dBack
              let dAll := (dPair.inCtx (.andR (.pos v) .hole)).trans <|
                d2.trans <| (dIH.inCtx (.andR La .hole)).trans (dBack'.trans dW)
              refine ⟨dAll, ?_, ?_⟩
              · have hX2 : (thBound r) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (Nat.le_max_right _ _) 2
                have hIHs : dIH.stepCount = dIH0.stepCount := by
                  dsimp only [dIH]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                have hs1 := CoSDeriv.stepCount_trans (dPair.inCtx (.andR (.pos v) .hole))
                  (d2.trans ((dIH.inCtx (.andR La .hole)).trans (dBack'.trans dW)))
                have hs2 := CoSDeriv.stepCount_trans d2
                  ((dIH.inCtx (.andR La .hole)).trans (dBack'.trans dW))
                have hs3 := CoSDeriv.stepCount_trans (dIH.inCtx (.andR La .hole)) (dBack'.trans dW)
                have hs4 := CoSDeriv.stepCount_trans dBack' dW
                have hs5 : dBack'.stepCount = dBack.stepCount := by
                  dsimp only [dBack']; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
                have hInP := CoSDeriv.stepCount_inCtx (KSCtx.andR (.pos v) .hole) dPair
                have hInI := CoSDeriv.stepCount_inCtx (KSCtx.andR La .hole) dIH
                have h2s : d2.stepCount = 3 := rfl
                exact Nat.le_trans (Nat.le_of_eq (hs1.trans (congrArg _ (hs2.trans (congrArg _
                  (hs3.trans (congrArg _ hs4))))))) (by omega)
              · have hXr : thBound r ≤ X := Nat.le_max_right _ _
                have hIHm : dIH.maxFormSize = dIH0.maxFormSize := by
                  dsimp only [dIH]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
                  have hStart := dIH0.start_size_le_maxFormSize
                  have hEqSz : (KSForm.and (.pos v) (ksTH0 r' (t' - a))).size =
                      (KSForm.and (.pos v) (ksTH0Opt (r.eraseLeaf v) (t' - a))).size := by
                    simp [hEr, ksTH0Opt]
                  omega
                have h2m : d2.maxFormSize ≤ La.size + R'b.size + 4 := by
                  dsimp only [d2, ksStep, CoSDeriv.single]
                  simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                    CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
                    CoSLocalRule.concl, KSForm.size]; omega
                have hEqRsz := congrArg KSForm.size hEqR0
                have hm1 := CoSDeriv.maxFormSize_trans (dPair.inCtx (.andR (.pos v) .hole))
                  (d2.trans ((dIH.inCtx (.andR La .hole)).trans (dBack'.trans dW)))
                have hm2 := CoSDeriv.maxFormSize_trans d2
                  ((dIH.inCtx (.andR La .hole)).trans (dBack'.trans dW))
                have hm3 := CoSDeriv.maxFormSize_trans (dIH.inCtx (.andR La .hole)) (dBack'.trans dW)
                have hm4 := CoSDeriv.maxFormSize_trans dBack' dW
                have hm5 : dBack'.maxFormSize ≤ La.size + Rb1.size + 2 := by
                  dsimp only [dBack']; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
                  simp only [KSForm.size] at hEqRsz hmBack ⊢; dsimp only [La, Rb1]; omega
                have hInP : (dPair.inCtx (.andR (.pos v) .hole)).maxFormSize = 2 + dPair.maxFormSize := by
                  rw [CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size, KSForm.size]
                have hInI : (dIH.inCtx (.andR La .hole)).maxFormSize = La.size + 1 + dIH0.maxFormSize := by
                  rw [CoSDeriv.maxFormSize_inCtx, hIHm]; simp [KSCtx.size]
                dsimp only [La, R'b, Rb1] at hm1 hm2 hm3 hm4 h2m hm5 hInI ⊢
                exact Nat.le_trans (Nat.le_of_eq (hm1.trans (congrArg _ (hm2.trans (congrArg _
                  (hm3.trans (congrArg _ hm4))))))) (by omega)
            have hMapNe : terms.map (fun x => KSForm.and (.pos v) x) ≠ [] := by
              intro h; exact hTermsNe (List.map_eq_nil_iff.mp h)
            obtain ⟨dFold, hsFold, hmFold⟩ := ks_bigOrNE_fold (ksTH (.node l r) (t' + 1))
              (64 * X ^ 2 + 16 * B + 20) (3 * B + 16 * X + 16)
              (terms.map fun x => .and (.pos v) x) hMapNe hEach
            refine ⟨dDist.trans dFold, ?_, ?_⟩
            · rw [CoSDeriv.stepCount_trans]; rw [List.length_map] at hsFold
              have hFold' : dFold.stepCount ≤ N * (64 * X ^ 2 + 24 * B + 40) :=
                Nat.le_trans hsFold (Nat.mul_le_mul hTermsLen (by omega))
              exact ks_arith_shift_step (by omega) hXpos hBX (by omega) hFold' rfl
            · rw [CoSDeriv.maxFormSize_trans]
              have hMapSz : KSForm.listSize (terms.map fun x => KSForm.and (.pos v) x) =
                  KSForm.listSize terms + 2 * terms.length := by
                have hgen : ∀ xs : List KSForm,
                    KSForm.listSize (xs.map fun x => KSForm.and (.pos v) x) =
                      KSForm.listSize xs + 2 * xs.length := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons y ys ihy => simp [KSForm.listSize, KSForm.size, ihy]; omega
                exact hgen terms
              have hMapLen : (terms.map fun x => KSForm.and (.pos v) x).length = terms.length :=
                List.length_map _
              rw [hMapSz, hMapLen] at hmFold; omega

/-- **Lemma C (`ksPlus_th_neg_elim` — Negative-Literal Elimination in `KS⁺`):**
for any `v ∈ T.toList` (`T.toList.Nodup`) and `0 ≤ t < T.leaves`,
`ksTH0Opt (T.eraseLeaf v) t ⊢_{KS⁺} neg v ∨ ksTH T (t + 1)`. -/
theorem ksPlus_th_neg_elim (v : Nat) (T : VarTree) (t : Nat)
    (hmem : v ∈ T.toList) (hnd : T.toList.Nodup) (ht : t < T.leaves) :
    ∃ d : CoSDeriv .ksPlus (ksTH0Opt (T.eraseLeaf v) t) (.or (.neg v) (ksTH T (t + 1))),
      d.stepCount ≤ 64 * (thBound T) ^ 2 + 6 ∧
      d.maxFormSize ≤ 16 * thBound T + 4 := by
  obtain ⟨dIns, hsIns, hmIns⟩ := ksPlus_th_insert v T t hmem hnd ht
  let X := ksTH0Opt (T.eraseLeaf v) t
  have hXsz : X.size ≤ thBound T := by
    dsimp only [X]
    exact size_ksTH0Opt_le (T.eraseLeaf v) t T.leaves T.height (fun T' hT' => by
      have hs := VarTree.eraseLeaf_spec v T hmem hnd; rw [hT'] at hs; exact ⟨by omega, hs.2.1, by omega⟩)
  -- `X ⊢ X ∧ tt ⊢ tt ∧ X ⊢ (pos v ∨ neg v) ∧ X ⊢ (pos v ∧ X) ∨ neg v ⊢ T_{t+1} ∨ neg v ⊢ neg v ∨ T_{t+1}`
  let dPre : CoSDeriv .ksPlus X (.or (.and (.pos v) X) (.neg v)) :=
    (ksStep (.andUnitIntro X) rfl).trans <|
    (ksStep (.andComm X .tt) rfl).trans <|
    ((ksStep (.aiDown v) rfl).inCtx (.andL .hole X)).trans <|
    ksStep (.switch (.pos v) (.neg v) X) rfl
  let dAll := dPre.trans ((dIns.inCtx (.orL .hole (.neg v))).trans
    (ksStep (.orComm (ksTH T (t + 1)) (.neg v)) rfl))
  refine ⟨dAll, ?_, ?_⟩
  · dsimp only [dAll, dPre, ksStep, CoSDeriv.single]
    simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount]; omega
  · have hTsz : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
    have hPreM : dPre.maxFormSize ≤ X.size + 4 := by
      dsimp only [dPre, ksStep, CoSDeriv.single]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
        KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
    dsimp only [dAll, ksStep, CoSDeriv.single]
    simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
      KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
    omega

/-- Slice substitution `sliceSubst T t φ`: keeps `pos v` fixed and replaces `neg v` (for `v ∈ T.toList`)
by `ksTH0Opt (T.eraseLeaf v) t`. -/
def sliceSubst (T : VarTree) (t : Nat) (φ : KSForm) : KSForm :=
  φ.subst (fun v => .pos v) (fun v => if v ∈ T.toList then ksTH0Opt (T.eraseLeaf v) t else .neg v)

/-- Size bound for `sliceSubst T t φ`: `≤ φ.size * thBound T`. -/
theorem size_sliceSubst_le (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves) :
    ∀ φ : KSForm, (sliceSubst T t φ).size ≤ φ.size * thBound T
  | .tt => by simp [sliceSubst, KSForm.subst, KSForm.size]; have := thBound_pos T; omega
  | .ff => by simp [sliceSubst, KSForm.subst, KSForm.size]; have := thBound_pos T; omega
  | .pos v => by simp [sliceSubst, KSForm.subst, KSForm.size]; have := thBound_pos T; omega
  | .neg v => by
      dsimp only [sliceSubst, KSForm.subst]
      by_cases hv : v ∈ T.toList
      · simp only [hv, ↓reduceIte, KSForm.size, Nat.one_mul]
        exact size_ksTH0Opt_le (T.eraseLeaf v) t T.leaves T.height (fun T' hT' => by
          have hs := VarTree.eraseLeaf_spec v T hv hnd; rw [hT'] at hs; exact ⟨by omega, hs.2.1, by omega⟩)
      · simp only [hv, ↓reduceIte, KSForm.size, Nat.one_mul]; have := thBound_pos T; omega
  | .and φ ψ => by
      have h1 := size_sliceSubst_le T t hnd ht φ; have h2 := size_sliceSubst_le T t hnd ht ψ
      have hB := thBound_pos T
      simp only [sliceSubst, KSForm.subst, KSForm.size, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega
  | .or φ ψ => by
      have h1 := size_sliceSubst_le T t hnd ht φ; have h2 := size_sliceSubst_le T t hnd ht ψ
      have hB := thBound_pos T
      simp only [sliceSubst, KSForm.subst, KSForm.size, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega

/-- **Lemma D (`ksPlus_th_subst_lift` — Formula Slice Lifting in `KS⁺`):**
for every `φ : KSForm`, `sliceSubst T t φ ⊢_{KS⁺} φ ∨ ksTH T (t + 1)`. -/
theorem ksPlus_th_subst_lift (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves) :
    ∀ φ : KSForm,
      ∃ d : CoSDeriv .ksPlus (sliceSubst T t φ) (.or φ (ksTH T (t + 1))),
        d.stepCount ≤ φ.size * (64 * (thBound T) ^ 2 + 12 * thBound T + 16) ∧
        d.maxFormSize ≤ φ.size * (20 * thBound T + 10)
  | .tt => by
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      have hsq : thBound T ≤ (thBound T) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨ks_weak_orR .tt (ksTH T (t + 1)), ?_, ?_⟩
      · exact Nat.le_trans (stepCount_ks_weak_orR .tt _) (by simp [KSForm.size]; omega)
      · exact Nat.le_trans (maxFormSize_ks_weak_orR .tt _) (by simp [KSForm.size]; omega)
  | .ff => by
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      have hsq : thBound T ≤ (thBound T) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨ks_weak_orR .ff (ksTH T (t + 1)), ?_, ?_⟩
      · exact Nat.le_trans (stepCount_ks_weak_orR .ff _) (by simp [KSForm.size]; omega)
      · exact Nat.le_trans (maxFormSize_ks_weak_orR .ff _) (by simp [KSForm.size]; omega)
  | .pos v => by
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      have hsq : thBound T ≤ (thBound T) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨ks_weak_orR (.pos v) (ksTH T (t + 1)), ?_, ?_⟩
      · exact Nat.le_trans (stepCount_ks_weak_orR (.pos v) _) (by simp [KSForm.size]; omega)
      · exact Nat.le_trans (maxFormSize_ks_weak_orR (.pos v) _) (by simp [KSForm.size]; omega)
  | .neg v => by
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      by_cases hv : v ∈ T.toList
      · have hEq : sliceSubst T t (.neg v) = ksTH0Opt (T.eraseLeaf v) t := by
          simp [sliceSubst, KSForm.subst, hv]
        rw [hEq]
        obtain ⟨d, hs, hm⟩ := ksPlus_th_neg_elim v T t hv hnd ht
        exact ⟨d, by simp [KSForm.size]; omega, by simp [KSForm.size]; omega⟩
      · have hEq : sliceSubst T t (.neg v) = .neg v := by simp [sliceSubst, KSForm.subst, hv]
        rw [hEq]
        have hsq : thBound T ≤ (thBound T) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        refine ⟨ks_weak_orR (.neg v) (ksTH T (t + 1)), ?_, ?_⟩
        · exact Nat.le_trans (stepCount_ks_weak_orR (.neg v) _) (by simp [KSForm.size]; omega)
        · exact Nat.le_trans (maxFormSize_ks_weak_orR (.neg v) _) (by simp [KSForm.size]; omega)
  | .and φ ψ => by
      obtain ⟨d1, hs1, hm1⟩ := ksPlus_th_subst_lift T t hnd ht φ
      obtain ⟨d2, hs2, hm2⟩ := ksPlus_th_subst_lift T t hnd ht ψ
      let dPull := ks_pull_or_and (frag := .ksPlus) φ ψ (ksTH T (t + 1))
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      have hφle : φ.size ≤ φ.size * (20 * thBound T + 10) := Nat.le_mul_of_pos_right _ (by omega)
      have hψle : ψ.size ≤ ψ.size * (20 * thBound T + 10) := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨(d1.andCong d2).trans dPull, ?_, ?_⟩
      · have hp : dPull.stepCount ≤ 6 * (ksTH T (t + 1)).size + 5 :=
          stepCount_ks_pull_or_and (frag := .ksPlus) φ ψ (ksTH T (t + 1))
        have ht1 := CoSDeriv.stepCount_trans (d1.andCong d2) dPull
        have hc := CoSDeriv.stepCount_andCong d1 d2
        exact Nat.le_trans (Nat.le_of_eq ht1) (by simp only [KSForm.size, Nat.add_mul, Nat.one_mul]; omega)
      · have hp : dPull.maxFormSize ≤ φ.size + ψ.size + 2 * (ksTH T (t + 1)).size + 3 :=
          maxFormSize_ks_pull_or_and (frag := .ksPlus) φ ψ (ksTH T (t + 1))
        have ht1 := CoSDeriv.maxFormSize_trans (d1.andCong d2) dPull
        have hc := CoSDeriv.maxFormSize_andCong d1 d2
        exact Nat.le_trans (Nat.le_of_eq ht1) (by simp only [KSForm.size, Nat.add_mul, Nat.one_mul]; omega)
  | .or φ ψ => by
      obtain ⟨d1, hs1, hm1⟩ := ksPlus_th_subst_lift T t hnd ht φ
      obtain ⟨d2, hs2, hm2⟩ := ksPlus_th_subst_lift T t hnd ht ψ
      let dPull := ks_pull_or_or (frag := .ksPlus) φ ψ (ksTH T (t + 1))
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      have hφle : φ.size ≤ φ.size * (20 * thBound T + 10) := Nat.le_mul_of_pos_right _ (by omega)
      have hψle : ψ.size ≤ ψ.size * (20 * thBound T + 10) := Nat.le_mul_of_pos_right _ (by omega)
      refine ⟨(d1.orCong d2).trans dPull, ?_, ?_⟩
      · have hp : dPull.stepCount ≤ 6 * (ksTH T (t + 1)).size + 5 :=
          stepCount_ks_pull_or_or (frag := .ksPlus) φ ψ (ksTH T (t + 1))
        have ht1 := CoSDeriv.stepCount_trans (d1.orCong d2) dPull
        have hc := CoSDeriv.stepCount_orCong d1 d2
        exact Nat.le_trans (Nat.le_of_eq ht1) (by simp only [KSForm.size, Nat.add_mul, Nat.one_mul]; omega)
      · have hp : dPull.maxFormSize ≤ φ.size + ψ.size + 2 * (ksTH T (t + 1)).size + 3 :=
          maxFormSize_ks_pull_or_or (frag := .ksPlus) φ ψ (ksTH T (t + 1))
        have ht1 := CoSDeriv.maxFormSize_trans (d1.orCong d2) dPull
        have hc := CoSDeriv.maxFormSize_orCong d1 d2
        exact Nat.le_trans (Nat.le_of_eq ht1) (by simp only [KSForm.size, Nat.add_mul, Nat.one_mul]; omega)

/-- Context lifting of `sliceSubst T t`. -/
def sliceSubstCtx (T : VarTree) (t : Nat) (C : KSCtx) : KSCtx :=
  C.subst (fun v => .pos v) (fun v => if v ∈ T.toList then ksTH0Opt (T.eraseLeaf v) t else .neg v)
private theorem size_sliceSubstCtx_le (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves) :
    ∀ C : KSCtx, (sliceSubstCtx T t C).size ≤ C.size * thBound T
  | .hole => by simp [sliceSubstCtx, KSCtx.subst, KSCtx.size]
  | .andL C R => by
      have h1 := size_sliceSubstCtx_le T t hnd ht C; have h2 := size_sliceSubst_le T t hnd ht R
      have hB := thBound_pos T
      simp only [sliceSubstCtx, sliceSubst, KSCtx.subst, KSCtx.size, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega
  | .andR L C => by
      have h1 := size_sliceSubst_le T t hnd ht L; have h2 := size_sliceSubstCtx_le T t hnd ht C
      have hB := thBound_pos T
      simp only [sliceSubstCtx, sliceSubst, KSCtx.subst, KSCtx.size, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega
  | .orL C R => by
      have h1 := size_sliceSubstCtx_le T t hnd ht C; have h2 := size_sliceSubst_le T t hnd ht R
      have hB := thBound_pos T
      simp only [sliceSubstCtx, sliceSubst, KSCtx.subst, KSCtx.size, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega
  | .orR L C => by
      have h1 := size_sliceSubst_le T t hnd ht L; have h2 := size_sliceSubstCtx_le T t hnd ht C
      have hB := thBound_pos T
      simp only [sliceSubstCtx, sliceSubst, KSCtx.subst, KSCtx.size, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢; omega
private theorem ks_slice_local_rule (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves)
    (r : CoSLocalRule) (hr : r.inFrag .ks = true) (hNC : ∀ u, r = .aiDown u → u ∉ T.toList) :
    ∃ d : CoSDeriv .ksPlus (sliceSubst T t r.prem) (sliceSubst T t r.concl),
      d.stepCount ≤ 6 * thBound T + 2 ∧
      d.maxFormSize ≤ max (sliceSubst T t r.prem).size (sliceSubst T t r.concl).size + 2 * thBound T + 2 := by
  have hB := thBound_pos T
  have h1s : ∀ {A B : KSForm} (r' : CoSLocalRule) (h : r'.minFrag = .ks)
      (hp : r'.prem = A) (hc : r'.concl = B),
      ∃ d : CoSDeriv .ksPlus A B,
        d.stepCount ≤ 6 * thBound T + 2 ∧ d.maxFormSize ≤ max A.size B.size + 2 * thBound T + 2 := by
    intro A B r' h hp hc; subst hp; subst hc
    exact ⟨ksStep r' h, by simp only [ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega,
      by simp only [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill]; omega⟩
  cases r with
  | orComm a b => exact h1s (.orComm _ _) rfl rfl rfl
  | andComm a b => exact h1s (.andComm _ _) rfl rfl rfl
  | orAssocL a b c => exact h1s (.orAssocL _ _ _) rfl rfl rfl
  | orAssocR a b c => exact h1s (.orAssocR _ _ _) rfl rfl rfl
  | andAssocL a b c => exact h1s (.andAssocL _ _ _) rfl rfl rfl
  | andAssocR a b c => exact h1s (.andAssocR _ _ _) rfl rfl rfl
  | andUnitIntro a => exact h1s (.andUnitIntro _) rfl rfl rfl
  | andUnitElim a => exact h1s (.andUnitElim _) rfl rfl rfl
  | orUnitIntro a => exact h1s (.orUnitIntro _) rfl rfl rfl
  | orUnitElim a => exact h1s (.orUnitElim _) rfl rfl rfl
  | ttOrIntro => exact h1s .ttOrIntro rfl rfl rfl
  | ttOrElim => exact h1s .ttOrElim rfl rfl rfl
  | ffAndIntro => exact h1s .ffAndIntro rfl rfl rfl
  | ffAndElim => exact h1s .ffAndElim rfl rfl rfl
  | switch a b c => exact h1s (.switch _ _ _) rfl rfl rfl
  | medial a b c d => exact h1s (.medial _ _ _ _) rfl rfl rfl
  | uwDown => exact h1s .uwDown rfl rfl rfl
  | awDownPos u => exact h1s (.awDownPos u) rfl rfl rfl
  | acDownPos u => exact h1s (.acDownPos u) rfl rfl rfl
  | awDownNeg u =>
      have hsz : (sliceSubst T t (.neg u)).size ≤ thBound T := by
        simpa [KSForm.size] using size_sliceSubst_le T t hnd ht (.neg u)
      dsimp only [CoSLocalRule.prem, CoSLocalRule.concl]
      refine ⟨ks_general_weak (sliceSubst T t (.neg u)),
        Nat.le_trans (stepCount_ks_general_weak _) (by omega),
        Nat.le_trans (maxFormSize_ks_general_weak _) (by omega)⟩
  | acDownNeg u =>
      have hsz : (sliceSubst T t (.neg u)).size ≤ thBound T := by
        simpa [KSForm.size] using size_sliceSubst_le T t hnd ht (.neg u)
      dsimp only [CoSLocalRule.prem, CoSLocalRule.concl]
      refine ⟨ks_general_contr (sliceSubst T t (.neg u)),
        Nat.le_trans (stepCount_ks_general_contr _) (by omega),
        Nat.le_trans (maxFormSize_ks_general_contr _) (by omega)⟩
  | aiDown u =>
      have hu := hNC u rfl
      have hEq : sliceSubst T t (.or (.pos u) (.neg u)) = .or (.pos u) (.neg u) := by
        simp [sliceSubst, KSForm.subst, hu]
      dsimp only [CoSLocalRule.prem, CoSLocalRule.concl]
      exact h1s (.aiDown u) rfl rfl hEq.symm
  | aiUp _ | awUpPos _ | awUpNeg _ | acUpPos _ | acUpNeg _ =>
      simp [CoSLocalRule.inFrag, CoSLocalRule.minFrag, CoSFrag.le, CoSFrag.rank] at hr
private def countCutAiDown (T : VarTree) : {A B : KSForm} → CoSDeriv .ks A B → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ (.aiDown u) _ _ _ rest => (if u ∈ T.toList then 1 else 0) + countCutAiDown T rest
  | _, _, .step _ _ _ _ _ rest => countCutAiDown T rest
private theorem ks_slice_replay_zero (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves)
    {A B : KSForm} (d : CoSDeriv .ks A B) (h0 : countCutAiDown T d = 0) :
    ∃ d' : CoSDeriv .ksPlus (sliceSubst T t A) (sliceSubst T t B),
      d'.stepCount ≤ d.stepCount * (6 * thBound T + 2) ∧
      d'.maxFormSize ≤ (d.maxFormSize + 4) * thBound T := by
  have hB := thBound_pos T
  induction d with
  | refl A =>
      have hsz := size_sliceSubst_le T t hnd ht A
      exact ⟨.refl _, Nat.zero_le _, by simp only [CoSDeriv.maxFormSize, Nat.add_mul]; omega⟩
  | step ctx r hfrag hp hm rest ih =>
      subst hp; subst hm
      have hNC : ∀ u, r = .aiDown u → u ∉ T.toList := by
        intro u hu; subst hu; simp only [countCutAiDown] at h0; by_contra hm'; simp [hm'] at h0
      have h0r : countCutAiDown T rest = 0 := by cases r <;> simp [countCutAiDown] at h0 <;> omega
      obtain ⟨dL, hsL, hmL⟩ := ks_slice_local_rule T t hnd ht r hfrag hNC
      obtain ⟨dR, hsR, hmR⟩ := ih h0r
      have hFP : (sliceSubstCtx T t ctx).fill (sliceSubst T t r.prem) = sliceSubst T t (ctx.fill r.prem) :=
        KSCtx.fill_subst _ _ ctx r.prem
      have hFC : (sliceSubstCtx T t ctx).fill (sliceSubst T t r.concl) = sliceSubst T t (ctx.fill r.concl) :=
        KSCtx.fill_subst _ _ ctx r.concl
      let dStep : CoSDeriv .ksPlus (sliceSubst T t (ctx.fill r.prem)) (sliceSubst T t (ctx.fill r.concl)) :=
        (CoSDeriv.castEq hFP.symm).trans ((dL.inCtx (sliceSubstCtx T t ctx)).trans (CoSDeriv.castEq hFC))
      refine ⟨dStep.trans dR, ?_, ?_⟩
      · have hs : dStep.stepCount = dL.stepCount := by
          dsimp only [dStep]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq,
            CoSDeriv.stepCount_inCtx]; omega
        rw [CoSDeriv.stepCount_trans, hs]
        simp only [CoSDeriv.stepCount, Nat.add_mul, Nat.one_mul]; omega
      · have hCsz := size_sliceSubstCtx_le T t hnd ht ctx
        have hPsz := size_sliceSubst_le T t hnd ht r.prem
        have hQsz := size_sliceSubst_le T t hnd ht r.concl
        set M := max (ctx.fill r.prem).size rest.maxFormSize
        have hM1 : ctx.size + r.prem.size ≤ M := by rw [← KSCtx.size_fill]; exact Nat.le_max_left _ _
        have hM2 : ctx.size + r.concl.size ≤ M := by
          rw [← KSCtx.size_fill]; exact Nat.le_trans rest.start_size_le_maxFormSize (Nat.le_max_right _ _)
        have hMul1 : ctx.size * thBound T + r.prem.size * thBound T ≤ M * thBound T := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hM1
        have hMul2 : ctx.size * thBound T + r.concl.size * thBound T ≤ M * thBound T := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hM2
        have hMulR : rest.maxFormSize * thBound T ≤ M * thBound T :=
          Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
        have hS1 : (sliceSubst T t (ctx.fill r.prem)).size ≤ M * thBound T :=
          Nat.le_trans (size_sliceSubst_le T t hnd ht _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
        have hS2 : (sliceSubst T t (ctx.fill r.concl)).size ≤ M * thBound T :=
          Nat.le_trans (size_sliceSubst_le T t hnd ht _)
            (Nat.mul_le_mul_right _ (Nat.le_trans rest.start_size_le_maxFormSize (Nat.le_max_right _ _)))
        have hS2' : ((sliceSubstCtx T t ctx).fill (sliceSubst T t r.concl)).size ≤ M * thBound T := by
          rw [hFC]; exact hS2
        have hm : dStep.maxFormSize ≤ M * thBound T + 4 * thBound T := by
          dsimp only [dStep]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq,
            CoSDeriv.maxFormSize_inCtx]; omega
        rw [CoSDeriv.maxFormSize_trans]
        change max dStep.maxFormSize dR.maxFormSize ≤ (M + 4) * thBound T
        simp only [Nat.add_mul] at hmR ⊢; omega
private theorem ks_slice_replay_pos (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves)
    {A B : KSForm} (d : CoSDeriv .ks A B) (hpos : 1 ≤ countCutAiDown T d) :
    ∃ d' : CoSDeriv .ksPlus (.and (ksTH0 T t) (sliceSubst T t A)) (sliceSubst T t B),
      d'.stepCount ≤ d.stepCount * (128 * (thBound T) ^ 2 + 4 * d.maxFormSize * thBound T + 16 * thBound T + 16) ∧
      d'.maxFormSize ≤ (d.maxFormSize + 36) * thBound T := by
  have hB := thBound_pos T; have hTsz : (ksTH0 T t).size ≤ thBound T := size_ksTH0_le T t (by omega)
  induction d with
  | refl A => simp [countCutAiDown] at hpos
  | step ctx r hfrag hp hm rest ih =>
      subst hp; subst hm
      have hFP : (sliceSubstCtx T t ctx).fill (sliceSubst T t r.prem) = sliceSubst T t (ctx.fill r.prem) :=
        KSCtx.fill_subst _ _ ctx r.prem
      have hFC : (sliceSubstCtx T t ctx).fill (sliceSubst T t r.concl) = sliceSubst T t (ctx.fill r.concl) :=
        KSCtx.fill_subst _ _ ctx r.concl
      have hCsz := size_sliceSubstCtx_le T t hnd ht ctx
      set M := max (ctx.fill r.prem).size rest.maxFormSize
      have hM1 : ctx.size + r.prem.size ≤ M := by rw [← KSCtx.size_fill]; exact Nat.le_max_left _ _
      have hM2 : ctx.size + r.concl.size ≤ M := by
        rw [← KSCtx.size_fill]; exact Nat.le_trans rest.start_size_le_maxFormSize (Nat.le_max_right _ _)
      have hMulC : ctx.size * thBound T ≤ M * thBound T := Nat.mul_le_mul_right _ (by omega)
      have hMul1 : ctx.size * thBound T + r.prem.size * thBound T ≤ M * thBound T := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hM1
      have hMul2 : ctx.size * thBound T + r.concl.size * thBound T ≤ M * thBound T := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hM2
      have hMulR : rest.maxFormSize * thBound T ≤ M * thBound T := Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
      have h4R : 4 * rest.maxFormSize * thBound T ≤ 4 * M * thBound T := by
        rw [Nat.mul_assoc 4 rest.maxFormSize, Nat.mul_assoc 4 M]; exact Nat.mul_le_mul_left 4 hMulR
      have h4C : 4 * (ctx.size * thBound T) ≤ 4 * M * thBound T := by
        rw [Nat.mul_assoc 4 M]; exact Nat.mul_le_mul_left 4 hMulC
      have hMonoRest :
          rest.stepCount * (128 * (thBound T) ^ 2 + 4 * rest.maxFormSize * thBound T + 16 * thBound T + 16) ≤
          rest.stepCount * (128 * (thBound T) ^ 2 + 4 * M * thBound T + 16 * thBound T + 16) :=
        Nat.mul_le_mul_left _ (by omega)
      have hS1 : (sliceSubst T t (ctx.fill r.prem)).size ≤ M * thBound T :=
        Nat.le_trans (size_sliceSubst_le T t hnd ht _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
      have hS2 : (sliceSubst T t (ctx.fill r.concl)).size ≤ M * thBound T :=
        Nat.le_trans (size_sliceSubst_le T t hnd ht _)
          (Nat.mul_le_mul_right _ (Nat.le_trans rest.start_size_le_maxFormSize (Nat.le_max_right _ _)))
      by_cases hCut : ∃ u, r = .aiDown u ∧ u ∈ T.toList
      · rcases hCut with ⟨u, rfl, hu⟩
        obtain ⟨dExt, hsExt, hmExt⟩ := ksPlus_th_extract u T t hu hnd ht
        have hEqConcl : sliceSubst T t (.or (.pos u) (.neg u)) = .or (.pos u) (ksTH0Opt (T.eraseLeaf u) t) := by
          simp [sliceSubst, KSForm.subst, hu]
        have hFPtt : (sliceSubstCtx T t ctx).fill .tt = sliceSubst T t (ctx.fill .tt) := hFP
        let dPush := ks_ctx_push_and (frag := .ksPlus) (sliceSubstCtx T t ctx) (ksTH0 T t)
        let dMid := (dExt.trans (CoSDeriv.castEq hEqConcl.symm)).inCtx (sliceSubstCtx T t ctx)
        let dUse : CoSDeriv .ksPlus (.and (ksTH0 T t) (sliceSubst T t (ctx.fill .tt)))
            (sliceSubst T t (ctx.fill (.or (.pos u) (.neg u)))) :=
          (CoSDeriv.castEq (congrArg (.and (ksTH0 T t)) hFPtt.symm)).trans <|
          dPush.trans (dMid.trans (CoSDeriv.castEq hFC))
        have hUseS : dUse.stepCount ≤ 128 * (thBound T) ^ 2 + 4 * M * thBound T + 2 := by
          have hp : dPush.stepCount ≤ 4 * (sliceSubstCtx T t ctx).size + 1 :=
            stepCount_ks_ctx_push_and (frag := .ksPlus) (sliceSubstCtx T t ctx) (ksTH0 T t)
          have h1 := CoSDeriv.stepCount_trans (CoSDeriv.castEq (congrArg (.and (ksTH0 T t)) hFPtt.symm))
            (dPush.trans (dMid.trans (CoSDeriv.castEq hFC)))
          have h2 := CoSDeriv.stepCount_trans dPush (dMid.trans (CoSDeriv.castEq hFC))
          have h3 := CoSDeriv.stepCount_trans dMid (CoSDeriv.castEq hFC)
          have hMids : dMid.stepCount = dExt.stepCount := by
            dsimp only [dMid]; rw [CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount_trans,
              CoSDeriv.stepCount_castEq]; omega
          have hC1 : (CoSDeriv.castEq (frag := .ksPlus) (congrArg (.and (ksTH0 T t)) hFPtt.symm)).stepCount = 0 :=
            CoSDeriv.stepCount_castEq _
          have hC2 : (CoSDeriv.castEq (frag := .ksPlus) hFC).stepCount = 0 := CoSDeriv.stepCount_castEq _
          dsimp only [dUse]; omega
        have hUseM : dUse.maxFormSize ≤ M * thBound T + 34 * thBound T := by
          have hp : dPush.maxFormSize ≤ (sliceSubstCtx T t ctx).size + (ksTH0 T t).size + 2 :=
            maxFormSize_ks_ctx_push_and (frag := .ksPlus) (sliceSubstCtx T t ctx) (ksTH0 T t)
          have hEnd := dExt.end_size_le_maxFormSize
          have hS1' : (sliceSubst T t (ctx.fill .tt)).size ≤ M * thBound T := hS1
          have hFCsz : ((sliceSubstCtx T t ctx).fill (sliceSubst T t (.or (.pos u) (.neg u)))).size ≤
              M * thBound T := by
            rw [hFC]; exact hS2
          have h1 := CoSDeriv.maxFormSize_trans (CoSDeriv.castEq (congrArg (.and (ksTH0 T t)) hFPtt.symm))
            (dPush.trans (dMid.trans (CoSDeriv.castEq hFC)))
          have h2 := CoSDeriv.maxFormSize_trans dPush (dMid.trans (CoSDeriv.castEq hFC))
          have h3 := CoSDeriv.maxFormSize_trans dMid (CoSDeriv.castEq hFC)
          have hMidm : dMid.maxFormSize = (sliceSubstCtx T t ctx).size + dExt.maxFormSize := by
            dsimp only [dMid]; rw [CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize_trans,
              CoSDeriv.maxFormSize_castEq]; omega
          have hC1 := CoSDeriv.maxFormSize_castEq (frag := .ksPlus) (congrArg (.and (ksTH0 T t)) hFPtt.symm)
          have hC2 := CoSDeriv.maxFormSize_castEq (frag := .ksPlus) hFC
          dsimp only [dUse]; dsimp only [CoSLocalRule.concl] at hC2; simp only [KSForm.size] at hC1; omega
        by_cases hr0 : countCutAiDown T rest = 0
        · obtain ⟨dR, hsR, hmR⟩ := ks_slice_replay_zero T t hnd ht rest hr0
          refine ⟨dUse.trans dR, ?_, ?_⟩
          · rw [CoSDeriv.stepCount_trans]
            have hRle : rest.stepCount * (6 * thBound T + 2) ≤
                rest.stepCount * (128 * (thBound T) ^ 2 + 4 * M * thBound T + 16 * thBound T + 16) :=
              Nat.mul_le_mul_left _ (by omega)
            change dUse.stepCount + dR.stepCount ≤
              (rest.stepCount + 1) * (128 * (thBound T) ^ 2 + 4 * M * thBound T + 16 * thBound T + 16)
            rw [Nat.add_mul, Nat.one_mul]; omega
          · rw [CoSDeriv.maxFormSize_trans]
            change max dUse.maxFormSize dR.maxFormSize ≤ (M + 36) * thBound T
            simp only [Nat.add_mul] at hmR ⊢; omega
        · obtain ⟨dR, hsR, hmR⟩ := ih (by omega)
          let dDup := ksPlus_general_cocontr (frag := .ksPlus) (Nat.le_refl _) (ksTH0 T t)
          let dPre : CoSDeriv .ksPlus (.and (ksTH0 T t) (sliceSubst T t (ctx.fill .tt)))
              (.and (ksTH0 T t) (.and (ksTH0 T t) (sliceSubst T t (ctx.fill .tt)))) :=
            (dDup.inCtx (.andL .hole _)).trans (ksStep (.andAssocL _ _ _) rfl)
          refine ⟨dPre.trans ((dUse.inCtx (.andR (ksTH0 T t) .hole)).trans dR), ?_, ?_⟩
          · have hds : dDup.stepCount ≤ 6 * (ksTH0 T t).size :=
              stepCount_ksPlus_general_cocontr (frag := .ksPlus) (Nat.le_refl _) (ksTH0 T t)
            have hPreS : dPre.stepCount ≤ 6 * thBound T + 1 := by
              dsimp only [dPre]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
                ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega
            have ht1 := CoSDeriv.stepCount_trans dPre ((dUse.inCtx (.andR (ksTH0 T t) .hole)).trans dR)
            have ht2 := CoSDeriv.stepCount_trans (dUse.inCtx (.andR (ksTH0 T t) .hole)) dR
            have hin := CoSDeriv.stepCount_inCtx (KSCtx.andR (ksTH0 T t) .hole) dUse
            change (dPre.trans ((dUse.inCtx (.andR (ksTH0 T t) .hole)).trans dR)).stepCount ≤
              (rest.stepCount + 1) * (128 * (thBound T) ^ 2 + 4 * M * thBound T + 16 * thBound T + 16)
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have hdm : dDup.maxFormSize ≤ 2 * (ksTH0 T t).size + 1 :=
              maxFormSize_ksPlus_general_cocontr (frag := .ksPlus) (Nat.le_refl _) (ksTH0 T t)
            have hS1' : (sliceSubst T t (ctx.fill .tt)).size ≤ M * thBound T := hS1
            have hPreM : dPre.maxFormSize ≤ M * thBound T + 36 * thBound T := by
              dsimp only [dPre, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
                KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
            have ht1 := CoSDeriv.maxFormSize_trans dPre ((dUse.inCtx (.andR (ksTH0 T t) .hole)).trans dR)
            have ht2 := CoSDeriv.maxFormSize_trans (dUse.inCtx (.andR (ksTH0 T t) .hole)) dR
            have hin := CoSDeriv.maxFormSize_inCtx (KSCtx.andR (ksTH0 T t) .hole) dUse
            change (dPre.trans ((dUse.inCtx (.andR (ksTH0 T t) .hole)).trans dR)).maxFormSize ≤
              (M + 36) * thBound T
            simp only [KSCtx.size, Nat.add_mul] at hin hmR ⊢; omega
      · have hNC : ∀ u, r = .aiDown u → u ∉ T.toList := fun u hu hm' => hCut ⟨u, hu, hm'⟩
        have hposR : 1 ≤ countCutAiDown T rest := by
          cases r with
          | aiDown u =>
              have hu := hNC u rfl; simp only [countCutAiDown, hu, ↓reduceIte] at hpos; omega
          | _ => simp only [countCutAiDown] at hpos; exact hpos
        obtain ⟨dL, hsL, hmL⟩ := ks_slice_local_rule T t hnd ht r hfrag hNC
        obtain ⟨dR, hsR, hmR⟩ := ih hposR
        let dStep : CoSDeriv .ksPlus (sliceSubst T t (ctx.fill r.prem)) (sliceSubst T t (ctx.fill r.concl)) :=
          (CoSDeriv.castEq hFP.symm).trans ((dL.inCtx (sliceSubstCtx T t ctx)).trans (CoSDeriv.castEq hFC))
        refine ⟨(dStep.inCtx (.andR (ksTH0 T t) .hole)).trans dR, ?_, ?_⟩
        · have hs : dStep.stepCount = dL.stepCount := by
            dsimp only [dStep]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq,
              CoSDeriv.stepCount_inCtx]; omega
          rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, hs]
          change dL.stepCount + dR.stepCount ≤
            (rest.stepCount + 1) * (128 * (thBound T) ^ 2 + 4 * M * thBound T + 16 * thBound T + 16)
          rw [Nat.add_mul, Nat.one_mul]; omega
        · have hPsz := size_sliceSubst_le T t hnd ht r.prem
          have hQsz := size_sliceSubst_le T t hnd ht r.concl
          have hFCsz : ((sliceSubstCtx T t ctx).fill (sliceSubst T t r.concl)).size ≤ M * thBound T := by
            rw [hFC]; exact hS2
          have hm : dStep.maxFormSize ≤ M * thBound T + 4 * thBound T := by
            dsimp only [dStep]; simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq,
              CoSDeriv.maxFormSize_inCtx]; omega
          rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx]
          change max ((KSCtx.andR (ksTH0 T t) .hole).size + dStep.maxFormSize) dR.maxFormSize ≤
            (M + 36) * thBound T
          simp only [KSCtx.size, Nat.add_mul] at hmR ⊢; omega
private theorem ksPlus_collapse_cutAtoms (T : VarTree) (t : Nat) (hnd : T.toList.Nodup) (ht : t < T.leaves) :
    ∀ (vs : List Nat), (∀ v ∈ vs, v ∈ T.toList) →
      ∃ d : CoSDeriv .ksPlus (sliceSubst T t (KSForm.bigOr (vs.map cutAtom))) (ksTH T (t + 1)),
        d.stepCount ≤ (vs.length + 1) * (64 * (thBound T) ^ 2 + 24 * thBound T + 12) ∧
        d.maxFormSize ≤ (20 * vs.length + 20) * thBound T
  | [], _ => by
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      refine ⟨ks_general_weak (ksTH T (t + 1)),
        Nat.le_trans (stepCount_ks_general_weak _) (by simp; omega),
        Nat.le_trans (maxFormSize_ks_general_weak _) (by simp; omega)⟩
  | v :: vs, hvs => by
      have hv : v ∈ T.toList := hvs v List.mem_cons_self
      obtain ⟨dIns, hsIns, hmIns⟩ := ksPlus_th_insert v T t hv hnd ht
      obtain ⟨dRest, hsRest, hmRest⟩ := ksPlus_collapse_cutAtoms T t hnd ht vs
        (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
      have hEqHead : sliceSubst T t (cutAtom v) = .and (.pos v) (ksTH0Opt (T.eraseLeaf v) t) := by
        simp [sliceSubst, cutAtom, KSForm.subst, hv]
      let dH : CoSDeriv .ksPlus (sliceSubst T t (cutAtom v)) (ksTH T (t + 1)) :=
        (CoSDeriv.castEq hEqHead).trans dIns
      let dC := ks_general_contr (frag := .ksPlus) (ksTH T (t + 1))
      have hT : (ksTH T (t + 1)).size ≤ thBound T := size_ksTH_le T (t + 1) (by omega) (by omega)
      have hB := thBound_pos T
      refine ⟨(dH.orCong dRest).trans dC, ?_, ?_⟩
      · have hc : dC.stepCount ≤ 6 * (ksTH T (t + 1)).size := stepCount_ks_general_contr _
        have ht1 := CoSDeriv.stepCount_trans (dH.orCong dRest) dC
        have ho := CoSDeriv.stepCount_orCong dH dRest
        have hHs : dH.stepCount = dIns.stepCount := by
          dsimp only [dH]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
        exact Nat.le_trans (Nat.le_of_eq ht1)
          (by simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsRest ⊢; omega)
      · have hc : dC.maxFormSize ≤ 2 * (ksTH T (t + 1)).size + 1 := maxFormSize_ks_general_contr _
        have ht1 := CoSDeriv.maxFormSize_trans (dH.orCong dRest) dC
        have ho := CoSDeriv.maxFormSize_orCong dH dRest
        have hHm : dH.maxFormSize = dIns.maxFormSize := by
          dsimp only [dH]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
          have hst := dIns.start_size_le_maxFormSize; rw [hEqHead]; omega
        exact Nat.le_trans (Nat.le_of_eq ht1)
          (by simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.one_mul] at hmRest ⊢; omega)
private theorem stepCount_ksSwitchR_le (A B C : KSForm) :
    (ksSwitchR (frag := .ksPlus) A B C).stepCount ≤ 4 := by
  simp [ksSwitchR, ksStep, CoSDeriv.single]
private theorem maxFormSize_ksSwitchR_le (A B C : KSForm) :
    (ksSwitchR (frag := .ksPlus) A B C).maxFormSize ≤ A.size + B.size + C.size + 4 := by
  simp [ksSwitchR, ksStep, CoSDeriv.single, KSCtx.size, KSCtx.fill, CoSLocalRule.prem,
    CoSLocalRule.concl, KSForm.size]; omega
private theorem stepCount_ksSwitchRL_le (A B C : KSForm) :
    (ksSwitchRL (frag := .ksPlus) A B C).stepCount ≤ 6 := by
  have h1 := stepCount_ksSwitchR_le A C B
  simp only [ksSwitchRL, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
    CoSDeriv.single, CoSDeriv.stepCount]; omega
private theorem maxFormSize_ksSwitchRL_le (A B C : KSForm) :
    (ksSwitchRL (frag := .ksPlus) A B C).maxFormSize ≤ A.size + B.size + C.size + 4 := by
  have h1 := maxFormSize_ksSwitchR_le A C B
  simp only [ksSwitchRL, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
    CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
    CoSLocalRule.concl, KSForm.size]; omega
private theorem ks_substBool_true_to_self (v : Nat) :
    ∀ (φ : KSForm), φ.occPos v = 0 →
      ∃ d : CoSDeriv .ksPlus (φ.substBool v true) φ,
        d.stepCount ≤ φ.size ∧ d.maxFormSize ≤ 4 * φ.size
  | .tt, _ => ⟨.refl .tt, Nat.zero_le _, by simp [KSForm.substBool, KSForm.subst, KSForm.size]⟩
  | .ff, _ => ⟨.refl .ff, Nat.zero_le _, by simp [KSForm.substBool, KSForm.subst, KSForm.size]⟩
  | .pos u, h0 => by
      have hne : u ≠ v := by intro h; subst h; simp [KSForm.occPos] at h0
      have hEq : (KSForm.pos u).substBool v true = .pos u := by simp [KSForm.substBool, KSForm.subst, hne]
      rw [hEq]; exact ⟨.refl _, Nat.zero_le _, by simp [KSForm.size]⟩
  | .neg u, _ => by
      by_cases h : u = v
      · subst h
        have hEq : (KSForm.neg u).substBool u true = .ff := by simp [KSForm.substBool, KSForm.subst]
        rw [hEq]
        exact ⟨ksStep (.awDownNeg u) rfl, by simp [ksStep, CoSDeriv.single, KSForm.size],
          by simp [ksStep, CoSDeriv.single, KSForm.size]⟩
      · have hEq : (KSForm.neg u).substBool v true = .neg u := by simp [KSForm.substBool, KSForm.subst, h]
        rw [hEq]; exact ⟨.refl _, Nat.zero_le _, by simp [KSForm.size]⟩
  | .and a b, h0 => by
      simp only [KSForm.occPos] at h0
      obtain ⟨d1, hs1, hm1⟩ := ks_substBool_true_to_self v a (by omega)
      obtain ⟨d2, hs2, hm2⟩ := ks_substBool_true_to_self v b (by omega)
      refine ⟨d1.andCong d2, ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_andCong d1 d2)) (by simp [KSForm.size]; omega)
      · exact Nat.le_trans (CoSDeriv.maxFormSize_andCong d1 d2) (by simp [KSForm.size]; omega)
  | .or a b, h0 => by
      simp only [KSForm.occPos] at h0
      obtain ⟨d1, hs1, hm1⟩ := ks_substBool_true_to_self v a (by omega)
      obtain ⟨d2, hs2, hm2⟩ := ks_substBool_true_to_self v b (by omega)
      refine ⟨d1.orCong d2, ?_, ?_⟩
      · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_orCong d1 d2)) (by simp [KSForm.size]; omega)
      · exact Nat.le_trans (CoSDeriv.maxFormSize_orCong d1 d2) (by simp [KSForm.size]; omega)
private theorem ksPlus_lift_pos_true (v : Nat) :
    ∀ (φ : KSForm), 1 ≤ φ.occPos v →
      ∃ d : CoSDeriv .ksPlus (.and (.pos v) (φ.substBool v true)) φ,
        d.stepCount ≤ 16 * φ.size ∧ d.maxFormSize ≤ 10 * φ.size
  | .tt, h | .ff, h | .neg _, h => by simp [KSForm.occPos] at h
  | .pos u, h => by
      have hu : u = v := by by_contra hne; simp [KSForm.occPos, hne] at h
      subst hu
      have hEq : (KSForm.pos u).substBool u true = .tt := by simp [KSForm.substBool, KSForm.subst]
      rw [hEq]
      exact ⟨ksStep (.andUnitElim (.pos u)) rfl, by simp [ksStep, CoSDeriv.single, KSForm.size],
        by simp [ksStep, CoSDeriv.single, KSForm.size]⟩
  | .and a b, h => by
      simp only [KSForm.occPos] at h
      let A := a.substBool v true; let B := b.substBool v true
      have hAsz : A.size = a.size := KSForm.size_substBool v true a
      have hBsz : B.size = b.size := KSForm.size_substBool v true b
      by_cases ha : 1 ≤ a.occPos v
      · obtain ⟨d1, hs1, hm1⟩ := ksPlus_lift_pos_true v a ha
        by_cases hb : 1 ≤ b.occPos v
        · obtain ⟨d2, hs2, hm2⟩ := ksPlus_lift_pos_true v b hb
          let dDup : CoSDeriv .ksPlus (.and (.pos v) (.and A B)) (.and (.and (.pos v) A) (.and (.pos v) B)) :=
            ((CoSDeriv.single (.acUpPos v) rfl).inCtx (.andL .hole (.and A B))).trans <|
            (ksStep (.andAssocL (.pos v) (.pos v) (.and A B)) rfl).trans <|
            ((ksStep (.andAssocR (.pos v) A B) rfl).inCtx (.andR (.pos v) .hole)).trans <|
            ((ksStep (.andComm (.pos v) A) rfl).inCtx (.andR (.pos v) (.andL .hole B))).trans <|
            ((ksStep (.andAssocL A (.pos v) B) rfl).inCtx (.andR (.pos v) .hole)).trans <|
            ksStep (.andAssocR (.pos v) A (.and (.pos v) B)) rfl
          refine ⟨dDup.trans (d1.andCong d2), ?_, ?_⟩
          · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dDup (d1.andCong d2)))
              (by rw [CoSDeriv.stepCount_andCong]; dsimp only [dDup, ksStep, CoSDeriv.single]
                  simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount,
                    KSForm.size]; omega)
          · have hdm : dDup.maxFormSize ≤ A.size + B.size + 5 := by
              dsimp only [dDup, ksStep, CoSDeriv.single]
              simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
                KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
            have hc := CoSDeriv.maxFormSize_andCong d1 d2
            exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dDup (d1.andCong d2)))
              (by simp only [KSForm.size]; omega)
        · obtain ⟨d2, hs2, hm2⟩ := ks_substBool_true_to_self v b (by omega)
          let dPre : CoSDeriv .ksPlus (.and (.pos v) (.and A B)) (.and (.and (.pos v) A) B) :=
            ksStep (.andAssocR (.pos v) A B) rfl
          refine ⟨dPre.trans (d1.andCong d2), ?_, ?_⟩
          · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dPre (d1.andCong d2)))
              (by rw [CoSDeriv.stepCount_andCong]; simp [dPre, ksStep, CoSDeriv.single, KSForm.size]; omega)
          · have hc := CoSDeriv.maxFormSize_andCong d1 d2
            have hpm : dPre.maxFormSize ≤ A.size + B.size + 4 := by
              simp [dPre, ksStep, CoSDeriv.single, KSForm.size]; omega
            exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dPre (d1.andCong d2)))
              (by simp only [KSForm.size]; omega)
      · obtain ⟨d1, hs1, hm1⟩ := ks_substBool_true_to_self v a (by omega)
        obtain ⟨d2, hs2, hm2⟩ := ksPlus_lift_pos_true v b (by omega)
        let dPre : CoSDeriv .ksPlus (.and (.pos v) (.and A B)) (.and A (.and (.pos v) B)) :=
          (ksStep (.andAssocR (.pos v) A B) rfl).trans <|
          ((ksStep (.andComm (.pos v) A) rfl).inCtx (.andL .hole B)).trans <|
          ksStep (.andAssocL A (.pos v) B) rfl
        refine ⟨dPre.trans (d1.andCong d2), ?_, ?_⟩
        · exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dPre (d1.andCong d2)))
            (by rw [CoSDeriv.stepCount_andCong]; dsimp only [dPre, ksStep, CoSDeriv.single]
                simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount, KSForm.size]; omega)
        · have hpm : dPre.maxFormSize ≤ A.size + B.size + 4 := by
            dsimp only [dPre, ksStep, CoSDeriv.single]
            simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
              KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
          have hc := CoSDeriv.maxFormSize_andCong d1 d2
          exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dPre (d1.andCong d2)))
            (by simp only [KSForm.size]; omega)
  | .or a b, h => by
      simp only [KSForm.occPos] at h
      let A := a.substBool v true; let B := b.substBool v true
      have hAsz : A.size = a.size := KSForm.size_substBool v true a
      have hBsz : B.size = b.size := KSForm.size_substBool v true b
      by_cases ha : 1 ≤ a.occPos v
      · obtain ⟨d1, hs1, hm1⟩ := ksPlus_lift_pos_true v a ha
        by_cases hb : 1 ≤ b.occPos v
        · obtain ⟨d2, hs2, hm2⟩ := ksPlus_lift_pos_true v b hb
          let dDup : CoSDeriv .ksPlus (.and (.pos v) (.or A B)) (.or (.and (.pos v) A) (.and (.pos v) B)) :=
            ((CoSDeriv.single (.acUpPos v) rfl).inCtx (.andL .hole (.or A B))).trans <|
            (ksStep (.andAssocL (.pos v) (.pos v) (.or A B)) rfl).trans <|
            ((ksSwitchRL (.pos v) A B).inCtx (.andR (.pos v) .hole)).trans <|
            ksSwitchR (.pos v) A (.and (.pos v) B)
          refine ⟨dDup.trans (d1.orCong d2), ?_, ?_⟩
          · have h1 := stepCount_ksSwitchRL_le (.pos v) A B
            have h2 := stepCount_ksSwitchR_le (.pos v) A (.and (.pos v) B)
            have hds : dDup.stepCount ≤ 12 := by
              dsimp only [dDup]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx,
                ksStep, CoSDeriv.single, CoSDeriv.stepCount]; omega
            exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dDup (d1.orCong d2)))
              (by rw [CoSDeriv.stepCount_orCong]; simp only [KSForm.size]; omega)
          · have h1 := maxFormSize_ksSwitchRL_le (.pos v) A B
            have h2 := maxFormSize_ksSwitchR_le (.pos v) A (.and (.pos v) B)
            have hdm : dDup.maxFormSize ≤ A.size + B.size + 8 := by
              dsimp only [dDup]; simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx,
                ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size,
                CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size] at h1 h2 ⊢; omega
            have hc := CoSDeriv.maxFormSize_orCong d1 d2
            exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dDup (d1.orCong d2)))
              (by simp only [KSForm.size]; omega)
        · obtain ⟨d2, hs2, hm2⟩ := ks_substBool_true_to_self v b (by omega)
          let dPre := ksSwitchR (frag := .ksPlus) (.pos v) A B
          refine ⟨dPre.trans (d1.orCong d2), ?_, ?_⟩
          · have hps : dPre.stepCount ≤ 4 := stepCount_ksSwitchR_le (.pos v) A B
            exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dPre (d1.orCong d2)))
              (by rw [CoSDeriv.stepCount_orCong]; simp only [KSForm.size]; omega)
          · have hpm : dPre.maxFormSize ≤ (KSForm.pos v).size + A.size + B.size + 4 :=
              maxFormSize_ksSwitchR_le (.pos v) A B
            have hc := CoSDeriv.maxFormSize_orCong d1 d2
            exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dPre (d1.orCong d2)))
              (by simp only [KSForm.size] at hpm ⊢; omega)
      · obtain ⟨d1, hs1, hm1⟩ := ks_substBool_true_to_self v a (by omega)
        obtain ⟨d2, hs2, hm2⟩ := ksPlus_lift_pos_true v b (by omega)
        let dPre := ksSwitchRL (frag := .ksPlus) (.pos v) A B
        refine ⟨dPre.trans (d1.orCong d2), ?_, ?_⟩
        · have hps : dPre.stepCount ≤ 6 := stepCount_ksSwitchRL_le (.pos v) A B
          exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.stepCount_trans dPre (d1.orCong d2)))
            (by rw [CoSDeriv.stepCount_orCong]; simp only [KSForm.size]; omega)
        · have hpm : dPre.maxFormSize ≤ (KSForm.pos v).size + A.size + B.size + 4 :=
            maxFormSize_ksSwitchRL_le (.pos v) A B
          have hc := CoSDeriv.maxFormSize_orCong d1 d2
          exact Nat.le_trans (Nat.le_of_eq (CoSDeriv.maxFormSize_trans dPre (d1.orCong d2)))
            (by simp only [KSForm.size] at hpm ⊢; omega)
private theorem substPartial_append_true (xs ys : List Nat) :
    ∀ φ : KSForm,
      substPartialForm (fun u => if u ∈ xs ++ ys then some true else none) φ =
        substPartialForm (fun u => if u ∈ xs then some true else none)
          (substPartialForm (fun u => if u ∈ ys then some true else none) φ)
  | .tt | .ff => rfl
  | .pos u => by
      dsimp only [substPartialForm, KSForm.subst]
      by_cases hy : u ∈ ys <;> by_cases hx : u ∈ xs <;> simp [hy, hx, List.mem_append, KSForm.subst]
  | .neg u => by
      dsimp only [substPartialForm, KSForm.subst]
      by_cases hy : u ∈ ys <;> by_cases hx : u ∈ xs <;> simp [hy, hx, List.mem_append, KSForm.subst]
  | .and a b => by
      change KSForm.and _ _ = KSForm.and _ _
      exact congrArg₂ KSForm.and (substPartial_append_true xs ys a) (substPartial_append_true xs ys b)
  | .or a b => by
      change KSForm.or _ _ = KSForm.or _ _
      exact congrArg₂ KSForm.or (substPartial_append_true xs ys a) (substPartial_append_true xs ys b)
private theorem occPos_substPartial_true_of_not_mem (ys : List Nat) (v : Nat) (hv : v ∉ ys) :
    ∀ φ : KSForm, (substPartialForm (fun u => if u ∈ ys then some true else none) φ).occPos v = φ.occPos v
  | .tt | .ff => rfl
  | .pos u => by
      dsimp only [substPartialForm, KSForm.subst]
      by_cases hy : u ∈ ys
      · have hne : u ≠ v := fun h => hv (h ▸ hy); simp [hy, KSForm.occPos, hne]
      · simp [hy, KSForm.occPos]
  | .neg u => by
      dsimp only [substPartialForm, KSForm.subst]
      by_cases hy : u ∈ ys <;> simp [hy, KSForm.occPos]
  | .and a b => by
      have h1 := occPos_substPartial_true_of_not_mem ys v hv a
      have h2 := occPos_substPartial_true_of_not_mem ys v hv b
      simp only [substPartialForm, KSForm.subst, KSForm.occPos] at h1 h2 ⊢; omega
  | .or a b => by
      have h1 := occPos_substPartial_true_of_not_mem ys v hv a
      have h2 := occPos_substPartial_true_of_not_mem ys v hv b
      simp only [substPartialForm, KSForm.subst, KSForm.occPos] at h1 h2 ⊢; omega
private theorem ksPlus_lift_top_tree :
    ∀ (T : VarTree) (φ : KSForm), T.toList.Nodup → (∀ v ∈ T.toList, 1 ≤ φ.occPos v) →
      ∃ d : CoSDeriv .ksPlus (.and (ksTH T T.leaves)
          (substPartialForm (fun u => if u ∈ T.toList then some true else none) φ)) φ,
        d.stepCount ≤ (2 * T.leaves - 1) * (16 * φ.size + 6) ∧
        d.maxFormSize ≤ 2 * T.leaves + 10 * φ.size + 8
  | .leaf v, φ, _, hpos => by
      have hEq : substPartialForm (fun u => if u ∈ (VarTree.leaf v).toList then some true else none) φ =
          φ.substBool v true := by
        clear hpos
        induction φ with
        | tt | ff => rfl
        | pos u => by_cases h : u = v <;> simp [substPartialForm, KSForm.substBool, KSForm.subst, VarTree.toList, h]
        | neg u => by_cases h : u = v <;> simp [substPartialForm, KSForm.substBool, KSForm.subst, VarTree.toList, h]
        | and a b iha ihb => exact congrArg₂ KSForm.and iha ihb
        | or a b iha ihb => exact congrArg₂ KSForm.or iha ihb
      rw [hEq]; obtain ⟨d, hs, hm⟩ := ksPlus_lift_pos_true v φ (hpos v (by simp [VarTree.toList]))
      change ∃ d : CoSDeriv .ksPlus (.and (.pos v) (φ.substBool v true)) φ,
        d.stepCount ≤ (2 * 1 - 1) * (16 * φ.size + 6) ∧ d.maxFormSize ≤ 2 * 1 + 10 * φ.size + 8
      exact ⟨d, by omega, by omega⟩
  | .node l r, φ, hnd, hpos => by
      have ⟨hndL, hndR, hDisj⟩ := List.nodup_append.mp hnd
      let φR := substPartialForm (fun u => if u ∈ r.toList then some true else none) φ
      have hφRsz : φR.size = φ.size := size_substPartialForm _ φ
      have hPosL : ∀ v ∈ l.toList, 1 ≤ φR.occPos v := fun v hv => by
        have hnr : v ∉ r.toList := fun hr => hDisj v hv v hr rfl
        rw [occPos_substPartial_true_of_not_mem r.toList v hnr φ]
        exact hpos v (List.mem_append_left _ hv)
      obtain ⟨dL, hsL, hmL⟩ := ksPlus_lift_top_tree l φR hndL hPosL
      obtain ⟨dR, hsR, hmR⟩ := ksPlus_lift_top_tree r φ hndR (fun v hv => hpos v (List.mem_append_right _ hv))
      have hSubEq : substPartialForm (fun u => if u ∈ (VarTree.node l r).toList then some true else none) φ =
          substPartialForm (fun u => if u ∈ l.toList then some true else none) φR :=
        substPartial_append_true l.toList r.toList φ
      have hTopSz : ∀ X : VarTree, (ksTH X X.leaves).size = 2 * X.leaves - 1 := by
        intro X; induction X with
        | leaf _ => rfl
        | node a b iha ihb =>
            dsimp only [VarTree.leaves]; rw [ksTH_top_node]; simp only [KSForm.size]
            have := a.leaves_pos; have := b.leaves_pos; omega
      rw [hSubEq]; dsimp only [VarTree.leaves]; rw [ksTH_top_node]
      let L := ksTH l l.leaves; let R := ksTH r r.leaves
      let φLR := substPartialForm (fun u => if u ∈ l.toList then some true else none) φR
      let dPre : CoSDeriv .ksPlus (.and (.and L R) φLR) (.and R (.and L φLR)) :=
        ((ksStep (.andComm L R) rfl).inCtx (.andL .hole φLR)).trans (ksStep (.andAssocL R L φLR) rfl)
      refine ⟨dPre.trans ((dL.inCtx (.andR R .hole)).trans dR), ?_, ?_⟩
      · have hlp := l.leaves_pos; have hrp := r.leaves_pos
        rw [hφRsz] at hsL
        have hEqLv : 2 * (l.leaves + r.leaves) - 1 = (2 * l.leaves - 1) + (2 * r.leaves - 1) + 1 := by omega
        rw [hEqLv, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, dPre, ksStep, CoSDeriv.single,
          CoSDeriv.stepCount]; omega
      · have hLsz := hTopSz l; have hRsz := hTopSz r; have hlp := l.leaves_pos; have hrp := r.leaves_pos
        have hLRsz : φLR.size = φ.size := (size_substPartialForm _ φR).trans hφRsz
        have hpm : dPre.maxFormSize ≤ L.size + R.size + φLR.size + 4 := by
          dsimp only [dPre, ksStep, CoSDeriv.single]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
            KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
        simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, KSCtx.size]
        dsimp only [L, R] at hpm ⊢; omega
private theorem ksPlus_telescope (T : VarTree) (φ : KSForm) (Sc Mf : Nat)
    (hStep : ∀ j < T.leaves, ∃ d : CoSDeriv .ksPlus (ksTH0 T j) (.or φ (ksTH T (j + 1))),
      d.stepCount ≤ Sc ∧ d.maxFormSize ≤ Mf) :
    ∀ k ≤ T.leaves, ∃ d : CoSDeriv .ksPlus .tt (.or φ (ksTH0 T k)),
      d.stepCount ≤ k * (Sc + 6 * φ.size + 4) + 2 * φ.size + 2 ∧
      d.maxFormSize ≤ max (φ.size + Mf + 4) (2 * φ.size + thBound T + 4)
  | 0, _ => by
      refine ⟨ks_weak_orL φ .tt,
        Nat.le_trans (stepCount_ks_weak_orL φ .tt) (by omega),
        Nat.le_trans (maxFormSize_ks_weak_orL φ .tt) (by simp [KSForm.size]; omega)⟩
  | k + 1, hk => by
      obtain ⟨dPrev, hsP, hmP⟩ := ksPlus_telescope T φ Sc Mf hStep k (by omega)
      obtain ⟨dS, hsS, hmS⟩ := hStep k (by omega)
      have hEqK : ksTH0 T (k + 1) = ksTH T (k + 1) := rfl
      have hT : (ksTH T (k + 1)).size ≤ thBound T := size_ksTH_le T (k + 1) (by omega) hk
      let dTail : CoSDeriv .ksPlus (.or φ (.or φ (ksTH T (k + 1)))) (.or φ (ksTH T (k + 1))) :=
        (ksStep (.orAssocR φ φ (ksTH T (k + 1))) rfl).trans
          ((ks_general_contr φ).inCtx (.orL .hole (ksTH T (k + 1))))
      rw [hEqK]
      refine ⟨dPrev.trans ((dS.inCtx (.orR φ .hole)).trans dTail), ?_, ?_⟩
      · have hcs := stepCount_ks_general_contr (frag := .ksPlus) φ
        simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, dTail, ksStep, CoSDeriv.single,
          CoSDeriv.stepCount, Nat.add_mul, Nat.one_mul]; omega
      · have hcm := maxFormSize_ks_general_contr (frag := .ksPlus) φ
        have htm : dTail.maxFormSize ≤ 2 * φ.size + (ksTH T (k + 1)).size + 3 := by
          dsimp only [dTail, ksStep, CoSDeriv.single]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, CoSDeriv.maxFormSize,
            KSCtx.fill, KSCtx.size, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]; omega
        simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, KSCtx.size]; omega
private theorem log2_mul32_le (m : Nat) : Nat.log2 (32 * m) ≤ Nat.log2 m + 5 := by
  have h2 : ∀ x : Nat, Nat.log2 (2 * x) ≤ Nat.log2 x + 1 := fun x => by
    rw [Nat.log2_def (2 * x)]; split
    · rw [show 2 * x / 2 = x by omega]
    · exact Nat.zero_le _
  have h1 : Nat.log2 (32 * m) ≤ Nat.log2 (16 * m) + 1 := by rw [show 32 * m = 2 * (16 * m) by omega]; exact h2 _
  have h2' : Nat.log2 (16 * m) ≤ Nat.log2 (8 * m) + 1 := by rw [show 16 * m = 2 * (8 * m) by omega]; exact h2 _
  have h3 : Nat.log2 (8 * m) ≤ Nat.log2 (4 * m) + 1 := by rw [show 8 * m = 2 * (4 * m) by omega]; exact h2 _
  have h4 : Nat.log2 (4 * m) ≤ Nat.log2 (2 * m) + 1 := by rw [show 4 * m = 2 * (2 * m) by omega]; exact h2 _
  have h5 := h2 m; omega

/-- **Jeřábek (2009) Quasipolynomial Cut-Elimination (`jerabek_ksPlus_quasipoly_simulates_sks`):**
every `SKSProof φ` (with atomic cut `ai↑`, co-weakening `aw↑`, and co-contraction `ac↑`) compiles
into a cut-free analytic `KSPlusProof φ` (`KS + ac↑`, zero `ai↑`, zero `aw↑`) of explicit
quasipolynomial symbol size `≤ (π.symbolSize + 2) ^ (24 * Nat.log2 (π.symbolSize + 2) + 220)`. -/
theorem jerabek_ksPlus_quasipoly_simulates_sks {φ : KSForm} (π : SKSProof φ) :
    ∃ π' : KSPlusProof φ,
      π'.symbolSize ≤ (π.symbolSize + 2) ^ (24 * Nat.log2 (π.symbolSize + 2) + 220) := by
  obtain ⟨vs, d, hNd, hOcc, hVsLen, hDSc, hDMf⟩ := sks_to_ks_pruned_normal_form π
  set S := π.symbolSize; set M := S + 2
  have hM2 : 2 ≤ M := by omega
  have hPhiLe : φ.size ≤ S := Nat.le_trans π.end_size_le_maxFormSize π.maxFormSize_le_symbolSize
  have hScLe : π.stepCount ≤ S := by have := π.stepCount_succ_le_symbolSize; omega
  have hKsToPlus : CoSFrag.le .ks .ksPlus := Nat.zero_le 1
  by_cases hEmpty : vs = []
  · subst hEmpty
    let dU : CoSDeriv .ksPlus (.or φ (KSForm.bigOr (List.map cutAtom []))) φ :=
      ksStep (.orUnitElim φ) rfl
    let dOut : KSPlusProof φ := (CoSDeriv.liftFrag hKsToPlus d).trans dU
    refine ⟨dOut, ?_⟩
    have hsc : dOut.stepCount ≤ 40000 * M ^ 2 + 1 := by
      have ht := CoSDeriv.stepCount_trans (CoSDeriv.liftFrag hKsToPlus d) dU
      have hl := CoSDeriv.stepCount_liftFrag hKsToPlus d
      have hs : dU.stepCount = 1 := rfl
      dsimp only [dOut]; rw [ht, hl, hs]; omega
    have hmf : dOut.maxFormSize ≤ 512 * M + 2 := by
      have ht := CoSDeriv.maxFormSize_trans (CoSDeriv.liftFrag hKsToPlus d) dU
      have hl := CoSDeriv.maxFormSize_liftFrag hKsToPlus d
      have hs : dU.maxFormSize ≤ φ.size + 2 := by
        dsimp only [dU]; simp [ksStep, CoSDeriv.single, KSForm.size, KSForm.bigOr]
      dsimp only [dOut]; rw [ht, hl]; omega
    have h1 : dOut.symbolSize ≤ (40002 * M ^ 2) * (514 * M) :=
      Nat.le_trans dOut.symbolSize_le_steps_mul_max
        (Nat.mul_le_mul (by have : 1 ≤ M ^ 2 := Nat.pow_pos (by omega); omega) (by omega))
    have h2 : (40002 * M ^ 2) * (514 * M) = 20561028 * M ^ 3 := by ring
    have h3 : 20561028 ≤ M ^ 25 := by
      have h8 : 2 ^ 8 = 256 := by decide
      have h25 : 2 ^ 25 = 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_succ]
      exact Nat.le_trans (by rw [h25, h8]; omega) (Nat.pow_le_pow_left hM2 25)
    have h4 : 20561028 * M ^ 3 ≤ M ^ 28 := by
      have := Nat.mul_le_mul_right (M ^ 3) h3; rwa [← Nat.pow_add] at this
    calc dOut.symbolSize ≤ (40002 * M ^ 2) * (514 * M) := h1
      _ = 20561028 * M ^ 3 := h2
      _ ≤ M ^ 28 := h4
      _ ≤ M ^ (24 * Nat.log2 M + 220) := Nat.pow_le_pow_right (by omega) (by omega)
  · let T := VarTree.ofList vs hEmpty
    have hTlist : T.toList = vs := VarTree.toList_ofList vs hEmpty
    have hTnd : T.toList.Nodup := hTlist ▸ hNd
    have hTlv : T.leaves = vs.length := by rw [← T.length_toList, hTlist]
    have hTht : T.height ≤ Nat.log2 M + 6 := by
      have h1 : T.height ≤ Nat.log2 (vs.length - 1) + 1 := VarTree.height_ofList_le_sub vs hEmpty
      have h2 : Nat.log2 (vs.length - 1) ≤ Nat.log2 (32 * M) := nat_log2_mono (by omega)
      have h3 := log2_mul32_le M; omega
    have hB : 4 ≤ thBound T := thBound_pos T
    have hBpow : thBound T ≤ M ^ (8 * Nat.log2 M + 56) := by
      have hBase : 4 * (T.leaves + 1) ≤ M ^ 8 := by
        have h2 : 128 ≤ M ^ 7 := Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_left hM2 7)
        have h3 : 128 * M ≤ M ^ 8 := by have := Nat.mul_le_mul_right M h2; rwa [← Nat.pow_succ] at this
        omega
      calc thBound T = (4 * (T.leaves + 1)) ^ (T.height + 1) := rfl
        _ ≤ (M ^ 8) ^ (T.height + 1) := Nat.pow_le_pow_left hBase _
        _ = M ^ (8 * (T.height + 1)) := (Nat.pow_mul M 8 _).symm
        _ ≤ M ^ (8 * Nat.log2 M + 56) := Nat.pow_le_pow_right (by omega) (by omega)
    let ρTop : Nat → Option Bool := fun u => if u ∈ T.toList then some true else none
    obtain ⟨dSub, hsSub, hmSub⟩ := ks_substPartial_deriv ρTop d
    obtain ⟨dCol0, hsCol, hmCol⟩ := ks_collapse_substPartial_cuts ρTop vs
    have hFiltNil : (vs.filter fun v => (ρTop v).isNone) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro v hv; simp [ρTop, hTlist, hv]
    let dCol : CoSDeriv .ks (substPartialForm ρTop (KSForm.bigOr (vs.map cutAtom))) .ff :=
      dCol0.trans (CoSDeriv.castEq (by rw [hFiltNil]; rfl))
    have hsCol' : dCol.stepCount ≤ 4 * vs.length := by
      dsimp only [dCol]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
    have hmCol' : dCol.maxFormSize ≤ 4 * vs.length + 4 := by
      dsimp only [dCol]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      have hEnd := dCol0.end_size_le_maxFormSize; omega
    obtain ⟨dTopLift, hsTL, hmTL⟩ := ksPlus_lift_top_tree T φ hTnd (fun v hv => (hOcc v (hTlist ▸ hv)).1)
    let φTop := substPartialForm ρTop φ
    let dRefl : CoSDeriv .ks φTop φTop := CoSDeriv.refl φTop
    let dCong : CoSDeriv .ks (substPartialForm ρTop (.or φ (KSForm.bigOr (vs.map cutAtom)))) (.or φTop .ff) :=
      dRefl.orCong dCol
    let dU : CoSDeriv .ks (.or φTop .ff) φTop := ksStep (.orUnitElim φTop) rfl
    let dSubPhi0 : CoSDeriv .ks (substPartialForm ρTop .tt) φTop := (dSub.trans dCong).trans dU
    let dCast : CoSDeriv .ksPlus .tt (substPartialForm ρTop .tt) := CoSDeriv.castEq rfl
    let dSubPhi : KSPlusProof φTop := dCast.trans (CoSDeriv.liftFrag hKsToPlus dSubPhi0)
    let dTop : CoSDeriv .ksPlus (ksTH T T.leaves) φ :=
      ((ksStep (.andUnitIntro (ksTH T T.leaves)) rfl).trans
        (dSubPhi.inCtx (.andR (ksTH T T.leaves) .hole))).trans dTopLift
    have hTopSc : dTop.stepCount ≤ 80000 * M ^ 2 + 2000 * M ^ 2 + 200 := by
      have h1 : dSubPhi.stepCount = dSub.stepCount + dCol.stepCount + 1 := by
        have hc := CoSDeriv.stepCount_trans dCast (CoSDeriv.liftFrag hKsToPlus dSubPhi0)
        have hce : dCast.stepCount = 0 := CoSDeriv.stepCount_castEq _
        have hl := CoSDeriv.stepCount_liftFrag hKsToPlus dSubPhi0
        have ht1 := CoSDeriv.stepCount_trans (dSub.trans dCong) dU
        have ht2 := CoSDeriv.stepCount_trans dSub dCong
        have ho : dCong.stepCount = dRefl.stepCount + dCol.stepCount := CoSDeriv.stepCount_orCong dRefl dCol
        have hr : dRefl.stepCount = 0 := rfl; have hs : dU.stepCount = 1 := rfl
        have hEq : dSubPhi.stepCount = dSubPhi0.stepCount := by dsimp only [dSubPhi]; rw [hc, hce, hl]; omega
        rw [hEq]; dsimp only [dSubPhi0]; rw [ht1, ht2, ho, hr, hs]; omega
      have h2 := Nat.mul_le_mul (by omega : 2 * T.leaves - 1 ≤ 64 * M) (by omega : 16 * φ.size + 6 ≤ 16 * M + 6)
      have h3 : (64 * M) * (16 * M + 6) = 1024 * M ^ 2 + 384 * M := by ring
      have hMle : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [dTop]; simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.stepCount]; omega
    have hTopMf : dTop.maxFormSize ≤ 2 * thBound T + 1200 * M + 40 := by
      have hTsz : (ksTH T T.leaves).size ≤ thBound T := size_ksTH_le T T.leaves T.leaves_pos (Nat.le_refl _)
      have hSubM : dSubPhi.maxFormSize ≤ 1000 * M + 20 := by
        have hc := CoSDeriv.maxFormSize_trans dCast (CoSDeriv.liftFrag hKsToPlus dSubPhi0)
        have hce : dCast.maxFormSize = 1 := CoSDeriv.maxFormSize_castEq _
        have hl := CoSDeriv.maxFormSize_liftFrag hKsToPlus dSubPhi0
        have ht1 := CoSDeriv.maxFormSize_trans (dSub.trans dCong) dU
        have ht2 := CoSDeriv.maxFormSize_trans dSub dCong
        have ho : dCong.maxFormSize ≤ dRefl.maxFormSize + dCol.maxFormSize + 1 :=
          CoSDeriv.maxFormSize_orCong dRefl dCol
        have hSzSub : φTop.size = φ.size := size_substPartialForm _ φ
        have hs : dU.maxFormSize ≤ φ.size + 2 := by
          dsimp only [dU]; simp [ksStep, CoSDeriv.single, KSForm.size, hSzSub]
        have hr : dRefl.maxFormSize = φ.size := hSzSub
        have hEq : dSubPhi.maxFormSize = max 1 dSubPhi0.maxFormSize := by dsimp only [dSubPhi]; rw [hc, hce, hl]
        rw [hEq]; dsimp only [dSubPhi0]; rw [ht1, ht2]; omega
      dsimp only [dTop]; simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
        CoSDeriv.single, CoSDeriv.maxFormSize, KSCtx.fill, KSCtx.size, CoSLocalRule.prem,
        CoSLocalRule.concl, KSForm.size]; omega
    -- Per-slice bridge `sliceSubst T j (φ ∨ cuts) ⊢_{KS⁺} φ ∨ ksTH T (j + 1)`
    have hBridge : ∀ j < T.leaves,
        ∃ dBr : CoSDeriv .ksPlus (sliceSubst T j (.or φ (KSForm.bigOr (vs.map cutAtom))))
            (.or φ (ksTH T (j + 1))),
          dBr.stepCount ≤ 36 * M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) + 6 * thBound T + 8 ∧
          dBr.maxFormSize ≤ 700 * M * thBound T + 30 * thBound T + 20 := by
      intro j hj
      obtain ⟨dL, hsL, hmL⟩ := ksPlus_th_subst_lift T j hTnd hj φ
      obtain ⟨dC, hsC, hmC⟩ := ksPlus_collapse_cutAtoms T j hTnd hj vs (fun v hv => hTlist.symm ▸ hv)
      let dPull : CoSDeriv .ksPlus (.or (.or φ (ksTH T (j + 1))) (ksTH T (j + 1))) (.or φ (ksTH T (j + 1))) :=
        (ksStep (.orAssocL φ _ _) rfl).trans ((ks_general_contr _).inCtx (.orR φ .hole))
      have hTsz : (ksTH T (j + 1)).size ≤ thBound T := size_ksTH_le T (j + 1) (by omega) (by omega)
      refine ⟨(dL.orCong dC).trans dPull, ?_, ?_⟩
      · have hc := stepCount_ks_general_contr (frag := .ksPlus) (ksTH T (j + 1))
        have h1 : φ.size * (64 * (thBound T) ^ 2 + 12 * thBound T + 16) ≤
            M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : (vs.length + 1) * (64 * (thBound T) ^ 2 + 24 * thBound T + 12) ≤
            (33 * M) * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) := Nat.mul_le_mul (by omega) (by omega)
        have hEq : M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) +
            33 * M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) =
            34 * M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) := by ring
        have h36 : 34 * M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) ≤
            36 * M * (64 * (thBound T) ^ 2 + 24 * thBound T + 16) := Nat.mul_le_mul_right _ (by omega)
        have ht1 := CoSDeriv.stepCount_trans (dL.orCong dC) dPull
        have ho := CoSDeriv.stepCount_orCong dL dC
        have hps : dPull.stepCount ≤ 6 * (ksTH T (j + 1)).size + 1 := by
          dsimp only [dPull]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
          simp [ksStep, CoSDeriv.single]; omega
        exact Nat.le_trans (Nat.le_of_eq ht1) (by omega)
      · have hc := maxFormSize_ks_general_contr (frag := .ksPlus) (ksTH T (j + 1))
        have ht1 := CoSDeriv.maxFormSize_trans (dL.orCong dC) dPull
        have ho := CoSDeriv.maxFormSize_orCong dL dC
        have hpm : dPull.maxFormSize ≤ φ.size + 2 * (ksTH T (j + 1)).size + 4 := by
          dsimp only [dPull]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx]
          simp [ksStep, CoSDeriv.single, KSCtx.size, KSForm.size]; omega
        have h1 : φ.size * (20 * thBound T + 10) ≤ M * (24 * thBound T) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : (20 * vs.length + 20) * thBound T ≤ (640 * M + 20) * thBound T := Nat.mul_le_mul_right _ (by omega)
        have h3 : M * (24 * thBound T) + (640 * M + 20) * thBound T = 664 * M * thBound T + 20 * thBound T := by ring
        have hMle : M ≤ M * thBound T := Nat.le_mul_of_pos_right _ (by omega)
        have h700 : 664 * M * thBound T + M * thBound T ≤ 700 * M * thBound T := by
          rw [show 664 * M * thBound T + M * thBound T = 665 * (M * thBound T) by ring,
            show 700 * M * thBound T = 700 * (M * thBound T) by ring]
          exact Nat.mul_le_mul_right (M * thBound T) (by omega)
        exact Nat.le_trans (Nat.le_of_eq ht1) (by omega)
    set B := thBound T
    have hBeq : thBound T = B := rfl
    let Sc := (40000 * M ^ 2) * (128 * B ^ 2 + 4 * (512 * M) * B + 16 * B + 16) +
        36 * M * (64 * B ^ 2 + 24 * B + 16) + 6 * B + 12
    let Mf := (512 * M + 36) * B + 700 * M * B + 30 * B + 24
    have hMain : ∃ dMain : CoSDeriv .ksPlus .tt (.or φ (ksTH T T.leaves)),
        dMain.stepCount ≤ 32 * M * (Sc + 6 * M + 4) + 2 * M + 2 ∧
        dMain.maxFormSize ≤ max (M + Mf + 4) (2 * M + B + 4) := by
      by_cases hCut0 : countCutAiDown T d = 0
      · have hj : T.leaves - 1 < T.leaves := by have := T.leaves_pos; omega
        obtain ⟨dRep, hsRep, hmRep⟩ := ks_slice_replay_zero T (T.leaves - 1) hTnd hj d hCut0
        rw [hBeq] at hsRep hmRep
        obtain ⟨dBr, hsBr, hmBr⟩ := hBridge (T.leaves - 1) hj
        have hSub : T.leaves - 1 + 1 = T.leaves := by have := T.leaves_pos; omega
        let d0 : CoSDeriv .ksPlus .tt (.or φ (ksTH T T.leaves)) :=
          (dRep.trans dBr).trans (CoSDeriv.castEq (by rw [hSub]))
        refine ⟨d0, ?_, ?_⟩
        · have ht1 : d0.stepCount = dRep.stepCount + dBr.stepCount := by
            have hA := CoSDeriv.stepCount_trans (dRep.trans dBr) (CoSDeriv.castEq (by rw [hSub]))
            have hB' := CoSDeriv.stepCount_trans dRep dBr
            change ((dRep.trans dBr).trans (CoSDeriv.castEq (by rw [hSub]))).stepCount = _
            rw [hA, CoSDeriv.stepCount_castEq, hB']; omega
          have h1 : d.stepCount * (6 * B + 2) ≤
              (40000 * M ^ 2) * (128 * B ^ 2 + 4 * (512 * M) * B + 16 * B + 16) := Nat.mul_le_mul hDSc (by omega)
          have h2 : Sc ≤ 32 * M * (Sc + 6 * M + 4) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
          omega
        · have ht1 : d0.maxFormSize = max dRep.maxFormSize dBr.maxFormSize := by
            have hA := CoSDeriv.maxFormSize_trans (dRep.trans dBr) (CoSDeriv.castEq (by rw [hSub]))
            have hB' := CoSDeriv.maxFormSize_trans dRep dBr
            have hEnd := (dRep.trans dBr).end_size_le_maxFormSize; rw [hB'] at hEnd
            change ((dRep.trans dBr).trans (CoSDeriv.castEq (by rw [hSub]))).maxFormSize = _
            rw [hA, CoSDeriv.maxFormSize_castEq, hB']; omega
          have h1 : (d.maxFormSize + 4) * B ≤ (512 * M + 36) * B := Nat.mul_le_mul_right _ (by omega)
          omega
      · have hStep : ∀ j < T.leaves, ∃ dS : CoSDeriv .ksPlus (ksTH0 T j) (.or φ (ksTH T (j + 1))),
            dS.stepCount ≤ Sc ∧ dS.maxFormSize ≤ Mf := by
          intro j hj
          obtain ⟨dRep, hsRep, hmRep⟩ := ks_slice_replay_pos T j hTnd hj d (by omega)
          rw [hBeq] at hsRep hmRep
          obtain ⟨dBr, hsBr, hmBr⟩ := hBridge j hj
          let dU : CoSDeriv .ksPlus (ksTH0 T j) (.and (ksTH0 T j) (sliceSubst T j .tt)) :=
            ksStep (.andUnitIntro (ksTH0 T j)) rfl
          refine ⟨(dU.trans dRep).trans dBr, ?_, ?_⟩
          · have ht1 := CoSDeriv.stepCount_trans (dU.trans dRep) dBr
            have ht2 := CoSDeriv.stepCount_trans dU dRep
            have h1 : d.stepCount * (128 * B ^ 2 + 4 * d.maxFormSize * B + 16 * B + 16) ≤
                (40000 * M ^ 2) * (128 * B ^ 2 + 4 * (512 * M) * B + 16 * B + 16) :=
              Nat.mul_le_mul hDSc (by
                have := Nat.mul_le_mul_right B (by omega : 4 * d.maxFormSize ≤ 4 * (512 * M)); omega)
            have hU : dU.stepCount = 1 := rfl
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg (· + dBr.stepCount) ht2))) (by omega)
          · have ht1 := CoSDeriv.maxFormSize_trans (dU.trans dRep) dBr
            have ht2 := CoSDeriv.maxFormSize_trans dU dRep
            have hTsz : (ksTH0 T j).size ≤ B := size_ksTH0_le T j (by omega)
            have h1 : (d.maxFormSize + 36) * B ≤ (512 * M + 36) * B := Nat.mul_le_mul_right _ (by omega)
            have hU : dU.maxFormSize ≤ (ksTH0 T j).size + 2 := by
              dsimp only [dU]; simp [ksStep, CoSDeriv.single, KSForm.size]
            exact Nat.le_trans (Nat.le_of_eq (ht1.trans (congrArg (max · dBr.maxFormSize) ht2))) (by omega)
        obtain ⟨dTel0, hsTel, hmTel⟩ := ksPlus_telescope T φ Sc Mf hStep T.leaves (Nat.le_refl _)
        have hEqT : ksTH0 T T.leaves = ksTH T T.leaves := by
          simp [ksTH0, show T.leaves ≠ 0 by have := T.leaves_pos; omega]
        let dTel : CoSDeriv .ksPlus .tt (.or φ (ksTH T T.leaves)) :=
          dTel0.trans (CoSDeriv.castEq (congrArg (KSForm.or φ) hEqT))
        refine ⟨dTel, ?_, ?_⟩
        · have ht1 : dTel.stepCount = dTel0.stepCount := by
            dsimp only [dTel]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]; omega
          have h1 : T.leaves * (Sc + 6 * φ.size + 4) ≤ 32 * M * (Sc + 6 * M + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        · have ht1 : dTel.maxFormSize = dTel0.maxFormSize := by
            dsimp only [dTel]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
            have hEnd := dTel0.end_size_le_maxFormSize; omega
          omega
    obtain ⟨dMain, hsMain, hmMain⟩ := hMain
    let dFin : KSPlusProof φ := dMain.trans ((dTop.inCtx (.orR φ .hole)).trans (ks_general_contr φ))
    refine ⟨dFin, ?_⟩
    have hB2 : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hM3p : 1 ≤ M ^ 3 := Nat.pow_pos (by omega); have hM4p : 1 ≤ M ^ 4 := Nat.pow_pos (by omega)
    have hB2p : 1 ≤ B ^ 2 := Nat.pow_pos (by omega)
    have hScB : Sc ≤ 90000000 * (M ^ 3 * B ^ 2) := by
      have h1 : 128 * B ^ 2 + 4 * (512 * M) * B + 16 * B + 16 ≤ 2200 * (M * B ^ 2) := by
        have hm1 : 4 * (512 * M) * B ≤ 2048 * (M * B ^ 2) := by
          rw [show 4 * (512 * M) * B = 2048 * (M * B) by ring]
          exact Nat.mul_le_mul_left 2048 (Nat.mul_le_mul_left M hB2)
        have hm2 : 128 * B ^ 2 ≤ 128 * (M * B ^ 2) := by
          have := Nat.mul_le_mul_right (B ^ 2) (by omega : 128 ≤ 128 * M); rwa [Nat.mul_assoc] at this
        have hm3 : 16 * B ≤ 16 * (M * B ^ 2) := by
          have := Nat.mul_le_mul (by omega : 16 ≤ 16 * M) hB2; rwa [Nat.mul_assoc] at this
        have hm4 : 16 ≤ 16 * (M * B ^ 2) := by
          have := Nat.mul_le_mul_left 16 (Nat.mul_pos (by omega : 0 < M) (by omega : 0 < B ^ 2)); omega
        omega
      have h2 : (40000 * M ^ 2) * (128 * B ^ 2 + 4 * (512 * M) * B + 16 * B + 16) ≤
          88000000 * (M ^ 3 * B ^ 2) := by
        have := Nat.mul_le_mul_left (40000 * M ^ 2) h1
        have heq : 40000 * M ^ 2 * (2200 * (M * B ^ 2)) = 88000000 * (M ^ 3 * B ^ 2) := by ring
        omega
      have h3 : 36 * M * (64 * B ^ 2 + 24 * B + 16) + 6 * B + 12 ≤ 5000 * (M ^ 3 * B ^ 2) := by
        have hMB1 : M * B ^ 2 ≤ M ^ 3 * B ^ 2 := Nat.mul_le_mul_right (B ^ 2) (Nat.le_self_pow (by decide) M)
        have hB13 : B ≤ M ^ 3 * B ^ 2 := Nat.le_trans hB2 (Nat.le_mul_of_pos_left _ hM3p)
        have h13 : 1 ≤ M ^ 3 * B ^ 2 := Nat.mul_pos hM3p hB2p
        have h3b : 36 * M * (64 * B ^ 2 + 24 * B + 16) ≤ 3744 * (M ^ 3 * B ^ 2) := by
          have := Nat.mul_le_mul_left (36 * M) (by omega : 64 * B ^ 2 + 24 * B + 16 ≤ 104 * B ^ 2)
          have heq : 36 * M * (104 * B ^ 2) = 3744 * (M * B ^ 2) := by ring
          have := Nat.mul_le_mul_left 3744 hMB1; omega
        omega
      dsimp only [Sc]; omega
    have hFinSc : dFin.stepCount + 1 ≤ 3000000000 * (M ^ 4 * B ^ 2) := by
      have hc := stepCount_ks_general_contr (frag := .ksPlus) φ
      have hEq : dFin.stepCount =
          dMain.stepCount + (dTop.stepCount + (ks_general_contr (frag := .ksPlus) φ).stepCount) := by
        dsimp only [dFin]; rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
      have h14 : 1 ≤ M ^ 4 * B ^ 2 := Nat.mul_pos hM4p hB2p
      have hM1 : M ≤ M ^ 4 * B ^ 2 := Nat.le_trans (Nat.le_self_pow (by decide) M) (Nat.le_mul_of_pos_right _ hB2p)
      have hM2b : M ^ 2 ≤ M ^ 4 * B ^ 2 :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 4)) (Nat.le_mul_of_pos_right _ hB2p)
      have hSc1 : 32 * M * (Sc + 6 * M + 4) ≤ 2900000000 * (M ^ 4 * B ^ 2) := by
        have hM13 : M ≤ M ^ 3 * B ^ 2 :=
          Nat.le_trans (Nat.le_self_pow (by decide) M) (Nat.le_mul_of_pos_right _ hB2p)
        have h13 : 1 ≤ M ^ 3 * B ^ 2 := Nat.mul_pos hM3p hB2p
        have := Nat.mul_le_mul_left (32 * M) (by omega : Sc + 6 * M + 4 ≤ 90000010 * (M ^ 3 * B ^ 2))
        have heq : 32 * M * (90000010 * (M ^ 3 * B ^ 2)) = 2880000320 * (M ^ 4 * B ^ 2) := by ring
        omega
      omega
    have hFinMf : dFin.maxFormSize ≤ 4096 * (M * B) := by
      have hc := maxFormSize_ks_general_contr (frag := .ksPlus) φ
      have hEq : dFin.maxFormSize = max dMain.maxFormSize (max (φ.size + 1 + dTop.maxFormSize)
          (ks_general_contr (frag := .ksPlus) φ).maxFormSize) := by
        dsimp only [dFin]; rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_trans,
          CoSDeriv.maxFormSize_inCtx]; simp [KSCtx.size]
      have hM1 : M ≤ M * B := Nat.le_mul_of_pos_right _ (by omega)
      have hB1 : B ≤ M * B := Nat.le_mul_of_pos_left _ (by omega)
      have h1 : 1 ≤ M * B := Nat.mul_pos (by omega) (by omega)
      have hMfB : Mf ≤ 1300 * (M * B) := by
        have heq : (512 * M + 36) * B + 700 * M * B + 30 * B + 24 = 1212 * (M * B) + 66 * B + 24 := by ring
        dsimp only [Mf]; omega
      omega
    have hProd : dFin.symbolSize ≤ (3000000000 * 4096) * (M ^ 5 * B ^ 3) := by
      have hm := Nat.mul_le_mul hFinSc hFinMf
      have heq : 3000000000 * (M ^ 4 * B ^ 2) * (4096 * (M * B)) =
          (3000000000 * 4096) * (M ^ 5 * B ^ 3) := by ring
      exact Nat.le_trans dFin.symbolSize_le_steps_mul_max (by omega)
    have hC47 : 3000000000 * 4096 ≤ M ^ 47 := by
      have h8 : 2 ^ 8 = 256 := by decide
      have h32 : 3000000000 ≤ 2 ^ 32 := by
        calc 3000000000 ≤ 256 * 256 * 256 * 256 := by omega
          _ = 2 ^ 32 := by rw [← h8, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      have h15 : 4096 ≤ 2 ^ 15 := by
        calc 4096 ≤ 256 * 128 := by omega
          _ = 2 ^ 15 := by rw [← h8, ← show 2 ^ 7 = 128 by decide, ← Nat.pow_add]
      exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul h32 h15) (by rw [← Nat.pow_add])) (Nat.pow_le_pow_left hM2 47)
    have hB3 : B ^ 3 ≤ M ^ (24 * Nat.log2 M + 168) := by
      calc B ^ 3 ≤ (M ^ (8 * Nat.log2 M + 56)) ^ 3 := Nat.pow_le_pow_left hBpow 3
        _ = M ^ ((8 * Nat.log2 M + 56) * 3) := (Nat.pow_mul M _ 3).symm
        _ = M ^ (24 * Nat.log2 M + 168) := by congr 1; ring
    calc dFin.symbolSize ≤ (3000000000 * 4096) * (M ^ 5 * B ^ 3) := hProd
      _ ≤ M ^ 47 * (M ^ 5 * M ^ (24 * Nat.log2 M + 168)) :=
          Nat.mul_le_mul hC47 (Nat.mul_le_mul_left (M ^ 5) hB3)
      _ = M ^ (47 + (5 + (24 * Nat.log2 M + 168))) := by rw [← Nat.pow_add, ← Nat.pow_add]
      _ ≤ M ^ (24 * Nat.log2 M + 220) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ## Section 4: Frege / `LK` Quasipolynomial Corollaries & Concrete `PHP_n` `KS⁺` Proof -/
private theorem log2_pow_le {M k : Nat} (hM : 2 ≤ M) :
    Nat.log2 (M ^ k) ≤ k * (Nat.log2 M + 1) := by
  by_cases hk0 : k = 0
  · subst hk0; rw [Nat.pow_zero, Nat.zero_mul]; decide
  · have hpow : M ^ k < 2 ^ (k * (Nat.log2 M + 1)) := by
      have := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := M)) hk0; rwa [← Nat.pow_mul, Nat.mul_comm] at this
    exact Nat.le_of_lt ((Nat.log2_lt (by positivity)).mpr hpow)
private theorem qp_poly_compose {S M k : Nat} (hM : 2 ≤ M) (hS : S + 2 ≤ M ^ k) :
    (S + 2) ^ (24 * Nat.log2 (S + 2) + 220) ≤
      M ^ (24 * k * k * Nat.log2 M + 220 * k + 24 * k * k) := by
  have hlog := Nat.le_trans (nat_log2_mono hS) (log2_pow_le hM)
  calc (S + 2) ^ (24 * Nat.log2 (S + 2) + 220)
      ≤ (M ^ k) ^ (24 * Nat.log2 (S + 2) + 220) := Nat.pow_le_pow_left hS _
    _ = M ^ (k * (24 * Nat.log2 (S + 2) + 220)) := (Nat.pow_mul M k _).symm
    _ ≤ M ^ (24 * k * k * Nat.log2 M + 220 * k + 24 * k * k) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have := Nat.mul_le_mul_left (24 * k) hlog
        have : k * (24 * Nat.log2 (S + 2) + 220) = 24 * k * Nat.log2 (S + 2) + 220 * k := by ring
        have : 24 * k * (k * (Nat.log2 M + 1)) = 24 * k * k * Nat.log2 M + 24 * k * k := by ring
        omega

/-- **Jeřábek (2009) Corollary (`jerabek_ksPlus_quasipoly_simulates_dagFrege`, `DAGFrege ≤_{qp} KS⁺`):**
every Hilbert `DAGFregeProof φ` compiles into a cut-free analytic `KSPlusProof (bFormToKS true φ)`
of quasipolynomial symbol size. -/
theorem jerabek_ksPlus_quasipoly_simulates_dagFrege {φ : BForm} (π : DAGFregeProof φ) :
    ∃ π' : KSPlusProof (bFormToKS true φ),
      π'.symbolSize ≤ (π.dagSize + 2) ^ (6144 * Nat.log2 (π.dagSize + 2) + 9664) := by
  obtain ⟨dS, hdS⟩ := sks_p_simulates_dagFrege π
  obtain ⟨dK, hdK⟩ := jerabek_ksPlus_quasipoly_simulates_sks dS
  refine ⟨dK, ?_⟩
  set M := π.dagSize + 2; have hM2 : 2 ≤ M := by omega
  have hS : dS.symbolSize + 2 ≤ M ^ 16 := by
    have h1 : (π.dagSize + 1) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : 2 ^ 12 + 2 ≤ M ^ 13 := Nat.le_trans
      (by rw [Nat.pow_succ]; have : 2 ≤ 2 ^ 12 := Nat.le_self_pow (by omega) 2; omega)
      (Nat.pow_le_pow_left hM2 13)
    have h3 : (2 ^ 12 + 2) * M ^ 3 ≤ M ^ 16 := by
      have := Nat.mul_le_mul_right (M ^ 3) h2; rwa [← Nat.pow_add] at this
    have hp : 1 ≤ M ^ 3 := Nat.pow_pos (by omega)
    have h4 : 2 ^ 12 * (π.dagSize + 1) ^ 3 + 2 ≤ (2 ^ 12 + 2) * M ^ 3 := by
      have := Nat.mul_le_mul_left (2 ^ 12) h1; rw [Nat.add_mul]; omega
    omega
  exact Nat.le_trans hdK (Nat.le_trans (qp_poly_compose (k := 16) hM2 hS)
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Jeřábek (2009) Corollary (`jerabek_ksPlus_quasipoly_simulates_lk`, `LK ≤_{qp} KS⁺`):**
every Gentzen sequent calculus `LKProof S` (with unrestricted cuts) compiles into a cut-free
analytic `KSPlusProof (classicalSeqToKS S)` of quasipolynomial symbol size. -/
theorem jerabek_ksPlus_quasipoly_simulates_lk {S : ClassicalSequent} (π : LKProof S) :
    ∃ π' : KSPlusProof (classicalSeqToKS S),
      π'.symbolSize ≤ (π.symbolSize + 2) ^ (8664 * Nat.log2 (π.symbolSize + 2) + 12844) := by
  obtain ⟨dS, hdS⟩ := sks_p_simulates_lk π
  obtain ⟨dK, hdK⟩ := jerabek_ksPlus_quasipoly_simulates_sks dS
  refine ⟨dK, ?_⟩
  set M := π.symbolSize + 2; have hM2 : 2 ≤ M := by omega
  have hS : dS.symbolSize + 2 ≤ M ^ 19 := by
    have h1 : (π.symbolSize + 1) ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : 2 ^ 14 + 2 ≤ M ^ 15 := Nat.le_trans
      (by rw [Nat.pow_succ]; have : 2 ≤ 2 ^ 14 := Nat.le_self_pow (by omega) 2; omega)
      (Nat.pow_le_pow_left hM2 15)
    have h3 : (2 ^ 14 + 2) * M ^ 4 ≤ M ^ 19 := by
      have := Nat.mul_le_mul_right (M ^ 4) h2; rwa [← Nat.pow_add] at this
    have hp : 1 ≤ M ^ 4 := Nat.pow_pos (by omega)
    have h4 : 2 ^ 14 * (π.symbolSize + 1) ^ 4 + 2 ≤ (2 ^ 14 + 2) * M ^ 4 := by
      have := Nat.mul_le_mul_left (2 ^ 14) h1; rw [Nat.add_mul]; omega
    omega
  exact Nat.le_trans hdK (Nat.le_trans (qp_poly_compose (k := 19) hM2 hS)
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Concrete `PHP_n` Quasipolynomial Cut-Free `KS⁺` Proof (`php_ksPlus_quasipoly_proof`):**
combining Buss's polynomial `LK` proof of `PHP_n` (`php_buss_lk_poly_proof`) with
`jerabek_ksPlus_quasipoly_simulates_lk` yields explicit quasipolynomial cut-free analytic `KS⁺`
proofs of the pigeonhole principle `classicalSeqToKS (phpMonotoneSequent n).toClassical`. -/
theorem php_ksPlus_quasipoly_proof :
    ∃ C : Nat, ∀ n : Nat,
      ∃ π : KSPlusProof (classicalSeqToKS (phpMonotoneSequent n).toClassical),
        π.symbolSize ≤ (n + 2) ^ (C * Nat.log2 (n + 2) + C) := by
  obtain ⟨C₀, K₀, hBuss⟩ := php_buss_lk_poly_proof
  let d := C₀ + K₀ + 4
  refine ⟨8664 * d ^ 2 + 12844 * d + 8664 * d ^ 2, fun n => ?_⟩
  obtain ⟨πLK, hLK⟩ := hBuss n
  obtain ⟨πKS, hKS⟩ := jerabek_ksPlus_quasipoly_simulates_lk πLK
  refine ⟨πKS, ?_⟩
  set M := n + 2; have hM2 : 2 ≤ M := by omega
  have hLK' : πLK.symbolSize + 2 ≤ M ^ d := by
    have h2 : C₀ + 2 ≤ M ^ (C₀ + 4) := Nat.le_trans
      (by have := Nat.lt_two_pow_self (n := C₀ + 4); omega) (Nat.pow_le_pow_left hM2 (C₀ + 4))
    have h3 : (C₀ + 2) * M ^ K₀ ≤ M ^ d := by
      have := Nat.mul_le_mul_right (M ^ K₀) h2
      rwa [← Nat.pow_add, show C₀ + 4 + K₀ = d by dsimp only [d]; omega] at this
    have hp : 1 ≤ M ^ K₀ := Nat.pow_pos (by omega)
    have h4 : C₀ * M ^ K₀ + 2 ≤ (C₀ + 2) * M ^ K₀ := by rw [Nat.add_mul]; omega
    omega
  have hlog := Nat.le_trans (nat_log2_mono hLK') (log2_pow_le hM2)
  calc πKS.symbolSize ≤ (πLK.symbolSize + 2) ^ (8664 * Nat.log2 (πLK.symbolSize + 2) + 12844) := hKS
    _ ≤ (M ^ d) ^ (8664 * Nat.log2 (πLK.symbolSize + 2) + 12844) := Nat.pow_le_pow_left hLK' _
    _ = M ^ (d * (8664 * Nat.log2 (πLK.symbolSize + 2) + 12844)) := (Nat.pow_mul M d _).symm
    _ ≤ M ^ ((8664 * d ^ 2 + 12844 * d + 8664 * d ^ 2) * Nat.log2 M +
          (8664 * d ^ 2 + 12844 * d + 8664 * d ^ 2)) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hmul := Nat.mul_le_mul_left (8664 * d) hlog
        have : d * (8664 * Nat.log2 (πLK.symbolSize + 2) + 12844) =
            8664 * d * Nat.log2 (πLK.symbolSize + 2) + 12844 * d := by ring
        have : 8664 * d * (d * (Nat.log2 M + 1)) = 8664 * d ^ 2 * Nat.log2 M + 8664 * d ^ 2 := by ring
        have := Nat.mul_le_mul_right (Nat.log2 M) (by omega : 8664 * d ^ 2 ≤ 8664 * d ^ 2 + 12844 * d + 8664 * d ^ 2)
        omega

end PNP.JerabekCutFreeKS
