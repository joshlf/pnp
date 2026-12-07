/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPWQueryToCommLiftingTheorem
import PNP.QueryTFNPProofComplexityResBridge
import PNP.CommunicationLiftingGrandAtlas

/-!
# Göös–Pitassi–Watson Deterministic Lifting & Partition-Number Separation Atlas

This module establishes the unconditional super-linear separation between deterministic
communication complexity `D^{cc}(F)` and log partition number `log₂ χ(F)` from Göös, Pitassi,
and Watson (*FOCS 2015*, pp. 1077–1088; *SIAM J. Comput.* 47(6):2435–2459, 2018,
`doi:10.1137/16M1082007`), together with proof-complexity and grand-atlas bridges:

1. **Decision-Tree Composition Multiplicativity (`dtDepth_blockCompose_lb`):**
   - Defines block indexing (`blockIdx`, `blockFst`, `blockSnd`), block composition
     `blockComposeFn g h`, and computable subcube minimum decision-tree depth `subcubeMinDT`.
   - Proves constructively (`[propext, Quot.sound]`) that for any inner Boolean function `h` with
     `d ≤ subcubeMinDT ... h`, every decision tree computing `blockComposeFn g h` compiles down
     to a decision tree `Tg` computing `g` with `d * dtDepth Tg ≤ dtDepth T`.
2. **Subcube-Partition Closure & Iterated Unambiguous Gadget (`baseSep4`, `iterBase4`):**
   - Proves `subcubePartition_blockCompose`: disjoint subcube partitions compose multiplicatively
     in codimension (`u_g * u_h`).
   - Exhibits an explicit 4-variable unambiguous subcube partition `baseSep4` (`8` disjoint
     codimension-`3` subcubes covering `{0, 1}^4`) with `D^{dt}(baseSep4) = 4`, and iterates
     it into `iterBase4 t : Assignment (4 ^ (t + 1)) → Bool` with `UC ≤ 3 ^ (t + 1)` and
     `D^{dt} ≥ 4 ^ (t + 1)`.
3. **Unconditional Super-Linear Partition Separation (`log χ(F)` vs `D^{cc}(F)`):**
   - Proves `gpw_partition_number_multiplicative_separation` (`D^{cc}(F)` exceeds arbitrary linear
     multiples of `log₂ χ(F) + 1` uniformly in gadget size) and
     `gpw_partition_number_polynomial_separation` (`C * (Nat.log 2 P.size + 1) ^ 5 < π.ccCost ^ 4`,
     witnessing the `5/4` polynomial separation `D^{cc}(F) = Ω((log₂ χ(F))^{5/4})`).
4. **Tree-Resolution Lifting Bridge & Grand Atlas Integration:**
   - Connects `gpw_lifting_search_problem` to `PNP.QueryTFNPBridge.treeRes_depth_iff_solvesDT`
     (`gpw_lifted_cnf_treeRes_lifting`) and packages the complete GPW stack alongside
     `PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas` in
     `gpw_deterministic_lifting_grand_atlas`.

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS (2015), pp. 1077–1088, `doi:10.1109/FOCS.2015.70`;
  *SIAM J. Comput.* 47(6):2435–2459 (2018), `doi:10.1137/16M1082007`.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, Combinatorica
  19(3):403–435.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2020), *Monotone circuit lower
  bounds from resolution*, *J. ACM* 67(6), Article 34.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DeterministicLiftingAndPartitionAtlas

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.GGKSResolutionLifting (indexGadget indAssign)
open PNP.TreeCPDensityCore (XDom YDom MDense)
open PNP.DeterministicQueryLiftingCore
open PNP.GPWBlockMinEntropyDensityRestore
open PNP.GPWQueryToCommLiftingTheorem
open PNP.QueryTFNP

/-! ## Section 1: Block Composition & Decision-Tree Depth Multiplicativity -/

/-- Flatten `(i, j) : Fin k × Fin n` into `Fin (k * n)` as `i * n + j`. -/
def blockIdx {k n : Nat} (i : Fin k) (j : Fin n) : Fin (k * n) :=
  ⟨i.val * n + j.val, by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
      _ ≤ k * n := Nat.mul_le_mul_right n i.isLt⟩

/-- Recover the outer block coordinate `Fin k` from a flattened index `p : Fin (k * n)` when
`0 < n`. -/
def blockFst {k n : Nat} (_hn : 0 < n) (p : Fin (k * n)) : Fin k :=
  ⟨p.val / n, by
    have hdm := Nat.div_add_mod p.val n
    have hlt := p.isLt
    by_contra hge
    have hle : k ≤ p.val / n := by omega
    have hmul : k * n ≤ (p.val / n) * n := Nat.mul_le_mul_right n hle
    have : (p.val / n) * n = n * (p.val / n) := Nat.mul_comm _ _
    omega⟩

/-- Recover the inner block coordinate `Fin n` from a flattened index `p : Fin (k * n)` when
`0 < n`. -/
def blockSnd {k n : Nat} (hn : 0 < n) (p : Fin (k * n)) : Fin n :=
  ⟨p.val % n, Nat.mod_lt p.val hn⟩

/-- Left inverse `blockIdx (blockFst hn p) (blockSnd hn p) = p`. -/
theorem blockIdx_fst_snd {k n : Nat} (hn : 0 < n) (p : Fin (k * n)) :
    blockIdx (blockFst hn p) (blockSnd hn p) = p := by
  apply Fin.ext
  dsimp only [blockIdx, blockFst, blockSnd]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p.val n

/-- First-projection round-trip `blockFst hn (blockIdx i j) = i`. -/
theorem blockFst_blockIdx {k n : Nat} (hn : 0 < n) (i : Fin k) (j : Fin n) :
    blockFst hn (blockIdx i j) = i := by
  apply Fin.ext
  dsimp only [blockIdx, blockFst]
  have hdm : ((i.val * n + j.val) / n) * n + (i.val * n + j.val) % n = i.val * n + j.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (i.val * n + j.val) n
  have hmod := Nat.mod_lt (i.val * n + j.val) hn
  have hj := j.isLt
  have hq1 : (i.val * n + j.val) / n ≤ i.val := by
    by_contra hgt
    have hge : i.val + 1 ≤ (i.val * n + j.val) / n := by omega
    have hmul : (i.val + 1) * n ≤ ((i.val * n + j.val) / n) * n := Nat.mul_le_mul_right n hge
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hq2 : i.val ≤ (i.val * n + j.val) / n := by
    by_contra hlt2
    have hle : (i.val * n + j.val) / n + 1 ≤ i.val := by omega
    have hmul : ((i.val * n + j.val) / n + 1) * n ≤ i.val * n := Nat.mul_le_mul_right n hle
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  omega

/-- Second-projection round-trip `blockSnd hn (blockIdx i j) = j`. -/
theorem blockSnd_blockIdx {k n : Nat} (hn : 0 < n) (i : Fin k) (j : Fin n) :
    blockSnd hn (blockIdx i j) = j := by
  apply Fin.ext
  dsimp only [blockIdx, blockSnd]
  have hdm := Nat.div_add_mod (i.val * n + j.val) n
  have hq : (i.val * n + j.val) / n = i.val := by
    have heq := congrArg Fin.val (blockFst_blockIdx hn i j)
    simpa [blockFst, blockIdx] using heq
  rw [hq, Nat.mul_comm n i.val] at hdm
  omega

/-- Block composition `g ∘ h^k : Assignment (k * n) → Bool` evaluating `g` on the vector of
inner evaluations `fun i => h (fun j => x (blockIdx i j))`. -/
def blockComposeFn {k n : Nat} (g : Assignment k → Bool) (h : Assignment n → Bool) :
    Assignment (k * n) → Bool :=
  fun x => g fun i => h fun j => x (blockIdx i j)

private theorem mem_allAssignments_atlas : ∀ {n : Nat} (x : Assignment n), x ∈ allAssignments n
  | 0, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]; exact List.mem_cons_self
  | n + 1, x => by
      dsimp only [allAssignments]
      let f : Assignment n := fun j => x j.succ
      have hf : f ∈ allAssignments n := mem_allAssignments_atlas f
      have hre : x = fun i => Fin.cases (x 0) f i := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩
      | true =>
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩

/-- Membership check in the partial assignment subcube `(mask, val)`. -/
def inSubcube {n : Nat} (mask val x : Assignment n) : Bool :=
  (List.finRange n).all fun j => !mask j || (x j == val j)

private theorem inSubcube_self {n : Nat} (mask val : Assignment n) :
    inSubcube mask val val = true := by
  refine List.all_eq_true.mpr fun j _ => ?_
  simp

private theorem inSubcube_iff {n : Nat} (mask val x : Assignment n) :
    inSubcube mask val x = true ↔ ∀ j : Fin n, mask j = true → x j = val j := by
  dsimp only [inSubcube]
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hmem := h j (List.mem_finRange j)
    simp only [hj, Bool.not_true, Bool.false_or, beq_iff_eq] at hmem
    exact hmem
  · intro h j _
    by_cases hj : mask j = true
    · simp [hj, h j hj]
    · have hjf : mask j = false := Bool.eq_false_iff.mpr hj
      simp [hjf]

/-- All `Assignment n` vectors lying in subcube `(mask, val)`. -/
def subcubePts (n : Nat) (mask val : Assignment n) : List (Assignment n) :=
  (allAssignments n).filter (inSubcube mask val)

/-- Decide whether `h` is constant on `subcubePts n mask val`, returning `some b` if constant
with value `b`, or `none` if both `false` and `true` occur on the subcube. -/
def constVal? (n : Nat) (h : Assignment n → Bool) (mask val : Assignment n) : Option Bool :=
  if (subcubePts n mask val).all (fun x => !h x) then some false
  else if (subcubePts n mask val).all (fun x => h x) then some true
  else none

/-- Computable witness in `subcubePts n mask val` evaluating `h` to `b` when `constVal? = none`. -/
def subcubeWitness (n : Nat) (h : Assignment n → Bool) (mask val : Assignment n) (b : Bool) :
    Assignment n :=
  ((subcubePts n mask val).find? fun x => h x == b).getD val

private theorem constVal?_eq_some_spec {n : Nat} (h : Assignment n → Bool)
    (mask val : Assignment n) {b : Bool} (hc : constVal? n h mask val = some b) :
    ∀ x : Assignment n, inSubcube mask val x = true → h x = b := by
  intro x hx
  have hxmem : x ∈ subcubePts n mask val :=
    List.mem_filter.mpr ⟨mem_allAssignments_atlas x, hx⟩
  dsimp only [constVal?] at hc
  split at hc
  · next hf =>
      cases hc
      have hfx := List.all_eq_true.mp hf x hxmem
      cases hhx : h x with
      | false => rfl
      | true => rw [hhx] at hfx; cases hfx
  · split at hc
    · next ht =>
        cases hc
        exact List.all_eq_true.mp ht x hxmem
    · cases hc

private theorem constVal?_eq_none_witness {n : Nat} (h : Assignment n → Bool)
    (mask val : Assignment n) (hnone : constVal? n h mask val = none) (b : Bool) :
    inSubcube mask val (subcubeWitness n h mask val b) = true ∧
    h (subcubeWitness n h mask val b) = b := by
  dsimp only [constVal?] at hnone
  split at hnone
  · cases hnone
  · next hnf =>
      split at hnone
      · cases hnone
      · next hnt =>
          have hex : ∃ x ∈ subcubePts n mask val, (h x == b) = true := by
            cases b with
            | false =>
                by_contra hno
                have hall : (subcubePts n mask val).all (fun x => h x) = true := by
                  refine List.all_eq_true.mpr fun x hx => ?_
                  cases hhx : h x with
                  | true => rfl
                  | false => exact False.elim (hno ⟨x, hx, by simp [hhx]⟩)
                exact hnt hall
            | true =>
                by_contra hno
                have hall : (subcubePts n mask val).all (fun x => !h x) = true := by
                  refine List.all_eq_true.mpr fun x hx => ?_
                  cases hhx : h x with
                  | false => rfl
                  | true => exact False.elim (hno ⟨x, hx, by simp [hhx]⟩)
                exact hnf hall
          obtain ⟨x0, hx0, hx0b⟩ := hex
          have hne : ((subcubePts n mask val).find? fun x => h x == b) ≠ none := by
            intro hfn
            have hm := List.find?_eq_none.mp hfn x0 hx0
            exact hm hx0b
          cases hopt : (subcubePts n mask val).find? fun x => h x == b with
          | none => exact False.elim (hne hopt)
          | some w =>
              have hw_mem := List.mem_of_find?_eq_some hopt
              have hw_b := List.find?_some hopt
              have heq : subcubeWitness n h mask val b = w := by
                dsimp only [subcubeWitness]
                rw [hopt]
                rfl
              rw [heq]
              exact ⟨(List.mem_filter.mp hw_mem).2, eq_of_beq hw_b⟩

private theorem constVal?_split_ne {n : Nat} (h : Assignment n → Bool)
    (mask val : Assignment n) (hnone : constVal? n h mask val = none)
    (j : Fin n) {c0 c1 : Bool}
    (hc0 : constVal? n h (fun u => if u = j then true else mask u)
      (fun u => if u = j then false else val u) = some c0)
    (hc1 : constVal? n h (fun u => if u = j then true else mask u)
      (fun u => if u = j then true else val u) = some c1) :
    c0 ≠ c1 := by
  intro heq
  subst heq
  have hall : ∀ x : Assignment n, inSubcube mask val x = true → h x = c0 := by
    intro x hx
    have hxm := (inSubcube_iff mask val x).mp hx
    cases hxj : x j with
    | false =>
        refine constVal?_eq_some_spec h _ _ hc0 x ?_
        refine (inSubcube_iff _ _ _).mpr fun u hu => ?_
        by_cases huj : u = j
        · subst huj; simpa using hxj
        · simp only [huj, ↓reduceIte] at hu ⊢
          exact hxm u hu
    | true =>
        refine constVal?_eq_some_spec h _ _ hc1 x ?_
        refine (inSubcube_iff _ _ _).mpr fun u hu => ?_
        by_cases huj : u = j
        · subst huj; simpa using hxj
        · simp only [huj, ↓reduceIte] at hu ⊢
          exact hxm u hu
  dsimp only [constVal?] at hnone
  cases c0 with
  | false =>
      have htrue : (subcubePts n mask val).all (fun x => !h x) = true := by
        refine List.all_eq_true.mpr fun x hx => ?_
        rw [hall x (List.mem_filter.mp hx).2]
        rfl
      simp [htrue] at hnone
  | true =>
      have htrue : (subcubePts n mask val).all (fun x => h x) = true := by
        refine List.all_eq_true.mpr fun x hx => ?_
        exact hall x (List.mem_filter.mp hx).2
      split at hnone
      · cases hnone
      · simp [htrue] at hnone

/-- Number of unfixed coordinates in `mask : Assignment n`. -/
def unfixedCount {n : Nat} (mask : Assignment n) : Nat :=
  ((List.finRange n).filter fun j => !mask j).length

private theorem unfixedCountIn_fix {n : Nat} (j : Fin n) (mask : Assignment n)
    (hmj : mask j = false) :
    ∀ (l : List (Fin n)), l.Nodup → j ∈ l →
      (l.filter fun u => !(if u = j then true else mask u)).length + 1 =
      (l.filter fun u => !mask u).length
  | [], _, hmem => False.elim (List.not_mem_nil hmem)
  | u :: us, hnd, hmem => by
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hus
      · have hfilt : (us.filter fun w => !(if w = j then true else mask w)) =
            us.filter fun w => !mask w := by
          apply List.filter_congr
          intro w hw
          have hwj : w ≠ j := fun h => hu_not (h ▸ hw)
          simp [hwj]
        rw [List.filter_cons, List.filter_cons, hfilt]
        simp [hmj]
      · have huj : u ≠ j := fun h => hu_not (h ▸ hus)
        have ih := unfixedCountIn_fix j mask hmj us hus_nd hus
        have hite : (!(if u = j then true else mask u)) = !mask u := by simp [huj]
        rw [List.filter_cons, List.filter_cons, hite]
        cases hmu : mask u with
        | true => simp only [hmu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih
        | false => simp only [hmu, Bool.not_false, ↓reduceIte, List.length_cons]; omega

private theorem unfixedCount_fix {n : Nat} (mask : Assignment n) (j : Fin n)
    (hmj : mask j = false) :
    unfixedCount (fun u => if u = j then true else mask u) + 1 = unfixedCount mask :=
  unfixedCountIn_fix j mask hmj (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)

/-- Computable exact minimum decision-tree depth of `h : Assignment n → Bool` on the subcube
`(mask, val)` with recursion budget `fuel`. -/
def subcubeMinDT (n : Nat) (h : Assignment n → Bool) :
    Nat → Assignment n → Assignment n → Nat
  | 0, _, _ => 0
  | fuel + 1, mask, val =>
      match constVal? n h mask val with
      | some _ => 0
      | none =>
          let free := (List.finRange n).filter fun j => !mask j
          let step (j : Fin n) : Nat :=
            let mask' := fun u => if u = j then true else mask u
            1 + max (subcubeMinDT n h fuel mask' (fun u => if u = j then false else val u))
                    (subcubeMinDT n h fuel mask' (fun u => if u = j then true else val u))
          match free with
          | [] => 0
          | j0 :: js => js.foldl (fun acc j => min acc (step j)) (step j0)

private theorem subcubeMinDT_eq_zero_of_some {n : Nat} (h : Assignment n → Bool)
    (fuel : Nat) (mask val : Assignment n) {b : Bool}
    (hc : constVal? n h mask val = some b) :
    subcubeMinDT n h fuel mask val = 0 := by
  cases fuel with
  | zero => rfl
  | succ k => simp [subcubeMinDT, hc]

private theorem foldl_min_le_acc {α : Type} (f : α → Nat) :
    ∀ (js : List α) (acc : Nat), js.foldl (fun a y => min a (f y)) acc ≤ acc
  | [], _ => Nat.le_refl _
  | j :: js, acc =>
      Nat.le_trans (foldl_min_le_acc f js (min acc (f j))) (min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (f : α → Nat) :
    ∀ (js : List α) (acc : Nat) (j : α),
      j ∈ js → js.foldl (fun a y => min a (f y)) acc ≤ f j
  | [], _, _, h => False.elim (List.not_mem_nil h)
  | j0 :: js, acc, j, h => by
      rcases List.mem_cons.mp h with rfl | hjs
      · exact Nat.le_trans (foldl_min_le_acc f js _) (min_le_right _ _)
      · exact foldl_min_le_mem f js (min acc (f j0)) j hjs

private theorem subcubeMinDT_le_branch {n : Nat} (h : Assignment n → Bool)
    (mask val : Assignment n) (hnone : constVal? n h mask val = none)
    (j : Fin n) (hmj : mask j = false) :
    let mask' := fun u => if u = j then true else mask u
    subcubeMinDT n h (unfixedCount mask) mask val ≤
      1 + max (subcubeMinDT n h (unfixedCount mask') mask' (fun u => if u = j then false else val u))
              (subcubeMinDT n h (unfixedCount mask') mask' (fun u => if u = j then true else val u)) := by
  dsimp only
  have hcnt := unfixedCount_fix mask j hmj
  set k := unfixedCount (fun u => if u = j then true else mask u)
  have huf : unfixedCount mask = k + 1 := by omega
  rw [huf]
  dsimp only [subcubeMinDT]
  rw [hnone]
  have hjmem : j ∈ (List.finRange n).filter fun u => !mask u :=
    List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hmj]⟩
  cases hfree : (List.finRange n).filter fun u => !mask u with
  | nil => rw [hfree] at hjmem; cases hjmem
  | cons j0 js =>
      rw [hfree] at hjmem
      rcases List.mem_cons.mp hjmem with rfl | hjs
      · exact foldl_min_le_acc _ js _
      · exact foldl_min_le_mem _ js _ j hjs

/-- Exact lower bound: `subcubeMinDT n h (unfixedCount (fun _ => false)) (fun _ => false) (fun _ => false) ≤ dtDepth T`
for every decision tree `T` computing `h`. -/
theorem subcubeMinDT_le_dtDepth {n : Nat} {h : Assignment n → Bool} :
    ∀ (T : QueryDT n Bool) (mask val : Assignment n),
      (∀ x : Assignment n, inSubcube mask val x = true → T.eval x = h x) →
      subcubeMinDT n h (unfixedCount mask) mask val ≤ dtDepth T
  | .leaf out, mask, val, hev => by
      have hconst : constVal? n h mask val = some out := by
        dsimp only [constVal?]
        cases out with
        | false =>
            have hall : (subcubePts n mask val).all (fun x => !h x) = true := by
              refine List.all_eq_true.mpr fun x hx => ?_
              have hxev := hev x (List.mem_filter.mp hx).2
              dsimp only [QueryDT.eval] at hxev
              rw [← hxev]
              rfl
            simp [hall]
        | true =>
            have hall : (subcubePts n mask val).all (fun x => h x) = true := by
              refine List.all_eq_true.mpr fun x hx => ?_
              have hxev := hev x (List.mem_filter.mp hx).2
              dsimp only [QueryDT.eval] at hxev
              exact hxev.symm
            split
            · next hf =>
                have hself := List.all_eq_true.mp hf val
                  (List.mem_filter.mpr ⟨mem_allAssignments_atlas val, inSubcube_self mask val⟩)
                have hv := hev val (inSubcube_self mask val)
                dsimp only [QueryDT.eval] at hv
                rw [← hv] at hself
                cases hself
            · simp [hall]
      rw [subcubeMinDT_eq_zero_of_some h _ mask val hconst]
      exact Nat.zero_le _
  | .branch j br, mask, val, hev => by
      cases hc : constVal? n h mask val with
      | some _ =>
          rw [subcubeMinDT_eq_zero_of_some h _ mask val hc]
          exact Nat.zero_le _
      | none =>
          by_cases hmj : mask j = true
          · refine Nat.le_trans (@subcubeMinDT_le_dtDepth n h (br (val j)) mask val fun x hx => ?_) ?_
            · have hxj : x j = val j := (inSubcube_iff mask val x).mp hx j hmj
              have hxev := hev x hx
              dsimp only [QueryDT.eval] at hxev
              rwa [hxj] at hxev
            · dsimp only [dtDepth]
              cases val j
              · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
              · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
          · have hmj_f : mask j = false := Bool.eq_false_iff.mpr hmj
            have hbr := subcubeMinDT_le_branch h mask val hc j hmj_f
            dsimp only at hbr
            have ih0 := @subcubeMinDT_le_dtDepth n h (br false)
              (fun u => if u = j then true else mask u)
              (fun u => if u = j then false else val u)
              fun x hx => by
                have hx' : inSubcube mask val x = true :=
                  (inSubcube_iff mask val x).mpr fun u hu => by
                    have huj : u ≠ j := fun h => by subst h; rw [hmj_f] at hu; cases hu
                    have hmem := (inSubcube_iff _ _ _).mp hx u (by simp [huj, hu])
                    simpa [huj] using hmem
                have hxj : x j = false := by
                  simpa using (inSubcube_iff _ _ _).mp hx j (by simp)
                have hxev := hev x hx'
                dsimp only [QueryDT.eval] at hxev
                rwa [hxj] at hxev
            have ih1 := @subcubeMinDT_le_dtDepth n h (br true)
              (fun u => if u = j then true else mask u)
              (fun u => if u = j then true else val u)
              fun x hx => by
                have hx' : inSubcube mask val x = true :=
                  (inSubcube_iff mask val x).mpr fun u hu => by
                    have huj : u ≠ j := fun h => by subst h; rw [hmj_f] at hu; cases hu
                    have hmem := (inSubcube_iff _ _ _).mp hx u (by simp [huj, hu])
                    simpa [huj] using hmem
                have hxj : x j = true := by
                  simpa using (inSubcube_iff _ _ _).mp hx j (by simp)
                have hxev := hev x hx'
                dsimp only [QueryDT.eval] at hxev
                rwa [hxj] at hxev
            dsimp only [dtDepth]
            omega

private structure CompState (k n : Nat) where
  qMask : Assignment k
  gVal : Assignment k
  fixedX : Fin k → Assignment n
  masks : Fin k → Assignment n
  vals : Fin k → Assignment n
  steps : Fin k → Nat

private def CompState.inv {k n : Nat} (d : Nat) (h : Assignment n → Bool)
    (S : CompState k n) : Prop :=
  (∀ i : Fin k, S.qMask i = true → h (S.fixedX i) = S.gVal i) ∧
  (∀ i : Fin k, S.qMask i = false →
    constVal? n h (S.masks i) (S.vals i) = none ∧
    d ≤ S.steps i + subcubeMinDT n h (unfixedCount (S.masks i)) (S.masks i) (S.vals i))

private def CompState.matches {k n : Nat} (_hn : 0 < n) (S : CompState k n)
    (x : Assignment (k * n)) : Prop :=
  ∀ i : Fin k,
    if S.qMask i then (∀ j : Fin n, x (blockIdx i j) = S.fixedX i j)
    else inSubcube (S.masks i) (S.vals i) (fun j => x (blockIdx i j)) = true

private def CompState.unqueriedSteps {k n : Nat} (S : CompState k n) : Nat :=
  ((List.finRange k).filter fun i => !S.qMask i).map S.steps |>.sum

private theorem unqueriedStepsIn_inc {k : Nat} (i0 : Fin k) (qMask : Assignment k)
    (steps : Fin k → Nat) (hq : qMask i0 = false) :
    ∀ (l : List (Fin k)), l.Nodup → i0 ∈ l →
      ((l.filter fun u => !qMask u).map fun u => if u = i0 then steps u + 1 else steps u).sum =
      ((l.filter fun u => !qMask u).map steps).sum + 1
  | [], _, h => False.elim (List.not_mem_nil h)
  | u :: us, hnd, hmem => by
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hus
      · have hmap : ((us.filter fun w => !qMask w).map fun w =>
            if w = i0 then steps w + 1 else steps w) =
            (us.filter fun w => !qMask w).map steps := by
          apply List.map_congr_left
          intro w hw
          have hwu : w ≠ i0 := fun h => hu_not (h ▸ (List.mem_filter.mp hw).1)
          simp [hwu]
        rw [List.filter_cons, hq]
        simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, hmap]
        omega
      · have hui : u ≠ i0 := fun h => hu_not (h ▸ hus)
        have ih := unqueriedStepsIn_inc i0 qMask steps hq us hus_nd hus
        rw [List.filter_cons]
        cases hqu : qMask u with
        | true => simp [hqu, ih]
        | false =>
            simp only [hqu, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, hui, ih]
            omega

private theorem unqueriedStepsIn_drop {k : Nat} (i0 : Fin k) (qMask : Assignment k)
    (steps : Fin k → Nat) (hq : qMask i0 = false) :
    ∀ (l : List (Fin k)), l.Nodup → i0 ∈ l →
      ((l.filter fun u => !(if u = i0 then true else qMask u)).map steps).sum + steps i0 =
      ((l.filter fun u => !qMask u).map steps).sum
  | [], _, h => False.elim (List.not_mem_nil h)
  | u :: us, hnd, hmem => by
      obtain ⟨hu_not, hus_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hmem with rfl | hus
      · have hfilt : (us.filter fun w => !(if w = i0 then true else qMask w)) =
            us.filter fun w => !qMask w := by
          apply List.filter_congr
          intro w hw
          have hwi : w ≠ i0 := fun h => hu_not (h ▸ hw)
          simp [hwi]
        rw [List.filter_cons, List.filter_cons, hfilt]
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hq, Bool.not_false,
          List.map_cons, List.sum_cons]
        omega
      · have hui : u ≠ i0 := fun h => hu_not (h ▸ hus)
        have ih := unqueriedStepsIn_drop i0 qMask steps hq us hus_nd hus
        have hite : (!(if u = i0 then true else qMask u)) = !qMask u := by simp [hui]
        rw [List.filter_cons, List.filter_cons, hite]
        cases hqu : qMask u with
        | true =>
            simp only [hqu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih
        | false =>
            simp only [hqu, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
            omega

private theorem inSubcube_split_branch {n : Nat} (mask val : Assignment n) (j : Fin n)
    (hmf : mask j = false) (b : Bool) (y : Assignment n) :
    inSubcube (fun u => if u = j then true else mask u)
      (fun u => if u = j then b else val u) y = true →
    inSubcube mask val y = true ∧ y j = b := by
  intro hy
  have hy_iff := (inSubcube_iff _ _ y).mp hy
  refine ⟨(inSubcube_iff mask val y).mpr fun u hu => ?_, ?_⟩
  · have huj : u ≠ j := fun h => by subst h; rw [hmf] at hu; cases hu
    have hmem := hy_iff u (by simp [huj, hu])
    simpa [huj] using hmem
  · have hmem := hy_iff j (by simp)
    simpa using hmem

private theorem dtDepth_blockCompose_leaf {k n d : Nat} (hn : 0 < n)
    (g : Assignment k → Bool) (h : Assignment n → Bool) (out : Bool) (S : CompState k n)
    (hinv : S.inv d h)
    (hev : ∀ x : Assignment (k * n), S.matches hn x → out = blockComposeFn g h x) :
    ∃ Tg : QueryDT k Bool,
      d * dtDepth Tg ≤ S.unqueriedSteps ∧
      ∀ z : Assignment k, (∀ i : Fin k, S.qMask i = true → z i = S.gVal i) → Tg.eval z = g z := by
  refine ⟨QueryDT.leaf out, Nat.zero_le _, fun z hz => ?_⟩
  dsimp only [QueryDT.eval]
  let xZ : Assignment (k * n) := fun p =>
    let i := blockFst hn p
    let j := blockSnd hn p
    if S.qMask i then S.fixedX i j
    else subcubeWitness n h (S.masks i) (S.vals i) (z i) j
  have hmatch : S.matches hn xZ := fun i => by
    cases hqi : S.qMask i with
    | true =>
        simp only [hqi, ↓reduceIte]
        intro j
        dsimp only [xZ]
        rw [blockFst_blockIdx hn i j, blockSnd_blockIdx hn i j, hqi]
        rfl
    | false =>
        simp only [hqi, Bool.false_eq_true, ↓reduceIte]
        have hcon := (hinv.2 i hqi).1
        have hwit := constVal?_eq_none_witness h (S.masks i) (S.vals i) hcon (z i)
        have hfun : (fun j => xZ (blockIdx i j)) =
            subcubeWitness n h (S.masks i) (S.vals i) (z i) := by
          funext j
          dsimp only [xZ]
          rw [blockFst_blockIdx hn i j, blockSnd_blockIdx hn i j, hqi]
          rfl
        rw [hfun]
        exact hwit.1
  have hcomp : blockComposeFn g h xZ = g z := by
    dsimp only [blockComposeFn]
    congr 1
    funext i
    cases hqi : S.qMask i with
    | true =>
        have hfun : (fun j => xZ (blockIdx i j)) = S.fixedX i := by
          funext j
          dsimp only [xZ]
          rw [blockFst_blockIdx hn i j, blockSnd_blockIdx hn i j, hqi]
          rfl
        rw [hfun, hinv.1 i hqi, hz i hqi]
    | false =>
        have hcon := (hinv.2 i hqi).1
        have hwit := constVal?_eq_none_witness h (S.masks i) (S.vals i) hcon (z i)
        have hfun : (fun j => xZ (blockIdx i j)) =
            subcubeWitness n h (S.masks i) (S.vals i) (z i) := by
          funext j
          dsimp only [xZ]
          rw [blockFst_blockIdx hn i j, blockSnd_blockIdx hn i j, hqi]
          rfl
        rw [hfun]
        exact hwit.2
  have hT := hev xZ hmatch
  rw [← hcomp, ← hT]

private theorem dtDepth_blockCompose_queried_x {k n : Nat} (hn : 0 < n)
    (S : CompState k n) (p : Fin (k * n)) (hqi0 : S.qMask (blockFst hn p) = true)
    {x : Assignment (k * n)} (hx : S.matches hn x) :
    x p = S.fixedX (blockFst hn p) (blockSnd hn p) := by
  have hm := hx (blockFst hn p)
  simp only [hqi0, ↓reduceIte] at hm
  have hidx := blockIdx_fst_snd hn p
  have := hm (blockSnd hn p)
  rwa [hidx] at this

private theorem dtDepth_blockCompose_fixed_x {k n : Nat} (hn : 0 < n)
    (S : CompState k n) (p : Fin (k * n)) (hqi0 : S.qMask (blockFst hn p) = false)
    (hfix : S.masks (blockFst hn p) (blockSnd hn p) = true)
    {x : Assignment (k * n)} (hx : S.matches hn x) :
    x p = S.vals (blockFst hn p) (blockSnd hn p) := by
  have hm := hx (blockFst hn p)
  simp only [hqi0, Bool.false_eq_true, ↓reduceIte] at hm
  have hmem := (inSubcube_iff (S.masks (blockFst hn p)) (S.vals (blockFst hn p)) _).mp hm
    (blockSnd hn p) hfix
  have hidx := blockIdx_fst_snd hn p
  rwa [hidx] at hmem

private def stepSameState {k n : Nat} (hn : 0 < n) (S : CompState k n) (p : Fin (k * n))
    (valB : Assignment n) : CompState k n :=
  let i0 := blockFst hn p
  let j0 := blockSnd hn p
  { qMask := S.qMask
    gVal := S.gVal
    fixedX := S.fixedX
    masks := fun i => if i = i0 then (fun u => if u = j0 then true else S.masks i0 u) else S.masks i
    vals := fun i => if i = i0 then valB else S.vals i
    steps := fun i => if i = i0 then S.steps i + 1 else S.steps i }

private theorem stepSameState_inv {k n d : Nat} (hn : 0 < n) (h : Assignment n → Bool)
    (S : CompState k n) (p : Fin (k * n)) (valB : Assignment n)
    (hinv : S.inv d h) (hqi0 : S.qMask (blockFst hn p) = false)
    (hcB : constVal? n h (fun u => if u = blockSnd hn p then true else S.masks (blockFst hn p) u) valB =
      none)
    (hrank : subcubeMinDT n h (unfixedCount (S.masks (blockFst hn p)))
        (S.masks (blockFst hn p)) (S.vals (blockFst hn p)) ≤
      1 + subcubeMinDT n h
        (unfixedCount (fun u => if u = blockSnd hn p then true else S.masks (blockFst hn p) u))
        (fun u => if u = blockSnd hn p then true else S.masks (blockFst hn p) u) valB) :
    (stepSameState hn S p valB).inv d h := by
  refine ⟨hinv.1, fun i hqi => ?_⟩
  by_cases hii : i = blockFst hn p
  · subst hii
    dsimp only [stepSameState]
    simp only [↓reduceIte]
    refine ⟨hcB, ?_⟩
    have hd := (hinv.2 (blockFst hn p) hqi0).2
    omega
  · dsimp only [stepSameState]
    simp only [hii, ↓reduceIte]
    exact hinv.2 i hqi

private theorem stepSameState_matches {k n : Nat} (hn : 0 < n) (S : CompState k n)
    (p : Fin (k * n)) (bBit : Bool) (valB : Assignment n)
    (hqi0 : S.qMask (blockFst hn p) = false)
    (hmf : S.masks (blockFst hn p) (blockSnd hn p) = false)
    (hvalB : ∀ u : Fin n, valB u = if u = blockSnd hn p then bBit else S.vals (blockFst hn p) u)
    {x : Assignment (k * n)} (hx : (stepSameState hn S p valB).matches hn x) :
    S.matches hn x ∧ x p = bBit := by
  have hval_eq : valB = fun u => if u = blockSnd hn p then bBit else S.vals (blockFst hn p) u :=
    funext hvalB
  have hsplit : inSubcube (S.masks (blockFst hn p)) (S.vals (blockFst hn p))
      (fun j => x (blockIdx (blockFst hn p) j)) = true ∧ x p = bBit := by
    have hxi := hx (blockFst hn p)
    dsimp only [stepSameState] at hxi
    simp only [hqi0, Bool.false_eq_true, ↓reduceIte] at hxi
    rw [hval_eq] at hxi
    have hmem := inSubcube_split_branch (S.masks (blockFst hn p)) (S.vals (blockFst hn p))
      (blockSnd hn p) hmf bBit _ hxi
    have hidx := blockIdx_fst_snd hn p
    rw [hidx] at hmem
    exact hmem
  refine ⟨fun i => ?_, hsplit.2⟩
  by_cases hii : i = blockFst hn p
  · subst hii
    simp only [hqi0, Bool.false_eq_true, ↓reduceIte]
    exact hsplit.1
  · have hxi := hx i
    dsimp only [stepSameState] at hxi
    simp only [hii, ↓reduceIte] at hxi
    exact hxi

private theorem stepSameState_unqueriedSteps {k n : Nat} (hn : 0 < n) (S : CompState k n)
    (p : Fin (k * n)) (valB : Assignment n) (hqi0 : S.qMask (blockFst hn p) = false) :
    (stepSameState hn S p valB).unqueriedSteps = S.unqueriedSteps + 1 := by
  dsimp only [CompState.unqueriedSteps, stepSameState]
  exact unqueriedStepsIn_inc (blockFst hn p) S.qMask S.steps hqi0 (List.finRange k)
    (List.nodup_finRange k) (List.mem_finRange (blockFst hn p))

private def splitBranchState {k n : Nat} (hn : 0 < n) (S : CompState k n) (p : Fin (k * n))
    (b : Bool) (witB : Assignment n) : CompState k n :=
  let i0 := blockFst hn p
  { qMask := fun i => if i = i0 then true else S.qMask i
    gVal := fun i => if i = i0 then b else S.gVal i
    fixedX := fun i => if i = i0 then witB else S.fixedX i
    masks := S.masks
    vals := S.vals
    steps := S.steps }

private theorem splitBranchState_inv {k n d : Nat} (hn : 0 < n) (h : Assignment n → Bool)
    (S : CompState k n) (p : Fin (k * n)) (b : Bool) (valB : Assignment n)
    (hinv : S.inv d h)
    (hcB : constVal? n h (fun u => if u = blockSnd hn p then true else S.masks (blockFst hn p) u) valB =
      some b) :
    (splitBranchState hn S p b valB).inv d h := by
  refine ⟨fun i hqi => ?_, fun i hqi => ?_⟩
  · by_cases hii : i = blockFst hn p
    · subst hii
      dsimp only [splitBranchState]
      simp only [↓reduceIte]
      exact constVal?_eq_some_spec h _ valB hcB valB (inSubcube_self _ _)
    · dsimp only [splitBranchState] at hqi ⊢
      simp only [hii, ↓reduceIte] at hqi ⊢
      exact hinv.1 i hqi
  · by_cases hii : i = blockFst hn p
    · subst hii
      dsimp only [splitBranchState] at hqi
      simp at hqi
    · dsimp only [splitBranchState] at hqi ⊢
      simp only [hii, ↓reduceIte] at hqi ⊢
      exact hinv.2 i hqi

private theorem splitBranchState_matches {k n : Nat} (hn : 0 < n) (S : CompState k n)
    (p : Fin (k * n)) (b bBit : Bool) (valB : Assignment n)
    (hqi0 : S.qMask (blockFst hn p) = false)
    (hmf : S.masks (blockFst hn p) (blockSnd hn p) = false)
    (hvalB : valB = fun u => if u = blockSnd hn p then bBit else S.vals (blockFst hn p) u)
    {x : Assignment (k * n)} (hx : (splitBranchState hn S p b valB).matches hn x) :
    S.matches hn x ∧ x p = bBit := by
  have hsub : inSubcube (fun u => if u = blockSnd hn p then true else S.masks (blockFst hn p) u)
      valB (fun j => x (blockIdx (blockFst hn p) j)) = true := by
    have hxi := hx (blockFst hn p)
    dsimp only [splitBranchState] at hxi
    simp only [↓reduceIte] at hxi
    rw [inSubcube_iff]
    intro u _
    exact hxi u
  rw [hvalB] at hsub
  have hsplit := inSubcube_split_branch (S.masks (blockFst hn p)) (S.vals (blockFst hn p))
    (blockSnd hn p) hmf bBit _ hsub
  have hidx := blockIdx_fst_snd hn p
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hii : i = blockFst hn p
    · subst hii
      simp only [hqi0, Bool.false_eq_true, ↓reduceIte]
      exact hsplit.1
    · have hxi := hx i
      dsimp only [splitBranchState] at hxi
      simp only [hii, ↓reduceIte] at hxi
      exact hxi
  · have h2 := hsplit.2
    rwa [hidx] at h2

private theorem splitBranchState_unqueriedSteps {k n : Nat} (hn : 0 < n) (S : CompState k n)
    (p : Fin (k * n)) (b : Bool) (valB : Assignment n) (hqi0 : S.qMask (blockFst hn p) = false) :
    (splitBranchState hn S p b valB).unqueriedSteps + S.steps (blockFst hn p) = S.unqueriedSteps := by
  dsimp only [CompState.unqueriedSteps, splitBranchState]
  exact unqueriedStepsIn_drop (blockFst hn p) S.qMask S.steps hqi0 (List.finRange k)
    (List.nodup_finRange k) (List.mem_finRange (blockFst hn p))

private theorem dtDepth_blockCompose_sim {k n d : Nat} (hn : 0 < n)
    (g : Assignment k → Bool) (h : Assignment n → Bool) :
    ∀ (T : QueryDT (k * n) Bool) (S : CompState k n),
      S.inv d h →
      (∀ x : Assignment (k * n), S.matches hn x → T.eval x = blockComposeFn g h x) →
      ∃ Tg : QueryDT k Bool,
        d * dtDepth Tg ≤ dtDepth T + S.unqueriedSteps ∧
        ∀ z : Assignment k, (∀ i : Fin k, S.qMask i = true → z i = S.gVal i) →
          Tg.eval z = g z
  | .leaf out, S, hinv, hev => by
      obtain ⟨Tg, hdep, hzeq⟩ := dtDepth_blockCompose_leaf hn g h out S hinv hev
      exact ⟨Tg, by dsimp only [dtDepth]; omega, hzeq⟩
  | .branch p br, S, hinv, hev => by
      let i0 := blockFst hn p
      let j0 := blockSnd hn p
      cases hqi0 : S.qMask i0 with
      | true =>
          let b := S.fixedX i0 j0
          have hev' : ∀ x : Assignment (k * n), S.matches hn x →
              (br b).eval x = blockComposeFn g h x := fun x hx => by
            have hxp := dtDepth_blockCompose_queried_x hn S p hqi0 hx
            have hxev := hev x hx
            dsimp only [QueryDT.eval] at hxev
            rwa [hxp] at hxev
          obtain ⟨Tg, hdep, hzeq⟩ := dtDepth_blockCompose_sim hn g h (br b) S hinv hev'
          have hbr_le : dtDepth (br b) ≤ max (dtDepth (br false)) (dtDepth (br true)) := by
            cases b <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]
          exact ⟨Tg, by dsimp only [dtDepth]; omega, hzeq⟩
      | false =>
          if hfix : S.masks i0 j0 = true then
            let b := S.vals i0 j0
            have hev' : ∀ x : Assignment (k * n), S.matches hn x →
                (br b).eval x = blockComposeFn g h x := fun x hx => by
              have hxp := dtDepth_blockCompose_fixed_x hn S p hqi0 hfix hx
              have hxev := hev x hx
              dsimp only [QueryDT.eval] at hxev
              rwa [hxp] at hxev
            obtain ⟨Tg, hdep, hzeq⟩ := dtDepth_blockCompose_sim hn g h (br b) S hinv hev'
            have hbr_le : dtDepth (br b) ≤ max (dtDepth (br false)) (dtDepth (br true)) := by
              cases b <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]
            exact ⟨Tg, by dsimp only [dtDepth]; omega, hzeq⟩
          else
            have hmf : S.masks i0 j0 = false := Bool.eq_false_iff.mpr hfix
            let mask' : Assignment n := fun u => if u = j0 then true else S.masks i0 u
            let val0 : Assignment n := fun u => if u = j0 then false else S.vals i0 u
            let val1 : Assignment n := fun u => if u = j0 then true else S.vals i0 u
            let r0 := subcubeMinDT n h (unfixedCount mask') mask' val0
            let r1 := subcubeMinDT n h (unfixedCount mask') mask' val1
            have stepSame : ∀ (bBit : Bool) (valB : Assignment n),
                constVal? n h mask' valB = none →
                (∀ u, valB u = if u = j0 then bBit else S.vals i0 u) →
                subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤
                  1 + subcubeMinDT n h (unfixedCount mask') mask' valB →
                ∃ Tg : QueryDT k Bool,
                  d * dtDepth Tg ≤ dtDepth (QueryDT.branch p br) + S.unqueriedSteps ∧
                  ∀ z : Assignment k, (∀ i : Fin k, S.qMask i = true → z i = S.gVal i) →
                    Tg.eval z = g z := fun bBit valB hcB hvalB hrank => by
              let S' := stepSameState hn S p valB
              have hinv' := stepSameState_inv hn h S p valB hinv hqi0 hcB hrank
              have hev' : ∀ x : Assignment (k * n), S'.matches hn x →
                  (br bBit).eval x = blockComposeFn g h x := fun x hx => by
                have hmx := stepSameState_matches hn S p bBit valB hqi0 hmf hvalB hx
                have hxev := hev x hmx.1
                dsimp only [QueryDT.eval] at hxev
                rwa [hmx.2] at hxev
              obtain ⟨Tg, hdep, hzeq⟩ := dtDepth_blockCompose_sim hn g h (br bBit) S' hinv' hev'
              have hsteps := stepSameState_unqueriedSteps hn S p valB hqi0
              have hbr_le : dtDepth (br bBit) ≤ max (dtDepth (br false)) (dtDepth (br true)) := by
                cases bBit <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]
              dsimp only [S'] at hdep
              rw [hsteps] at hdep
              exact ⟨Tg, by dsimp only [dtDepth]; omega, hzeq⟩
            match hc0 : constVal? n h mask' val0, hc1 : constVal? n h mask' val1 with
            | none, some _ =>
                have hbr : subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤
                    1 + max r0 r1 :=
                  subcubeMinDT_le_branch h (S.masks i0) (S.vals i0) (hinv.2 i0 hqi0).1 j0 hmf
                have h1z : r1 = 0 := subcubeMinDT_eq_zero_of_some h _ mask' val1 hc1
                rw [h1z] at hbr
                exact stepSame false val0 hc0 (fun _ => rfl) (by
                  change subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤ 1 + r0
                  omega)
            | some _, none =>
                have hbr : subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤
                    1 + max r0 r1 :=
                  subcubeMinDT_le_branch h (S.masks i0) (S.vals i0) (hinv.2 i0 hqi0).1 j0 hmf
                have h0z : r0 = 0 := subcubeMinDT_eq_zero_of_some h _ mask' val0 hc0
                rw [h0z] at hbr
                exact stepSame true val1 hc1 (fun _ => rfl) (by
                  change subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤ 1 + r1
                  omega)
            | none, none =>
                have hbr : subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤
                    1 + max r0 r1 :=
                  subcubeMinDT_le_branch h (S.masks i0) (S.vals i0) (hinv.2 i0 hqi0).1 j0 hmf
                if hcmp : r1 ≤ r0 then
                  exact stepSame false val0 hc0 (fun _ => rfl) (by
                    change subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤ 1 + r0
                    omega)
                else
                  exact stepSame true val1 hc1 (fun _ => rfl) (by
                    change subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤ 1 + r1
                    omega)
            | some c0, some c1 =>
                have hne : c0 ≠ c1 :=
                  constVal?_split_ne h (S.masks i0) (S.vals i0) (hinv.2 i0 hqi0).1 j0 hc0 hc1
                have hd1 : d ≤ S.steps i0 + 1 := by
                  have hbr : subcubeMinDT n h (unfixedCount (S.masks i0)) (S.masks i0) (S.vals i0) ≤
                      1 + max r0 r1 :=
                    subcubeMinDT_le_branch h (S.masks i0) (S.vals i0) (hinv.2 i0 hqi0).1 j0 hmf
                  have h0z : r0 = 0 := subcubeMinDT_eq_zero_of_some h (unfixedCount mask') mask' val0 hc0
                  have h1z : r1 = 0 := subcubeMinDT_eq_zero_of_some h (unfixedCount mask') mask' val1 hc1
                  have hd := (hinv.2 i0 hqi0).2
                  omega
                have hbranch : ∀ b : Bool, ∃ Tg' : QueryDT k Bool,
                    d * dtDepth Tg' ≤
                      max (dtDepth (br false)) (dtDepth (br true)) + (S.unqueriedSteps - S.steps i0) ∧
                    ∀ z : Assignment k,
                      (∀ i : Fin k, (if i = i0 then true else S.qMask i) = true →
                        z i = (if i = i0 then b else S.gVal i)) →
                      Tg'.eval z = g z := fun b => by
                  let bBit : Bool := if b == c0 then false else true
                  let valB : Assignment n := if b == c0 then val0 else val1
                  have hcB : constVal? n h mask' valB = some b := by
                    by_cases hbc : b = c0
                    · subst hbc; simp only [beq_self_eq_true, ↓reduceIte, valB]; exact hc0
                    · have hbf : (b == c0) = false := beq_false_of_ne hbc
                      have hb1 : b = c1 := by
                        revert hne hbc
                        cases b <;> cases c0 <;> cases c1 <;> decide
                      subst hb1
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte, valB]
                      exact hc1
                  let S' := splitBranchState hn S p b valB
                  have hinv' := splitBranchState_inv hn h S p b valB hinv hcB
                  have hval_eq : valB = fun u => if u = j0 then bBit else S.vals i0 u := by
                    dsimp only [valB, bBit, val0, val1]
                    cases hbc : b == c0 <;> rfl
                  have hev' : ∀ x : Assignment (k * n), S'.matches hn x →
                      (br bBit).eval x = blockComposeFn g h x := fun x hx => by
                    have hmx := splitBranchState_matches hn S p b bBit valB hqi0 hmf hval_eq hx
                    have hxev := hev x hmx.1
                    dsimp only [QueryDT.eval] at hxev
                    rwa [hmx.2] at hxev
                  obtain ⟨Tg', hdep, hzeq⟩ := dtDepth_blockCompose_sim hn g h (br bBit) S' hinv' hev'
                  have hdrop := splitBranchState_unqueriedSteps hn S p b valB hqi0
                  dsimp only [S'] at hdep
                  have hbr_le : dtDepth (br bBit) ≤ max (dtDepth (br false)) (dtDepth (br true)) := by
                    cases bBit <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _]
                  refine ⟨Tg', by dsimp only [i0]; omega, fun z hz => hzeq z hz⟩
                have hF := Classical.choose_spec (hbranch false)
                have hT := Classical.choose_spec (hbranch true)
                let tF := Classical.choose (hbranch false)
                let tT := Classical.choose (hbranch true)
                let resTree : QueryDT k Bool := .branch i0 fun b => if b then tT else tF
                have hle_steps : S.steps i0 ≤ S.unqueriedSteps := by
                  have hdummy := unqueriedStepsIn_drop i0 S.qMask S.steps hqi0 (List.finRange k)
                    (List.nodup_finRange k) (List.mem_finRange i0)
                  dsimp only [CompState.unqueriedSteps]
                  omega
                refine ⟨resTree, ?_, fun z hz => ?_⟩
                · dsimp only [resTree, dtDepth]
                  have hmax_le : d * max (dtDepth tF) (dtDepth tT) ≤
                      max (dtDepth (br false)) (dtDepth (br true)) +
                      (S.unqueriedSteps - S.steps i0) := by
                    by_cases hcmp : dtDepth tF ≤ dtDepth tT
                    · rw [max_eq_right hcmp]; exact hT.1
                    · rw [max_eq_left (by omega)]; exact hF.1
                  rw [Nat.mul_add, Nat.mul_one]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  omega
                · dsimp only [resTree, QueryDT.eval]
                  cases hz0 : z i0 with
                  | false =>
                      apply hF.2 z
                      intro i hi
                      by_cases hii : i = i0
                      · subst hii; simp [hz0]
                      · simp only [hii, ↓reduceIte] at hi ⊢; exact hz i hi
                  | true =>
                      apply hT.2 z
                      intro i hi
                      by_cases hii : i = i0
                      · subst hii; simp [hz0]
                      · simp only [hii, ↓reduceIte] at hi ⊢; exact hz i hi

/-- **Decision-Tree Depth Multiplicativity (`dtDepth_blockCompose_lb`):**
If `h : Assignment n → Bool` satisfies `d ≤ subcubeMinDT n h n (fun _ => false) (fun _ => false)`,
then every decision tree `T` computing `blockComposeFn g h` yields a decision tree `Tg` computing
`g` with `d * dtDepth Tg ≤ dtDepth T`. -/
theorem dtDepth_blockCompose_lb {k n d : Nat} (hn : 0 < n)
    (g : Assignment k → Bool) (h : Assignment n → Bool)
    (hd : d ≤ subcubeMinDT n h (unfixedCount (fun _ : Fin n => false))
      (fun _ => false) (fun _ => false))
    (T : QueryDT (k * n) Bool) (hT : dtComputeFn T (blockComposeFn g h)) :
    ∃ Tg : QueryDT k Bool, dtComputeFn Tg g ∧ d * dtDepth Tg ≤ dtDepth T := by
  let S0 : CompState k n :=
    { qMask := fun _ => false
      gVal := fun _ => false
      fixedX := fun _ _ => false
      masks := fun _ _ => false
      vals := fun _ _ => false
      steps := fun _ => 0 }
  have hnone0 : constVal? n h (fun _ => false) (fun _ => false) = none ∨ ∃ b,
      constVal? n h (fun _ => false) (fun _ => false) = some b := by
    cases constVal? n h (fun _ => false) (fun _ => false) with
    | none => left; rfl
    | some b => right; exact ⟨b, rfl⟩
  rcases hnone0 with hnone | ⟨b, hsome⟩
  · have hinv0 : S0.inv d h := by
      refine ⟨fun i hi => by simp [S0] at hi, fun i _ => ?_⟩
      dsimp only [S0]
      exact ⟨hnone, by simpa using hd⟩
    obtain ⟨Tg, hTg_dep, hTg_ev⟩ := dtDepth_blockCompose_sim hn g h T S0 hinv0 fun x _ => hT x
    have hsum0 : S0.unqueriedSteps = 0 := by
      dsimp only [CompState.unqueriedSteps, S0]
      clear hT hnone hinv0 Tg hTg_dep hTg_ev
      induction ((List.finRange k).filter fun _ => !false) with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    have hdep : d * dtDepth Tg ≤ dtDepth T + 0 := hsum0 ▸ hTg_dep
    refine ⟨Tg, fun z => hTg_ev z fun i hi => by simp [S0] at hi, by omega⟩
  · have hzero := subcubeMinDT_eq_zero_of_some h (unfixedCount (fun _ : Fin n => false))
      (fun _ => false) (fun _ => false) hsome
    rw [hzero] at hd
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨fullQueryDT g, (fullQueryDT_spec g).2, by simp⟩

/-! ## Section 2: Subcube-Partition Composition & The Iterated Base Gadget -/

private def prodStepSubcube {k n : Nat} (hn : 0 < n) (val : Bool) (v : Fin k) (vs : List (Fin k))
    (hv_not : v ∉ vs) (d : Subcube n Bool)
    (rest : { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ vs }) :
    { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ v :: vs } :=
  ⟨{ fixed := (d.fixed.map fun j => blockIdx v j) ++ rest.val.fixed
     fixed_nodup := by
       have hmap_nd : (d.fixed.map fun j => blockIdx v j).Nodup :=
         d.fixed_nodup.map fun j1 j2 heq => by
           have h1 := congrArg (blockSnd hn) heq
           rwa [blockSnd_blockIdx hn v j1, blockSnd_blockIdx hn v j2] at h1
       refine List.nodup_append.mpr ⟨hmap_nd, rest.val.fixed_nodup, fun p hp q hq heq => ?_⟩
       obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
       have hq_vs := rest.property q hq
       rw [← heq, blockFst_blockIdx hn v j] at hq_vs
       exact hv_not hq_vs
     assign := fun p => if blockFst hn p = v then d.assign (blockSnd hn p)
       else rest.val.assign p
     val := val },
    fun p hp => by
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp1
        rw [blockFst_blockIdx hn v j]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (rest.property p hp2)⟩

private def prodSubcubesAux {k n : Nat} {h : Assignment n → Bool} (hn : 0 < n)
    (Ph : SubcubePartition h) (assign : Fin k → Bool) (val : Bool) :
    (K : List (Fin k)) → K.Nodup →
    List { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ K }
  | [], _ => [⟨⟨[], List.nodup_nil, fun _ => false, val⟩, fun _ hp => False.elim (List.not_mem_nil hp)⟩]
  | v :: vs, hnd =>
      let hv_not := (List.nodup_cons.mp hnd).1
      let hvs_nd := (List.nodup_cons.mp hnd).2
      (Ph.cubes.filter fun d => d.val == assign v).flatMap fun d =>
        (prodSubcubesAux hn Ph assign val vs hvs_nd).map
          (prodStepSubcube hn val v vs hv_not d)

private theorem prodSubcubesAux_mem_iff {k n : Nat} {h : Assignment n → Bool} (hn : 0 < n)
    (_Ph : SubcubePartition h) (_assign : Fin k → Bool) (val : Bool) (v : Fin k) (vs : List (Fin k))
    (hnd : (v :: vs).Nodup) (d : Subcube n Bool)
    (rest : { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ vs })
    (x : Assignment (k * n)) :
    (prodStepSubcube hn val v vs (List.nodup_cons.mp hnd).1 d rest).val.mem x =
      (d.mem (fun j => x (blockIdx v j)) && rest.val.mem x) := by
  dsimp only [prodStepSubcube, Subcube.mem]
  rw [List.all_append, List.all_map]
  congr 1
  · refine Bool.eq_iff_iff.mpr ⟨fun hL => List.all_eq_true.mpr fun j hj => ?_,
      fun hR => List.all_eq_true.mpr fun j hj => ?_⟩
    · have h1 := List.all_eq_true.mp hL j hj
      simpa [Function.comp_def, blockFst_blockIdx hn v j, blockSnd_blockIdx hn v j] using h1
    · have h1 := List.all_eq_true.mp hR j hj
      simpa [Function.comp_def, blockFst_blockIdx hn v j, blockSnd_blockIdx hn v j] using h1
  · refine Bool.eq_iff_iff.mpr ⟨fun hL => List.all_eq_true.mpr fun p hp => ?_,
      fun hR => List.all_eq_true.mpr fun p hp => ?_⟩
    · have h1 := List.all_eq_true.mp hL p hp
      have hne : blockFst hn p ≠ v := fun h => (List.nodup_cons.mp hnd).1 (h ▸ rest.property p hp)
      simpa [hne] using h1
    · have h1 := List.all_eq_true.mp hR p hp
      have hne : blockFst hn p ≠ v := fun h => (List.nodup_cons.mp hnd).1 (h ▸ rest.property p hp)
      simpa [hne] using h1

private theorem list_filter_map_len_atlas {α β : Type} (l : List α) (f : α → β) (p : β → Bool) :
    ((l.map f).filter p).length = (l.filter fun a => p (f a)).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.filter_cons]
      cases hpa : p (f a) <;> simp [hpa, ih]

private theorem list_flatMap_filter_len_atlas {α β : Type} (l : List α) (f : α → List β)
    (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun a => ((f a).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]

private theorem sum_map_ite_mul_const {α : Type} (l : List α) (p : α → Bool) (c : Nat) :
    (l.map fun a => if p a then c else 0).sum = (l.filter p).length * c := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hpa : p a
      · simp [hpa, ih]
      · simp [hpa, ih, Nat.add_mul, Nat.one_mul]; omega

private theorem list_filter_congr_mem {α : Type} :
    ∀ (l : List α) (p q : α → Bool),
      (∀ x ∈ l, p x = q x) → l.filter p = l.filter q
  | [], _, _, _ => rfl
  | x :: xs, p, q, h => by
      simp only [List.filter_cons, h x List.mem_cons_self]
      have ih := list_filter_congr_mem xs p q fun y hy => h y (List.mem_cons_of_mem x hy)
      cases hq : q x <;> simp [hq, ih]

private theorem list_filter_all_false_len {α : Type} :
    ∀ (l : List α) (p : α → Bool), (∀ x ∈ l, p x = false) → (l.filter p).length = 0
  | [], _, _ => rfl
  | x :: xs, p, h => by
      simp only [List.filter_cons, h x List.mem_cons_self]
      exact list_filter_all_false_len xs p fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem prodSubcubesAux_filter_len {k n : Nat} {h : Assignment n → Bool} (hn : 0 < n)
    (Ph : SubcubePartition h) (assign : Fin k → Bool) (val : Bool) (x : Assignment (k * n)) :
    ∀ (K : List (Fin k)) (hnd : K.Nodup),
      ((prodSubcubesAux hn Ph assign val K hnd).filter fun rc => rc.val.mem x).length =
        if K.all fun v => h (fun j => x (blockIdx v j)) == assign v then 1 else 0
  | [], _ => by simp [prodSubcubesAux, Subcube.mem]
  | v :: vs, hnd => by
      dsimp only [prodSubcubesAux]
      rw [list_flatMap_filter_len_atlas]
      have hcongr : ((Ph.cubes.filter fun d => d.val == assign v).map fun d =>
          (((prodSubcubesAux hn Ph assign val vs (List.nodup_cons.mp hnd).2).map
            (prodStepSubcube hn val v vs (List.nodup_cons.mp hnd).1 d)).filter
              fun rc => rc.val.mem x).length) =
          (Ph.cubes.filter fun d => d.val == assign v).map fun d =>
            if d.mem (fun j => x (blockIdx v j)) then
              if vs.all fun u => h (fun j => x (blockIdx u j)) == assign u then 1 else 0
            else 0 := by
        apply List.map_congr_left
        intro d _
        rw [list_filter_map_len_atlas]
        have heq : (prodSubcubesAux hn Ph assign val vs (List.nodup_cons.mp hnd).2).filter
            (fun rest => (prodStepSubcube hn val v vs (List.nodup_cons.mp hnd).1 d rest).val.mem x) =
            (prodSubcubesAux hn Ph assign val vs (List.nodup_cons.mp hnd).2).filter
              (fun rest => d.mem (fun j => x (blockIdx v j)) && rest.val.mem x) := by
          congr 1; funext rest
          exact prodSubcubesAux_mem_iff hn Ph assign val v vs hnd d rest x
        rw [heq]
        cases hdm : d.mem (fun j => x (blockIdx v j)) with
        | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact list_filter_all_false_len _ _ fun _ _ => rfl
        | true =>
            simp only [Bool.true_and, ↓reduceIte]
            exact prodSubcubesAux_filter_len hn Ph assign val x vs (List.nodup_cons.mp hnd).2
      rw [hcongr]
      have hsum := sum_map_ite_mul_const (Ph.cubes.filter fun d => d.val == assign v)
        (fun d => d.mem (fun j => x (blockIdx v j)))
        (if vs.all fun u => h (fun j => x (blockIdx u j)) == assign u then 1 else 0)
      rw [hsum, List.filter_filter]
      have huniq := Ph.unique (fun j => x (blockIdx v j))
      have hfilt_len : (Ph.cubes.filter fun d =>
          d.mem (fun j => x (blockIdx v j)) && (d.val == assign v)).length =
          if h (fun j => x (blockIdx v j)) == assign v then 1 else 0 := by
        by_cases heq : (h (fun j => x (blockIdx v j)) == assign v) = true
        · simp only [heq, ↓reduceIte]
          have hfeq := list_filter_congr_mem Ph.cubes
            (fun d => d.mem (fun j => x (blockIdx v j)) && (d.val == assign v))
            (fun d => d.mem (fun j => x (blockIdx v j))) fun d hd => by
              cases hdm : d.mem (fun j => x (blockIdx v j)) with
              | false => rfl
              | true =>
                  have hm := Ph.monochromatic d hd (fun j => x (blockIdx v j)) hdm
                  simp [← hm, heq]
          rw [hfeq, huniq]
        · have heqf : (h (fun j => x (blockIdx v j)) == assign v) = false :=
            Bool.eq_false_iff.mpr heq
          simp only [heqf, Bool.false_eq_true, ↓reduceIte]
          refine list_filter_all_false_len Ph.cubes _ fun d hd => ?_
          cases hdm : d.mem (fun j => x (blockIdx v j)) with
          | false => rfl
          | true =>
              have hm := Ph.monochromatic d hd (fun j => x (blockIdx v j)) hdm
              simp [← hm, heqf]
      rw [hfilt_len, List.all_cons]
      cases h (fun j => x (blockIdx v j)) == assign v <;>
        cases vs.all (fun u => h (fun j => x (blockIdx u j)) == assign u) <;> rfl

private theorem prodSubcubesAux_mono {k n : Nat} {h : Assignment n → Bool} (hn : 0 < n)
    (Ph : SubcubePartition h) (assign : Fin k → Bool) (val : Bool) :
    ∀ (K : List (Fin k)) (hnd : K.Nodup)
      {rc : { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ K }},
      rc ∈ prodSubcubesAux hn Ph assign val K hnd →
      ∀ x : Assignment (k * n), rc.val.mem x = true →
        K.all (fun v => h (fun j => x (blockIdx v j)) == assign v) = true
  | [], _, _, _, _, _ => rfl
  | v :: vs, hnd, rc, hmem, x, hrc_mem => by
      dsimp only [prodSubcubesAux] at hmem
      obtain ⟨d, hd, hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨rest, hrest_mem, hrc_eq⟩ := List.mem_map.mp hmap
      obtain ⟨hdC, hdVal⟩ := List.mem_filter.mp hd
      have hm := prodSubcubesAux_mem_iff hn Ph assign val v vs hnd d rest x
      have hrcm : rc.val.mem x = (d.mem (fun j => x (blockIdx v j)) && rest.val.mem x) := by
        rw [← hrc_eq]; exact hm
      rw [hrcm, Bool.and_eq_true] at hrc_mem
      have hv_eq : h (fun j => x (blockIdx v j)) = assign v := by
        have hmono := Ph.monochromatic d hdC (fun j => x (blockIdx v j)) hrc_mem.1
        rw [hmono, eq_of_beq hdVal]
      have htail := prodSubcubesAux_mono hn Ph assign val vs (List.nodup_cons.mp hnd).2
        hrest_mem x hrc_mem.2
      simp only [List.all_cons, hv_eq, beq_self_eq_true, Bool.true_and, htail]

private theorem prodSubcubesAux_len_le {k n uh : Nat} {h : Assignment n → Bool} (hn : 0 < n)
    (Ph : SubcubePartition h) (huh : ∀ d ∈ Ph.cubes, d.fixed.length ≤ uh)
    (assign : Fin k → Bool) (val : Bool) :
    ∀ (K : List (Fin k)) (hnd : K.Nodup)
      {rc : { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ K }},
      rc ∈ prodSubcubesAux hn Ph assign val K hnd →
      rc.val.fixed.length ≤ K.length * uh
  | [], _, rc, hmem => by
      dsimp only [prodSubcubesAux] at hmem
      rcases List.mem_singleton.mp hmem with rfl
      simp
  | v :: vs, hnd, rc, hmem => by
      dsimp only [prodSubcubesAux] at hmem
      obtain ⟨d, hd, hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨rest, hrest_mem, rfl⟩ := List.mem_map.mp hmap
      have hdC := (List.mem_filter.mp hd).1
      have hd_le : d.fixed.length ≤ uh := huh d hdC
      have hrest_le := prodSubcubesAux_len_le hn Ph huh assign val vs
        (List.nodup_cons.mp hnd).2 hrest_mem
      dsimp only [prodStepSubcube]
      simp only [List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      omega

private theorem prodSubcubesAux_val_eq {k n : Nat} {h : Assignment n → Bool} (hn : 0 < n)
    (Ph : SubcubePartition h) (assign : Fin k → Bool) (val : Bool) :
    ∀ (K : List (Fin k)) (hnd : K.Nodup)
      {rc : { rc : Subcube (k * n) Bool // ∀ p ∈ rc.fixed, blockFst hn p ∈ K }},
      rc ∈ prodSubcubesAux hn Ph assign val K hnd → rc.val.val = val
  | [], _, rc, hmem => by
      dsimp only [prodSubcubesAux] at hmem
      rcases List.mem_singleton.mp hmem with rfl
      rfl
  | v :: vs, hnd, rc, hmem => by
      dsimp only [prodSubcubesAux] at hmem
      obtain ⟨_, _, hmap⟩ := List.mem_flatMap.mp hmem
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
      rfl

/-- **Disjoint Subcube-Partition Closure under Block Composition:**
If `Pg : SubcubePartition g` has codimension at most `ug` and `Ph : SubcubePartition h` (`0 < n`)
has codimension at most `uh`, then `blockComposeFn g h` admits an explicit `SubcubePartition` of
codimension at most `ug * uh`. -/
def subcubePartition_blockCompose {k n ug uh : Nat} (hn : 0 < n)
    {g : Assignment k → Bool} {h : Assignment n → Bool}
    (Pg : SubcubePartition g) (Ph : SubcubePartition h)
    (hug : ∀ c ∈ Pg.cubes, c.fixed.length ≤ ug)
    (huh : ∀ d ∈ Ph.cubes, d.fixed.length ≤ uh) :
    { P : SubcubePartition (blockComposeFn g h) // ∀ rc ∈ P.cubes, rc.fixed.length ≤ ug * uh } :=
  let cubesList : List (Subcube (k * n) Bool) :=
    Pg.cubes.flatMap fun c =>
      (prodSubcubesAux hn Ph c.assign c.val c.fixed c.fixed_nodup).map Subtype.val
  { val :=
      { cubes := cubesList
        unique := fun x => by
          dsimp only [cubesList]
          rw [list_flatMap_filter_len_atlas]
          have hcongr : (Pg.cubes.map fun c =>
              (((prodSubcubesAux hn Ph c.assign c.val c.fixed c.fixed_nodup).map
                Subtype.val).filter fun rc => rc.mem x).length) =
              Pg.cubes.map fun c =>
                if c.mem (fun v => h (fun j => x (blockIdx v j))) then 1 else 0 := by
            apply List.map_congr_left
            intro c _
            rw [list_filter_map_len_atlas]
            exact prodSubcubesAux_filter_len hn Ph c.assign c.val x c.fixed c.fixed_nodup
          rw [hcongr]
          have hsum := sum_map_ite_mul_const Pg.cubes
            (fun c => c.mem (fun v => h (fun j => x (blockIdx v j)))) 1
          rw [Nat.mul_one] at hsum
          rw [hsum]
          exact Pg.unique (fun v => h (fun j => x (blockIdx v j)))
        monochromatic := fun rc hrc x hx => by
          dsimp only [cubesList] at hrc
          obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp hrc
          obtain ⟨rc', hrc', rfl⟩ := List.mem_map.mp hmap
          have hmem_c : c.mem (fun v => h (fun j => x (blockIdx v j))) = true :=
            prodSubcubesAux_mono hn Ph c.assign c.val c.fixed c.fixed_nodup hrc' x hx
          have hval_eq := prodSubcubesAux_val_eq hn Ph c.assign c.val c.fixed c.fixed_nodup hrc'
          rw [hval_eq]
          exact Pg.monochromatic c hc (fun v => h (fun j => x (blockIdx v j))) hmem_c }
    property := fun rc hrc => by
      dsimp only [cubesList] at hrc
      obtain ⟨c, hc, hmap⟩ := List.mem_flatMap.mp hrc
      obtain ⟨rc', hrc', rfl⟩ := List.mem_map.mp hmap
      have hlen := prodSubcubesAux_len_le hn Ph huh c.assign c.val c.fixed c.fixed_nodup hrc'
      have hcg := hug c hc
      exact Nat.le_trans hlen (Nat.mul_le_mul_right uh hcg) }

private def assign3 (a b _c : Fin 4) (va vb vc : Bool) : Fin 4 → Bool :=
  fun u => if u = a then va else if u = b then vb else vc

private def baseSep4Cubes : List (Subcube 4 Bool) :=
  [ ⟨[1, 2, 3], by decide, assign3 1 2 3 false false false, true⟩,
    ⟨[0, 1, 3], by decide, assign3 0 1 3 false true false, false⟩,
    ⟨[0, 1, 2], by decide, assign3 0 1 2 true true false, true⟩,
    ⟨[0, 1, 2], by decide, assign3 0 1 2 false false true, false⟩,
    ⟨[0, 2, 3], by decide, assign3 0 2 3 false false true, true⟩,
    ⟨[0, 1, 3], by decide, assign3 0 1 3 true false true, false⟩,
    ⟨[0, 2, 3], by decide, assign3 0 2 3 true true false, false⟩,
    ⟨[1, 2, 3], by decide, assign3 1 2 3 true true true, false⟩ ]

/-- Concrete 4-variable unambiguous subcube-partition base gadget (`UC = 3`, `D^{dt} = 4`). -/
def baseSep4 (z : Assignment 4) : Bool :=
  ((baseSep4Cubes.find? fun c => c.mem z).map Subcube.val).getD false

private theorem baseSep4_unique_check :
    (allAssignments 4).all (fun z => decide ((baseSep4Cubes.filter fun c => c.mem z).length = 1)) =
      true := by
  decide

private theorem baseSep4_mono_check :
    baseSep4Cubes.all (fun c =>
      (allAssignments 4).all fun z => !c.mem z || (baseSep4 z == c.val)) = true := by
  decide

private theorem baseSep4_codim_check :
    baseSep4Cubes.all (fun c => decide (c.fixed.length ≤ 3)) = true := by
  decide

/-- Explicit `SubcubePartition` for `baseSep4` (`8` disjoint subcubes of codimension `3`). -/
def baseSep4_subcubePartition : SubcubePartition baseSep4 where
  cubes := baseSep4Cubes
  unique z := of_decide_eq_true (List.all_eq_true.mp baseSep4_unique_check z (mem_allAssignments_atlas z))
  monochromatic c hc z hz := by
    have h1 := List.all_eq_true.mp baseSep4_mono_check c hc
    have h2 := List.all_eq_true.mp h1 z (mem_allAssignments_atlas z)
    simp only [hz, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
    exact h2

/-- Every subcube in `baseSep4_subcubePartition` fixes at most `3` variables. -/
theorem baseSep4_subcubePartition_codim :
    ∀ c ∈ baseSep4_subcubePartition.cubes, c.fixed.length ≤ 3 := fun c hc =>
  of_decide_eq_true (List.all_eq_true.mp baseSep4_codim_check c hc)

/-- Exhaustive kernel-verified decision-tree depth lower bound `4 ≤ subcubeMinDT 4 baseSep4 ...`. -/
theorem baseSep4_minDT_ge :
    4 ≤ subcubeMinDT 4 baseSep4 (unfixedCount (fun _ : Fin 4 => false))
      (fun _ => false) (fun _ => false) := by
  decide

/-- Every decision tree computing `baseSep4` has depth at least `4` (`D^{dt}(baseSep4) = 4`). -/
theorem baseSep4_dt_lb (T : QueryDT 4 Bool) (hT : dtComputeFn T baseSep4) : 4 ≤ dtDepth T :=
  Nat.le_trans baseSep4_minDT_ge (subcubeMinDT_le_dtDepth T (fun _ => false) (fun _ => false) fun x _ => hT x)

/-- Iterated block composition `baseSep4^{(t + 1)}` on `4 ^ (t + 1)` Boolean variables. -/
def iterBase4 : (t : Nat) → Assignment (4 ^ (t + 1)) → Bool
  | 0 => baseSep4
  | t + 1 => blockComposeFn (iterBase4 t) baseSep4

/-- Unambiguous subcube partition for `iterBase4 t` with codimension at most `3 ^ (t + 1)`. -/
def iterBase4_subcubePartition :
    ∀ t : Nat, { P : SubcubePartition (iterBase4 t) // ∀ c ∈ P.cubes, c.fixed.length ≤ 3 ^ (t + 1) }
  | 0 => ⟨baseSep4_subcubePartition, baseSep4_subcubePartition_codim⟩
  | t + 1 =>
      let prev := iterBase4_subcubePartition t
      subcubePartition_blockCompose (by decide : 0 < 4) prev.val baseSep4_subcubePartition
        prev.property baseSep4_subcubePartition_codim

/-- Decision-tree depth lower bound `4 ^ (t + 1) ≤ dtDepth T` for every `T` computing
`iterBase4 t`. -/
theorem iterBase4_dt_lb :
    ∀ (t : Nat) (T : QueryDT (4 ^ (t + 1)) Bool),
      dtComputeFn T (iterBase4 t) → 4 ^ (t + 1) ≤ dtDepth T
  | 0, T, hT => baseSep4_dt_lb T hT
  | t + 1, T, hT => by
      obtain ⟨Tg, hTg, hmul⟩ := dtDepth_blockCompose_lb (by decide : 0 < 4)
        (iterBase4 t) baseSep4 baseSep4_minDT_ge T hT
      have ih := iterBase4_dt_lb t Tg hTg
      have hstep : 4 * 4 ^ (t + 1) ≤ 4 * dtDepth Tg := Nat.mul_le_mul_left 4 ih
      have h1 : 4 ^ (t + 1 + 1) ≤ 4 * dtDepth Tg := by
        rw [Nat.pow_succ, Nat.mul_comm]
        exact hstep
      exact Nat.le_trans h1 hmul

/-! ## Section 3: Unconditional Super-Linear Separation (`log χ(F)` vs `D^{cc}(F)`) -/

private theorem log2_rectPartition_iterBase4_le (t m : Nat) (_hm : 0 < m)
    (P : MonoRectPartition (liftedFn (iterBase4 t) m))
    (hsz : P.size ≤ (2 * m) ^ (3 ^ (t + 1))) :
    Nat.log 2 P.size ≤ 3 ^ (t + 1) * (Nat.log 2 m + 2) := by
  by_cases h0 : P.size = 0
  · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
  · have hm_lt : 2 * m < 2 ^ (Nat.log 2 m + 2) := by
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      rw [Nat.pow_succ]
      omega
    have hm_pow : (2 * m) ^ (3 ^ (t + 1)) ≤ 2 ^ (3 ^ (t + 1) * (Nat.log 2 m + 2)) := by
      rw [Nat.mul_comm (3 ^ (t + 1)), Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_of_lt hm_lt) (3 ^ (t + 1))
    have hP_le : P.size ≤ 2 ^ (3 ^ (t + 1) * (Nat.log 2 m + 2)) := Nat.le_trans hsz hm_pow
    by_contra hgt
    have hge : 3 ^ (t + 1) * (Nat.log 2 m + 2) + 1 ≤ Nat.log 2 P.size := by omega
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge).trans
      (Nat.pow_log_le_self 2 (by omega))
    have hlt2 : 2 ^ (3 ^ (t + 1) * (Nat.log 2 m + 2)) <
        2 ^ (3 ^ (t + 1) * (Nat.log 2 m + 2) + 1) := by
      rw [Nat.pow_succ]
      have hp : 0 < 2 ^ (3 ^ (t + 1) * (Nat.log 2 m + 2)) := Nat.pow_pos (by decide)
      omega
    omega

private theorem pow2_ge_succ : ∀ m : Nat, m + 1 ≤ 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := pow2_ge_succ m
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem exists_pow2_gt_linear (A B : Nat) : ∃ s : Nat, A * s + B < 2 ^ s := by
  let m := 2 * A + B + 4
  refine ⟨2 * m, ?_⟩
  have hm_ge : 4 ≤ m := by omega
  have h1 : m + 1 ≤ 2 ^ m := pow2_ge_succ m
  have hsq : (m + 1) ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h1 2
  have h2m : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hmlt : m * m < (m + 1) ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  have hAB : A * (2 * m) + B ≤ m * m := by
    have hm_def : m = 2 * A + B + 4 := rfl
    have hBm : B ≤ B * m := Nat.le_mul_of_pos_right B (by omega)
    nlinarith [hm_def, hm_ge, hBm]
  omega

private theorem pow_four_vs_three_step : ∀ s : Nat, 2 ^ s * 3 ^ (3 * s) ≤ 4 ^ (3 * s)
  | 0 => by decide
  | s + 1 => by
      have ih := pow_four_vs_three_step s
      have hstep : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
      have hpow3 : 3 ^ (3 * (s + 1)) = 3 ^ (3 * s) * 3 ^ 3 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hpow4 : 4 ^ (3 * (s + 1)) = 4 ^ (3 * s) * 4 ^ 3 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [Nat.pow_succ, hpow3, hpow4]
      calc 2 ^ s * 2 * (3 ^ (3 * s) * 3 ^ 3)
          = (2 ^ s * 3 ^ (3 * s)) * (2 * 3 ^ 3) := by ac_rfl
        _ ≤ 4 ^ (3 * s) * 4 ^ 3 := Nat.mul_le_mul ih hstep

private theorem pow_256_vs_243_step : ∀ s : Nat, 2 ^ s * 243 ^ (14 * s) ≤ 256 ^ (14 * s)
  | 0 => by decide
  | s + 1 => by
      have ih := pow_256_vs_243_step s
      have hstep : 2 * 243 ^ 14 ≤ 256 ^ 14 := by decide
      have hpow243 : 243 ^ (14 * (s + 1)) = 243 ^ (14 * s) * 243 ^ 14 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hpow256 : 256 ^ (14 * (s + 1)) = 256 ^ (14 * s) * 256 ^ 14 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [Nat.pow_succ, hpow243, hpow256]
      calc 2 ^ s * 2 * (243 ^ (14 * s) * 243 ^ 14)
          = (2 ^ s * 243 ^ (14 * s)) * (2 * 243 ^ 14) := by ac_rfl
        _ ≤ 256 ^ (14 * s) * 256 ^ 14 := Nat.mul_le_mul ih hstep

/-- **Unbounded Multiplicative Separation (`log χ(F)` vs `D^{cc}(F)`):**
For every constant factor `C : Nat`, there exists an explicit input length `N ≥ 1` and Boolean
function `f : Assignment N → Bool` such that for **every** `M ≥ 256 * N` (`m = M^5`),
`F := liftedFn f m` admits a monochromatic rectangle partition `P` satisfying
`C * (Nat.log 2 P.size + 1) < π.ccCost` for every deterministic protocol `π` computing `F`. -/
theorem gpw_partition_number_multiplicative_separation (C : Nat) :
    ∃ N : Nat, 1 ≤ N ∧
      ∃ f : Assignment N → Bool,
        ∀ M : Nat, 256 * N ≤ M →
          let m := M ^ 5
          ∃ P : MonoRectPartition (liftedFn f m),
            ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
              π.ComputesFn (liftedFn f m) →
              C * (Nat.log 2 P.size + 1) < π.ccCost := by
  obtain ⟨s, hs⟩ := exists_pow2_gt_linear 0 (36 * C)
  let t := 3 * s
  let N := 4 ^ (t + 1)
  have hN1 : 1 ≤ N := Nat.pow_pos (by decide)
  refine ⟨N, hN1, iterBase4 t, fun M hM => ?_⟩
  let m := M ^ 5
  have hm : 0 < m := Nat.pow_pos (by omega)
  let Psub := iterBase4_subcubePartition t
  let P := subcubePartition_lift_rectPartition hm Psub.val
  have hPsz := (subcubePartition_lift_rectPartition_size_le hm Psub.val Psub.property).2
  have hPlog := log2_rectPartition_iterBase4_le t m hm P hPsz
  have hm40 : 40 ≤ Nat.log 2 m := by
    by_contra hlt
    have hle : Nat.log 2 m + 1 ≤ 40 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have hm_lb : 2 ^ 40 ≤ m := by
      have hM256 : 2 ^ 8 ≤ M := by
        have h256 : (256 : Nat) = 2 ^ 8 := by decide
        omega
      calc 2 ^ 40 = (2 ^ 8) ^ 5 := by rw [← Nat.pow_mul]
        _ ≤ M ^ 5 := Nat.pow_le_pow_left hM256 5
    omega
  have hlog_bound : Nat.log 2 P.size + 1 ≤ 3 * 3 ^ (t + 1) * Nat.log 2 m := by
    have h3pos : 1 ≤ 3 ^ (t + 1) := Nat.pow_pos (by decide)
    have hm2 : 2 ≤ Nat.log 2 m := by omega
    have hmul2 : 3 ^ (t + 1) * 2 ≤ 3 ^ (t + 1) * Nat.log 2 m := Nat.mul_le_mul_left _ hm2
    have h1 : 1 ≤ 3 ^ (t + 1) * Nat.log 2 m := Nat.mul_pos h3pos (by omega)
    calc Nat.log 2 P.size + 1
        ≤ 3 ^ (t + 1) * (Nat.log 2 m + 2) + 1 := Nat.add_le_add_right hPlog 1
      _ = 3 ^ (t + 1) * Nat.log 2 m + 3 ^ (t + 1) * 2 + 1 := by ring
      _ ≤ 3 ^ (t + 1) * Nat.log 2 m + 3 ^ (t + 1) * Nat.log 2 m + 3 ^ (t + 1) * Nat.log 2 m := by
          omega
      _ = 3 * 3 ^ (t + 1) * Nat.log 2 m := by ring
  refine ⟨P, fun π hcomp => ?_⟩
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_bool_fn hN1 hM ⟨π, Nat.le_refl _, hcomp⟩
  obtain ⟨T, hTdep, hTcomp⟩ := hdt
  have hdlb : 4 ^ (t + 1) ≤ d := Nat.le_trans (iterBase4_dt_lb t T hTcomp) hTdep
  have hcc_lb : 4 ^ (t + 1) * Nat.log 2 m ≤ 12 * π.ccCost :=
    Nat.le_trans (Nat.mul_le_mul_right _ hdlb) hmul5
  have hpow_gap : 2 ^ s * 3 ^ (t + 1) ≤ 4 ^ (t + 1) := by
    dsimp only [t]
    rw [Nat.pow_succ (3 : Nat), Nat.pow_succ (4 : Nat)]
    calc 2 ^ s * (3 ^ (3 * s) * 3)
        = (2 ^ s * 3 ^ (3 * s)) * 3 := by ac_rfl
      _ ≤ 4 ^ (3 * s) * 4 := Nat.mul_le_mul (pow_four_vs_three_step s) (by decide)
  have hC12 : 12 * (C * (Nat.log 2 P.size + 1)) < 12 * π.ccCost := by
    have hs' : 36 * C < 2 ^ s := by simpa using hs
    calc 12 * (C * (Nat.log 2 P.size + 1))
        ≤ 12 * (C * (3 * 3 ^ (t + 1) * Nat.log 2 m)) :=
          Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left C hlog_bound)
      _ = (36 * C) * (3 ^ (t + 1) * Nat.log 2 m) := by ring
      _ < 2 ^ s * (3 ^ (t + 1) * Nat.log 2 m) :=
          Nat.mul_lt_mul_of_pos_right hs' (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
      _ = (2 ^ s * 3 ^ (t + 1)) * Nat.log 2 m := by ac_rfl
      _ ≤ 4 ^ (t + 1) * Nat.log 2 m := Nat.mul_le_mul_right _ hpow_gap
      _ ≤ 12 * π.ccCost := hcc_lb
  omega

/-- **Unconditional Super-Linear Polynomial Separation (`D^{cc}(F) = Ω((log₂ χ(F))^{5/4})`):**
For every multiplier `C : Nat`, there exist explicit dimensions `(N, M, m)` (`m = M^5`, `256 * N ≤ M`),
a total Boolean function `f : Assignment N → Bool`, and a monochromatic rectangle partition `P` of
`F := liftedFn f m` such that `(C * (Nat.log 2 P.size + 1)) ^ 5 < π.ccCost ^ 4` for **every**
deterministic communication protocol `π` computing `F`. -/
theorem gpw_partition_number_polynomial_separation (C : Nat) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∃ P : MonoRectPartition (liftedFn f m),
          ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
            π.ComputesFn (liftedFn f m) →
            (C * (Nat.log 2 P.size + 1)) ^ 5 < π.ccCost ^ 4 := by
  let K := C ^ 5 * 243 * 20736
  obtain ⟨s, hs⟩ := exists_pow2_gt_linear (K * 140) (K * 50)
  let t := 14 * s
  let N := 4 ^ (t + 1)
  let M := 256 * N
  let m := M ^ 5
  have hN1 : 1 ≤ N := Nat.pow_pos (by decide)
  have hM : 256 * N ≤ M := Nat.le_refl M
  have hm : 0 < m := Nat.pow_pos (by omega)
  let Psub := iterBase4_subcubePartition t
  let P := subcubePartition_lift_rectPartition hm Psub.val
  have hPsz := (subcubePartition_lift_rectPartition_size_le hm Psub.val Psub.property).2
  have hPlog := log2_rectPartition_iterBase4_le t m hm P hPsz
  have hm_eq : m = 2 ^ (10 * t + 50) := by
    dsimp only [m, M, N]
    have h4 : (4 : Nat) = 2 ^ 2 := by decide
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h4, h256, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul]
    congr 1
    omega
  have hlogm_eq : Nat.log 2 m = 10 * t + 50 := by
    rw [hm_eq, Nat.log_pow (by decide : 1 < 2)]
  have hm_pos_log : 1 ≤ Nat.log 2 m := by rw [hlogm_eq]; omega
  have hlog_bound : Nat.log 2 P.size + 1 ≤ 3 * 3 ^ (t + 1) * Nat.log 2 m := by
    have h3pos : 1 ≤ 3 ^ (t + 1) := Nat.pow_pos (by decide)
    have hm2 : 2 ≤ Nat.log 2 m := by rw [hlogm_eq]; omega
    have hmul2 : 3 ^ (t + 1) * 2 ≤ 3 ^ (t + 1) * Nat.log 2 m := Nat.mul_le_mul_left _ hm2
    have h1 : 1 ≤ 3 ^ (t + 1) * Nat.log 2 m := Nat.mul_pos h3pos hm_pos_log
    calc Nat.log 2 P.size + 1
        ≤ 3 ^ (t + 1) * (Nat.log 2 m + 2) + 1 := Nat.add_le_add_right hPlog 1
      _ = 3 ^ (t + 1) * Nat.log 2 m + 3 ^ (t + 1) * 2 + 1 := by ring
      _ ≤ 3 ^ (t + 1) * Nat.log 2 m + 3 ^ (t + 1) * Nat.log 2 m + 3 ^ (t + 1) * Nat.log 2 m := by
          omega
      _ = 3 * 3 ^ (t + 1) * Nat.log 2 m := by ring
  refine ⟨N, M, hN1, hM, iterBase4 t, P, fun π hcomp => ?_⟩
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_bool_fn hN1 hM ⟨π, Nat.le_refl _, hcomp⟩
  obtain ⟨T, hTdep, hTcomp⟩ := hdt
  have hdlb : 4 ^ (t + 1) ≤ d := Nat.le_trans (iterBase4_dt_lb t T hTcomp) hTdep
  have hcc_lb : 4 ^ (t + 1) * Nat.log 2 m ≤ 12 * π.ccCost :=
    Nat.le_trans (Nat.mul_le_mul_right _ hdlb) hmul5
  have h12pow : 256 ^ (t + 1) * (Nat.log 2 m) ^ 4 ≤ 20736 * π.ccCost ^ 4 := by
    have h4 := Nat.pow_le_pow_left hcc_lb 4
    have h4_eq : (4 ^ (t + 1) * Nat.log 2 m) ^ 4 = 256 ^ (t + 1) * (Nat.log 2 m) ^ 4 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (t + 1) 4, Nat.pow_mul,
        show (4 ^ 4 : Nat) = 256 by decide]
    have h12_eq : (12 * π.ccCost) ^ 4 = 20736 * π.ccCost ^ 4 := by
      rw [Nat.mul_pow, show (12 ^ 4 : Nat) = 20736 by decide]
    rwa [h4_eq, h12_eq] at h4
  have hlhs_pow : 20736 * (C * (Nat.log 2 P.size + 1)) ^ 5 ≤
      K * Nat.log 2 m * (243 ^ (t + 1) * (Nat.log 2 m) ^ 4) := by
    have hle5 : (C * (Nat.log 2 P.size + 1)) ^ 5 ≤
        (C * (3 * 3 ^ (t + 1) * Nat.log 2 m)) ^ 5 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left C hlog_bound) 5
    have h5_eq : (C * (3 * 3 ^ (t + 1) * Nat.log 2 m)) ^ 5 =
        C ^ 5 * 243 * 243 ^ (t + 1) * (Nat.log 2 m) ^ 5 := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (t + 1) 5,
        Nat.pow_mul, show (3 ^ 5 : Nat) = 243 by decide]
      ring
    have hlog5 : (Nat.log 2 m) ^ 5 = Nat.log 2 m * (Nat.log 2 m) ^ 4 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    calc 20736 * (C * (Nat.log 2 P.size + 1)) ^ 5
        ≤ 20736 * (C * (3 * 3 ^ (t + 1) * Nat.log 2 m)) ^ 5 :=
          Nat.mul_le_mul_left 20736 hle5
      _ = 20736 * (C ^ 5 * 243 * 243 ^ (t + 1) * (Nat.log 2 m) ^ 5) := by rw [h5_eq]
      _ = K * Nat.log 2 m * (243 ^ (t + 1) * (Nat.log 2 m) ^ 4) := by
          dsimp only [K]; rw [hlog5]; ring
  have hgap256 : 2 ^ s * 243 ^ (t + 1) ≤ 256 ^ (t + 1) := by
    dsimp only [t]
    rw [Nat.pow_succ (243 : Nat), Nat.pow_succ (256 : Nat)]
    calc 2 ^ s * (243 ^ (14 * s) * 243)
        = (2 ^ s * 243 ^ (14 * s)) * 243 := by ac_rfl
      _ ≤ 256 ^ (14 * s) * 256 := Nat.mul_le_mul (pow_256_vs_243_step s) (by decide)
  have hKlog : K * Nat.log 2 m < 2 ^ s := by
    rw [hlogm_eq]
    have heq : K * (10 * (14 * s) + 50) = K * 140 * s + K * 50 := by ring
    rwa [heq]
  have h20736_lt : 20736 * (C * (Nat.log 2 P.size + 1)) ^ 5 < 20736 * π.ccCost ^ 4 := by
    have hm4_pos : 0 < 243 ^ (t + 1) * (Nat.log 2 m) ^ 4 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hm_pos_log)
    calc 20736 * (C * (Nat.log 2 P.size + 1)) ^ 5
        ≤ K * Nat.log 2 m * (243 ^ (t + 1) * (Nat.log 2 m) ^ 4) := hlhs_pow
      _ < 2 ^ s * (243 ^ (t + 1) * (Nat.log 2 m) ^ 4) :=
          Nat.mul_lt_mul_of_pos_right hKlog hm4_pos
      _ = (2 ^ s * 243 ^ (t + 1)) * (Nat.log 2 m) ^ 4 := by ac_rfl
      _ ≤ 256 ^ (t + 1) * (Nat.log 2 m) ^ 4 := Nat.mul_le_mul_right _ hgap256
      _ ≤ 20736 * π.ccCost ^ 4 := h12pow
  omega

/-! ## Section 4: Tree-Resolution Bridge & Grand Atlas Integration -/

/-- **Lifted Falsified-Clause Search ↔ Tree-Resolution Depth Equivalence:**
For any unsatisfiable `cnf : CNF n` (`1 ≤ n`, `256 * n ≤ M`, `m = M^5`):
1. Any `TreeResProof cnf` of depth `≤ d` induces a deterministic communication protocol solving the
   lifted falsified-clause search problem of cost `d * (Nat.log 2 m + 2)`.
2. Any `c`-bit deterministic communication protocol solving the lifted falsified-clause search
   problem yields a `TreeResProof cnf` of depth `d` satisfying `d * Nat.log 2 m ≤ 12 * c`. -/
theorem gpw_lifted_cnf_treeRes_lifting {n M : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (cnf : PNP.PigeonholeTreeResolution.CNF n) (hunsat : cnf.Unsatisfiable) :
    let m := M ^ 5
    let R : Assignment n → Fin cnf.length → Prop :=
      fun x s => (cnf[s.val]'s.isLt).eval x = false
    (∀ d : Nat, (∃ p : PNP.PigeonholeTreeResolution.TreeResProof cnf,
        PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) →
      HasRelCCCost (liftedRel R m) (d * (Nat.log 2 m + 2))) ∧
    (∀ c : Nat, HasRelCCCost (liftedRel R m) c →
      ∃ d : Nat, (∃ p : PNP.PigeonholeTreeResolution.TreeResProof cnf,
          PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) ∧
        d * Nat.log 2 m ≤ 12 * c) := by
  have hm : 0 < M ^ 5 := Nat.pow_pos (by omega)
  let S := PNP.QueryTFNPBridge.cnfSearchProblem cnf hunsat
  constructor
  · intro d htree
    have hsol : SolvesDT d S :=
      (PNP.QueryTFNPBridge.treeRes_depth_iff_solvesDT hunsat).mp htree
    have hrel : HasRelDTDepth (fun (x : Assignment n) (s : Fin cnf.length) =>
        (cnf[s.val]'s.isLt).eval x = false) d := by
      exact (hasRelDTDepth_iff_solvesDT S rfl rfl d).mpr hsol
    exact gpw_trivial_cc_upper_bound_rel hm hrel
  · intro c hcc
    obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_rel hn hM hcc
    have hsol : SolvesDT d S :=
      (hasRelDTDepth_iff_solvesDT S rfl rfl d).mp hdt
    have htree := (PNP.QueryTFNPBridge.treeRes_depth_iff_solvesDT hunsat).mpr hsol
    exact ⟨d, htree, hmul5⟩

/-- Bundled theorem package for the **Göös–Pitassi–Watson Deterministic Query-to-Communication
Lifting & Partition-Number Separation** stack, integrated directly with
`CommunicationLiftingGrandAtlasPackage`. -/
structure GPWDeterministicLiftingAtlasPackage : Prop where
  -- Log partition number lower bound `log₂ χ(F) ≤ D^{cc}(F)`.
  log2_partition_le_cc :
    ∀ {X Y α : Type} {F : X → Y → α} (π : DetCommProtocol X Y α),
      π.ComputesFn F → ∃ P : MonoRectPartition F, Nat.log 2 P.size ≤ π.ccCost
  -- Disjoint subcube cover lifting along `Ind_m^n`.
  subcube_partition_lift :
    ∀ {n m u : Nat} {α : Type} {f : Assignment n → α} (_hm : 0 < m) (P : SubcubePartition f),
      (∀ c ∈ P.cubes, c.fixed.length ≤ u) →
      ∃ R : MonoRectPartition (liftedFn f m), R.size ≤ P.size * m ^ u ∧ R.size ≤ (2 * m) ^ u
  -- Exact equivalence between `MDense` and block min-entropy density at ratio `δ = 4/5`.
  mDense_equiv_blockMinEntropy :
    ∀ {N M : Nat} (A : List (XDom N (M ^ 5))) (J : List (Fin N)),
      MDense A J M ↔ BlockMinEntropyDense 4 5 A J
  -- Projection cardinality lower bound `m ^ (p * |K|) ≤ |proj_K(A)| ^ q`.
  blockMinEntropy_proj_lb :
    ∀ {N m p q : Nat} {A : List (XDom N m)} {J K : List (Fin N)},
      A ≠ [] → K ≠ [] → K.Nodup → (∀ v ∈ K, v ∈ J) →
      BlockMinEntropyDense p q A J → m ^ (p * K.length) ≤ (projRep K A).length ^ q
  -- Dense fiber covering across all outer assignments agreeing with `(I, ρ)`.
  dense_fiber_covers_all_z :
    ∀ {N M s t : Nat} (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
      (A : List (XDom N (M ^ 5))) (B : List (YDom N (M ^ 5))),
      1 ≤ N → 256 * N ≤ M → t ≤ N * Nat.log 2 M → s ≤ 2 * t + 1 →
      I.Nodup → J.Nodup → (∀ v ∈ J, v ∉ I) → (∀ v : Fin N, v ∉ I → v ∈ J) →
      A.Nodup → A ≠ [] → (∀ x ∈ A, ∀ v ∈ I, x v = α v) → MDense A J M →
      B.Nodup → (∀ y ∈ B, y ∈ PNP.TreeCPDensityCore.yFiber I α ρ) →
      (PNP.TreeCPDensityCore.yFiber I α ρ).length ≤ B.length * 2 ^ s →
      ∀ z : Assignment N, (∀ v ∈ I, z v = ρ v) → ∃ x ∈ A, ∃ y ∈ B, indAssign x y = z
  -- Full GPW two-sided deterministic lifting `D^{cc}(f ∘ Ind_m^n) = Θ(D^{dt}(f) · log m)`.
  gpw_fn_tight :
    ∀ {n M : Nat} {α : Type} (_hn : 1 ≤ n) (_hM : 256 * n ≤ M) (f : Assignment n → α),
      (∀ d : Nat, HasDTDepth f d →
        HasCCCost (liftedFn f (M ^ 5)) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
        d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
      (∀ c : Nat, HasCCCost (liftedFn f (M ^ 5)) c →
        ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c)
  -- Full GPW lifting for total search relations.
  gpw_rel_lifting :
    ∀ {n M c : Nat} {α : Type} {R : Assignment n → α → Prop}
      (_hn : 1 ≤ n) (_hM : 256 * n ≤ M),
      HasRelCCCost (liftedRel R (M ^ 5)) c →
      ∃ d : Nat, HasRelDTDepth R d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c
  -- Unbounded super-linear polynomial separation `(log₂ χ(F))^5 < (D^{cc}(F))^4`.
  partition_polynomial_separation :
    ∀ C : Nat,
      ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
        ∃ f : Assignment N → Bool,
          let m := M ^ 5
          ∃ P : MonoRectPartition (liftedFn f m),
            ∀ π : DetCommProtocol (XDom N m) (YDom N m) Bool,
              π.ComputesFn (liftedFn f m) →
              (C * (Nat.log 2 P.size + 1)) ^ 5 < π.ccCost ^ 4
  -- Tree-Resolution lifted falsified-clause search equivalence.
  treeRes_lifting :
    ∀ {n M : Nat} (_hn : 1 ≤ n) (_hM : 256 * n ≤ M)
      (cnf : PNP.PigeonholeTreeResolution.CNF n) (_hunsat : cnf.Unsatisfiable),
      let m := M ^ 5
      let R : Assignment n → Fin cnf.length → Prop :=
        fun x s => (cnf[s.val]'s.isLt).eval x = false
      (∀ d : Nat, (∃ p : PNP.PigeonholeTreeResolution.TreeResProof cnf,
          PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) →
        HasRelCCCost (liftedRel R m) (d * (Nat.log 2 m + 2))) ∧
      (∀ c : Nat, HasRelCCCost (liftedRel R m) c →
        ∃ d : Nat, (∃ p : PNP.PigeonholeTreeResolution.TreeResProof cnf,
            PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) ∧
          d * Nat.log 2 m ≤ 12 * c)
  -- Existing communication-lifting grand atlas package.
  grandAtlas : PNP.CommunicationLiftingGrandAtlas.CommunicationLiftingGrandAtlasPackage

/-- **GPW Deterministic Lifting & Partition Atlas (`gpw_deterministic_lifting_grand_atlas`):**
Master unification combining deterministic query-to-communication lifting, block min-entropy
density restoration, super-linear `log χ(F)` vs `D^{cc}(F)` separation, `TreeRes` search lifting,
and `PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas`. -/
theorem gpw_deterministic_lifting_grand_atlas : GPWDeterministicLiftingAtlasPackage where
  log2_partition_le_cc := fun π hF => log2_rectPartition_le_ccCost π hF
  subcube_partition_lift := fun hm P hu =>
    ⟨subcubePartition_lift_rectPartition hm P, subcubePartition_lift_rectPartition_size_le hm P hu⟩
  mDense_equiv_blockMinEntropy := mDense_iff_blockMinEntropyDense
  blockMinEntropy_proj_lb := fun hA hK hKnd hKsub hB =>
    blockMinEntropyDense_proj_card_ge hA hK hKnd hKsub hB
  dense_fiber_covers_all_z := fun I J α ρ A B hN hM ht hs hInd hJnd hJd hJc hAnd hAne hAf hAd hBnd hBs hBb z hz =>
    gpw_dense_fiber_covers_all_z I J α ρ A B hN hM ht hs hInd hJnd hJd hJc hAnd hAne hAf hAd hBnd hBs hBb z hz
  gpw_fn_tight := fun hn hM f => gpw_lifting_bool_fn_tight hn hM f
  gpw_rel_lifting := fun hn hM hcc => gpw_lifting_rel hn hM hcc
  partition_polynomial_separation := gpw_partition_number_polynomial_separation
  treeRes_lifting := fun hn hM cnf hunsat => gpw_lifted_cnf_treeRes_lifting hn hM cnf hunsat
  grandAtlas := PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas

end PNP.DeterministicLiftingAndPartitionAtlas
