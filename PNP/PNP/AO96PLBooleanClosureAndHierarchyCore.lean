/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AO96GapLAndDeterminantEquivCore
import PNP.Cook85NC1ReducibilityCore
import PNP.Cook85DETInNC2AndTaxonomyTheorem
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allender–Ogihara (1996): `det ∈ GapL`, `GapL` Closures, `PL` Boolean Closure, and `PL ⊆ NC²`

Completes the main theorems of Eric Allender & Mitsunori Ogihara, *Relationships among `PL`, `#L`,
and the Determinant*, *RAIRO - Theoretical Informatics and Applications* 30(1):1–21 (1996,
`doi:10.1051/ita/1996300100011`; conference version: *9th IEEE Structure in Complexity Theory
Conference (SCT '94)*, pp. 267–278, `doi:10.1109/sct.1994.315797`):

1. **Mahajan–Vinay Cycle-Cover Bijection and `det ∈ GapL` (`Section 1`):**
   Bijects cycle-cover clow sequences with `Equiv.Perm (Fin n)`, completing
   `clowDAG_pathSum_eq_det : (clowDAG M).pathSum = M.det`, and lifts `clowDAG` via a two-track
   bit-doubling ladder (`bitExpandTemplate`) to prove `det_in_gapL` for signed two's-complement
   integer matrices.

2. **`GapL` Ring, Power, Polynomial-Sum/Product, and Magnitude Closures (`Section 2`):**
   Establishes closure of `GapL` under constants, polynomial powers of two, addition, negation,
   subtraction, multiplication, fixed powers, finite and polynomial-length uniform sums and
   products, and polynomial-bit magnitude bounds (`|f n x| < 2 ^ B n`).

3. **Exact Counting Logspace Inclusion Chain (`Section 3`):**
   Proves `NL ⊆ co-C=L`, `co-NL ⊆ C=L`, `C=L ⊆ PL`, `co-C=L ⊆ PL`, closure of `C=L` under
   conjunction and disjunction, and closure of `PL` under complementation.

4. **Pure-`ℤ` Beigel–Reingold–Spielman Sign Approximation and `PL` Boolean Closure (`Section 4`):**
   Formalizes the degree-`3(m + 1)` pure-integer Newman sign-approximation polynomial over `ℤ`
   (without floating-point or real analysis), proves exact sign separation on `[-2^m, 2^m] \ {0}`,
   lifts it into `GapL`, and deduces closure of `PL` under intersection, union, and arbitrary
   constant-arity Boolean truth-table combinations (`ao96_PL_closed_under_const_btt`).

5. **Parallel `NC²` Inclusion (`Section 5`):**
   Constructs the sink-self-loop adjacency matrix `SignedDAG.sinkLoopMatrix`, compiles its `V`-th
   power via balanced binary-tree matrix multiplication over `ZMod (2 ^ (V + 2))`, and proves
   `GapL ⊆ NC²` and `NL ⊆ C=L ∪ co-C=L ⊆ PL ⊆ NC²` (`ao96_gapL_and_PL_in_NC2`).
-/

namespace PNP.AO96PLBooleanClosureAndHierarchy

open scoped BigOperators
open Matrix
open PNP.AO96GapLAndDeterminantEquiv
open PNP.Cook85NC1Reducibility
open PNP.Cook85DETInNC2AndTaxonomy

/-! ## Section 1: Mahajan–Vinay Cycle-Cover Bijection (`clowDAG_pathSum_eq_det`) & `det ∈ GapL` -/

/-- Cyclic permutation induced by a list of vertices: `a :: b :: r` maps `a ↦ b`, ..., `last ↦ a`,
fixing all vertices outside the list (when the list is duplicate-free). -/
def cyclePerm {n : ℕ} : List (Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | [_] => 1
  | a :: b :: r => Equiv.swap a b * cyclePerm (b :: r)

/-- `cyclePerm l` fixes every vertex not appearing in `l`. -/
theorem cyclePerm_apply_of_notMem {n : ℕ} {l : List (Fin n)} {x : Fin n} (hx : x ∉ l) :
    cyclePerm l x = x := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b r =>
          have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
          have hxb : x ≠ b := fun h => hx (List.mem_cons_of_mem a (h ▸ List.mem_cons_self))
          have hxr : x ∉ b :: r := fun h => hx (List.mem_cons_of_mem a h)
          dsimp only [cyclePerm]
          rw [Equiv.Perm.mul_apply, ih hxr, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- `cyclePerm l` maps elements of `l` into `l`. -/
theorem cyclePerm_mem_of_mem {n : ℕ} {l : List (Fin n)} {x : Fin n} (hx : x ∈ l) :
    cyclePerm l x ∈ l := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
      cases rest with
      | nil => simpa [cyclePerm] using hx
      | cons b r =>
          dsimp only [cyclePerm]
          rw [Equiv.Perm.mul_apply]
          by_cases hxr : x ∈ b :: r
          · have hmem := ih hxr
            by_cases h1 : cyclePerm (b :: r) x = a
            · rw [h1, Equiv.swap_apply_left]; exact List.mem_cons_of_mem a List.mem_cons_self
            · by_cases h2 : cyclePerm (b :: r) x = b
              · rw [h2, Equiv.swap_apply_right]; exact List.mem_cons_self
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
                exact List.mem_cons_of_mem a hmem
          · have hxa : x = a := by
              rcases List.mem_cons.mp hx with rfl | h
              · rfl
              · exact absurd h hxr
            subst hxa
            rw [cyclePerm_apply_of_notMem hxr, Equiv.swap_apply_left]
            exact List.mem_cons_of_mem x List.mem_cons_self

/-- For a nodup list `a :: b :: r`, `cyclePerm (a :: b :: r) a = b`. -/
theorem cyclePerm_apply_head {n : ℕ} {a b : Fin n} {r : List (Fin n)}
    (hnd : (a :: b :: r).Nodup) :
    cyclePerm (a :: b :: r) a = b := by
  have han : a ∉ b :: r := (List.nodup_cons.mp hnd).1
  dsimp only [cyclePerm]
  rw [Equiv.Perm.mul_apply, cyclePerm_apply_of_notMem han, Equiv.swap_apply_left]

/-- `walkEnd h t` belongs to `h :: t`. -/
theorem walkEnd_mem {n : ℕ} (h : Fin n) (t : List (Fin n)) : walkEnd h t ∈ h :: t := by
  induction t generalizing h with
  | nil => simp [walkEnd]
  | cons v vs ih => exact List.mem_cons_of_mem h (ih v)

/-- For a nodup list `h :: t`, `cyclePerm (h :: t)` sends `walkEnd h t` back to `h`. -/
theorem cyclePerm_apply_walkEnd {n : ℕ} (h : Fin n) (t : List (Fin n)) :
    cyclePerm (h :: t) (walkEnd h t) = h := by
  induction t generalizing h with
  | nil => rfl
  | cons b r ih =>
      dsimp only [walkEnd, cyclePerm]
      rw [Equiv.Perm.mul_apply, ih b, Equiv.swap_apply_right]

/-- `walkProd M h t` equals the product of `M x (cyclePerm (h :: t) x)` over all vertices of `h :: t`
except `walkEnd h t`. -/
theorem walkProd_eq_prod_erase {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : Fin n)
    (t : List (Fin n)) (hnd : (h :: t).Nodup) :
    walkProd M h t =
      ∏ x ∈ (h :: t).toFinset.erase (walkEnd h t), M x (cyclePerm (h :: t) x) := by
  induction t generalizing h with
  | nil =>
      simp [walkProd, walkEnd]
  | cons b r ih =>
      have hnd_cons := List.nodup_cons.mp hnd
      have hnot : h ∉ b :: r := hnd_cons.1
      have hnd_br : (b :: r).Nodup := hnd_cons.2
      have hwe_mem : walkEnd b r ∈ b :: r := walkEnd_mem b r
      have hne_we : h ≠ walkEnd b r := fun heq => hnot (heq ▸ hwe_mem)
      have hfin : (h :: b :: r).toFinset.erase (walkEnd b r) =
          insert h ((b :: r).toFinset.erase (walkEnd b r)) := by
        ext x
        simp only [Finset.mem_erase, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hxne, rfl | hxmem⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxne, hxmem⟩
        · rintro (rfl | ⟨hxne, hxmem⟩)
          · exact ⟨hne_we, Or.inl rfl⟩
          · exact ⟨hxne, Or.inr hxmem⟩
      have hh_not : h ∉ (b :: r).toFinset.erase (walkEnd b r) := by
        simp only [Finset.mem_erase, List.mem_toFinset, not_and]
        intro _; exact hnot
      dsimp only [walkProd, walkEnd]
      rw [hfin, Finset.prod_insert hh_not, cyclePerm_apply_head hnd, ih b hnd_br]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Finset.mem_erase, List.mem_toFinset] at hx
      have hmem_img : cyclePerm (b :: r) x ∈ b :: r := cyclePerm_mem_of_mem hx.2
      have hne_h : cyclePerm (b :: r) x ≠ h := fun heq => hnot (heq ▸ hmem_img)
      have hne_b : cyclePerm (b :: r) x ≠ b := by
        intro heq
        have hwe := cyclePerm_apply_walkEnd b r
        exact hx.1 ((cyclePerm (b :: r)).injective (heq.trans hwe.symm))
      dsimp only [cyclePerm]
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_h hne_b]

/-- For a nodup list `h :: t`, `cycleProd M (h :: t)` equals
`∏ x ∈ (h :: t).toFinset, M x (cyclePerm (h :: t) x)`. -/
theorem cycleProd_eq_prod_cyclePerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (h : Fin n)
    (t : List (Fin n)) (hnd : (h :: t).Nodup) :
    cycleProd M (h :: t) = ∏ x ∈ (h :: t).toFinset, M x (cyclePerm (h :: t) x) := by
  have hmem : walkEnd h t ∈ (h :: t).toFinset := List.mem_toFinset.mpr (walkEnd_mem h t)
  have hprod := Finset.mul_prod_erase (h :: t).toFinset (fun x => M x (cyclePerm (h :: t) x)) hmem
  rw [cyclePerm_apply_walkEnd h t] at hprod
  dsimp only [cycleProd]
  rw [walkProd_append, walkProd, walkProd, mul_one, walkProd_eq_prod_erase M h t hnd, mul_comm,
    hprod]

/-- The sign of `cyclePerm (h :: t)` for a nodup list `h :: t` is `(-1) ^ t.length`. -/
theorem cyclePerm_sign {n : ℕ} (h : Fin n) (t : List (Fin n)) (hnd : (h :: t).Nodup) :
    (Equiv.Perm.sign (cyclePerm (h :: t)) : ℤ) = (-1 : ℤ) ^ t.length := by
  induction t generalizing h with
  | nil => simp [cyclePerm]
  | cons b r ih =>
      have hnd_cons := List.nodup_cons.mp hnd
      have hne : h ≠ b := fun heq => hnd_cons.1 (heq ▸ List.mem_cons_self)
      dsimp only [cyclePerm]
      rw [map_mul, Units.val_mul, Equiv.Perm.sign_swap hne, ih b hnd_cons.2,
        List.length_cons, pow_succ']
      norm_cast

/-- Iterating `σ` starting from `h` recovers every element of a nodup cycle `h :: t` whenever `σ`
agrees with `cyclePerm (h :: t)` on `h :: t`. -/
theorem cyclePerm_iterate_spec {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n) (t : List (Fin n))
    (hnd : (h :: t).Nodup) (hagree : ∀ x ∈ h :: t, σ x = cyclePerm (h :: t) x) :
    (∀ k (hk : k < (h :: t).length), (σ ^ k) h = (h :: t).get ⟨k, hk⟩) ∧
    (σ ^ (t.length + 1)) h = h := by
  have hstep_idx : ∀ k (hk : k + 1 < (h :: t).length),
      cyclePerm (h :: t) ((h :: t).get ⟨k, by omega⟩) = (h :: t).get ⟨k + 1, hk⟩ := by
    clear hagree σ
    induction t generalizing h with
    | nil => intro k hk; simp at hk
    | cons b r ih =>
        intro k hk
        cases k with
        | zero =>
            simpa using cyclePerm_apply_head hnd
        | succ k' =>
            have hnd_cons := List.nodup_cons.mp hnd
            have hlt' : k' + 1 < (b :: r).length := by simp at hk ⊢; omega
            have hrec := ih b hnd_cons.2 k' hlt'
            have hmem : (b :: r).get ⟨k' + 1, hlt'⟩ ∈ b :: r := List.get_mem _ _
            have hne_h : (b :: r).get ⟨k' + 1, hlt'⟩ ≠ h := fun heq => hnd_cons.1 (heq ▸ hmem)
            have hne_b : (b :: r).get ⟨k' + 1, hlt'⟩ ≠ b := by
              intro heq
              have h0 : (b :: r).get ⟨0, by simp⟩ = b := rfl
              have hfin : (⟨k' + 1, hlt'⟩ : Fin (b :: r).length) = ⟨0, by simp⟩ :=
                (List.Nodup.get_inj_iff hnd_cons.2).mp (heq.trans h0.symm)
              have hval := congrArg Fin.val hfin
              dsimp only at hval; omega
            change cyclePerm (h :: b :: r) ((b :: r).get ⟨k', by omega⟩) =
              (b :: r).get ⟨k' + 1, hlt'⟩
            dsimp only [cyclePerm]
            rw [Equiv.Perm.mul_apply, hrec, Equiv.swap_apply_of_ne_of_ne hne_h hne_b]
  have hwalk_last : ∀ (a : Fin n) (r : List (Fin n)),
      walkEnd a r = (a :: r).get ⟨r.length, by simp⟩ := by
    intro a r
    induction r generalizing a with
    | nil => rfl
    | cons c cs ih => simpa [walkEnd] using ih c
  have hiter : ∀ k (hk : k < (h :: t).length), (σ ^ k) h = (h :: t).get ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hk0 : k < (h :: t).length := by omega
        rw [pow_succ', Equiv.Perm.mul_apply, ih hk0,
          hagree _ (List.get_mem _ _), hstep_idx k hk]
  refine ⟨hiter, ?_⟩
  have hlen : t.length < (h :: t).length := by simp
  rw [pow_succ', Equiv.Perm.mul_apply, hiter t.length hlen,
    hagree _ (List.get_mem _ _), ← hwalk_last h t, cyclePerm_apply_walkEnd]

/-- Product of cycle permutations for a list of clows. -/
def clowListPerm {n : ℕ} (L : List (Clow n)) : Equiv.Perm (Fin n) :=
  (L.map (fun c => cyclePerm c.verts)).prod

/-- Cons equation for `clowListPerm`. -/
theorem clowListPerm_cons {n : ℕ} (c : Clow n) (rest : List (Clow n)) :
    clowListPerm (c :: rest) = cyclePerm c.verts * clowListPerm rest := rfl

/-- `clowListPerm L` fixes every vertex outside `L.flatMap Clow.verts`. -/
theorem clowListPerm_apply_of_notMem {n : ℕ} {L : List (Clow n)} {x : Fin n}
    (hx : x ∉ L.flatMap Clow.verts) :
    clowListPerm L x = x := by
  induction L with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.flatMap_cons, List.mem_append, not_or] at hx
      rw [clowListPerm_cons, Equiv.Perm.mul_apply, ih hx.2,
        cyclePerm_apply_of_notMem hx.1]

/-- For a vertex-disjoint clow list `L`, `clowListPerm L` agrees with `cyclePerm c.verts` on every
vertex `x ∈ c.verts` for each `c ∈ L`. -/
theorem clowListPerm_apply_of_mem {n : ℕ} {L : List (Clow n)}
    (hnd : (L.flatMap Clow.verts).Nodup) {c : Clow n} (hc : c ∈ L) {x : Fin n} (hx : x ∈ c.verts) :
    clowListPerm L x = cyclePerm c.verts x := by
  induction L with
  | nil => simp at hc
  | cons d rest ih =>
      have hnd_app := List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)
      rw [clowListPerm_cons, Equiv.Perm.mul_apply]
      rcases List.mem_cons.mp hc with rfl | hcr
      · have hx_not : x ∉ rest.flatMap Clow.verts := fun hr => hnd_app.2.2 x hx x hr rfl
        rw [clowListPerm_apply_of_notMem hx_not]
      · have hrec := ih hnd_app.2.1 hcr
        rw [hrec]
        have himg_in : cyclePerm c.verts x ∈ rest.flatMap Clow.verts :=
          List.mem_flatMap.mpr ⟨c, hcr, cyclePerm_mem_of_mem hx⟩
        have himg_not : cyclePerm c.verts x ∉ d.verts :=
          fun hd => hnd_app.2.2 _ hd _ himg_in rfl
        rw [cyclePerm_apply_of_notMem himg_not]

/-- Sign of `clowListPerm L` for a vertex-disjoint clow list `L`. -/
theorem clowListPerm_sign {n : ℕ} {L : List (Clow n)} (hnd : (L.flatMap Clow.verts).Nodup) :
    (Equiv.Perm.sign (clowListPerm L) : ℤ) = (-1 : ℤ) ^ ((L.map Clow.len).sum - L.length) := by
  induction L with
  | nil => simp [clowListPerm]
  | cons c rest ih =>
      have hnd_app := List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)
      have hle : rest.length ≤ (rest.map Clow.len).sum := by
        clear ih hnd hnd_app
        induction rest with
        | nil => simp
        | cons d ds ih' => simp only [List.length_cons, List.map_cons, List.sum_cons, Clow.len]; omega
      rw [clowListPerm_cons, map_mul, Units.val_mul, Clow.verts,
        cyclePerm_sign c.head c.tail hnd_app.1, ih hnd_app.2.1, ← pow_add]
      congr 1
      simp only [List.map_cons, List.sum_cons, List.length_cons, Clow.len]
      omega

/-- Product of matrix weights over all vertices in a disjoint clow list `L` equals
`(L.map (Clow.weight M)).prod`. -/
theorem clowListPerm_prod_weight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {L : List (Clow n)}
    (hnd : (L.flatMap Clow.verts).Nodup) :
    (∏ x ∈ (L.flatMap Clow.verts).toFinset, M x (clowListPerm L x)) =
      (L.map (Clow.weight M)).prod := by
  induction L with
  | nil => simp
  | cons c rest ih =>
      have hnd_app := List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd)
      have hdisj : Disjoint c.verts.toFinset (rest.flatMap Clow.verts).toFinset := by
        rw [Finset.disjoint_left]
        intro x hxc hxr
        exact hnd_app.2.2 x (List.mem_toFinset.mp hxc) x (List.mem_toFinset.mp hxr) rfl
      have hunion : ((c :: rest).flatMap Clow.verts).toFinset =
          c.verts.toFinset ∪ (rest.flatMap Clow.verts).toFinset := by
        ext x; simp [List.flatMap_cons]
      rw [hunion, Finset.prod_union hdisj, List.map_cons, List.prod_cons]
      congr 1
      · rw [Clow.weight, Clow.verts, cycleProd_eq_prod_cyclePerm M c.head c.tail hnd_app.1]
        refine Finset.prod_congr rfl fun x hx => ?_
        rw [clowListPerm_apply_of_mem hnd List.mem_cons_self (List.mem_toFinset.mp hx), Clow.verts]
      · rw [← ih hnd_app.2.1]
        refine Finset.prod_congr rfl fun x hx => ?_
        obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
        rw [clowListPerm_apply_of_mem hnd (List.mem_cons_of_mem c hd) hxd,
          clowListPerm_apply_of_mem hnd_app.2.1 hd hxd]

/-- For a cycle-cover `ClowSeq`, every vertex in `Fin n` appears in `cs.clows.flatMap Clow.verts`. -/
theorem cycleCover_toFinset_eq_univ {n : ℕ} (cs : ClowSeq n) (hcc : cs.IsCycleCover) :
    (cs.clows.flatMap Clow.verts).toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup hcc, Fintype.card_fin]
  have hlen : ∀ L : List (Clow n), (L.flatMap Clow.verts).length = (L.map Clow.len).sum := by
    intro L
    induction L with
    | nil => simp
    | cons c rest ih => simp [List.flatMap_cons, Clow.verts, Clow.len, ih]; omega
  rw [hlen, cs.hLen]

/-- On every cycle cover `cs`, `cs.signedWeight M` matches the Leibniz determinant term of
`clowListPerm cs.clows`. -/
theorem cycleCover_signedWeight_eq_det_term {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (cs : ClowSeq n) (hcc : cs.IsCycleCover) :
    cs.signedWeight M =
      (Equiv.Perm.sign (clowListPerm cs.clows) : ℤ) *
        ∏ x : Fin n, M x (clowListPerm cs.clows x) := by
  unfold ClowSeq.signedWeight
  rw [clowListPerm_sign hcc, cs.hLen, ← clowListPerm_prod_weight M hcc,
    cycleCover_toFinset_eq_univ cs hcc]

/-- Uniqueness of canonical cycle decomposition: two disjoint, strictly head-ordered clow lists
covering the same vertex set and inducing the same permutation are identical. -/
theorem clowList_eq_of_perm_eq {n : ℕ} :
    ∀ (L₁ L₂ : List (Clow n)),
      (L₁.map Clow.head).Pairwise (· < ·) →
      (L₂.map Clow.head).Pairwise (· < ·) →
      (L₁.flatMap Clow.verts).Nodup →
      (L₂.flatMap Clow.verts).Nodup →
      (L₁.flatMap Clow.verts).toFinset = (L₂.flatMap Clow.verts).toFinset →
      clowListPerm L₁ = clowListPerm L₂ →
      L₁ = L₂
  | [], [], _, _, _, _, _, _ => rfl
  | [], c₂ :: r₂, _, _, _, _, hset, _ => by
      have : c₂.head ∈ (([ ] : List (Clow n)).flatMap Clow.verts).toFinset := by
        rw [hset]; simp [Clow.verts]
      simp at this
  | c₁ :: r₁, [], _, _, _, _, hset, _ => by
      have : c₁.head ∈ (([ ] : List (Clow n)).flatMap Clow.verts).toFinset := by
        rw [← hset]; simp [Clow.verts]
      simp at this
  | c₁ :: r₁, c₂ :: r₂, hpw₁, hpw₂, hnd₁, hnd₂, hset, hperm => by
      have hmin : ∀ (c : Clow n) (r : List (Clow n)),
          ((c :: r).map Clow.head).Pairwise (· < ·) →
          ∀ x ∈ ((c :: r).flatMap Clow.verts).toFinset, c.head ≤ x := by
        intro c r hpw x hx
        rw [List.map_cons, List.pairwise_cons] at hpw
        have hx' := List.mem_toFinset.mp hx
        rw [List.flatMap_cons, List.mem_append] at hx'
        rcases hx' with hxc | hxr
        · exact c.head_le_of_mem hxc
        · obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.mp hxr
          exact le_trans (le_of_lt (hpw.1 d.head (List.mem_map.mpr ⟨d, hd, rfl⟩)))
            (d.head_le_of_mem hxd)
      have hc1_in : c₁.head ∈ ((c₂ :: r₂).flatMap Clow.verts).toFinset := by
        rw [← hset]; simp [Clow.verts]
      have hc2_in : c₂.head ∈ ((c₁ :: r₁).flatMap Clow.verts).toFinset := by
        rw [hset]; simp [Clow.verts]
      have hhead : c₁.head = c₂.head :=
        le_antisymm (hmin c₁ r₁ hpw₁ c₂.head hc2_in) (hmin c₂ r₂ hpw₂ c₁.head hc1_in)
      have hnd1_app := List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd₁)
      have hnd2_app := List.nodup_append.mp (by simpa [List.flatMap_cons] using hnd₂)
      set σ := clowListPerm (c₁ :: r₁)
      have hspec1 := cyclePerm_iterate_spec σ c₁.head c₁.tail hnd1_app.1 (fun x hx =>
        clowListPerm_apply_of_mem hnd₁ List.mem_cons_self hx)
      have hspec2 := cyclePerm_iterate_spec σ c₂.head c₂.tail hnd2_app.1 (fun x hx => by
        rw [hperm]; exact clowListPerm_apply_of_mem hnd₂ List.mem_cons_self hx)
      have hlen_eq : c₁.tail.length = c₂.tail.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hk : c₁.tail.length + 1 < (c₂.head :: c₂.tail).length := by simp; omega
          have h1 := hspec1.2
          have h2 := hspec2.1 (c₁.tail.length + 1) hk
          have h2' : (c₂.head :: c₂.tail).get ⟨c₁.tail.length + 1, hk⟩ = c₂.head := by
            rw [← h2, ← hhead, h1]
          have h0 : (c₂.head :: c₂.tail).get ⟨0, by simp⟩ = c₂.head := rfl
          have hinj : (⟨c₁.tail.length + 1, hk⟩ : Fin (c₂.head :: c₂.tail).length) =
              ⟨0, by simp⟩ := (List.Nodup.get_inj_iff hnd2_app.1).mp (h2'.trans h0.symm)
          have hval := congrArg Fin.val hinj
          dsimp only at hval; omega
        · have hk : c₂.tail.length + 1 < (c₁.head :: c₁.tail).length := by simp; omega
          have h2 := hspec2.2
          have h1 := hspec1.1 (c₂.tail.length + 1) hk
          have h1' : (c₁.head :: c₁.tail).get ⟨c₂.tail.length + 1, hk⟩ = c₁.head := by
            rw [← h1, hhead, h2]
          have h0 : (c₁.head :: c₁.tail).get ⟨0, by simp⟩ = c₁.head := rfl
          have hinj : (⟨c₂.tail.length + 1, hk⟩ : Fin (c₁.head :: c₁.tail).length) =
              ⟨0, by simp⟩ := (List.Nodup.get_inj_iff hnd1_app.1).mp (h1'.trans h0.symm)
          have hval := congrArg Fin.val hinj
          dsimp only at hval; omega
      have hverts_eq : c₁.verts = c₂.verts := by
        change c₁.head :: c₁.tail = c₂.head :: c₂.tail
        apply List.ext_get (by simp [hlen_eq])
        intro k hk1 hk2
        rw [← hspec1.1 k hk1, hhead, ← hspec2.1 k hk2]
      have hc_eq : c₁ = c₂ :=
        Clow.ext hhead (List.cons.inj hverts_eq).2
      subst hc_eq
      have hperm_r : clowListPerm r₁ = clowListPerm r₂ := by
        have hperm' : clowListPerm (c₁ :: r₁) = clowListPerm (c₁ :: r₂) := hperm
        rw [clowListPerm_cons, clowListPerm_cons] at hperm'
        exact mul_left_cancel hperm'
      have hset_r : (r₁.flatMap Clow.verts).toFinset = (r₂.flatMap Clow.verts).toFinset := by
        ext x
        have hmem_iff := Finset.ext_iff.mp hset x
        simp only [List.flatMap_cons, List.toFinset_append, Finset.mem_union,
          List.mem_toFinset] at hmem_iff ⊢
        by_cases hxc : x ∈ c₁.verts
        · constructor
          · intro hxr; exact absurd rfl (hnd1_app.2.2 x hxc x hxr)
          · intro hxr; exact absurd rfl (hnd2_app.2.2 x hxc x hxr)
        · tauto
      have hr_eq := clowList_eq_of_perm_eq r₁ r₂
        (List.pairwise_cons.mp (by simpa using hpw₁)).2
        (List.pairwise_cons.mp (by simpa using hpw₂)).2
        hnd1_app.2.1 hnd2_app.2.1 hset_r hperm_r
      rw [hr_eq]

/-- Every `σ`-invariant subset `S : Finset (Fin n)` decomposes into a canonical disjoint,
strictly head-ordered clow list whose cycle permutations match `σ` on `S`. -/
theorem orbitDecomp_exists {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → (∀ x ∈ S, σ x ∈ S) →
      ∃ L : List (Clow n),
        (L.map Clow.head).Pairwise (· < ·) ∧
        (L.flatMap Clow.verts).Nodup ∧
        (L.flatMap Clow.verts).toFinset = S ∧
        (∀ c ∈ L, ∀ x ∈ c.verts, σ x = cyclePerm c.verts x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro S hcard hinv
      by_cases hS : S.Nonempty
      · set h : Fin n := S.min' hS
        have hhS : h ∈ S := Finset.min'_mem S hS
        have hpow_in : ∀ m : ℕ, (σ ^ m) h ∈ S := by
          intro m
          induction m with
          | zero => simpa using hhS
          | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply]; exact hinv _ ihm
        have hex : ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) h = h := by
          have hcard_lt : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
          obtain ⟨i, j, hij, heq⟩ :=
            Fintype.exists_ne_map_eq_of_card_lt (fun m : Fin (n + 1) => (σ ^ m.val) h) hcard_lt
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · refine ⟨j.val - i.val, by omega, ?_⟩
            apply (σ ^ i.val).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
            exact heq.symm
          · refine ⟨i.val - j.val, by omega, ?_⟩
            apply (σ ^ j.val).injective
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
            exact heq
        classical
        set p := Nat.find hex
        have hp_spec : 1 ≤ p ∧ (σ ^ p) h = h := Nat.find_spec hex
        have hp_min : ∀ m, 1 ≤ m → m < p → (σ ^ m) h ≠ h := by
          intro m hm1 hmp heq
          exact Nat.find_min hex hmp ⟨hm1, heq⟩
        let t : List (Fin n) := (List.range (p - 1)).map (fun i => (σ ^ (i + 1)) h)
        have hverts_eq : h :: t = (List.range p).map (fun i => (σ ^ i) h) := by
          have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp_spec.1).symm
          conv_rhs => rw [hp_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
          rfl
        have htail_gt : ∀ v ∈ t, h < v := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
          rw [List.mem_range] at hi
          have hle := Finset.min'_le S _ (hpow_in (i + 1))
          exact lt_of_le_of_ne hle (Ne.symm (hp_min (i + 1) (by omega) (by omega)))
        let c : Clow n := ⟨h, t, htail_gt⟩
        have hc_nd : c.verts.Nodup := by
          change (h :: t).Nodup
          rw [hverts_eq]
          refine List.Nodup.map_on ?_ List.nodup_range
          intro i hi j hj heq
          rw [List.mem_range] at hi hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hback : (σ ^ (j - i)) h = h := by
              apply (σ ^ i).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
              exact heq.symm
            exact hp_min (j - i) (by omega) (by omega) hback
          · have hback : (σ ^ (i - j)) h = h := by
              apply (σ ^ j).injective
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
              exact heq
            exact hp_min (i - j) (by omega) (by omega) hback
        have hc_agree : ∀ x ∈ c.verts, σ x = cyclePerm c.verts x := by
          have hstep : ∀ (a : Fin n) (r : List (Fin n)), (a :: r).Nodup →
              (∀ idx (hidx : idx + 1 < (a :: r).length),
                σ ((a :: r).get ⟨idx, by omega⟩) = (a :: r).get ⟨idx + 1, hidx⟩) →
              σ (walkEnd a r) = a →
              ∀ x ∈ a :: r, σ x = cyclePerm (a :: r) x := by
            intro a r hnd_ar hsteps hlast x hx
            obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hx
            by_cases hlt : idx.val + 1 < (a :: r).length
            · rw [hsteps idx.val hlt]
              clear hsteps hlast hx
              rcases idx with ⟨k, hk⟩
              induction r generalizing a k with
              | nil => simp at hlt
              | cons b rs ihr =>
                  cases k with
                  | zero => simpa using (cyclePerm_apply_head hnd_ar).symm
                  | succ j =>
                      have hnd_c := List.nodup_cons.mp hnd_ar
                      have hlt' : j + 1 < (b :: rs).length := by simp at hlt ⊢; omega
                      have hrec := ihr b hnd_c.2 j (by omega) hlt'
                      have hmem_img : (b :: rs).get ⟨j + 1, hlt'⟩ ∈ b :: rs := List.get_mem _ _
                      have hne_a : (b :: rs).get ⟨j + 1, hlt'⟩ ≠ a := fun he => hnd_c.1 (he ▸ hmem_img)
                      have hne_b : (b :: rs).get ⟨j + 1, hlt'⟩ ≠ b := by
                        intro he
                        have h0 : (b :: rs).get ⟨0, by simp⟩ = b := rfl
                        have hinj : (⟨j + 1, hlt'⟩ : Fin (b :: rs).length) = ⟨0, by simp⟩ :=
                          (List.Nodup.get_inj_iff hnd_c.2).mp (he.trans h0.symm)
                        have hval := congrArg Fin.val hinj
                        dsimp only at hval; omega
                      change (b :: rs).get ⟨j + 1, hlt'⟩ =
                        cyclePerm (a :: b :: rs) ((b :: rs).get ⟨j, by omega⟩)
                      dsimp only [cyclePerm]
                      rw [Equiv.Perm.mul_apply, ← hrec, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
            · have hidx_eq : idx.val = r.length := by have := idx.isLt; simp at this hlt; omega
              have hwe : walkEnd a r = (a :: r).get ⟨r.length, by simp⟩ := by
                clear hsteps hlast hnd_ar hlt hidx_eq
                induction r generalizing a with
                | nil => rfl
                | cons b rs ihr => simpa [walkEnd] using ihr b
              have hidx_fin : idx = ⟨r.length, by simp⟩ := Fin.ext hidx_eq
              rw [hidx_fin, ← hwe, hlast, cyclePerm_apply_walkEnd]
          have hget : ∀ m (hm : m < (h :: t).length), (h :: t).get ⟨m, hm⟩ = (σ ^ m) h := by
            intro m hm
            rw [List.get_eq_getElem]
            simp only [hverts_eq, List.getElem_map, List.getElem_range]
          refine hstep h t hc_nd ?_ ?_
          · intro idx hidx
            rw [hget idx (by omega), hget (idx + 1) hidx, pow_succ', Equiv.Perm.mul_apply]
          · have hwe_all : ∀ (a : Fin n) (r : List (Fin n)),
                walkEnd a r = (a :: r).get ⟨r.length, by simp⟩ := by
              intro a r
              induction r generalizing a with
              | nil => rfl
              | cons b rs ihr => simpa [walkEnd] using ihr b
            have htlen : t.length = p - 1 := by simp [t]
            rw [hwe_all h t, hget t.length (by simp), htlen, ← Equiv.Perm.mul_apply, ← pow_succ',
              Nat.sub_add_cancel hp_spec.1, hp_spec.2]
        have hc_sub : c.verts.toFinset ⊆ S := by
          intro x hx
          have hmem : x ∈ (List.range p).map (fun i => (σ ^ i) h) := by
            rw [← hverts_eq]; exact List.mem_toFinset.mp hx
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
          exact hpow_in i
        set S' := S \ c.verts.toFinset
        have hS'_inv : ∀ x ∈ S', σ x ∈ S' := by
          intro x hx
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hinv x hx.1, fun hmem => ?_⟩
          have hmem_c : σ x ∈ c.verts := List.mem_toFinset.mp hmem
          have hpre_mem : (cyclePerm c.verts)⁻¹ (σ x) ∈ c.verts := by
            by_contra hnot
            have hfix := cyclePerm_apply_of_notMem hnot
            have heq : (cyclePerm c.verts) ((cyclePerm c.verts)⁻¹ (σ x)) =
                (cyclePerm c.verts)⁻¹ (σ x) := hfix
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at heq
            exact hnot (heq ▸ hmem_c)
          have hsig := hc_agree _ hpre_mem
          conv_rhs at hsig => rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have hx_eq : x = (cyclePerm c.verts)⁻¹ (σ x) := σ.injective hsig.symm
          exact hx.2 (List.mem_toFinset.mpr (hx_eq ▸ hpre_mem))
        have hS'_card : S'.card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          exact ⟨h, hhS, fun hm => (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr List.mem_cons_self)⟩
        obtain ⟨L', hpw', hnd', hset', hagr'⟩ := ih S'.card hS'_card S' rfl hS'_inv
        refine ⟨c :: L', ?_, ?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun hd hhd => ?_, hpw'⟩
          obtain ⟨d, hdL, rfl⟩ := List.mem_map.mp hhd
          have hd_in : d.head ∈ S' := by
            rw [← hset']; exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨d, hdL, List.mem_cons_self⟩)
          have hd_S : d.head ∈ S := (Finset.mem_sdiff.mp hd_in).1
          have hd_ne : d.head ≠ h := fun he =>
            (Finset.mem_sdiff.mp hd_in).2 (List.mem_toFinset.mpr (he ▸ List.mem_cons_self))
          exact lt_of_le_of_ne (Finset.min'_le S d.head hd_S) (Ne.symm hd_ne)
        · rw [List.flatMap_cons, List.nodup_append]
          refine ⟨hc_nd, hnd', fun a ha b hb hab => ?_⟩
          subst hab
          have hb_S' : a ∈ S' := by rw [← hset']; exact List.mem_toFinset.mpr hb
          exact (Finset.mem_sdiff.mp hb_S').2 (List.mem_toFinset.mpr ha)
        · rw [List.flatMap_cons, List.toFinset_append, hset']
          exact Finset.union_sdiff_of_subset hc_sub
        · intro d hd x hx
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hc_agree x hx
          · exact hagr' d hd' x hx
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst hSe
        exact ⟨[], List.Pairwise.nil, List.nodup_nil, rfl, fun _ h => nomatch h⟩

/-- **Mahajan–Vinay Clow-DAG Determinant Identity (`clowDAG_pathSum_eq_det`):**
For every `n × n` integer matrix `M`, the `O(n^3)`-vertex layered `SignedDAG` `clowDAG M` satisfies
`(clowDAG M).pathSum = M.det`. -/
theorem clowDAG_pathSum_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (clowDAG M).pathSum = M.det := by
  rw [clowDAG_pathSum_eq_sum_clowSeq, clow_involution_cancels_non_cycle_covers,
    ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_bij (fun cs _ => clowListPerm cs.clows)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro cs₁ h₁ cs₂ h₂ heq
    have hcc₁ := (Finset.mem_filter.mp h₁).2
    have hcc₂ := (Finset.mem_filter.mp h₂).2
    exact ClowSeq.ext (clowList_eq_of_perm_eq cs₁.clows cs₂.clows cs₁.hHeads cs₂.hHeads hcc₁ hcc₂
      (by rw [cycleCover_toFinset_eq_univ cs₁ hcc₁, cycleCover_toFinset_eq_univ cs₂ hcc₂]) heq)
  · intro σ _
    obtain ⟨L, hpw, hnd, hset, hagr⟩ :=
      orbitDecomp_exists σ (Finset.univ : Finset (Fin n)).card Finset.univ rfl
        (fun _ _ => Finset.mem_univ _)
    have hlen : (L.map Clow.len).sum = n := by
      have hfl : (L.flatMap Clow.verts).length = (L.map Clow.len).sum := by
        clear hpw hnd hset hagr
        induction L with
        | nil => simp
        | cons c rest ih => simp [List.flatMap_cons, Clow.verts, Clow.len, ih]; omega
      rw [← hfl, ← List.toFinset_card_of_nodup hnd, hset, Finset.card_univ, Fintype.card_fin]
    let cs : ClowSeq n := ⟨L, hpw, hlen⟩
    refine ⟨cs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩, ?_⟩
    ext x
    have hx : x ∈ L.flatMap Clow.verts := List.mem_toFinset.mp (by rw [hset]; exact Finset.mem_univ x)
    obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.mp hx
    rw [clowListPerm_apply_of_mem hnd hc hxc, ← hagr c hc x hxc]
  · intro cs hcs
    have hcc := (Finset.mem_filter.mp hcs).2
    rw [cycleCover_signedWeight_eq_det_term M cs hcc]
    simp [Matrix.transpose_apply, Units.smul_def]

/-- Signed two's-complement decoding of a `W`-bit Boolean vector into `ℤ` (explicit weighted bit sum). -/
def decodeSignedBits {W : ℕ} (bs : Fin W → Bool) : ℤ :=
  if hW : W = 0 then 0
  else
    (∑ t : Fin (W - 1), if bs ⟨t.val, by omega⟩ then (2 : ℤ) ^ t.val else 0) -
    (if bs ⟨W - 1, by omega⟩ then (2 : ℤ) ^ (W - 1) else 0)

/-- `decodeSignedBits` agrees identically with `Cook85NC1Reducibility.bitsToInt`. -/
theorem decodeSignedBits_eq_bitsToInt {W : ℕ} (bs : Fin W → Bool) :
    decodeSignedBits bs = bitsToInt bs := by
  have hbitsNat : ∀ (k : ℕ) (f : Fin k → Bool),
      (bitsToNat f : ℤ) = ∑ t : Fin k, if f t then (2 : ℤ) ^ t.val else 0 := by
    intro k
    induction k with
    | zero => intro f; simp [bitsToNat]
    | succ k ih =>
        intro f
        rw [bitsToNat, Fin.sum_univ_succ]
        push_cast
        rw [ih (fun i => f i.succ)]
        have hmul : ∀ i : Fin k,
            2 * (if f i.succ then (2 : ℤ) ^ i.val else 0) =
              if f i.succ then (2 : ℤ) ^ i.succ.val else 0 := by
          intro i; split_ifs <;> simp [pow_succ']
        rw [Finset.mul_sum]
        have hsum : (∑ i : Fin k, 2 * (if f i.succ then (2 : ℤ) ^ i.val else 0)) =
            ∑ i : Fin k, if f i.succ then (2 : ℤ) ^ i.succ.val else 0 :=
          Finset.sum_congr rfl fun i _ => hmul i
        rw [hsum]
        cases f 0 <;> simp
  unfold decodeSignedBits bitsToInt
  by_cases hW : W = 0
  · simp only [hW, ↓reduceDIte]
  · simp only [hW, ↓reduceDIte]
    have hsplit : (bitsToNat bs : ℤ) =
        (∑ t : Fin (W - 1), if bs ⟨t.val, by omega⟩ then (2 : ℤ) ^ t.val else 0) +
        (if bs ⟨W - 1, by omega⟩ then (2 : ℤ) ^ (W - 1) else 0) := by
      rw [hbitsNat W bs]
      have hW1 : W = (W - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      let e : Fin ((W - 1) + 1) ≃ Fin W := finCongr hW1.symm
      rw [← Equiv.sum_comp e]
      rw [Fin.sum_univ_castSucc]
      rfl
    have hpow : (2 : ℤ) ^ W = 2 * (2 : ℤ) ^ (W - 1) := by
      conv_lhs => rw [show W = (W - 1) + 1 by omega, pow_succ']
    rw [hsplit, hpow]
    cases bs ⟨W - 1, by omega⟩
    · simp
    · simp; ring

/-- Decode an `n × n` integer matrix of `W`-bit signed two's-complement entries from an input bit
vector of length `inN` (assuming `n * n * W ≤ inN`). -/
def detMatrixFromBits {inN : ℕ} (n W : ℕ) (hlen : n * n * W ≤ inN) (x : Fin inN → Bool) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    decodeSignedBits (fun t : Fin W =>
      x ⟨(i.val * n + j.val) * W + t.val, by
        have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
        have h1 : i.val * n + j.val + 1 ≤ n * n := by nlinarith
        have h2 : (i.val * n + j.val + 1) * W ≤ n * n * W := Nat.mul_le_mul_right W h1
        have h3 : (i.val * n + j.val) * W + t.val < (i.val * n + j.val + 1) * W := by
          have : (i.val * n + j.val + 1) * W = (i.val * n + j.val) * W + W := by ring
          omega
        omega⟩)

/-- A strictly forward DAG template whose edge weights are `W`-bit weighted linear combinations
`∑ t : Fin W, 2^t * (bitEdge u v t).eval x` of local signed unit edge conditions. -/
structure BitWeightedTemplate (inN W : ℕ) where
  -- Number of macro vertices (`≥ 1`).
  numVerts : ℕ
  -- At least one vertex.
  hPos : 1 ≤ numVerts
  -- For each macro edge `(u, v)` and bit index `t : Fin W`, the local `{-1, 0, +1}` condition.
  bitEdge : Fin numVerts → Fin numVerts → Fin W → SignedEdgeCond inN
  -- Strictly forward ordering on all active bit-level edges.
  hForward : ∀ u v t, (bitEdge u v t).cond ≠ .constFalse → u.val < v.val

/-- Evaluate a `BitWeightedTemplate` on input `x` into a `SignedDAG` with `W`-bit integer weights. -/
def BitWeightedTemplate.evalDAG {inN W : ℕ} (T : BitWeightedTemplate inN W)
    (x : Fin inN → Bool) : SignedDAG where
  numVerts := T.numVerts
  hPos := T.hPos
  weight := fun u v => ∑ t : Fin W, (2 : ℤ) ^ t.val * (T.bitEdge u v t).eval x
  hForward := fun u v hne => by
    by_contra hnot
    apply hne
    refine Finset.sum_eq_zero fun t _ => ?_
    have hc : (T.bitEdge u v t).cond = .constFalse := by
      by_contra hcf; exact hnot (T.hForward u v t hcf)
    simp [SignedEdgeCond.eval, hc, DAGEdgeCond.eval]

/-- Two-track bit-doubling expansion compiling any `BitWeightedTemplate inN W` (`W ≥ 1`) into a
unit-weight `SignedDAGTemplate inN` on `(T.numVerts - 1) * (2 * W) + 1` vertices with identical
path sum. Each macro vertex `u < V - 1` expands to `2 * W` sub-vertices `(u, 2*r + s)` holding DP
value `2^r * G.dp u`; macro edge `(u, v)` bit `t` routes from `(u, 2*t)` into hub `(v, 0)`. -/
def bitExpandTemplate {inN W : ℕ} (hW : 1 ≤ W) (T : BitWeightedTemplate inN W) :
    SignedDAGTemplate inN where
  numVerts := (T.numVerts - 1) * (2 * W) + 1
  hPos := by omega
  edge := fun a b =>
    let B := 2 * W
    let ua := a.val / B
    let ra := a.val % B
    let ub := b.val / B
    let rb := b.val % B
    if hab : ua = ub then
      if (ra = 0 ∧ rb = 1) ∨ (ra / 2 + 1 = rb / 2) then ⟨.constTrue, false⟩
      else ⟨.constFalse, false⟩
    else if hlt : ua < ub ∧ rb = 0 ∧ ra % 2 = 0 then
      if hua : ua < T.numVerts then
        if hub : ub < T.numVerts then
          if ht : ra / 2 < W then T.bitEdge ⟨ua, hua⟩ ⟨ub, hub⟩ ⟨ra / 2, ht⟩
          else ⟨.constFalse, false⟩
        else ⟨.constFalse, false⟩
      else ⟨.constFalse, false⟩
    else ⟨.constFalse, false⟩
  hForward := fun a b hne => by
    dsimp only at hne
    have hBpos : 0 < 2 * W := by omega
    have hda := Nat.div_add_mod a.val (2 * W)
    have hdb := Nat.div_add_mod b.val (2 * W)
    have hma := Nat.mod_lt a.val hBpos
    have hmb := Nat.mod_lt b.val hBpos
    by_cases hab : a.val / (2 * W) = b.val / (2 * W)
    · simp only [hab, ↓reduceDIte] at hne
      rw [hab] at hda
      split_ifs at hne with hcond
      · rcases hcond with ⟨h1, h2⟩ | h2 <;> omega
      · exact absurd rfl hne
    · simp only [hab, ↓reduceDIte] at hne
      by_cases hlt : a.val / (2 * W) < b.val / (2 * W) ∧ b.val % (2 * W) = 0 ∧
          (a.val % (2 * W)) % 2 = 0
      · have hle : (a.val / (2 * W) + 1) * (2 * W) ≤ (b.val / (2 * W)) * (2 * W) :=
          Nat.mul_le_mul_right (2 * W) hlt.1
        have hring : (a.val / (2 * W) + 1) * (2 * W) = 2 * W * (a.val / (2 * W)) + 2 * W := by ring
        have hring2 : (b.val / (2 * W)) * (2 * W) = 2 * W * (b.val / (2 * W)) := by ring
        omega
      · simp only [hlt, ↓reduceDIte] at hne; exact absurd rfl hne

/-- `bitExpandTemplate hW T` preserves the exact path sum of `T.evalDAG x` on every input `x`. -/
theorem bitExpandTemplate_evalPathSum {inN W : ℕ} (hW : 1 ≤ W) (T : BitWeightedTemplate inN W)
    (x : Fin inN → Bool) :
    (bitExpandTemplate hW T).evalPathSum x = (T.evalDAG x).pathSum := by
  set B := 2 * W
  have hBpos : 0 < B := by omega
  let G := T.evalDAG x
  let E := (bitExpandTemplate hW T).evalDAG x
  have hEnum : E.numVerts = (T.numVerts - 1) * B + 1 := rfl
  let valFn : Fin E.numVerts → ℤ := fun b => (2 : ℤ) ^ ((b.val % B) / 2) * G.dp (b.val / B)
  have huniq : ∀ b : Fin E.numVerts, E.dp b.val = valFn b := by
    refine E.dp_eq_unique valFn (by
      dsimp only [valFn]
      rw [Nat.zero_mod, Nat.zero_div, pow_zero, one_mul, Nat.zero_div]; rfl) ?_
    intro b hb
    set ub := b.val / B
    set rb := b.val % B
    have hdb : B * ub + rb = b.val := Nat.div_add_mod b.val B
    have hmb : rb < B := Nat.mod_lt b.val hBpos
    have hub_lt : ub < T.numVerts := by
      have hb_lt : b.val < (T.numVerts - 1) * B + 1 := b.isLt
      have hposV := T.hPos
      by_cases hrb0 : rb = 0
      · have h1 : B * ub ≤ (T.numVerts - 1) * B := by omega
        have h2 : ub * B ≤ (T.numVerts - 1) * B := by rwa [mul_comm]
        have h3 : ub ≤ T.numVerts - 1 := Nat.le_of_mul_le_mul_right h2 hBpos
        omega
      · have h1 : B * ub < (T.numVerts - 1) * B := by omega
        have h2 : ub * B < (T.numVerts - 1) * B := by rwa [mul_comm]
        have h3 : ub < T.numVerts - 1 := Nat.lt_of_mul_lt_mul_right h2
        omega
    by_cases hrb0 : rb = 0
    · have hub_pos : 0 < ub :=
        Nat.pos_of_ne_zero fun hub0 => by
          rw [hub0, hrb0, mul_zero, add_zero] at hdb
          exact absurd hdb.symm (Nat.ne_of_gt hb)
      have hval_b : valFn b = G.dp ub := by
        dsimp only [valFn]; change (2 : ℤ) ^ (rb / 2) * G.dp ub = G.dp ub
        rw [hrb0]; simp
      rw [hval_b, G.dp_eq_sum_univ ⟨ub, hub_lt⟩ hub_pos]
      have hsum_split :
          (∑ u : Fin G.numVerts, G.dp u.val * G.weight u ⟨ub, hub_lt⟩) =
            ∑ u : Fin T.numVerts, ∑ t : Fin W,
              ((2 : ℤ) ^ t.val * G.dp u.val) * (T.bitEdge u ⟨ub, hub_lt⟩ t).eval x := by
        refine Finset.sum_congr rfl fun u _ => ?_
        change G.dp u.val * (∑ t : Fin W, (2 : ℤ) ^ t.val * (T.bitEdge u ⟨ub, hub_lt⟩ t).eval x) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsum_split]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : Fin E.numVerts => a.val / B < ub ∧ (a.val % B) % 2 = 0)]
      have hzero :
          (∑ a ∈ Finset.univ.filter (fun a : Fin E.numVerts =>
              ¬ (a.val / B < ub ∧ (a.val % B) % 2 = 0)),
            valFn a * E.weight a b) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hnot := (Finset.mem_filter.mp ha).2
        have hw : E.weight a b = 0 := by
          have he : (bitExpandTemplate hW T).edge a b = ⟨.constFalse, false⟩ := by
            dsimp only [bitExpandTemplate]
            by_cases hab : a.val / (2 * W) = b.val / (2 * W)
            · simp only [hab, ↓reduceDIte]
              have hcond : ¬ ((a.val % (2 * W) = 0 ∧ b.val % (2 * W) = 1) ∨
                  (a.val % (2 * W)) / 2 + 1 = (b.val % (2 * W)) / 2) := by
                change ¬ ((a.val % B = 0 ∧ rb = 1) ∨ (a.val % B) / 2 + 1 = rb / 2)
                rw [hrb0]; omega
              simp only [hcond, ↓reduceIte]
            · simp only [hab, ↓reduceDIte]
              have hlt : ¬ (a.val / (2 * W) < b.val / (2 * W) ∧ b.val % (2 * W) = 0 ∧
                  (a.val % (2 * W)) % 2 = 0) := by
                intro h; exact hnot ⟨h.1, h.2.2⟩
              simp only [hlt, ↓reduceDIte]
          exact congrArg (SignedEdgeCond.eval x) he
        rw [hw, mul_zero]
      rw [hzero, add_zero]
      have hzero_ge :
          (∑ u : Fin T.numVerts, ∑ t : Fin W,
            ((2 : ℤ) ^ t.val * G.dp u.val) * (T.bitEdge u ⟨ub, hub_lt⟩ t).eval x) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin T.numVerts => u.val < ub),
            ∑ t : Fin W,
              ((2 : ℤ) ^ t.val * G.dp u.val) * (T.bitEdge u ⟨ub, hub_lt⟩ t).eval x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin T.numVerts => u.val < ub)]
        suffices h0 : (∑ u ∈ Finset.univ.filter (fun u : Fin T.numVerts => ¬ u.val < ub),
            ∑ t : Fin W, ((2 : ℤ) ^ t.val * G.dp u.val) * (T.bitEdge u ⟨ub, hub_lt⟩ t).eval x) = 0 by
          rw [h0, add_zero]
        refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
        have hnu := (Finset.mem_filter.mp hu).2
        have hcf : (T.bitEdge u ⟨ub, hub_lt⟩ t).cond = .constFalse := by
          by_contra hne; exact hnu (T.hForward u ⟨ub, hub_lt⟩ t hne)
        simp [SignedEdgeCond.eval, hcf, DAGEdgeCond.eval]
      rw [hzero_ge, ← Finset.sum_product']
      refine Finset.sum_bij (fun a ha =>
        (⟨a.val / B, lt_trans (Finset.mem_filter.mp ha).2.1 hub_lt⟩,
         ⟨(a.val % B) / 2, by have := Nat.mod_lt a.val hBpos; omega⟩)) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(Finset.mem_filter.mp ha).2.1, trivial⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        have he1 := (Finset.mem_filter.mp ha₁).2.2
        have he2 := (Finset.mem_filter.mp ha₂).2.2
        have hdiv : a₁.val / B = a₂.val / B := congrArg (fun p => p.1.val) heq
        have hmod2 : (a₁.val % B) / 2 = (a₂.val % B) / 2 := congrArg (fun p => p.2.val) heq
        have hmod : a₁.val % B = a₂.val % B := by omega
        have hd1 := Nat.div_add_mod a₁.val B
        have hd2 := Nat.div_add_mod a₂.val B
        rw [hdiv, hmod] at hd1
        exact Fin.ext (by omega)
      · intro p hp
        rcases p with ⟨u, t⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt_E : u.val * B + 2 * t.val < E.numVerts := by
          have ht := t.isLt
          have h1 : u.val + 1 ≤ T.numVerts - 1 := by omega
          have h2 : (u.val + 1) * B ≤ (T.numVerts - 1) * B := Nat.mul_le_mul_right B h1
          have h3 : (u.val + 1) * B = u.val * B + B := by ring
          omega
        let a : Fin E.numVerts := ⟨u.val * B + 2 * t.val, hlt_E⟩
        have hdiv : a.val / B = u.val := by
          dsimp only [a]
          rw [mul_comm u.val B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by have := t.isLt; omega),
            add_zero]
        have hmod : a.val % B = 2 * t.val := by
          dsimp only [a]
          rw [mul_comm u.val B, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv ▸ hp.1, by rw [hmod]; omega⟩, ?_⟩
        ext <;> simp [hdiv, hmod]
      · intro a ha
        have hfa := (Finset.mem_filter.mp ha).2
        have hua : a.val / B < T.numVerts := lt_trans hfa.1 hub_lt
        have ht : (a.val % B) / 2 < W := by have := Nat.mod_lt a.val hBpos; omega
        have hne_u : a.val / (2 * W) ≠ b.val / (2 * W) := by change a.val / B ≠ ub; omega
        have hcond : a.val / (2 * W) < b.val / (2 * W) ∧ b.val % (2 * W) = 0 ∧
            (a.val % (2 * W)) % 2 = 0 := ⟨hfa.1, hrb0, hfa.2⟩
        have he : (bitExpandTemplate hW T).edge a b =
            T.bitEdge ⟨a.val / B, hua⟩ ⟨ub, hub_lt⟩ ⟨(a.val % B) / 2, ht⟩ := by
          dsimp only [bitExpandTemplate]
          simp only [hne_u, ↓reduceDIte]
          split_ifs with h1
          · rfl
          · exact absurd hcond h1
        have hw : E.weight a b = (T.bitEdge ⟨a.val / B, hua⟩ ⟨ub, hub_lt⟩ ⟨(a.val % B) / 2, ht⟩).eval x :=
          congrArg (SignedEdgeCond.eval x) he
        rw [hw]
    · have hub_lt_pred : ub * B < (T.numVerts - 1) * B := by
        have hb_lt : b.val < (T.numVerts - 1) * B + 1 := b.isLt
        have : ub * B = B * ub := mul_comm ub B
        omega
      by_cases hrb1 : rb = 1
      · let a0 : Fin E.numVerts := ⟨ub * B, by omega⟩
        have ha0_div : a0.val / B = ub := by
          dsimp only [a0]; rw [Nat.mul_div_cancel ub hBpos]
        have ha0_mod : a0.val % B = 0 := by
          dsimp only [a0]; exact Nat.mul_mod_left ub B
        have hval_eq : valFn b = valFn a0 := by
          dsimp only [valFn]
          change (2 : ℤ) ^ (rb / 2) * G.dp ub = (2 : ℤ) ^ ((a0.val % B) / 2) * G.dp (a0.val / B)
          rw [hrb1, ha0_div, ha0_mod]
        have hw0 : E.weight a0 b = 1 := by
          have he : (bitExpandTemplate hW T).edge a0 b = ⟨.constTrue, false⟩ := by
            dsimp only [bitExpandTemplate]
            have heq_u : a0.val / (2 * W) = b.val / (2 * W) := ha0_div
            have hcond : (a0.val % (2 * W) = 0 ∧ b.val % (2 * W) = 1) ∨
                (a0.val % (2 * W)) / 2 + 1 = (b.val % (2 * W)) / 2 := Or.inl ⟨ha0_mod, hrb1⟩
            simp only [heq_u, ↓reduceDIte, hcond, ↓reduceIte]
          exact congrArg (SignedEdgeCond.eval x) he
        symm
        rw [Finset.sum_eq_single a0]
        · rw [hval_eq, hw0, mul_one]
        · intro a _ hne
          have hw : E.weight a b = 0 := by
            have he : (bitExpandTemplate hW T).edge a b = ⟨.constFalse, false⟩ := by
              dsimp only [bitExpandTemplate]
              by_cases hab : a.val / (2 * W) = b.val / (2 * W)
              · simp only [hab, ↓reduceDIte]
                have hne_mod : a.val % B ≠ 0 := by
                  intro hm0
                  have hda := Nat.div_add_mod a.val B
                  have hab' : a.val / B = ub := hab
                  rw [hab', hm0, add_zero] at hda
                  apply hne
                  exact Fin.ext (by dsimp only [a0]; rw [mul_comm ub B]; exact hda.symm)
                have hcond : ¬ ((a.val % (2 * W) = 0 ∧ b.val % (2 * W) = 1) ∨
                    (a.val % (2 * W)) / 2 + 1 = (b.val % (2 * W)) / 2) := by
                  change ¬ ((a.val % B = 0 ∧ rb = 1) ∨ (a.val % B) / 2 + 1 = rb / 2)
                  rw [hrb1]; omega
                simp only [hcond, ↓reduceIte]
              · simp only [hab, ↓reduceDIte]
                have hlt : ¬ (a.val / (2 * W) < b.val / (2 * W) ∧ b.val % (2 * W) = 0 ∧
                    (a.val % (2 * W)) % 2 = 0) := by
                  intro h; have hr0 : rb = 0 := h.2.1; omega
                simp only [hlt, ↓reduceDIte]
            exact congrArg (SignedEdgeCond.eval x) he
          rw [hw, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a0) h
      · have hrb_ge2 : 2 ≤ rb := by omega
        let r := rb / 2 - 1
        have hr_eq : r + 1 = rb / 2 := by omega
        have ha_ub : ub * B + 2 * r + 1 < E.numVerts := by
          have : ub * B = B * ub := mul_comm ub B
          have hb_lt := b.isLt
          omega
        let a0 : Fin E.numVerts := ⟨ub * B + 2 * r, by omega⟩
        let a1 : Fin E.numVerts := ⟨ub * B + 2 * r + 1, ha_ub⟩
        have ha01 : a0 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
        have ha0_div : a0.val / B = ub := by
          dsimp only [a0]
          rw [mul_comm ub B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by omega), add_zero]
        have ha0_mod : a0.val % B = 2 * r := by
          dsimp only [a0]
          rw [mul_comm ub B, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have ha1_div : a1.val / B = ub := by
          dsimp only [a1]
          rw [mul_comm ub B, Nat.add_assoc, Nat.mul_add_div hBpos,
            Nat.div_eq_of_lt (by omega), add_zero]
        have ha1_mod : a1.val % B = 2 * r + 1 := by
          dsimp only [a1]
          rw [mul_comm ub B, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hw0 : E.weight a0 b = 1 := by
          have he : (bitExpandTemplate hW T).edge a0 b = ⟨.constTrue, false⟩ := by
            dsimp only [bitExpandTemplate]
            have hcond : (a0.val % (2 * W) = 0 ∧ b.val % (2 * W) = 1) ∨
                (a0.val % (2 * W)) / 2 + 1 = (b.val % (2 * W)) / 2 :=
              Or.inr (by change (a0.val % B) / 2 + 1 = rb / 2; rw [ha0_mod]; omega)
            have heq_u : a0.val / (2 * W) = b.val / (2 * W) := ha0_div
            simp only [heq_u, ↓reduceDIte, hcond, ↓reduceIte]
          exact congrArg (SignedEdgeCond.eval x) he
        have hw1 : E.weight a1 b = 1 := by
          have he : (bitExpandTemplate hW T).edge a1 b = ⟨.constTrue, false⟩ := by
            dsimp only [bitExpandTemplate]
            have hcond : (a1.val % (2 * W) = 0 ∧ b.val % (2 * W) = 1) ∨
                (a1.val % (2 * W)) / 2 + 1 = (b.val % (2 * W)) / 2 :=
              Or.inr (by change (a1.val % B) / 2 + 1 = rb / 2; rw [ha1_mod]; omega)
            have heq_u : a1.val / (2 * W) = b.val / (2 * W) := ha1_div
            simp only [heq_u, ↓reduceDIte, hcond, ↓reduceIte]
          exact congrArg (SignedEdgeCond.eval x) he
        symm
        rw [← Finset.sum_subset (Finset.subset_univ ({a0, a1} : Finset (Fin E.numVerts)))]
        · rw [Finset.sum_pair ha01, hw0, hw1, mul_one, mul_one]
          dsimp only [valFn]
          change (2 : ℤ) ^ ((a0.val % B) / 2) * G.dp (a0.val / B) +
              (2 : ℤ) ^ ((a1.val % B) / 2) * G.dp (a1.val / B) =
              (2 : ℤ) ^ (rb / 2) * G.dp ub
          rw [ha0_div, ha1_div, ha0_mod, ha1_mod,
            show (2 * r) / 2 = r by omega, show (2 * r + 1) / 2 = r by omega, ← hr_eq, pow_succ']
          ring
        · intro a _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hw : E.weight a b = 0 := by
            have he : (bitExpandTemplate hW T).edge a b = ⟨.constFalse, false⟩ := by
              dsimp only [bitExpandTemplate]
              by_cases hab : a.val / (2 * W) = b.val / (2 * W)
              · simp only [hab, ↓reduceDIte]
                have hcond : ¬ ((a.val % (2 * W) = 0 ∧ b.val % (2 * W) = 1) ∨
                    (a.val % (2 * W)) / 2 + 1 = (b.val % (2 * W)) / 2) := by
                  change ¬ ((a.val % B = 0 ∧ rb = 1) ∨ (a.val % B) / 2 + 1 = rb / 2)
                  rintro (⟨_, h1⟩ | hdiv2)
                  · omega
                  · have hda := Nat.div_add_mod a.val B
                    have hab' : a.val / B = ub := hab
                    rw [hab', mul_comm B ub] at hda
                    rcases Nat.mod_two_eq_zero_or_one (a.val % B) with hev | hod
                    · exact hnot.1 (Fin.ext (by dsimp only [a0]; omega))
                    · exact hnot.2 (Fin.ext (by dsimp only [a1]; omega))
                simp only [hcond, ↓reduceIte]
              · simp only [hab, ↓reduceDIte]
                have hlt : ¬ (a.val / (2 * W) < b.val / (2 * W) ∧ b.val % (2 * W) = 0 ∧
                    (a.val % (2 * W)) % 2 = 0) := by
                  intro h; have hr0 : rb = 0 := h.2.1; omega
                simp only [hlt, ↓reduceDIte]
            exact congrArg (SignedEdgeCond.eval x) he
          rw [hw, mul_zero]
  rw [SignedDAGTemplate.evalPathSum, E.pathSum_eq_dp, G.pathSum_eq_dp]
  have hsnk := huniq ⟨E.numVerts - 1, by have := E.hPos; omega⟩
  rw [hsnk]
  dsimp only [valFn]
  have hlast : E.numVerts - 1 = (T.numVerts - 1) * B := by omega
  rw [hlast, Nat.mul_mod_left, Nat.mul_div_cancel _ hBpos]
  simp
  rfl

/-- Bit-level `BitWeightedTemplate` realizing `clowDAG (detMatrixFromBits n W hlen x)` for `n ≥ 1`,
`W ≥ 1`. Every matrix entry edge `±M i j` expands to the `W` signed two's-complement bit conditions
of entry `(i, j)`. -/
def clowBitTemplate {inN : ℕ} (n W : ℕ) (hn : n ≠ 0) (_hW : 1 ≤ W) (hlen : n * n * W ≤ inN) :
    BitWeightedTemplate inN W where
  numVerts := n * n * n + 2
  hPos := by omega
  bitEdge := fun u v t =>
    let entryCond (i j : ℕ) (hi : i < n) (hj : j < n) (negate : Bool) : SignedEdgeCond inN :=
      let bitIdx : Fin inN := ⟨(i * n + j) * W + t.val, by
        have ht := t.isLt
        have h1 : i * n + j + 1 ≤ n * n := by nlinarith
        have h2 : (i * n + j + 1) * W ≤ n * n * W := Nat.mul_le_mul_right W h1
        have h3 : (i * n + j) * W + t.val < (i * n + j + 1) * W := by
          have : (i * n + j + 1) * W = (i * n + j) * W + W := by ring
          omega
        omega⟩
      let sgn := xor negate (decide (t.val = W - 1))
      ⟨.posBit bitIdx, sgn⟩
    if u.val = 0 then
      if 1 ≤ v.val ∧ v.val ≤ n * n * n then
        let s := v.val - 1
        if s / (n * n) = 0 ∧ (s % (n * n)) % n = (s % (n * n)) / n ∧ t.val = 0 then
          ⟨.constTrue, false⟩
        else ⟨.constFalse, false⟩
      else ⟨.constFalse, false⟩
    else if 1 ≤ u.val ∧ u.val ≤ n * n * n then
      let su := u.val - 1
      let ℓu := su / (n * n)
      let remu := su % (n * n)
      have hnPos : 0 < n := by omega
      have hhu : remu / n < n :=
        Nat.div_lt_of_lt_mul (Nat.mod_lt su (Nat.mul_pos hnPos hnPos))
      have huu : remu % n < n := Nat.mod_lt remu hnPos
      if 1 ≤ v.val ∧ v.val ≤ n * n * n then
        let sv := v.val - 1
        let ℓv := sv / (n * n)
        let remv := sv % (n * n)
        have hhv : remv / n < n :=
          Nat.div_lt_of_lt_mul (Nat.mod_lt sv (Nat.mul_pos hnPos hnPos))
        have hvv : remv % n < n := Nat.mod_lt remv hnPos
        if ℓv = ℓu + 1 then
          if remv / n = remu / n then
            if remu / n < remv % n then entryCond (remu % n) (remv % n) huu hvv true
            else ⟨.constFalse, false⟩
          else if remu / n < remv / n ∧ remv % n = remv / n then
            entryCond (remu % n) (remu / n) huu hhu false
          else ⟨.constFalse, false⟩
        else ⟨.constFalse, false⟩
      else if v.val = n * n * n + 1 then
        if ℓu = n - 1 then entryCond (remu % n) (remu / n) huu hhu false
        else ⟨.constFalse, false⟩
      else ⟨.constFalse, false⟩
    else ⟨.constFalse, false⟩
  hForward := fun u v t hne => by
    dsimp only at hne
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte] at hne
      split_ifs at hne with hv _
      · omega
      · exact absurd rfl hne
      · exact absurd rfl hne
    · simp only [hu0, ↓reduceIte] at hne
      by_cases hu : 1 ≤ u.val ∧ u.val ≤ n * n * n
      · simp only [hu, and_self, ↓reduceIte] at hne
        by_cases hv : 1 ≤ v.val ∧ v.val ≤ n * n * n
        · simp only [hv, and_self, ↓reduceIte] at hne
          by_cases hℓ : (v.val - 1) / (n * n) = (u.val - 1) / (n * n) + 1
          · have hn2 : 0 < n * n := Nat.mul_pos (by omega) (by omega)
            have hdivu := Nat.div_add_mod (u.val - 1) (n * n)
            have hmodu := Nat.mod_lt (u.val - 1) hn2
            have hdivv := Nat.div_add_mod (v.val - 1) (n * n)
            rw [hℓ] at hdivv
            have hexp : n * n * ((u.val - 1) / (n * n) + 1) =
                n * n * ((u.val - 1) / (n * n)) + n * n := by ring
            omega
          · simp only [hℓ, ↓reduceIte] at hne; exact absurd rfl hne
        · simp only [hv, ↓reduceIte] at hne
          by_cases hvsnk : v.val = n * n * n + 1
          · omega
          · simp only [hvsnk, ↓reduceIte] at hne; exact absurd rfl hne
      · simp only [hu, ↓reduceIte] at hne; exact absurd rfl hne

/-- `clowBitTemplate` evaluates identically to `clowDAG (detMatrixFromBits n W hlen x)` on every
input `x`. -/
theorem clowBitTemplate_evalDAG_pathSum {inN : ℕ} (n W : ℕ) (hn : n ≠ 0) (hW : 1 ≤ W)
    (hlen : n * n * W ≤ inN) (x : Fin inN → Bool) :
    ((clowBitTemplate n W hn hW hlen).evalDAG x).pathSum =
      (clowDAG (detMatrixFromBits n W hlen x)).pathSum := by
  have hdec : ∀ (bs : Fin W → Bool) (negate : Bool),
      (∑ t : Fin W, (2 : ℤ) ^ t.val *
        (if bs t then (if xor negate (decide (t.val = W - 1)) then (-1 : ℤ) else 1) else 0)) =
      (if negate then -decodeSignedBits bs else decodeSignedBits bs) := by
    intro bs negate
    have hWne : W ≠ 0 := by omega
    unfold decodeSignedBits
    simp only [hWne, ↓reduceDIte]
    have hW1 : W = (W - 1) + 1 := (Nat.sub_add_cancel hW).symm
    let e : Fin ((W - 1) + 1) ≃ Fin W := finCongr hW1.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    have hlast : (e (Fin.last (W - 1))).val = W - 1 := rfl
    have hcast : ∀ t : Fin (W - 1), (e t.castSucc).val = t.val := fun _ => rfl
    have hsum_pre :
        (∑ t : Fin (W - 1), (2 : ℤ) ^ (e t.castSucc).val *
          (if bs (e t.castSucc) then
            (if xor negate (decide ((e t.castSucc).val = W - 1)) then (-1 : ℤ) else 1) else 0)) =
        (if negate then -1 else 1) *
          (∑ t : Fin (W - 1), if bs ⟨t.val, by omega⟩ then (2 : ℤ) ^ t.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hne : t.val ≠ W - 1 := by omega
      have heq_f : e t.castSucc = ⟨t.val, by omega⟩ := Fin.ext rfl
      rw [hcast t, heq_f]
      simp only [hne, decide_false, Bool.xor_false]
      cases negate <;> cases bs ⟨t.val, by omega⟩ <;> simp
    rw [hsum_pre, hlast]
    have heq_l : e (Fin.last (W - 1)) = ⟨W - 1, by omega⟩ := Fin.ext rfl
    rw [heq_l]
    simp only [decide_true]
    cases negate <;> cases bs ⟨W - 1, by omega⟩ <;> simp <;> ring
  set M := detMatrixFromBits n W hlen x
  have hnum : ((clowBitTemplate n W hn hW hlen).evalDAG x).numVerts = (clowDAG M).numVerts := by
    dsimp [BitWeightedTemplate.evalDAG, clowBitTemplate, clowDAG]; simp [hn]
  have hw_eq : ∀ u v : Fin ((clowBitTemplate n W hn hW hlen).evalDAG x).numVerts,
      ((clowBitTemplate n W hn hW hlen).evalDAG x).weight u v =
        (clowDAG M).weight ⟨u.val, hnum ▸ u.isLt⟩ ⟨v.val, hnum ▸ v.isLt⟩ := by
    intro u v
    rw [clowDAG_weight_eq hn M]
    dsimp only [BitWeightedTemplate.evalDAG, clowBitTemplate, clowDAGWeight]
    by_cases hu0 : u.val = 0
    · simp only [hu0, ↓reduceIte]
      by_cases hv : 1 ≤ v.val ∧ v.val ≤ n * n * n
      · simp only [hv, and_self, ↓reduceIte]
        by_cases hcond : (v.val - 1) / (n * n) = 0 ∧
            ((v.val - 1) % (n * n)) % n = ((v.val - 1) % (n * n)) / n
        · simp only [hcond, and_self, true_and, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨0, hW⟩ : Fin W)]
          · simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
          · intro t _ hne
            have ht0 : t.val ≠ 0 := fun h => hne (Fin.ext h)
            simp [ht0, SignedEdgeCond.eval, DAGEdgeCond.eval]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnc : ¬ ((v.val - 1) / (n * n) = 0 ∧
              ((v.val - 1) % (n * n)) % n = ((v.val - 1) % (n * n)) / n ∧ t.val = 0) :=
            fun h => hcond ⟨h.1, h.2.1⟩
          simp only [hnc, ↓reduceIte, SignedEdgeCond.eval, DAGEdgeCond.eval, Bool.false_eq_true,
            mul_zero]
      · simp only [hv, ↓reduceIte]
        exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
    · simp only [hu0, ↓reduceIte]
      by_cases hu : 1 ≤ u.val ∧ u.val ≤ n * n * n
      · simp only [hu, and_self, ↓reduceIte]
        by_cases hv : 1 ≤ v.val ∧ v.val ≤ n * n * n
        · simp only [hv, and_self, ↓reduceIte]
          by_cases hℓ : (v.val - 1) / (n * n) = (u.val - 1) / (n * n) + 1
          · simp only [hℓ, ↓reduceIte, clowStepWeight]
            by_cases hh : ((v.val - 1) % (n * n)) / n = ((u.val - 1) % (n * n)) / n
            · simp only [hh, ↓reduceIte]
              by_cases hlt : ((u.val - 1) % (n * n)) / n < ((v.val - 1) % (n * n)) % n
              · have hltF : (⟨((u.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ : Fin n) <
                    ⟨((v.val - 1) % (n * n)) % n, Nat.mod_lt _ (by omega)⟩ := hlt
                simp only [hlt, hltF, ↓reduceIte]
                have hidx : ∀ t : Fin W,
                    ((((u.val - 1) % (n * n)) % n) * n + ((v.val - 1) % (n * n)) % n) * W +
                      t.val < inN := by
                  intro t
                  have hnPos : 0 < n := by omega
                  have h1 : ((u.val - 1) % (n * n)) % n < n := Nat.mod_lt _ hnPos
                  have h2 : ((v.val - 1) % (n * n)) % n < n := Nat.mod_lt _ hnPos
                  have h3 : ((u.val - 1) % (n * n)) % n * n + ((v.val - 1) % (n * n)) % n + 1 ≤
                      n * n := by nlinarith
                  have h4 : (((u.val - 1) % (n * n)) % n * n + ((v.val - 1) % (n * n)) % n + 1) * W ≤
                      n * n * W := Nat.mul_le_mul_right W h3
                  have h5 : (((u.val - 1) % (n * n)) % n * n + ((v.val - 1) % (n * n)) % n + 1) * W =
                      (((u.val - 1) % (n * n)) % n * n + ((v.val - 1) % (n * n)) % n) * W + W := by
                    ring
                  have ht := t.isLt; omega
                simpa [SignedEdgeCond.eval, DAGEdgeCond.eval, M, detMatrixFromBits] using
                  hdec (fun t : Fin W => x ⟨((((u.val - 1) % (n * n)) % n) * n +
                    ((v.val - 1) % (n * n)) % n) * W + t.val, hidx t⟩) true
              · have hltF : ¬ ((⟨((u.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ : Fin n) <
                    ⟨((v.val - 1) % (n * n)) % n, Nat.mod_lt _ (by omega)⟩) := hlt
                simp only [hlt, hltF, ↓reduceIte]
                exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
            · have hhF : (⟨((v.val - 1) % (n * n)) / n,
                  Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ : Fin n) ≠
                  ⟨((u.val - 1) % (n * n)) / n,
                  Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ :=
                fun h => hh (congrArg Fin.val h)
              simp only [hh, hhF, ↓reduceIte]
              by_cases hbr : ((u.val - 1) % (n * n)) / n < ((v.val - 1) % (n * n)) / n ∧
                  ((v.val - 1) % (n * n)) % n = ((v.val - 1) % (n * n)) / n
              · have hbrF : (⟨((u.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ : Fin n) <
                    ⟨((v.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ ∧
                    (⟨((v.val - 1) % (n * n)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
                    ⟨((v.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ :=
                  ⟨hbr.1, Fin.ext hbr.2⟩
                simp only [hbr, hbrF, and_self, ↓reduceIte]
                have hidx2 : ∀ t : Fin W,
                    ((((u.val - 1) % (n * n)) % n) * n + ((u.val - 1) % (n * n)) / n) * W +
                      t.val < inN := by
                  intro t
                  have hnPos : 0 < n := by omega
                  have h1 : ((u.val - 1) % (n * n)) % n < n := Nat.mod_lt _ hnPos
                  have h2 : ((u.val - 1) % (n * n)) / n < n :=
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hnPos hnPos))
                  have h3 : ((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n + 1 ≤
                      n * n := by nlinarith
                  have h4 : (((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n + 1) * W ≤
                      n * n * W := Nat.mul_le_mul_right W h3
                  have h5 : (((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n + 1) * W =
                      (((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n) * W + W := by
                    ring
                  have ht := t.isLt; omega
                simpa [SignedEdgeCond.eval, DAGEdgeCond.eval, M, detMatrixFromBits] using
                  hdec (fun t : Fin W => x ⟨((((u.val - 1) % (n * n)) % n) * n +
                    ((u.val - 1) % (n * n)) / n) * W + t.val, hidx2 t⟩) false
              · have hbrF : ¬ ((⟨((u.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ : Fin n) <
                    ⟨((v.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩ ∧
                    (⟨((v.val - 1) % (n * n)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
                    ⟨((v.val - 1) % (n * n)) / n,
                    Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))⟩) := by
                  rintro ⟨h1, h2⟩; exact hbr ⟨h1, congrArg Fin.val h2⟩
                simp only [hbr, hbrF, ↓reduceIte]
                exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
          · simp only [hℓ, ↓reduceIte]
            exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
        · simp only [hv, ↓reduceIte]
          by_cases hvsnk : v.val = n * n * n + 1
          · simp only [hvsnk, ↓reduceIte]
            by_cases hlast : (u.val - 1) / (n * n) = n - 1
            · simp only [hlast, ↓reduceIte]
              have hidx3 : ∀ t : Fin W,
                  ((((u.val - 1) % (n * n)) % n) * n + ((u.val - 1) % (n * n)) / n) * W +
                    t.val < inN := by
                intro t
                have hnPos : 0 < n := by omega
                have h1 : ((u.val - 1) % (n * n)) % n < n := Nat.mod_lt _ hnPos
                have h2 : ((u.val - 1) % (n * n)) / n < n :=
                  Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hnPos hnPos))
                have h3 : ((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n + 1 ≤
                    n * n := by nlinarith
                have h4 : (((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n + 1) * W ≤
                    n * n * W := Nat.mul_le_mul_right W h3
                have h5 : (((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n + 1) * W =
                    (((u.val - 1) % (n * n)) % n * n + ((u.val - 1) % (n * n)) / n) * W + W := by
                  ring
                have ht := t.isLt; omega
              simpa [SignedEdgeCond.eval, DAGEdgeCond.eval, M, detMatrixFromBits] using
                hdec (fun t : Fin W => x ⟨((((u.val - 1) % (n * n)) % n) * n +
                  ((u.val - 1) % (n * n)) / n) * W + t.val, hidx3 t⟩) false
            · simp only [hlast, ↓reduceIte]
              exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
          · simp only [hvsnk, ↓reduceIte]
            exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
      · simp only [hu, ↓reduceIte]
        exact Finset.sum_eq_zero fun t _ => by simp [SignedEdgeCond.eval, DAGEdgeCond.eval]
  let G1 := (clowBitTemplate n W hn hW hlen).evalDAG x
  let G2 := clowDAG M
  have hdp_eq : ∀ v : Fin G1.numVerts, G1.dp v.val = G2.dp v.val := by
    refine G1.dp_eq_unique (fun v => G2.dp v.val) rfl ?_
    intro v hv
    rw [G2.dp_eq_sum_univ ⟨v.val, hnum ▸ v.isLt⟩ hv]
    symm
    refine Finset.sum_bij (fun u _ => ⟨u.val, hnum ▸ u.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun u₁ _ u₂ _ h => Fin.ext (congrArg (fun z : Fin G2.numVerts => z.val) h))
      (fun u _ => ⟨⟨u.val, hnum.symm ▸ u.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun u _ => by rw [hw_eq u v])
  rw [G1.pathSum_eq_dp, G2.pathSum_eq_dp, ← hnum]
  exact hdp_eq ⟨G1.numVerts - 1, by have := G1.hPos; omega⟩

/-! ## Section 2: `GapL` Ring, Power, Polynomial-Sum/Product, and Magnitude Closures -/

/-- Geometric sum helper over `ℤ`: `M * ∑_{u < k} (M + 1)^u = (M + 1)^k - 1`. -/
theorem geom_sum_int (M : ℤ) :
    ∀ k : ℕ, M * (∑ u : Fin k, (M + 1) ^ u.val) = (M + 1) ^ k - 1
  | 0 => by simp
  | k + 1 => by
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [geom_sum_int M k]
      ring

/-- Exponential magnitude bound on `SignedDAG.dp`: if every edge weight satisfies `|w u v| ≤ M`
(`M ≥ 0`), then `|G.dp v.val| ≤ (M + 1) ^ v.val` for every vertex `v`. -/
theorem SignedDAG.dp_abs_le_pow (G : SignedDAG) {M : ℤ} (hM : 0 ≤ M)
    (hw : ∀ u v, |G.weight u v| ≤ M) :
    ∀ v : Fin G.numVerts, |G.dp v.val| ≤ (M + 1) ^ v.val := by
  intro v
  suffices h : ∀ k (hk : k < G.numVerts), |G.dp k| ≤ (M + 1) ^ k from h v.val v.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      cases k with
      | zero => simp
      | succ m =>
          have hstep : G.dp (m + 1) = G.dpRevFold ⟨m + 1, hk⟩ (G.dpRevTable (m + 1)) := by
            simp [SignedDAG.dp, SignedDAG.dpRevTable, hk]
          rw [hstep, G.dpRevFold_dpRevTable ⟨m + 1, hk⟩ (m + 1)]
          calc |∑ u : Fin (m + 1),
                if hu : u.val < G.numVerts then G.dp u.val * G.weight ⟨u.val, hu⟩ ⟨m + 1, hk⟩
                else 0|
              ≤ ∑ u : Fin (m + 1),
                |if hu : u.val < G.numVerts then G.dp u.val * G.weight ⟨u.val, hu⟩ ⟨m + 1, hk⟩
                else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u : Fin (m + 1), (M + 1) ^ u.val * M := by
                refine Finset.sum_le_sum fun u _ => ?_
                have hu : u.val < G.numVerts := lt_trans u.isLt hk
                simp only [hu, ↓reduceDIte, abs_mul]
                exact mul_le_mul (ih u.val u.isLt hu) (hw ⟨u.val, hu⟩ ⟨m + 1, hk⟩)
                  (abs_nonneg _) (by positivity)
            _ = M * ∑ u : Fin (m + 1), (M + 1) ^ u.val := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => mul_comm _ _
            _ = (M + 1) ^ (m + 1) - 1 := geom_sum_int M (m + 1)
            _ ≤ (M + 1) ^ (m + 1) := by linarith

/-- Unit-weight `SignedDAG` magnitude bound: `|G.pathSum| ≤ 2 ^ (G.numVerts - 1)`. -/
theorem SignedDAG.abs_pathSum_le_two_pow (G : SignedDAG) (hU : G.IsUnit) :
    |G.pathSum| ≤ (2 : ℤ) ^ (G.numVerts - 1) := by
  rw [G.pathSum_eq_dp]
  have h := SignedDAG.dp_abs_le_pow G (M := 1) (by omega) hU
    ⟨G.numVerts - 1, by have := G.hPos; omega⟩
  simpa using h

/-- Strict unit-weight `SignedDAG` magnitude bound: `|G.pathSum| < 2 ^ G.numVerts`. -/
theorem SignedDAG.abs_pathSum_lt_two_pow (G : SignedDAG) (hU : G.IsUnit) :
    |G.pathSum| < (2 : ℤ) ^ G.numVerts := by
  have h1 := SignedDAG.abs_pathSum_le_two_pow G hU
  have h2 : (2 : ℤ) ^ (G.numVerts - 1) < (2 : ℤ) ^ G.numVerts := by
    have heq : G.numVerts = (G.numVerts - 1) + 1 := (Nat.sub_add_cancel G.hPos).symm
    conv_rhs => rw [heq, pow_succ]
    have hp : (0 : ℤ) < (2 : ℤ) ^ (G.numVerts - 1) := by positivity
    linarith
  exact lt_of_le_of_lt h1 h2

/-- Series composition of two `SignedDAGTemplate`s computing the product of their path sums on
`T₁.numVerts + T₂.numVerts` vertices. -/
def mulTemplate {inN : ℕ} (T₁ T₂ : SignedDAGTemplate inN) : SignedDAGTemplate inN where
  numVerts := T₁.numVerts + T₂.numVerts
  hPos := by have := T₁.hPos; omega
  edge := fun u v =>
    let V1 := T₁.numVerts
    if hu : u.val < V1 then
      if hv : v.val < V1 then T₁.edge ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if u.val = V1 - 1 ∧ v.val = V1 then ⟨.constTrue, false⟩
      else ⟨.constFalse, false⟩
    else if hv : v.val < V1 then ⟨.constFalse, false⟩
    else T₂.edge ⟨u.val - V1, by omega⟩ ⟨v.val - V1, by omega⟩
  hForward := fun u v hne => by
    dsimp only at hne
    by_cases hu : u.val < T₁.numVerts
    · simp only [hu, ↓reduceDIte] at hne
      by_cases hv : v.val < T₁.numVerts
      · simp only [hv, ↓reduceDIte] at hne
        exact T₁.hForward ⟨u.val, hu⟩ ⟨v.val, hv⟩ hne
      · simp only [hv, ↓reduceDIte] at hne
        split_ifs at hne with hbr
        · have := T₁.hPos; omega
        · exact absurd rfl hne
    · simp only [hu, ↓reduceDIte] at hne
      by_cases hv : v.val < T₁.numVerts
      · simp only [hv, ↓reduceDIte] at hne; exact absurd rfl hne
      · simp only [hv, ↓reduceDIte] at hne
        have hlt := T₂.hForward ⟨u.val - T₁.numVerts, by omega⟩
          ⟨v.val - T₁.numVerts, by omega⟩ hne
        dsimp only at hlt; omega

/-- `mulTemplate T₁ T₂` computes `T₁.evalPathSum x * T₂.evalPathSum x` on every input `x`. -/
theorem mulTemplate_evalPathSum {inN : ℕ} (T₁ T₂ : SignedDAGTemplate inN) (x : Fin inN → Bool) :
    (mulTemplate T₁ T₂).evalPathSum x = T₁.evalPathSum x * T₂.evalPathSum x := by
  set V1 := T₁.numVerts with hV1
  have h1 : 1 ≤ V1 := T₁.hPos
  have h2 := T₂.hPos
  let G := (mulTemplate T₁ T₂).evalDAG x
  have hGnum : G.numVerts = V1 + T₂.numVerts := rfl
  let G1 := T₁.evalDAG x
  let G2 := T₂.evalDAG x
  have hG1num : G1.numVerts = V1 := rfl
  have hG2num : G2.numVerts = T₂.numVerts := rfl
  let valFn : Fin G.numVerts → ℤ := fun v =>
    if v.val < V1 then G1.dp v.val else G1.pathSum * G2.dp (v.val - V1)
  have huniq : ∀ v : Fin G.numVerts, G.dp v.val = valFn v := by
    refine G.dp_eq_unique valFn (by
      dsimp only [valFn]
      have h0 : 0 < V1 := by omega
      simp only [h0, ↓reduceIte]; rfl) ?_
    intro v hv
    by_cases hv1 : v.val < V1
    · simp only [valFn, hv1, ↓reduceIte]
      rw [G1.dp_eq_sum_univ ⟨v.val, hv1⟩ hv]
      symm
      rw [fin_sum_shift (M := V1) 0 (by omega) _ (fun u hnot => by
        have hw : G.weight u v = 0 := by by_contra hne; have := G.hForward u v hne; omega
        simp [hw])]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val < V1 := j.isLt
      have hwj : G.weight ⟨j.val + 0, by omega⟩ v = G1.weight j ⟨v.val, hv1⟩ := by
        have he : (mulTemplate T₁ T₂).edge ⟨j.val + 0, by dsimp [mulTemplate]; omega⟩ v =
            T₁.edge j ⟨v.val, hv1⟩ := by
          dsimp only [mulTemplate]
          split_ifs
          all_goals first | omega | congr 1
        exact congrArg (SignedEdgeCond.eval x) he
      simp only [add_zero, hj, ↓reduceIte]
      rw [show (⟨j.val, by omega⟩ : Fin G.numVerts) = ⟨j.val + 0, by omega⟩ from Fin.ext (by simp),
        hwj]
    · by_cases hveq : v.val = V1
      · let u0 : Fin G.numVerts := ⟨V1 - 1, by omega⟩
        rw [Finset.sum_eq_single u0]
        · have hfv : valFn v = G1.pathSum := by dsimp only [valFn]; simp [hveq]
          have hf0 : valFn u0 = G1.pathSum := by
            dsimp only [valFn, u0]; split_ifs <;> first | omega | exact G1.pathSum_eq_dp.symm
          have hw0 : G.weight u0 v = 1 := by
            have he : (mulTemplate T₁ T₂).edge u0 v = ⟨.constTrue, false⟩ := by
              dsimp only [mulTemplate, u0]
              split_ifs <;> first | rfl | omega
            exact congrArg (SignedEdgeCond.eval x) he
          rw [hfv, hf0, hw0, mul_one]
        · intro u _ hne
          have hne' : u.val ≠ V1 - 1 := fun h => hne (Fin.ext h)
          have hw : G.weight u v = 0 := by
            by_cases hu : u.val < V1
            · have he : (mulTemplate T₁ T₂).edge u v = ⟨.constFalse, false⟩ := by
                dsimp only [mulTemplate]
                split_ifs <;> first | rfl | omega
              exact congrArg (SignedEdgeCond.eval x) he
            · by_contra hnw; have := G.hForward u v hnw; omega
          simp [hw]
        · intro h; exact absurd (Finset.mem_univ u0) h
      · have hv_in : v.val - V1 < T₂.numVerts := by have := v.isLt; omega
        simp only [valFn, hv1, ↓reduceIte]
        rw [G2.dp_eq_sum_univ ⟨v.val - V1, hv_in⟩ (by dsimp; omega), Finset.mul_sum]
        symm
        rw [fin_sum_shift (M := T₂.numVerts) V1 (by omega) _ (fun u hnot => by
          have hw : G.weight u v = 0 := by
            have he : (mulTemplate T₁ T₂).edge u v = ⟨.constFalse, false⟩ := by
              dsimp only [mulTemplate]; have := u.isLt; split_ifs <;> first | rfl | omega
            exact congrArg (SignedEdgeCond.eval x) he
          simp [hw])]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnot : ¬ (j.val + V1 < V1) := by omega
        have hwj : G.weight ⟨j.val + V1, by omega⟩ v = G2.weight j ⟨v.val - V1, hv_in⟩ := by
          have he : (mulTemplate T₁ T₂).edge ⟨j.val + V1, by dsimp [mulTemplate]; omega⟩ v =
              T₂.edge j ⟨v.val - V1, hv_in⟩ := by
            dsimp only [mulTemplate]
            split_ifs
            all_goals first | omega | (congr 1; exact Fin.ext (by dsimp only [V1]; omega))
          exact congrArg (SignedEdgeCond.eval x) he
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel, hwj]; ring
  rw [SignedDAGTemplate.evalPathSum, G.pathSum_eq_dp]
  have hsnk := huniq ⟨G.numVerts - 1, by have := G.hPos; omega⟩
  rw [hsnk]
  have hge : ¬ (G.numVerts - 1 < V1) := by omega
  have hsub : G.numVerts - 1 - V1 = T₂.numVerts - 1 := by omega
  have hlast : valFn ⟨G.numVerts - 1, by have := G.hPos; omega⟩ =
      G1.pathSum * G2.dp (T₂.numVerts - 1) := by
    dsimp only [valFn]; simp only [hge, ↓reduceIte, hsub]
  rw [hlast, ← hG2num, ← G2.pathSum_eq_dp]
  rfl

/-- Single-vertex constant-`1` template (`numVerts = 1`, `evalPathSum = 1`). -/
def oneTemplate (inN : ℕ) : SignedDAGTemplate inN where
  numVerts := 1
  hPos := le_refl 1
  edge := fun _ _ => ⟨.constFalse, false⟩
  hForward := fun _ _ h => absurd rfl h

/-- `oneTemplate inN` evaluates to `1` on every input. -/
theorem oneTemplate_evalPathSum (inN : ℕ) (x : Fin inN → Bool) :
    (oneTemplate inN).evalPathSum x = 1 := rfl

/-- Two-vertex constant-`0` template (`numVerts = 2`, `evalPathSum = 0`). -/
def zeroTemplate (inN : ℕ) : SignedDAGTemplate inN where
  numVerts := 2
  hPos := by omega
  edge := fun _ _ => ⟨.constFalse, false⟩
  hForward := fun _ _ h => absurd rfl h

/-- `zeroTemplate inN` evaluates to `0` on every input. -/
theorem zeroTemplate_evalPathSum (inN : ℕ) (x : Fin inN → Bool) :
    (zeroTemplate inN).evalPathSum x = 0 := by
  simp [SignedDAGTemplate.evalPathSum, SignedDAG.pathSum, SignedDAG.dpRevTable,
    SignedDAG.dpRevFold, SignedDAGTemplate.evalDAG, zeroTemplate, SignedEdgeCond.eval,
    DAGEdgeCond.eval]

/-- **`det ∈ GapL` (`det_in_gapL`):**
For any polynomial matrix dimension `dim n` and bit-width `W n` with `dim n * dim n * W n ≤ inLen n`,
the signed two's-complement integer matrix determinant belongs to `GapL`. -/
theorem det_in_gapL {inLen dim W : ℕ → ℕ}
    (hdim : PolyBound inLen dim) (hW : PolyBound inLen W)
    (hlen : ∀ n, dim n * dim n * W n ≤ inLen n) :
    InGapL inLen (fun n x => (detMatrixFromBits (dim n) (W n) (hlen n) x).det) := by
  rw [inGapL_iff_signedDAGTemplate]
  let T : (n : ℕ) → SignedDAGTemplate (inLen n) := fun n =>
    if hn : dim n = 0 then oneTemplate (inLen n)
    else if hw : 1 ≤ W n then bitExpandTemplate hw (clowBitTemplate (dim n) (W n) hn hw (hlen n))
    else zeroTemplate (inLen n)
  refine ⟨T, ?_, ?_⟩
  · have hdim3 : PolyBound inLen (fun n => dim n * dim n * dim n + 1) :=
      polyBound_add (polyBound_mul (polyBound_mul hdim hdim) hdim) (polyBound_const inLen 1)
    have hbd : PolyBound inLen (fun n => (dim n * dim n * dim n + 1) * (2 * W n) + 2) :=
      polyBound_add (polyBound_mul hdim3 (polyBound_mul (polyBound_const inLen 2) hW))
        (polyBound_const inLen 2)
    refine polyBound_mono (fun n => ?_) hbd
    dsimp only [T]
    split_ifs with hn hw
    · dsimp [oneTemplate]; omega
    · dsimp [bitExpandTemplate, clowBitTemplate]; omega
    · dsimp [zeroTemplate]; omega
  · intro n x
    dsimp only [T]
    split_ifs with hn hw
    · rw [oneTemplate_evalPathSum]
      have : IsEmpty (Fin (dim n)) := by rw [hn]; infer_instance
      exact (Matrix.det_isEmpty (A := _)).symm
    · rw [bitExpandTemplate_evalPathSum, clowBitTemplate_evalDAG_pathSum, clowDAG_pathSum_eq_det]
    · rw [zeroTemplate_evalPathSum]
      have hw0 : W n = 0 := by omega
      have hM0 : detMatrixFromBits (dim n) (W n) (hlen n) x = 0 := by
        ext i j; simp [detMatrixFromBits, decodeSignedBits, hw0]
      rw [hM0]
      have : Nonempty (Fin (dim n)) := ⟨⟨0, by omega⟩⟩
      exact (Matrix.det_zero (R := ℤ)).symm

/-- Iterated power template computing `(T.evalPathSum x) ^ k` on `k * T.numVerts + 1` vertices. -/
def powTemplate {inN : ℕ} (T : SignedDAGTemplate inN) : ℕ → SignedDAGTemplate inN
  | 0 => oneTemplate inN
  | k + 1 => mulTemplate (powTemplate T k) T

/-- Vertex count of `powTemplate T k` is `k * T.numVerts + 1`. -/
theorem powTemplate_numVerts {inN : ℕ} (T : SignedDAGTemplate inN) :
    ∀ k : ℕ, (powTemplate T k).numVerts = k * T.numVerts + 1
  | 0 => by simp [powTemplate, oneTemplate]
  | k + 1 => by
      dsimp only [powTemplate, mulTemplate]
      rw [powTemplate_numVerts T k]
      ring

/-- `powTemplate T k` computes `(T.evalPathSum x) ^ k`. -/
theorem powTemplate_evalPathSum {inN : ℕ} (T : SignedDAGTemplate inN) (x : Fin inN → Bool) :
    ∀ k : ℕ, (powTemplate T k).evalPathSum x = (T.evalPathSum x) ^ k
  | 0 => by simp [powTemplate, oneTemplate_evalPathSum]
  | k + 1 => by
      rw [powTemplate, mulTemplate_evalPathSum, powTemplate_evalPathSum T x k, pow_succ]

/-- Four-vertex constant-`2` template (`addTemplate (oneTemplate inN) (oneTemplate inN)`). -/
def twoTemplate (inN : ℕ) : SignedDAGTemplate inN :=
  addTemplate (oneTemplate inN) (oneTemplate inN)

/-- `twoTemplate inN` evaluates to `2` on every input. -/
theorem twoTemplate_evalPathSum (inN : ℕ) (x : Fin inN → Bool) :
    (twoTemplate inN).evalPathSum x = 2 := by
  rw [twoTemplate, addTemplate_evalPathSum, oneTemplate_evalPathSum]; rfl

/-- Constant power-of-two template computing `(2 : ℤ) ^ k` on `4 * k + 1` vertices. -/
def powTwoTemplate (inN k : ℕ) : SignedDAGTemplate inN :=
  powTemplate (twoTemplate inN) k

/-- Vertex count of `powTwoTemplate inN k` is `4 * k + 1`. -/
theorem powTwoTemplate_numVerts (inN k : ℕ) :
    (powTwoTemplate inN k).numVerts = 4 * k + 1 := by
  rw [powTwoTemplate, powTemplate_numVerts]; dsimp [twoTemplate, addTemplate, oneTemplate]; ring

/-- `powTwoTemplate inN k` evaluates to `(2 : ℤ) ^ k` on every input. -/
theorem powTwoTemplate_evalPathSum (inN k : ℕ) (x : Fin inN → Bool) :
    (powTwoTemplate inN k).evalPathSum x = (2 : ℤ) ^ k := by
  rw [powTwoTemplate, powTemplate_evalPathSum, twoTemplate_evalPathSum]

/-- Natural-number constant template built inductively from `zeroTemplate` and `oneTemplate`. -/
def natTemplate (inN : ℕ) : ℕ → SignedDAGTemplate inN
  | 0 => zeroTemplate inN
  | m + 1 => addTemplate (oneTemplate inN) (natTemplate inN m)

/-- `natTemplate inN m` evaluates to `(m : ℤ)` on every input. -/
theorem natTemplate_evalPathSum (inN : ℕ) (x : Fin inN → Bool) :
    ∀ m : ℕ, (natTemplate inN m).evalPathSum x = (m : ℤ)
  | 0 => zeroTemplate_evalPathSum inN x
  | m + 1 => by
      rw [natTemplate, addTemplate_evalPathSum, oneTemplate_evalPathSum,
        natTemplate_evalPathSum inN x m]
      omega

/-- Integer constant template evaluating to any fixed `c : ℤ` on constant-in-`n` vertices. -/
def constTemplate (inN : ℕ) (c : ℤ) : SignedDAGTemplate inN :=
  if c < 0 then negTemplate (natTemplate inN c.natAbs) else natTemplate inN c.natAbs

/-- Vertex count of `constTemplate inN c` is independent of the input bit-length `inN`. -/
theorem constTemplate_numVerts (inN : ℕ) (c : ℤ) :
    (constTemplate inN c).numVerts = (constTemplate 0 c).numVerts := by
  have hnat : ∀ m : ℕ, (natTemplate inN m).numVerts = (natTemplate 0 m).numVerts := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => dsimp only [natTemplate, addTemplate, oneTemplate]; omega
  unfold constTemplate
  split_ifs
  · dsimp only [negTemplate]; rw [hnat]
  · exact hnat c.natAbs

/-- `constTemplate inN c` evaluates to `c` on every input. -/
theorem constTemplate_evalPathSum (inN : ℕ) (c : ℤ) (x : Fin inN → Bool) :
    (constTemplate inN c).evalPathSum x = c := by
  unfold constTemplate
  split_ifs with hc
  · rw [negTemplate_evalPathSum, natTemplate_evalPathSum]; omega
  · rw [natTemplate_evalPathSum]; omega

/-- Sums a list of `SignedDAGTemplate`s via `addTemplate`. -/
def sumTemplateList {inN : ℕ} : List (SignedDAGTemplate inN) → SignedDAGTemplate inN
  | [] => zeroTemplate inN
  | T :: Ts => addTemplate T (sumTemplateList Ts)

/-- Vertex-count upper bound for `sumTemplateList`: if every element has `≤ B` vertices, the sum
has at most `Ts.length * (B + 2) + 2` vertices. -/
theorem sumTemplateList_numVerts {inN : ℕ} (B : ℕ) :
    ∀ Ts : List (SignedDAGTemplate inN),
      (∀ T ∈ Ts, T.numVerts ≤ B) →
      (sumTemplateList Ts).numVerts ≤ Ts.length * (B + 2) + 2
  | [], _ => by simp [sumTemplateList, zeroTemplate]
  | T :: Ts, hB => by
      dsimp only [sumTemplateList, addTemplate, List.length_cons]
      have h1 : T.numVerts ≤ B := hB T List.mem_cons_self
      have h2 := sumTemplateList_numVerts B Ts (fun U hU => hB U (List.mem_cons_of_mem _ hU))
      have hr : (Ts.length + 1) * (B + 2) + 2 = B + (Ts.length * (B + 2) + 2) + 2 := by ring
      omega

/-- `sumTemplateList Ts` evaluates to `(Ts.map (fun T => T.evalPathSum x)).sum`. -/
theorem sumTemplateList_evalPathSum {inN : ℕ} (x : Fin inN → Bool) :
    ∀ Ts : List (SignedDAGTemplate inN),
      (sumTemplateList Ts).evalPathSum x = (Ts.map (fun T => T.evalPathSum x)).sum
  | [] => zeroTemplate_evalPathSum inN x
  | T :: Ts => by
      rw [sumTemplateList, addTemplate_evalPathSum, sumTemplateList_evalPathSum x Ts]
      rfl

/-- Multiplies a list of `SignedDAGTemplate`s via `mulTemplate`. -/
def prodTemplateList {inN : ℕ} : List (SignedDAGTemplate inN) → SignedDAGTemplate inN
  | [] => oneTemplate inN
  | T :: Ts => mulTemplate T (prodTemplateList Ts)

/-- Vertex-count upper bound for `prodTemplateList`: if every element has `≤ B` vertices, the
product has at most `Ts.length * B + 1` vertices. -/
theorem prodTemplateList_numVerts {inN : ℕ} (B : ℕ) :
    ∀ Ts : List (SignedDAGTemplate inN),
      (∀ T ∈ Ts, T.numVerts ≤ B) →
      (prodTemplateList Ts).numVerts ≤ Ts.length * B + 1
  | [], _ => by simp [prodTemplateList, oneTemplate]
  | T :: Ts, hB => by
      dsimp only [prodTemplateList, mulTemplate, List.length_cons]
      have h1 : T.numVerts ≤ B := hB T List.mem_cons_self
      have h2 := prodTemplateList_numVerts B Ts (fun U hU => hB U (List.mem_cons_of_mem _ hU))
      have hr : (Ts.length + 1) * B + 1 = B + (Ts.length * B + 1) := by ring
      omega

/-- `prodTemplateList Ts` evaluates to `(Ts.map (fun T => T.evalPathSum x)).prod`. -/
theorem prodTemplateList_evalPathSum {inN : ℕ} (x : Fin inN → Bool) :
    ∀ Ts : List (SignedDAGTemplate inN),
      (prodTemplateList Ts).evalPathSum x = (Ts.map (fun T => T.evalPathSum x)).prod
  | [] => oneTemplate_evalPathSum inN x
  | T :: Ts => by
      rw [prodTemplateList, mulTemplate_evalPathSum, prodTemplateList_evalPathSum x Ts]
      rfl

/-- Every `#L` function (cast to `ℤ`) belongs to `GapL`. -/
theorem gapL_of_sharpL {inLen : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℕ}
    (hf : InSharpL inLen f) : InGapL inLen (fun n x => (f n x : ℤ)) := by
  obtain ⟨T, hp, hev⟩ := hf
  rw [inGapL_iff_signedDAGTemplate]
  exact ⟨fun n => (T n).toSigned, hp, fun n x => by
    rw [CountingDAGTemplate.evalPathSum_toSigned, hev n x]⟩

/-- Constant integer functions belong to `GapL`. -/
theorem gapL_const (inLen : ℕ → ℕ) (c : ℤ) : InGapL inLen (fun _ _ => c) := by
  rw [inGapL_iff_signedDAGTemplate]
  refine ⟨fun n => constTemplate (inLen n) c, ?_,
    fun n x => constTemplate_evalPathSum (inLen n) c x⟩
  exact polyBound_mono (fun n => by rw [constTemplate_numVerts]) (polyBound_const inLen _)

/-- Polynomial-exponent powers of two `2 ^ (k n)` (with `PolyBound inLen k`) belong to `GapL`. -/
theorem gapL_pow_two {inLen k : ℕ → ℕ} (hk : PolyBound inLen k) :
    InGapL inLen (fun n _ => (2 : ℤ) ^ k n) := by
  rw [inGapL_iff_signedDAGTemplate]
  refine ⟨fun n => powTwoTemplate (inLen n) (k n), ?_,
    fun n x => powTwoTemplate_evalPathSum (inLen n) (k n) x⟩
  exact polyBound_mono (fun n => by rw [powTwoTemplate_numVerts])
    (polyBound_add (polyBound_mul (polyBound_const inLen 4) hk) (polyBound_const inLen 1))

/-- `GapL` is closed under pointwise addition. -/
theorem gapL_add {inLen : ℕ → ℕ} {f g : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) (hg : InGapL inLen g) :
    InGapL inLen (fun n x => f n x + g n x) := by
  rw [inGapL_iff_signedDAGTemplate] at hf hg ⊢
  obtain ⟨Tf, hpf, hevf⟩ := hf
  obtain ⟨Tg, hpg, hevg⟩ := hg
  refine ⟨fun n => addTemplate (Tf n) (Tg n), ?_, fun n x => by
    rw [addTemplate_evalPathSum, hevf, hevg]⟩
  exact polyBound_add (polyBound_add hpf hpg) (polyBound_const inLen 2)

/-- `GapL` is closed under pointwise negation. -/
theorem gapL_neg {inLen : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) :
    InGapL inLen (fun n x => -f n x) := by
  rw [inGapL_iff_signedDAGTemplate] at hf ⊢
  obtain ⟨Tf, hpf, hevf⟩ := hf
  refine ⟨fun n => negTemplate (Tf n), ?_, fun n x => by
    rw [negTemplate_evalPathSum, hevf]⟩
  exact polyBound_add hpf (polyBound_const inLen 1)

/-- `GapL` is closed under pointwise subtraction. -/
theorem gapL_sub {inLen : ℕ → ℕ} {f g : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) (hg : InGapL inLen g) :
    InGapL inLen (fun n x => f n x - g n x) := by
  simpa only [sub_eq_add_neg] using gapL_add hf (gapL_neg hg)

/-- `GapL` is closed under pointwise multiplication. -/
theorem gapL_mul {inLen : ℕ → ℕ} {f g : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) (hg : InGapL inLen g) :
    InGapL inLen (fun n x => f n x * g n x) := by
  rw [inGapL_iff_signedDAGTemplate] at hf hg ⊢
  obtain ⟨Tf, hpf, hevf⟩ := hf
  obtain ⟨Tg, hpg, hevg⟩ := hg
  refine ⟨fun n => mulTemplate (Tf n) (Tg n), polyBound_add hpf hpg, fun n x => by
    rw [mulTemplate_evalPathSum, hevf, hevg]⟩

/-- `GapL` is closed under fixed natural-number powers `f ^ k`. -/
theorem gapL_pow {inLen : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) (k : ℕ) :
    InGapL inLen (fun n x => (f n x) ^ k) := by
  rw [inGapL_iff_signedDAGTemplate] at hf ⊢
  obtain ⟨Tf, hpf, hevf⟩ := hf
  refine ⟨fun n => powTemplate (Tf n) k, ?_, fun n x => by
    rw [powTemplate_evalPathSum, hevf]⟩
  exact polyBound_mono (fun n => by rw [powTemplate_numVerts])
    (polyBound_add (polyBound_mul (polyBound_const inLen k) hpf) (polyBound_const inLen 1))

/-- `GapL` is closed under arbitrary finite sums `∑ i ∈ s, F i`. -/
theorem gapL_finset_sum {ι : Type*} [DecidableEq ι] {inLen : ℕ → ℕ}
    (s : Finset ι) (F : ι → (n : ℕ) → (Fin (inLen n) → Bool) → ℤ)
    (hF : ∀ i ∈ s, InGapL inLen (F i)) :
    InGapL inLen (fun n x => ∑ i ∈ s, F i n x) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using gapL_const inLen 0
  | @insert a s ha ih =>
      have ha' := hF a (Finset.mem_insert_self a s)
      have hs' := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have hadd := gapL_add ha' hs'
      have heq : (fun n x => ∑ i ∈ insert a s, F i n x) =
          (fun n x => F a n x + ∑ i ∈ s, F i n x) := by
        funext n x; exact Finset.sum_insert ha
      rwa [heq]

/-- `GapL` is closed under arbitrary finite products `∏ i ∈ s, F i`. -/
theorem gapL_finset_prod {ι : Type*} [DecidableEq ι] {inLen : ℕ → ℕ}
    (s : Finset ι) (F : ι → (n : ℕ) → (Fin (inLen n) → Bool) → ℤ)
    (hF : ∀ i ∈ s, InGapL inLen (F i)) :
    InGapL inLen (fun n x => ∏ i ∈ s, F i n x) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using gapL_const inLen 1
  | @insert a s ha ih =>
      have ha' := hF a (Finset.mem_insert_self a s)
      have hs' := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have hmul := gapL_mul ha' hs'
      have heq : (fun n x => ∏ i ∈ insert a s, F i n x) =
          (fun n x => F a n x * ∏ i ∈ s, F i n x) := by
        funext n x; exact Finset.prod_insert ha
      rwa [heq]

/-- `GapL` is closed under polynomial-length uniform sums `∑ i : Fin (m n), F n i x`
whose factor templates satisfy a uniform polynomial vertex bound `B n`. -/
theorem gapL_poly_sum {inLen m B : ℕ → ℕ}
    (hm : PolyBound inLen m) (hB : PolyBound inLen B)
    (T : (n : ℕ) → Fin (m n) → SignedDAGTemplate (inLen n))
    (hT : ∀ n i, (T n i).numVerts ≤ B n) :
    InGapL inLen (fun n x => ∑ i : Fin (m n), (T n i).evalPathSum x) := by
  rw [inGapL_iff_signedDAGTemplate]
  refine ⟨fun n => sumTemplateList ((List.finRange (m n)).map (T n)), ?_, ?_⟩
  · refine polyBound_mono (fun n => ?_)
      (polyBound_add (polyBound_mul hm (polyBound_add hB (polyBound_const inLen 2)))
        (polyBound_const inLen 2))
    have hlen : ((List.finRange (m n)).map (T n)).length = m n := by simp
    have hle := sumTemplateList_numVerts (B n) ((List.finRange (m n)).map (T n)) (by
      intro U hU
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
      exact hT n i)
    rwa [hlen] at hle
  · intro n x
    rw [sumTemplateList_evalPathSum, List.map_map]
    simpa [Function.comp_def] using
      (Fin.sum_univ_def (fun i : Fin (m n) => (T n i).evalPathSum x)).symm

/-- `GapL` is closed under polynomial-length uniform products `∏ i : Fin (m n), F n i x`
whose factor templates satisfy a uniform polynomial vertex bound `B n`. -/
theorem gapL_poly_prod {inLen m B : ℕ → ℕ}
    (hm : PolyBound inLen m) (hB : PolyBound inLen B)
    (T : (n : ℕ) → Fin (m n) → SignedDAGTemplate (inLen n))
    (hT : ∀ n i, (T n i).numVerts ≤ B n) :
    InGapL inLen (fun n x => ∏ i : Fin (m n), (T n i).evalPathSum x) := by
  rw [inGapL_iff_signedDAGTemplate]
  refine ⟨fun n => prodTemplateList ((List.finRange (m n)).map (T n)), ?_, ?_⟩
  · refine polyBound_mono (fun n => ?_)
      (polyBound_add (polyBound_mul hm hB) (polyBound_const inLen 1))
    have hlen : ((List.finRange (m n)).map (T n)).length = m n := by simp
    have hle := prodTemplateList_numVerts (B n) ((List.finRange (m n)).map (T n)) (by
      intro U hU
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
      exact hT n i)
    rwa [hlen] at hle
  · intro n x
    rw [prodTemplateList_evalPathSum, List.map_map]
    simpa [Function.comp_def] using
      (Fin.prod_univ_def (fun i : Fin (m n) => (T n i).evalPathSum x)).symm

/-- **Polynomial-Bit Magnitude Bound for `GapL` (`gapL_abs_le_two_pow`):**
Every `GapL` function `f` has a polynomially bounded bit-length `B n` such that
`|f n x| < 2 ^ (B n)` (and hence `|f n x| ≤ 2 ^ (B n)`) for all `n` and `x`. -/
theorem gapL_abs_le_two_pow {inLen : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) :
    ∃ B : ℕ → ℕ, PolyBound inLen B ∧ ∀ n x, |f n x| < (2 : ℤ) ^ B n := by
  rw [inGapL_iff_signedDAGTemplate] at hf
  obtain ⟨T, hpT, hfT⟩ := hf
  refine ⟨fun n => (T n).numVerts, hpT, fun n x => ?_⟩
  rw [← hfT n x]
  exact SignedDAG.abs_pathSum_lt_two_pow ((T n).evalDAG x) ((T n).evalDAG_isUnit x)

/-! ## Section 3: Exact Counting Logspace Inclusion Chain (`NL`, `co-NL`, `C=L`, `co-C=L`, `PL`) -/

/-- **`NL ⊆ co-C=L` (`inNL_subset_inCoCeqL`):**
Every `NL` language is witnessed by a `#L` function `f ≥ 0` with `L x ↔ f x > 0 ↔ (f x : ℤ) ≠ 0`. -/
theorem inNL_subset_inCoCeqL {inLen : ℕ → ℕ} {L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (hL : InNL inLen L) : InCoCeqL inLen L := by
  obtain ⟨f, hf, hiff⟩ := hL
  refine ⟨fun n x => (f n x : ℤ), gapL_of_sharpL hf, fun n x => ?_⟩
  dsimp only
  rw [hiff n x]
  omega

/-- **`co-NL ⊆ C=L` (`inCoNL_subset_inCeqL`):**
Every `co-NL` language is witnessed by a `#L` function `f ≥ 0` with `L x ↔ f x = 0 ↔ (f x : ℤ) = 0`. -/
theorem inCoNL_subset_inCeqL {inLen : ℕ → ℕ} {L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (hL : InCoNL inLen L) : InCeqL inLen L := by
  obtain ⟨f, hf, hiff⟩ := hL
  refine ⟨fun n x => (f n x : ℤ), gapL_of_sharpL hf, fun n x => ?_⟩
  dsimp only
  rw [hiff n x]
  omega

/-- **`C=L ⊆ PL` (`inCeqL_subset_inPL`):**
For every `f ∈ GapL`, `f = 0 ↔ 1 - 2 * f^2 > 0`, and `1 - 2 * f^2 ∈ GapL`. -/
theorem inCeqL_subset_inPL {inLen : ℕ → ℕ} {L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (hL : InCeqL inLen L) : InPL inLen L := by
  obtain ⟨f, hf, hiff⟩ := hL
  refine ⟨fun n x => 1 - 2 * (f n x) ^ 2,
    gapL_sub (gapL_const inLen 1) (gapL_mul (gapL_const inLen 2) (gapL_pow hf 2)),
    fun n x => ?_⟩
  dsimp only
  rw [hiff n x]
  constructor
  · intro h0; rw [h0]; norm_num
  · intro hpos
    by_contra hne
    have hsq : 1 ≤ (f n x) ^ 2 := by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    linarith

/-- **`co-C=L ⊆ PL` (`inCoCeqL_subset_inPL`):**
For every `f ∈ GapL`, `f ≠ 0 ↔ 2 * f^2 - 1 > 0`, and `2 * f^2 - 1 ∈ GapL`. -/
theorem inCoCeqL_subset_inPL {inLen : ℕ → ℕ} {L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (hL : InCoCeqL inLen L) : InPL inLen L := by
  obtain ⟨f, hf, hiff⟩ := hL
  refine ⟨fun n x => 2 * (f n x) ^ 2 - 1,
    gapL_sub (gapL_mul (gapL_const inLen 2) (gapL_pow hf 2)) (gapL_const inLen 1),
    fun n x => ?_⟩
  dsimp only
  rw [hiff n x]
  constructor
  · intro hne
    have hsq : 1 ≤ (f n x) ^ 2 := by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
    linarith
  · intro hpos h0
    rw [h0] at hpos
    norm_num at hpos

/-- `C=L` is closed under conjunction via `f^2 + g^2 = 0 ↔ f = 0 ∧ g = 0`. -/
theorem inCeqL_and {inLen : ℕ → ℕ} {L₁ L₂ : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (h₁ : InCeqL inLen L₁) (h₂ : InCeqL inLen L₂) :
    InCeqL inLen (fun n x => L₁ n x ∧ L₂ n x) := by
  obtain ⟨f, hf, hiff1⟩ := h₁
  obtain ⟨g, hg, hiff2⟩ := h₂
  refine ⟨fun n x => (f n x) ^ 2 + (g n x) ^ 2,
    gapL_add (gapL_pow hf 2) (gapL_pow hg 2), fun n x => ?_⟩
  dsimp only
  rw [hiff1 n x, hiff2 n x]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; norm_num
  · intro hsum
    have hfs : 0 ≤ (f n x) ^ 2 := sq_nonneg _
    have hgs : 0 ≤ (g n x) ^ 2 := sq_nonneg _
    exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩

/-- `C=L` is closed under disjunction via `f * g = 0 ↔ f = 0 ∨ g = 0`. -/
theorem inCeqL_or {inLen : ℕ → ℕ} {L₁ L₂ : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (h₁ : InCeqL inLen L₁) (h₂ : InCeqL inLen L₂) :
    InCeqL inLen (fun n x => L₁ n x ∨ L₂ n x) := by
  obtain ⟨f, hf, hiff1⟩ := h₁
  obtain ⟨g, hg, hiff2⟩ := h₂
  refine ⟨fun n x => f n x * g n x, gapL_mul hf hg, fun n x => ?_⟩
  dsimp only
  rw [hiff1 n x, hiff2 n x, mul_eq_zero]

/-- `PL` is closed under complementation via `¬ (f > 0) ↔ 1 - 2 * f > 0`. -/
theorem inPL_compl {inLen : ℕ → ℕ} {L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (hL : InPL inLen L) : InPL inLen (fun n x => ¬ L n x) := by
  obtain ⟨f, hf, hiff⟩ := hL
  refine ⟨fun n x => 1 - 2 * f n x,
    gapL_sub (gapL_const inLen 1) (gapL_mul (gapL_const inLen 2) hf), fun n x => ?_⟩
  dsimp only
  rw [hiff n x]
  omega

/-- Bundled exact counting logspace inclusions of Allender–Ogihara (1996):
`NL ⊆ co-C=L ⊆ PL`, `co-NL ⊆ C=L ⊆ PL`, `C=L` closed under `∧`/`∨`, and `PL` closed under `¬`. -/
theorem ao96_counting_logspace_inclusions {inLen : ℕ → ℕ} :
    (∀ L, InNL inLen L → InCoCeqL inLen L) ∧
    (∀ L, InCoNL inLen L → InCeqL inLen L) ∧
    (∀ L, InCeqL inLen L → InPL inLen L) ∧
    (∀ L, InCoCeqL inLen L → InPL inLen L) ∧
    (∀ L, InNL inLen L → InPL inLen L) ∧
    (∀ L, InCoNL inLen L → InPL inLen L) ∧
    (∀ L₁ L₂, InCeqL inLen L₁ → InCeqL inLen L₂ → InCeqL inLen (fun n x => L₁ n x ∧ L₂ n x)) ∧
    (∀ L₁ L₂, InCeqL inLen L₁ → InCeqL inLen L₂ → InCeqL inLen (fun n x => L₁ n x ∨ L₂ n x)) ∧
    (∀ L, InPL inLen L → InPL inLen (fun n x => ¬ L n x)) :=
  ⟨fun _ => inNL_subset_inCoCeqL,
   fun _ => inCoNL_subset_inCeqL,
   fun _ => inCeqL_subset_inPL,
   fun _ => inCoCeqL_subset_inPL,
   fun _ h => inCoCeqL_subset_inPL (inNL_subset_inCoCeqL h),
   fun _ h => inCeqL_subset_inPL (inCoNL_subset_inCeqL h),
   fun _ _ => inCeqL_and,
   fun _ _ => inCeqL_or,
   fun _ => inPL_compl⟩

/-! ## Section 4: Pure-`ℤ` Beigel–Reingold–Spielman Newman Sign Approximation & `PL` Closure -/

/-- Pure-integer Newman polynomial `P_m(x) = ∏_{i=0}^{m} (x + 2^i)` over `ℤ`. -/
def newmanPoly (m : ℕ) (x : ℤ) : ℤ :=
  ∏ i ∈ Finset.range (m + 1), (x + (2 : ℤ) ^ i)

/-- Cubed Newman polynomial `Q_m(x) = P_m(x)^3` over `ℤ`, amplifying the sign ratio from `1/3`
to `1/27` so cleared-denominator rational conjunction stays strictly sign-separating over `ℤ`. -/
def newmanQ (m : ℕ) (x : ℤ) : ℤ :=
  (newmanPoly m x) ^ 3

/-- Pure-integer cleared-denominator conjunction sign polynomial
`2 (Q_m(a) - Q_m(-a)) (Q_m(b) + Q_m(-b)) + 2 (Q_m(a) + Q_m(-a)) (Q_m(b) - Q_m(-b))`
`- (Q_m(a) + Q_m(-a)) (Q_m(b) + Q_m(-b))` implementing `sign(a) + sign(b) - 1/2 > 0` in `ℤ`. -/
def andSignPoly (m : ℕ) (a b : ℤ) : ℤ :=
  let Da := newmanQ m a - newmanQ m (-a)
  let Sa := newmanQ m a + newmanQ m (-a)
  let Db := newmanQ m b - newmanQ m (-b)
  let Sb := newmanQ m b + newmanQ m (-b)
  2 * Da * Sb + 2 * Sa * Db - Sa * Sb

/-- For `x ≥ 1`, every factor `x + 2^i` is positive, so `newmanPoly m x > 0`. -/
theorem newmanPoly_pos (m : ℕ) {x : ℤ} (hx : 1 ≤ x) : 0 < newmanPoly m x := by
  unfold newmanPoly
  refine Finset.prod_pos fun i _ => ?_
  have h2 : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  linarith

/-- Every integer `1 ≤ x ≤ 2^m` lies in a dyadic interval `[2^j, 2^(j+1)]` with `j ≤ m`. -/
theorem exists_dyadic_bracket :
    ∀ (m : ℕ) {x : ℤ}, 1 ≤ x → x ≤ (2 : ℤ) ^ m →
      ∃ j ≤ m, (2 : ℤ) ^ j ≤ x ∧ x ≤ (2 : ℤ) ^ (j + 1)
  | 0, x, hx1, hxm => ⟨0, le_rfl, by simpa using hx1, by norm_num at hxm ⊢; linarith⟩
  | m + 1, x, hx1, hxm => by
      by_cases hle : x ≤ (2 : ℤ) ^ m
      · obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_bracket m hx1 hle
        exact ⟨j, by omega, hlo, hhi⟩
      · refine ⟨m, by omega, by linarith, hxm⟩

/-- Pure-integer Newman ratio bound: for every `1 ≤ x ≤ 2^m`,
`3 * |newmanPoly m (-x)| ≤ newmanPoly m x`. -/
theorem abs_newmanPoly_neg_le (m : ℕ) {x : ℤ} (hx1 : 1 ≤ x) (hxm : x ≤ (2 : ℤ) ^ m) :
    3 * |newmanPoly m (-x)| ≤ newmanPoly m x := by
  obtain ⟨j, hj, hlo, hhi⟩ := exists_dyadic_bracket m hx1 hxm
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  unfold newmanPoly
  rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ hj_mem, ← Finset.mul_prod_erase _ _ hj_mem]
  have hfac_j : 3 * |-x + (2 : ℤ) ^ j| ≤ x + (2 : ℤ) ^ j := by
    have hpow : (2 : ℤ) ^ (j + 1) = 2 * (2 : ℤ) ^ j := by rw [pow_succ']
    have hnonpos : -x + (2 : ℤ) ^ j ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith
  have hrest :
      (∏ i ∈ (Finset.range (m + 1)).erase j, |-x + (2 : ℤ) ^ i|) ≤
        ∏ i ∈ (Finset.range (m + 1)).erase j, (x + (2 : ℤ) ^ i) := by
    have hgen : ∀ s : Finset ℕ, (∏ i ∈ s, |-x + (2 : ℤ) ^ i|) ≤ ∏ i ∈ s, (x + (2 : ℤ) ^ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have h2a : (0 : ℤ) < (2 : ℤ) ^ a := by positivity
          have ha_le : |-x + (2 : ℤ) ^ a| ≤ x + (2 : ℤ) ^ a := by
            rw [abs_le]; constructor <;> linarith
          have hnn : 0 ≤ ∏ i ∈ s, |-x + (2 : ℤ) ^ i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
          exact mul_le_mul ha_le ih hnn (by linarith)
    exact hgen _
  have hprod_nonneg : 0 ≤ ∏ i ∈ (Finset.range (m + 1)).erase j, |-x + (2 : ℤ) ^ i| :=
    Finset.prod_nonneg fun i _ => abs_nonneg _
  have h2j : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  have hpos_j : 0 ≤ x + (2 : ℤ) ^ j := by linarith
  calc 3 * (|-x + (2 : ℤ) ^ j| * ∏ i ∈ (Finset.range (m + 1)).erase j, |-x + (2 : ℤ) ^ i|)
      = (3 * |-x + (2 : ℤ) ^ j|) * ∏ i ∈ (Finset.range (m + 1)).erase j, |-x + (2 : ℤ) ^ i| := by
          ring
    _ ≤ (x + (2 : ℤ) ^ j) * ∏ i ∈ (Finset.range (m + 1)).erase j, (x + (2 : ℤ) ^ i) :=
          mul_le_mul hfac_j hrest hprod_nonneg hpos_j

/-- Cubed Newman ratio bound: for every `1 ≤ x ≤ 2^m`,
`27 * |newmanQ m (-x)| ≤ newmanQ m x`. -/
theorem newmanQ_ratio_bound (m : ℕ) {x : ℤ} (hx1 : 1 ≤ x) (hxm : x ≤ (2 : ℤ) ^ m) :
    27 * |newmanQ m (-x)| ≤ newmanQ m x := by
  have h1 := abs_newmanPoly_neg_le m hx1 hxm
  have hnn : 0 ≤ 3 * |newmanPoly m (-x)| := by positivity
  have hcube : (3 * |newmanPoly m (-x)|) ^ 3 ≤ (newmanPoly m x) ^ 3 :=
    pow_le_pow_left₀ hnn h1 3
  have habs : |newmanQ m (-x)| = |newmanPoly m (-x)| ^ 3 := by
    unfold newmanQ; exact abs_pow (newmanPoly m (-x)) 3
  unfold newmanQ at *
  rw [habs]
  have h27 : (3 * |newmanPoly m (-x)|) ^ 3 = 27 * |newmanPoly m (-x)| ^ 3 := by ring
  linarith

/-- Positive-side Newman sign-approximation bounds: for `1 ≤ x ≤ 2^m`, setting
`S = Q_m(x) + Q_m(-x)` and `D = Q_m(x) - Q_m(-x)`, we have `0 < S`, `13 * S ≤ 14 * D`, and
`13 * D ≤ 14 * S`. -/
theorem newmanQ_pos_bounds (m : ℕ) {x : ℤ} (hx1 : 1 ≤ x) (hxm : x ≤ (2 : ℤ) ^ m) :
    0 < newmanQ m x + newmanQ m (-x) ∧
    13 * (newmanQ m x + newmanQ m (-x)) ≤ 14 * (newmanQ m x - newmanQ m (-x)) ∧
    13 * (newmanQ m x - newmanQ m (-x)) ≤ 14 * (newmanQ m x + newmanQ m (-x)) := by
  have hpos : 0 < newmanQ m x := pow_pos (newmanPoly_pos m hx1) 3
  have hrat := newmanQ_ratio_bound m hx1 hxm
  have hlo : -(newmanQ m x) ≤ 27 * newmanQ m (-x) := by
    have := neg_abs_le (newmanQ m (-x)); linarith
  have hhi : 27 * newmanQ m (-x) ≤ newmanQ m x := by
    have := le_abs_self (newmanQ m (-x)); linarith
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Negative-side Newman sign-approximation bounds: for `-2^m ≤ x ≤ -1`, setting
`S = Q_m(x) + Q_m(-x)` and `D = Q_m(x) - Q_m(-x)`, we have `0 < S`, `14 * D ≤ -13 * S`, and
`-14 * S ≤ 13 * D`. -/
theorem newmanQ_neg_bounds (m : ℕ) {x : ℤ} (hxlo : -((2 : ℤ) ^ m) ≤ x) (hxhi : x ≤ -1) :
    0 < newmanQ m x + newmanQ m (-x) ∧
    14 * (newmanQ m x - newmanQ m (-x)) ≤ -(13 * (newmanQ m x + newmanQ m (-x))) ∧
    -(14 * (newmanQ m x + newmanQ m (-x))) ≤ 13 * (newmanQ m x - newmanQ m (-x)) := by
  have hb := newmanQ_pos_bounds m (x := -x) (by linarith) (by linarith)
  simp only [neg_neg] at hb
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Exact Pure-`ℤ` Conjunction Sign Separation (`andSignPoly_pos_iff`):**
For every `a, b ∈ [-2^m, 2^m] \ {0}`, `andSignPoly m a b > 0 ↔ a > 0 ∧ b > 0`. -/
theorem andSignPoly_pos_iff (m : ℕ) {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (haB : |a| ≤ (2 : ℤ) ^ m) (hbB : |b| ≤ (2 : ℤ) ^ m) :
    0 < andSignPoly m a b ↔ 0 < a ∧ 0 < b := by
  unfold andSignPoly
  set Da := newmanQ m a - newmanQ m (-a)
  set Sa := newmanQ m a + newmanQ m (-a)
  set Db := newmanQ m b - newmanQ m (-b)
  set Sb := newmanQ m b + newmanQ m (-b)
  have h182 : 182 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) =
      28 * (13 * Da) * Sb + 26 * Sa * (14 * Db) - 182 * Sa * Sb := by ring
  have h182' : 182 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) =
      26 * (14 * Da) * Sb + 28 * Sa * (13 * Db) - 182 * Sa * Sb := by ring
  have h14 : 14 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) =
      2 * (14 * Da) * Sb + 2 * Sa * (14 * Db) - 14 * Sa * Sb := by ring
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · have hba := newmanQ_neg_bounds m (x := a) (by linarith [neg_abs_le a]) (by omega)
    rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
    · have hbb := newmanQ_neg_bounds m (x := b) (by linarith [neg_abs_le b]) (by omega)
      have hneg : 14 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) < 0 := by
        rw [h14]
        nlinarith [hba.1, hba.2.1, hbb.1, hbb.2.1]
      constructor
      · intro hpos; linarith
      · intro h; omega
    · have hbb := newmanQ_pos_bounds m (x := b) (by omega) (by linarith [le_abs_self b])
      have hneg : 182 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) < 0 := by
        rw [h182']
        nlinarith [hba.1, hba.2.1, hbb.1, hbb.2.2]
      constructor
      · intro hpos; linarith
      · intro h; omega
  · have hba := newmanQ_pos_bounds m (x := a) (by omega) (by linarith [le_abs_self a])
    rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
    · have hbb := newmanQ_neg_bounds m (x := b) (by linarith [neg_abs_le b]) (by omega)
      have hneg : 182 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) < 0 := by
        rw [h182]
        nlinarith [hba.1, hba.2.2, hbb.1, hbb.2.1]
      constructor
      · intro hpos; linarith
      · intro h; omega
    · have hbb := newmanQ_pos_bounds m (x := b) (by omega) (by linarith [le_abs_self b])
      have hpos : 0 < 14 * (2 * Da * Sb + 2 * Sa * Db - Sa * Sb) := by
        rw [h14]
        nlinarith [hba.1, hba.2.1, hbb.1, hbb.2.1]
      constructor
      · intro _; exact ⟨ha_pos, hb_pos⟩
      · intro _; linarith

/-- Evaluating `newmanPoly (m n) (f n x)` preserves `GapL` whenever `f ∈ GapL` and `m` is
polynomially bounded in `inLen n`. -/
theorem inGapL_newmanPoly {inLen m : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hm : PolyBound inLen m) (hf : InGapL inLen f) :
    InGapL inLen (fun n x => newmanPoly (m n) (f n x)) := by
  rw [inGapL_iff_signedDAGTemplate] at hf
  obtain ⟨Tf, hpTf, hTf⟩ := hf
  have hfac : InGapL inLen (fun n x =>
      ∏ i : Fin (m n + 1), (addTemplate (Tf n) (powTwoTemplate (inLen n) i.val)).evalPathSum x) :=
    gapL_poly_prod (polyBound_add hm (polyBound_const inLen 1))
      (polyBound_add (polyBound_add hpTf
        (polyBound_add (polyBound_mul (polyBound_const inLen 4) hm) (polyBound_const inLen 1)))
        (polyBound_const inLen 2))
      (fun n i => addTemplate (Tf n) (powTwoTemplate (inLen n) i.val))
      (fun n i => by
        dsimp only [addTemplate]
        rw [powTwoTemplate_numVerts]
        have hi : i.val ≤ m n := by omega
        omega)
  have heq : (fun n x => ∏ i : Fin (m n + 1),
      (addTemplate (Tf n) (powTwoTemplate (inLen n) i.val)).evalPathSum x) =
      (fun n x => newmanPoly (m n) (f n x)) := by
    funext n x
    unfold newmanPoly
    rw [← Fin.prod_univ_eq_prod_range (fun i => f n x + (2 : ℤ) ^ i) (m n + 1)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [addTemplate_evalPathSum, hTf n x, powTwoTemplate_evalPathSum]
  rwa [← heq]

/-- Evaluating `newmanQ (m n) (f n x)` preserves `GapL`. -/
theorem inGapL_newmanQ {inLen m : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hm : PolyBound inLen m) (hf : InGapL inLen f) :
    InGapL inLen (fun n x => newmanQ (m n) (f n x)) :=
  gapL_pow (inGapL_newmanPoly hm hf) 3

/-- Evaluating `andSignPoly (m n) (a n x) (b n x)` preserves `GapL`. -/
theorem inGapL_andSignPoly {inLen m : ℕ → ℕ} {a b : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hm : PolyBound inLen m) (ha : InGapL inLen a) (hb : InGapL inLen b) :
    InGapL inLen (fun n x => andSignPoly (m n) (a n x) (b n x)) := by
  have hQa := inGapL_newmanQ hm ha
  have hQna := inGapL_newmanQ hm (gapL_neg ha)
  have hQb := inGapL_newmanQ hm hb
  have hQnb := inGapL_newmanQ hm (gapL_neg hb)
  have hDa := gapL_sub hQa hQna
  have hSa := gapL_add hQa hQna
  have hDb := gapL_sub hQb hQnb
  have hSb := gapL_add hQb hQnb
  exact gapL_sub
    (gapL_add
      (gapL_mul (gapL_mul (gapL_const inLen 2) hDa) hSb)
      (gapL_mul (gapL_mul (gapL_const inLen 2) hSa) hDb))
    (gapL_mul hSa hSb)

/-- **`PL` is closed under intersection (`inPL_and`):**
Shifting `f, g ∈ GapL` to odd non-vanishing integers `a = 2f - 1`, `b = 2g - 1` and applying
`andSignPoly` yields a `GapL` witness for `L₁ ∧ L₂`. -/
theorem inPL_and {inLen : ℕ → ℕ} {L₁ L₂ : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (h₁ : InPL inLen L₁) (h₂ : InPL inLen L₂) :
    InPL inLen (fun n x => L₁ n x ∧ L₂ n x) := by
  obtain ⟨f, hf, hiff1⟩ := h₁
  obtain ⟨g, hg, hiff2⟩ := h₂
  let a : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ := fun n x => 2 * f n x - 1
  let b : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ := fun n x => 2 * g n x - 1
  have ha : InGapL inLen a :=
    gapL_sub (gapL_mul (gapL_const inLen 2) hf) (gapL_const inLen 1)
  have hb : InGapL inLen b :=
    gapL_sub (gapL_mul (gapL_const inLen 2) hg) (gapL_const inLen 1)
  obtain ⟨Ba, hpBa, hBa⟩ := gapL_abs_le_two_pow ha
  obtain ⟨Bb, hpBb, hBb⟩ := gapL_abs_le_two_pow hb
  let m : ℕ → ℕ := fun n => Ba n + Bb n
  have hm : PolyBound inLen m := polyBound_add hpBa hpBb
  refine ⟨fun n x => andSignPoly (m n) (a n x) (b n x), inGapL_andSignPoly hm ha hb, fun n x => ?_⟩
  have ha0 : a n x ≠ 0 := by dsimp only [a]; omega
  have hb0 : b n x ≠ 0 := by dsimp only [b]; omega
  have haM : |a n x| ≤ (2 : ℤ) ^ m n := by
    have hpow : (2 : ℤ) ^ Ba n ≤ (2 : ℤ) ^ m n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right _ _)
    linarith [hBa n x]
  have hbM : |b n x| ≤ (2 : ℤ) ^ m n := by
    have hpow : (2 : ℤ) ^ Bb n ≤ (2 : ℤ) ^ m n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
    linarith [hBb n x]
  dsimp only
  rw [andSignPoly_pos_iff (m n) ha0 hb0 haM hbM, hiff1 n x, hiff2 n x]
  dsimp only [a, b]
  omega

/-- **`PL` is closed under union (`inPL_or`):**
Follows by De Morgan duality from `inPL_compl` and `inPL_and`. -/
theorem inPL_or {inLen : ℕ → ℕ} {L₁ L₂ : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    (h₁ : InPL inLen L₁) (h₂ : InPL inLen L₂) :
    InPL inLen (fun n x => L₁ n x ∨ L₂ n x) := by
  have hnot := inPL_compl (inPL_and (inPL_compl h₁) (inPL_compl h₂))
  have heq : (fun n x => ¬ (¬ L₁ n x ∧ ¬ L₂ n x)) = (fun n x => L₁ n x ∨ L₂ n x) := by
    funext n x; exact propext (by tauto)
  rwa [← heq]

/-- **Allender–Ogihara (1996) `PL` Intersection and Union Closure (`ao96_PL_closed_under_and_and_or`):**
`PL` is closed under complementation, intersection, and union. -/
theorem ao96_PL_closed_under_and_and_or {inLen : ℕ → ℕ} :
    (∀ L, InPL inLen L → InPL inLen (fun n x => ¬ L n x)) ∧
    (∀ L₁ L₂, InPL inLen L₁ → InPL inLen L₂ → InPL inLen (fun n x => L₁ n x ∧ L₂ n x)) ∧
    (∀ L₁ L₂, InPL inLen L₁ → InPL inLen L₂ → InPL inLen (fun n x => L₁ n x ∨ L₂ n x)) :=
  ⟨fun _ => inPL_compl, fun _ _ => inPL_and, fun _ _ => inPL_or⟩

/-- Constant false language belongs to `PL` (witnessed by constant `-1 ∈ GapL`). -/
theorem inPL_false (inLen : ℕ → ℕ) : InPL inLen (fun _ _ => False) :=
  ⟨fun _ _ => -1, gapL_const inLen (-1), fun _ _ => by simp⟩

/-- Constant true language belongs to `PL` (witnessed by constant `1 ∈ GapL`). -/
theorem inPL_true (inLen : ℕ → ℕ) : InPL inLen (fun _ _ => True) :=
  ⟨fun _ _ => 1, gapL_const inLen 1, fun _ _ => by simp⟩

/-- **`PL` Closure under Arbitrary Constant-Arity Boolean Truth Tables
(`ao96_PL_closed_under_const_btt`):**
For every fixed `k : ℕ`, every `k`-ary Boolean truth table `B : (Fin k → Bool) → Bool`, and any `k`
languages `L : Fin k → ...` in `PL`, their Boolean combination `x ↦ B (L_0 x, ..., L_{k-1} x)`
belongs to `PL`. Proved by Shannon expansion on `k`. -/
theorem ao96_PL_closed_under_const_btt {inLen : ℕ → ℕ} :
    ∀ (k : ℕ) (B : (Fin k → Bool) → Bool)
      (L : Fin k → (n : ℕ) → (Fin (inLen n) → Bool) → Prop)
      [∀ i n x, Decidable (L i n x)],
      (∀ i, InPL inLen (L i)) →
      InPL inLen (fun n x => B (fun i => decide (L i n x)) = true)
  | 0, B, L, instDec, _ => by
      cases hB : B Fin.elim0
      · have h0 : (fun n x => B (fun i => decide (L i n x)) = true) = (fun _ _ => False) := by
          funext n x
          have hfn : (fun i : Fin 0 => decide (L i n x)) = Fin.elim0 := funext fun i => Fin.elim0 i
          rw [hfn, hB]; simp
        rw [h0]; exact inPL_false inLen
      · have h0 : (fun n x => B (fun i => decide (L i n x)) = true) = (fun _ _ => True) := by
          funext n x
          have hfn : (fun i : Fin 0 => decide (L i n x)) = Fin.elim0 := funext fun i => Fin.elim0 i
          rw [hfn, hB]; simp
        rw [h0]; exact inPL_true inLen
  | k + 1, B, L, instDec, hL => by
      let Btrue : (Fin k → Bool) → Bool := fun v => B (Fin.snoc v true)
      let Bfalse : (Fin k → Bool) → Bool := fun v => B (Fin.snoc v false)
      have hT := ao96_PL_closed_under_const_btt k Btrue (fun i => L i.castSucc)
        (fun i => hL i.castSucc)
      have hF := ao96_PL_closed_under_const_btt k Bfalse (fun i => L i.castSucc)
        (fun i => hL i.castSucc)
      have hcomb := inPL_or
        (inPL_and (hL (Fin.last k)) hT)
        (inPL_and (inPL_compl (hL (Fin.last k))) hF)
      have heq :
          (fun n x =>
            (L (Fin.last k) n x ∧ Btrue (fun i => decide (L i.castSucc n x)) = true) ∨
            (¬ L (Fin.last k) n x ∧ Bfalse (fun i => decide (L i.castSucc n x)) = true)) =
          (fun n x => B (fun i => decide (L i n x)) = true) := by
        funext n x
        apply propext
        by_cases hlast : L (Fin.last k) n x
        · have hv : (fun i : Fin (k + 1) => decide (L i n x)) =
              Fin.snoc (fun i : Fin k => decide (L i.castSucc n x)) true := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [hlast]
            · intro j; simp
          simp [Btrue, hlast, hv]
        · have hv : (fun i : Fin (k + 1) => decide (L i n x)) =
              Fin.snoc (fun i : Fin k => decide (L i.castSucc n x)) false := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [hlast]
            · intro j; simp
          simp [Bfalse, hlast, hv]
      rwa [← heq]

/-! ## Section 5: Sink-Self-Loop Matrix Power & Parallel `NC²` Inclusion (`GapL ⊆ NC²`, `PL ⊆ NC²`) -/

/-- Sink-self-loop adjacency matrix `A_G + E_{V-1, V-1}` of a strictly forward `SignedDAG` `G`.
Adding a weight-`1` self-loop at the sink accumulates all walks of length `≤ m` from any vertex
into the `(u, V - 1)` entry of `(sinkLoopMatrix G) ^ m`. -/
def sinkLoopMatrix (G : SignedDAG) : Matrix (Fin G.numVerts) (Fin G.numVerts) ℤ :=
  Matrix.of fun u v =>
    if u.val = G.numVerts - 1 ∧ v.val = G.numVerts - 1 then 1 else G.weight u v

/-- Matrix powers of `sinkLoopMatrix G` preserve `G.adjMatrix` on non-sink columns and accumulate
`∑_{k ≤ m} (G.adjMatrix ^ k) u (V - 1)` into the sink column. -/
theorem sinkLoopMatrix_pow (G : SignedDAG) :
    ∀ m : ℕ,
      (∀ u v : Fin G.numVerts, v.val < G.numVerts - 1 →
        (sinkLoopMatrix G ^ m) u v = (G.adjMatrix ^ m) u v) ∧
      (∀ u : Fin G.numVerts,
        (sinkLoopMatrix G ^ m) u ⟨G.numVerts - 1, by have := G.hPos; omega⟩ =
          if u.val = G.numVerts - 1 then 1
          else ∑ k ∈ Finset.range (m + 1),
            (G.adjMatrix ^ k) u ⟨G.numVerts - 1, by have := G.hPos; omega⟩)
  | 0 => by
      refine ⟨fun u v _ => by simp, fun u => ?_⟩
      simp only [pow_zero, Matrix.one_apply, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
      by_cases hu : u.val = G.numVerts - 1
      · have hfin : u = ⟨G.numVerts - 1, by have := G.hPos; omega⟩ := Fin.ext hu
        simp [hfin]
      · have hne : u ≠ ⟨G.numVerts - 1, by have := G.hPos; omega⟩ :=
          fun h => hu (congrArg Fin.val h)
        simp [hu, hne]
  | m + 1 => by
      have ih := sinkLoopMatrix_pow G m
      let snk : Fin G.numVerts := ⟨G.numVerts - 1, by have := G.hPos; omega⟩
      have hcol_non : ∀ u v : Fin G.numVerts, v.val < G.numVerts - 1 →
          sinkLoopMatrix G u v = G.adjMatrix u v := by
        intro u v hv
        dsimp only [sinkLoopMatrix, SignedDAG.adjMatrix, Matrix.of_apply]
        have hne : ¬ (u.val = G.numVerts - 1 ∧ v.val = G.numVerts - 1) := by omega
        simp only [hne, ↓reduceIte]
      refine ⟨fun u v hv => ?_, fun u => ?_⟩
      · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hcol_non w v hv]
        by_cases hws : w.val < G.numVerts - 1
        · rw [ih.1 u w hws]
        · have hw0 : G.adjMatrix w v = 0 := by
            dsimp only [SignedDAG.adjMatrix, Matrix.of_apply]
            by_contra hnz
            have := G.hForward w v hnz
            have := w.isLt
            omega
          simp [hw0]
      · rw [pow_succ, Matrix.mul_apply]
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun w : Fin G.numVerts => (sinkLoopMatrix G ^ m) u w * sinkLoopMatrix G w snk)
          (Finset.mem_univ snk)
        rw [← hsplit]
        have hsnk_self : sinkLoopMatrix G snk snk = 1 := by simp [sinkLoopMatrix, snk]
        rw [hsnk_self, mul_one, ih.2 u]
        have hrest :
            (∑ w ∈ Finset.univ.erase snk, (sinkLoopMatrix G ^ m) u w * sinkLoopMatrix G w snk) =
              (G.adjMatrix ^ (m + 1)) u snk := by
          rw [pow_succ, Matrix.mul_apply]
          rw [← Finset.add_sum_erase Finset.univ
            (fun w => (G.adjMatrix ^ m) u w * G.adjMatrix w snk) (Finset.mem_univ snk)]
          have h0 : G.adjMatrix snk snk = 0 := by
            dsimp only [SignedDAG.adjMatrix, Matrix.of_apply, snk]
            by_contra hnz; have := G.hForward snk snk hnz; omega
          rw [h0, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hw_ne : w ≠ snk := (Finset.mem_erase.mp hw).1
          have hw_lt : w.val < G.numVerts - 1 := by
            have := w.isLt; have : w.val ≠ G.numVerts - 1 := fun h => hw_ne (Fin.ext h); omega
          rw [ih.1 u w hw_lt]
          have hne : ¬ (w.val = G.numVerts - 1 ∧ snk.val = G.numVerts - 1) := by dsimp [snk]; omega
          dsimp only [sinkLoopMatrix, SignedDAG.adjMatrix, Matrix.of_apply]
          simp only [hne, ↓reduceIte]
        rw [hrest]
        by_cases hu : u.val = G.numVerts - 1
        · simp only [hu, ↓reduceIte]
          have h0 : (G.adjMatrix ^ (m + 1)) u snk = 0 := by
            by_contra hnz
            have hlt := G.adjMatrix_pow_support (m + 1) u snk hnz
            dsimp only [snk] at hlt; omega
          rw [h0, add_zero]
        · simp only [hu, ↓reduceIte, Finset.sum_range_succ]
          rw [add_comm]

/-- For every `m ≥ G.numVerts`, the `(0, V - 1)` entry of `(sinkLoopMatrix G) ^ m` equals
`G.pathSum`. -/
theorem sinkLoopMatrix_pow_pathSum (G : SignedDAG) {m : ℕ} (hm : G.numVerts ≤ m) :
    (sinkLoopMatrix G ^ m) ⟨0, G.hPos⟩ ⟨G.numVerts - 1, by have := G.hPos; omega⟩ = G.pathSum := by
  let snk : Fin G.numVerts := ⟨G.numVerts - 1, by have := G.hPos; omega⟩
  have hdp := G.neumannSum_zero_eq_dp snk
  rw [(sinkLoopMatrix_pow G m).2 ⟨0, G.hPos⟩, G.pathSum_eq_dp,
    show G.dp (G.numVerts - 1) = G.dp snk.val from rfl, ← hdp]
  unfold SignedDAG.neumannSum
  rw [Matrix.sum_apply]
  have hsum_eq :
      (∑ k ∈ Finset.range G.numVerts, (G.adjMatrix ^ k) ⟨0, G.hPos⟩ snk) =
      ∑ k ∈ Finset.range (m + 1), (G.adjMatrix ^ k) ⟨0, G.hPos⟩ snk := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range] at hk
    have hge : G.numVerts ≤ k := by omega
    rw [G.adjMatrix_pow_eq_zero hge]; rfl
  rw [hsum_eq]
  by_cases hV1 : G.numVerts = 1
  · have h0 : (0 : ℕ) = G.numVerts - 1 := by omega
    simp only [h0, ↓reduceIte]
    symm
    have hm1 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [snk]
    · intro k _ hk0
      have hge : G.numVerts ≤ k := by omega
      rw [G.adjMatrix_pow_eq_zero hge]; rfl
    · intro h; exact absurd hm1 h
  · have hne : (0 : ℕ) ≠ G.numVerts - 1 := by have := G.hPos; omega
    simp only [hne, ↓reduceIte]
    rfl

/-- All-true `W`-bit vector decodes to `2 ^ W - 1`, which casts to `-1 : ZMod (2 ^ W)`. -/
theorem bitsToZMod_allTrue (W : ℕ) :
    bitsToZMod (fun _ : Fin W => true) = (-1 : ZMod (2 ^ W)) := by
  have hnat : ∀ k : ℕ, bitsToNat (fun _ : Fin k => true) + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => simp [bitsToNat]
    | succ k ih =>
        rw [bitsToNat]
        simp only [↓reduceIte]
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        omega
  unfold bitsToZMod
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_one, ← Nat.cast_add, hnat W, ZMod.natCast_self]

/-- Sign bit (MSB) of `intToBits W z` equals `decide (z < 0)` whenever `-(2 ^ (W - 1)) ≤ z < 2 ^ (W - 1)`. -/
theorem intToBits_msb_eq_decide_lt_zero {W : ℕ} (hW : 1 ≤ W) {z : ℤ}
    (hlo : -((2 : ℤ) ^ (W - 1)) ≤ z) (hhi : z < (2 : ℤ) ^ (W - 1)) :
    intToBits W z ⟨W - 1, by omega⟩ = decide (z < 0) := by
  have hrt := bitsToInt_intToBits hW hlo hhi
  have hlt := bitsToNat_lt (intToBits W z)
  have hWne : W ≠ 0 := by omega
  unfold bitsToInt at hrt
  simp only [hWne, ↓reduceDIte] at hrt
  cases hbit : intToBits W z ⟨W - 1, by omega⟩
  · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrt
    have hnn : 0 ≤ z := by rw [← hrt]; exact Nat.cast_nonneg _
    simp [not_lt.mpr hnn]
  · simp only [hbit, ↓reduceIte] at hrt
    have hneg : z < 0 := by
      rw [← hrt]
      have hltZ : (bitsToNat (intToBits W z) : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast hlt
      linarith
    simp [hneg]

/-- Compile a `SignedDAGTemplate inN` into an oracle-free `NCBuilder` computing the `W`-bit
two's-complement representation of `T.evalPathSum x` (`W = T.numVerts + 2`) via balanced
binary-tree matrix exponentiation `(sinkLoopMatrix) ^ V` over `ZMod (2 ^ W)`. -/
def emitSignedDAGPathSum {inN : ℕ} (T : SignedDAGTemplate inN) :
    NCBuilder emptyOracle inN × (Fin (T.numVerts + 2) → WireRef inN) :=
  let bEmpty := NCBuilder.empty emptyOracle inN
  let (b0, wF) := bEmpty.emitConst false
  let (b1, wT) := b0.emitConst true
  let (b2, wNot) := emitFinMap b1 (fun i b' => b'.emitNot (.inp i))
  let actWire : DAGEdgeCond inN → WireRef inN
    | .constFalse => wF
    | .constTrue => wT
    | .posBit i => .inp i
    | .negBit i => wNot i
  let V := T.numVerts
  let W := V + 2
  let M : Fin V → Fin V → Fin W → WireRef inN := fun u v t =>
    if u.val = V - 1 ∧ v.val = V - 1 then
      if t.val = 0 then wT else wF
    else
      let e := T.edge u v
      let w := actWire e.cond
      if e.negate then w else (if t.val = 0 then w else wF)
  let (b3, P) := emitBalMatProdMod b2 (List.replicate V M)
  (b3, P ⟨0, T.hPos⟩ ⟨V - 1, by have := T.hPos; omega⟩)

/-- Exact specification, size bound, and `O((log V)^2)` depth bound for `emitSignedDAGPathSum`. -/
theorem emitSignedDAGPathSum_spec {inN : ℕ} (T : SignedDAGTemplate inN) :
    let V := T.numVerts
    let W := V + 2
    let res := emitSignedDAGPathSum T
    res.1.IsOracleFree ∧
    res.1.size ≤ 2 + inN + 2 + (Nat.log2 V + 1) * V * matMulSize V W ∧
    res.1.depth ≤ 1 + (Nat.log2 V + 1) * matMulDepth V W ∧
    (∀ t : Fin W, res.1.WireOk (1 + (Nat.log2 V + 1) * matMulDepth V W) (res.2 t)) ∧
    ∀ x : Fin inN → Bool,
      (fun t => res.1.evalWire x (res.2 t)) = intToBits W (T.evalPathSum x) := by
  dsimp only [emitSignedDAGPathSum]
  set bEmpty := NCBuilder.empty emptyOracle inN
  have h0 := bEmpty.emitConst_spec false 0
  set b0 := (bEmpty.emitConst false).1
  set wF := (bEmpty.emitConst false).2
  have h1 := b0.emitConst_spec true 0
  set b1 := (b0.emitConst true).1
  set wT := (b0.emitConst true).2
  have h2 := emitFinMap_spec b1 (fun (i : Fin inN) b' => b'.emitNot (.inp i))
    (fun b' i w => b'.WireOk 1 w ∧ ∀ x, b'.evalWire x w = !x i)
    (fun hp _ _ hw => ⟨hw.1.mono hp (le_refl 1), fun x => by
      rw [NCBuilder.evalWire_of_isPrefix hp x hw.1.1]; exact hw.2 x⟩)
    1 1 (fun i b' _ => by
      have hn := b'.emitNot_spec (b'.wireOk_inp 0 i)
      exact ⟨hn.1, hn.2.1, fun x => hn.2.2 x⟩)
  set b2 := (emitFinMap b1 (fun i b' => b'.emitNot (.inp i))).1
  set wNot := (emitFinMap b1 (fun i b' => b'.emitNot (.inp i))).2
  have hp02 : b0.IsPrefix b2 := h1.1.pref.trans h2.1.pref
  have hp12 : b1.IsPrefix b2 := h2.1.pref
  have hwF_ok : b2.WireOk 1 wF := h0.2.1.mono hp02 (by omega)
  have hwT_ok : b2.WireOk 1 wT := h1.2.1.mono hp12 (by omega)
  have hwF_ev : ∀ x, b2.evalWire x wF = false := fun x => by
    rw [NCBuilder.evalWire_of_isPrefix hp02 x h0.2.1.1, h0.2.2 x]
  have hwT_ev : ∀ x, b2.evalWire x wT = true := fun x => by
    rw [NCBuilder.evalWire_of_isPrefix hp12 x h1.2.1.1, h1.2.2 x]
  let actWire : DAGEdgeCond inN → WireRef inN
    | .constFalse => wF
    | .constTrue => wT
    | .posBit i => .inp i
    | .negBit i => wNot i
  have hact_ok : ∀ c : DAGEdgeCond inN, b2.WireOk 1 (actWire c) := by
    intro c; cases c with
    | constFalse => exact hwF_ok
    | constTrue => exact hwT_ok
    | posBit i => exact b2.wireOk_inp 1 i
    | negBit i => exact (h2.2 i).1
  have hact_ev : ∀ (c : DAGEdgeCond inN) (x : Fin inN → Bool),
      b2.evalWire x (actWire c) = c.eval x := by
    intro c x; cases c with
    | constFalse => exact hwF_ev x
    | constTrue => exact hwT_ev x
    | posBit i => rfl
    | negBit i => exact (h2.2 i).2 x
  let V := T.numVerts
  let W := V + 2
  let M : Fin V → Fin V → Fin W → WireRef inN := fun u v t =>
    if u.val = V - 1 ∧ v.val = V - 1 then
      if t.val = 0 then wT else wF
    else
      let e := T.edge u v
      let w := actWire e.cond
      if e.negate then w else (if t.val = 0 then w else wF)
  have hM_ok : ∀ N ∈ List.replicate V M, ∀ u v t, b2.WireOk 1 (N u v t) := by
    intro N hN u v t
    rcases List.eq_of_mem_replicate hN with rfl
    dsimp only [M]
    split_ifs <;> first | exact hwT_ok | exact hwF_ok | exact hact_ok _
  have h3 := emitBalMatProdMod_spec (D := 1) b2 (List.replicate V M) hM_ok
  set b3 := (emitBalMatProdMod b2 (List.replicate V M)).1
  set P := (emitBalMatProdMod b2 (List.replicate V M)).2
  have hlen_rep : (List.replicate V M).length = V := List.length_replicate
  have hfree0 : bEmpty.IsOracleFree := fun _ h => nomatch h
  have hfree3 : b3.IsOracleFree := h3.1.free (h2.1.free (h1.1.free (h0.1.free hfree0)))
  have hsz_empty : bEmpty.size = 0 := rfl
  have hdp_empty : bEmpty.depth = 0 := rfl
  have hsz3 : b3.size ≤ 2 + inN + 2 + (Nat.log2 V + 1) * V * matMulSize V W := by
    have s0 : b0.size ≤ 0 + 1 := by simpa [b0, hsz_empty] using h0.1.size_le
    have s1 : b1.size ≤ b0.size + 1 := h1.1.size_le
    have s2 : b2.size ≤ b1.size + inN := by simpa [b2, mul_one] using h2.1.size_le
    have s3 : b3.size ≤ b2.size + (2 + (Nat.log2 V + 1) * V * matMulSize V W) := by
      simpa [b3, hlen_rep] using h3.1.size_le
    omega
  have hdp3 : b3.depth ≤ 1 + (Nat.log2 V + 1) * matMulDepth V W := by
    have d0 : b0.depth ≤ max 0 0 := by simpa [b0, hdp_empty] using h0.1.depth_le
    have d1 : b1.depth ≤ max b0.depth 0 := h1.1.depth_le
    have d2 : b2.depth ≤ max b1.depth 1 := h2.1.depth_le
    have d3 : b3.depth ≤ max b2.depth (1 + (Nat.log2 V + 1) * matMulDepth V W) := by
      simpa [b3, hlen_rep] using h3.1.depth_le
    omega
  refine ⟨hfree3, hsz3, hdp3, fun t => ?_, fun x => ?_⟩
  · simpa [hlen_rep] using h3.2.1 ⟨0, T.hPos⟩ ⟨V - 1, by have := T.hPos; omega⟩ t
  · let φ : Matrix (Fin V) (Fin V) ℤ →+* Matrix (Fin V) (Fin V) (ZMod (2 ^ W)) :=
      (Int.castRingHom (ZMod (2 ^ W))).mapMatrix
    have hM_eval : matEval b2 x M = φ (sinkLoopMatrix (T.evalDAG x)) := by
      ext u v
      change bitsToZMod (fun t => b2.evalWire x (M u v t)) =
        ((sinkLoopMatrix (T.evalDAG x) u v : ℤ) : ZMod (2 ^ W))
      have hsink_eq : sinkLoopMatrix (T.evalDAG x) u v =
          if u.val = V - 1 ∧ v.val = V - 1 then 1 else (T.edge u v).eval x := rfl
      rw [hsink_eq]
      dsimp only [M]
      by_cases hsnk : u.val = V - 1 ∧ v.val = V - 1
      · simp only [hsnk, and_self, ↓reduceIte]
        have hfn : (fun t : Fin W => b2.evalWire x (if t.val = 0 then wT else wF)) =
            (fun t : Fin W => decide (t.val = 0)) := by
          funext t; split_ifs with ht0
          · rw [hwT_ev x]; simp [ht0]
          · rw [hwF_ev x]; simp [ht0]
        rw [hfn, bitsToZMod_unitLSB W]; simp
      · simp only [hsnk, ↓reduceIte]
        unfold SignedEdgeCond.eval
        cases hcond : (T.edge u v).cond.eval x
        · have hfn : (fun t : Fin W =>
              b2.evalWire x (if (T.edge u v).negate then actWire (T.edge u v).cond
                else if t.val = 0 then actWire (T.edge u v).cond else wF)) =
              (fun _ : Fin W => false) := by
            funext t; split_ifs <;> first | (rw [hact_ev, hcond]) | (exact hwF_ev x)
          rw [hfn]; simp [bitsToZMod, bitsToNat_false]
        · cases hneg : (T.edge u v).negate
          · have hfn : (fun t : Fin W =>
                b2.evalWire x (if false = true then actWire (T.edge u v).cond
                  else if t.val = 0 then actWire (T.edge u v).cond else wF)) =
                (fun t : Fin W => decide (t.val = 0)) := by
              funext t; simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs with ht0
              · rw [hact_ev, hcond]; simp [ht0]
              · rw [hwF_ev x]; simp [ht0]
            rw [hfn, bitsToZMod_unitLSB W]; simp
          · have hfn : (fun t : Fin W =>
                b2.evalWire x (if true = true then actWire (T.edge u v).cond
                  else if t.val = 0 then actWire (T.edge u v).cond else wF)) =
                (fun _ : Fin W => true) := by
              funext t; simp only [↓reduceIte, hact_ev, hcond]
            rw [hfn, bitsToZMod_allTrue W]; simp
    have hP_eval : matEval b3 x P = φ (sinkLoopMatrix (T.evalDAG x) ^ V) := by
      rw [h3.2.2 x, List.map_replicate, List.prod_replicate, hM_eval]
      exact (map_pow φ (sinkLoopMatrix (T.evalDAG x)) V).symm
    have hentry := congrArg (fun A => A ⟨0, T.hPos⟩ ⟨V - 1, by have := T.hPos; omega⟩) hP_eval
    have hpow_ps : (sinkLoopMatrix (T.evalDAG x) ^ V) ⟨0, T.hPos⟩
        ⟨V - 1, by change V - 1 < V; have := T.hPos; omega⟩ = (T.evalDAG x).pathSum :=
      sinkLoopMatrix_pow_pathSum (T.evalDAG x) (le_refl V)
    change bitsToZMod (fun t => b3.evalWire x (P ⟨0, T.hPos⟩ ⟨V - 1, by have := T.hPos; omega⟩ t)) =
      (((sinkLoopMatrix (T.evalDAG x) ^ V) ⟨0, T.hPos⟩
        ⟨V - 1, by change V - 1 < V; have := T.hPos; omega⟩ : ℤ) : ZMod (2 ^ W)) at hentry
    rw [hpow_ps] at hentry
    have hbits := congrArg zmodToBits hentry
    rw [zmodToBits_bitsToZMod] at hbits
    exact hbits

/-- Polynomial upper bound helper on `matMulSize d (d + 2)`. -/
private theorem matMulSize_le_poly (d : ℕ) :
    matMulSize d (d + 2) ≤ 250 * (d + 2) ^ 6 := by
  unfold matMulSize
  have hlogd : Nat.log2 d ≤ d := Nat.log2_le_self d
  have hlogW : Nat.log2 (d + 2) ≤ d + 2 := Nat.log2_le_self (d + 2)
  set W := d + 2
  have h1 : 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) ≤ 2 * (W + 1) * (W * (1 + 15 * W)) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlogW))
  have h2 : W * (12 + 3 * (Nat.log2 W + 1)) ≤ W * (12 + 3 * (W + 1)) :=
    Nat.mul_le_mul_left W (by omega)
  have h3 : 2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) ≤ 2 * (W + 1) * (W * (1 + 15 * W)) := by
    have ha : Nat.log2 d + 1 ≤ W + 1 := by omega
    have hb : d * (1 + 15 * W) ≤ W * (1 + 15 * W) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb
  have hSmul : 1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1))) ≤ 80 * W ^ 3 := by
    have hW2 : 2 ≤ W := by omega
    nlinarith
  have hSadd : 2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1))) ≤ 80 * W ^ 3 := by
    have hW2 : 2 ≤ W := by omega
    nlinarith
  have hdW : d ≤ W := by omega
  have hA : d * (1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))) +
      (2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))) ≤ (W + 1) * (80 * W ^ 3) := by
    have hmul : d * (1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
        (1 + W * (12 + 3 * (Nat.log2 W + 1)))) ≤ W * (80 * W ^ 3) :=
      Nat.mul_le_mul hdW hSmul
    have hring : (W + 1) * (80 * W ^ 3) = W * (80 * W ^ 3) + 80 * W ^ 3 := by ring
    omega
  have hB : d * (d * (d * (1 + W * W + 2 * (Nat.log2 W + 1) * (W * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))) +
      (2 * (Nat.log2 d + 1) * (d * (1 + 15 * W)) +
      (1 + W * (12 + 3 * (Nat.log2 W + 1)))))) ≤ W * (W * ((W + 1) * (80 * W ^ 3))) :=
    Nat.mul_le_mul hdW (Nat.mul_le_mul hdW hA)
  have hC : W * (W * ((W + 1) * (80 * W ^ 3))) ≤ 250 * W ^ 6 := by
    have hW2 : 2 ≤ W := by omega
    have hW1 : W + 1 ≤ 2 * W := by omega
    have h1' : W * (W * ((W + 1) * (80 * W ^ 3))) ≤ W * (W * ((2 * W) * (80 * W ^ 3))) :=
      Nat.mul_le_mul_left W (Nat.mul_le_mul_left W (Nat.mul_le_mul_right _ hW1))
    have hring : W * (W * ((2 * W) * (80 * W ^ 3))) = 160 * W ^ 6 := by ring
    omega
  exact le_trans hB hC

/-- Logarithmic upper bound helper on `matMulDepth d (d + 2)`. -/
private theorem matMulDepth_le_log (d : ℕ) :
    matMulDepth d (d + 2) ≤ 75 * oracleGateDepth (d + 2) := by
  unfold matMulDepth oracleGateDepth
  have h1 : Nat.log2 d ≤ Nat.log2 (d + 2 + 1) := nat_log2_mono (by omega)
  have h2 : Nat.log2 (d + 2) ≤ Nat.log2 (d + 2 + 1) := nat_log2_mono (by omega)
  omega

/-- **`GapL ⊆ NC²` (`ao96_gapL_in_NC2`):**
Every `GapL` function `f` has a polynomially bounded bit-width `W n` such that its exact `W n`-bit
two's-complement encoding `intToBits (W n) (f n x)` is computed by an oracle-free `NC²` circuit
family (with `|f n x| < 2 ^ (W n - 1)` for exact signed roundtrip via `bitsToInt`). -/
theorem ao96_gapL_in_NC2 {inLen : ℕ → ℕ} {f : (n : ℕ) → (Fin (inLen n) → Bool) → ℤ}
    (hf : InGapL inLen f) :
    ∃ (W : ℕ → ℕ), PolyBound inLen W ∧ (∀ n, 2 ≤ W n) ∧
      (∀ n x, |f n x| < (2 : ℤ) ^ (W n - 1)) ∧
      InNC2 {
        inLen := inLen
        outLen := W
        eval := fun n x => intToBits (W n) (f n x)
      } := by
  rw [inGapL_iff_signedDAGTemplate] at hf
  obtain ⟨T, ⟨c, d, hTbd⟩, hTev⟩ := hf
  let W : ℕ → ℕ := fun n => (T n).numVerts + 2
  have hW_poly : PolyBound inLen W :=
    polyBound_add ⟨c, d, hTbd⟩ (polyBound_const inLen 2)
  have hW_ge2 : ∀ n, 2 ≤ W n := fun n => by dsimp only [W]; omega
  have hW_abs : ∀ n x, |f n x| < (2 : ℤ) ^ (W n - 1) := by
    intro n x
    rw [← hTev n x]
    have hlt : |(T n).evalPathSum x| < (2 : ℤ) ^ (T n).numVerts :=
      SignedDAG.abs_pathSum_lt_two_pow ((T n).evalDAG x) ((T n).evalDAG_isUnit x)
    have hpow : (2 : ℤ) ^ (T n).numVerts ≤ (2 : ℤ) ^ (W n - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by dsimp only [W]; omega)
    linarith
  let C : (n : ℕ) → NCOracleCircuit emptyOracle (inLen n) (W n) := fun n =>
    let res := emitSignedDAGPathSum (T n)
    res.1.toCircuit res.2
  obtain ⟨B, hB1, hBlog⟩ := oracleGateDepth_poly_le (c + 2) d
  refine ⟨W, hW_poly, hW_ge2, hW_abs,
    C, 250 * (c + 2) ^ 8 + 5, 8 * d + 1, 76 * B ^ 2, ?_, ?_, ?_, ?_⟩
  · intro n; exact (emitSignedDAGPathSum_spec (T n)).1
  · intro n
    dsimp only
    have hsp := emitSignedDAGPathSum_spec (T n)
    set V := (T n).numVerts
    have hVle : V + 2 ≤ (c + 2) * (inLen n + 2) ^ d := by
      have hp1 : 1 ≤ (inLen n + 2) ^ d := Nat.one_le_pow d _ (by omega)
      have hTn := hTbd n
      nlinarith
    have hlogV : Nat.log2 V + 1 ≤ V + 2 := by have := Nat.log2_le_self V; omega
    have hV2 : V ≤ V + 2 := by omega
    have hms := matMulSize_le_poly V
    have hprod : (Nat.log2 V + 1) * V * matMulSize V (V + 2) ≤ 250 * (V + 2) ^ 8 := by
      have h1 : (Nat.log2 V + 1) * V ≤ (V + 2) * (V + 2) := Nat.mul_le_mul hlogV hV2
      have h2 := Nat.mul_le_mul h1 hms
      have hring : (V + 2) * (V + 2) * (250 * (V + 2) ^ 6) = 250 * (V + 2) ^ 8 := by ring
      omega
    have hpow8 : (V + 2) ^ 8 ≤ (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d) := by
      calc (V + 2) ^ 8 ≤ ((c + 2) * (inLen n + 2) ^ d) ^ 8 := Nat.pow_le_pow_left hVle 8
        _ = (c + 2) ^ 8 * ((inLen n + 2) ^ d) ^ 8 := Nat.mul_pow _ _ 8
        _ = (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d) := by rw [← Nat.pow_mul, mul_comm d 8]
    have hp_ge1 : 1 ≤ (inLen n + 2) ^ (8 * d) := Nat.one_le_pow _ _ (by omega)
    have hpow_le : (inLen n + 2) ^ (8 * d) ≤ (inLen n + 2) ^ (8 * d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hin_le : inLen n + 4 ≤ 4 * (inLen n + 2) ^ (8 * d + 1) := by
      have h1 : inLen n + 2 ≤ (inLen n + 2) ^ (8 * d + 1) := by
        calc inLen n + 2 = (inLen n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (inLen n + 2) ^ (8 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsz : (C n).size ≤ 2 + inLen n + 2 + (Nat.log2 V + 1) * V * matMulSize V (V + 2) := hsp.2.1
    have hstep1 : 250 * (V + 2) ^ 8 ≤ 250 * (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d + 1) := by
      calc 250 * (V + 2) ^ 8 ≤ 250 * ((c + 2) ^ 8 * (inLen n + 2) ^ (8 * d)) :=
            Nat.mul_le_mul_left 250 hpow8
        _ = 250 * (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d) := by ring
        _ ≤ 250 * (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d + 1) :=
            Nat.mul_le_mul_left _ hpow_le
    nlinarith
  · intro n
    have hsp := emitSignedDAGPathSum_spec (T n)
    set V := (T n).numVerts
    have hVle : V + 2 ≤ (c + 2) * (inLen n + 2) ^ d := by
      have hp1 : 1 ≤ (inLen n + 2) ^ d := Nat.one_le_pow d _ (by omega)
      have hTn := hTbd n
      nlinarith
    have hlog1 : Nat.log2 V + 1 ≤ oracleGateDepth (V + 2) := by
      unfold oracleGateDepth
      exact Nat.succ_le_succ (nat_log2_mono (by omega))
    have hmd := matMulDepth_le_log V
    have hdepV : oracleGateDepth (V + 2) ≤ B * oracleGateDepth (inLen n) :=
      le_trans (oracleGateDepth_mono hVle) (hBlog (inLen n))
    have hdp : (C n).depth ≤ 1 + (Nat.log2 V + 1) * matMulDepth V (V + 2) := hsp.2.2.1
    have hpos : 1 ≤ oracleGateDepth (inLen n) := oracleGateDepth_pos _
    have hmul1 : (Nat.log2 V + 1) * matMulDepth V (V + 2) ≤
        75 * oracleGateDepth (V + 2) ^ 2 := by
      have h1 := Nat.mul_le_mul hlog1 hmd
      have hring : oracleGateDepth (V + 2) * (75 * oracleGateDepth (V + 2)) =
          75 * oracleGateDepth (V + 2) ^ 2 := by ring
      omega
    have hsq : oracleGateDepth (V + 2) ^ 2 ≤ B ^ 2 * oracleGateDepth (inLen n) ^ 2 := by
      calc oracleGateDepth (V + 2) ^ 2 ≤ (B * oracleGateDepth (inLen n)) ^ 2 :=
            Nat.pow_le_pow_left hdepV 2
        _ = B ^ 2 * oracleGateDepth (inLen n) ^ 2 := Nat.mul_pow _ _ 2
    have hBpos : 1 ≤ B ^ 2 * oracleGateDepth (inLen n) ^ 2 := by nlinarith
    nlinarith
  · intro n x
    have hsp := (emitSignedDAGPathSum_spec (T n)).2.2.2.2 x
    rw [hTev n x] at hsp
    exact hsp

/-- Canonical 1-bit decision `BoolProblem` associated to a decidable language family `L`. -/
def langToBoolProblem {inLen : ℕ → ℕ} (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop)
    [∀ n x, Decidable (L n x)] : BoolProblem where
  inLen := inLen
  outLen := fun _ => 1
  eval := fun n x _ => decide (L n x)

/-- **`PL ⊆ NC²` (`ao96_PL_subset_NC2`):**
Every `PL` language (as a 1-bit decision `BoolProblem`) is decided by an oracle-free `NC²`
circuit family, obtained by extracting the negated MSB of `f - 1` via `emitSignedDAGPathSum`. -/
theorem ao96_PL_subset_NC2 {inLen : ℕ → ℕ} {L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop}
    [∀ n x, Decidable (L n x)] (hL : InPL inLen L) :
    InNC2 (langToBoolProblem L) := by
  obtain ⟨f, hf, hiff⟩ := hL
  have hf1 : InGapL inLen (fun n x => f n x - 1) := gapL_sub hf (gapL_const inLen 1)
  rw [inGapL_iff_signedDAGTemplate] at hf1
  obtain ⟨T, ⟨c, d, hTbd⟩, hTev⟩ := hf1
  let C : (n : ℕ) → NCOracleCircuit emptyOracle (inLen n) 1 := fun n =>
    let res := emitSignedDAGPathSum (T n)
    let msb := res.2 ⟨(T n).numVerts + 1, by omega⟩
    let (bFin, outW) := res.1.emitNot msb
    bFin.toCircuit (fun _ => outW)
  obtain ⟨B, hB1, hBlog⟩ := oracleGateDepth_poly_le (c + 2) d
  refine ⟨C, 250 * (c + 2) ^ 8 + 6, 8 * d + 1, 77 * B ^ 2, ?_, ?_, ?_, ?_⟩
  · intro n
    have hsp := emitSignedDAGPathSum_spec (T n)
    have hnot := (emitSignedDAGPathSum (T n)).1.emitNot_spec
      (hsp.2.2.2.1 ⟨(T n).numVerts + 1, by omega⟩)
    exact hnot.1.free hsp.1
  · intro n
    dsimp only [langToBoolProblem]
    have hsp := emitSignedDAGPathSum_spec (T n)
    have hnot := (emitSignedDAGPathSum (T n)).1.emitNot_spec
      (hsp.2.2.2.1 ⟨(T n).numVerts + 1, by omega⟩)
    set V := (T n).numVerts
    have hVle : V + 2 ≤ (c + 2) * (inLen n + 2) ^ d := by
      have hp1 : 1 ≤ (inLen n + 2) ^ d := Nat.one_le_pow d _ (by omega)
      have hTn := hTbd n
      nlinarith
    have hlogV : Nat.log2 V + 1 ≤ V + 2 := by have := Nat.log2_le_self V; omega
    have hV2 : V ≤ V + 2 := by omega
    have hms := matMulSize_le_poly V
    have hprod : (Nat.log2 V + 1) * V * matMulSize V (V + 2) ≤ 250 * (V + 2) ^ 8 := by
      have h1 : (Nat.log2 V + 1) * V ≤ (V + 2) * (V + 2) := Nat.mul_le_mul hlogV hV2
      have h2 := Nat.mul_le_mul h1 hms
      have hring : (V + 2) * (V + 2) * (250 * (V + 2) ^ 6) = 250 * (V + 2) ^ 8 := by ring
      omega
    have hpow8 : (V + 2) ^ 8 ≤ (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d) := by
      calc (V + 2) ^ 8 ≤ ((c + 2) * (inLen n + 2) ^ d) ^ 8 := Nat.pow_le_pow_left hVle 8
        _ = (c + 2) ^ 8 * ((inLen n + 2) ^ d) ^ 8 := Nat.mul_pow _ _ 8
        _ = (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d) := by rw [← Nat.pow_mul, mul_comm d 8]
    have hp_ge1 : 1 ≤ (inLen n + 2) ^ (8 * d) := Nat.one_le_pow _ _ (by omega)
    have hpow_le : (inLen n + 2) ^ (8 * d) ≤ (inLen n + 2) ^ (8 * d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hin_le : inLen n + 5 ≤ 5 * (inLen n + 2) ^ (8 * d + 1) := by
      have h1 : inLen n + 2 ≤ (inLen n + 2) ^ (8 * d + 1) := by
        calc inLen n + 2 = (inLen n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (inLen n + 2) ^ (8 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsz : (C n).size ≤ 2 + inLen n + 2 + (Nat.log2 V + 1) * V * matMulSize V (V + 2) + 1 := by
      have hns : ((emitSignedDAGPathSum (T n)).1.emitNot
          ((emitSignedDAGPathSum (T n)).2 ⟨V + 1, by omega⟩)).1.size ≤
          (emitSignedDAGPathSum (T n)).1.size + 1 := hnot.1.size_le
      have hs0 : (emitSignedDAGPathSum (T n)).1.size ≤
          2 + inLen n + 2 + (Nat.log2 V + 1) * V * matMulSize V (V + 2) := hsp.2.1
      change ((emitSignedDAGPathSum (T n)).1.emitNot
        ((emitSignedDAGPathSum (T n)).2 ⟨V + 1, by omega⟩)).1.size ≤ _
      omega
    have hstep1 : 250 * (V + 2) ^ 8 ≤ 250 * (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d + 1) := by
      calc 250 * (V + 2) ^ 8 ≤ 250 * ((c + 2) ^ 8 * (inLen n + 2) ^ (8 * d)) :=
            Nat.mul_le_mul_left 250 hpow8
        _ = 250 * (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d) := by ring
        _ ≤ 250 * (c + 2) ^ 8 * (inLen n + 2) ^ (8 * d + 1) :=
            Nat.mul_le_mul_left _ hpow_le
    nlinarith
  · intro n
    dsimp only [langToBoolProblem]
    have hsp := emitSignedDAGPathSum_spec (T n)
    have hnot := (emitSignedDAGPathSum (T n)).1.emitNot_spec
      (hsp.2.2.2.1 ⟨(T n).numVerts + 1, by omega⟩)
    set V := (T n).numVerts
    have hVle : V + 2 ≤ (c + 2) * (inLen n + 2) ^ d := by
      have hp1 : 1 ≤ (inLen n + 2) ^ d := Nat.one_le_pow d _ (by omega)
      have hTn := hTbd n
      nlinarith
    have hlog1 : Nat.log2 V + 1 ≤ oracleGateDepth (V + 2) := by
      unfold oracleGateDepth
      exact Nat.succ_le_succ (nat_log2_mono (by omega))
    have hmd := matMulDepth_le_log V
    have hdepV : oracleGateDepth (V + 2) ≤ B * oracleGateDepth (inLen n) :=
      le_trans (oracleGateDepth_mono hVle) (hBlog (inLen n))
    have hdp : (C n).depth ≤ 2 + (Nat.log2 V + 1) * matMulDepth V (V + 2) := by
      have hnd : ((emitSignedDAGPathSum (T n)).1.emitNot
          ((emitSignedDAGPathSum (T n)).2 ⟨V + 1, by omega⟩)).1.depth ≤
          max (emitSignedDAGPathSum (T n)).1.depth
            (1 + (Nat.log2 V + 1) * matMulDepth V (V + 2) + 1) := hnot.1.depth_le
      have hd0 : (emitSignedDAGPathSum (T n)).1.depth ≤
          1 + (Nat.log2 V + 1) * matMulDepth V (V + 2) := hsp.2.2.1
      change ((emitSignedDAGPathSum (T n)).1.emitNot
        ((emitSignedDAGPathSum (T n)).2 ⟨V + 1, by omega⟩)).1.depth ≤ _
      omega
    have hpos : 1 ≤ oracleGateDepth (inLen n) := oracleGateDepth_pos _
    have hmul1 : (Nat.log2 V + 1) * matMulDepth V (V + 2) ≤
        75 * oracleGateDepth (V + 2) ^ 2 := by
      have h1 := Nat.mul_le_mul hlog1 hmd
      have hring : oracleGateDepth (V + 2) * (75 * oracleGateDepth (V + 2)) =
          75 * oracleGateDepth (V + 2) ^ 2 := by ring
      omega
    have hsq : oracleGateDepth (V + 2) ^ 2 ≤ B ^ 2 * oracleGateDepth (inLen n) ^ 2 := by
      calc oracleGateDepth (V + 2) ^ 2 ≤ (B * oracleGateDepth (inLen n)) ^ 2 :=
            Nat.pow_le_pow_left hdepV 2
        _ = B ^ 2 * oracleGateDepth (inLen n) ^ 2 := Nat.mul_pow _ _ 2
    have hBpos : 1 ≤ B ^ 2 * oracleGateDepth (inLen n) ^ 2 := by nlinarith
    nlinarith
  · intro n (x : Fin (inLen n) → Bool)
    funext _
    have hsp := emitSignedDAGPathSum_spec (T n)
    have hnot := (emitSignedDAGPathSum (T n)).1.emitNot_spec
      (hsp.2.2.2.1 ⟨(T n).numVerts + 1, by omega⟩)
    set V := (T n).numVerts
    change ((emitSignedDAGPathSum (T n)).1.emitNot
        ((emitSignedDAGPathSum (T n)).2 ⟨V + 1, by omega⟩)).1.evalWire x
        ((emitSignedDAGPathSum (T n)).1.emitNot
          ((emitSignedDAGPathSum (T n)).2 ⟨V + 1, by omega⟩)).2 = decide (L n x)
    rw [hnot.2.2 x]
    have hbit := congrFun (hsp.2.2.2.2 x) ⟨V + 1, by omega⟩
    rw [hbit, hTev n x]
    have hlt : |(T n).evalPathSum x| < (2 : ℤ) ^ V :=
      SignedDAG.abs_pathSum_lt_two_pow ((T n).evalDAG x) ((T n).evalDAG_isUnit x)
    rw [hTev n x] at hlt
    have hpow : (2 : ℤ) ^ V < (2 : ℤ) ^ (V + 1) := by
      rw [pow_succ']
      have hp : (0 : ℤ) < (2 : ℤ) ^ V := by positivity
      linarith
    have hlo : -((2 : ℤ) ^ (V + 2 - 1)) ≤ f n x - 1 := by
      have := neg_abs_le (f n x - 1)
      have hsub : V + 2 - 1 = V + 1 := by omega
      rw [hsub]; linarith
    have hhi : f n x - 1 < (2 : ℤ) ^ (V + 2 - 1) := by
      have := le_abs_self (f n x - 1)
      have hsub : V + 2 - 1 = V + 1 := by omega
      rw [hsub]; linarith
    have hmsb : intToBits (V + 2) (f n x - 1) ⟨V + 1, by omega⟩ = decide (f n x - 1 < 0) :=
      intToBits_msb_eq_decide_lt_zero (W := V + 2) (by omega) hlo hhi
    change (!intToBits (V + 2) (f n x - 1) ⟨V + 1, by omega⟩) = decide (L n x)
    rw [hmsb]
    by_cases hLnx : L n x
    · have hfpos : 0 < f n x := (hiff n x).mp hLnx
      have hnotlt : ¬ (f n x - 1 < 0) := by omega
      simp [hLnx, hnotlt]
    · have hfnp : ¬ (0 < f n x) := fun h => hLnx ((hiff n x).mpr h)
      have hlt0 : f n x - 1 < 0 := by omega
      simp [hLnx, hlt0]

/-- **Allender–Ogihara (1996) Parallel `NC²` Inclusion Chain (`ao96_gapL_and_PL_in_NC2`):**
Unites `NL ⊆ co-C=L ⊆ PL ⊆ NC²`, `co-NL ⊆ C=L ⊆ PL ⊆ NC²`, and `GapL ⊆ NC²`. -/
theorem ao96_gapL_and_PL_in_NC2 {inLen : ℕ → ℕ} :
    (∀ f, InGapL inLen f →
      ∃ W : ℕ → ℕ, PolyBound inLen W ∧ (∀ n, 2 ≤ W n) ∧
        (∀ n x, |f n x| < (2 : ℤ) ^ (W n - 1)) ∧
        InNC2 { inLen := inLen, outLen := W, eval := fun n x => intToBits (W n) (f n x) }) ∧
    (∀ (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
      InPL inLen L → InNC2 (langToBoolProblem L)) ∧
    (∀ (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
      InCeqL inLen L → InNC2 (langToBoolProblem L)) ∧
    (∀ (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
      InCoCeqL inLen L → InNC2 (langToBoolProblem L)) ∧
    (∀ (L : (n : ℕ) → (Fin (inLen n) → Bool) → Prop) [∀ n x, Decidable (L n x)],
      InNL inLen L → InNC2 (langToBoolProblem L)) :=
  ⟨fun _ => ao96_gapL_in_NC2,
   fun _ _ h => ao96_PL_subset_NC2 h,
   fun _ _ h => ao96_PL_subset_NC2 (inCeqL_subset_inPL h),
   fun _ _ h => ao96_PL_subset_NC2 (inCoCeqL_subset_inPL h),
   fun _ _ h => ao96_PL_subset_NC2 (inCoCeqL_subset_inPL (inNL_subset_inCoCeqL h))⟩

end PNP.AO96PLBooleanClosureAndHierarchy
