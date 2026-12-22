/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06FiniteFieldRankCore

/-!
# Finite-Field Minimal Rank Two: Bilinear Forms and Structural Theorems (Barrett, van der Holst & Loewy 2005)

Pure Core Lean 4 formalization of the algebraic and bilinear-form half of Wayne Barrett,
Hein van der Holst, and Raphael Loewy, *"Graphs whose minimal rank is two: The finite fields
case"* (*Electronic Journal of Linear Algebra*, Vol. 14, pp. 32-42, February 2005,
`doi:10.13001/1081-3810.1175`), anchored directly on `PNP.DingK06FiniteFieldRankCore` and
`PNP.Hughes06CographAndKotzigCore` with zero Mathlib imports and zero external black boxes.

## Main Components

1. **Pure-`List` Finite-Field Characteristic, Parity, Squaring, and Involution Pairing (`Section 1`):**
   - Characteristic-two predicate `isChar2`, constructive `gf5` witness alongside `gf2`, `gf3`,
     and `GF4`, pure-`List` pigeonhole lemmas (`surjective_of_inj_on_nodup`,
     `not_surjective_of_collision_on_nodup`), field-order parity (`even_elems_of_char2`,
     `odd_elems_of_not_char2`), Frobenius squaring surjectivity in characteristic 2
     (`exists_sq_of_char2`), non-square existence in odd characteristic
     (`exists_nonsquare_of_not_char2`), and constructive `exists_involution_pairs`.
2. **Structural Decomposition Roles and Explicit Graph Isomorphism Bridge (`Section 2`):**
   - `DecompRole`, `HasStructDecomp`, `HasUnionDecomp`, explicit `completeGraph`,
     `emptyGraph`, `completeBipartite`, `iterUnion`, `explicitStructGraph`, and the exact
     `FinGraphIso` equivalence `hasStructDecomp_iff_explicitIso`.
3. **Inline Observation 1, Lemma 2 (`A = U^T B U`), and `2 x 2` Congruence (`Section 3`):**
   - Self-contained proofs of `obs1_minRankLe_one`, `lemma2_rank_two_factor`,
     `gramMat2_rank_le_two`, `congruence2_odd`, and `congruence2_char2`.
4. **Projective Lines in `F^2`, Unified Orthogonal Partitions, and Theorems 3-6 (`Section 4`):**
   - Projective line space `ProjLine`, unified `OrthoPartition` bridge (`decomp_of_orthoPartition`
     and `minRankLe_of_orthoPartition`), and full characterizations
     `theorem3_odd_minRankLe_two_imp_struct`, `theorem4_odd_struct_imp_minRankLe_two`,
     `theorem5_char2_minRankLe_two_imp_struct`, and `theorem6_char2_struct_imp_minRankLe_two`.
-/

namespace PNP.BarrettVHL05

open PNP.Hughes06 PNP.DingK06

/-! ## Section 1: Pure-`List` Finite-Field Parity, Squaring, and Involution Pairing -/

private theorem beq_symm_dec {alpha_T : Type} [DecidableEq alpha_T] (a b : alpha_T) :
    (a == b) = (b == a) := by
  by_cases h : a = b
  . subst h; simp
  . simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-- Characteristic-two predicate for a field `K`: `1 + 1 = 0`. -/
def isChar2 {F : Type} (K : FieldOps F) : Prop :=
  K.add K.one K.one = K.zero

/-- Decidability of `isChar2 K` from `K.decEq`. -/
def decIsChar2 {F : Type} (K : FieldOps F) : Decidable (isChar2 K) :=
  K.decEq (K.add K.one K.one) K.zero

/-- Explicit prime field witness `GF(5)` (`F_5`). -/
def gf5 : FinField (Fin 5) :=
  GFp 5 (And.intro (by omega) (fun d hd1 hd2 => by
    have : d = 2 \/ d = 3 \/ d = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide))

/-- In characteristic 2, `a + a = 0` for all `a`. -/
theorem add_self_of_char2 {F : Type} (K : FieldOps F) (hc : isChar2 K) (a : F) :
    K.add a a = K.zero := by
  have h : K.add a a = K.mul (K.add K.one K.one) a := by
    rw [K.right_distrib, K.one_mul]
  rw [h, hc, K.zero_mul]

/-- In characteristic 2, `-a = a` for all `a`. -/
theorem neg_eq_self_of_char2 {F : Type} (K : FieldOps F) (hc : isChar2 K) (a : F) :
    K.neg a = a := by
  have h : K.add a (K.neg a) = K.add a a := by
    rw [K.add_neg, add_self_of_char2 K hc a]
  exact K.add_left_cancel h

/-- In characteristic 2, `a - b = a + b`. -/
theorem sub_eq_add_of_char2 {F : Type} (K : FieldOps F) (hc : isChar2 K) (a b : F) :
    K.sub a b = K.add a b := by
  dsimp only [FieldOps.sub]
  rw [neg_eq_self_of_char2 K hc b]

/-- In characteristic 2, `a + b = 0` iff `a = b`. -/
theorem add_eq_zero_iff_eq_of_char2 {F : Type} (K : FieldOps F) (hc : isChar2 K) (a b : F) :
    K.add a b = K.zero <-> a = b := by
  rw [<- sub_eq_add_of_char2 K hc a b, K.sub_eq_zero_iff]

/-- In odd characteristic, `1 + 1 != 0`. -/
theorem two_ne_zero_of_not_char2 {F : Type} (K : FieldOps F) (hc : Not (isChar2 K)) :
    Ne (K.add K.one K.one) K.zero := hc

/-- In odd characteristic, `-a = a` iff `a = 0`. -/
theorem neg_eq_self_iff_zero_of_not_char2 {F : Type} (K : FieldOps F) (hc : Not (isChar2 K))
    (a : F) : K.neg a = a <-> a = K.zero := by
  constructor
  . intro h
    have h1 : K.mul (K.add K.one K.one) a = K.zero := by
      rw [K.right_distrib, K.one_mul]
      have h2 := K.add_neg a
      rw [h] at h2
      exact h2
    rcases (K.mul_eq_zero_iff _ _).mp h1 with htwo | ha
    . exact False.elim (hc htwo)
    . exact ha
  . intro ha; subst ha; exact K.neg_zero

/-- Negation of a nonzero element is nonzero. -/
theorem neg_ne_zero {F : Type} (K : FieldOps F) {a : F} (ha : Ne a K.zero) :
    Ne (K.neg a) K.zero := by
  intro h
  have h1 := congrArg K.neg h
  rw [K.neg_neg, K.neg_zero] at h1
  exact ha h1

/-- Inverse of a nonzero element is nonzero. -/
theorem inv_ne_zero {F : Type} (K : FieldOps F) {a : F} (ha : Ne a K.zero) :
    Ne (K.inv a) K.zero := by
  intro h
  have h1 := K.mul_inv a ha
  rw [h, K.mul_zero] at h1
  exact K.zero_ne_one h1

/-- Quotient of nonzero elements is nonzero. -/
theorem div_ne_zero {F : Type} (K : FieldOps F) {a b : F} (ha : Ne a K.zero) (hb : Ne b K.zero) :
    Ne (K.div a b) K.zero :=
  K.mul_ne_zero ha (inv_ne_zero K hb)

/-- In any field, `a^2 = b^2` iff `a = b \/ a = -b`. -/
theorem sq_eq_sq_iff {F : Type} (K : FieldOps F) (a b : F) :
    K.mul a a = K.mul b b <-> a = b \/ a = K.neg b := by
  constructor
  . intro h
    have hprod : K.mul (K.sub a b) (K.add a b) = K.zero := by
      rw [K.sub_mul, K.left_distrib, K.left_distrib, K.mul_comm b a]
      have hre : K.sub (K.add (K.mul a a) (K.mul a b)) (K.add (K.mul a b) (K.mul b b)) =
          K.sub (K.mul a a) (K.mul b b) := by
        dsimp only [FieldOps.sub]
        rw [K.neg_add_eq, K.add_assoc, <- K.add_assoc (K.mul a b), K.add_neg, K.zero_add]
      rw [hre, h, K.sub_self]
    rcases (K.mul_eq_zero_iff _ _).mp hprod with h1 | h2
    . exact Or.inl ((K.sub_eq_zero_iff a b).mp h1)
    . right
      have h3 : K.add a b = K.add (K.neg b) b := by rw [h2, K.neg_add]
      rw [K.add_comm a b, K.add_comm (K.neg b) b] at h3
      exact K.add_left_cancel h3
  . intro h
    rcases h with rfl | rfl
    . rfl
    . rw [K.neg_mul, K.mul_neg, K.neg_neg]

/-- In characteristic 2, squaring `a -> a * a` is injective. -/
theorem sq_inj_of_char2 {F : Type} (K : FieldOps F) (hc : isChar2 K) {a b : F}
    (h : K.mul a a = K.mul b b) : a = b := by
  rcases (sq_eq_sq_iff K a b).mp h with rfl | hneg
  . rfl
  . rw [neg_eq_self_of_char2 K hc b] at hneg
    exact hneg

private theorem nodup_map_of_inj_on {alpha_T beta_T : Type} (f : alpha_T -> beta_T) :
    forall (l : List alpha_T), l.Nodup ->
      (forall x y, Membership.mem l x -> Membership.mem l y -> f x = f y -> x = y) ->
      (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons, List.nodup_cons]
      refine And.intro (fun hm => ?_)
        (nodup_map_of_inj_on f as hnd.2
          (fun x y hx hy => hinj x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)))
      let (Exists.intro b (And.intro hb hfb)) := List.mem_map.mp hm
      have hba := hinj b a (List.mem_cons_of_mem _ hb) List.mem_cons_self hfb
      rw [<- hba] at hnd
      exact hnd.1 hb

/-- Pure-`List` pigeonhole: an injective endomap on a `Nodup` list is surjective onto it. -/
theorem surjective_of_inj_on_nodup {alpha_T : Type} [DecidableEq alpha_T]
    (l : List alpha_T) (hnd : l.Nodup) (f : alpha_T -> alpha_T)
    (hmem : forall x, Membership.mem l x -> Membership.mem l (f x))
    (hinj : forall x y, Membership.mem l x -> Membership.mem l y -> f x = f y -> x = y) :
    forall y, Membership.mem l y -> exists x, Membership.mem l x /\ f x = y := by
  intro y hy
  by_cases hhit : Membership.mem (l.map f) y
  . exact List.mem_map.mp hhit
  . exfalso
    have hnd_map : (l.map f).Nodup := nodup_map_of_inj_on f l hnd hinj
    have hnd_cons : (y :: l.map f).Nodup := List.nodup_cons.mpr (And.intro hhit hnd_map)
    have hsub : forall z, Membership.mem (y :: l.map f) z -> Membership.mem l z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      . exact hy
      . let (Exists.intro x (And.intro hx hfx)) := List.mem_map.mp hz'
        rw [<- hfx]
        exact hmem x hx
    have hle := length_le_of_nodup_subset hnd_cons hsub
    rw [List.length_cons, List.length_map] at hle
    omega

/-- Pure-`List` anti-pigeonhole: a colliding self-map on a `Nodup` list misses some element. -/
theorem not_surjective_of_collision_on_nodup {alpha_T : Type} [DecidableEq alpha_T]
    (l : List alpha_T) (hnd : l.Nodup) (f : alpha_T -> alpha_T)
    (a b : alpha_T) (ha : Membership.mem l a) (hb : Membership.mem l b)
    (hne : Ne a b) (hcoll : f a = f b) :
    exists y, Membership.mem l y /\ forall x, Membership.mem l x -> Ne (f x) y := by
  let img := (l.erase a).map f
  have hex : exists y, Membership.mem l y /\ Not (Membership.mem img y) := by
    by_cases hall : forall y, Membership.mem l y -> Membership.mem img y
    . exfalso
      have hle : l.length <= (l.erase a).length := by
        have h1 := length_le_of_nodup_subset hnd hall
        simpa [img] using h1
      have hlen_er := List.length_erase_of_mem ha
      have hpos : 0 < l.length := by
        cases l with
        | nil => cases ha
        | cons _ _ => exact Nat.succ_pos _
      omega
    . cases hfl : l.filter (fun y => !(decide (Membership.mem img y))) with
      | nil =>
          exfalso
          apply hall
          intro y hy
          by_cases hiy : Membership.mem img y
          . exact hiy
          . exfalso
            have hm : Membership.mem (l.filter (fun y => !(decide (Membership.mem img y)))) y :=
              List.mem_filter.mpr (And.intro hy (by simp [hiy]))
            rw [hfl] at hm
            cases hm
      | cons y _ =>
          have hm : Membership.mem (l.filter (fun y => !(decide (Membership.mem img y)))) y := by
            rw [hfl]; exact List.mem_cons_self
          have hpair := List.mem_filter.mp hm
          refine Exists.intro y (And.intro hpair.1 ?_)
          intro hiy
          have ht := hpair.2
          simp [hiy] at ht
  let (Exists.intro y (And.intro hy hnotimg)) := hex
  refine Exists.intro y (And.intro hy (fun x hx hfx => hnotimg ?_))
  by_cases hxa : x = a
  . subst hxa
    have hb_er : Membership.mem (l.erase x) b := (List.mem_erase_of_ne hne.symm).mpr hb
    exact List.mem_map.mpr (Exists.intro b (And.intro hb_er (hcoll.symm.trans hfx)))
  . have hx_er : Membership.mem (l.erase a) x := (List.mem_erase_of_ne hxa).mpr hx
    exact List.mem_map.mpr (Exists.intro x (And.intro hx_er hfx))

/-- Every finite field has at least two elements (`0` and `1`). -/
theorem finField_elems_ge_two {F : Type} (K : FinField F) : 2 <= K.elems.length := by
  letI := K.decEq
  have hnd : ([K.zero, K.one] : List F).Nodup := by
    rw [List.nodup_cons]
    refine And.intro (fun hm => ?_) (nodup_singleton K.one)
    rw [List.mem_singleton] at hm
    exact K.zero_ne_one hm
  have hle := length_le_of_nodup_subset hnd (fun x _ => K.mem_elems x)
  simpa using hle

/-- In characteristic 2, every finite field has even order (`|F| % 2 = 0`). -/
theorem even_elems_of_char2 {F : Type} (K : FinField F) (hc : isChar2 K.toFieldOps) :
    K.elems.length % 2 = 0 := by
  letI := K.decEq
  refine even_of_fixed_free_involution K.elems.length K.elems (Nat.le_refl _) K.elems_nodup
    (fun x => K.add x K.one) (fun x _ => ?_)
  refine And.intro (K.mem_elems _) (And.intro ?_ ?_)
  . rw [K.add_assoc, hc, K.add_zero]
  . intro h
    have h1 : K.add x K.one = K.add x K.zero := h.trans (K.add_zero x).symm
    exact K.zero_ne_one (K.add_left_cancel h1).symm

/-- In characteristic 2, every element of a finite field is a square (`x -> x^2` is surjective). -/
theorem exists_sq_of_char2 {F : Type} (K : FinField F) (hc : isChar2 K.toFieldOps) (a : F) :
    exists b : F, K.mul b b = a := by
  letI := K.decEq
  let (Exists.intro b (And.intro _ hb)) :=
    surjective_of_inj_on_nodup K.elems K.elems_nodup (fun x => K.mul x x)
      (fun _ _ => K.mem_elems _)
      (fun x y _ _ hxy => sq_inj_of_char2 K.toFieldOps hc hxy)
      a (K.mem_elems a)
  exact Exists.intro b hb

/-- In odd characteristic, every finite field has odd order (`|F| % 2 = 1`). -/
theorem odd_elems_of_not_char2 {F : Type} (K : FinField F) (hc : Not (isChar2 K.toFieldOps)) :
    K.elems.length % 2 = 1 := by
  letI := K.decEq
  let nz := K.elems.erase K.zero
  have hnd : nz.Nodup := nodup_erase K.elems_nodup
  have hlen : nz.length + 1 = K.elems.length := by
    have h1 := List.length_erase_of_mem (K.mem_elems K.zero)
    have h2 := finField_elems_ge_two K
    dsimp only [nz]
    omega
  have heven : nz.length % 2 = 0 := by
    refine even_of_fixed_free_involution nz.length nz (Nat.le_refl _) hnd K.neg (fun x hx => ?_)
    have hx_ne : Ne x K.zero := by
      intro hxz; rw [hxz] at hx; exact not_mem_erase_self K.elems_nodup hx
    have hneg_ne : Ne (K.neg x) K.zero := neg_ne_zero K.toFieldOps hx_ne
    refine And.intro ((List.mem_erase_of_ne hneg_ne).mpr (K.mem_elems _))
      (And.intro (K.neg_neg x)
        (fun h => hx_ne ((neg_eq_self_iff_zero_of_not_char2 K.toFieldOps hc x).mp h)))
  omega

/-- Every odd-characteristic finite field has at least three elements (`0`, `1`, `-1`). -/
theorem finField_elems_ge_three_of_not_char2 {F : Type} (K : FinField F)
    (hc : Not (isChar2 K.toFieldOps)) : 3 <= K.elems.length := by
  have h2 := finField_elems_ge_two K
  have hodd := odd_elems_of_not_char2 K hc
  omega

/-- Every odd-characteristic finite field contains a nonzero non-square element. -/
theorem exists_nonsquare_of_not_char2 {F : Type} (K : FinField F)
    (hc : Not (isChar2 K.toFieldOps)) :
    exists y : F, Ne y K.zero /\ forall x : F, Ne (K.mul x x) y := by
  letI := K.decEq
  let nz := K.elems.erase K.zero
  have hnd : nz.Nodup := nodup_erase K.elems_nodup
  have h1_ne : Ne K.one K.zero := K.zero_ne_one.symm
  have hn1_ne : Ne (K.neg K.one) K.zero := neg_ne_zero K.toFieldOps h1_ne
  have h1_mem : Membership.mem nz K.one := (List.mem_erase_of_ne h1_ne).mpr (K.mem_elems _)
  have hn1_mem : Membership.mem nz (K.neg K.one) :=
    (List.mem_erase_of_ne hn1_ne).mpr (K.mem_elems _)
  have hne : Ne K.one (K.neg K.one) := fun h =>
    h1_ne ((neg_eq_self_iff_zero_of_not_char2 K.toFieldOps hc K.one).mp h.symm)
  have hcoll : K.mul K.one K.one = K.mul (K.neg K.one) (K.neg K.one) := by
    rw [K.neg_mul, K.mul_neg, K.neg_neg]
  let (Exists.intro y (And.intro hy hmiss)) :=
    not_surjective_of_collision_on_nodup nz hnd (fun x => K.mul x x)
      K.one (K.neg K.one) h1_mem hn1_mem hne hcoll
  have hy_ne : Ne y K.zero := by
    intro hyz; rw [hyz] at hy; exact not_mem_erase_self K.elems_nodup hy
  refine Exists.intro y (And.intro hy_ne (fun x hsq => ?_))
  by_cases hx0 : x = K.zero
  . subst hx0; rw [K.zero_mul] at hsq; exact hy_ne hsq.symm
  . exact hmiss x ((List.mem_erase_of_ne hx0).mpr (K.mem_elems x)) hsq

/-- Flattens a list of pairs `[(a_1, b_1), ...]` to `[a_1, b_1, ...]`. -/
def flatPairs {alpha_T : Type} : List (Prod alpha_T alpha_T) -> List alpha_T
  | [] => []
  | p :: ps => p.1 :: p.2 :: flatPairs ps

/-- Length of `flatPairs ps` is `2 * ps.length`. -/
theorem flatPairs_length {alpha_T : Type} :
    forall ps : List (Prod alpha_T alpha_T), (flatPairs ps).length = 2 * ps.length
  | [] => rfl
  | _ :: rest => by
      simp only [flatPairs, List.length_cons]
      have ih := flatPairs_length rest
      omega

/-- Membership in `flatPairs ps` iff equal to some pair's first or second component. -/
theorem mem_flatPairs_iff {alpha_T : Type} :
    forall (ps : List (Prod alpha_T alpha_T)) (x : alpha_T),
      Membership.mem (flatPairs ps) x <-> exists p, Membership.mem ps p /\ (x = p.1 \/ x = p.2)
  | [], _ => Iff.intro (fun h => False.elim (List.not_mem_nil h))
      (fun (Exists.intro _ (And.intro h _)) => False.elim (List.not_mem_nil h))
  | p :: rest, x => by
      simp only [flatPairs, List.mem_cons]
      rw [mem_flatPairs_iff rest x]
      constructor
      . intro h
        rcases h with rfl | rfl | hrest
        . exact Exists.intro p (And.intro (Or.inl rfl) (Or.inl rfl))
        . exact Exists.intro p (And.intro (Or.inl rfl) (Or.inr rfl))
        . let (Exists.intro q (And.intro hq hx)) := hrest
          exact Exists.intro q (And.intro (Or.inr hq) hx)
      . intro (Exists.intro q (And.intro hq hx))
        rcases hq with rfl | hq'
        . rcases hx with rfl | rfl
          . exact Or.inl rfl
          . exact Or.inr (Or.inl rfl)
        . exact Or.inr (Or.inr (Exists.intro q (And.intro hq' hx)))

/-- Constructive pairing of a `Nodup` list under a fixed-point-free involution `f`. -/
theorem exists_involution_pairs {alpha_T : Type} [DecidableEq alpha_T] :
    forall (n : Nat) (l : List alpha_T), l.length <= n -> l.Nodup ->
      forall (f : alpha_T -> alpha_T),
        (forall x, Membership.mem l x ->
          Membership.mem l (f x) /\ f (f x) = x /\ Ne (f x) x) ->
        exists ps : List (Prod alpha_T alpha_T),
          (flatPairs ps).Nodup /\
          2 * ps.length = l.length /\
          (forall p, Membership.mem ps p -> p.2 = f p.1 /\ Ne p.1 p.2) /\
          (forall x, Membership.mem (flatPairs ps) x <-> Membership.mem l x)
  | 0, [], _, _, _, _ =>
      Exists.intro [] (And.intro List.nodup_nil (And.intro rfl
        (And.intro (fun _ h => False.elim (List.not_mem_nil h)) (fun _ => Iff.rfl))))
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ + 1, [], _, _, _, _ =>
      Exists.intro [] (And.intro List.nodup_nil (And.intro rfl
        (And.intro (fun _ h => False.elim (List.not_mem_nil h)) (fun _ => Iff.rfl))))
  | n + 1, x :: xs, hlen, hnd, f, hf => by
      rw [List.nodup_cons] at hnd
      have hfx := hf x List.mem_cons_self
      have hfx_xs : Membership.mem xs (f x) := (List.mem_cons.mp hfx.1).resolve_left hfx.2.2
      let l' := xs.erase (f x)
      have hlen_l' : l'.length + 1 = xs.length := by
        have h1 := List.length_erase_of_mem hfx_xs
        cases xs with
        | nil => cases hfx_xs
        | cons _ _ => simp only [l', List.length_cons] at h1 |-; omega
      have hnd' : l'.Nodup := nodup_erase hnd.2
      have hle' : l'.length <= n := by rw [List.length_cons] at hlen; omega
      have hf' : forall y, Membership.mem l' y ->
          Membership.mem l' (f y) /\ f (f y) = y /\ Ne (f y) y := by
        intro y hy
        have hy_ne_fx : Ne y (f x) := by
          intro heq; rw [heq] at hy; exact not_mem_erase_self hnd.2 hy
        have hy_xs : Membership.mem xs y := (List.mem_erase_of_ne hy_ne_fx).mp hy
        have hfy := hf y (List.mem_cons_of_mem _ hy_xs)
        have hfy_ne_x : Ne (f y) x := fun heq => hy_ne_fx (by rw [<- hfy.2.1, heq])
        have hfy_ne_fx : Ne (f y) (f x) := by
          intro heq
          have h1 : y = x := by rw [<- hfy.2.1, heq, hfx.2.1]
          rw [h1] at hy_xs
          exact hnd.1 hy_xs
        exact And.intro
          ((List.mem_erase_of_ne hfy_ne_fx).mpr ((List.mem_cons.mp hfy.1).resolve_left hfy_ne_x))
          hfy.2
      let (Exists.intro ps (And.intro hps_nd (And.intro hps_len (And.intro hps_f hps_mem)))) :=
        exists_involution_pairs n l' hle' hnd' f hf'
      refine Exists.intro ((x, f x) :: ps) (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
      . simp only [flatPairs, List.nodup_cons]
        have hx_not_ps : Not (Membership.mem (flatPairs ps) x) := fun hm =>
          hnd.1 ((List.mem_erase_of_ne (fun h => hfx.2.2 h.symm)).mp ((hps_mem x).mp hm))
        have hfx_not_ps : Not (Membership.mem (flatPairs ps) (f x)) := fun hm =>
          not_mem_erase_self hnd.2 ((hps_mem (f x)).mp hm)
        refine And.intro (fun hm => ?_) (And.intro hfx_not_ps hps_nd)
        rcases List.mem_cons.mp hm with h1 | h2
        . exact hfx.2.2 h1.symm
        . exact hx_not_ps h2
      . rw [List.length_cons, List.length_cons]; omega
      . intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        . exact And.intro rfl hfx.2.2.symm
        . exact hps_f p hp'
      . intro y
        simp only [flatPairs, List.mem_cons, hps_mem y]
        constructor
        . intro hy
          rcases hy with rfl | rfl | hy'
          . exact Or.inl rfl
          . exact Or.inr hfx_xs
          . exact Or.inr (List.mem_of_mem_erase hy')
        . intro hy
          rcases hy with rfl | hy'
          . exact Or.inl rfl
          . by_cases hyfx : y = f x
            . exact Or.inr (Or.inl hyfx)
            . exact Or.inr (Or.inr ((List.mem_erase_of_ne hyfx).mpr hy'))

/-- Indexing uniqueness helper for `flatPairs ps` when `(flatPairs ps).Nodup`. -/
theorem flatPairs_nodup_getElem_disj {alpha_T : Type} :
    forall (ps : List (Prod alpha_T alpha_T)), (flatPairs ps).Nodup ->
      (forall (i j : Fin ps.length), (ps[i]).1 = (ps[j]).1 -> i = j) /\
      (forall (i j : Fin ps.length), Ne (ps[i]).1 (ps[j]).2) /\
      (forall (i j : Fin ps.length), (ps[i]).2 = (ps[j]).2 -> i = j)
  | [], _ => And.intro (fun i => i.elim0) (And.intro (fun i => i.elim0) (fun i => i.elim0))
  | p :: rest, hnd => by
      simp only [flatPairs, List.nodup_cons] at hnd
      have hp12 : Ne p.1 p.2 := fun h => hnd.1 (List.mem_cons.mpr (Or.inl h))
      have hp1r : Not (Membership.mem (flatPairs rest) p.1) := fun h =>
        hnd.1 (List.mem_cons.mpr (Or.inr h))
      have hp2r : Not (Membership.mem (flatPairs rest) p.2) := hnd.2.1
      have ih := flatPairs_nodup_getElem_disj rest hnd.2.2
      have mem_fst : forall (k : Fin rest.length), Membership.mem (flatPairs rest) (rest[k]).1 :=
        fun k => (mem_flatPairs_iff rest _).mpr
          (Exists.intro (rest[k]) (And.intro (List.getElem_mem _) (Or.inl rfl)))
      have mem_snd : forall (k : Fin rest.length), Membership.mem (flatPairs rest) (rest[k]).2 :=
        fun k => (mem_flatPairs_iff rest _).mpr
          (Exists.intro (rest[k]) (And.intro (List.getElem_mem _) (Or.inr rfl)))
      refine And.intro (fun i j hij => ?_) (And.intro (fun i j hij => ?_) (fun i j hij => ?_))
      . cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
                change p.1 = (rest[j']).1 at hij
                have hm := mem_fst j'
                rw [<- hij] at hm
                exact False.elim (hp1r hm)
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                change (rest[i']).1 = p.1 at hij
                have hm := mem_fst i'
                rw [hij] at hm
                exact False.elim (hp1r hm)
            | succ j' => exact congrArg Fin.succ (ih.1 i' j' hij)
      . cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact hp12 hij
            | succ j' =>
                change p.1 = (rest[j']).2 at hij
                have hm := mem_snd j'
                rw [<- hij] at hm
                exact hp1r hm
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                change (rest[i']).1 = p.2 at hij
                have hm := mem_fst i'
                rw [hij] at hm
                exact hp2r hm
            | succ j' => exact ih.2.1 i' j' hij
      . cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
                change p.2 = (rest[j']).2 at hij
                have hm := mem_snd j'
                rw [<- hij] at hm
                exact False.elim (hp2r hm)
        | succ i' =>
            cases j using Fin.cases with
            | zero =>
                change (rest[i']).2 = p.2 at hij
                have hm := mem_snd i'
                rw [hij] at hm
                exact False.elim (hp2r hm)
            | succ j' => exact congrArg Fin.succ (ih.2.2 i' j' hij)


/-! ## Section 2: Structural Decompositions (`DecompRole`) and Explicit Isomorphism Bridge -/

/-- Vertex role in a structural decomposition
`(K_{s_1} u ... u K_{s_t} u K_{p_1,q_1} u ... u K_{p_k,q_k}) v K_r`. -/
inductive DecompRole (t k : Nat) where
  | dom : DecompRole t k
  | clique (i : Fin t) : DecompRole t k
  | bipL (j : Fin k) : DecompRole t k
  | bipR (j : Fin k) : DecompRole t k
  deriving DecidableEq

/-- Adjacency predicate between two distinct vertices carrying `DecompRole t k` labels. -/
def decompAdj {t k : Nat} : DecompRole t k -> DecompRole t k -> Bool
  | .dom, _ => true
  | _, .dom => true
  | .clique i1, .clique i2 => i1 == i2
  | .bipL j1, .bipR j2 => j1 == j2
  | .bipR j1, .bipL j2 => j1 == j2
  | _, _ => false

/-- `decompAdj` is symmetric. -/
theorem decompAdj_symm {t k : Nat} (a b : DecompRole t k) :
    decompAdj a b = decompAdj b a := by
  cases a <;> cases b <;> dsimp only [decompAdj] <;> try rfl
  all_goals exact beq_symm_dec _ _

/-- `H` has structural decomposition with at most `t` cliques, at most `k` complete bipartite
parts, and a joined dominating clique `K_r`. -/
def HasStructDecomp {n : Nat} (H : FinGraph n) (t k : Nat) : Prop :=
  exists lbl : Fin n -> DecompRole t k,
    forall u v : Fin n, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v)

/-- `H` is a disjoint union of at most `t` cliques and at most `k` complete bipartite graphs
(no dominating join layer). -/
def HasUnionDecomp {n : Nat} (H : FinGraph n) (t k : Nat) : Prop :=
  exists lbl : Fin n -> DecompRole t k,
    (forall u : Fin n, Ne (lbl u) DecompRole.dom) /\
    forall u v : Fin n, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v)

private theorem fin_castLE_beq {m n : Nat} (h : m <= n) (a b : Fin m) :
    (Fin.castLE h a == Fin.castLE h b) = (a == b) := by
  by_cases hab : a = b
  . subst hab; simp
  . have hne : Ne (Fin.castLE h a) (Fin.castLE h b) := fun heq =>
      hab (Fin.ext (by have hval := congrArg Fin.val heq; exact hval))
    simp [beq_false_of_ne hab, beq_false_of_ne hne]

private theorem fin_cast_beq {m n : Nat} (h : m = n) (a b : Fin m) :
    (Fin.cast h a == Fin.cast h b) = (a == b) := by
  subst h; rfl

/-- Monotonicity of `HasStructDecomp` in the clique and bipartite capacity bounds. -/
theorem hasStructDecomp_mono {n t1 t2 k1 k2 : Nat} {H : FinGraph n}
    (ht : t1 <= t2) (hk : k1 <= k2) (h : HasStructDecomp H t1 k1) :
    HasStructDecomp H t2 k2 := by
  let (Exists.intro lbl hlbl) := h
  let lift : DecompRole t1 k1 -> DecompRole t2 k2
    | .dom => .dom
    | .clique i => .clique (Fin.castLE ht i)
    | .bipL j => .bipL (Fin.castLE hk j)
    | .bipR j => .bipR (Fin.castLE hk j)
  refine Exists.intro (fun v => lift (lbl v)) (fun u v huv => ?_)
  dsimp only
  rw [hlbl u v huv]
  generalize lbl u = ru; generalize lbl v = rv
  cases ru <;> cases rv <;> dsimp only [lift, decompAdj] <;> try rfl
  . exact (fin_castLE_beq ht _ _).symm
  . exact (fin_castLE_beq hk _ _).symm
  . exact (fin_castLE_beq hk _ _).symm

/-- Every empty graph (`n = 0`) trivially satisfies `HasStructDecomp`. -/
theorem hasStructDecomp_empty (H : FinGraph 0) (t k : Nat) : HasStructDecomp H t k :=
  Exists.intro (fun u => u.elim0) (fun u => u.elim0)

/-- `HasUnionDecomp` implies `HasStructDecomp` with the same parameters. -/
theorem hasStructDecomp_of_union {n t k : Nat} {H : FinGraph n} (h : HasUnionDecomp H t k) :
    HasStructDecomp H t k :=
  let (Exists.intro lbl (And.intro _ hlbl)) := h
  Exists.intro lbl hlbl

/-- `HasStructDecomp` is preserved under graph isomorphism `FinGraphIso`. -/
theorem hasStructDecomp_iso {n1 n2 t k : Nat} {H1 : FinGraph n1} {H2 : FinGraph n2}
    (iso : FinGraphIso H1 H2) (h : HasStructDecomp H1 t k) : HasStructDecomp H2 t k := by
  let (Exists.intro lbl hlbl) := h
  refine Exists.intro (fun v => lbl (iso.invFun v)) (fun u v huv => ?_)
  have hne : Ne (iso.invFun u) (iso.invFun v) := fun heq => huv (by
    have h1 := congrArg iso.toFun heq
    rw [iso.right_inv, iso.right_inv] at h1
    exact h1)
  have hadj := iso.map_adj (iso.invFun u) (iso.invFun v)
  rw [iso.right_inv, iso.right_inv] at hadj
  rw [hadj, hlbl _ _ hne]

/-- Complete graph `K_m` on `Fin m`. -/
def completeGraph (m : Nat) : FinGraph m where
  adj u v := !(u == v)
  symm u v := by rw [beq_symm_dec]
  loopless u := by simp

/-- Edgeless graph `m K_1` on `Fin m`. -/
def emptyGraph (m : Nat) : FinGraph m where
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl

/-- Complete bipartite graph `K_{p,q}` on `Fin (p + q)` (with `K_{p,0} = p K_1`). -/
def completeBipartite (p q : Nat) : FinGraph (p + q) where
  adj u v := decide (u.val < p) != decide (v.val < p)
  symm u v := by cases decide (u.val < p) <;> cases decide (v.val < p) <;> rfl
  loopless u := by simp

/-- Iterated disjoint union of a list of sized `FinGraph`s. -/
def iterUnion : (gs : List (Sigma FinGraph)) -> FinGraph ((gs.map Sigma.fst).sum)
  | [] => emptyGraph 0
  | Sigma.mk _ G :: rest => FinGraph.union G (iterUnion rest)

/-- Explicit structural graph `(K_{s_1} u ... u K_{p_1,q_1} u ...) v K_r` built from
`FinGraph.union`, `FinGraph.join`, `completeGraph`, and `completeBipartite`. -/
def explicitStructGraph (cliques : List Nat) (bips : List (Prod Nat Nat)) (r : Nat) :
    FinGraph (((cliques.map (fun s => Sigma.mk s (completeGraph s)) ++
      bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))).map
        Sigma.fst).sum + r) :=
  FinGraph.join
    (iterUnion (cliques.map (fun s => Sigma.mk s (completeGraph s)) ++
      bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))))
    (completeGraph r)

/-- Induced subgraph of `H : FinGraph n` along an ordered list `vs : List (Fin n)`. -/
def induceList {n : Nat} (H : FinGraph n) (vs : List (Fin n)) : FinGraph vs.length where
  adj i j := H.adj (vs[i.val]) (vs[j.val])
  symm _ _ := H.symm _ _
  loopless _ := H.loopless _

private def listFindIdxPos {alpha_T : Type} [DecidableEq alpha_T] (x : alpha_T) :
    (l : List alpha_T) -> Membership.mem l x -> Fin l.length
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h =>
      if hxy : x = y then Fin.mk 0 (Nat.succ_pos _)
      else (listFindIdxPos x ys ((List.mem_cons.mp h).resolve_left hxy)).succ

private theorem listFindIdxPos_get {alpha_T : Type} [DecidableEq alpha_T] (x : alpha_T) :
    forall (l : List alpha_T) (h : Membership.mem l x),
      l[(listFindIdxPos x l h).val] = x
  | [], h => False.elim (List.not_mem_nil h)
  | y :: ys, h => by
      dsimp only [listFindIdxPos]
      by_cases hxy : x = y
      . simp [hxy]
      . simp only [hxy, dite_false, Fin.val_succ, List.getElem_cons_succ]
        exact listFindIdxPos_get x ys _

private theorem listFindIdxPos_of_nodup {alpha_T : Type} [DecidableEq alpha_T] :
    forall (l : List alpha_T), l.Nodup ->
      forall (i : Fin l.length), listFindIdxPos l[i.val] l (List.getElem_mem i.isLt) = i
  | [], _, i => i.elim0
  | y :: ys, hnd, i => by
      rw [List.nodup_cons] at hnd
      cases i using Fin.cases with
      | zero => simp [listFindIdxPos]
      | succ i' =>
          have hne : Ne ys[i'.val] y := by
            intro heq; have hm := List.getElem_mem i'.isLt; rw [heq] at hm; exact hnd.1 hm
          dsimp only [Fin.val_succ, List.getElem_cons_succ, listFindIdxPos]
          simp only [hne, dite_false]
          exact congrArg Fin.succ (listFindIdxPos_of_nodup ys hnd.2 i')

private theorem nodup_getElem_inj {alpha_T : Type} :
    forall {l : List alpha_T}, l.Nodup ->
      forall {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] -> i = j
  | [], _, _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, j + 1, _, hj, heq => by
      rw [List.nodup_cons] at hnd
      have hm := List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
      rw [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [<- heq] at hm; exact False.elim (hnd.1 hm)
  | _ :: xs, hnd, i + 1, 0, hi, _, heq => by
      rw [List.nodup_cons] at hnd
      have hm := List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
      rw [List.getElem_cons_zero, List.getElem_cons_succ] at heq
      rw [heq] at hm; exact False.elim (hnd.1 hm)
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
      rw [List.nodup_cons] at hnd
      rw [List.getElem_cons_succ, List.getElem_cons_succ] at heq
      exact congrArg Nat.succ (nodup_getElem_inj hnd.2 _ _ heq)

private def finGraphIsoUnion {a1 a2 b1 b2 : Nat}
    {A1 : FinGraph a1} {A2 : FinGraph a2} {B1 : FinGraph b1} {B2 : FinGraph b2}
    (f : FinGraphIso A1 B1) (g : FinGraphIso A2 B2) :
    FinGraphIso (A1.union A2) (B1.union B2) where
  toFun u :=
    if h : u.val < a1 then Fin.mk (f.toFun (Fin.mk u.val h)).val (by omega)
    else Fin.mk (b1 + (g.toFun (Fin.mk (u.val - a1) (by omega))).val) (by omega)
  invFun v :=
    if h : v.val < b1 then Fin.mk (f.invFun (Fin.mk v.val h)).val (by omega)
    else Fin.mk (a1 + (g.invFun (Fin.mk (v.val - b1) (by omega))).val) (by omega)
  left_inv u := by
    apply Fin.ext
    by_cases h : u.val < a1
    . have hlt : (f.toFun (Fin.mk u.val h)).val < b1 := (f.toFun _).isLt
      simp [h, hlt, f.left_inv]
    . have hge : Not (b1 + (g.toFun (Fin.mk (u.val - a1) (by omega))).val < b1) := by omega
      simp only [h, hge, dite_false, Nat.add_sub_cancel_left]
      have hg := congrArg Fin.val (g.left_inv (Fin.mk (u.val - a1) (by omega)))
      simp only [Fin.eta] at hg |-
      omega
  right_inv v := by
    apply Fin.ext
    by_cases h : v.val < b1
    . have hlt : (f.invFun (Fin.mk v.val h)).val < a1 := (f.invFun _).isLt
      simp [h, hlt, f.right_inv]
    . have hge : Not (a1 + (g.invFun (Fin.mk (v.val - b1) (by omega))).val < a1) := by omega
      simp only [h, hge, dite_false, Nat.add_sub_cancel_left]
      have hg := congrArg Fin.val (g.right_inv (Fin.mk (v.val - b1) (by omega)))
      simp only [Fin.eta] at hg |-
      omega
  map_adj u v := by
    dsimp only [FinGraph.union]
    by_cases hu : u.val < a1 <;> by_cases hv : v.val < a1
    . have h1 : (f.toFun (Fin.mk u.val hu)).val < b1 := (f.toFun _).isLt
      have h2 : (f.toFun (Fin.mk v.val hv)).val < b1 := (f.toFun _).isLt
      simp only [hu, hv, h1, h2, dite_true]
      exact f.map_adj (Fin.mk u.val hu) (Fin.mk v.val hv)
    . have h1 : (f.toFun (Fin.mk u.val hu)).val < b1 := (f.toFun _).isLt
      have h2 : Not (b1 + (g.toFun (Fin.mk (v.val - a1) (by omega))).val < b1) := by omega
      simp [hu, hv, h1, h2]
    . have h1 : Not (b1 + (g.toFun (Fin.mk (u.val - a1) (by omega))).val < b1) := by omega
      have h2 : (f.toFun (Fin.mk v.val hv)).val < b1 := (f.toFun _).isLt
      simp [hu, hv, h1, h2]
    . have h1 : Not (b1 + (g.toFun (Fin.mk (u.val - a1) (by omega))).val < b1) := by omega
      have h2 : Not (b1 + (g.toFun (Fin.mk (v.val - a1) (by omega))).val < b1) := by omega
      simp only [hu, hv, h1, h2, dite_false, Nat.add_sub_cancel_left]
      exact g.map_adj (Fin.mk (u.val - a1) (by omega)) (Fin.mk (v.val - a1) (by omega))

private def finGraphIsoJoin {a1 a2 b1 b2 : Nat}
    {A1 : FinGraph a1} {A2 : FinGraph a2} {B1 : FinGraph b1} {B2 : FinGraph b2}
    (f : FinGraphIso A1 B1) (g : FinGraphIso A2 B2) :
    FinGraphIso (A1.join A2) (B1.join B2) where
  toFun := (finGraphIsoUnion f g).toFun
  invFun := (finGraphIsoUnion f g).invFun
  left_inv := (finGraphIsoUnion f g).left_inv
  right_inv := (finGraphIsoUnion f g).right_inv
  map_adj u v := by
    dsimp only [finGraphIsoUnion, FinGraph.join]
    by_cases hu : u.val < a1 <;> by_cases hv : v.val < a1
    . have h1 : (f.toFun (Fin.mk u.val hu)).val < b1 := (f.toFun _).isLt
      have h2 : (f.toFun (Fin.mk v.val hv)).val < b1 := (f.toFun _).isLt
      simp only [hu, hv, h1, h2, dite_true]
      exact f.map_adj (Fin.mk u.val hu) (Fin.mk v.val hv)
    . have h1 : (f.toFun (Fin.mk u.val hu)).val < b1 := (f.toFun _).isLt
      have h2 : Not (b1 + (g.toFun (Fin.mk (v.val - a1) (by omega))).val < b1) := by omega
      simp [hu, hv, h1, h2]
    . have h1 : Not (b1 + (g.toFun (Fin.mk (u.val - a1) (by omega))).val < b1) := by omega
      have h2 : (f.toFun (Fin.mk v.val hv)).val < b1 := (f.toFun _).isLt
      simp [hu, hv, h1, h2]
    . have h1 : Not (b1 + (g.toFun (Fin.mk (u.val - a1) (by omega))).val < b1) := by omega
      have h2 : Not (b1 + (g.toFun (Fin.mk (v.val - a1) (by omega))).val < b1) := by omega
      simp only [hu, hv, h1, h2, dite_false, Nat.add_sub_cancel_left]
      exact g.map_adj (Fin.mk (u.val - a1) (by omega)) (Fin.mk (v.val - a1) (by omega))

private def induceList_append_iso {n : Nat} (H : FinGraph n) (vs1 vs2 : List (Fin n))
    (cross : Bool)
    (hcross : forall a, Membership.mem vs1 a -> forall b, Membership.mem vs2 b -> H.adj a b = cross) :
    FinGraphIso (induceList H (vs1 ++ vs2))
      (if cross then FinGraph.join (induceList H vs1) (induceList H vs2)
       else FinGraph.union (induceList H vs1) (induceList H vs2)) where
  toFun i := Fin.cast (List.length_append) i
  invFun i := Fin.cast (List.length_append).symm i
  left_inv i := Fin.ext rfl
  right_inv i := Fin.ext rfl
  map_adj i j := by
    have hcr_sym : forall b, Membership.mem vs2 b -> forall a, Membership.mem vs1 a -> H.adj b a = cross :=
      fun b hb a ha => (H.symm b a).trans (hcross a ha b hb)
    cases cross
    . change (FinGraph.union (induceList H vs1) (induceList H vs2)).adj
          (Fin.cast List.length_append i) (Fin.cast List.length_append j) =
          (induceList H (vs1 ++ vs2)).adj i j
      dsimp only [FinGraph.union, induceList]
      by_cases hi : i.val < vs1.length <;> by_cases hj : j.val < vs1.length
      . simp only [Fin.val_cast, hi, hj, dite_true,
          List.getElem_append_left hi, List.getElem_append_left hj]
      . simp only [Fin.val_cast, hi, hj, dite_true, dite_false]
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact (hcross _ (List.getElem_mem hi) _ (List.getElem_mem _)).symm
      . simp only [Fin.val_cast, hi, hj, dite_true, dite_false]
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact (hcr_sym _ (List.getElem_mem _) _ (List.getElem_mem hj)).symm
      . simp only [Fin.val_cast, hi, hj, dite_false,
          List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]
    . change (FinGraph.join (induceList H vs1) (induceList H vs2)).adj
          (Fin.cast List.length_append i) (Fin.cast List.length_append j) =
          (induceList H (vs1 ++ vs2)).adj i j
      dsimp only [FinGraph.join, induceList]
      by_cases hi : i.val < vs1.length <;> by_cases hj : j.val < vs1.length
      . simp only [Fin.val_cast, hi, hj, dite_true,
          List.getElem_append_left hi, List.getElem_append_left hj]
      . simp only [Fin.val_cast, hi, hj, dite_true, dite_false]
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_of_not_lt hj)]
        exact (hcross _ (List.getElem_mem hi) _ (List.getElem_mem _)).symm
      . simp only [Fin.val_cast, hi, hj, dite_true, dite_false]
        rw [List.getElem_append_right (Nat.le_of_not_lt hi), List.getElem_append_left hj]
        exact (hcr_sym _ (List.getElem_mem _) _ (List.getElem_mem hj)).symm
      . simp only [Fin.val_cast, hi, hj, dite_false,
          List.getElem_append_right (Nat.le_of_not_lt hi),
          List.getElem_append_right (Nat.le_of_not_lt hj)]

private theorem hasStructDecomp_union_step {n1 n2 t1 t2 k1 k2 : Nat}
    {G1 : FinGraph n1} {G2 : FinGraph n2}
    (h1 : HasUnionDecomp G1 t1 k1) (h2 : HasUnionDecomp G2 t2 k2) :
    HasUnionDecomp (G1.union G2) (t1 + t2) (k1 + k2) := by
  let (Exists.intro l1 (And.intro hnd1 hadj1)) := h1
  let (Exists.intro l2 (And.intro hnd2 hadj2)) := h2
  let lift1 : DecompRole t1 k1 -> DecompRole (t1 + t2) (k1 + k2)
    | .dom => .dom
    | .clique i => .clique (Fin.castLE (Nat.le_add_right t1 t2) i)
    | .bipL j => .bipL (Fin.castLE (Nat.le_add_right k1 k2) j)
    | .bipR j => .bipR (Fin.castLE (Nat.le_add_right k1 k2) j)
  let lift2 : DecompRole t2 k2 -> DecompRole (t1 + t2) (k1 + k2)
    | .dom => .dom
    | .clique i => .clique (Fin.mk (t1 + i.val) (by omega))
    | .bipL j => .bipL (Fin.mk (k1 + j.val) (by omega))
    | .bipR j => .bipR (Fin.mk (k1 + j.val) (by omega))
  let lbl : Fin (n1 + n2) -> DecompRole (t1 + t2) (k1 + k2) := fun u =>
    if h : u.val < n1 then lift1 (l1 (Fin.mk u.val h))
    else lift2 (l2 (Fin.mk (u.val - n1) (by omega)))
  refine Exists.intro lbl (And.intro (fun u => ?_) (fun u v huv => ?_))
  . dsimp only [lbl]
    by_cases hu : u.val < n1
    . simp only [hu, dite_true]
      have hne := hnd1 (Fin.mk u.val hu)
      cases hl : l1 (Fin.mk u.val hu) with
      | dom => exact False.elim (hne hl)
      | clique _ => simp [lift1]
      | bipL _ => simp [lift1]
      | bipR _ => simp [lift1]
    . simp only [hu, dite_false]
      have hne := hnd2 (Fin.mk (u.val - n1) (by omega))
      cases hl : l2 (Fin.mk (u.val - n1) (by omega)) with
      | dom => exact False.elim (hne hl)
      | clique _ => simp [lift2]
      | bipL _ => simp [lift2]
      | bipR _ => simp [lift2]
  . dsimp only [FinGraph.union, lbl]
    by_cases hu : u.val < n1 <;> by_cases hv : v.val < n1
    . simp only [hu, hv, dite_true]
      have hne : Ne (Fin.mk u.val hu) (Fin.mk v.val hv) := fun h =>
        huv (Fin.ext (by have hval := congrArg Fin.val h; exact hval))
      rw [hadj1 _ _ hne]
      cases l1 (Fin.mk u.val hu) <;> cases l1 (Fin.mk v.val hv) <;> dsimp only [lift1, decompAdj] <;> try rfl
      . exact (fin_castLE_beq _ _ _).symm
      . exact (fin_castLE_beq _ _ _).symm
      . exact (fin_castLE_beq _ _ _).symm
    . simp only [hu, hv, dite_true, dite_false]
      have h1' := hnd1 (Fin.mk u.val hu)
      have h2' := hnd2 (Fin.mk (v.val - n1) (by omega))
      cases hl1 : l1 (Fin.mk u.val hu) <;> cases hl2 : l2 (Fin.mk (v.val - n1) (by omega))
      all_goals try exact False.elim (h1' hl1)
      all_goals try exact False.elim (h2' hl2)
      all_goals simp [lift1, lift2, decompAdj, Fin.ext_iff]; try omega
    . simp only [hu, hv, dite_true, dite_false]
      have h1' := hnd2 (Fin.mk (u.val - n1) (by omega))
      have h2' := hnd1 (Fin.mk v.val hv)
      cases hl1 : l2 (Fin.mk (u.val - n1) (by omega)) <;> cases hl2 : l1 (Fin.mk v.val hv)
      all_goals try exact False.elim (h1' hl1)
      all_goals try exact False.elim (h2' hl2)
      all_goals simp [lift1, lift2, decompAdj, Fin.ext_iff]; try omega
    . simp only [hu, hv, dite_false]
      have hu2 : u.val - n1 < n2 := by have := u.isLt; omega
      have hv2 : v.val - n1 < n2 := by have := v.isLt; omega
      have hne : Ne (Fin.mk (u.val - n1) hu2) (Fin.mk (v.val - n1) hv2) := fun h =>
        huv (Fin.ext (by have hv1 := congrArg Fin.val h; dsimp only at hv1; omega))
      rw [hadj2 _ _ hne]
      generalize l2 (Fin.mk (u.val - n1) hu2) = ru
      generalize l2 (Fin.mk (v.val - n1) hv2) = rv
      cases ru <;> cases rv <;> dsimp only [lift2, decompAdj] <;> try rfl
      . rename_i a b
        by_cases hab : a = b
        . subst hab; simp
        . have hne2 : Ne (Fin.mk (t1 + a.val) (by have := a.isLt; omega) : Fin (t1 + t2))
              (Fin.mk (t1 + b.val) (by have := b.isLt; omega) : Fin (t1 + t2)) := fun h =>
            hab (Fin.ext (by have hv1 := congrArg Fin.val h; dsimp only at hv1; omega))
          simp [beq_false_of_ne hab, beq_false_of_ne hne2]
      . rename_i a b
        by_cases hab : a = b
        . subst hab; simp
        . have hne2 : Ne (Fin.mk (k1 + a.val) (by have := a.isLt; omega) : Fin (k1 + k2))
              (Fin.mk (k1 + b.val) (by have := b.isLt; omega) : Fin (k1 + k2)) := fun h =>
            hab (Fin.ext (by have hv1 := congrArg Fin.val h; dsimp only at hv1; omega))
          simp [beq_false_of_ne hab, beq_false_of_ne hne2]
      . rename_i a b
        by_cases hab : a = b
        . subst hab; simp
        . have hne2 : Ne (Fin.mk (k1 + a.val) (by have := a.isLt; omega) : Fin (k1 + k2))
              (Fin.mk (k1 + b.val) (by have := b.isLt; omega) : Fin (k1 + k2)) := fun h =>
            hab (Fin.ext (by have hv1 := congrArg Fin.val h; dsimp only at hv1; omega))
          simp [beq_false_of_ne hab, beq_false_of_ne hne2]

private theorem iterUnion_hasUnionDecomp :
    forall (cliques : List Nat) (bips : List (Prod Nat Nat)),
      HasUnionDecomp
        (iterUnion (cliques.map (fun s => Sigma.mk s (completeGraph s)) ++
          bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))))
        cliques.length bips.length
  | [], [] => Exists.intro (fun u => u.elim0) (And.intro (fun u => u.elim0) (fun u => u.elim0))
  | [], (p, q) :: rest => by
      have ih := iterUnion_hasUnionDecomp [] rest
      have h1 : HasUnionDecomp (completeBipartite p q) 0 1 := by
        refine Exists.intro (fun u => if u.val < p then DecompRole.bipL 0 else DecompRole.bipR 0)
          (And.intro (fun u => by by_cases h : u.val < p <;> simp [h]) (fun u v _ => ?_))
        dsimp only [completeBipartite]
        by_cases hu : u.val < p <;> by_cases hv : v.val < p <;> simp [hu, hv, decompAdj]
      have hcomb := hasStructDecomp_union_step h1 ih
      have hcast : 0 + 0 = 0 /\ 1 + rest.length = rest.length + 1 := And.intro rfl (Nat.add_comm 1 _)
      let (Exists.intro lbl (And.intro hnd hadj)) := hcomb
      refine Exists.intro (fun u =>
        match lbl u with
        | .dom => .dom
        | .clique i => .clique (Fin.cast hcast.1 i)
        | .bipL j => .bipL (Fin.cast hcast.2 j)
        | .bipR j => .bipR (Fin.cast hcast.2 j)) (And.intro (fun u => ?_) (fun u v huv => ?_))
      . dsimp only
        have hne := hnd u
        generalize hl : lbl u = ru
        rw [hl] at hne
        cases ru with
        | dom => exact False.elim (hne rfl)
        | clique _ => simp
        | bipL _ => simp
        | bipR _ => simp
      . dsimp only
        change ((completeBipartite p q).union (iterUnion
          (([] : List Nat).map (fun s => Sigma.mk s (completeGraph s)) ++
           rest.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))))).adj u v = _
        rw [hadj u v huv]
        generalize lbl u = ru; generalize lbl v = rv
        cases ru <;> cases rv <;> dsimp only [decompAdj] <;> try rfl
        . exact (fin_cast_beq hcast.2 _ _).symm
        . exact (fin_cast_beq hcast.2 _ _).symm
  | s :: rest, bips => by
      have ih := iterUnion_hasUnionDecomp rest bips
      have h1 : HasUnionDecomp (completeGraph s) 1 0 := by
        refine Exists.intro (fun _ => DecompRole.clique 0)
          (And.intro (fun _ => by simp) (fun u v huv => ?_))
        dsimp only [completeGraph, decompAdj]
        simp [beq_false_of_ne huv]
      have hcomb := hasStructDecomp_union_step h1 ih
      have hcast : 1 + rest.length = rest.length + 1 /\ 0 + bips.length = bips.length :=
        And.intro (Nat.add_comm 1 _) (Nat.zero_add _)
      let (Exists.intro lbl (And.intro hnd hadj)) := hcomb
      refine Exists.intro (fun u =>
        match lbl u with
        | .dom => .dom
        | .clique i => .clique (Fin.cast hcast.1 i)
        | .bipL j => .bipL (Fin.cast hcast.2 j)
        | .bipR j => .bipR (Fin.cast hcast.2 j)) (And.intro (fun u => ?_) (fun u v huv => ?_))
      . dsimp only
        have hne := hnd u
        generalize hl : lbl u = ru
        rw [hl] at hne
        cases ru with
        | dom => exact False.elim (hne rfl)
        | clique _ => simp
        | bipL _ => simp
        | bipR _ => simp
      . dsimp only
        change ((completeGraph s).union (iterUnion
          (rest.map (fun s => Sigma.mk s (completeGraph s)) ++
           bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))))).adj u v = _
        rw [hadj u v huv]
        generalize lbl u = ru; generalize lbl v = rv
        cases ru <;> cases rv <;> dsimp only [decompAdj] <;> try rfl
        . exact (fin_cast_beq hcast.1 _ _).symm
        . exact (fin_cast_beq hcast.2 _ _).symm
        . exact (fin_cast_beq hcast.2 _ _).symm

/-- Every `explicitStructGraph cliques bips r` satisfies `HasStructDecomp` with bounds
`cliques.length` and `bips.length`. -/
theorem explicitStructGraph_hasStructDecomp (cliques : List Nat) (bips : List (Prod Nat Nat))
    (r : Nat) : HasStructDecomp (explicitStructGraph cliques bips r) cliques.length bips.length := by
  let (Exists.intro lbl (And.intro _ hadj)) := iterUnion_hasUnionDecomp cliques bips
  let N := ((cliques.map (fun s => Sigma.mk s (completeGraph s)) ++
    bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))).map Sigma.fst).sum
  refine Exists.intro (fun u => if h : u.val < N then lbl (Fin.mk u.val h) else DecompRole.dom) ?_
  intro u v huv
  dsimp only [explicitStructGraph, FinGraph.join, N]
  by_cases hu : u.val < ((cliques.map (fun s => Sigma.mk s (completeGraph s)) ++
      bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))).map Sigma.fst).sum <;>
    by_cases hv : v.val < ((cliques.map (fun s => Sigma.mk s (completeGraph s)) ++
      bips.map (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))).map Sigma.fst).sum
  . simp only [hu, hv, dite_true]
    exact hadj (Fin.mk u.val hu) (Fin.mk v.val hv)
      (fun h => huv (Fin.ext (by have hval := congrArg Fin.val h; exact hval)))
  . simp only [hu, hv, dite_true, dite_false]
    cases lbl (Fin.mk u.val hu) <;> rfl
  . simp only [hu, hv, dite_true, dite_false]; rfl
  . simp only [hu, hv, dite_false]
    have hu2 : u.val - N < r := by have := u.isLt; dsimp only [N]; omega
    have hv2 : v.val - N < r := by have := v.isLt; dsimp only [N]; omega
    have hne : Ne (Fin.mk (u.val - N) hu2) (Fin.mk (v.val - N) hv2) := fun h =>
      huv (Fin.ext (by have hv1 := congrArg Fin.val h; dsimp only [N] at hv1; omega))
    change (!(Fin.mk (u.val - N) hu2 == Fin.mk (v.val - N) hv2)) = true
    rw [beq_false_of_ne hne]
    rfl

private def induceList_iterUnion_iso {n t k : Nat} (H : FinGraph n) (lbl : Fin n -> DecompRole t k)
    (hlbl : forall u v : Fin n, Ne u v -> H.adj u v = decompAdj (lbl u) (lbl v)) :
    forall (cls : List (Prod (Fin t) (List (Fin n))))
      (bps : List (Prod (Fin k) (Prod (List (Fin n)) (List (Fin n))))),
      cls.Pairwise (fun p1 p2 => Ne p1.1 p2.1) ->
      bps.Pairwise (fun p1 p2 => Ne p1.1 p2.1) ->
      (forall p, Membership.mem cls p ->
        p.2.Nodup /\ forall w, Membership.mem p.2 w -> lbl w = DecompRole.clique p.1) ->
      (forall p, Membership.mem bps p ->
        (p.2.1 ++ p.2.2).Nodup /\
        (forall w, Membership.mem p.2.1 w -> lbl w = DecompRole.bipL p.1) /\
        (forall w, Membership.mem p.2.2 w -> lbl w = DecompRole.bipR p.1)) ->
      FinGraphIso (induceList H (cls.flatMap Prod.snd ++ bps.flatMap (fun p => p.2.1 ++ p.2.2)))
        (iterUnion ((cls.map (fun p => p.2.length)).map (fun s => Sigma.mk s (completeGraph s)) ++
          (bps.map (fun p => (p.2.1.length, p.2.2.length))).map
            (fun pq => Sigma.mk (pq.1 + pq.2) (completeBipartite pq.1 pq.2))))
  | [], [], _, _, _, _ =>
      { toFun := fun i => i.elim0, invFun := fun i => i.elim0,
        left_inv := fun i => i.elim0, right_inv := fun i => i.elim0, map_adj := fun i => i.elim0 }
  | [], (j, (bL, bR)) :: rest, _, hbps_pw, hcl, hbp => by
      have hpw := List.pairwise_cons.mp hbps_pw
      have h0 := hbp (j, (bL, bR)) List.mem_cons_self
      have hcross : forall a, Membership.mem (bL ++ bR) a ->
          forall b, Membership.mem (rest.flatMap (fun p => p.2.1 ++ p.2.2)) b -> H.adj a b = false := by
        intro a ha b hb
        let (Exists.intro q (And.intro hq hbq)) := List.mem_flatMap.mp hb
        have hne_j : Ne j q.1 := hpw.1 q hq
        have hq0 := hbp q (List.mem_cons_of_mem _ hq)
        have hla : lbl a = DecompRole.bipL j \/ lbl a = DecompRole.bipR j :=
          (List.mem_append.mp ha).elim (fun h => Or.inl (h0.2.1 a h)) (fun h => Or.inr (h0.2.2 a h))
        have hlb : lbl b = DecompRole.bipL q.1 \/ lbl b = DecompRole.bipR q.1 :=
          (List.mem_append.mp hbq).elim (fun h => Or.inl (hq0.2.1 b h)) (fun h => Or.inr (hq0.2.2 b h))
        have hab : Ne a b := by
          intro heq; subst heq
          rcases hla with h1 | h1 <;> rcases hlb with h2 | h2 <;> rw [h1] at h2
          . exact hne_j (DecompRole.bipL.inj h2)
          . cases h2
          . cases h2
          . exact hne_j (DecompRole.bipR.inj h2)
        rw [hlbl a b hab]
        rcases hla with h1 | h1 <;> rcases hlb with h2 | h2 <;>
          rw [h1, h2] <;> simp [decompAdj, beq_false_of_ne hne_j]
      have hiso_head : FinGraphIso (induceList H (bL ++ bR)) (completeBipartite bL.length bR.length) :=
        { toFun := Fin.cast List.length_append
          invFun := Fin.cast List.length_append.symm
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Fin.ext rfl
          map_adj := fun u v => by
            dsimp only [induceList, completeBipartite, Fin.val_cast]
            by_cases huv : u = v
            . subst huv; simp [H.loopless]
            . have hne_v : Ne (bL ++ bR)[u.val] (bL ++ bR)[v.val] := fun heq =>
                huv (Fin.ext (nodup_getElem_inj h0.1 u.isLt v.isLt heq))
              rw [hlbl _ _ hne_v]
              by_cases hu : u.val < bL.length <;> by_cases hv : v.val < bL.length
              . rw [List.getElem_append_left hu, List.getElem_append_left hv,
                  h0.2.1 _ (List.getElem_mem hu), h0.2.1 _ (List.getElem_mem hv)]
                simp [hu, hv, decompAdj]
              . rw [List.getElem_append_left hu, List.getElem_append_right (Nat.le_of_not_lt hv),
                  h0.2.1 _ (List.getElem_mem hu), h0.2.2 _ (List.getElem_mem _)]
                simp [hu, hv, decompAdj]
              . rw [List.getElem_append_right (Nat.le_of_not_lt hu), List.getElem_append_left hv,
                  h0.2.2 _ (List.getElem_mem _), h0.2.1 _ (List.getElem_mem hv)]
                simp [hu, hv, decompAdj]
              . rw [List.getElem_append_right (Nat.le_of_not_lt hu),
                  List.getElem_append_right (Nat.le_of_not_lt hv),
                  h0.2.2 _ (List.getElem_mem _), h0.2.2 _ (List.getElem_mem _)]
                simp [hu, hv, decompAdj] }
      have hiso_tail := induceList_iterUnion_iso H lbl hlbl [] rest List.Pairwise.nil hpw.2 hcl
        (fun q hq => hbp q (List.mem_cons_of_mem _ hq))
      have hiso_split := induceList_append_iso H (bL ++ bR) (rest.flatMap (fun p => p.2.1 ++ p.2.2)) false hcross
      exact finGraphIsoTrans hiso_split (finGraphIsoUnion hiso_head hiso_tail)
  | (i, cl) :: rest, bps, hcls_pw, hbps_pw, hcl, hbp => by
      have hpw := List.pairwise_cons.mp hcls_pw
      have h0 := hcl (i, cl) List.mem_cons_self
      let tailSeq := rest.flatMap Prod.snd ++ bps.flatMap (fun p => p.2.1 ++ p.2.2)
      have hcross : forall a, Membership.mem cl a -> forall b, Membership.mem tailSeq b -> H.adj a b = false := by
        intro a ha b hb
        have hla : lbl a = DecompRole.clique i := h0.2 a ha
        rcases List.mem_append.mp hb with hb1 | hb2
        . let (Exists.intro q (And.intro hq hbq)) := List.mem_flatMap.mp hb1
          have hne_i : Ne i q.1 := hpw.1 q hq
          have hlb : lbl b = DecompRole.clique q.1 := (hcl q (List.mem_cons_of_mem _ hq)).2 b hbq
          have hab : Ne a b := fun heq => by subst heq; rw [hla] at hlb; exact hne_i (DecompRole.clique.inj hlb)
          rw [hlbl a b hab, hla, hlb]; simp [decompAdj, beq_false_of_ne hne_i]
        . let (Exists.intro q (And.intro hq hbq)) := List.mem_flatMap.mp hb2
          have hq0 := hbp q hq
          rcases List.mem_append.mp hbq with h1 | h2
          . have hlb := hq0.2.1 b h1
            have hab : Ne a b := fun heq => by subst heq; rw [hla] at hlb; cases hlb
            rw [hlbl a b hab, hla, hlb]; rfl
          . have hlb := hq0.2.2 b h2
            have hab : Ne a b := fun heq => by subst heq; rw [hla] at hlb; cases hlb
            rw [hlbl a b hab, hla, hlb]; rfl
      have hiso_head : FinGraphIso (induceList H cl) (completeGraph cl.length) :=
        { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
          map_adj := fun u v => by
            dsimp only [induceList, completeGraph, id]
            by_cases huv : u = v
            . subst huv; simp [H.loopless]
            . have hne_v : Ne cl[u.val] cl[v.val] := fun heq =>
                huv (Fin.ext (nodup_getElem_inj h0.1 u.isLt v.isLt heq))
              rw [hlbl _ _ hne_v, h0.2 _ (List.getElem_mem u.isLt), h0.2 _ (List.getElem_mem v.isLt)]
              simp [decompAdj, beq_false_of_ne huv] }
      have hiso_tail := induceList_iterUnion_iso H lbl hlbl rest bps hpw.2 hbps_pw
        (fun q hq => hcl q (List.mem_cons_of_mem _ hq)) hbp
      have hiso_split := induceList_append_iso H cl tailSeq false hcross
      have hseq_eq : (((i, cl) :: rest).flatMap Prod.snd ++ bps.flatMap (fun p => p.2.1 ++ p.2.2)) = cl ++ tailSeq := by
        simp [tailSeq, List.append_assoc]
      let eqIso : forall (l1 l2 : List (Fin n)), l1 = l2 -> FinGraphIso (induceList H l1) (induceList H l2) :=
        fun l1 l2 h => by
          subst h
          exact { toFun := id, invFun := id, left_inv := fun _ => rfl,
                  right_inv := fun _ => rfl, map_adj := fun _ _ => rfl }
      have hiso_cast := eqIso _ _ hseq_eq
      exact finGraphIsoTrans hiso_cast (finGraphIsoTrans hiso_split (finGraphIsoUnion hiso_head hiso_tail))

private theorem nodup_flatMap_disj {alpha_T beta_T : Type} (g : alpha_T -> List beta_T) :
    forall (l : List alpha_T),
      (forall p, Membership.mem l p -> (g p).Nodup) ->
      l.Pairwise (fun p1 p2 => forall x, Membership.mem (g p1) x -> Not (Membership.mem (g p2) x)) ->
      (l.flatMap g).Nodup
  | [], _, _ => List.nodup_nil
  | p :: ps, hnd, hpw => by
      rw [List.pairwise_cons] at hpw
      rw [List.flatMap_cons, List.nodup_append]
      refine And.intro (hnd p List.mem_cons_self)
        (And.intro (nodup_flatMap_disj g ps (fun q hq => hnd q (List.mem_cons_of_mem _ hq)) hpw.2) ?_)
      intro a ha b hb hab; subst hab
      let (Exists.intro q (And.intro hq haq)) := List.mem_flatMap.mp hb
      exact hpw.1 q hq a ha haq

/-- Exact equivalence between `HasStructDecomp H t k` and isomorphism (`FinGraphIso`) to an
explicit `(K_{s_1} u ... u K_{p_1,q_1} u ...) v K_r` graph with all union parts nonempty. -/
theorem hasStructDecomp_iff_explicitIso {n t k : Nat} (H : FinGraph n) :
    HasStructDecomp H t k <->
      exists (cliques : List Nat) (bips : List (Prod Nat Nat)) (r : Nat),
        cliques.length <= t /\ bips.length <= k /\
        (forall s, Membership.mem cliques s -> 0 < s) /\
        (forall pq, Membership.mem bips pq -> 0 < pq.1 + pq.2) /\
        Nonempty (FinGraphIso H (explicitStructGraph cliques bips r)) := by
  constructor
  . intro (Exists.intro lbl hlbl)
    let clLists : List (Prod (Fin t) (List (Fin n))) :=
      ((List.finRange t).map (fun i =>
        (i, (List.finRange n).filter (fun v => lbl v == DecompRole.clique i)))).filter
        (fun p => !(p.2.isEmpty))
    let bpLists : List (Prod (Fin k) (Prod (List (Fin n)) (List (Fin n)))) :=
      ((List.finRange k).map (fun j =>
        (j, ((List.finRange n).filter (fun v => lbl v == DecompRole.bipL j),
             (List.finRange n).filter (fun v => lbl v == DecompRole.bipR j))))).filter
        (fun p => !(p.2.1.isEmpty) || !(p.2.2.isEmpty))
    let domList : List (Fin n) := (List.finRange n).filter (fun v => lbl v == DecompRole.dom)
    let seq : List (Fin n) := clLists.flatMap Prod.snd ++ bpLists.flatMap (fun p => p.2.1 ++ p.2.2)
    let order : List (Fin n) := seq ++ domList
    let cliques : List Nat := clLists.map (fun p => p.2.length)
    let bips : List (Prod Nat Nat) := bpLists.map (fun p => (p.2.1.length, p.2.2.length))
    have hcl_ok : forall p, Membership.mem clLists p ->
        p.2.Nodup /\ forall w, Membership.mem p.2 w -> lbl w = DecompRole.clique p.1 := by
      intro p hp
      let (Exists.intro i (And.intro _ heq)) := List.mem_map.mp (List.mem_filter.mp hp).1
      subst heq
      exact And.intro (nodup_filter _ (List.nodup_finRange n))
        (fun w hw => beq_iff_eq.mp (List.mem_filter.mp hw).2)
    have hbp_ok : forall p, Membership.mem bpLists p ->
        (p.2.1 ++ p.2.2).Nodup /\
        (forall w, Membership.mem p.2.1 w -> lbl w = DecompRole.bipL p.1) /\
        (forall w, Membership.mem p.2.2 w -> lbl w = DecompRole.bipR p.1) := by
      intro p hp
      let (Exists.intro j (And.intro _ heq)) := List.mem_map.mp (List.mem_filter.mp hp).1
      subst heq
      refine And.intro (List.nodup_append.mpr (And.intro (nodup_filter _ (List.nodup_finRange n))
        (And.intro (nodup_filter _ (List.nodup_finRange n)) (fun a ha b hb hab => by
          subst hab
          have h1 : lbl a = DecompRole.bipL j := beq_iff_eq.mp (List.mem_filter.mp ha).2
          have h2 : lbl a = DecompRole.bipR j := beq_iff_eq.mp (List.mem_filter.mp hb).2
          rw [h1] at h2; cases h2))))
        (And.intro (fun w hw => beq_iff_eq.mp (List.mem_filter.mp hw).2)
          (fun w hw => beq_iff_eq.mp (List.mem_filter.mp hw).2))
    have hcls_pw : clLists.Pairwise (fun p1 p2 => Ne p1.1 p2.1) :=
      List.Pairwise.imp (fun h => h) (List.Pairwise.filter _ (List.pairwise_map.mpr (List.nodup_finRange t)))
    have hbps_pw : bpLists.Pairwise (fun p1 p2 => Ne p1.1 p2.1) :=
      List.Pairwise.imp (fun h => h) (List.Pairwise.filter _ (List.pairwise_map.mpr (List.nodup_finRange k)))
    have hseq_ne_dom : forall w, Membership.mem seq w -> Ne (lbl w) DecompRole.dom := by
      intro w hw
      rcases List.mem_append.mp hw with hw1 | hw2
      . let (Exists.intro p (And.intro hp hwp)) := List.mem_flatMap.mp hw1
        rw [(hcl_ok p hp).2 w hwp]; simp
      . let (Exists.intro p (And.intro hp hwp)) := List.mem_flatMap.mp hw2
        rcases List.mem_append.mp hwp with h1 | h2
        . rw [(hbp_ok p hp).2.1 w h1]; simp
        . rw [(hbp_ok p hp).2.2 w h2]; simp
    have hdom_eq : forall w, Membership.mem domList w -> lbl w = DecompRole.dom :=
      fun w hw => beq_iff_eq.mp (List.mem_filter.mp hw).2
    have hmem_order : forall v : Fin n, Membership.mem order v := by
      intro v
      dsimp only [order, seq]
      cases hlv : lbl v with
      | dom =>
          exact List.mem_append_right _ (List.mem_filter.mpr (And.intro (List.mem_finRange v) (by simp [hlv])))
      | clique i =>
          apply List.mem_append_left; apply List.mem_append_left; rw [List.mem_flatMap]
          let bk := (List.finRange n).filter (fun w => lbl w == DecompRole.clique i)
          have hvin : Membership.mem bk v := List.mem_filter.mpr (And.intro (List.mem_finRange v) (by simp [hlv]))
          have hne : (!(bk.isEmpty)) = true := by
            cases hbk : bk with
            | nil => rw [hbk] at hvin; cases hvin
            | cons _ _ => rfl
          exact Exists.intro (i, bk) (And.intro (List.mem_filter.mpr (And.intro
            (List.mem_map.mpr (Exists.intro i (And.intro (List.mem_finRange i) rfl))) hne)) hvin)
      | bipL j =>
          apply List.mem_append_left; apply List.mem_append_right; rw [List.mem_flatMap]
          let bL := (List.finRange n).filter (fun w => lbl w == DecompRole.bipL j)
          let bR := (List.finRange n).filter (fun w => lbl w == DecompRole.bipR j)
          have hvin : Membership.mem bL v := List.mem_filter.mpr (And.intro (List.mem_finRange v) (by simp [hlv]))
          have hne : (!(bL.isEmpty) || !(bR.isEmpty)) = true := by
            cases hbk : bL with | nil => rw [hbk] at hvin; cases hvin | cons _ _ => rfl
          exact Exists.intro (j, (bL, bR)) (And.intro (List.mem_filter.mpr (And.intro
            (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl))) hne))
            (List.mem_append_left _ hvin))
      | bipR j =>
          apply List.mem_append_left; apply List.mem_append_right; rw [List.mem_flatMap]
          let bL := (List.finRange n).filter (fun w => lbl w == DecompRole.bipL j)
          let bR := (List.finRange n).filter (fun w => lbl w == DecompRole.bipR j)
          have hvin : Membership.mem bR v := List.mem_filter.mpr (And.intro (List.mem_finRange v) (by simp [hlv]))
          have hne : (!(bL.isEmpty) || !(bR.isEmpty)) = true := by
            cases hbk : bR with | nil => rw [hbk] at hvin; cases hvin | cons _ _ => simp
          exact Exists.intro (j, (bL, bR)) (And.intro (List.mem_filter.mpr (And.intro
            (List.mem_map.mpr (Exists.intro j (And.intro (List.mem_finRange j) rfl))) hne))
            (List.mem_append_right _ hvin))
    have hcl_nd : (clLists.flatMap Prod.snd).Nodup := by
      refine nodup_flatMap_disj Prod.snd clLists (fun p hp => (hcl_ok p hp).1) ?_
      refine List.Pairwise.imp_of_mem (fun {p1 p2} hp1 hp2 hne x hx1 hx2 => ?_) hcls_pw
      have h1 := (hcl_ok p1 hp1).2 x hx1
      have h2 := (hcl_ok p2 hp2).2 x hx2
      rw [h1] at h2; exact hne (DecompRole.clique.inj h2)
    have hbp_nd : (bpLists.flatMap (fun p => p.2.1 ++ p.2.2)).Nodup := by
      refine nodup_flatMap_disj (fun p => p.2.1 ++ p.2.2) bpLists (fun p hp => (hbp_ok p hp).1) ?_
      refine List.Pairwise.imp_of_mem (fun {p1 p2} hp1 hp2 hne x hx1 hx2 => ?_) hbps_pw
      have h1 := (List.mem_append.mp hx1).elim (fun h => Or.inl ((hbp_ok p1 hp1).2.1 x h))
        (fun h => Or.inr ((hbp_ok p1 hp1).2.2 x h))
      have h2 := (List.mem_append.mp hx2).elim (fun h => Or.inl ((hbp_ok p2 hp2).2.1 x h))
        (fun h => Or.inr ((hbp_ok p2 hp2).2.2 x h))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at h2
      . exact hne (DecompRole.bipL.inj h2)
      . cases h2
      . cases h2
      . exact hne (DecompRole.bipR.inj h2)
    have hord_nd : order.Nodup := by
      refine List.nodup_append.mpr (And.intro (List.nodup_append.mpr (And.intro hcl_nd (And.intro hbp_nd ?_)))
        (And.intro (nodup_filter _ (List.nodup_finRange n)) ?_))
      . intro a ha b hb hab; subst hab
        let (Exists.intro p (And.intro hp hap)) := List.mem_flatMap.mp ha
        let (Exists.intro q (And.intro hq haq)) := List.mem_flatMap.mp hb
        have h1 := (hcl_ok p hp).2 a hap
        rcases List.mem_append.mp haq with h2 | h2
        . rw [(hbp_ok q hq).2.1 a h2] at h1; cases h1
        . rw [(hbp_ok q hq).2.2 a h2] at h1; cases h1
      . intro a ha b hb hab; subst hab
        exact hseq_ne_dom a ha (hdom_eq a hb)
    have hiso_perm : FinGraphIso H (induceList H order) :=
      { toFun := fun v => listFindIdxPos v order (hmem_order v)
        invFun := fun i => order[i.val]
        left_inv := fun v => listFindIdxPos_get v order (hmem_order v)
        right_inv := fun i => listFindIdxPos_of_nodup order hord_nd i
        map_adj := fun u v => by
          dsimp only [induceList]
          rw [listFindIdxPos_get u order (hmem_order u), listFindIdxPos_get v order (hmem_order v)] }
    have hcross_dom : forall a, Membership.mem seq a -> forall b, Membership.mem domList b -> H.adj a b = true := by
      intro a ha b hb
      have hab : Ne a b := fun heq => by subst heq; exact hseq_ne_dom a ha (hdom_eq a hb)
      rw [hlbl a b hab, hdom_eq b hb]
      cases lbl a <;> rfl
    have hiso_join_split := induceList_append_iso H seq domList true hcross_dom
    have hiso_seq := induceList_iterUnion_iso H lbl hlbl clLists bpLists hcls_pw hbps_pw hcl_ok hbp_ok
    have hiso_dom : FinGraphIso (induceList H domList) (completeGraph domList.length) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_adj := fun u v => by
          dsimp only [induceList, completeGraph, id]
          by_cases huv : u = v
          . subst huv; simp [H.loopless]
          . have hne_v : Ne domList[u.val] domList[v.val] := fun heq =>
              huv (Fin.ext (nodup_getElem_inj (nodup_filter _ (List.nodup_finRange n)) u.isLt v.isLt heq))
            rw [hlbl _ _ hne_v, hdom_eq _ (List.getElem_mem u.isLt)]
            simp [decompAdj, beq_false_of_ne huv] }
    refine Exists.intro cliques (Exists.intro bips (Exists.intro domList.length
      (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    . dsimp only [cliques, clLists]; rw [List.length_map]
      simpa using List.length_filter_le (fun p : Prod (Fin t) (List (Fin n)) => !(p.2.isEmpty))
        ((List.finRange t).map _)
    . dsimp only [bips, bpLists]; rw [List.length_map]
      simpa using List.length_filter_le
        (fun p : Prod (Fin k) (Prod (List (Fin n)) (List (Fin n))) => !(p.2.1.isEmpty) || !(p.2.2.isEmpty))
        ((List.finRange k).map _)
    . intro s hs
      let (Exists.intro p (And.intro hp hpeq)) := List.mem_map.mp hs
      have hne := (List.mem_filter.mp hp).2
      rw [<- hpeq]; cases h2 : p.2 with | nil => simp [h2] at hne | cons _ _ => exact Nat.succ_pos _
    . intro pq hpq
      let (Exists.intro p (And.intro hp hpeq)) := List.mem_map.mp hpq
      have hne := (List.mem_filter.mp hp).2
      rw [<- hpeq]
      cases h1 : p.2.1 with
      | nil =>
          cases h2 : p.2.2 with
          | nil => simp [h1, h2] at hne
          | cons _ _ => simp only [List.length_nil, List.length_cons]; omega
      | cons _ _ => simp only [List.length_cons]; omega
    . exact Nonempty.intro (finGraphIsoTrans hiso_perm
        (finGraphIsoTrans hiso_join_split (finGraphIsoJoin hiso_seq hiso_dom)))
  . intro (Exists.intro cliques (Exists.intro bips (Exists.intro r
      (And.intro hcl (And.intro hbp (And.intro _ (And.intro _ (Nonempty.intro iso))))))))
    exact hasStructDecomp_mono hcl hbp
      (hasStructDecomp_iso (finGraphIsoSymm iso) (explicitStructGraph_hasStructDecomp cliques bips r))


/-! ## Section 3: Observation 1 (`mr <= 1`), Lemma 2 (`A = U^T B U`), and `2 x 2` Congruence -/

/-- `G` is the disjoint union of a complete graph and an independent collection of vertices. -/
def IsCliquePlusIsolates {n : Nat} (G : FinGraph n) : Prop :=
  exists S : Fin n -> Bool,
    forall u v : Fin n, Ne u v -> (G.adj u v = true <-> S u = true /\ S v = true)

/-- **Observation 1:** Over any field `K`, `mr(K, G) <= 1` iff `G` is the union of a complete
graph and an independent collection of vertices. -/
theorem obs1_minRankLe_one {F : Type} (K : FieldOps F) {n : Nat} (G : FinGraph n) :
    MinRankLe K G 1 <-> IsCliquePlusIsolates G := by
  constructor
  . intro (Exists.intro M (And.intro hrk hrep))
    have hspec := colBasis_spec K M
    have hblen : (colBasis K M).length <= 1 := hrk
    cases hB : colBasis K M with
    | nil =>
        refine Exists.intro (fun _ => false) (fun u v huv => ?_)
        constructor
        . intro hadj
          have hnz := (represents_adj_true_iff hrep huv).mpr hadj
          have hsp := hspec.2.2 v; rw [hB] at hsp
          have hv0 : colVec M v = vecZero K n := by
            generalize hw : colVec M v = w at hsp
            cases hsp; rfl
          exact False.elim (hnz (congrFun hv0 u))
        . intro h; cases h.1
    | cons c rest =>
        cases rest with
        | cons _ _ => rw [hB] at hblen; simp at hblen
        | nil =>
            let u : Fin n -> F := colVec M c
            have hcol : forall j : Fin n, exists a : F, colVec M j = vecScale K a u := by
              intro j
              have hsp := hspec.2.2 j
              rw [hB, List.map_singleton] at hsp
              let (Exists.intro a (Exists.intro r (And.intro hr heq))) := (inSpan_cons_iff K u [] _).mp hsp
              cases hr
              refine Exists.intro a ?_
              funext i; have hi := congrFun heq i
              dsimp only [vecAdd, vecScale, vecZero] at hi |-; rw [hi, K.add_zero]
            have huc_nz : Ne (u c) K.zero := by
              intro huc0
              have hu_nz : Ne u (vecZero K n) := by
                intro huz
                have hli := hspec.2.1; rw [hB, List.map_singleton] at hli
                dsimp only [u] at huz
                cases hli with | cons _ _ hnot _ => exact hnot (by rw [huz]; exact InSpan.nil)
              letI := K.decEq
              have hex : exists i0 : Fin n, Ne (u i0) K.zero := by
                cases hfl : (List.finRange n).filter (fun i => !(decide (u i = K.zero))) with
                | nil =>
                    exfalso; apply hu_nz; funext i0
                    by_cases hi0 : u i0 = K.zero
                    . exact hi0
                    . exfalso
                      have hm : Membership.mem ((List.finRange n).filter (fun i => !(decide (u i = K.zero)))) i0 :=
                        List.mem_filter.mpr (And.intro (List.mem_finRange i0) (by simp [hi0]))
                      rw [hfl] at hm; cases hm
                | cons i0 _ =>
                    have hm : Membership.mem ((List.finRange n).filter (fun i => !(decide (u i = K.zero)))) i0 := by
                      rw [hfl]; exact List.mem_cons_self
                    exact Exists.intro i0 (fun hz => by have hne := (List.mem_filter.mp hm).2; simp [hz] at hne)
              let (Exists.intro i0 hi0) := hex
              let (Exists.intro a0 ha0) := hcol i0
              have h1 : M c i0 = K.mul a0 (u c) := congrFun ha0 c
              rw [huc0, K.mul_zero] at h1
              exact hi0 ((hrep.1 i0 c).trans h1)
            letI := K.decEq
            refine Exists.intro (fun i => !(decide (u i = K.zero))) (fun i j hij => ?_)
            have hfact : forall x y : Fin n, M x y = K.mul (K.inv (u c)) (K.mul (u x) (u y)) := by
              intro x y
              let (Exists.intro ay hay) := hcol y
              have hxy : M x y = K.mul ay (u x) := congrFun hay x
              have hcy : M c y = K.mul ay (u c) := congrFun hay c
              have huy : u y = M c y := hrep.1 y c
              have hay_eq : ay = K.mul (K.inv (u c)) (u y) := by
                rw [huy, hcy, K.mul_comm ay (u c), <- K.mul_assoc, K.inv_mul huc_nz, K.one_mul]
              rw [hxy, hay_eq, K.mul_assoc, K.mul_comm (u y) (u x)]
            rw [<- represents_adj_true_iff hrep hij, hfact i j]
            constructor
            . intro hnz
              have hi_nz : Ne (u i) K.zero := fun hz => hnz (by rw [hz, K.zero_mul, K.mul_zero])
              have hj_nz : Ne (u j) K.zero := fun hz => hnz (by rw [hz, K.mul_zero, K.mul_zero])
              simp [hi_nz, hj_nz]
            . intro (And.intro hi hj)
              have hi_nz : Ne (u i) K.zero := fun hz => by simp [hz] at hi
              have hj_nz : Ne (u j) K.zero := fun hz => by simp [hz] at hj
              exact K.mul_ne_zero (inv_ne_zero K huc_nz) (K.mul_ne_zero hi_nz hj_nz)
  . intro (Exists.intro S hS)
    let v : Fin n -> F := fun i => if S i then K.one else K.zero
    let M : Mat F n n := fun i j => K.mul (v i) (v j)
    refine Exists.intro M (And.intro ?_ (And.intro (fun i j => K.mul_comm (v i) (v j)) ?_))
    . refine matRank_le_spanning_length K M [v] (fun j => ?_)
      have hcol : colVec M j = vecAdd K (vecScale K (v j) v) (vecZero K n) := by
        funext i; dsimp only [colVec, M, vecAdd, vecScale, vecZero]
        rw [K.mul_comm (v j) (v i), K.add_zero]
      rw [hcol]; exact InSpan.cons v [] (v j) (vecZero K n) InSpan.nil
    . intro i j hij
      dsimp only [M]; rw [K.mul_eq_zero_iff]
      have hiff := hS i j hij
      cases hSi : S i <;> cases hSj : S j <;>
        simp [v, hSi, hSj, K.zero_ne_one.symm] at hiff |-
      . exact hiff
      . exact hiff
      . exact hiff
      . rw [hiff]

/-- Complement of a clique-plus-isolates graph satisfies `HasStructDecomp G.compl t k`
whenever `1 <= k` (handling `m = 0, 1` and `m >= 2` uniformly). -/
theorem obs1_compl_hasStructDecomp {n t k : Nat} {G : FinGraph n}
    (hk : 1 <= k) (h : IsCliquePlusIsolates G) : HasStructDecomp G.compl t k := by
  let (Exists.intro S hS) := h
  refine Exists.intro (fun v => if S v then DecompRole.bipL (Fin.mk 0 (by omega)) else DecompRole.dom) ?_
  intro u v huv
  dsimp only [FinGraph.compl]; rw [beq_false_of_ne huv]
  have hiff := hS u v huv
  cases hSu : S u <;> cases hSv : S v
  . simp only [Bool.false_eq_true, ite_false, decompAdj]
    cases hadj : G.adj u v with
    | false => rfl
    | true => exact False.elim (by have h1 := hiff.mp hadj; rw [hSu] at h1; cases h1.1)
  . simp only [Bool.false_eq_true, ite_false, ite_true, decompAdj]
    cases hadj : G.adj u v with
    | false => rfl
    | true => exact False.elim (by have h1 := hiff.mp hadj; rw [hSu] at h1; cases h1.1)
  . simp only [Bool.false_eq_true, ite_true, ite_false, decompAdj]
    cases hadj : G.adj u v with
    | false => rfl
    | true => exact False.elim (by have h1 := hiff.mp hadj; rw [hSv] at h1; cases h1.2)
  . simp only [ite_true, decompAdj]; rw [hiff.mpr (And.intro hSu hSv)]; rfl

/-- Symmetric bilinear form `u^T B v` on `F^2`. -/
def quadForm2 {F : Type} (K : FieldOps F) (B : Mat F 2 2) (u v : Fin 2 -> F) : F :=
  K.add
    (K.mul (u 0) (K.add (K.mul (B 0 0) (v 0)) (K.mul (B 0 1) (v 1))))
    (K.mul (u 1) (K.add (K.mul (B 1 0) (v 0)) (K.mul (B 1 1) (v 1))))

/-- Matrix product `U^T B U : Mat F n n` for `B : Mat F 2 2` and `U : Mat F 2 n`. -/
def gramMat2 {F : Type} (K : FieldOps F) {n : Nat} (B : Mat F 2 2) (U : Mat F 2 n) : Mat F n n :=
  fun i j => quadForm2 K B (colVec U i) (colVec U j)

/-- Determinant `B_{0,0} B_{1,1} - B_{0,1} B_{1,0}` of a `2 x 2` matrix. -/
def det2 {F : Type} (K : FieldOps F) (B : Mat F 2 2) : F :=
  K.sub (K.mul (B 0 0) (B 1 1)) (K.mul (B 0 1) (B 1 0))

/-- `quadForm2 K B` is symmetric when `B` is symmetric. -/
theorem quadForm2_symm {F : Type} (K : FieldOps F) {B : Mat F 2 2} (hsym : IsSymmetric B)
    (u v : Fin 2 -> F) : quadForm2 K B u v = quadForm2 K B v u := by
  dsimp only [quadForm2]
  have h01 : B 0 1 = B 1 0 := hsym 0 1
  rw [K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib, h01]
  have sw : forall x c y : F, K.mul x (K.mul c y) = K.mul y (K.mul c x) := fun x c y => by
    rw [<- K.mul_assoc, K.mul_comm x c, K.mul_assoc, K.mul_comm x y, <- K.mul_assoc, K.mul_comm c y, K.mul_assoc]
  rw [sw (u 0) (B 0 0) (v 0), sw (u 1) (B 1 1) (v 1), sw (u 0) (B 1 0) (v 1), sw (u 1) (B 1 0) (v 0)]
  rw [K.add_assoc, <- K.add_assoc (K.mul (v 1) (K.mul (B 1 0) (u 0))),
    K.add_comm (K.mul (v 1) (K.mul (B 1 0) (u 0))) (K.mul (v 0) (K.mul (B 1 0) (u 1))),
    K.add_assoc, <- K.add_assoc]

/-- `U^T B U` is symmetric whenever `B` is symmetric. -/
theorem gramMat2_isSymmetric {F : Type} (K : FieldOps F) {n : Nat} {B : Mat F 2 2}
    (hsym : IsSymmetric B) (U : Mat F 2 n) : IsSymmetric (gramMat2 K B U) :=
  fun i j => quadForm2_symm K hsym (colVec U i) (colVec U j)

/-- `U^T B U` always has rank at most 2. -/
theorem gramMat2_rank_le_two {F : Type} (K : FieldOps F) {n : Nat} (B : Mat F 2 2)
    (U : Mat F 2 n) : matRank K (gramMat2 K B U) <= 2 := by
  refine matRank_le_spanning_length K (gramMat2 K B U) [rowVec U 0, rowVec U 1] (fun j => ?_)
  let c0 := K.add (K.mul (B 0 0) (U 0 j)) (K.mul (B 0 1) (U 1 j))
  let c1 := K.add (K.mul (B 1 0) (U 0 j)) (K.mul (B 1 1) (U 1 j))
  have hcol : colVec (gramMat2 K B U) j =
      vecAdd K (vecScale K c0 (rowVec U 0))
        (vecAdd K (vecScale K c1 (rowVec U 1)) (vecZero K n)) := by
    funext i
    dsimp only [colVec, gramMat2, quadForm2, vecAdd, vecScale, rowVec, vecZero, c0, c1]
    rw [K.add_zero, K.mul_comm (U 0 i), K.mul_comm (U 1 i)]
  rw [hcol]; exact InSpan.cons _ _ c0 _ (InSpan.cons _ _ c1 _ InSpan.nil)

private theorem field_quad_scale_term {F : Type} (K : FieldOps F) (a b c x y : F) :
    K.mul (K.mul a x) (K.mul c (K.mul b y)) = K.mul (K.mul a b) (K.mul x (K.mul c y)) := by
  have h1 : K.mul c (K.mul b y) = K.mul b (K.mul c y) := by
    rw [<- K.mul_assoc, K.mul_comm c b, K.mul_assoc]
  rw [h1, K.mul_assoc, <- K.mul_assoc x b, K.mul_comm x b, K.mul_assoc b x, <- K.mul_assoc]

/-- Scaling pulls out of `quadForm2 K B`. -/
theorem quadForm2_scale_both {F : Type} (K : FieldOps F) (B : Mat F 2 2)
    (a b : F) (u v : Fin 2 -> F) :
    quadForm2 K B (vecScale K a u) (vecScale K b v) =
    K.mul (K.mul a b) (quadForm2 K B u v) := by
  dsimp only [quadForm2, vecScale]
  rw [K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib,
    K.left_distrib, K.left_distrib]
  rw [field_quad_scale_term K a b (B 0 0) (u 0) (v 0),
    field_quad_scale_term K a b (B 0 1) (u 0) (v 1),
    field_quad_scale_term K a b (B 1 0) (u 1) (v 0),
    field_quad_scale_term K a b (B 1 1) (u 1) (v 1)]

/-- **Lemma 2 (`[1]` Lemma 1, inline):** Every symmetric `n x n` matrix `A` of rank 2 over
any field `K` factors as `A = U^T B U` with symmetric invertible `B : Mat F 2 2`. -/
theorem lemma2_rank_two_factor {F : Type} (K : FieldOps F) {n : Nat} (A : Mat F n n)
    (hsym : IsSymmetric A) (hrk : matRank K A = 2) :
    exists (B : Mat F 2 2) (U : Mat F 2 n),
      IsSymmetric B /\ Ne (det2 K B) K.zero /\ A = gramMat2 K B U := by
  have hspec := colBasis_spec K A
  have hblen : (colBasis K A).length = 2 := hrk
  cases hB : colBasis K A with
  | nil => rw [hB] at hblen; simp at hblen
  | cons c0 rest =>
      cases rest with
      | nil => rw [hB] at hblen; simp at hblen
      | cons c1 rest2 =>
          cases rest2 with
          | cons _ _ => rw [hB] at hblen; simp at hblen
          | nil =>
              have hcol_ex : forall j : Fin n, exists p : Prod F F,
                  forall i : Fin n, A i j = K.add (K.mul p.1 (A i c0)) (K.mul p.2 (A i c1)) := by
                intro j
                have hsp := hspec.2.2 j
                rw [hB, List.map_cons, List.map_singleton] at hsp
                let (Exists.intro a0 (Exists.intro r0 (And.intro hr0 heq0))) :=
                  (inSpan_cons_iff K (colVec A c0) [colVec A c1] (colVec A j)).mp hsp
                let (Exists.intro a1 (Exists.intro r1 (And.intro hr1 heq1))) :=
                  (inSpan_cons_iff K (colVec A c1) [] r0).mp hr0
                cases hr1
                refine Exists.intro (a0, a1) (fun i => ?_)
                have h0 := congrFun heq0 i; have h1 := congrFun heq1 i
                dsimp only [colVec, vecAdd, vecScale, vecZero] at h0 h1
                rw [h0, h1, K.add_zero]
              let U : Mat F 2 n := fun r j =>
                if r.val = 0 then (Classical.choose (hcol_ex j)).1
                else (Classical.choose (hcol_ex j)).2
              have hU_eq : forall i j : Fin n,
                  A i j = K.add (K.mul (U 0 j) (A i c0)) (K.mul (U 1 j) (A i c1)) :=
                fun i j => Classical.choose_spec (hcol_ex j) i
              let B : Mat F 2 2 := fun r s =>
                A (if r.val = 0 then c0 else c1) (if s.val = 0 then c0 else c1)
              have hB_sym : IsSymmetric B := fun r s => hsym _ _
              have hA_eq : A = gramMat2 K B U := by
                funext i j
                dsimp only [gramMat2, quadForm2, colVec, B]
                have hic0 : A i c0 = K.add (K.mul (U 0 i) (A c0 c0)) (K.mul (U 1 i) (A c0 c1)) := by
                  rw [hsym i c0]; exact hU_eq c0 i
                have hic1 : A i c1 = K.add (K.mul (U 0 i) (A c1 c0)) (K.mul (U 1 i) (A c1 c1)) := by
                  rw [hsym i c1]; exact hU_eq c1 i
                rw [hU_eq i j, hic0, hic1]
                simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
                rw [K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib]
                have t1 : K.mul (U 0 j) (K.mul (U 0 i) (A c0 c0)) = K.mul (U 0 i) (K.mul (A c0 c0) (U 0 j)) := by
                  rw [K.mul_comm (U 0 j), K.mul_assoc, K.mul_comm (A c0 c0)]
                have t2 : K.mul (U 0 j) (K.mul (U 1 i) (A c0 c1)) = K.mul (U 1 i) (K.mul (A c1 c0) (U 0 j)) := by
                  rw [hsym c0 c1, K.mul_comm (U 0 j), K.mul_assoc, K.mul_comm (A c1 c0)]
                have t3 : K.mul (U 1 j) (K.mul (U 0 i) (A c1 c0)) = K.mul (U 0 i) (K.mul (A c0 c1) (U 1 j)) := by
                  rw [hsym c1 c0, K.mul_comm (U 1 j), K.mul_assoc, K.mul_comm (A c0 c1)]
                have t4 : K.mul (U 1 j) (K.mul (U 1 i) (A c1 c1)) = K.mul (U 1 i) (K.mul (A c1 c1) (U 1 j)) := by
                  rw [K.mul_comm (U 1 j), K.mul_assoc, K.mul_comm (A c1 c1)]
                rw [t1, t2, t3, t4, K.add_assoc, <- K.add_assoc (K.mul (U 1 i) (K.mul (A c1 c0) (U 0 j))),
                  K.add_comm (K.mul (U 1 i) (K.mul (A c1 c0) (U 0 j))) (K.mul (U 0 i) (K.mul (A c0 c1) (U 1 j))),
                  K.add_assoc, <- K.add_assoc]
              have hdet_nz : Ne (det2 K B) K.zero := by
                intro hdet0
                have h01_eq : B 0 1 = B 1 0 := hB_sym 0 1
                have hprod_eq : K.mul (B 0 0) (B 1 1) = K.mul (B 0 1) (B 1 0) :=
                  (K.sub_eq_zero_iff _ _).mp hdet0
                have hle1 : matRank K A <= 1 := by
                  by_cases h00 : B 0 0 = K.zero
                  . rw [h00, K.zero_mul, h01_eq] at hprod_eq
                    have h10 : B 1 0 = K.zero := by
                      rcases (K.mul_eq_zero_iff (B 1 0) (B 1 0)).mp hprod_eq.symm with h | h <;> exact h
                    refine matRank_le_spanning_length K A [rowVec U 1] (fun j => ?_)
                    have hcol : colVec A j =
                        vecAdd K (vecScale K (K.mul (B 1 1) (U 1 j)) (rowVec U 1)) (vecZero K n) := by
                      funext i
                      have ha := congrFun (congrFun hA_eq i) j
                      dsimp only [colVec, gramMat2, quadForm2, vecAdd, vecScale, rowVec, vecZero] at ha |-
                      rw [ha, h00, h01_eq, h10, K.zero_mul, K.zero_mul, K.zero_add, K.mul_zero,
                        K.zero_add, K.zero_add, K.add_zero, K.mul_comm (U 1 i)]
                    rw [hcol]; exact InSpan.cons _ _ _ _ InSpan.nil
                  . let lam := K.div (B 1 0) (B 0 0)
                    let v : Fin n -> F := fun i => K.add (U 0 i) (K.mul lam (U 1 i))
                    have hB01 : B 0 1 = K.mul lam (B 0 0) := by rw [h01_eq]; exact (K.div_mul_cancel (B 1 0) h00).symm
                    have hB10 : B 1 0 = K.mul lam (B 0 0) := (K.div_mul_cancel (B 1 0) h00).symm
                    have hB11 : B 1 1 = K.mul lam (K.mul lam (B 0 0)) := by
                      have h1 : K.mul (B 0 0) (B 1 1) = K.mul (B 0 0) (K.mul lam (K.mul lam (B 0 0))) := by
                        rw [hprod_eq, hB01, hB10]
                        rw [K.mul_comm lam (B 0 0), K.mul_assoc (B 0 0) lam (K.mul (B 0 0) lam)]
                      have h2 := congrArg (K.mul (K.inv (B 0 0))) h1
                      rw [<- K.mul_assoc, <- K.mul_assoc, K.inv_mul h00, K.one_mul, K.one_mul] at h2
                      exact h2
                    refine matRank_le_spanning_length K A [v] (fun j => ?_)
                    have hcol : colVec A j =
                        vecAdd K (vecScale K (K.mul (B 0 0) (v j)) v) (vecZero K n) := by
                      funext i
                      have ha := congrFun (congrFun hA_eq i) j
                      dsimp only [colVec, gramMat2, quadForm2, vecAdd, vecScale, v, vecZero] at ha |-
                      rw [ha, hB01, hB10, hB11, K.add_zero]
                      rw [K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib,
                        K.right_distrib, K.right_distrib]
                      have e1 : K.mul (U 0 i) (K.mul (B 0 0) (U 0 j)) =
                          K.mul (K.mul (B 0 0) (U 0 j)) (U 0 i) := K.mul_comm _ _
                      have e2 : K.mul (U 0 i) (K.mul (K.mul lam (B 0 0)) (U 1 j)) =
                          K.mul (K.mul (B 0 0) (K.mul lam (U 1 j))) (U 0 i) := by
                        rw [K.mul_comm (U 0 i), K.mul_comm lam (B 0 0), K.mul_assoc (B 0 0)]
                      have e3 : K.mul (U 1 i) (K.mul (K.mul lam (B 0 0)) (U 0 j)) =
                          K.mul (K.mul (B 0 0) (U 0 j)) (K.mul lam (U 1 i)) := by
                        rw [K.mul_comm (U 1 i), K.mul_comm lam (B 0 0), K.mul_assoc (B 0 0),
                          K.mul_comm lam (U 0 j), <- K.mul_assoc (B 0 0), K.mul_assoc]
                      have e4 : K.mul (U 1 i) (K.mul (K.mul lam (K.mul lam (B 0 0))) (U 1 j)) =
                          K.mul (K.mul (B 0 0) (K.mul lam (U 1 j))) (K.mul lam (U 1 i)) := by
                        rw [K.mul_comm (U 1 i), K.mul_assoc lam (K.mul lam (B 0 0)) (U 1 j),
                          K.mul_comm lam (B 0 0), K.mul_assoc (B 0 0) lam (U 1 j),
                          K.mul_comm lam (K.mul (B 0 0) (K.mul lam (U 1 j))), K.mul_assoc]
                      rw [e1, e2, e3, e4, K.add_assoc,
                        <- K.add_assoc (K.mul (K.mul (B 0 0) (K.mul lam (U 1 j))) (U 0 i)),
                        K.add_comm (K.mul (K.mul (B 0 0) (K.mul lam (U 1 j))) (U 0 i))
                          (K.mul (K.mul (B 0 0) (U 0 j)) (K.mul lam (U 1 i))),
                        K.add_assoc, <- K.add_assoc]
                    rw [hcol]; exact InSpan.cons _ _ _ _ InSpan.nil
                omega
              exact Exists.intro B (Exists.intro U (And.intro hB_sym (And.intro hdet_nz hA_eq)))

/-- `2 x 2` diagonal matrix `diag(d1, d2)`. -/
def diagB {F : Type} (K : FieldOps F) (d1 d2 : F) : Mat F 2 2 :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then d1 else K.zero)
    else (if j.val = 0 then K.zero else d2)

/-- `diagB K d1 d2` is symmetric. -/
theorem diagB_isSymmetric {F : Type} (K : FieldOps F) (d1 d2 : F) :
    IsSymmetric (diagB K d1 d2) := by
  intro i j; dsimp only [diagB]
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' => cases j' using Fin.cases with | zero => rfl | succ k => exact k.elim0
  | succ i' =>
      cases i' using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' => cases j' using Fin.cases with | zero => rfl | succ k => exact k.elim0
      | succ k => exact k.elim0

/-- `2 x 2` hyperbolic symmetric matrix `[[0, 1], [1, 0]]`. -/
def hypB {F : Type} (K : FieldOps F) : Mat F 2 2 :=
  fun i j => if i == j then K.zero else K.one

/-- `hypB K` is symmetric. -/
theorem hypB_isSymmetric {F : Type} (K : FieldOps F) : IsSymmetric (hypB K) :=
  fun i j => by dsimp only [hypB]; rw [beq_symm_dec]

/-- Matrix-vector product `P v` for `P : Mat F 2 2` and `v : Fin 2 -> F`. -/
def mulVec2 {F : Type} (K : FieldOps F) (P : Mat F 2 2) (v : Fin 2 -> F) : Fin 2 -> F :=
  fun i => K.add (K.mul (P i 0) (v 0)) (K.mul (P i 1) (v 1))

/-- Explicit closed form for `quadForm2 K (diagB K d1 d2) u v`. -/
theorem quadForm2_diagB {F : Type} (K : FieldOps F) (d1 d2 : F) (u v : Fin 2 -> F) :
    quadForm2 K (diagB K d1 d2) u v =
    K.add (K.mul d1 (K.mul (u 0) (v 0))) (K.mul d2 (K.mul (u 1) (v 1))) := by
  dsimp only [quadForm2, diagB]
  simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
  rw [K.zero_mul, K.zero_mul, K.add_zero, K.zero_add]
  have h0 : K.mul (u 0) (K.mul d1 (v 0)) = K.mul d1 (K.mul (u 0) (v 0)) := by
    rw [<- K.mul_assoc, K.mul_comm (u 0) d1, K.mul_assoc]
  have h1 : K.mul (u 1) (K.mul d2 (v 1)) = K.mul d2 (K.mul (u 1) (v 1)) := by
    rw [<- K.mul_assoc, K.mul_comm (u 1) d2, K.mul_assoc]
  rw [h0, h1]

/-- Explicit closed form for `quadForm2 K (hypB K) u v`. -/
theorem quadForm2_hypB {F : Type} (K : FieldOps F) (u v : Fin 2 -> F) :
    quadForm2 K (hypB K) u v = K.add (K.mul (u 0) (v 1)) (K.mul (u 1) (v 0)) := by
  dsimp only [quadForm2, hypB]
  have h00 : ((0 : Fin 2) == 0) = true := rfl
  have h11 : ((1 : Fin 2) == 1) = true := rfl
  have h01 : ((0 : Fin 2) == 1) = false := rfl
  have h10 : ((1 : Fin 2) == 0) = false := rfl
  simp only [h00, h11, h01, h10, ite_true, ite_false, Bool.false_eq_true]
  rw [K.zero_mul, K.zero_mul, K.zero_add, K.add_zero, K.one_mul, K.one_mul]

private theorem field_diag_e11 {F : Type} (K : FieldOps F) (a lam x y : F) :
    K.mul a (K.mul (K.mul lam x) (K.mul lam y)) =
    K.mul (K.mul a (K.mul lam lam)) (K.mul x y) := by
  have h1 : K.mul (K.mul lam x) (K.mul lam y) = K.mul (K.mul lam lam) (K.mul x y) := by
    rw [K.mul_assoc lam x (K.mul lam y), <- K.mul_assoc x lam y, K.mul_comm x lam,
      K.mul_assoc lam x y, <- K.mul_assoc lam lam (K.mul x y)]
  rw [h1, <- K.mul_assoc]

private theorem congruence2_diag_of_b00_nz {F : Type} (K : FieldOps F) (B : Mat F 2 2)
    (hsym : IsSymmetric B) (hdet : Ne (det2 K B) K.zero) (h00 : Ne (B 0 0) K.zero) :
    exists (d1 d2 : F) (P : Mat F 2 2),
      Ne d1 K.zero /\ Ne d2 K.zero /\
      forall u v : Fin 2 -> F,
        quadForm2 K B u v = quadForm2 K (diagB K d1 d2) (mulVec2 K P u) (mulVec2 K P v) := by
  let a := B 0 0; let b := B 0 1; let c := B 1 1
  have h10 : B 1 0 = b := (hsym 0 1).symm
  let lam := K.div b a
  let d2 := K.div (det2 K B) a
  have hd2_nz : Ne d2 K.zero := div_ne_zero K hdet h00
  let P : Mat F 2 2 := fun i j =>
    if i.val = 0 then (if j.val = 0 then K.one else lam) else (if j.val = 0 then K.zero else K.one)
  refine Exists.intro a (Exists.intro d2 (Exists.intro P (And.intro h00 (And.intro hd2_nz (fun u v => ?_)))))
  rw [quadForm2_diagB]
  dsimp only [mulVec2, P, quadForm2]
  simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
  simp only [K.one_mul, K.zero_mul, K.zero_add]
  rw [h10]
  have halam : K.mul a lam = b := K.mul_div_cancel b h00
  have hd2_eq : K.add (K.mul a (K.mul lam lam)) d2 = c := by
    have h1 : K.mul a (K.mul lam lam) = K.mul b lam := by rw [<- K.mul_assoc, halam]
    rw [h1]
    have h2 : K.mul (K.add (K.mul b lam) d2) a = K.mul c a := by
      rw [K.right_distrib, K.mul_assoc, K.div_mul_cancel b h00, K.div_mul_cancel (det2 K B) h00]
      dsimp only [det2]; rw [h10, K.add_comm, K.sub_add_cancel, K.mul_comm a c]
    have h3 := congrArg (fun x => K.mul x (K.inv a)) h2
    rw [K.mul_assoc, K.mul_assoc, K.mul_inv a h00, K.mul_one, K.mul_one] at h3
    exact h3
  have hR : K.add (K.mul a (K.mul (K.add (u 0) (K.mul lam (u 1))) (K.add (v 0) (K.mul lam (v 1)))))
      (K.mul d2 (K.mul (u 1) (v 1))) =
      K.add (K.add (K.mul (u 0) (K.mul a (v 0))) (K.mul (u 0) (K.mul b (v 1))))
        (K.add (K.mul (u 1) (K.mul b (v 0))) (K.mul (u 1) (K.mul c (v 1)))) := by
    rw [K.right_distrib, K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib, K.left_distrib]
    have e00 : K.mul a (K.mul (u 0) (v 0)) = K.mul (u 0) (K.mul a (v 0)) := by
      rw [<- K.mul_assoc, K.mul_comm a (u 0), K.mul_assoc]
    have e01 : K.mul a (K.mul (u 0) (K.mul lam (v 1))) = K.mul (u 0) (K.mul b (v 1)) := by
      rw [<- K.mul_assoc, K.mul_comm a (u 0), K.mul_assoc, <- K.mul_assoc a lam (v 1), halam]
    have e10 : K.mul a (K.mul (K.mul lam (u 1)) (v 0)) = K.mul (u 1) (K.mul b (v 0)) := by
      rw [<- K.mul_assoc, <- K.mul_assoc, halam, K.mul_comm b (u 1), K.mul_assoc]
    have e11 : K.add (K.mul a (K.mul (K.mul lam (u 1)) (K.mul lam (v 1)))) (K.mul d2 (K.mul (u 1) (v 1))) =
        K.mul (u 1) (K.mul c (v 1)) := by
      rw [field_diag_e11 K a lam (u 1) (v 1), <- K.right_distrib, hd2_eq, <- K.mul_assoc,
        K.mul_comm c (u 1), K.mul_assoc]
    rw [e00, e01, e10, K.add_assoc (K.add _ _), K.add_assoc (K.mul (u 1) (K.mul b (v 0))), e11]
  rw [K.left_distrib, K.left_distrib]
  exact hR.symm

private theorem congruence2_diag_of_b11_nz {F : Type} (K : FieldOps F) (B : Mat F 2 2)
    (hsym : IsSymmetric B) (hdet : Ne (det2 K B) K.zero) (h11 : Ne (B 1 1) K.zero) :
    exists (d1 d2 : F) (P : Mat F 2 2),
      Ne d1 K.zero /\ Ne d2 K.zero /\
      forall u v : Fin 2 -> F,
        quadForm2 K B u v = quadForm2 K (diagB K d1 d2) (mulVec2 K P u) (mulVec2 K P v) := by
  let Bswap : Mat F 2 2 := fun i j => B (if i.val = 0 then 1 else 0) (if j.val = 0 then 1 else 0)
  have hsym_s : IsSymmetric Bswap := fun i j => hsym _ _
  have hdet_s : Ne (det2 K Bswap) K.zero := by
    dsimp only [det2, Bswap]
    simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
    rw [K.mul_comm (B 1 1) (B 0 0), K.mul_comm (B 1 0) (B 0 1)]
    exact hdet
  have h00_s : Ne (Bswap 0 0) K.zero := by simpa [Bswap] using h11
  let (Exists.intro d1 (Exists.intro d2 (Exists.intro P0 (And.intro hd1 (And.intro hd2 hP0))))) :=
    congruence2_diag_of_b00_nz K Bswap hsym_s hdet_s h00_s
  let P : Mat F 2 2 := fun i j => P0 i (if j.val = 0 then 1 else 0)
  refine Exists.intro d1 (Exists.intro d2 (Exists.intro P (And.intro hd1 (And.intro hd2 (fun u v => ?_)))))
  let sw : (Fin 2 -> F) -> (Fin 2 -> F) := fun w i => w (if i.val = 0 then 1 else 0)
  have hmul : forall w, mulVec2 K P w = mulVec2 K P0 (sw w) := fun w => by
    funext i; dsimp only [mulVec2, P, sw]
    simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
    exact K.add_comm _ _
  rw [hmul u, hmul v, <- hP0 (sw u) (sw v)]
  dsimp only [quadForm2, Bswap, sw]
  simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
  rw [K.add_comm (K.mul (B 1 1) (v 1)), K.add_comm (K.mul (B 0 1) (v 1)), K.add_comm]

/-- **`[2]` Congruence Diagonalization (Odd Characteristic):** Every invertible symmetric `2 x 2`
matrix over a field of characteristic `!= 2` is congruent to a nonsingular diagonal matrix. -/
theorem congruence2_odd {F : Type} (K : FieldOps F) (hc : Not (isChar2 K)) (B : Mat F 2 2)
    (hsym : IsSymmetric B) (hdet : Ne (det2 K B) K.zero) :
    exists (d1 d2 : F) (P : Mat F 2 2),
      Ne d1 K.zero /\ Ne d2 K.zero /\
      forall u v : Fin 2 -> F,
        quadForm2 K B u v = quadForm2 K (diagB K d1 d2) (mulVec2 K P u) (mulVec2 K P v) := by
  by_cases h00 : B 0 0 = K.zero
  . by_cases h11 : B 1 1 = K.zero
    . let b := B 0 1
      have h10 : B 1 0 = b := (hsym 0 1).symm
      have hb_nz : Ne b K.zero := fun hb0 => hdet (by
        dsimp only [det2]; rw [h00, h11, h10, hb0, K.zero_mul, K.mul_zero, K.sub_self])
      let two := K.add K.one K.one
      let d1 := K.div b two; let d2 := K.neg d1
      have hd1_nz : Ne d1 K.zero := div_ne_zero K hb_nz hc
      have hd2_nz : Ne d2 K.zero := neg_ne_zero K hd1_nz
      let P : Mat F 2 2 := fun i j =>
        if i.val = 0 then K.one else (if j.val = 0 then K.one else K.neg K.one)
      refine Exists.intro d1 (Exists.intro d2 (Exists.intro P (And.intro hd1_nz (And.intro hd2_nz (fun u v => ?_)))))
      rw [quadForm2_diagB]
      dsimp only [mulVec2, P, quadForm2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
      rw [h00, h11, h10, K.zero_mul, K.zero_mul, K.zero_add, K.add_zero]
      have hnegu : K.mul (K.neg K.one) (u 1) = K.neg (u 1) := by rw [K.neg_mul, K.one_mul]
      have hnegv : K.mul (K.neg K.one) (v 1) = K.neg (v 1) := by rw [K.neg_mul, K.one_mul]
      rw [K.one_mul, K.one_mul, K.one_mul, K.one_mul, hnegu, hnegv]
      have h2d1 : K.add d1 d1 = b := by
        have h1 : K.add d1 d1 = K.mul d1 two := by dsimp only [two]; rw [K.left_distrib, K.mul_one]
        rw [h1]; exact K.div_mul_cancel b hc
      have hexp : K.add (K.mul d1 (K.mul (K.add (u 0) (u 1)) (K.add (v 0) (v 1))))
          (K.mul (K.neg d1) (K.mul (K.add (u 0) (K.neg (u 1))) (K.add (v 0) (K.neg (v 1))))) =
          K.mul (K.add d1 d1) (K.add (K.mul (u 0) (v 1)) (K.mul (u 1) (v 0))) := by
        rw [K.neg_mul, <- FieldOps.sub, <- K.mul_sub]
        have hdiff : K.sub (K.mul (K.add (u 0) (u 1)) (K.add (v 0) (v 1)))
            (K.mul (K.add (u 0) (K.neg (u 1))) (K.add (v 0) (K.neg (v 1)))) =
            K.add (K.add (K.mul (u 0) (v 1)) (K.mul (u 1) (v 0)))
              (K.add (K.mul (u 0) (v 1)) (K.mul (u 1) (v 0))) := by
          rw [K.right_distrib, K.left_distrib, K.left_distrib,
            K.right_distrib, K.left_distrib, K.left_distrib,
            K.mul_neg, K.neg_mul, K.neg_mul, K.mul_neg, K.neg_neg]
          dsimp only [FieldOps.sub]
          rw [K.neg_add_eq, K.neg_add_eq, K.neg_add_eq, K.neg_neg, K.neg_neg]
          let a00 := K.mul (u 0) (v 0); let a01 := K.mul (u 0) (v 1)
          let a10 := K.mul (u 1) (v 0); let a11 := K.mul (u 1) (v 1)
          have hstep1 : K.add (K.add a00 a01) (K.add (K.neg a00) a01) = K.add a01 a01 := by
            rw [K.add_assoc, <- K.add_assoc a01 (K.neg a00) a01, K.add_comm a01 (K.neg a00),
              <- K.add_assoc a00 (K.add (K.neg a00) a01) a01,
              <- K.add_assoc a00 (K.neg a00) a01, K.add_neg, K.zero_add]
          have hstep2 : K.add (K.add a10 a11) (K.add a10 (K.neg a11)) = K.add a10 a10 := by
            rw [K.add_assoc, <- K.add_assoc a11 a10, K.add_comm a11 a10,
              K.add_assoc a10 a11, K.add_neg, K.add_zero]
          have hre : forall w x y z : F,
              K.add (K.add w x) (K.add y z) = K.add (K.add w y) (K.add x z) := fun w x y z => by
            rw [K.add_assoc, <- K.add_assoc x y z, K.add_comm x y, K.add_assoc y x z, <- K.add_assoc]
          rw [hre, hstep1, hstep2, hre]
        rw [hdiff, K.left_distrib, K.right_distrib]
      dsimp only [d2]
      have e0 : K.mul (u 0) (K.mul b (v 1)) = K.mul b (K.mul (u 0) (v 1)) := by
        rw [<- K.mul_assoc, K.mul_comm (u 0) b, K.mul_assoc]
      have e1 : K.mul (u 1) (K.mul b (v 0)) = K.mul b (K.mul (u 1) (v 0)) := by
        rw [<- K.mul_assoc, K.mul_comm (u 1) b, K.mul_assoc]
      rw [hexp, h2d1, K.left_distrib, e0, e1]
    . exact congruence2_diag_of_b11_nz K B hsym hdet h11
  . exact congruence2_diag_of_b00_nz K B hsym hdet h00

/-- **`[2]` Congruence Classification (Characteristic 2):** Every invertible symmetric `2 x 2`
matrix over a field of characteristic 2 is congruent either to a nonsingular diagonal matrix
or to the hyperbolic matrix `[[0, 1], [1, 0]]`. -/
theorem congruence2_char2 {F : Type} (K : FieldOps F) (B : Mat F 2 2)
    (hsym : IsSymmetric B) (hdet : Ne (det2 K B) K.zero) :
    (exists (d1 d2 : F) (P : Mat F 2 2),
      Ne d1 K.zero /\ Ne d2 K.zero /\
      forall u v : Fin 2 -> F,
        quadForm2 K B u v = quadForm2 K (diagB K d1 d2) (mulVec2 K P u) (mulVec2 K P v)) \/
    (exists P : Mat F 2 2,
      forall u v : Fin 2 -> F,
        quadForm2 K B u v = quadForm2 K (hypB K) (mulVec2 K P u) (mulVec2 K P v)) := by
  by_cases h00 : B 0 0 = K.zero
  . by_cases h11 : B 1 1 = K.zero
    . right
      let b := B 0 1; have h10 : B 1 0 = b := (hsym 0 1).symm
      let P : Mat F 2 2 := fun i j =>
        if i.val = 0 then (if j.val = 0 then b else K.zero) else (if j.val = 0 then K.zero else K.one)
      refine Exists.intro P (fun u v => ?_)
      rw [quadForm2_hypB]; dsimp only [mulVec2, P, quadForm2]
      simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
      rw [h00, h11, h10, K.zero_mul, K.zero_mul, K.zero_mul, K.zero_mul,
        K.zero_add, K.add_zero, K.zero_add, K.add_zero, K.zero_add, K.one_mul, K.one_mul]
      have t1 : K.mul (u 0) (K.mul b (v 1)) = K.mul (K.mul b (u 0)) (v 1) := by
        rw [<- K.mul_assoc, K.mul_comm (u 0) b]
      rw [t1]
    . exact Or.inl (congruence2_diag_of_b11_nz K B hsym hdet h11)
  . exact Or.inl (congruence2_diag_of_b00_nz K B hsym hdet h00)


/-! ## Section 4: Projective Lines in `F^2`, Unified Orthogonal Partitions, and Theorems 3-6 -/

/-- Projective line (one-dimensional subspace) in `F^2`: either `inf = span(1, 0)` or
`slope t = span(t, 1)`. -/
inductive ProjLine (F : Type) where
  | inf : ProjLine F
  | slope (t : F) : ProjLine F

/-- Decidable equality for `ProjLine F` derived from `K.decEq`. -/
def decEqProjLine {F : Type} (K : FieldOps F) : DecidableEq (ProjLine F)
  | .inf, .inf => isTrue rfl
  | .inf, .slope _ => isFalse (fun h => by cases h)
  | .slope _, .inf => isFalse (fun h => by cases h)
  | .slope a, .slope b =>
      match K.decEq a b with
      | isTrue hab => isTrue (by rw [hab])
      | isFalse hne => isFalse (fun h => hne (ProjLine.slope.inj h))

/-- Canonical nonzero spanning vector of a projective line in `F^2`. -/
def repVec {F : Type} (K : FieldOps F) : ProjLine F -> (Fin 2 -> F)
  | .inf => fun i => if i.val = 0 then K.one else K.zero
  | .slope t => fun i => if i.val = 0 then t else K.one

/-- Projective line spanned by a nonzero vector `v : Fin 2 -> F`. -/
def lineOfVec {F : Type} (K : FieldOps F) (v : Fin 2 -> F) : ProjLine F :=
  letI := K.decEq
  if v 1 = K.zero then ProjLine.inf else ProjLine.slope (K.div (v 0) (v 1))

/-- Every nonzero vector `v in F^2` is a nonzero scalar multiple of `repVec K (lineOfVec K v)`. -/
theorem vec_eq_scale_repVec {F : Type} (K : FieldOps F) (v : Fin 2 -> F)
    (hnz : Ne v (vecZero K 2)) :
    exists s : F, Ne s K.zero /\ v = vecScale K s (repVec K (lineOfVec K v)) := by
  letI := K.decEq
  dsimp only [lineOfVec]
  by_cases hv1 : v 1 = K.zero
  . simp only [hv1, ite_true]
    have hv0 : Ne (v 0) K.zero := by
      intro hz0; apply hnz; funext i
      cases i using Fin.cases with
      | zero => exact hz0
      | succ i' => cases i' using Fin.cases with | zero => exact hv1 | succ i'' => exact i''.elim0
    refine Exists.intro (v 0) (And.intro hv0 ?_)
    funext i
    cases i using Fin.cases with
    | zero => dsimp only [vecScale, repVec]; simp [K.mul_one]
    | succ i' => cases i' using Fin.cases with
      | zero => dsimp only [vecScale, repVec]; simp [hv1, K.mul_zero]
      | succ i'' => exact i''.elim0
  . simp only [hv1, ite_false]
    refine Exists.intro (v 1) (And.intro hv1 ?_)
    funext i
    cases i using Fin.cases with
    | zero =>
        dsimp only [vecScale, repVec]; simp only [Fin.val_zero, ite_true]
        exact (K.mul_div_cancel (v 0) hv1).symm
    | succ i' => cases i' using Fin.cases with
      | zero => dsimp only [vecScale, repVec]; simp [K.mul_one]
      | succ i'' => exact i''.elim0

/-- Complete duplicate-free enumeration of all `|F| + 1` projective lines in `F^2`. -/
def allProjLines {F : Type} (K : FinField F) : List (ProjLine F) :=
  ProjLine.inf :: K.elems.map ProjLine.slope

/-- `allProjLines K` is duplicate-free. -/
theorem allProjLines_nodup {F : Type} (K : FinField F) : (allProjLines K).Nodup := by
  dsimp only [allProjLines]; rw [List.nodup_cons]
  refine And.intro (fun hm => ?_) (nodup_map_of_inj (fun _ _ h => ProjLine.slope.inj h) K.elems_nodup)
  let (Exists.intro _ (And.intro _ heq)) := List.mem_map.mp hm
  cases heq

/-- `allProjLines K` has length `K.elems.length + 1`. -/
theorem allProjLines_length {F : Type} (K : FinField F) :
    (allProjLines K).length = K.elems.length + 1 := by
  simp [allProjLines]

/-- Every projective line appears in `allProjLines K`. -/
theorem mem_allProjLines {F : Type} (K : FinField F) (L : ProjLine F) :
    Membership.mem (allProjLines K) L := by
  cases L with
  | inf => exact List.mem_cons_self
  | slope t =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro t (And.intro (K.mem_elems t) rfl)))

/-- Orthogonal complement map `L -> L^perp` for the nonsingular diagonal form `diagB K d1 d2`. -/
def orthoDiag {F : Type} (K : FieldOps F) (d1 d2 : F) : ProjLine F -> ProjLine F
  | .inf => ProjLine.slope K.zero
  | .slope t =>
      letI := K.decEq
      if t = K.zero then ProjLine.inf
      else ProjLine.slope (K.neg (K.div d2 (K.mul d1 t)))

/-- `orthoDiag` is an involution whenever `d1 != 0` and `d2 != 0`. -/
theorem orthoDiag_invol {F : Type} (K : FieldOps F) {d1 d2 : F}
    (hd1 : Ne d1 K.zero) (hd2 : Ne d2 K.zero) (L : ProjLine F) :
    orthoDiag K d1 d2 (orthoDiag K d1 d2 L) = L := by
  letI := K.decEq
  cases L with
  | inf => simp [orthoDiag]
  | slope t =>
      dsimp only [orthoDiag]
      by_cases ht : t = K.zero
      . subst ht; simp
      . simp only [ht, ite_false]
        have hd1t : Ne (K.mul d1 t) K.zero := K.mul_ne_zero hd1 ht
        let s := K.neg (K.div d2 (K.mul d1 t))
        have hs_nz : Ne s K.zero := neg_ne_zero K (div_ne_zero K hd2 hd1t)
        change (if s = K.zero then ProjLine.inf
          else ProjLine.slope (K.neg (K.div d2 (K.mul d1 s)))) = ProjLine.slope t
        simp only [hs_nz, ite_false]
        congr 1
        have hmul : K.mul (K.neg (K.div d2 (K.mul d1 s))) (K.mul d1 s) = K.mul t (K.mul d1 s) := by
          rw [K.neg_mul, K.div_mul_cancel d2 (K.mul_ne_zero hd1 hs_nz)]
          dsimp only [s]
          rw [K.mul_neg, K.mul_neg, <- K.mul_assoc t d1, K.mul_comm t d1, K.mul_div_cancel d2 hd1t]
        have hd1s : Ne (K.mul d1 s) K.zero := K.mul_ne_zero hd1 hs_nz
        have hcan := congrArg (fun x => K.mul x (K.inv (K.mul d1 s))) hmul
        rw [K.mul_assoc (K.neg _) (K.mul d1 s), K.mul_assoc t (K.mul d1 s),
          K.mul_inv _ hd1s, K.mul_one, K.mul_one] at hcan
        exact hcan

/-- Two projective lines are orthogonal under `diagB K d1 d2` iff `L2 = orthoDiag K d1 d2 L1`. -/
theorem quadDiag_repVec_eq_zero_iff {F : Type} (K : FieldOps F) {d1 d2 : F}
    (hd1 : Ne d1 K.zero) (hd2 : Ne d2 K.zero) (L1 L2 : ProjLine F) :
    quadForm2 K (diagB K d1 d2) (repVec K L1) (repVec K L2) = K.zero <->
    L2 = orthoDiag K d1 d2 L1 := by
  letI := K.decEq
  rw [quadForm2_diagB]
  cases L1 with
  | inf =>
      cases L2 with
      | inf =>
          dsimp only [repVec, orthoDiag]
          simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
          rw [K.mul_one, K.mul_one, K.mul_zero, K.mul_zero, K.add_zero]
          exact Iff.intro (fun h => False.elim (hd1 h)) (fun h => by cases h)
      | slope t =>
          dsimp only [repVec, orthoDiag]
          simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
          rw [K.one_mul, K.zero_mul, K.mul_zero, K.add_zero, K.mul_eq_zero_iff]
          exact Iff.intro
            (fun h => h.elim (fun h1 => False.elim (hd1 h1)) (fun ht => by rw [ht]))
            (fun h => Or.inr (ProjLine.slope.inj h))
  | slope t1 =>
      dsimp only [orthoDiag]
      by_cases ht1 : t1 = K.zero
      . subst ht1; simp only [ite_true]
        cases L2 with
        | inf =>
            dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
            rw [K.zero_mul, K.mul_zero, K.mul_zero, K.mul_zero, K.zero_add]
            simp
        | slope t2 =>
            dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
            rw [K.zero_mul, K.mul_zero, K.zero_add, K.one_mul, K.mul_one]
            exact Iff.intro (fun h => False.elim (hd2 h)) (fun h => by cases h)
      . simp only [ht1, ite_false]
        cases L2 with
        | inf =>
            dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
            rw [K.mul_one, K.mul_zero, K.mul_zero, K.add_zero]
            exact Iff.intro (fun h => False.elim (K.mul_ne_zero hd1 ht1 h)) (fun h => by cases h)
        | slope t2 =>
            dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
            rw [K.one_mul, K.mul_one]
            have hd1t1 : Ne (K.mul d1 t1) K.zero := K.mul_ne_zero hd1 ht1
            constructor
            . intro h; congr 1
              have h1 : K.mul (K.mul d1 t1) t2 = K.neg d2 := by
                have h2 := congrArg (fun x => K.add x (K.neg d2)) h
                rw [K.add_assoc, K.add_neg, K.add_zero, K.zero_add, <- K.mul_assoc] at h2; exact h2
              have h3 := congrArg (K.mul (K.inv (K.mul d1 t1))) h1
              rw [<- K.mul_assoc, K.inv_mul hd1t1, K.one_mul, K.mul_neg, K.mul_comm] at h3; exact h3
            . intro h
              rw [ProjLine.slope.inj h, <- K.mul_assoc, K.mul_neg, K.mul_div_cancel d2 hd1t1, K.neg_add]

/-- Characterization of isotropic lines for `diagB K d1 d2`: `orthoDiag L = L` iff
`L = slope t` with `t^2 = -(d2 / d1)`. -/
theorem orthoDiag_fixed_iff {F : Type} (K : FieldOps F) {d1 d2 : F}
    (hd1 : Ne d1 K.zero) (hd2 : Ne d2 K.zero) (L : ProjLine F) :
    orthoDiag K d1 d2 L = L <-> exists t : F, L = ProjLine.slope t /\ K.mul t t = K.neg (K.div d2 d1) := by
  letI := K.decEq
  cases L with
  | inf =>
      dsimp only [orthoDiag]
      exact Iff.intro (fun h => by cases h) (fun (Exists.intro _ (And.intro h _)) => by cases h)
  | slope t =>
      dsimp only [orthoDiag]
      by_cases ht : t = K.zero
      . subst ht; simp only [ite_true]
        refine Iff.intro (fun h => by cases h) (fun (Exists.intro s (And.intro hs hsq)) => ?_)
        rw [<- ProjLine.slope.inj hs, K.zero_mul] at hsq
        exact False.elim (neg_ne_zero K (div_ne_zero K hd2 hd1) hsq.symm)
      . simp only [ht, ite_false]
        constructor
        . intro h
          have heq := ProjLine.slope.inj h
          refine Exists.intro t (And.intro rfl ?_)
          have hd1t : Ne (K.mul d1 t) K.zero := K.mul_ne_zero hd1 ht
          have h1 : K.mul (K.mul d1 t) t = K.neg d2 := by
            have hstep : K.mul (K.mul d1 t) t = K.mul (K.mul d1 t) (K.neg (K.div d2 (K.mul d1 t))) :=
              congrArg (K.mul (K.mul d1 t)) heq.symm
            rw [hstep, K.mul_neg, K.mul_div_cancel d2 hd1t]
          have h2 := congrArg (K.mul (K.inv d1)) h1
          rw [<- K.mul_assoc, <- K.mul_assoc, K.inv_mul hd1, K.one_mul, K.mul_neg, K.mul_comm (K.inv d1) d2] at h2
          exact h2
        . intro (Exists.intro s (And.intro hs hsq))
          rw [<- ProjLine.slope.inj hs] at hsq; congr 1
          have hd1t : Ne (K.mul d1 t) K.zero := K.mul_ne_zero hd1 ht
          have h1 : K.mul (K.mul d1 t) t = K.neg d2 := by
            rw [K.mul_assoc, hsq, K.mul_neg, K.mul_div_cancel d2 hd1]
          have h2 : K.mul (K.mul d1 t) (K.neg (K.div d2 (K.mul d1 t))) = K.neg d2 := by
            rw [K.mul_neg, K.mul_div_cancel d2 hd1t]
          have h3 := congrArg (K.mul (K.inv (K.mul d1 t))) (h2.trans h1.symm)
          rw [<- K.mul_assoc (K.inv (K.mul d1 t)) (K.mul d1 t),
            <- K.mul_assoc (K.inv (K.mul d1 t)) (K.mul d1 t),
            K.inv_mul hd1t, K.one_mul, K.one_mul] at h3
          exact h3

/-- In characteristic 2, two projective lines are orthogonal under `hypB K` iff they are equal. -/
theorem quadHyp_repVec_eq_zero_iff_of_char2 {F : Type} (K : FieldOps F) (hc : isChar2 K)
    (L1 L2 : ProjLine F) :
    quadForm2 K (hypB K) (repVec K L1) (repVec K L2) = K.zero <-> L1 = L2 := by
  rw [quadForm2_hypB, add_eq_zero_iff_eq_of_char2 K hc]
  cases L1 with
  | inf =>
      cases L2 with
      | inf =>
          dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
          rw [K.mul_zero, K.zero_mul]; simp
      | slope t =>
          dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
          rw [K.one_mul, K.zero_mul]
          exact Iff.intro (fun h => False.elim (K.zero_ne_one h.symm)) (fun h => by cases h)
  | slope t1 =>
      cases L2 with
      | inf =>
          dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
          rw [K.mul_zero, K.one_mul]
          exact Iff.intro (fun h => False.elim (K.zero_ne_one h)) (fun h => by cases h)
      | slope t2 =>
          dsimp only [repVec]; simp only [Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
          rw [K.mul_one, K.one_mul]
          exact Iff.intro (fun h => by rw [h]) (fun h => ProjLine.slope.inj h)

/-- Unified orthogonal partition of `P^1(F)` under a symmetric `2 x 2` form `B` into `t`
isotropic lines and `k` orthogonal non-isotropic pairs. -/
structure OrthoPartition {F : Type} (K : FieldOps F) (B : Mat F 2 2) (t k : Nat) where
  symmB : IsSymmetric B
  roleOfLine : ProjLine F -> DecompRole t k
  lineOfRole : DecompRole t k -> ProjLine F
  role_ne_dom : forall L, Ne (roleOfLine L) DecompRole.dom
  left_inv : forall L, lineOfRole (roleOfLine L) = L
  right_inv : forall r, Ne r DecompRole.dom -> roleOfLine (lineOfRole r) = r
  ortho_iff : forall L1 L2,
    quadForm2 K B (repVec K L1) (repVec K L2) = K.zero <->
    decompAdj (roleOfLine L1) (roleOfLine L2) = true

private theorem quadForm2_zero_left {F : Type} (K : FieldOps F) (B : Mat F 2 2) (v : Fin 2 -> F) :
    quadForm2 K B (vecZero K 2) v = K.zero := by
  dsimp only [quadForm2, vecZero]; rw [K.zero_mul, K.zero_mul, K.zero_add]

private theorem quadForm2_zero_right {F : Type} (K : FieldOps F) (B : Mat F 2 2) (u : Fin 2 -> F) :
    quadForm2 K B u (vecZero K 2) = K.zero := by
  dsimp only [quadForm2, vecZero]
  simp only [K.mul_zero, K.zero_add]

/-- Unified necessity bridge: any `OrthoPartition K B t k` converts a `gramMat2 K B U`
representation of `G` directly into `HasStructDecomp G.compl t k`. -/
theorem decomp_of_orthoPartition {F : Type} {K : FieldOps F} {B : Mat F 2 2} {t k : Nat}
    (op : OrthoPartition K B t k) {n : Nat} (G : FinGraph n) (U : Mat F 2 n)
    (hrep : Represents K (gramMat2 K B U) G) : HasStructDecomp G.compl t k := by
  letI := decEqVec K (m := 2)
  let lbl : Fin n -> DecompRole t k := fun v =>
    if colVec U v = vecZero K 2 then DecompRole.dom
    else op.roleOfLine (lineOfVec K (colVec U v))
  refine Exists.intro lbl (fun u v huv => ?_)
  have hGadj : G.compl.adj u v = true <-> quadForm2 K B (colVec U u) (colVec U v) = K.zero := by
    dsimp only [FinGraph.compl]; rw [beq_false_of_ne huv]
    have h0 := hrep.2 u v huv; dsimp only [gramMat2] at h0
    cases hadj : G.adj u v <;> simp [hadj] at h0 |- <;> exact h0
  have hcheck : decompAdj (lbl u) (lbl v) = true <-> quadForm2 K B (colVec U u) (colVec U v) = K.zero := by
    dsimp only [lbl]
    by_cases hu0 : colVec U u = vecZero K 2
    . simp only [hu0, ite_true, decompAdj, quadForm2_zero_left]
    . by_cases hv0 : colVec U v = vecZero K 2
      . simp only [hu0, hv0, ite_true, ite_false, quadForm2_zero_right]
        have hd : decompAdj (op.roleOfLine (lineOfVec K (colVec U u))) DecompRole.dom = true := by
          cases op.roleOfLine (lineOfVec K (colVec U u)) <;> rfl
        simp [hd]
      . simp only [hu0, hv0, ite_false]
        let (Exists.intro su (And.intro hsu hvecu)) := vec_eq_scale_repVec K (colVec U u) hu0
        let (Exists.intro sv (And.intro hsv hvecv)) := vec_eq_scale_repVec K (colVec U v) hv0
        have hq_eq : quadForm2 K B (colVec U u) (colVec U v) =
            K.mul (K.mul su sv)
              (quadForm2 K B (repVec K (lineOfVec K (colVec U u))) (repVec K (lineOfVec K (colVec U v)))) := by
          have h1 : quadForm2 K B (colVec U u) (colVec U v) =
              quadForm2 K B (vecScale K su (repVec K (lineOfVec K (colVec U u))))
                (vecScale K sv (repVec K (lineOfVec K (colVec U v)))) :=
            congr (congrArg (quadForm2 K B) hvecu) hvecv
          exact h1.trans (quadForm2_scale_both K B su sv _ _)
        rw [hq_eq, K.mul_eq_zero_iff, op.ortho_iff]
        exact Iff.intro (fun h => Or.inr h) (fun h => h.elim (fun hs => False.elim (K.mul_ne_zero hsu hsv hs)) id)
  cases h1 : G.compl.adj u v <;> cases h2 : decompAdj (lbl u) (lbl v)
  . rfl
  . exact False.elim (by have h := hGadj.mpr (hcheck.mp h2); rw [h1] at h; cases h)
  . exact False.elim (by have h := hcheck.mpr (hGadj.mp h1); rw [h2] at h; cases h)
  . rfl

/-- Unified sufficiency bridge: any `OrthoPartition K B t k` converts `HasStructDecomp G.compl t k`
directly into a rank-`<= 2` symmetric matrix witness `MinRankLe K G 2`. -/
theorem minRankLe_of_orthoPartition {F : Type} {K : FieldOps F} {B : Mat F 2 2} {t k : Nat}
    (op : OrthoPartition K B t k) {n : Nat} (G : FinGraph n) (h : HasStructDecomp G.compl t k) :
    MinRankLe K G 2 := by
  let (Exists.intro lbl hlbl) := h
  let vecOf : DecompRole t k -> (Fin 2 -> F) := fun r =>
    if r = DecompRole.dom then vecZero K 2 else repVec K (op.lineOfRole r)
  let U : Mat F 2 n := fun r j => vecOf (lbl j) r
  let M := gramMat2 K B U
  refine Exists.intro M (And.intro (gramMat2_rank_le_two K B U)
    (And.intro (gramMat2_isSymmetric K op.symmB U) (fun u v huv => ?_)))
  have hcompl := hlbl u v huv
  dsimp only [FinGraph.compl] at hcompl; rw [beq_false_of_ne huv] at hcompl
  have hG_iff : G.adj u v = false <-> decompAdj (lbl u) (lbl v) = true := by
    cases hadj : G.adj u v <;> cases hda : decompAdj (lbl u) (lbl v) <;>
      simp [hadj, hda] at hcompl |-
  rw [hG_iff]
  have hcu : colVec U u = vecOf (lbl u) := rfl
  have hcv : colVec U v = vecOf (lbl v) := rfl
  dsimp only [M, gramMat2]
  rw [hcu, hcv]
  dsimp only [vecOf]
  by_cases hu : lbl u = DecompRole.dom
  . simp [hu, quadForm2_zero_left, decompAdj]
  . by_cases hv : lbl v = DecompRole.dom
    . have hd : decompAdj (lbl u) DecompRole.dom = true := by cases lbl u <;> rfl
      simp [hu, hv, quadForm2_zero_right, hd]
    . simp only [hu, hv, ite_false]
      rw [op.ortho_iff, op.right_inv (lbl u) hu, op.right_inv (lbl v) hv]

private theorem ite_of_true {alpha : Type} {c : Prop} [d : Decidable c] {a b : alpha} (h : c) :
    (if c then a else b) = a := by cases d with | isTrue _ => rfl | isFalse hn => exact False.elim (hn h)

private theorem ite_of_false {alpha : Type} {c : Prop} [d : Decidable c] {a b : alpha} (h : Not c) :
    (if c then a else b) = b := by cases d with | isTrue ht => exact False.elim (h ht) | isFalse _ => rfl

private theorem exists_orthoPartition_from_lists {F : Type} (K : FinField F) (B : Mat F 2 2)
    (hsym : IsSymmetric B) (f : ProjLine F -> ProjLine F)
    (hf_invol : forall L, f (f L) = L)
    (hquad : forall L1 L2,
      quadForm2 K.toFieldOps B (repVec K.toFieldOps L1) (repVec K.toFieldOps L2) = K.zero <->
      L2 = f L1)
    (isoL : List (ProjLine F)) (ps : List (Prod (ProjLine F) (ProjLine F)))
    (hnd : (isoL ++ flatPairs ps).Nodup)
    (hcov : forall L : ProjLine F, Membership.mem (isoL ++ flatPairs ps) L)
    (hiso : forall L, Membership.mem isoL L -> f L = L)
    (hps : forall p, Membership.mem ps p -> p.2 = f p.1) :
    Nonempty (OrthoPartition K.toFieldOps B isoL.length ps.length) := by
  letI := decEqProjLine K.toFieldOps
  have hnd_parts := List.nodup_append.mp hnd
  have hiso_nd : isoL.Nodup := hnd_parts.1
  have hfp_nd : (flatPairs ps).Nodup := hnd_parts.2.1
  have hdisj_ip : forall a, Membership.mem isoL a ->
      forall b, Membership.mem (flatPairs ps) b -> Ne a b := hnd_parts.2.2
  have hdisj := flatPairs_nodup_getElem_disj ps hfp_nd
  have hmem_ps : forall L, Not (Membership.mem isoL L) ->
      exists j : Fin ps.length, L = (ps[j.val]).1 \/ L = (ps[j.val]).2 := by
    intro L hni
    have hm : Membership.mem (flatPairs ps) L := (List.mem_append.mp (hcov L)).resolve_left hni
    let (Exists.intro p (And.intro hp hLp)) := (mem_flatPairs_iff ps L).mp hm
    let j := listFindIdxPos p ps hp
    have hget : ps[j.val] = p := listFindIdxPos_get p ps hp
    exact Exists.intro j (by rw [hget]; exact hLp)
  let pairIdx : (L : ProjLine F) -> Not (Membership.mem isoL L) -> Fin ps.length :=
    fun L h => Classical.choose (hmem_ps L h)
  let roleOf : ProjLine F -> DecompRole isoL.length ps.length := fun L =>
    if h : Membership.mem isoL L then DecompRole.clique (listFindIdxPos L isoL h)
    else if L = (ps[(pairIdx L h).val]).1 then DecompRole.bipL (pairIdx L h)
    else DecompRole.bipR (pairIdx L h)
  let lineOf : DecompRole isoL.length ps.length -> ProjLine F
    | .dom => ProjLine.inf
    | .clique i => isoL[i.val]
    | .bipL j => (ps[j.val]).1
    | .bipR j => (ps[j.val]).2
  have hleft : forall L, lineOf (roleOf L) = L := by
    intro L; dsimp only [roleOf]
    by_cases h : Membership.mem isoL L
    . simp only [h, dite_true, lineOf]; exact listFindIdxPos_get L isoL h
    . simp only [h, dite_false]
      have hj : L = (ps[(pairIdx L h).val]).1 \/ L = (ps[(pairIdx L h).val]).2 :=
        Classical.choose_spec (hmem_ps L h)
      by_cases h1 : L = (ps[(pairIdx L h).val]).1
      . rw [ite_of_true h1]; exact h1.symm
      . have h2 := hj.resolve_left h1
        rw [ite_of_false h1]; exact h2.symm
  have hright : forall r, Ne r DecompRole.dom -> roleOf (lineOf r) = r := by
    intro r hr
    cases r with
    | dom => exact False.elim (hr rfl)
    | clique i =>
        dsimp only [lineOf, roleOf]
        have hm : Membership.mem isoL isoL[i.val] := List.getElem_mem i.isLt
        simp only [hm, dite_true]
        exact congrArg DecompRole.clique (listFindIdxPos_of_nodup isoL hiso_nd i)
    | bipL j =>
        dsimp only [lineOf, roleOf]
        have hm_fp : Membership.mem (flatPairs ps) (ps[j.val]).1 :=
          (mem_flatPairs_iff ps _).mpr (Exists.intro ps[j.val] (And.intro (List.getElem_mem j.isLt) (Or.inl rfl)))
        have hni : Not (Membership.mem isoL (ps[j.val]).1) := fun h => hdisj_ip _ h _ hm_fp rfl
        simp only [hni, dite_false]
        have hj' : (ps[j.val]).1 = (ps[(pairIdx (ps[j.val]).1 hni).val]).1 \/
            (ps[j.val]).1 = (ps[(pairIdx (ps[j.val]).1 hni).val]).2 :=
          Classical.choose_spec (hmem_ps (ps[j.val]).1 hni)
        have h1 : (ps[j.val]).1 = (ps[(pairIdx (ps[j.val]).1 hni).val]).1 :=
          hj'.resolve_right (fun h2 => hdisj.2.1 j _ h2)
        have heq : pairIdx (ps[j.val]).1 hni = j := (hdisj.1 j _ h1).symm
        rw [ite_of_true h1, heq]
    | bipR j =>
        dsimp only [lineOf, roleOf]
        have hm_fp : Membership.mem (flatPairs ps) (ps[j.val]).2 :=
          (mem_flatPairs_iff ps _).mpr (Exists.intro ps[j.val] (And.intro (List.getElem_mem j.isLt) (Or.inr rfl)))
        have hni : Not (Membership.mem isoL (ps[j.val]).2) := fun h => hdisj_ip _ h _ hm_fp rfl
        simp only [hni, dite_false]
        have hj' : (ps[j.val]).2 = (ps[(pairIdx (ps[j.val]).2 hni).val]).1 \/
            (ps[j.val]).2 = (ps[(pairIdx (ps[j.val]).2 hni).val]).2 :=
          Classical.choose_spec (hmem_ps (ps[j.val]).2 hni)
        have hne1 : Ne (ps[j.val]).2 (ps[(pairIdx (ps[j.val]).2 hni).val]).1 :=
          fun h => hdisj.2.1 _ j h.symm
        have h2 : (ps[j.val]).2 = (ps[(pairIdx (ps[j.val]).2 hni).val]).2 := hj'.resolve_left hne1
        have heq : pairIdx (ps[j.val]).2 hni = j := (hdisj.2.2 j _ h2).symm
        rw [ite_of_false hne1, heq]
  have hne_dom : forall L, Ne (roleOf L) DecompRole.dom := by
    intro L; dsimp only [roleOf]
    by_cases h : Membership.mem isoL L
    . simp [h]
    . simp only [h, dite_false]
      by_cases h1 : L = (ps[(pairIdx L h).val]).1
      . rw [ite_of_true h1]; intro hc; cases hc
      . rw [ite_of_false h1]; intro hc; cases hc
  refine Nonempty.intro {
    symmB := hsym, roleOfLine := roleOf, lineOfRole := lineOf,
    role_ne_dom := hne_dom, left_inv := hleft, right_inv := hright,
    ortho_iff := fun L1 L2 => ?_
  }
  rw [hquad L1 L2]
  have h1 := hleft L1; have h2 := hleft L2
  have hr1 : Ne (roleOf L1) DecompRole.dom := hne_dom L1
  have hr2 : Ne (roleOf L2) DecompRole.dom := hne_dom L2
  cases hru : roleOf L1 <;> cases hrv : roleOf L2
  all_goals try exact False.elim (hr1 hru)
  all_goals try exact False.elim (hr2 hrv)
  all_goals rw [hru] at h1; rw [hrv] at h2; rw [<- h1, <- h2]
  . rename_i i1 i2
    dsimp only [lineOf, decompAdj]
    rw [hiso _ (List.getElem_mem i1.isLt), beq_iff_eq]
    exact Iff.intro (fun h => (Fin.ext (nodup_getElem_inj hiso_nd i2.isLt i1.isLt h)).symm)
      (fun h => by rw [h])
  . rename_i i1 j2
    dsimp only [lineOf, decompAdj]
    rw [hiso _ (List.getElem_mem i1.isLt)]
    have hm_fp : Membership.mem (flatPairs ps) (ps[j2.val]).1 :=
      (mem_flatPairs_iff ps _).mpr (Exists.intro ps[j2.val] (And.intro (List.getElem_mem j2.isLt) (Or.inl rfl)))
    exact Iff.intro (fun h => False.elim (hdisj_ip _ (List.getElem_mem i1.isLt) _ hm_fp h.symm)) (fun h => by cases h)
  . rename_i i1 j2
    dsimp only [lineOf, decompAdj]
    rw [hiso _ (List.getElem_mem i1.isLt)]
    have hm_fp : Membership.mem (flatPairs ps) (ps[j2.val]).2 :=
      (mem_flatPairs_iff ps _).mpr (Exists.intro ps[j2.val] (And.intro (List.getElem_mem j2.isLt) (Or.inr rfl)))
    exact Iff.intro (fun h => False.elim (hdisj_ip _ (List.getElem_mem i1.isLt) _ hm_fp h.symm)) (fun h => by cases h)
  . rename_i j1 i2
    dsimp only [lineOf, decompAdj]
    rw [<- hps _ (List.getElem_mem j1.isLt)]
    have hm_fp : Membership.mem (flatPairs ps) (ps[j1.val]).2 :=
      (mem_flatPairs_iff ps _).mpr (Exists.intro ps[j1.val] (And.intro (List.getElem_mem j1.isLt) (Or.inr rfl)))
    exact Iff.intro (fun h => False.elim (hdisj_ip _ (List.getElem_mem i2.isLt) _ hm_fp h)) (fun h => by cases h)
  . rename_i j1 j2
    dsimp only [lineOf, decompAdj]
    rw [<- hps _ (List.getElem_mem j1.isLt)]
    exact Iff.intro (fun h => False.elim (hdisj.2.1 j2 j1 h)) (fun h => by cases h)
  . rename_i j1 j2
    dsimp only [lineOf, decompAdj]
    rw [<- hps _ (List.getElem_mem j1.isLt), beq_iff_eq]
    exact Iff.intro (fun h => (hdisj.2.2 j2 j1 h).symm) (fun h => by rw [h])
  . rename_i j1 i2
    dsimp only [lineOf, decompAdj]
    rw [hps _ (List.getElem_mem j1.isLt), hf_invol]
    have hm_fp : Membership.mem (flatPairs ps) (ps[j1.val]).1 :=
      (mem_flatPairs_iff ps _).mpr (Exists.intro ps[j1.val] (And.intro (List.getElem_mem j1.isLt) (Or.inl rfl)))
    exact Iff.intro (fun h => False.elim (hdisj_ip _ (List.getElem_mem i2.isLt) _ hm_fp h)) (fun h => by cases h)
  . rename_i j1 j2
    dsimp only [lineOf, decompAdj]
    rw [hps _ (List.getElem_mem j1.isLt), hf_invol, beq_iff_eq]
    exact Iff.intro (fun h => (hdisj.1 j2 j1 h).symm) (fun h => by rw [h])
  . rename_i j1 j2
    dsimp only [lineOf, decompAdj]
    rw [hps _ (List.getElem_mem j1.isLt), hf_invol]
    exact Iff.intro (fun h => False.elim (hdisj.2.1 j1 j2 h.symm)) (fun h => by cases h)

private def orthoPartition_cast {F : Type} {K : FieldOps F} {B : Mat F 2 2} {t1 t2 k1 k2 : Nat}
    (ht : t1 = t2) (hk : k1 = k2) (op : OrthoPartition K B t1 k1) : OrthoPartition K B t2 k2 := by
  subst ht; subst hk; exact op

private theorem orthoPartition_diag_no_iso {F : Type} (K : FinField F)
    {d1 d2 : F} (hd1 : Ne d1 K.zero) (hd2 : Ne d2 K.zero)
    (hno : forall t : F, Ne (K.mul t t) (K.neg (K.div d2 d1))) :
    Nonempty (OrthoPartition K.toFieldOps (diagB K.toFieldOps d1 d2) 0 ((K.elems.length + 1) / 2)) := by
  letI := decEqProjLine K.toFieldOps
  let f := orthoDiag K.toFieldOps d1 d2
  have hf : forall L, Membership.mem (allProjLines K) L ->
      Membership.mem (allProjLines K) (f L) /\ f (f L) = L /\ Ne (f L) L := fun L _ =>
    And.intro (mem_allProjLines K _) (And.intro (orthoDiag_invol K.toFieldOps hd1 hd2 L) (fun heq => by
      let (Exists.intro t (And.intro _ hsq)) := (orthoDiag_fixed_iff K.toFieldOps hd1 hd2 L).mp heq
      exact hno t hsq))
  let (Exists.intro ps (And.intro hps_nd (And.intro hps_len (And.intro hps_f hps_mem)))) :=
    exists_involution_pairs (allProjLines K).length (allProjLines K) (Nat.le_refl _) (allProjLines_nodup K) f hf
  have hplen : ps.length = (K.elems.length + 1) / 2 := by rw [allProjLines_length] at hps_len; omega
  let (Nonempty.intro op) := exists_orthoPartition_from_lists K (diagB K.toFieldOps d1 d2)
    (diagB_isSymmetric K.toFieldOps d1 d2) f (orthoDiag_invol K.toFieldOps hd1 hd2)
    (quadDiag_repVec_eq_zero_iff K.toFieldOps hd1 hd2) [] ps
    (by simpa using hps_nd) (fun L => by simpa using (hps_mem L).mpr (mem_allProjLines K L))
    (fun _ h => False.elim (List.not_mem_nil h)) (fun p hp => (hps_f p hp).1)
  exact Nonempty.intro (orthoPartition_cast rfl hplen op)

private theorem orthoPartition_diag_two_iso {F : Type} (K : FinField F)
    (hc : Not (isChar2 K.toFieldOps)) {d1 d2 beta : F} (hd1 : Ne d1 K.zero) (hd2 : Ne d2 K.zero)
    (hbeta : K.mul beta beta = K.neg (K.div d2 d1)) :
    Nonempty (OrthoPartition K.toFieldOps (diagB K.toFieldOps d1 d2) 2 ((K.elems.length - 1) / 2)) := by
  letI := decEqProjLine K.toFieldOps
  let f := orthoDiag K.toFieldOps d1 d2
  let L1 : ProjLine F := ProjLine.slope beta
  let L2 : ProjLine F := ProjLine.slope (K.neg beta)
  have hbeta_nz : Ne beta K.zero := fun hz => by
    rw [hz, K.zero_mul] at hbeta
    exact neg_ne_zero K.toFieldOps (div_ne_zero K.toFieldOps hd2 hd1) hbeta.symm
  have hL12 : Ne L1 L2 := fun h =>
    hbeta_nz ((neg_eq_self_iff_zero_of_not_char2 K.toFieldOps hc beta).mp (ProjLine.slope.inj h).symm)
  have hfL1 : f L1 = L1 := (orthoDiag_fixed_iff K.toFieldOps hd1 hd2 L1).mpr
    (Exists.intro beta (And.intro rfl hbeta))
  have hfL2 : f L2 = L2 := (orthoDiag_fixed_iff K.toFieldOps hd1 hd2 L2).mpr
    (Exists.intro (K.neg beta) (And.intro rfl (by rw [K.neg_mul, K.mul_neg, K.neg_neg]; exact hbeta)))
  let rem := ((allProjLines K).erase L1).erase L2
  have hL2_er : Membership.mem ((allProjLines K).erase L1) L2 :=
    (List.mem_erase_of_ne hL12.symm).mpr (mem_allProjLines K L2)
  have hrem_len : rem.length = K.elems.length - 1 := by
    have h1 := List.length_erase_of_mem (mem_allProjLines K L1)
    have h2 := List.length_erase_of_mem hL2_er
    have h3 := allProjLines_length K
    have h4 := finField_elems_ge_three_of_not_char2 K hc
    dsimp only [rem]; omega
  have hrem_mem_iff : forall L, Membership.mem rem L <-> Ne L L1 /\ Ne L L2 := fun L => by
    dsimp only [rem]
    constructor
    . intro h
      have hne2 : Ne L L2 := by
        intro heq; rw [heq] at h; exact not_mem_erase_self (nodup_erase (allProjLines_nodup K)) h
      have h' := (List.mem_erase_of_ne hne2).mp h
      have hne1 : Ne L L1 := by
        intro heq; rw [heq] at h'; exact not_mem_erase_self (allProjLines_nodup K) h'
      exact And.intro hne1 hne2
    . intro (And.intro hne1 hne2)
      exact (List.mem_erase_of_ne hne2).mpr ((List.mem_erase_of_ne hne1).mpr (mem_allProjLines K L))
  have hf : forall L, Membership.mem rem L -> Membership.mem rem (f L) /\ f (f L) = L /\ Ne (f L) L := by
    intro L hL
    have (And.intro hne1 hne2) := (hrem_mem_iff L).mp hL
    have hinv : f (f L) = L := orthoDiag_invol K.toFieldOps hd1 hd2 L
    refine And.intro ((hrem_mem_iff (f L)).mpr (And.intro (fun h => hne1 (by rw [<- hinv, h, hfL1]))
      (fun h => hne2 (by rw [<- hinv, h, hfL2])))) (And.intro hinv (fun hfix => ?_))
    let (Exists.intro t (And.intro ht hsq)) := (orthoDiag_fixed_iff K.toFieldOps hd1 hd2 L).mp hfix
    rw [<- hbeta] at hsq
    rcases (sq_eq_sq_iff K.toFieldOps t beta).mp hsq with rfl | rfl
    . exact hne1 ht
    . exact hne2 ht
  let (Exists.intro ps (And.intro hps_nd (And.intro hps_len (And.intro hps_f hps_mem)))) :=
    exists_involution_pairs rem.length rem (Nat.le_refl _) (nodup_erase (nodup_erase (allProjLines_nodup K))) f hf
  have hplen : ps.length = (K.elems.length - 1) / 2 := by rw [hrem_len] at hps_len; omega
  have hnd : ([L1, L2] ++ flatPairs ps).Nodup := by
    refine List.nodup_append.mpr (And.intro (List.nodup_cons.mpr (And.intro
      (fun h => hL12 (List.mem_singleton.mp h)) (nodup_singleton L2))) (And.intro hps_nd ?_))
    intro a ha b hb hab; subst hab
    have hne := (hrem_mem_iff a).mp ((hps_mem a).mp hb)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    . exact hne.1 rfl
    . exact hne.2 rfl
  let (Nonempty.intro op) := exists_orthoPartition_from_lists K (diagB K.toFieldOps d1 d2)
    (diagB_isSymmetric K.toFieldOps d1 d2) f (orthoDiag_invol K.toFieldOps hd1 hd2)
    (quadDiag_repVec_eq_zero_iff K.toFieldOps hd1 hd2) [L1, L2] ps hnd
    (fun L => by
      by_cases h1 : L = L1
      . exact List.mem_append_left _ (by rw [h1]; exact List.mem_cons_self)
      . by_cases h2 : L = L2
        . exact List.mem_append_left _ (by rw [h2]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        . exact List.mem_append_right _ ((hps_mem L).mpr ((hrem_mem_iff L).mpr (And.intro h1 h2))))
    (fun L hL => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      . exact hfL1
      . exact hfL2)
    (fun p hp => (hps_f p hp).1)
  exact Nonempty.intro (orthoPartition_cast rfl hplen op)

private theorem orthoPartition_diag_char2 {F : Type} (K : FinField F)
    (hc : isChar2 K.toFieldOps) {d1 d2 : F} (hd1 : Ne d1 K.zero) (hd2 : Ne d2 K.zero) :
    Nonempty (OrthoPartition K.toFieldOps (diagB K.toFieldOps d1 d2) 1 (K.elems.length / 2)) := by
  letI := decEqProjLine K.toFieldOps
  let (Exists.intro beta hbeta0) := exists_sq_of_char2 K hc (K.div d2 d1)
  have hbeta : K.mul beta beta = K.neg (K.div d2 d1) := by
    rw [neg_eq_self_of_char2 K.toFieldOps hc]; exact hbeta0
  let f := orthoDiag K.toFieldOps d1 d2
  let L1 : ProjLine F := ProjLine.slope beta
  have hfL1 : f L1 = L1 := (orthoDiag_fixed_iff K.toFieldOps hd1 hd2 L1).mpr
    (Exists.intro beta (And.intro rfl hbeta))
  let rem := (allProjLines K).erase L1
  have hrem_len : rem.length = K.elems.length := by
    have h1 := List.length_erase_of_mem (mem_allProjLines K L1)
    have h2 := allProjLines_length K
    dsimp only [rem]; omega
  have hrem_mem_iff : forall L, Membership.mem rem L <-> Ne L L1 := fun L => by
    dsimp only [rem]
    exact Iff.intro (fun h heq => by rw [heq] at h; exact not_mem_erase_self (allProjLines_nodup K) h)
      (fun hne => (List.mem_erase_of_ne hne).mpr (mem_allProjLines K L))
  have hf : forall L, Membership.mem rem L -> Membership.mem rem (f L) /\ f (f L) = L /\ Ne (f L) L := by
    intro L hL
    have hne1 := (hrem_mem_iff L).mp hL
    have hinv : f (f L) = L := orthoDiag_invol K.toFieldOps hd1 hd2 L
    refine And.intro ((hrem_mem_iff (f L)).mpr (fun h => hne1 (by rw [<- hinv, h, hfL1])))
      (And.intro hinv (fun hfix => ?_))
    let (Exists.intro t (And.intro ht hsq)) := (orthoDiag_fixed_iff K.toFieldOps hd1 hd2 L).mp hfix
    rw [<- hbeta] at hsq
    have htb := sq_inj_of_char2 K.toFieldOps hc hsq
    rw [htb] at ht
    exact hne1 ht
  let (Exists.intro ps (And.intro hps_nd (And.intro hps_len (And.intro hps_f hps_mem)))) :=
    exists_involution_pairs rem.length rem (Nat.le_refl _) (nodup_erase (allProjLines_nodup K)) f hf
  have hplen : ps.length = K.elems.length / 2 := by rw [hrem_len] at hps_len; omega
  have hnd : ([L1] ++ flatPairs ps).Nodup := by
    refine List.nodup_append.mpr (And.intro (nodup_singleton L1) (And.intro hps_nd ?_))
    intro a ha b hb hab; subst hab
    rw [List.mem_singleton.mp ha] at hb
    exact (hrem_mem_iff L1).mp ((hps_mem L1).mp hb) rfl
  let (Nonempty.intro op) := exists_orthoPartition_from_lists K (diagB K.toFieldOps d1 d2)
    (diagB_isSymmetric K.toFieldOps d1 d2) f (orthoDiag_invol K.toFieldOps hd1 hd2)
    (quadDiag_repVec_eq_zero_iff K.toFieldOps hd1 hd2) [L1] ps hnd
    (fun L => by
      by_cases h1 : L = L1
      . exact List.mem_append_left _ (by rw [h1]; exact List.mem_cons_self)
      . exact List.mem_append_right _ ((hps_mem L).mpr ((hrem_mem_iff L).mpr h1)))
    (fun L hL => by rw [List.mem_singleton.mp hL]; exact hfL1)
    (fun p hp => (hps_f p hp).1)
  exact Nonempty.intro (orthoPartition_cast rfl hplen op)

private theorem orthoPartition_hyp_char2 {F : Type} (K : FinField F)
    (hc : isChar2 K.toFieldOps) :
    Nonempty (OrthoPartition K.toFieldOps (hypB K.toFieldOps) (K.elems.length + 1) 0) := by
  let (Nonempty.intro op) := exists_orthoPartition_from_lists K (hypB K.toFieldOps)
    (hypB_isSymmetric K.toFieldOps) id (fun _ => rfl)
    (fun L1 L2 => (quadHyp_repVec_eq_zero_iff_of_char2 K.toFieldOps hc L1 L2).trans
      (Iff.intro Eq.symm Eq.symm))
    (allProjLines K) [] (by simpa [flatPairs] using allProjLines_nodup K)
    (fun L => List.mem_append_left _ (mem_allProjLines K L))
    (fun _ _ => rfl) (fun _ h => False.elim (List.not_mem_nil h))
  exact Nonempty.intro (orthoPartition_cast (allProjLines_length K) rfl op)

/-- **Theorem 3 (Odd Characteristic Necessity):** If `K` is a finite field of odd characteristic
and `mr(K, G) <= 2`, then `G^c` has form `(2.1)` (`<= (q+1)/2` complete bipartite parts + join)
or form `(2.2)` (`<= 2` cliques + `<= (q-1)/2` complete bipartite parts + join). -/
theorem theorem3_odd_minRankLe_two_imp_struct {F : Type} (K : FinField F)
    (hc : Not (isChar2 K.toFieldOps)) {n : Nat} (G : FinGraph n)
    (hmr : MinRankLe K.toFieldOps G 2) :
    HasStructDecomp G.compl 0 ((K.elems.length + 1) / 2) \/
    HasStructDecomp G.compl 2 ((K.elems.length - 1) / 2) := by
  let (Exists.intro M (And.intro hrk hrep)) := hmr
  by_cases hrk1 : matRank K.toFieldOps M <= 1
  . have h1 : IsCliquePlusIsolates G :=
      (obs1_minRankLe_one K.toFieldOps G).mp (Exists.intro M (And.intro hrk1 hrep))
    have hq3 := finField_elems_ge_three_of_not_char2 K hc
    exact Or.inr (obs1_compl_hasStructDecomp (by omega) h1)
  . have hrk2 : matRank K.toFieldOps M = 2 := by omega
    let (Exists.intro B (Exists.intro U (And.intro hBsym (And.intro hBdet hM)))) :=
      lemma2_rank_two_factor K.toFieldOps M hrep.1 hrk2
    let (Exists.intro d1 (Exists.intro d2 (Exists.intro P (And.intro hd1 (And.intro hd2 hP))))) :=
      congruence2_odd K.toFieldOps hc B hBsym hBdet
    let U' : Mat F 2 n := fun r j => mulVec2 K.toFieldOps P (colVec U j) r
    have hrep' : Represents K.toFieldOps (gramMat2 K.toFieldOps (diagB K.toFieldOps d1 d2) U') G := by
      have hM' : M = gramMat2 K.toFieldOps (diagB K.toFieldOps d1 d2) U' := by
        funext i j; rw [congrFun (congrFun hM i) j]; exact hP (colVec U i) (colVec U j)
      rw [<- hM']; exact hrep
    by_cases hsq : exists beta : F, K.mul beta beta = K.neg (K.div d2 d1)
    . let (Exists.intro beta hbeta) := hsq
      let (Nonempty.intro op) := orthoPartition_diag_two_iso K hc hd1 hd2 hbeta
      exact Or.inr (decomp_of_orthoPartition op G U' hrep')
    . let (Nonempty.intro op) := orthoPartition_diag_no_iso K hd1 hd2 (fun t ht => hsq (Exists.intro t ht))
      exact Or.inl (decomp_of_orthoPartition op G U' hrep')

/-- **Theorem 4 (Odd Characteristic Sufficiency):** If `K` is a finite field of odd characteristic
and `G^c` has form `(2.1)` or `(2.2)`, then `mr(K, G) <= 2`. -/
theorem theorem4_odd_struct_imp_minRankLe_two {F : Type} (K : FinField F)
    (hc : Not (isChar2 K.toFieldOps)) {n : Nat} (G : FinGraph n)
    (h : HasStructDecomp G.compl 0 ((K.elems.length + 1) / 2) \/
         HasStructDecomp G.compl 2 ((K.elems.length - 1) / 2)) :
    MinRankLe K.toFieldOps G 2 := by
  have h1_nz : Ne K.one K.zero := K.zero_ne_one.symm
  have hinv1 : K.inv K.one = K.one := by
    have h1 := K.one_mul (K.inv K.one); rw [K.mul_inv K.one h1_nz] at h1; exact h1.symm
  rcases h with h21 | h22
  . let (Exists.intro y (And.intro hy_nz hy_nsq)) := exists_nonsquare_of_not_char2 K hc
    let d := K.neg y
    have hd_nz : Ne d K.zero := neg_ne_zero K.toFieldOps hy_nz
    have hno : forall t : F, Ne (K.mul t t) (K.neg (K.div d K.one)) := by
      intro t ht; dsimp only [FieldOps.div, d] at ht
      rw [hinv1, K.mul_one, K.neg_neg] at ht; exact hy_nsq t ht
    let (Nonempty.intro op) := orthoPartition_diag_no_iso K h1_nz hd_nz hno
    exact minRankLe_of_orthoPartition op G h21
  . have hd_nz : Ne (K.neg K.one) K.zero := neg_ne_zero K.toFieldOps h1_nz
    have hbeta : K.mul K.one K.one = K.neg (K.div (K.neg K.one) K.one) := by
      dsimp only [FieldOps.div]; rw [hinv1, K.mul_one, K.mul_one, K.neg_neg]
    let (Nonempty.intro op) := orthoPartition_diag_two_iso K hc h1_nz hd_nz hbeta
    exact minRankLe_of_orthoPartition op G h22

/-- Combined odd-characteristic structural characterization (Theorems 3 & 4). -/
theorem theorem3_4_odd_iff {F : Type} (K : FinField F) (hc : Not (isChar2 K.toFieldOps))
    {n : Nat} (G : FinGraph n) :
    MinRankLe K.toFieldOps G 2 <->
    (HasStructDecomp G.compl 0 ((K.elems.length + 1) / 2) \/
     HasStructDecomp G.compl 2 ((K.elems.length - 1) / 2)) :=
  Iff.intro (theorem3_odd_minRankLe_two_imp_struct K hc G)
    (theorem4_odd_struct_imp_minRankLe_two K hc G)

/-- **Theorem 5 (Characteristic-2 Necessity):** If `K` is a finite field of characteristic 2
and `mr(K, G) <= 2`, then `G^c` has form `(2.3)` (`<= q + 1` cliques + join) or form `(2.4)`
(`<= 1` clique + `<= q / 2` complete bipartite parts + join). -/
theorem theorem5_char2_minRankLe_two_imp_struct {F : Type} (K : FinField F)
    (hc : isChar2 K.toFieldOps) {n : Nat} (G : FinGraph n)
    (hmr : MinRankLe K.toFieldOps G 2) :
    HasStructDecomp G.compl (K.elems.length + 1) 0 \/
    HasStructDecomp G.compl 1 (K.elems.length / 2) := by
  let (Exists.intro M (And.intro hrk hrep)) := hmr
  by_cases hrk1 : matRank K.toFieldOps M <= 1
  . have h1 : IsCliquePlusIsolates G :=
      (obs1_minRankLe_one K.toFieldOps G).mp (Exists.intro M (And.intro hrk1 hrep))
    have hq2 := finField_elems_ge_two K
    exact Or.inr (obs1_compl_hasStructDecomp (by omega) h1)
  . have hrk2 : matRank K.toFieldOps M = 2 := by omega
    let (Exists.intro B (Exists.intro U (And.intro hBsym (And.intro hBdet hM)))) :=
      lemma2_rank_two_factor K.toFieldOps M hrep.1 hrk2
    rcases congruence2_char2 K.toFieldOps B hBsym hBdet with hdiag | hhyp
    . let (Exists.intro d1 (Exists.intro d2 (Exists.intro P (And.intro hd1 (And.intro hd2 hP))))) := hdiag
      let U' : Mat F 2 n := fun r j => mulVec2 K.toFieldOps P (colVec U j) r
      have hrep' : Represents K.toFieldOps (gramMat2 K.toFieldOps (diagB K.toFieldOps d1 d2) U') G := by
        have hM' : M = gramMat2 K.toFieldOps (diagB K.toFieldOps d1 d2) U' := by
          funext i j; rw [congrFun (congrFun hM i) j]; exact hP (colVec U i) (colVec U j)
        rw [<- hM']; exact hrep
      let (Nonempty.intro op) := orthoPartition_diag_char2 K hc hd1 hd2
      exact Or.inr (decomp_of_orthoPartition op G U' hrep')
    . let (Exists.intro P hP) := hhyp
      let U' : Mat F 2 n := fun r j => mulVec2 K.toFieldOps P (colVec U j) r
      have hrep' : Represents K.toFieldOps (gramMat2 K.toFieldOps (hypB K.toFieldOps) U') G := by
        have hM' : M = gramMat2 K.toFieldOps (hypB K.toFieldOps) U' := by
          funext i j; rw [congrFun (congrFun hM i) j]; exact hP (colVec U i) (colVec U j)
        rw [<- hM']; exact hrep
      let (Nonempty.intro op) := orthoPartition_hyp_char2 K hc
      exact Or.inl (decomp_of_orthoPartition op G U' hrep')

/-- **Theorem 6 (Characteristic-2 Sufficiency):** If `K` is a finite field of characteristic 2
and `G^c` has form `(2.3)` or `(2.4)`, then `mr(K, G) <= 2`. -/
theorem theorem6_char2_struct_imp_minRankLe_two {F : Type} (K : FinField F)
    (hc : isChar2 K.toFieldOps) {n : Nat} (G : FinGraph n)
    (h : HasStructDecomp G.compl (K.elems.length + 1) 0 \/
         HasStructDecomp G.compl 1 (K.elems.length / 2)) :
    MinRankLe K.toFieldOps G 2 := by
  rcases h with h23 | h24
  . let (Nonempty.intro op) := orthoPartition_hyp_char2 K hc
    exact minRankLe_of_orthoPartition op G h23
  . have h1_nz : Ne K.one K.zero := K.zero_ne_one.symm
    let (Nonempty.intro op) := orthoPartition_diag_char2 K hc h1_nz h1_nz
    exact minRankLe_of_orthoPartition op G h24

/-- Combined characteristic-2 structural characterization (Theorems 5 & 6). -/
theorem theorem5_6_char2_iff {F : Type} (K : FinField F) (hc : isChar2 K.toFieldOps)
    {n : Nat} (G : FinGraph n) :
    MinRankLe K.toFieldOps G 2 <->
    (HasStructDecomp G.compl (K.elems.length + 1) 0 \/
     HasStructDecomp G.compl 1 (K.elems.length / 2)) :=
  Iff.intro (theorem5_char2_minRankLe_two_imp_struct K hc G)
    (theorem6_char2_struct_imp_minRankLe_two K hc G)

end PNP.BarrettVHL05
