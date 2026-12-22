/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DingK06FiniteFieldRankCore
import PNP.Grout10CongruenceAndReducedCore
import PNP.Grout10ExplicitAndPolarityCore

/-!
# Projective Polarities and Absolute Point Counting (Grout 2010, Section 4.1-4.2)

Pure Core Lean 4 formalization of Sections 4.1-4.2 of Jason Grout, *"The minimum rank problem over
finite fields"* (*Electronic Journal of Linear Algebra*, Vol. 20, pp. 691-716, Nov 2010,
`doi:10.13001/1081-3810.1402`), anchored on `PNP.DingK06FiniteFieldRankCore`,
`PNP.Grout10CongruenceAndReducedCore`, and `PNP.Grout10ExplicitAndPolarityCore`.

## Main Components

1. **Projective Polarities and Polarity Graphs (`Section 1`, Definitions 4.1-4.5, Theorems 4.6-4.7,
   Observation 4.8, Corollary 4.9):**
   - `LinSubspace`, `spanSubspace`, `HasDim`, orthogonal complement `perpSubspace`, dual-basis
     dimension reversal `perpSubspace_hasDim`, and involution `perpSubspace_invol` (`k >= 1`).
   - `polarHyperplane`, `IsConjugate`, `IsAbsolute`, `polarityGraph`, and
     `theorem4_6_complement_polarity_graph` (`reducedGraph = polarityGraph.compl`).
   - `theorem4_7_vertex_count`, `observation4_8_edge_equiv`, general projective-to-affine counting
     `vec_filter_eq_one_add_mul_proj_filter`, hyperplane cardinality `hyperplane_vec_count`, and
     `corollary4_9_regular_degree` (`q^(k - 1)`-regularity counting loops as `+1`).
2. **Characteristic-2 Absolute Points (`Section 2`, Theorem 4.10):**
   - `quadForm_self_char2` reducing `x^t B x` to a squared linear functional via finite-field
     square roots (`lemma3_3_char2_finField_square`).
   - `theorem4_10_char2_pseudo_polarity`, `theorem4_10_char2_null_polarity`, and
     `theorem4_10_char2_nonlooped_count`.
3. **Inline Zero-Black-Box Odd-Characteristic Absolute Points (`Section 3`, Theorem 4.11,
   Corollary 4.12, Unified `g_3(F_q)` Counts):**
   - `solCount`, congruence invariance `solCount_congr_eq`, and the elementary 2-step hyperbolic
     plane recurrence `solCount_blockDiag_blockH`:
     `N(diag(H, B)) = q * N(B) + (q - 1) * q^k`.
   - Determinant invariant `matDet_blockHMat` and `matDet_ellMat`, complete hyperbolic, elliptic,
     and parabolic counting (`theorem4_11_odd_absolute_points`, `corollary4_12_odd_nonlooped_count`,
     preserving exact `k = 2` counts `2` and `0`), and unified `g3_vertex_counts` for all finite
     fields (`q^2 + q + 1` vertices, `q + 1` nonlooped, `q^2` looped).
-/

set_option autoImplicit false

namespace PNP.Grout10

open PNP.DingK06
open PNP.Hughes06

/-! ## Section 1: Projective Subspaces, Polarities, Polarity Graphs, and Corollary 4.9 -/

/-- Two duplicate-free lists linked by mutually inverse maps have identical lengths. -/
theorem list_length_eq_of_bij {alpha_T beta_T : Type}
    [DecidableEq alpha_T] [DecidableEq beta_T]
    (L1 : List alpha_T) (L2 : List beta_T) (hnd1 : L1.Nodup) (hnd2 : L2.Nodup)
    (toFun : alpha_T -> beta_T) (invFun : beta_T -> alpha_T)
    (hmem1 : forall a, Membership.mem L1 a -> Membership.mem L2 (toFun a))
    (hmem2 : forall b, Membership.mem L2 b -> Membership.mem L1 (invFun b))
    (hleft : forall a, Membership.mem L1 a -> invFun (toFun a) = a)
    (hright : forall b, Membership.mem L2 b -> toFun (invFun b) = b) :
    L1.length = L2.length := by
  have hnodup_map : forall {gamma_T delta_T : Type} (L : List gamma_T) (g : gamma_T -> delta_T),
      L.Nodup ->
      (forall x y, Membership.mem L x -> Membership.mem L y -> g x = g y -> x = y) ->
      (L.map g).Nodup := by
    intro gamma_T delta_T L g
    induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons x xs ih =>
        intro hnd hinj
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine And.intro ?_ (ih hnd.2 (fun a b ha hb =>
          hinj a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)))
        intro hm
        let (Exists.intro y (And.intro hy hgy)) := List.mem_map.mp hm
        have heq := hinj y x (List.mem_cons_of_mem _ hy) List.mem_cons_self hgy
        rw [heq] at hy
        exact hnd.1 hy
  have hle1 : L1.length <= L2.length := by
    have hmnd := hnodup_map L1 toFun hnd1 (fun a b ha hb h => by
      rw [<- hleft a ha, <- hleft b hb, h])
    have hsub : forall y, Membership.mem (L1.map toFun) y -> Membership.mem L2 y := by
      intro y hy
      let (Exists.intro a (And.intro ha hay)) := List.mem_map.mp hy
      subst hay; exact hmem1 a ha
    have hle := length_le_of_nodup_subset hmnd hsub
    rw [List.length_map] at hle; exact hle
  have hle2 : L2.length <= L1.length := by
    have hmnd := hnodup_map L2 invFun hnd2 (fun a b ha hb h => by
      rw [<- hright a ha, <- hright b hb, h])
    have hsub : forall x, Membership.mem (L2.map invFun) x -> Membership.mem L1 x := by
      intro x hx
      let (Exists.intro b (And.intro hb hbx)) := List.mem_map.mp hx
      subst hbx; exact hmem2 b hb
    have hle := length_le_of_nodup_subset hmnd hsub
    rw [List.length_map] at hle; exact hle
  exact Nat.le_antisymm hle1 hle2

/-- Helper: partitioning a list by a Boolean predicate preserves total length. -/
private theorem list_filter_partition_length {alpha_T : Type} (L : List alpha_T)
    (p : alpha_T -> Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [List.filter]
      cases p x <;> simp only [Bool.not_false, Bool.not_true, List.length_cons] <;> omega

/-- Left additivity of the bilinear form `quadForm K B`. -/
theorem quadForm_add_left {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (u1 u2 v : Fin k -> F) :
    quadForm K B (vecAdd K u1 u2) v = K.add (quadForm K B u1 v) (quadForm K B u2 v) := by
  dsimp only [quadForm, vecAdd]
  rw [<- sumFin_add]
  apply sumFin_congr K; intro i
  rw [<- sumFin_add]
  exact sumFin_congr K (fun j => K.right_distrib (u1 i) (u2 i) (K.mul (B i j) (v j)))

/-- Right additivity of the bilinear form `quadForm K B`. -/
theorem quadForm_add_right {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (u v1 v2 : Fin k -> F) :
    quadForm K B u (vecAdd K v1 v2) = K.add (quadForm K B u v1) (quadForm K B u v2) := by
  dsimp only [quadForm, vecAdd]
  rw [<- sumFin_add]
  apply sumFin_congr K; intro i
  rw [<- sumFin_add]
  apply sumFin_congr K; intro j
  rw [K.left_distrib (B i j) (v1 j) (v2 j), K.left_distrib (u i)]

/-- A linear subspace of `F^k` over field `K`. -/
structure LinSubspace {F : Type} (K : FieldOps F) (k : Nat) where
  mem : (Fin k -> F) -> Prop
  zero_mem : mem (vecZero K k)
  add_mem : forall u v, mem u -> mem v -> mem (vecAdd K u v)
  scale_mem : forall c u, mem u -> mem (vecScale K c u)

/-- Extensionality for linear subspaces of `F^k`. -/
theorem linSubspace_ext {F : Type} {K : FieldOps F} {k : Nat}
    {V W : LinSubspace K k} (h : forall v, V.mem v <-> W.mem v) : V = W := by
  cases V with
  | mk m1 z1 a1 s1 =>
      cases W with
      | mk m2 z2 a2 s2 =>
          have hm : m1 = m2 := funext (fun v => propext (h v))
          subst hm; rfl

/-- Linear span of a list of vectors in `F^k`, packaged as a `LinSubspace`. -/
def spanSubspace {F : Type} (K : FieldOps F) {k : Nat} (L : List (Fin k -> F)) :
    LinSubspace K k where
  mem := InSpan K L
  zero_mem := inSpan_zero K L
  add_mem _ _ hu hv := inSpan_add K hu hv
  scale_mem c _ hu := inSpan_scale K c hu

/-- Every vector in the linear span of generators lying in `V` also lies in `V`. -/
theorem inSpan_subspace_mem {F : Type} (K : FieldOps F) {k : Nat} (V : LinSubspace K k) :
    forall {L : List (Fin k -> F)} {w : Fin k -> F},
      (forall v, Membership.mem L v -> V.mem v) -> InSpan K L w -> V.mem w
  | [], _, _, .nil => V.zero_mem
  | v :: _vs, _, hgen, .cons _ _ a r hr =>
      V.add_mem _ _ (V.scale_mem a v (hgen v List.mem_cons_self))
        (inSpan_subspace_mem K V (fun u hu => hgen u (List.mem_cons_of_mem _ hu)) hr)

/-- Vector-space dimension predicate for a linear subspace `V` of `F^k` (corresponding to projective
dimension `d - 1` in `PG(k - 1, q)` for `1 <= d`). -/
def HasDim {F : Type} (K : FieldOps F) {k : Nat} (V : LinSubspace K k) (d : Nat) : Prop :=
  exists L : List (Fin k -> F),
    L.length = d /\ LinIndep K L /\ forall v, V.mem v <-> InSpan K L v

/-- Dimension of a subspace is unique. -/
theorem hasDim_unique {F : Type} (K : FieldOps F) {k : Nat} {V : LinSubspace K k}
    {d1 d2 : Nat} (h1 : HasDim K V d1) (h2 : HasDim K V d2) : d1 = d2 := by
  let (Exists.intro L1 (And.intro hl1 (And.intro hi1 hs1))) := h1
  let (Exists.intro L2 (And.intro hl2 (And.intro hi2 hs2))) := h2
  have hle1 := steinitz_le K L1 L2 hi1 (fun v hv => (hs2 v).mp ((hs1 v).mpr (inSpan_of_mem K hv)))
  have hle2 := steinitz_le K L2 L1 hi2 (fun v hv => (hs1 v).mp ((hs2 v).mpr (inSpan_of_mem K hv)))
  omega

/-- Every subspace of `F^k` has vector dimension at most `k`. -/
theorem hasDim_le_ambient {F : Type} (K : FieldOps F) {k : Nat} {V : LinSubspace K k}
    {d : Nat} (hd : HasDim K V d) : d <= k := by
  let (Exists.intro L (And.intro hl (And.intro hi _))) := hd
  have hle := steinitz_le K L ((List.finRange k).map (stdBasisVec K k)) hi
    (fun v _ => inSpan_stdBasis K k v)
  rw [List.length_map, List.length_finRange] at hle
  omega

/-- Subspace inclusion implies vector-dimension monotonicity. -/
theorem hasDim_mono {F : Type} (K : FieldOps F) {k : Nat} {V W : LinSubspace K k}
    {d1 d2 : Nat} (hsub : forall v, V.mem v -> W.mem v)
    (h1 : HasDim K V d1) (h2 : HasDim K W d2) : d1 <= d2 := by
  let (Exists.intro L1 (And.intro hl1 (And.intro hi1 hs1))) := h1
  let (Exists.intro L2 (And.intro hl2 (And.intro _ hs2))) := h2
  have hle := steinitz_le K L1 L2 hi1
    (fun v hv => (hs2 v).mp (hsub v ((hs1 v).mpr (inSpan_of_mem K hv))))
  omega

/-- Two nested subspaces of equal vector dimension coincide. -/
theorem hasDim_eq_of_subset {F : Type} (K : FieldOps F) {k : Nat} {V W : LinSubspace K k}
    {d : Nat} (hsub : forall v, V.mem v -> W.mem v)
    (h1 : HasDim K V d) (h2 : HasDim K W d) : V = W := by
  let (Exists.intro L1 (And.intro hl1 (And.intro hi1 hs1))) := h1
  let (Exists.intro L2 (And.intro hl2 (And.intro _ hs2))) := h2
  apply linSubspace_ext; intro w
  constructor
  . exact hsub w
  . intro hw
    by_cases hin : InSpan K L1 w
    . exact (hs1 w).mpr hin
    . exfalso
      have hi' : LinIndep K (w :: L1) := LinIndep.cons w L1 hin hi1
      have hspan' : forall u, Membership.mem (w :: L1) u -> InSpan K L2 u := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu1
        . exact (hs2 u).mp hw
        . exact (hs2 u).mp (hsub u ((hs1 u).mpr (inSpan_of_mem K hu1)))
      have hle := steinitz_le K (w :: L1) L2 hi' hspan'
      rw [List.length_cons] at hle
      omega

/-- Every linear subspace of `F^k` possesses a finite basis of some dimension `d <= k`. -/
theorem hasDim_exists {F : Type} (K : FieldOps F) {k : Nat} (V : LinSubspace K k) :
    exists d : Nat, HasDim K V d := by
  have haux : forall (r : Nat) (L : List (Fin k -> F)),
      LinIndep K L ->
      (forall v, Membership.mem L v -> V.mem v) ->
      k - L.length <= r ->
      exists d : Nat, HasDim K V d := by
    intro r
    induction r with
    | zero =>
        intro L hli hmem hr
        have hlen_le : L.length <= k := by
          have h := steinitz_le K L ((List.finRange k).map (stdBasisVec K k)) hli
            (fun v _ => inSpan_stdBasis K k v)
          rw [List.length_map, List.length_finRange] at h; exact h
        refine Exists.intro L.length (Exists.intro L (And.intro rfl (And.intro hli (fun v => ?_))))
        constructor
        . intro hv
          by_cases hin : InSpan K L v
          . exact hin
          . exfalso
            have h := steinitz_le K (v :: L) ((List.finRange k).map (stdBasisVec K k))
              (LinIndep.cons v L hin hli) (fun u _ => inSpan_stdBasis K k u)
            rw [List.length_cons, List.length_map, List.length_finRange] at h
            omega
        . exact inSpan_subspace_mem K V hmem
    | succ r ih =>
        intro L hli hmem hr
        by_cases hex : exists v : Fin k -> F, V.mem v /\ Not (InSpan K L v)
        . let (Exists.intro v (And.intro hv hnot)) := hex
          have hli' : LinIndep K (v :: L) := LinIndep.cons v L hnot hli
          have hmem' : forall u, Membership.mem (v :: L) u -> V.mem u := by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            . exact hv
            . exact hmem u hu'
          have hlen_le : (v :: L).length <= k := by
            have h := steinitz_le K (v :: L) ((List.finRange k).map (stdBasisVec K k)) hli'
              (fun u _ => inSpan_stdBasis K k u)
            rw [List.length_map, List.length_finRange] at h; exact h
          rw [List.length_cons] at hlen_le
          exact ih (v :: L) hli' hmem' (by rw [List.length_cons]; omega)
        . refine Exists.intro L.length (Exists.intro L (And.intro rfl (And.intro hli (fun v => ?_))))
          constructor
          . intro hv
            by_cases hin : InSpan K L v
            . exact hin
            . exact False.elim (hex (Exists.intro v (And.intro hv hin)))
          . exact inSpan_subspace_mem K V hmem
  exact haux k [] LinIndep.nil (fun _ h => False.elim (List.not_mem_nil h)) (by simp)

/-- Definition 4.4: Orthogonal complement `V^perp` under the bilinear form `B` (`x^t B y = 0`). -/
def perpSubspace {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (V : LinSubspace K k) : LinSubspace K k where
  mem y := forall x, V.mem x -> quadForm K B x y = K.zero
  zero_mem x _ := quadForm_zero_right K B x
  add_mem u v hu hv x hx := by
    rw [quadForm_add_right, hu x hx, hv x hx, K.zero_add]
  scale_mem c u hu x hx := by
    rw [quadForm_scale_right, hu x hx, K.mul_zero]

/-- Polarity order reversal (Definition 4.2): `V <= W` implies `W^perp <= V^perp`. -/
theorem perpSubspace_antitone {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    {V W : LinSubspace K k} (hsub : forall x, V.mem x -> W.mem x) :
    forall y, (perpSubspace K B W).mem y -> (perpSubspace K B V).mem y :=
  fun _ hy x hx => hy x (hsub x hx)

/-- Symmetry of `B` ensures `V <= (V^perp)^perp`. -/
theorem subset_perp_perp {F : Type} (K : FieldOps F) {k : Nat} {B : Mat F k k}
    (hsym : IsSymmetric B) (V : LinSubspace K k) :
    forall x, V.mem x -> (perpSubspace K B (perpSubspace K B V)).mem x :=
  fun x hx y hy => by rw [quadForm_symm K hsym]; exact hy x hx

/-- Helper: linear independence of standard basis vectors in `F^k`. -/
private theorem linIndep_stdBasis_sub {F : Type} (K : FieldOps F) (k : Nat) :
    forall (L : List (Fin k)), L.Nodup -> LinIndep K (L.map (stdBasisVec K k))
  | [], _ => LinIndep.nil
  | j :: js, hnd => by
      rw [List.nodup_cons] at hnd
      rw [List.map_cons]
      refine LinIndep.cons _ _ ?_ (linIndep_stdBasis_sub K k js hnd.2)
      intro hin
      let (Exists.intro c hc) := inSpan_exists_coeffs K _ _ hin
      have hjj := hc j
      dsimp only [stdBasisVec] at hjj
      simp only [ite_true] at hjj
      have hzero : sumFin K (js.map (stdBasisVec K k)).length
          (fun t => K.mul (c t) ((js.map (stdBasisVec K k)).get t j)) = K.zero := by
        apply sumFin_eq_zero K; intro t
        have hmem : Membership.mem js (js.get (Fin.mk t.val (by simpa using t.isLt))) :=
          List.get_mem js _
        have hne : Ne j (js.get (Fin.mk t.val (by simpa using t.isLt))) :=
          fun heq => hnd.1 (by rw [heq]; exact hmem)
        have hget : (js.map (stdBasisVec K k)).get t j = K.zero := by
          simp only [List.get_eq_getElem, List.getElem_map, stdBasisVec]
          split
          . rename_i heq; exact False.elim (hne heq)
          . rfl
        rw [hget, K.mul_zero]
      rw [hzero] at hjj
      exact K.zero_ne_one hjj.symm

/-- Helper: `(P^t B Q) i j = quadForm K B (colVec P i) (colVec Q j)`. -/
private theorem matMul_transpose_quadForm {F : Type} (K : FieldOps F) {k : Nat}
    (P B Q : Mat F k k) (i j : Fin k) :
    matMul K (matTranspose P) (matMul K B Q) i j = quadForm K B (colVec P i) (colVec Q j) := by
  dsimp only [matMul, matTranspose, quadForm, colVec]
  apply sumFin_congr K; intro r
  rw [sumFin_mul_left]

/-- Helper: `(P^t B y) i = quadForm K B (colVec P i) y`. -/
private theorem matVecMul_transpose_quadForm {F : Type} (K : FieldOps F) {k : Nat}
    (P B : Mat F k k) (y : Fin k -> F) (i : Fin k) :
    matVecMul K (matMul K (matTranspose P) B) y i = quadForm K B (colVec P i) y := by
  dsimp only [matVecMul, matMul, matTranspose, quadForm, colVec]
  have h1 : sumFin K k (fun s => K.mul (sumFin K k (fun r => K.mul (P r i) (B r s))) (y s)) =
      sumFin K k (fun s => sumFin K k (fun r => K.mul (P r i) (K.mul (B r s) (y s)))) := by
    apply sumFin_congr K; intro s
    rw [sumFin_mul_right]
    exact sumFin_congr K (fun r => K.mul_assoc (P r i) (B r s) (y s))
  rw [h1, sumFin_swap]

/-- Dual-basis dimension theorem (Definitions 4.2 and 4.4): for any invertible `k x k` matrix `B`
and any subspace `V` of vector dimension `d`, `perpSubspace K B V` has vector dimension `k - d`
(equivalently `pdim(V^perp) = (k - 1) - 1 - pdim(V)` in `PG(k - 1, q)`). -/
theorem perpSubspace_hasDim {F : Type} (K : FieldOps F) {k d : Nat}
    {B : Mat F k k} (hinv : IsInvertible K B) {V : LinSubspace K k}
    (hd : HasDim K V d) : HasDim K (perpSubspace K B V) (k - d) := by
  let (Exists.intro L (And.intro hLlen (And.intro hLli hLspan))) := hd
  have hdk : d <= k := hasDim_le_ambient K (Exists.intro L (And.intro hLlen (And.intro hLli hLspan)))
  let M : Mat F k (d + k) := fun r c =>
    if hc : c.val < d then L.get (Fin.mk c.val (by omega)) r
    else stdBasisVec K k (Fin.mk (c.val - d) (by omega)) r
  let S0 : List (Fin (d + k)) := (List.finRange d).map (fun i => Fin.mk i.val (by omega))
  have hS0_map : S0.map (colVec M) = L := by
    apply List.ext_getElem
    . simp only [List.length_map, S0, List.length_finRange, hLlen]
    . intro idx h1 h2
      funext r
      simp only [List.getElem_map, S0, List.getElem_finRange, Fin.val_cast, colVec, M]
      have hlt : idx < d := by simpa only [hLlen] using h2
      simp only [hlt, dite_true, List.get_eq_getElem]
  have hS0_li : LinIndep K (S0.map (colVec M)) := by rw [hS0_map]; exact hLli
  have hMrank : matRank K M = k := by
    have hle : matRank K M <= k := by
      have h := matRank_le_spanning_length K M ((List.finRange k).map (stdBasisVec K k))
        (fun j => inSpan_stdBasis K k (colVec M j))
      rw [List.length_map, List.length_finRange] at h; exact h
    have hge : k <= matRank K M := by
      let Sstd : List (Fin (d + k)) := (List.finRange k).map (fun j => Fin.mk (d + j.val) (by omega))
      have hSstd_map : Sstd.map (colVec M) = (List.finRange k).map (stdBasisVec K k) := by
        apply List.ext_getElem
        . simp only [List.length_map, Sstd, List.length_finRange]
        . intro idx h1 h2
          funext r
          simp only [List.getElem_map, Sstd, List.getElem_finRange, Fin.val_cast, colVec, M]
          have hnot : Not (d + idx < d) := by omega
          simp only [hnot, dite_false]
          exact congrArg (fun x => stdBasisVec K k x r) (Fin.ext (by simp only [Fin.val_cast]; omega))
      have hli_std : LinIndep K (Sstd.map (colVec M)) := by
        rw [hSstd_map]; exact linIndep_stdBasis_sub K k (List.finRange k) (List.nodup_finRange k)
      have h := linIndep_cols_length_le_matRank K M Sstd hli_std
      rw [List.length_map, List.length_finRange] at h; exact h
    omega
  let (Exists.intro extra (And.intro _ (And.intro hexlen hexspan))) :=
    extendBasis_exists K M S0 hS0_li
  have hS0_len : S0.length = d := by simp only [S0, List.length_map, List.length_finRange]
  have hElen : (extra ++ S0).length = k := by
    rw [List.length_append, hexlen, hMrank]
  have hex_eq : extra.length = k - d := by rw [hMrank, hS0_len] at hexlen; omega
  let P : Mat F k k := fun r c => colVec M ((extra ++ S0).get (Fin.mk c.val (by omega))) r
  have hPrank : matRank K P = k := by
    have hle : matRank K P <= k := matRank_le_cols K P
    have hge : k <= matRank K P := by
      have hstd_in : forall j : Fin k, InSpan K ((List.finRange k).map (colVec P)) (stdBasisVec K k j) := by
        intro j
        have hcolM : stdBasisVec K k j = colVec M (Fin.mk (d + j.val) (by omega)) := by
          funext r; dsimp only [colVec, M]
          have hnot : Not (d + j.val < d) := by omega
          simp only [hnot, dite_false]
          exact congrArg (fun x => stdBasisVec K k x r) (Fin.ext (by dsimp only; omega))
        rw [hcolM]
        have hPcols : (List.finRange k).map (colVec P) = (extra ++ S0).map (colVec M) := by
          apply List.ext_getElem
          . simp only [List.length_map, List.length_finRange, hElen]
          . intro idx h1 h2
            rw [List.getElem_map, List.getElem_map]
            funext r
            simp only [List.getElem_finRange, Fin.val_cast, colVec, P, List.get_eq_getElem]
        rw [hPcols]
        exact hexspan (Fin.mk (d + j.val) (by omega))
      have hle' := steinitz_le K ((List.finRange k).map (stdBasisVec K k))
        ((colBasis K P).map (colVec P))
        (linIndep_stdBasis_sub K k (List.finRange k) (List.nodup_finRange k))
        (fun u hu => by
          let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hu
          subst hj
          exact inSpan_trans K (fun v hv => by
            let (Exists.intro c (And.intro _ hc)) := List.mem_map.mp hv
            subst hc; exact (colBasis_spec K P).2.2 c) (hstd_in j))
      rw [List.length_map, List.length_finRange, List.length_map] at hle'
      exact hle'
    omega
  have hPinv : IsInvertible K P := isInvertible_of_matRank_eq K hPrank
  let A : Mat F k k := matMul K (matTranspose P) B
  have hAinv : IsInvertible K A := isInvertible_mul K (isInvertible_transpose K hPinv) hinv
  let (Exists.intro Q (And.intro hAQ hQA)) := hAinv
  have hdual : forall i j : Fin k,
      quadForm K B (colVec P i) (colVec Q j) = if i = j then K.one else K.zero := by
    intro i j
    rw [<- matMul_transpose_quadForm, <- matMul_assoc]
    have hij := congrFun (congrFun hAQ i) j
    exact hij
  have hP_tail_in_L : forall i : Fin k, extra.length <= i.val ->
      Membership.mem L (colVec P i) := by
    intro i hi
    have h1 : colVec P i = colVec M ((extra ++ S0).get (Fin.mk i.val (by omega))) := rfl
    rw [h1]
    have hidx : (extra ++ S0).get (Fin.mk i.val (by omega)) =
        S0.get (Fin.mk (i.val - extra.length) (by omega)) := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_right hi]
    rw [hidx]
    have hmem : Membership.mem (S0.map (colVec M))
        (colVec M (S0.get (Fin.mk (i.val - extra.length) (by omega)))) :=
      List.mem_map.mpr (Exists.intro _ (And.intro (List.get_mem S0 _) rfl))
    rw [hS0_map] at hmem
    exact hmem
  have hL_in_P_tail : forall v, Membership.mem L v ->
      exists i : Fin k, extra.length <= i.val /\ colVec P i = v := by
    intro v hv
    rw [<- hS0_map] at hv
    let (Exists.intro s (And.intro hs hvs)) := List.mem_map.mp hv
    let (Exists.intro t ht) := List.mem_iff_get.mp hs
    have htl : t.val < d := by have := t.isLt; omega
    refine Exists.intro (Fin.mk (extra.length + t.val) (by omega)) (And.intro (by dsimp only; omega) ?_)
    funext r
    change colVec M ((extra ++ S0).get (Fin.mk (extra.length + t.val) (by omega))) r = v r
    have hget : (extra ++ S0).get (Fin.mk (extra.length + t.val) (by omega)) = s := by
      simp only [List.get_eq_getElem]
      rw [List.getElem_append_right (by omega : extra.length <= extra.length + t.val)]
      rw [<- ht]; simp only [List.get_eq_getElem]
      congr 1; omega
    rw [hget, hvs]
  let Qlist : List (Fin k -> F) :=
    (List.finRange (k - d)).map (fun j => colVec Q (Fin.mk j.val (by omega)))
  refine Exists.intro Qlist (And.intro ?_ (And.intro ?_ ?_))
  . simp only [Qlist, List.length_map, List.length_finRange]
  . have hli_sub : forall (Js : List (Fin k)), Js.Nodup -> LinIndep K (Js.map (colVec Q)) := by
      intro Js
      induction Js with
      | nil => intro _; exact LinIndep.nil
      | cons j js ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          rw [List.map_cons]
          refine LinIndep.cons _ _ ?_ (ih hnd.2)
          intro hin
          let (Exists.intro c hc) := inSpan_exists_coeffs K _ _ hin
          have hq1 : quadForm K B (colVec P j) (colVec Q j) = K.one := by
            rw [hdual j j]; simp only [ite_true]
          have hq0 : quadForm K B (colVec P j) (colVec Q j) = K.zero := by
            have hcol : colVec Q j = fun r => sumFin K (js.map (colVec Q)).length
                (fun t => K.mul (c t) ((js.map (colVec Q)).get t r)) := funext hc
            rw [hcol]
            dsimp only [quadForm]
            have hsw : sumFin K k (fun a => sumFin K k (fun b =>
                K.mul (colVec P j a) (K.mul (B a b)
                  (sumFin K (js.map (colVec Q)).length (fun t =>
                    K.mul (c t) ((js.map (colVec Q)).get t b)))))) =
                sumFin K (js.map (colVec Q)).length (fun t =>
                  K.mul (c t) (quadForm K B (colVec P j) ((js.map (colVec Q)).get t))) := by
              have ha : forall a : Fin k,
                  sumFin K k (fun b => K.mul (colVec P j a) (K.mul (B a b)
                    (sumFin K (js.map (colVec Q)).length (fun t =>
                      K.mul (c t) ((js.map (colVec Q)).get t b))))) =
                  sumFin K (js.map (colVec Q)).length (fun t =>
                    sumFin K k (fun b => K.mul (c t)
                      (K.mul (colVec P j a) (K.mul (B a b) ((js.map (colVec Q)).get t b))))) := by
                intro a
                have hb : forall b : Fin k,
                    K.mul (colVec P j a) (K.mul (B a b)
                      (sumFin K (js.map (colVec Q)).length (fun t =>
                        K.mul (c t) ((js.map (colVec Q)).get t b)))) =
                    sumFin K (js.map (colVec Q)).length (fun t =>
                      K.mul (c t) (K.mul (colVec P j a) (K.mul (B a b) ((js.map (colVec Q)).get t b)))) := by
                  intro b
                  rw [sumFin_mul_left, sumFin_mul_left]
                  apply sumFin_congr K; intro t
                  rw [<- K.mul_assoc (B a b) (c t), K.mul_comm (B a b) (c t), K.mul_assoc (c t),
                    <- K.mul_assoc (colVec P j a) (c t), K.mul_comm (colVec P j a) (c t),
                    K.mul_assoc (c t)]
                rw [sumFin_congr K hb, sumFin_swap]
              rw [sumFin_congr K ha, sumFin_swap]
              apply sumFin_congr K; intro t
              dsimp only [quadForm]
              rw [sumFin_mul_left]
              apply sumFin_congr K; intro a
              rw [sumFin_mul_left]
            rw [hsw]
            apply sumFin_eq_zero K; intro t
            have hget : (js.map (colVec Q)).get t =
                colVec Q (js.get (Fin.mk t.val (by simpa using t.isLt))) := by
              simp only [List.get_eq_getElem, List.getElem_map]
            rw [hget, hdual]
            have hne : Ne j (js.get (Fin.mk t.val (by simpa using t.isLt))) :=
              fun heq => hnd.1 (by rw [heq]; exact List.get_mem js _)
            simp only [hne, ite_false, K.mul_zero]
          rw [hq0] at hq1; exact K.zero_ne_one hq1
    have hQeq : Qlist = ((List.finRange (k - d)).map (fun j => Fin.mk j.val (by omega))).map (colVec Q) := by
      dsimp only [Qlist]; rw [List.map_map]; rfl
    rw [hQeq]
    exact hli_sub _ (nodup_map_of_inj
      (f := fun j : Fin (k - d) => (Fin.mk j.val (by omega) : Fin k))
      (fun _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
      (List.nodup_finRange (k - d)))
  . intro y
    constructor
    . intro hy
      let w : Fin k -> F := matVecMul K A y
      have hy_eq : y = matVecMul K Q w := by
        dsimp only [w]; rw [<- matVecMul_mul, hQA, matVecMul_id]
      have hw_zero : forall i : Fin k, extra.length <= i.val -> w i = K.zero := by
        intro i hi
        dsimp only [w, A]
        rw [matVecMul_transpose_quadForm]
        exact hy (colVec P i) ((hLspan _).mpr (inSpan_of_mem K (hP_tail_in_L i hi)))
      have hy_comb : y = fun r => sumFin K Qlist.length
          (fun t => K.mul (w (Fin.mk t.val (by
            have ht := t.isLt; simp only [Qlist, List.length_map, List.length_finRange] at ht; omega)))
            (Qlist.get t r)) := by
        funext r
        have h1 : y r = sumFin K k (fun j => K.mul (w j) (colVec Q j r)) := by
          conv => lhs; rw [hy_eq]
          dsimp only [matVecMul, colVec]
          exact sumFin_congr K (fun j => K.mul_comm (Q r j) (w j))
        rw [h1]
        have hsplit := sumFin_add_split K (k - d) d
          (fun j : Fin ((k - d) + d) => K.mul (w (Fin.mk j.val (by omega)))
            (colVec Q (Fin.mk j.val (by omega)) r))
        have hbij := sumFin_bij K
          (fun j : Fin k => Fin.mk j.val (by omega) : Fin k -> Fin ((k - d) + d))
          (fun j : Fin ((k - d) + d) => Fin.mk j.val (by omega))
          (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
          (fun j => K.mul (w (Fin.mk j.val (by omega))) (colVec Q (Fin.mk j.val (by omega)) r))
        have hhead : sumFin K k (fun j => K.mul (w j) (colVec Q j r)) =
            sumFin K (k - d) (fun j => K.mul (w (Fin.mk j.val (by omega)))
              (colVec Q (Fin.mk j.val (by omega)) r)) := by
          rw [hbij, hsplit]
          have htail : sumFin K d (fun j =>
              K.mul (w (Fin.mk ((k - d) + j.val) (by omega)))
                (colVec Q (Fin.mk ((k - d) + j.val) (by omega)) r)) = K.zero := by
            apply sumFin_eq_zero K; intro j
            rw [hw_zero (Fin.mk ((k - d) + j.val) (by omega)) (by dsimp only; omega), K.zero_mul]
          rw [htail, K.add_zero]
        rw [hhead]
        have hQlen : Qlist.length = k - d := by simp only [Qlist, List.length_map, List.length_finRange]
        have hbij2 := sumFin_bij K
          (fun j : Fin (k - d) => Fin.mk j.val (by omega) : Fin (k - d) -> Fin Qlist.length)
          (fun t : Fin Qlist.length => Fin.mk t.val (by omega))
          (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)
          (fun t => K.mul (w (Fin.mk t.val (by omega))) (Qlist.get t r))
        rw [<- hbij2]
        apply sumFin_congr K; intro j
        simp only [Qlist, List.get_eq_getElem, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      rw [hy_comb]
      exact sumFin_inSpan K Qlist _
    . intro hin
      refine inSpan_subspace_mem K (perpSubspace K B V) ?_ hin
      intro q hq x hx
      let (Exists.intro j (And.intro _ hj)) := List.mem_map.mp hq
      subst hj
      have hx_span : InSpan K L x := (hLspan x).mp hx
      have hgen_orth : forall u, Membership.mem L u ->
          quadForm K B u (colVec Q (Fin.mk j.val (by omega))) = K.zero := by
        intro u hu
        let (Exists.intro i (And.intro hi hPi)) := hL_in_P_tail u hu
        rw [<- hPi, hdual]
        have hne : Ne i (Fin.mk j.val (by omega)) := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        simp only [hne, ite_false]
      let hleft_sub : LinSubspace K k := {
        mem := fun u => quadForm K B u (colVec Q (Fin.mk j.val (by omega))) = K.zero
        zero_mem := quadForm_zero_left K B _
        add_mem := fun u1 u2 h1 h2 => by rw [quadForm_add_left, h1, h2, K.zero_add]
        scale_mem := fun c u hu => by rw [quadForm_scale_left, hu, K.mul_zero]
      }
      exact inSpan_subspace_mem K hleft_sub hgen_orth hx_span

/-- Polarity involution (Definitions 4.2 and 4.4): `(V^perp)^perp = V` for any invertible symmetric
`B` and any linear subspace `V` of `F^k`. -/
theorem perpSubspace_invol {F : Type} (K : FieldOps F) {k : Nat}
    {B : Mat F k k} (hsym : IsSymmetric B) (hinv : IsInvertible K B)
    (V : LinSubspace K k) :
    perpSubspace K B (perpSubspace K B V) = V := by
  let (Exists.intro d hd) := hasDim_exists K V
  have hdk : d <= k := hasDim_le_ambient K hd
  have h1 := perpSubspace_hasDim K hinv hd
  have h2 := perpSubspace_hasDim K hinv h1
  have hkd : k - (k - d) = d := by omega
  rw [hkd] at h2
  exact (hasDim_eq_of_subset K (subset_perp_perp K hsym V) hd h2).symm

/-- Definition 4.3: Polar hyperplane `sigma(v)` of a nonzero vector `v` under `B`. -/
def polarHyperplane {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (v : Fin k -> F) : LinSubspace K k :=
  perpSubspace K B (spanSubspace K [v])

/-- Membership in `polarHyperplane K B v` is equivalent to `v^t B u = 0`. -/
theorem mem_polarHyperplane_iff {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (v u : Fin k -> F) :
    (polarHyperplane K B v).mem u <-> quadForm K B v u = K.zero := by
  constructor
  . intro h
    exact h v (inSpan_of_mem K List.mem_cons_self)
  . intro h x hx
    let hsub : LinSubspace K k := {
      mem := fun w => quadForm K B w u = K.zero
      zero_mem := quadForm_zero_left K B u
      add_mem := fun w1 w2 h1 h2 => by rw [quadForm_add_left, h1, h2, K.zero_add]
      scale_mem := fun c w hw => by rw [quadForm_scale_left, hw, K.mul_zero]
    }
    exact inSpan_subspace_mem K hsub (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact h) hx

/-- The polar hyperplane of a nonzero vector in `F^k` (`k >= 1`) has vector dimension `k - 1`
(projective dimension `k - 2`). -/
theorem polarHyperplane_hasDim {F : Type} (K : FieldOps F) {k : Nat}
    {B : Mat F k k} (hinv : IsInvertible K B)
    {v : Fin k -> F} (hv : Ne v (vecZero K k)) :
    HasDim K (polarHyperplane K B v) (k - 1) := by
  have hspan : HasDim K (spanSubspace K [v]) 1 := by
    refine Exists.intro [v] (And.intro rfl (And.intro ?_ (fun _ => Iff.rfl)))
    refine LinIndep.cons v [] ?_ LinIndep.nil
    intro hin
    cases hin
    exact hv rfl
  exact perpSubspace_hasDim K hinv hspan

/-- Definition 4.3: Conjugate points under symmetric bilinear form `B` (`u^t B v = 0`). -/
def IsConjugate {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (u v : Fin k -> F) : Prop :=
  quadForm K B u v = K.zero

/-- Definition 4.3: Absolute (self-conjugate) point under `B` (`u^t B u = 0`). -/
def IsAbsolute {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (u : Fin k -> F) : Prop :=
  IsConjugate K B u u

/-- Definition 4.3: Absolute subspace `S` (`S^perp <= S` or `S <= S^perp`). -/
def IsAbsoluteSubspace {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (S : LinSubspace K k) : Prop :=
  (forall x, (perpSubspace K B S).mem x -> S.mem x) \/
  (forall x, S.mem x -> (perpSubspace K B S).mem x)

/-- Definition 4.3: Isotropic subspace (every vector in `S` is absolute). -/
def IsIsotropicSubspace {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k)
    (S : LinSubspace K k) : Prop :=
  forall x, S.mem x -> IsAbsolute K B x

/-- Definition 4.5: Looped polarity graph on `PG(k - 1, q)` associated with symmetric `B`, where
`u` and `v` are adjacent iff they are conjugate (`u^t B v = 0`) and `u` has a loop iff `u` is
absolute. -/
def polarityGraph {F : Type} (K : FinField F) {k : Nat} (B : Mat F k k)
    (hsym : IsSymmetric B) : LoopedGraph (projReps K k).length where
  adj i j :=
    letI := K.decEq
    decide (quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get j) = K.zero)
  symm i j := by
    letI := K.decEq
    rw [quadForm_symm K.toFieldOps hsym]

/-- Theorem 4.6 (Grout 2010, valid for `k >= 1`): Every canonical reduced graph `reducedGraph K B`
is the exact looped complement of `polarityGraph K B`, and a vertex is nonlooped in `reducedGraph`
iff it is looped (absolute) in `polarityGraph`. -/
theorem theorem4_6_complement_polarity_graph {F : Type} (K : FinField F) {k : Nat}
    (_hk : 1 <= k) (B : Mat F k k) (hsym : IsSymmetric B) :
    reducedGraph K B hsym = (polarityGraph K B hsym).compl /\
    (forall i : Fin (projReps K k).length,
      (polarityGraph K B hsym).hasLoop i = true <->
        IsAbsolute K.toFieldOps B ((projReps K k).get i)) /\
    (forall i : Fin (projReps K k).length,
      (reducedGraph K B hsym).hasLoop i = false <->
        IsAbsolute K.toFieldOps B ((projReps K k).get i)) := by
  have heq : reducedGraph K B hsym = (polarityGraph K B hsym).compl := by
    cases hG : reducedGraph K B hsym with
    | mk adj1 symm1 =>
      cases hP : (polarityGraph K B hsym).compl with
      | mk adj2 symm2 =>
        congr 1
        funext i j
        have h1 : adj1 i j = (reducedGraph K B hsym).adj i j := by rw [hG]
        have h2 : adj2 i j = (polarityGraph K B hsym).compl.adj i j := by rw [hP]
        rw [h1, h2]
        dsimp only [reducedGraph, matToLoopedGraph, LoopedGraph.compl, polarityGraph]
        letI := K.decEq
        rw [congr_entry_eq_quadForm]
        change decide (Ne (quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get j)) K.zero) =
          !(decide (quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get j) = K.zero))
        by_cases hz : quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get j) = K.zero
        . have hne : Not (Ne (quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get j)) K.zero) :=
            fun hc => hc hz
          rw [decide_eq_false hne, decide_eq_true hz]; rfl
        . rw [decide_eq_true hz, decide_eq_false hz]; rfl
  refine And.intro heq (And.intro ?_ ?_)
  . intro i
    dsimp only [LoopedGraph.hasLoop, polarityGraph, IsAbsolute, IsConjugate]
    letI := K.decEq
    exact decide_eq_true_iff
  . intro i
    rw [heq]
    dsimp only [LoopedGraph.hasLoop, LoopedGraph.compl, polarityGraph, IsAbsolute, IsConjugate]
    letI := K.decEq
    by_cases hz : quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get i) = K.zero
    . rw [decide_eq_true hz]; exact Iff.intro (fun _ => hz) (fun _ => rfl)
    . rw [decide_eq_false hz]; exact Iff.intro (fun h => by cases h) (fun h => False.elim (hz h))

/-- Theorem 4.7 (Grout 2010, `k >= 1`): Every graph in `g_k(F_q)` has `(q^k - 1) / (q - 1)`
vertices, satisfying the exact multiplication identity `(q - 1) * |PG(k - 1, q)| = q^k - 1`. -/
theorem theorem4_7_vertex_count {F : Type} (K : FinField F) {k : Nat} (_hk : 1 <= k) :
    (K.elems.length - 1) * (projReps K k).length = K.elems.length ^ k - 1 /\
    (projReps K k).length = (K.elems.length ^ k - 1) / (K.elems.length - 1) := by
  have hmul := projReps_length_mul K k
  have hq2 := finField_card_ge_two K
  refine And.intro hmul ?_
  rw [<- hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- Observation 4.8 (Grout 2010, `k >= 1`): Adjacency in `reducedGraph K B` is equivalent to
nonvanishing `u^t B v`, non-conjugacy, and non-membership in the polar hyperplane `sigma(v)` (and
symmetrically `sigma(u)`). -/
theorem observation4_8_edge_equiv {F : Type} (K : FinField F) {k : Nat} (_hk : 1 <= k)
    (B : Mat F k k) (hsym : IsSymmetric B) (u v : Fin (projReps K k).length) :
    let xu := (projReps K k).get u
    let xv := (projReps K k).get v
    ((reducedGraph K B hsym).adj u v = true <-> Ne (quadForm K.toFieldOps B xu xv) K.zero) /\
    (Ne (quadForm K.toFieldOps B xu xv) K.zero <-> Not (IsConjugate K.toFieldOps B xu xv)) /\
    (Not (IsConjugate K.toFieldOps B xu xv) <-> Not ((polarHyperplane K.toFieldOps B xv).mem xu)) /\
    (Not (IsConjugate K.toFieldOps B xu xv) <-> Not ((polarHyperplane K.toFieldOps B xu).mem xv)) := by
  intro xu xv
  refine And.intro ?_ (And.intro Iff.rfl (And.intro ?_ ?_))
  . dsimp only [reducedGraph, matToLoopedGraph]
    letI := K.decEq
    rw [congr_entry_eq_quadForm]
    exact decide_eq_true_iff
  . rw [mem_polarHyperplane_iff, quadForm_symm K.toFieldOps hsym]; rfl
  . rw [mem_polarHyperplane_iff]; rfl

/-- Standard dot product `sum_i w_i * x_i` on `F^k`. -/
def vecDot {F : Type} (K : FieldOps F) {k : Nat} (w x : Fin k -> F) : F :=
  sumFin K k (fun i => K.mul (w i) (x i))

/-- Right scalar linearity of `vecDot`. -/
theorem vecDot_scale_right {F : Type} (K : FieldOps F) {k : Nat}
    (w x : Fin k -> F) (c : F) :
    vecDot K w (vecScale K c x) = K.mul c (vecDot K w x) := by
  dsimp only [vecDot, vecScale]
  rw [sumFin_mul_left]
  apply sumFin_congr K; intro i
  rw [<- K.mul_assoc (w i) c, K.mul_comm (w i) c, K.mul_assoc]

/-- Right zero vector gives zero dot product. -/
theorem vecDot_zero_right {F : Type} (K : FieldOps F) {k : Nat} (w : Fin k -> F) :
    vecDot K w (vecZero K k) = K.zero :=
  sumFin_eq_zero K k _ (fun _ => K.mul_zero _)

/-- For symmetric `B`, `quadForm K B u x = vecDot K (matVecMul K B u) x`. -/
theorem quadForm_eq_vecDot_matVecMul {F : Type} (K : FieldOps F) {k : Nat}
    {B : Mat F k k} (hsym : IsSymmetric B) (u x : Fin k -> F) :
    quadForm K B u x = vecDot K (matVecMul K B u) x := by
  dsimp only [quadForm, vecDot, matVecMul]
  rw [sumFin_swap]
  apply sumFin_congr K; intro j
  rw [sumFin_mul_right]
  apply sumFin_congr K; intro i
  rw [hsym j i, <- K.mul_assoc (u i), K.mul_comm (u i) (B i j), K.mul_assoc]

/-- General projective-to-affine counting identity: for any scale-invariant decidable predicate `P`
holding at `0`, the affine count of vectors in `F_q^k` satisfying `P` equals
`1 + (q - 1) * |{r in projReps K k | P r}|`. -/
theorem vec_filter_eq_one_add_mul_proj_filter {F : Type} (K : FinField F) {k : Nat}
    (P : (Fin k -> F) -> Prop) [DecidablePred P]
    (h0 : P (vecZero K.toFieldOps k))
    (hscale : forall (c : F) (v : Fin k -> F), Ne c K.zero ->
      (P (vecScale K.toFieldOps c v) <-> P v)) :
    ((allVecs K k).filter (fun v => decide (P v))).length =
      1 + (K.elems.length - 1) * ((projReps K k).filter (fun r => decide (P r))).length := by
  letI := decEqVec K.toFieldOps (m := k)
  let Lall := (allVecs K k).filter (fun v => decide (P v))
  let L0 := Lall.filter (fun v => decide (v = vecZero K.toFieldOps k))
  let Lnz := Lall.filter (fun v => !(decide (v = vecZero K.toFieldOps k)))
  have hpart : L0.length + Lnz.length = Lall.length :=
    list_filter_partition_length Lall (fun v => decide (v = vecZero K.toFieldOps k))
  have hL0 : L0.length = 1 := by
    have hbij : L0.length = ([vecZero K.toFieldOps k] : List (Fin k -> F)).length := by
      refine list_length_eq_of_bij L0 [vecZero K.toFieldOps k]
        (nodup_filter _ (nodup_filter _ (nodup_allVecs K k)))
        (nodup_singleton _) (fun _ => vecZero K.toFieldOps k) (fun x => x)
        (fun _ _ => List.mem_cons_self) ?_ ?_ (fun _ h => (List.mem_singleton.mp h).symm)
      . intro b hb
        rw [List.mem_singleton.mp hb]
        apply List.mem_filter.mpr
        refine And.intro (List.mem_filter.mpr (And.intro (mem_allVecs K k _) (decide_eq_true h0)))
          (decide_eq_true rfl)
      . intro a ha
        exact (of_decide_eq_true (List.mem_filter.mp ha).2).symm
    exact hbij
  let Y := (projReps K k).filter (fun r => decide (P r))
  have hYnd : Y.Nodup := nodup_filter _ (projReps_nodup K k)
  let repOf : (Fin k -> F) -> (Fin k -> F) := fun v =>
    if hv : v = vecZero K.toFieldOps k then vecZero K.toFieldOps k
    else Classical.choose (projReps_exists_rep K v hv)
  have hrep_spec : forall v, Ne v (vecZero K.toFieldOps k) ->
      Membership.mem (projReps K k) (repOf v) /\ ProjEquiv K.toFieldOps v (repOf v) := by
    intro v hv
    dsimp only [repOf]
    simp only [hv, dite_false]
    exact Classical.choose_spec (projReps_exists_rep K v hv)
  have hmap : forall v, Membership.mem Lnz v -> Membership.mem Y (repOf v) := by
    intro v hv
    have h1 := List.mem_filter.mp hv
    have h2 := List.mem_filter.mp h1.1
    have hv_nz : Ne v (vecZero K.toFieldOps k) := by
      intro heq
      have hbad := h1.2
      rw [decide_eq_true heq] at hbad; cases hbad
    have hPv : P v := of_decide_eq_true h2.2
    let (And.intro hrmem (And.intro _ (And.intro _ (Exists.intro c (And.intro hc hce))))) :=
      hrep_spec v hv_nz
    apply List.mem_filter.mpr
    refine And.intro hrmem (decide_eq_true ?_)
    rw [hce] at hPv
    exact (hscale c (repOf v) hc).mp hPv
  have hfib : forall r, Membership.mem Y r ->
      (Lnz.filter (fun v => decide (repOf v = r))).length = K.elems.length - 1 := by
    intro r hr
    have hr1 := List.mem_filter.mp hr
    have hr_mem : Membership.mem (projReps K k) r := hr1.1
    have hr_nz : Ne r (vecZero K.toFieldOps k) := projReps_ne_zero K hr_mem
    have hr_P : P r := of_decide_eq_true hr1.2
    have hbij : (Lnz.filter (fun v => decide (repOf v = r))).length = (nzElems K).length := by
      letI := K.decEq
      have hex_c : forall v, Membership.mem (Lnz.filter (fun v => decide (repOf v = r))) v ->
          exists c : F, Ne c K.zero /\ v = vecScale K.toFieldOps c r := by
        intro v hv
        have hf1 := List.mem_filter.mp hv
        have hf2 := List.mem_filter.mp hf1.1
        have hv_nz : Ne v (vecZero K.toFieldOps k) := by
          intro heq; have hbad := hf2.2; rw [decide_eq_true heq] at hbad; cases hbad
        have hreq : repOf v = r := of_decide_eq_true hf1.2
        have hp := (hrep_spec v hv_nz).2
        rw [hreq] at hp
        exact hp.2.2
      have hscale_inj : forall {c1 c2 : F}, vecScale K.toFieldOps c1 r = vecScale K.toFieldOps c2 r ->
          c1 = c2 := by
        intro c1 c2 hsc
        have hex_i : exists i : Fin k, Ne (r i) K.zero := by
          by_cases hall : forall i : Fin k, r i = K.zero
          . exact False.elim (hr_nz (funext hall))
          . by_cases hex : exists i : Fin k, Ne (r i) K.zero
            . exact hex
            . exact False.elim (hall (fun i => by
                by_cases hri : r i = K.zero
                . exact hri
                . exact False.elim (hex (Exists.intro i hri))))
        let (Exists.intro i hi) := hex_i
        have hci : K.mul c1 (r i) = K.mul c2 (r i) := congrFun hsc i
        exact field_mul_left_cancel K.toFieldOps hi
          ((K.mul_comm (r i) c1).trans (hci.trans (K.mul_comm c2 (r i))))
      let toC : (Fin k -> F) -> F := fun v =>
        if h : Membership.mem (Lnz.filter (fun v => decide (repOf v = r))) v then
          Classical.choose (hex_c v h)
        else K.zero
      refine list_length_eq_of_bij (Lnz.filter (fun v => decide (repOf v = r))) (nzElems K)
        (nodup_filter _ (nodup_filter _ (nodup_filter _ (nodup_allVecs K k))))
        (nodup_nzElems K) toC (fun c => vecScale K.toFieldOps c r) ?_ ?_ ?_ ?_
      . intro v hv
        dsimp only [toC]; simp only [hv, dite_true]
        exact (mem_nzElems_iff K _).mpr (Classical.choose_spec (hex_c v hv)).1
      . intro c hc
        have hc_nz : Ne c K.zero := (mem_nzElems_iff K c).mp hc
        have hv_nz : Ne (vecScale K.toFieldOps c r) (vecZero K.toFieldOps k) := by
          intro hz
          have h0 := hscale_inj (hz.trans (funext (fun i => (K.zero_mul (r i)).symm)))
          exact hc_nz h0
        have hv_P : P (vecScale K.toFieldOps c r) := (hscale c r hc_nz).mpr hr_P
        have hrep_eq : repOf (vecScale K.toFieldOps c r) = r := by
          let (And.intro hrm hp) := hrep_spec (vecScale K.toFieldOps c r) hv_nz
          have hp_r : ProjEquiv K.toFieldOps (vecScale K.toFieldOps c r) r :=
            And.intro hv_nz (And.intro hr_nz (Exists.intro c (And.intro hc_nz rfl)))
          exact projReps_projEquiv_eq K hrm hr_mem
            (projEquiv_trans K.toFieldOps (projEquiv_symm K.toFieldOps hp) hp_r)
        apply List.mem_filter.mpr
        refine And.intro (List.mem_filter.mpr (And.intro (List.mem_filter.mpr
          (And.intro (mem_allVecs K k _) (decide_eq_true hv_P))) ?_)) (decide_eq_true hrep_eq)
        rw [decide_eq_false hv_nz]; rfl
      . intro v hv
        dsimp only [toC]; simp only [hv, dite_true]
        exact (Classical.choose_spec (hex_c v hv)).2.symm
      . intro c hc
        have hc_nz : Ne c K.zero := (mem_nzElems_iff K c).mp hc
        have hv_nz : Ne (vecScale K.toFieldOps c r) (vecZero K.toFieldOps k) := by
          intro hz
          have h0 := hscale_inj (hz.trans (funext (fun i => (K.zero_mul (r i)).symm)))
          exact hc_nz h0
        have hv_P : P (vecScale K.toFieldOps c r) := (hscale c r hc_nz).mpr hr_P
        have hrep_eq : repOf (vecScale K.toFieldOps c r) = r := by
          let (And.intro hrm hp) := hrep_spec (vecScale K.toFieldOps c r) hv_nz
          have hp_r : ProjEquiv K.toFieldOps (vecScale K.toFieldOps c r) r :=
            And.intro hv_nz (And.intro hr_nz (Exists.intro c (And.intro hc_nz rfl)))
          exact projReps_projEquiv_eq K hrm hr_mem
            (projEquiv_trans K.toFieldOps (projEquiv_symm K.toFieldOps hp) hp_r)
        have hmem : Membership.mem (Lnz.filter (fun v => decide (repOf v = r))) (vecScale K.toFieldOps c r) := by
          apply List.mem_filter.mpr
          refine And.intro (List.mem_filter.mpr (And.intro (List.mem_filter.mpr
            (And.intro (mem_allVecs K k _) (decide_eq_true hv_P))) ?_)) (decide_eq_true hrep_eq)
          rw [decide_eq_false hv_nz]; rfl
        dsimp only [toC]; simp only [hmem, dite_true]
        exact hscale_inj (Classical.choose_spec (hex_c _ hmem)).2.symm
    have hnz := nzElems_length K
    omega
  have hLnz := list_length_eq_mul_of_const_fiber (K.elems.length - 1) repOf Y Lnz hYnd hmap hfib
  change Lall.length = 1 + (K.elems.length - 1) * Y.length
  omega

/-- Affine hyperplane cardinality: for `k >= 1`, any nonzero functional `w : Fin k -> F`, and any
target scalar `a : F`, exactly `q^(k - 1)` vectors `x` in `F_q^k` satisfy `vecDot K w x = a`. -/
theorem hyperplane_vec_count {F : Type} (K : FinField F) {k : Nat} (hk : 1 <= k)
    (w : Fin k -> F) (hw : Ne w (vecZero K.toFieldOps k)) (a : F) :
    letI := K.decEq
    ((allVecs K k).filter (fun x => decide (vecDot K.toFieldOps w x = a))).length =
      K.elems.length ^ (k - 1) := by
  letI := K.decEq
  cases k with
  | zero => omega
  | succ m =>
      have hex_j : exists j0 : Fin (m + 1), Ne (w j0) K.zero := by
        by_cases hall : forall j : Fin (m + 1), w j = K.zero
        . exact False.elim (hw (funext hall))
        . by_cases hex : exists j : Fin (m + 1), Ne (w j) K.zero
          . exact hex
          . exact False.elim (hall (fun j => by
              by_cases hj : w j = K.zero
              . exact hj
              . exact False.elim (hex (Exists.intro j hj))))
      let (Exists.intro j0 hj0) := hex_j
      let drop : (Fin (m + 1) -> F) -> (Fin m -> F) := fun x r => x (finSuccAbove j0 r)
      let lift : (Fin m -> F) -> (Fin (m + 1) -> F) := fun y i =>
        if hi : i = j0 then
          K.mul (K.inv (w j0))
            (K.sub a (sumFin K.toFieldOps m (fun r => K.mul (w (finSuccAbove j0 r)) (y r))))
        else
          y (Fin.mk (if i.val < j0.val then i.val else i.val - 1) (by
            have hnv : Ne i.val j0.val := fun h => hi (Fin.ext h)
            by_cases hlt : i.val < j0.val <;> simp only [hlt, ite_true, ite_false] <;> omega))
      have hdrop_lift : forall y, drop (lift y) = y := by
        intro y; funext r
        dsimp only [drop, lift]
        have hne : Ne (finSuccAbove j0 r) j0 := finSuccAbove_ne j0 r
        simp only [hne, dite_false]
        apply congrArg y
        apply Fin.ext
        dsimp only [finSuccAbove]
        by_cases hlt : r.val < j0.val
        . simp only [hlt, dite_true, ite_true]
        . have hnot : Not (r.val + 1 < j0.val) := by omega
          simp only [hlt, hnot, dite_false, ite_false]; omega
      have hlift_dot : forall y, vecDot K.toFieldOps w (lift y) = a := by
        intro y
        dsimp only [vecDot]
        rw [sumFin_succAbove K.toFieldOps j0]
        have hrest : sumFin K.toFieldOps m (fun r => K.mul (w (finSuccAbove j0 r)) (lift y (finSuccAbove j0 r))) =
            sumFin K.toFieldOps m (fun r => K.mul (w (finSuccAbove j0 r)) (y r)) := by
          apply sumFin_congr K.toFieldOps; intro r
          exact congrArg (K.mul (w (finSuccAbove j0 r))) (congrFun (hdrop_lift y) r)
        rw [hrest]
        dsimp only [lift]
        simp only [dite_true]
        rw [<- K.mul_assoc, K.mul_inv (w j0) hj0, K.one_mul, K.sub_add_cancel]
      have hlift_drop : forall x, vecDot K.toFieldOps w x = a -> lift (drop x) = x := by
        intro x hx
        funext i
        dsimp only [lift, drop]
        by_cases hi : i = j0
        . subst hi; simp only [dite_true]
          dsimp only [vecDot] at hx
          rw [sumFin_succAbove K.toFieldOps i] at hx
          have hsub : K.mul (w i) (x i) =
              K.sub a (sumFin K.toFieldOps m (fun r => K.mul (w (finSuccAbove i r)) (x (finSuccAbove i r)))) := by
            rw [<- hx]; dsimp only [FieldOps.sub]
            rw [K.add_assoc, K.add_neg, K.add_zero]
          rw [<- hsub, <- K.mul_assoc, K.inv_mul hj0, K.one_mul]
        . simp only [hi, dite_false]
          apply congrArg x
          apply Fin.ext
          dsimp only [finSuccAbove]
          have hnv : Ne i.val j0.val := fun h => hi (Fin.ext h)
          by_cases hlt : i.val < j0.val
          . simp only [hlt, ite_true, dite_true]
          . have hnot : Not (i.val - 1 < j0.val) := by omega
            simp only [hlt, hnot, ite_false, dite_false]; omega
      letI := decEqVec K.toFieldOps (m := m + 1)
      letI := decEqVec K.toFieldOps (m := m)
      have hbij := list_length_eq_of_bij
        ((allVecs K (m + 1)).filter (fun x => decide (vecDot K.toFieldOps w x = a)))
        (allVecs K m)
        (nodup_filter _ (nodup_allVecs K (m + 1))) (nodup_allVecs K m)
        drop lift
        (fun _ _ => mem_allVecs K m _)
        (fun y _ => List.mem_filter.mpr (And.intro (mem_allVecs K (m + 1) _) (decide_eq_true (hlift_dot y))))
        (fun x hx => hlift_drop x (of_decide_eq_true (List.mem_filter.mp hx).2))
        (fun y _ => hdrop_lift y)
      rw [hbij, allVecs_length]
      rfl

/-- Projective hyperplane cardinality: for `k >= 1` and nonzero `w : Fin k -> F`, the number of
points in `PG(k - 1, q)` orthogonal to `w` is `(q^(k - 1) - 1) / (q - 1)`. -/
theorem polarHyperplane_proj_count {F : Type} (K : FinField F) {k : Nat} (hk : 1 <= k)
    (w : Fin k -> F) (hw : Ne w (vecZero K.toFieldOps k)) :
    letI := K.decEq
    (K.elems.length - 1) * ((projReps K k).filter (fun r => decide (vecDot K.toFieldOps w r = K.zero))).length =
      K.elems.length ^ (k - 1) - 1 := by
  letI := K.decEq
  have h1 := vec_filter_eq_one_add_mul_proj_filter K (fun x => vecDot K.toFieldOps w x = K.zero)
    (vecDot_zero_right K.toFieldOps w)
    (fun c v hc => by
      rw [vecDot_scale_right]
      exact Iff.intro
        (fun h => (K.mul_eq_zero_iff c _).mp h |>.elim (fun hc0 => False.elim (hc hc0)) id)
        (fun h => by rw [h, K.mul_zero]))
  have h2 := hyperplane_vec_count K hk w hw K.zero
  have hpow : 1 <= K.elems.length ^ (k - 1) := Nat.one_le_pow _ _ (by have := finField_card_ge_two K; omega)
  omega

/-- Helper: counting indices in `List.finRange L.length` satisfying `p (L.get i)` equals
`(L.filter p).length`. -/
private theorem finRange_filter_get_length {alpha_T : Type} (L : List alpha_T)
    (p : alpha_T -> Bool) :
    ((List.finRange L.length).filter (fun i => p (L.get i))).length = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [List.length_cons]
      rw [List.finRange_succ, List.filter_cons, List.filter_cons]
      have hmap : ((List.finRange xs.length).map Fin.succ).filter
            (fun i : Fin (xs.length + 1) => p ((x :: xs).get i)) =
          ((List.finRange xs.length).filter (fun i => p (xs.get i))).map Fin.succ := by
        rw [List.filter_map]; rfl
      rw [hmap]
      have h0 : (x :: xs).get (0 : Fin (xs.length + 1)) = x := rfl
      rw [h0]
      cases hpx : p x with
      | false => simp only [Bool.false_eq_true, ite_false, List.length_map, ih]
      | true => simp only [ite_true, List.length_cons, List.length_map, ih]

/-- Corollary 4.9 (Grout 2010, `k >= 1`): Every graph `reducedGraph K B` in `g_k(F_q)` is regular
of degree `q^(k - 1)` (counting a loop as `+1`), and its complement `polarityGraph K B` is regular
of degree `(q^(k - 1) - 1) / (q - 1)`. -/
theorem corollary4_9_regular_degree {F : Type} (K : FinField F) {k : Nat} (hk : 1 <= k)
    (B : Mat F k k) (hsym : IsSymmetric B) (hinv : IsInvertible K.toFieldOps B)
    (v : Fin (projReps K k).length) :
    (reducedGraph K B hsym).deg v = K.elems.length ^ (k - 1) /\
    (K.elems.length - 1) * (polarityGraph K B hsym).deg v = K.elems.length ^ (k - 1) - 1 := by
  letI := K.decEq
  let u := (projReps K k).get v
  have hu_nz : Ne u (vecZero K.toFieldOps k) := projReps_ne_zero K (List.get_mem _ v)
  let w := matVecMul K.toFieldOps B u
  have hw_nz : Ne w (vecZero K.toFieldOps k) :=
    matVecMul_ne_zero_of_isInvertible K.toFieldOps hinv hu_nz
  have hpol_deg : (polarityGraph K B hsym).deg v =
      ((projReps K k).filter (fun r => decide (vecDot K.toFieldOps w r = K.zero))).length := by
    dsimp only [LoopedGraph.deg, polarityGraph]
    rw [<- finRange_filter_get_length (projReps K k) (fun r => decide (vecDot K.toFieldOps w r = K.zero))]
    congr 1
    apply List.filter_congr; intro i _
    rw [quadForm_eq_vecDot_matVecMul K.toFieldOps hsym u ((projReps K k).get i)]
  have hpol_cnt : (K.elems.length - 1) * (polarityGraph K B hsym).deg v =
      K.elems.length ^ (k - 1) - 1 := by
    rw [hpol_deg]
    exact polarHyperplane_proj_count K hk w hw_nz
  refine And.intro ?_ hpol_cnt
  have hsum : (reducedGraph K B hsym).deg v + (polarityGraph K B hsym).deg v = (projReps K k).length := by
    have h46 := (theorem4_6_complement_polarity_graph K hk B hsym).1
    rw [h46, Nat.add_comm]
    exact (polarityGraph K B hsym).deg_add_compl_deg v
  have hq2 := finField_card_ge_two K
  have hmul_sum : (K.elems.length - 1) * (reducedGraph K B hsym).deg v +
      (K.elems.length - 1) * (polarityGraph K B hsym).deg v =
      K.elems.length ^ k - 1 := by
    rw [<- Nat.mul_add, hsum, projReps_length_mul K k]
  rw [hpol_cnt] at hmul_sum
  have hpow_eq : K.elems.length ^ k = K.elems.length * K.elems.length ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv => lhs; rw [hk', Nat.pow_succ, Nat.mul_comm]
  have hpow1 : 1 <= K.elems.length ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have hdiff : (K.elems.length - 1) * K.elems.length ^ (k - 1) + (K.elems.length ^ (k - 1) - 1) =
      K.elems.length ^ k - 1 := by
    have h1 := Nat.add_mul (K.elems.length - 1) 1 (K.elems.length ^ (k - 1))
    rw [Nat.one_mul, show K.elems.length - 1 + 1 = K.elems.length by omega] at h1
    rw [hpow_eq, h1]; omega
  have hmul_eq : (K.elems.length - 1) * (reducedGraph K B hsym).deg v =
      (K.elems.length - 1) * K.elems.length ^ (k - 1) := by omega
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < K.elems.length - 1) hmul_eq

/-! ## Section 2: Characteristic-2 Absolute Points (Theorem 4.10) -/

/-- In characteristic 2, any symmetric quadratic form reduces to its diagonal terms:
`x^t B x = sum_i B_{ii} * x_i^2`. -/
theorem quadForm_self_char2 {F : Type} (K : FieldOps F) (h2 : IsCharTwo K) {k : Nat}
    {B : Mat F k k} (hsym : IsSymmetric B) (x : Fin k -> F) :
    quadForm K B x x = sumFin K k (fun i => K.mul (B i i) (K.mul (x i) (x i))) := by
  let foff : Fin k -> Fin k -> F := fun i j =>
    if i = j then K.zero else K.mul (x i) (K.mul (B i j) (x j))
  have hskew : sumFin K k (fun i => sumFin K k (fun j => foff i j)) = K.zero := by
    apply sumFin_skew_eq_zero K k foff
    . intro i; dsimp only [foff]; simp only [ite_true]
    . intro i j; dsimp only [foff]
      rw [charTwo_neg K h2]
      by_cases h : i = j
      . subst h; simp only [ite_true]
      . have h' : Ne j i := Ne.symm h
        simp only [h, h', ite_false]
        rw [hsym i j, <- K.mul_assoc (x i), K.mul_comm (x i) (B j i), K.mul_assoc,
          K.mul_comm (x i) (x j), <- K.mul_assoc, K.mul_comm (B j i) (x j), K.mul_assoc]
  have hsplit : quadForm K B x x =
      K.add (sumFin K k (fun i => K.mul (B i i) (K.mul (x i) (x i))))
        (sumFin K k (fun i => sumFin K k (fun j => foff i j))) := by
    dsimp only [quadForm]
    rw [<- sumFin_add]
    apply sumFin_congr K; intro i
    have hdiag_i : K.mul (B i i) (K.mul (x i) (x i)) =
        sumFin K k (fun j => if i = j then K.mul (x i) (K.mul (B i j) (x j)) else K.zero) := by
      have hs := sumFin_single K i (fun j => if i = j then K.mul (x i) (K.mul (B i j) (x j)) else K.zero)
        (fun j hji => by have hij : Ne i j := Ne.symm hji; simp only [hij, ite_false])
      rw [hs]; simp only [ite_true]
      rw [<- K.mul_assoc (x i), K.mul_comm (x i) (B i i), K.mul_assoc]
    rw [hdiag_i, <- sumFin_add]
    apply sumFin_congr K; intro j
    dsimp only [foff]
    by_cases h : i = j
    . simp only [h, ite_true, K.add_zero]
    . simp only [h, ite_false, K.zero_add]
  rw [hsplit, hskew, K.add_zero]

/-- Helper: in characteristic 2, squaring distributes over `sumFin`. -/
private theorem sumFin_sq_char2 {F : Type} (K : FieldOps F) (h2 : IsCharTwo K) :
    forall (k : Nat) (f : Fin k -> F),
      K.mul (sumFin K k f) (sumFin K k f) = sumFin K k (fun i => K.mul (f i) (f i))
  | 0, _ => K.zero_mul K.zero
  | k + 1, f => by
      rw [sumFin_succ, sumFin_succ]
      let a := f (Fin.mk 0 (Nat.succ_pos k))
      let s := sumFin K k (fun i => f i.succ)
      have hsq : K.mul (K.add a s) (K.add a s) = K.add (K.mul a a) (K.mul s s) := by
        rw [K.left_distrib, K.right_distrib, K.right_distrib, K.mul_comm s a,
          K.add_assoc (K.mul a a), <- K.add_assoc (K.mul a s) (K.mul a s),
          charTwo_add_self K h2, K.zero_add]
      rw [hsq, sumFin_sq_char2 K h2 k (fun i => f i.succ)]

/-- Theorem 4.10 (pseudo-polarity case, `k >= 1`): In characteristic 2, if a symmetric matrix `B`
has at least one nonzero diagonal entry (in particular `B = I_k`), then `reducedGraph K B` has
`(q^(k - 1) - 1) / (q - 1)` nonlooped vertices. -/
theorem theorem4_10_char2_pseudo_polarity {F : Type} (K : FinField F)
    (h2 : IsCharTwo K.toFieldOps) {k : Nat} (hk : 1 <= k)
    (B : Mat F k k) (hsym : IsSymmetric B)
    (hdiag : exists i0 : Fin k, Ne (B i0 i0) K.zero) :
    (K.elems.length - 1) * (reducedGraph K B hsym).nonloopedCount = K.elems.length ^ (k - 1) - 1 /\
    (reducedGraph K B hsym).nonloopedCount = (K.elems.length ^ (k - 1) - 1) / (K.elems.length - 1) := by
  letI := K.decEq
  let s : Fin k -> F := fun i => Classical.choose (lemma3_3_char2_finField_square K h2 (B i i))
  have hs_sq : forall i : Fin k, K.mul (s i) (s i) = B i i :=
    fun i => Classical.choose_spec (lemma3_3_char2_finField_square K h2 (B i i))
  have hs_nz : Ne s (vecZero K.toFieldOps k) := by
    let (Exists.intro i0 hi0) := hdiag
    intro hsz
    have hsi0 : s i0 = K.zero := congrFun hsz i0
    have h0 := hs_sq i0
    rw [hsi0, K.zero_mul] at h0
    exact hi0 h0.symm
  have hquad_iff : forall x : Fin k -> F,
      quadForm K.toFieldOps B x x = K.zero <-> vecDot K.toFieldOps s x = K.zero := by
    intro x
    rw [quadForm_self_char2 K.toFieldOps h2 hsym x]
    have hsq : sumFin K.toFieldOps k (fun i => K.mul (B i i) (K.mul (x i) (x i))) =
        K.mul (vecDot K.toFieldOps s x) (vecDot K.toFieldOps s x) := by
      dsimp only [vecDot]
      rw [sumFin_sq_char2 K.toFieldOps h2 k (fun i => K.mul (s i) (x i))]
      apply sumFin_congr K.toFieldOps; intro i
      rw [<- hs_sq i, K.mul_assoc (s i) (s i), <- K.mul_assoc (s i) (x i) (x i),
        K.mul_comm (s i) (x i), K.mul_assoc (x i) (s i) (x i), <- K.mul_assoc (s i) (x i),
        K.mul_comm (s i) (x i), K.mul_assoc (x i) (s i), K.mul_comm (x i) (s i)]
    rw [hsq]
    exact Iff.intro
      (fun h => (K.mul_eq_zero_iff _ _).mp h |>.elim id id)
      (fun h => by rw [h, K.zero_mul])
  have hnl_eq : (reducedGraph K B hsym).nonloopedCount =
      ((projReps K k).filter (fun r => decide (vecDot K.toFieldOps s r = K.zero))).length := by
    dsimp only [LoopedGraph.nonloopedCount]
    rw [<- finRange_filter_get_length (projReps K k) (fun r => decide (vecDot K.toFieldOps s r = K.zero))]
    congr 1
    apply List.filter_congr; intro i _
    have h46 := (theorem4_6_complement_polarity_graph K hk B hsym).2.2 i
    by_cases hdot : vecDot K.toFieldOps s ((projReps K k).get i) = K.zero
    . have habs : IsAbsolute K.toFieldOps B ((projReps K k).get i) := (hquad_iff _).mpr hdot
      rw [h46.mpr habs, decide_eq_true hdot]; rfl
    . have hnabs : Not (IsAbsolute K.toFieldOps B ((projReps K k).get i)) :=
        fun h => hdot ((hquad_iff _).mp h)
      cases hl : (reducedGraph K B hsym).hasLoop i with
      | false => exact False.elim (hnabs (h46.mp hl))
      | true => rw [decide_eq_false hdot]; rfl
  have hmul : (K.elems.length - 1) * (reducedGraph K B hsym).nonloopedCount =
      K.elems.length ^ (k - 1) - 1 := by
    rw [hnl_eq]
    exact polarHyperplane_proj_count K hk s hs_nz
  have hq2 := finField_card_ge_two K
  exact And.intro hmul (by rw [<- hmul, Nat.mul_div_cancel_left _ (by omega)])

/-- Theorem 4.10 (null-polarity case, `k >= 1`): In characteristic 2, if a symmetric matrix `B` has
zero diagonal (in particular `blockHMat K m`), then every vertex of `reducedGraph K B` is
nonlooped. -/
theorem theorem4_10_char2_null_polarity {F : Type} (K : FinField F)
    (h2 : IsCharTwo K.toFieldOps) {k : Nat} (hk : 1 <= k)
    (B : Mat F k k) (hsym : IsSymmetric B)
    (hzero : forall i : Fin k, B i i = K.zero) :
    (reducedGraph K B hsym).nonloopedCount = (projReps K k).length /\
    (reducedGraph K B hsym).loopedCount = 0 := by
  have hall : forall i : Fin (projReps K k).length, (reducedGraph K B hsym).hasLoop i = false := by
    intro i
    apply (theorem4_6_complement_polarity_graph K hk B hsym).2.2 i |>.mpr
    dsimp only [IsAbsolute, IsConjugate]
    rw [quadForm_self_char2 K.toFieldOps h2 hsym]
    exact sumFin_eq_zero K.toFieldOps k _ (fun j => by rw [hzero j, K.zero_mul])
  have hnl : (reducedGraph K B hsym).nonloopedCount = (projReps K k).length := by
    dsimp only [LoopedGraph.nonloopedCount]
    have hfilt : (List.finRange (projReps K k).length).filter
        (fun i => !((reducedGraph K B hsym).hasLoop i)) =
        List.finRange (projReps K k).length := by
      have haux : forall L : List (Fin (projReps K k).length),
          L.filter (fun i => !((reducedGraph K B hsym).hasLoop i)) = L := by
        intro L
        induction L with
        | nil => rfl
        | cons x xs ih =>
            dsimp only [List.filter]
            rw [hall x]; exact congrArg (List.cons x) ih
      exact haux _
    rw [hfilt, List.length_finRange]
  have hsum := (reducedGraph K B hsym).loopedCount_add_nonloopedCount
  exact And.intro hnl (by omega)

/-- Theorem 4.10 (Grout 2010, complete summary for characteristic 2, `k >= 1`): `reducedGraph` of
`I_k` has `(q^(k - 1) - 1) / (q - 1)` nonlooped vertices, and for even `k = 2m` (`m >= 1`) the
additional graph `reducedGraph` of `blockHMat K m` has all `(q^(2m) - 1) / (q - 1)` vertices
nonlooped. -/
theorem theorem4_10_char2_nonlooped_count {F : Type} (K : FinField F)
    (h2 : IsCharTwo K.toFieldOps) :
    (forall k : Nat, 1 <= k ->
      (K.elems.length - 1) * (reducedGraph K (matId K.toFieldOps k) (isSymmetric_id K.toFieldOps k)).nonloopedCount =
        K.elems.length ^ (k - 1) - 1 /\
      (reducedGraph K (matId K.toFieldOps k) (isSymmetric_id K.toFieldOps k)).nonloopedCount =
        (K.elems.length ^ (k - 1) - 1) / (K.elems.length - 1)) /\
    (forall m : Nat, 1 <= m ->
      (reducedGraph K (blockHMat K.toFieldOps m) (isSymmetric_blockHMat K.toFieldOps m)).nonloopedCount =
        (projReps K (2 * m)).length /\
      (reducedGraph K (blockHMat K.toFieldOps m) (isSymmetric_blockHMat K.toFieldOps m)).loopedCount = 0) := by
  refine And.intro ?_ ?_
  . intro k hk
    refine theorem4_10_char2_pseudo_polarity K h2 hk (matId K.toFieldOps k)
      (isSymmetric_id K.toFieldOps k) ?_
    refine Exists.intro (Fin.mk 0 (by omega)) ?_
    dsimp only [matId]; simp only [ite_true]; exact Ne.symm K.zero_ne_one
  . intro m hm
    exact theorem4_10_char2_null_polarity K h2 (by omega) (blockHMat K.toFieldOps m)
      (isSymmetric_blockHMat K.toFieldOps m) (blockHMat_diag_zero K.toFieldOps m)

/-! ## Section 3: Inline Zero-Black-Box Odd-Characteristic Absolute Points (Theorem 4.11 & Cor 4.12) -/

/-- Number of affine vectors `v` in `F_q^k` satisfying `v^t B v = a`. -/
def solCount {F : Type} (K : FinField F) {k : Nat} (B : Mat F k k) (a : F) : Nat :=
  letI := K.decEq
  ((allVecs K k).filter (fun v => decide (quadForm K.toFieldOps B v v = a))).length

/-- Affine zero-solution count relates to the nonlooped vertex count of `reducedGraph K B` by
`solCount K B 0 = 1 + (q - 1) * nonloopedCount`. -/
theorem solCount_zero_eq_one_add_mul_nonloopedCount {F : Type} (K : FinField F) {k : Nat}
    (hk : 1 <= k) (B : Mat F k k) (hsym : IsSymmetric B) :
    solCount K B K.zero = 1 + (K.elems.length - 1) * (reducedGraph K B hsym).nonloopedCount := by
  letI := K.decEq
  dsimp only [solCount]
  have h1 := vec_filter_eq_one_add_mul_proj_filter K
    (fun v => quadForm K.toFieldOps B v v = K.zero)
    (quadForm_zero_left K.toFieldOps B _)
    (fun c v hc => by
      rw [quadForm_scale_left, quadForm_scale_right]
      have hcc : Ne (K.mul c c) K.zero := K.mul_ne_zero hc hc
      rw [<- K.mul_assoc]
      exact Iff.intro
        (fun h => (K.mul_eq_zero_iff _ _).mp h |>.elim (fun hz => False.elim (hcc hz)) id)
        (fun h => by rw [h, K.mul_zero]))
  rw [h1]
  congr 2
  dsimp only [LoopedGraph.nonloopedCount]
  rw [<- finRange_filter_get_length (projReps K k) (fun r => decide (quadForm K.toFieldOps B r r = K.zero))]
  congr 1
  apply List.filter_congr; intro i _
  have h46 := (theorem4_6_complement_polarity_graph K hk B hsym).2.2 i
  by_cases hz : quadForm K.toFieldOps B ((projReps K k).get i) ((projReps K k).get i) = K.zero
  . rw [h46.mpr hz, decide_eq_true hz]; rfl
  . cases hl : (reducedGraph K B hsym).hasLoop i with
    | false => exact False.elim (hz (h46.mp hl))
    | true => rw [decide_eq_false hz]; rfl

/-- Congruent matrices have identical affine quadratic-form solution counts for every target `a`. -/
theorem solCount_congr_eq {F : Type} (K : FinField F) {k : Nat}
    {B1 B2 : Mat F k k} (hc : IsCongruent K.toFieldOps B1 B2) (a : F) :
    solCount K B1 a = solCount K B2 a := by
  letI := K.decEq
  letI := decEqVec K.toFieldOps (m := k)
  let (Exists.intro C (And.intro (Exists.intro Cinv (And.intro hCCinv hCinvC)) hEq)) := hc
  dsimp only [solCount]
  symm
  refine list_length_eq_of_bij
    ((allVecs K k).filter (fun v => decide (quadForm K.toFieldOps B2 v v = a)))
    ((allVecs K k).filter (fun v => decide (quadForm K.toFieldOps B1 v v = a)))
    (nodup_filter _ (nodup_allVecs K k)) (nodup_filter _ (nodup_allVecs K k))
    (matVecMul K.toFieldOps C) (matVecMul K.toFieldOps Cinv) ?_ ?_ ?_ ?_
  . intro v hv
    have hq : quadForm K.toFieldOps B2 v v = a := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [hEq, quadForm_congr] at hq
    exact List.mem_filter.mpr (And.intro (mem_allVecs K k _) (decide_eq_true hq))
  . intro w hw
    have hq : quadForm K.toFieldOps B1 w w = a := of_decide_eq_true (List.mem_filter.mp hw).2
    have hq2 : quadForm K.toFieldOps B2 (matVecMul K.toFieldOps Cinv w) (matVecMul K.toFieldOps Cinv w) = a := by
      rw [hEq, quadForm_congr, <- matVecMul_mul, hCCinv, matVecMul_id]; exact hq
    exact List.mem_filter.mpr (And.intro (mem_allVecs K k _) (decide_eq_true hq2))
  . intro v _; rw [<- matVecMul_mul, hCinvC, matVecMul_id]
  . intro w _; rw [<- matVecMul_mul, hCCinv, matVecMul_id]

/-- Projectively congruent matrices have identical affine zero-solution counts. -/
theorem solCount_projCongr_zero_eq {F : Type} (K : FinField F) {k : Nat}
    {B1 B2 : Mat F k k} (hp : IsProjCongruent K.toFieldOps B1 B2) :
    solCount K B1 K.zero = solCount K B2 K.zero := by
  letI := K.decEq
  let (Exists.intro d (Exists.intro C (And.intro hd (And.intro hC hEq)))) := hp
  have hc : IsCongruent K.toFieldOps B1 (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B1 C)) :=
    Exists.intro C (And.intro hC rfl)
  rw [solCount_congr_eq K hc K.zero, hEq]
  dsimp only [solCount]
  congr 1
  apply List.filter_congr; intro v _
  have hsc : quadForm K.toFieldOps
      (matScale K.toFieldOps d (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B1 C))) v v =
      K.mul d (quadForm K.toFieldOps (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B1 C)) v v) := by
    dsimp only [quadForm, matScale]
    rw [sumFin_mul_left]
    apply sumFin_congr K.toFieldOps; intro i
    rw [sumFin_mul_left]
    apply sumFin_congr K.toFieldOps; intro j
    rw [K.mul_assoc d, <- K.mul_assoc (v i) d, K.mul_comm (v i) d, K.mul_assoc d]
  rw [hsc]
  by_cases hq : quadForm K.toFieldOps (matMul K.toFieldOps (matTranspose C) (matMul K.toFieldOps B1 C)) v v = K.zero
  . rw [hq, K.mul_zero]
  . have hmul : Ne (K.mul d _) K.zero := K.mul_ne_zero hd hq
    rw [decide_eq_false hq, decide_eq_false hmul]

/-- Helper: `solCount` is invariant under `matCast`. -/
private theorem solCount_matCast {F : Type} (K : FinField F) {m n : Nat} (h : m = n)
    (B : Mat F m m) (a : F) : solCount K (matCast h B) a = solCount K B a := by
  subst h; rfl

/-- Determinant step for prepending a `2 x 2` hyperbolic plane `blockH`:
`matDet K (matBlockDiag K (blockH K) B) = -(matDet K B)`. -/
theorem matDet_blockDiag_blockH {F : Type} (K : FieldOps F) {k : Nat} (B : Mat F k k) :
    matDet K (matBlockDiag K (blockH K) B) = K.neg (matDet K B) := by
  let M : Mat F (2 + k) (2 + k) := matBlockDiag K (blockH K) B
  have h2k : 2 + k = (k + 1) + 1 := by omega
  let M' : Mat F ((k + 1) + 1) ((k + 1) + 1) := matCast h2k M
  have hdet_eq : matDet K M = matDet K M' := (matDet_matCast K h2k M).symm
  rw [hdet_eq]
  change sumFin K ((k + 1) + 1) (fun i =>
    K.mul (signPow K i.val)
      (K.mul (M' i (Fin.mk 0 (Nat.succ_pos _)))
        (matDet K (matMinor M' i (Fin.mk 0 (Nat.succ_pos _)))))) = K.neg (matDet K B)
  let i1 : Fin ((k + 1) + 1) := Fin.mk 1 (by omega)
  have hsingle1 := sumFin_single K i1
    (fun i => K.mul (signPow K i.val)
      (K.mul (M' i (Fin.mk 0 (Nat.succ_pos _)))
        (matDet K (matMinor M' i (Fin.mk 0 (Nat.succ_pos _))))))
    (fun i hi => by
      have h0 : M' i (Fin.mk 0 (Nat.succ_pos _)) = K.zero := by
        dsimp only [M', matCast, M, matBlockDiag, blockH]
        have hlt0 : (0 : Nat) < 2 := by omega
        by_cases hlti : i.val < 2
        . simp only [hlti, hlt0, dite_true]
          have hi0 : i.val = 0 := by
            have hnv : Ne i.val 1 := fun h => hi (Fin.ext h)
            omega
          have heq : (Fin.mk i.val hlti : Fin 2) = Fin.mk 0 hlt0 := Fin.ext hi0
          simp only [heq, ite_true]
        . simp only [hlti, hlt0, dite_true, dite_false]
      rw [h0, K.zero_mul, K.mul_zero])
  rw [hsingle1]
  have hM10 : M' i1 (Fin.mk 0 (Nat.succ_pos _)) = K.one := by
    dsimp only [M', matCast, M, matBlockDiag, blockH, i1]
    have hlt1 : (1 : Nat) < 2 := by omega
    have hlt0 : (0 : Nat) < 2 := by omega
    simp only [hlt1, hlt0, dite_true]
    have hne : Ne (Fin.mk 1 hlt1 : Fin 2) (Fin.mk 0 hlt0) := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [hne, ite_false]
  have hsign1 : signPow K i1.val = K.neg K.one := rfl
  rw [hM10, hsign1, K.one_mul, K.neg_mul, K.one_mul]
  apply congrArg K.neg
  let N : Mat F (k + 1) (k + 1) := matMinor M' i1 (Fin.mk 0 (Nat.succ_pos _))
  change sumFin K (k + 1) (fun i =>
    K.mul (signPow K i.val)
      (K.mul (N i (Fin.mk 0 (Nat.succ_pos _)))
        (matDet K (matMinor N i (Fin.mk 0 (Nat.succ_pos _)))))) = matDet K B
  let j0 : Fin (k + 1) := Fin.mk 0 (Nat.succ_pos k)
  have hsingle2 := sumFin_single K j0
    (fun i => K.mul (signPow K i.val)
      (K.mul (N i j0) (matDet K (matMinor N i j0))))
    (fun i hi => by
      have h0 : N i j0 = K.zero := by
        dsimp only [N, matMinor, submatrix, finSuccAbove, M', matCast, M, matBlockDiag, i1, j0]
        have hnot_j : Not ((0 : Nat) < 0) := Nat.lt_irrefl 0
        have hnot_i : Not (i.val < 1) := by
          have hnv : Ne i.val 0 := fun h => hi (Fin.ext h)
          omega
        simp only [hnot_j, hnot_i, dite_false]
        have hnot_2 : Not (i.val + 1 < 2) := by
          have hnv : Ne i.val 0 := fun h => hi (Fin.ext h)
          omega
        have hlt_1 : (0 + 1 : Nat) < 2 := by omega
        simp only [hnot_2, hlt_1, dite_true, dite_false]
      rw [h0, K.zero_mul, K.mul_zero])
  rw [hsingle2]
  have hN00 : N j0 j0 = K.one := by
    dsimp only [N, matMinor, submatrix, finSuccAbove, M', matCast, M, matBlockDiag, blockH, i1, j0]
    have hlt_01 : (0 : Nat) < 1 := by omega
    have hnot_00 : Not ((0 : Nat) < 0) := Nat.lt_irrefl 0
    simp only [hlt_01, hnot_00, dite_true, dite_false]
    have hlt0 : (0 : Nat) < 2 := by omega
    have hlt1 : (0 + 1 : Nat) < 2 := by omega
    simp only [hlt0, hlt1, dite_true]
    have hne : Ne (Fin.mk 0 hlt0 : Fin 2) (Fin.mk (0 + 1) hlt1) := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [hne, ite_false]
  have hsign0 : signPow K j0.val = K.one := rfl
  rw [hN00, hsign0, K.one_mul, K.one_mul]
  have hminor_eq : matMinor N j0 j0 = B := by
    funext r c
    dsimp only [matMinor, submatrix, finSuccAbove, N, M', matCast, M, matBlockDiag, i1, j0]
    have hnot_r : Not (r.val < 0) := by omega
    have hnot_c : Not (c.val < 0) := by omega
    simp only [hnot_r, hnot_c, dite_false]
    have hnot_r1 : Not (r.val + 1 < 1) := by omega
    have hnot_c1 : Not (c.val + 1 < 0) := by omega
    simp only [hnot_r1, hnot_c1, dite_false]
    have hnot_r2 : Not (r.val + 1 + 1 < 2) := by omega
    have hnot_c2 : Not (c.val + 1 + 1 < 2) := by omega
    simp only [hnot_r2, hnot_c2, dite_false]
    have hr : (Fin.mk (r.val + 1 + 1 - 2) (by omega) : Fin k) = r := Fin.ext (by dsimp only; omega)
    have hc : (Fin.mk (c.val + 1 + 1 - 2) (by omega) : Fin k) = c := Fin.ext (by dsimp only; omega)
    rw [hr, hc]
  rw [hminor_eq]

/-- `blockHMat K (m + 1)` also equals `matBlockDiag K (blockH K) (blockHMat K m)` up to dimension
cast `2 + 2 * m = 2 * (m + 1)`. -/
theorem blockHMat_succ_left {F : Type} (K : FieldOps F) (m : Nat) :
    blockHMat K (m + 1) =
      matCast (show 2 + 2 * m = 2 * (m + 1) by omega) (matBlockDiag K (blockH K) (blockHMat K m)) := by
  funext i j
  dsimp only [blockHMat, matCast, matBlockDiag, blockH]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp only [hi, hj, dite_true, dite_false]
  . by_cases heq : (Fin.mk i.val hi : Fin 2) = Fin.mk j.val hj
    . have hv := congrArg Fin.val heq; dsimp only at hv
      have hL : (if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero) = K.zero := by
        split
        . rename_i h; omega
        . rfl
      rw [hL]; simp only [heq, ite_true]
    . have hnv : Ne i.val j.val := fun h => heq (Fin.ext h)
      have hL : (if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero) = K.one := by
        split
        . rfl
        . rename_i h; exfalso; apply h; omega
      rw [hL]; simp only [heq, ite_false]
  . split
    . rename_i h; omega
    . rfl
  . split
    . rename_i h; omega
    . rfl
  . by_cases hcond : i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2)
    . have hcond' : (i.val - 2) / 2 = (j.val - 2) / 2 /\ Ne ((i.val - 2) % 2) ((j.val - 2) % 2) := by
        omega
      have hL : (if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero) = K.one := by
        split; rfl; contradiction
      have hR : (if (i.val - 2) / 2 = (j.val - 2) / 2 /\ Ne ((i.val - 2) % 2) ((j.val - 2) % 2)
          then K.one else K.zero) = K.one := by
        split; rfl; contradiction
      rw [hL, hR]
    . have hcond' : Not ((i.val - 2) / 2 = (j.val - 2) / 2 /\ Ne ((i.val - 2) % 2) ((j.val - 2) % 2)) := by
        intro hc; apply hcond; omega
      have hL : (if i.val / 2 = j.val / 2 /\ Ne (i.val % 2) (j.val % 2) then K.one else K.zero) = K.zero := by
        split; contradiction; rfl
      have hR : (if (i.val - 2) / 2 = (j.val - 2) / 2 /\ Ne ((i.val - 2) % 2) ((j.val - 2) % 2)
          then K.one else K.zero) = K.zero := by
        split; contradiction; rfl
      rw [hL, hR]

/-- Determinant of `blockHMat K m` is `(-1)^m`. -/
theorem matDet_blockHMat {F : Type} (K : FieldOps F) :
    forall m : Nat, matDet K (blockHMat K m) = signPow K m
  | 0 => rfl
  | m + 1 => by
      rw [blockHMat_succ_left K m, matDet_matCast, matDet_blockDiag_blockH,
        matDet_blockHMat K m, signPow_succ]

/-- Helper: splitting `quadForm K (matBlockDiag K (blockH K) B) v v` into head `(v 0, v 1)` and
tail `w : Fin k -> F`. -/
private theorem quadForm_blockDiag_blockH {F : Type} (K : FieldOps F) {k : Nat}
    (B : Mat F k k) (v : Fin (2 + k) -> F) :
    quadForm K (matBlockDiag K (blockH K) B) v v =
      K.add (K.mul (K.add K.one K.one)
          (K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 1 (by omega)))))
        (quadForm K B (fun i => v (Fin.mk (2 + i.val) (by omega)))
          (fun i => v (Fin.mk (2 + i.val) (by omega)))) := by
  dsimp only [quadForm]
  rw [sumFin_add_split K 2 k]
  have h1 : sumFin K 2 (fun i => sumFin K (2 + k) (fun j =>
      K.mul (v (Fin.mk i.val (by omega)))
        (K.mul (matBlockDiag K (blockH K) B (Fin.mk i.val (by omega)) j) (v j)))) =
      K.mul (K.add K.one K.one) (K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 1 (by omega)))) := by
    have hinner : forall i : Fin 2,
        sumFin K (2 + k) (fun j =>
          K.mul (v (Fin.mk i.val (by omega)))
            (K.mul (matBlockDiag K (blockH K) B (Fin.mk i.val (by omega)) j) (v j))) =
        sumFin K 2 (fun j =>
          K.mul (v (Fin.mk i.val (by omega)))
            (K.mul (blockH K i j) (v (Fin.mk j.val (by omega))))) := by
      intro i
      rw [sumFin_add_split K 2 k]
      have htr : sumFin K k (fun j =>
          K.mul (v (Fin.mk i.val (by omega)))
            (K.mul (matBlockDiag K (blockH K) B (Fin.mk i.val (by omega))
              (Fin.mk (2 + j.val) (by omega))) (v (Fin.mk (2 + j.val) (by omega))))) = K.zero := by
        apply sumFin_eq_zero K; intro j
        dsimp only [matBlockDiag]
        have hi : i.val < 2 := i.isLt
        have hj : Not (2 + j.val < 2) := by omega
        simp only [hi, hj, dite_true, dite_false, K.zero_mul, K.mul_zero]
      rw [htr, K.add_zero]
      apply sumFin_congr K; intro j
      dsimp only [matBlockDiag]
      have hi : i.val < 2 := i.isLt
      have hj : j.val < 2 := j.isLt
      simp only [hi, hj, dite_true, Fin.eta]
    rw [sumFin_congr K hinner]
    rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero, K.add_zero]
    rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero, K.add_zero]
    rw [sumFin_succ K 1, sumFin_succ K 0, sumFin_zero, K.add_zero]
    have h00 : blockH K (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)) = K.zero := by
      dsimp only [blockH]; simp only [ite_true]
    have h11 : blockH K (Fin.mk 0 (by omega)).succ (Fin.mk 0 (by omega)).succ = K.zero := by
      dsimp only [blockH]; simp only [ite_true]
    have h01 : blockH K (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega)).succ = K.one := by
      dsimp only [blockH, Fin.succ]
      have hne : Ne (Fin.mk 0 (by omega) : Fin 2) (Fin.mk 1 (by omega)) := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [hne, ite_false]
    have h10 : blockH K (Fin.mk 0 (by omega)).succ (Fin.mk 0 (by omega)) = K.one := by
      dsimp only [blockH, Fin.succ]
      have hne : Ne (Fin.mk 1 (by omega) : Fin 2) (Fin.mk 0 (by omega)) := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [hne, ite_false]
    rw [h00, h01, h10, h11, K.zero_mul, K.mul_zero, K.zero_add, K.zero_mul, K.mul_zero, K.add_zero,
      K.one_mul, K.one_mul]
    have hcomm : K.mul (v (Fin.mk 1 (by omega))) (v (Fin.mk 0 (by omega))) =
        K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 1 (by omega))) := K.mul_comm _ _
    change K.add (K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 1 (by omega))))
        (K.mul (v (Fin.mk 1 (by omega))) (v (Fin.mk 0 (by omega)))) =
      K.mul (K.add K.one K.one) (K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 1 (by omega))))
    rw [hcomm, K.right_distrib, K.one_mul]
  have h2 : sumFin K k (fun i => sumFin K (2 + k) (fun j =>
      K.mul (v (Fin.mk (2 + i.val) (by omega)))
        (K.mul (matBlockDiag K (blockH K) B (Fin.mk (2 + i.val) (by omega)) j) (v j)))) =
      sumFin K k (fun i => sumFin K k (fun j =>
        K.mul (v (Fin.mk (2 + i.val) (by omega)))
          (K.mul (B i j) (v (Fin.mk (2 + j.val) (by omega)))))) := by
    apply sumFin_congr K; intro i
    rw [sumFin_add_split K 2 k]
    have hbl : sumFin K 2 (fun j =>
        K.mul (v (Fin.mk (2 + i.val) (by omega)))
          (K.mul (matBlockDiag K (blockH K) B (Fin.mk (2 + i.val) (by omega))
            (Fin.mk j.val (by omega))) (v (Fin.mk j.val (by omega))))) = K.zero := by
      apply sumFin_eq_zero K; intro j
      dsimp only [matBlockDiag]
      have hi : Not (2 + i.val < 2) := by omega
      have hj : j.val < 2 := j.isLt
      simp only [hi, hj, dite_true, dite_false, K.zero_mul, K.mul_zero]
    rw [hbl, K.zero_add]
    apply sumFin_congr K; intro j
    dsimp only [matBlockDiag]
    have hi : Not (2 + i.val < 2) := by omega
    have hj : Not (2 + j.val < 2) := by omega
    simp only [hi, hj, dite_false]
    have hbi : B (Fin.mk (2 + i.val - 2) (by omega)) (Fin.mk (2 + j.val - 2) (by omega)) = B i j := by
      have hi' : (Fin.mk (2 + i.val - 2) (by omega) : Fin k) = i := Fin.ext (by dsimp only; omega)
      have hj' : (Fin.mk (2 + j.val - 2) (by omega) : Fin k) = j := Fin.ext (by dsimp only; omega)
      rw [hi', hj']
    rw [hbi]
  rw [h1, h2]

/-- Helper: product of two duplicate-free lists as a duplicate-free list of pairs. -/
private def listProd {alpha_T beta_T : Type} (xs : List alpha_T) (ys : List beta_T) :
    List (Prod alpha_T beta_T) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

private theorem listProd_length {alpha_T beta_T : Type} (xs : List alpha_T) (ys : List beta_T) :
    (listProd xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [listProd]
  | cons x tx ih =>
      dsimp only [listProd] at ih |-
      rw [List.flatMap_cons, List.length_append, List.length_map, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem mem_listProd_iff {alpha_T beta_T : Type} {xs : List alpha_T} {ys : List beta_T}
    {p : Prod alpha_T beta_T} :
    Membership.mem (listProd xs ys) p <-> Membership.mem xs p.1 /\ Membership.mem ys p.2 := by
  dsimp only [listProd]
  rw [List.mem_flatMap]
  constructor
  . intro (Exists.intro x (And.intro hx hpm))
    let (Exists.intro y (And.intro hy hp)) := List.mem_map.mp hpm
    rw [<- hp]; exact And.intro hx hy
  . intro (And.intro h1 h2)
    refine Exists.intro p.1 (And.intro h1 ?_)
    exact List.mem_map.mpr (Exists.intro p.2 (And.intro h2 rfl))

private theorem nodup_listProd {alpha_T beta_T : Type} {xs : List alpha_T} {ys : List beta_T}
    (hx : xs.Nodup) (hy : ys.Nodup) : (listProd xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x tx ih =>
      rw [List.nodup_cons] at hx
      dsimp only [listProd]
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr (And.intro
        (nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) hy)
        (And.intro (ih hx.2) (fun u hu v hv heq => ?_)))
      subst heq
      let (Exists.intro _ (And.intro _ hu')) := List.mem_map.mp hu
      have h1 := (mem_listProd_iff.mp hv).1
      rw [<- hu'] at h1
      exact hx.1 h1

/-- Elementary 2-step hyperbolic-plane recurrence in odd characteristic:
`solCount K (diag(H, B)) 0 = q * solCount K B 0 + (q - 1) * q^k`. -/
theorem solCount_blockDiag_blockH {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {k : Nat} (B : Mat F k k) :
    solCount K (matBlockDiag K.toFieldOps (blockH K.toFieldOps) B) K.zero =
      K.elems.length * solCount K B K.zero + (K.elems.length - 1) * K.elems.length ^ k := by
  letI := K.decEq
  let two := K.add K.one K.one
  have htwo : Ne two K.zero := hodd
  let M := matBlockDiag K.toFieldOps (blockH K.toFieldOps) B
  let Lsol := (allVecs K (2 + k)).filter (fun v => decide (quadForm K.toFieldOps M v v = K.zero))
  let L0 := Lsol.filter (fun v => decide (v (Fin.mk 0 (by omega)) = K.zero))
  let Lnz := Lsol.filter (fun v => !(decide (v (Fin.mk 0 (by omega)) = K.zero)))
  have hpart : L0.length + Lnz.length = Lsol.length :=
    list_filter_partition_length Lsol (fun v => decide (v (Fin.mk 0 (by omega)) = K.zero))
  let prepend2 : F -> F -> (Fin k -> F) -> (Fin (2 + k) -> F) := fun x y w i =>
    if h0 : i.val = 0 then x
    else if h1 : i.val = 1 then y
    else w (Fin.mk (i.val - 2) (by omega))
  let tail2 : (Fin (2 + k) -> F) -> (Fin k -> F) := fun v i => v (Fin.mk (2 + i.val) (by omega))
  have htail_prep : forall x y w, tail2 (prepend2 x y w) = w := by
    intro x y w; funext i
    dsimp only [tail2, prepend2]
    have h0 : Ne (2 + i.val) 0 := by omega
    have h1 : Ne (2 + i.val) 1 := by omega
    simp only [h0, h1, dite_false]
    exact congrArg w (Fin.ext (by dsimp only; omega))
  have hprep_0 : forall x y w, prepend2 x y w (Fin.mk 0 (by omega)) = x := fun _ _ _ => rfl
  have hprep_1 : forall x y w, prepend2 x y w (Fin.mk 1 (by omega)) = y := fun _ _ _ => rfl
  have hprep_eta : forall v : Fin (2 + k) -> F,
      prepend2 (v (Fin.mk 0 (by omega))) (v (Fin.mk 1 (by omega))) (tail2 v) = v := by
    intro v; funext i
    dsimp only [prepend2, tail2]
    by_cases h0 : i.val = 0
    . simp only [h0, dite_true]; exact congrArg v (Fin.ext h0.symm)
    . simp only [h0, dite_false]
      by_cases h1 : i.val = 1
      . simp only [h1, dite_true]; exact congrArg v (Fin.ext h1.symm)
      . simp only [h1, dite_false]
        exact congrArg v (Fin.ext (by dsimp only; omega))
  letI := decEqVec K.toFieldOps (m := 2 + k)
  letI := decEqVec K.toFieldOps (m := k)
  let R0 := listProd K.elems ((allVecs K k).filter (fun w => decide (quadForm K.toFieldOps B w w = K.zero)))
  have hL0 : L0.length = K.elems.length * solCount K B K.zero := by
    have hbij : L0.length = R0.length := by
      refine list_length_eq_of_bij L0 R0
        (nodup_filter _ (nodup_filter _ (nodup_allVecs K (2 + k))))
        (nodup_listProd K.elems_nodup (nodup_filter _ (nodup_allVecs K k)))
        (fun v => (v (Fin.mk 1 (by omega)), tail2 v))
        (fun p => prepend2 K.zero p.1 p.2) ?_ ?_ ?_ ?_
      . intro v hv
        have hf1 := List.mem_filter.mp hv
        have hf2 := List.mem_filter.mp hf1.1
        have hv0 : v (Fin.mk 0 (by omega)) = K.zero := of_decide_eq_true hf1.2
        have hq : quadForm K.toFieldOps M v v = K.zero := of_decide_eq_true hf2.2
        rw [quadForm_blockDiag_blockH, hv0, K.zero_mul, K.mul_zero, K.zero_add] at hq
        exact mem_listProd_iff.mpr (And.intro (K.mem_elems _)
          (List.mem_filter.mpr (And.intro (mem_allVecs K k _) (decide_eq_true hq))))
      . intro p hp
        have hp' := mem_listProd_iff.mp hp
        have hqw : quadForm K.toFieldOps B p.2 p.2 = K.zero :=
          of_decide_eq_true (List.mem_filter.mp hp'.2).2
        have hqM : quadForm K.toFieldOps M (prepend2 K.zero p.1 p.2) (prepend2 K.zero p.1 p.2) = K.zero := by
          rw [quadForm_blockDiag_blockH, hprep_0, K.zero_mul, K.mul_zero, K.zero_add]
          change quadForm K.toFieldOps B (tail2 (prepend2 K.zero p.1 p.2))
              (tail2 (prepend2 K.zero p.1 p.2)) = K.zero
          rw [htail_prep]; exact hqw
        exact List.mem_filter.mpr (And.intro
          (List.mem_filter.mpr (And.intro (mem_allVecs K (2 + k) _) (decide_eq_true hqM)))
          (decide_eq_true rfl))
      . intro v hv
        have hv0 : v (Fin.mk 0 (by omega)) = K.zero := of_decide_eq_true (List.mem_filter.mp hv).2
        rw [<- hv0]; exact hprep_eta v
      . intro p _
        exact Prod.ext rfl (htail_prep K.zero p.1 p.2)
    rw [hbij, listProd_length]; rfl
  let Rnz := listProd (nzElems K) (allVecs K k)
  let solveY : F -> (Fin k -> F) -> F := fun x w =>
    K.mul (K.inv (K.mul two x)) (K.neg (quadForm K.toFieldOps B w w))
  have hLnz : Lnz.length = (K.elems.length - 1) * K.elems.length ^ k := by
    have hbij : Lnz.length = Rnz.length := by
      refine list_length_eq_of_bij Lnz Rnz
        (nodup_filter _ (nodup_filter _ (nodup_allVecs K (2 + k))))
        (nodup_listProd (nodup_nzElems K) (nodup_allVecs K k))
        (fun v => (v (Fin.mk 0 (by omega)), tail2 v))
        (fun p => prepend2 p.1 (solveY p.1 p.2) p.2) ?_ ?_ ?_ ?_
      . intro v hv
        have hv0 : Ne (v (Fin.mk 0 (by omega))) K.zero := by
          intro hz
          have hbad := (List.mem_filter.mp hv).2
          rw [decide_eq_true hz] at hbad; cases hbad
        exact mem_listProd_iff.mpr (And.intro ((mem_nzElems_iff K _).mpr hv0) (mem_allVecs K k _))
      . intro p hp
        have hx_nz : Ne p.1 K.zero := (mem_nzElems_iff K p.1).mp (mem_listProd_iff.mp hp).1
        have htx : Ne (K.mul two p.1) K.zero := K.mul_ne_zero htwo hx_nz
        have hqM : quadForm K.toFieldOps M (prepend2 p.1 (solveY p.1 p.2) p.2)
            (prepend2 p.1 (solveY p.1 p.2) p.2) = K.zero := by
          rw [quadForm_blockDiag_blockH, hprep_0, hprep_1]
          change K.add (K.mul two (K.mul p.1 (solveY p.1 p.2)))
              (quadForm K.toFieldOps B (tail2 (prepend2 p.1 (solveY p.1 p.2) p.2))
                (tail2 (prepend2 p.1 (solveY p.1 p.2) p.2))) = K.zero
          rw [htail_prep]
          dsimp only [solveY]
          rw [<- K.mul_assoc two p.1, <- K.mul_assoc (K.mul two p.1), K.mul_inv _ htx,
            K.one_mul, K.neg_add]
        apply List.mem_filter.mpr
        refine And.intro (List.mem_filter.mpr (And.intro (mem_allVecs K (2 + k) _)
          (decide_eq_true hqM))) ?_
        rw [hprep_0, decide_eq_false hx_nz]; rfl
      . intro v hv
        have hf1 := List.mem_filter.mp hv
        have hf2 := List.mem_filter.mp hf1.1
        have hv0 : Ne (v (Fin.mk 0 (by omega))) K.zero := by
          intro hz; have hbad := hf1.2; rw [decide_eq_true hz] at hbad; cases hbad
        have htx : Ne (K.mul two (v (Fin.mk 0 (by omega)))) K.zero := K.mul_ne_zero htwo hv0
        have hq : quadForm K.toFieldOps M v v = K.zero := of_decide_eq_true hf2.2
        rw [quadForm_blockDiag_blockH] at hq
        have hy_eq : solveY (v (Fin.mk 0 (by omega))) (tail2 v) = v (Fin.mk 1 (by omega)) := by
          dsimp only [solveY, tail2]
          have hneg : K.mul (K.mul two (v (Fin.mk 0 (by omega)))) (v (Fin.mk 1 (by omega))) =
              K.neg (quadForm K.toFieldOps B (fun i => v (Fin.mk (2 + i.val) (by omega)))
                (fun i => v (Fin.mk (2 + i.val) (by omega)))) := by
            apply field_add_right_cancel K.toFieldOps
              (c := quadForm K.toFieldOps B (fun i => v (Fin.mk (2 + i.val) (by omega)))
                (fun i => v (Fin.mk (2 + i.val) (by omega))))
            rw [K.neg_add, K.mul_assoc]; exact hq
          rw [<- hneg, <- K.mul_assoc, K.inv_mul htx, K.one_mul]
        rw [hy_eq]
        exact hprep_eta v
      . intro p _
        exact Prod.ext rfl (htail_prep p.1 (solveY p.1 p.2) p.2)
    rw [hbij, listProd_length, allVecs_length]
    have hnz : (nzElems K).length = K.elems.length - 1 := by
      have h := nzElems_length K; omega
    rw [hnz]
  change Lsol.length = _
  omega

/-- Closed-form affine zero-solution count for the hyperbolic form `blockHMat K m` (`m >= 1`) in
odd characteristic: `solCount K (blockHMat K m) 0 = q^(2m - 1) + (q - 1) * q^(m - 1)`. -/
theorem solCount_blockHMat_zero {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps) :
    forall m : Nat, 1 <= m ->
      solCount K (blockHMat K.toFieldOps m) K.zero =
        K.elems.length ^ (2 * m - 1) + (K.elems.length - 1) * K.elems.length ^ (m - 1)
  | 0, hm => by omega
  | 1, _ => by
      have h0 : solCount K (blockHMat K.toFieldOps 0) K.zero = 1 := by
        letI := K.decEq
        dsimp only [solCount, allVecs, List.filter]
        have hz : quadForm K.toFieldOps (blockHMat K.toFieldOps 0)
            (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) = K.zero := rfl
        rw [decide_eq_true hz]; rfl
      rw [blockHMat_succ_left K.toFieldOps 0, solCount_matCast,
        solCount_blockDiag_blockH K hodd (blockHMat K.toFieldOps 0), h0]
      change K.elems.length * 1 + (K.elems.length - 1) * K.elems.length ^ 0 =
        K.elems.length ^ 1 + (K.elems.length - 1) * K.elems.length ^ 0
      simp only [Nat.mul_one, Nat.pow_one]
  | m + 2, _ => by
      rw [blockHMat_succ_left K.toFieldOps (m + 1), solCount_matCast,
        solCount_blockDiag_blockH K hodd (blockHMat K.toFieldOps (m + 1)),
        solCount_blockHMat_zero K hodd (m + 1) (by omega)]
      let q := K.elems.length
      have hq := finField_card_ge_two K
      have h1 : q * (q ^ (2 * (m + 1) - 1) + (q - 1) * q ^ (m + 1 - 1)) =
          q ^ (2 * (m + 1)) + (q - 1) * q ^ (m + 1) := by
        rw [Nat.mul_add]
        have ha : q * q ^ (2 * (m + 1) - 1) = q ^ (2 * (m + 1)) := by
          have heq : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
          conv => rhs; rw [heq, Nat.pow_succ, Nat.mul_comm]
        have hb : q * ((q - 1) * q ^ (m + 1 - 1)) = (q - 1) * q ^ (m + 1) := by
          rw [<- Nat.mul_assoc, Nat.mul_comm q (q - 1), Nat.mul_assoc]
          apply congrArg (fun t => (q - 1) * t)
          have heq : m + 1 = (m + 1 - 1) + 1 := by omega
          conv => rhs; rw [heq, Nat.pow_succ, Nat.mul_comm]
        rw [ha, hb]
      have h2 : q ^ (2 * (m + 1)) + (q - 1) * q ^ (2 * (m + 1)) = q ^ (2 * (m + 2) - 1) := by
        have hadd := Nat.add_mul 1 (q - 1) (q ^ (2 * (m + 1)))
        rw [Nat.one_mul, show 1 + (q - 1) = q by omega] at hadd
        have heq : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
        rw [<- hadd, heq, Nat.pow_succ, Nat.mul_comm]
      change q * (q ^ (2 * (m + 1) - 1) + (q - 1) * q ^ (m + 1 - 1)) +
          (q - 1) * q ^ (2 * (m + 1)) = q ^ (2 * (m + 2) - 1) + (q - 1) * q ^ (m + 2 - 1)
      rw [h1]
      have h3 : m + 2 - 1 = m + 1 := by omega
      rw [h3]; omega

/-- Base `2 x 2` anisotropic (elliptic) matrix `diag(1, -nu)` for a nonsquare `nu`. -/
def ellBaseMat {F : Type} (K : FieldOps F) (nu : F) : Mat F 2 2 :=
  matDiag K (fun i => if i.val = 0 then K.one else K.neg nu)

/-- Recursive elliptic symmetric matrix of order `2 * (m + 1)`: `m` hyperbolic planes plus
`diag(1, -nu)`. -/
def ellMat {F : Type} (K : FieldOps F) (nu : F) : (m : Nat) -> Mat F (2 * (m + 1)) (2 * (m + 1))
  | 0 => ellBaseMat K nu
  | m + 1 =>
      matCast (show 2 + 2 * (m + 1) = 2 * (m + 2) by omega)
        (matBlockDiag K (blockH K) (ellMat K nu m))

/-- `ellMat K nu m` is symmetric for every `m`. -/
theorem isSymmetric_ellMat {F : Type} (K : FieldOps F) (nu : F) :
    forall m : Nat, IsSymmetric (ellMat K nu m)
  | 0 => isSymmetric_diag K _
  | m + 1 => isSymmetric_matCast _ (isSymmetric_blockDiag K (isSymmetric_blockH K)
      (isSymmetric_ellMat K nu m))

/-- `ellMat K nu m` is invertible whenever `nu /= 0`. -/
theorem isInvertible_ellMat {F : Type} (K : FieldOps F) {nu : F} (hnu : Ne nu K.zero) :
    forall m : Nat, IsInvertible K (ellMat K nu m)
  | 0 => isInvertible_diag K (fun i => by
      by_cases h : i.val = 0
      . simp only [h, ite_true]; exact Ne.symm K.zero_ne_one
      . simp only [h, ite_false]
        intro hz
        have h1 := congrArg K.neg hz
        rw [K.neg_neg, K.neg_zero] at h1
        exact hnu h1)
  | m + 1 => isInvertible_matCast K _ (isInvertible_blockDiag K (isInvertible_blockH K)
      (isInvertible_ellMat K hnu m))

/-- Determinant of `ellMat K nu m` equals `(-1)^(m + 1) * nu`. -/
theorem matDet_ellMat {F : Type} (K : FieldOps F) (nu : F) :
    forall m : Nat, matDet K (ellMat K nu m) = K.mul (signPow K (m + 1)) nu
  | 0 => by
      dsimp only [ellMat, ellBaseMat]
      rw [matDet_diag, prodFin_succ, prodFin_succ, prodFin_zero, K.mul_one]
      have h1 : Ne ((Fin.mk 0 (by omega) : Fin 1).succ.val) 0 := by dsimp only [Fin.succ]; omega
      simp only [h1, ite_true, ite_false, K.one_mul]
      change K.neg nu = K.mul (K.neg K.one) nu
      rw [K.neg_mul, K.one_mul]
  | m + 1 => by
      dsimp only [ellMat]
      rw [matDet_matCast, matDet_blockDiag_blockH, matDet_ellMat K nu m,
        <- K.neg_mul, <- signPow_succ]

/-- Closed-form affine zero-solution count for the elliptic form `ellMat K nu m` (order `2(m+1)`):
`solCount K (ellMat K nu m) 0 + (q - 1) * q^m = q^(2m + 1)`. -/
theorem solCount_ellMat_zero {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {nu : F} (hnu : Not (IsSquare K.toFieldOps nu)) :
    forall m : Nat,
      solCount K (ellMat K.toFieldOps nu m) K.zero + (K.elems.length - 1) * K.elems.length ^ m =
        K.elems.length ^ (2 * m + 1)
  | 0 => by
      letI := K.decEq
      have honly : forall v : Fin 2 -> F,
          quadForm K.toFieldOps (ellBaseMat K.toFieldOps nu) v v = K.zero ->
          v = vecZero K.toFieldOps 2 := by
        intro v hq
        have hq2 : K.add (K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 0 (by omega))))
            (K.mul (K.neg nu) (K.mul (v (Fin.mk 1 (by omega))) (v (Fin.mk 1 (by omega))))) = K.zero := by
          dsimp only [quadForm, ellBaseMat, matDiag] at hq
          rw [sumFin_succ K.toFieldOps 1, sumFin_succ K.toFieldOps 0, sumFin_zero, K.add_zero] at hq
          rw [sumFin_succ K.toFieldOps 1, sumFin_succ K.toFieldOps 0, sumFin_zero, K.add_zero] at hq
          rw [sumFin_succ K.toFieldOps 1, sumFin_succ K.toFieldOps 0, sumFin_zero, K.add_zero] at hq
          have hne01 : Ne (Fin.mk 0 (by omega) : Fin 2) (Fin.mk 0 (by omega)).succ := fun h => by
            have hv := congrArg Fin.val h; dsimp only [Fin.succ] at hv; omega
          have hne10 : Ne (Fin.mk 0 (by omega)).succ (Fin.mk 0 (by omega) : Fin 2) := Ne.symm hne01
          have h10 : Ne ((Fin.mk 0 (by omega) : Fin 1).succ.val) 0 := by dsimp only [Fin.succ]; omega
          simp only [ite_true, hne01, hne10, h10, ite_false, K.zero_mul, K.mul_zero,
            K.add_zero, K.zero_add, K.one_mul] at hq
          change K.add (K.mul (v (Fin.mk 0 (by omega))) (v (Fin.mk 0 (by omega))))
              (K.mul (v (Fin.mk 1 (by omega))) (K.mul (K.neg nu) (v (Fin.mk 1 (by omega))))) = K.zero at hq
          rw [<- K.mul_assoc (v (Fin.mk 1 (by omega))), K.mul_comm (v (Fin.mk 1 (by omega))) (K.neg nu),
            K.mul_assoc (K.neg nu)] at hq
          exact hq
        have hv1 : v (Fin.mk 1 (by omega)) = K.zero := by
          by_cases h1 : v (Fin.mk 1 (by omega)) = K.zero
          . exact h1
          . exfalso; apply hnu
            let x0 := v (Fin.mk 0 (by omega))
            let x1 := v (Fin.mk 1 (by omega))
            have hsq : K.mul x0 x0 = K.mul nu (K.mul x1 x1) := by
              apply field_add_right_cancel K.toFieldOps (c := K.mul (K.neg nu) (K.mul x1 x1))
              rw [hq2, K.neg_mul, K.add_neg]
            refine Exists.intro (K.mul x0 (K.inv x1)) ?_
            have hinv : K.mul (K.mul x0 (K.inv x1)) (K.mul x0 (K.inv x1)) =
                K.mul (K.mul x0 x0) (K.mul (K.inv x1) (K.inv x1)) := by
              rw [K.mul_assoc x0, <- K.mul_assoc (K.inv x1) x0, K.mul_comm (K.inv x1) x0,
                K.mul_assoc x0 (K.inv x1) (K.inv x1), <- K.mul_assoc]
            rw [hinv, hsq, K.mul_assoc nu, K.mul_assoc x1,
              <- K.mul_assoc x1 (K.inv x1) (K.inv x1), K.mul_inv x1 h1, K.one_mul,
              K.mul_inv x1 h1, K.mul_one]
        have hv0 : v (Fin.mk 0 (by omega)) = K.zero := by
          rw [hv1, K.zero_mul, K.mul_zero, K.add_zero] at hq2
          exact (K.mul_eq_zero_iff _ _).mp hq2 |>.elim id id
        funext i
        cases i with
        | mk iv hiv =>
            cases iv with
            | zero => exact hv0
            | succ iv' =>
                cases iv' with
                | zero => exact hv1
                | succ _ => omega
      have hcnt : solCount K (ellMat K.toFieldOps nu 0) K.zero = 1 := by
        letI := decEqVec K.toFieldOps (m := 2)
        dsimp only [solCount, ellMat]
        have hbij : ((allVecs K 2).filter (fun v =>
            decide (quadForm K.toFieldOps (ellBaseMat K.toFieldOps nu) v v = K.zero))).length =
            ([vecZero K.toFieldOps 2] : List (Fin 2 -> F)).length := by
          refine list_length_eq_of_bij _ [vecZero K.toFieldOps 2]
            (nodup_filter _ (nodup_allVecs K 2)) (nodup_singleton _)
            (fun _ => vecZero K.toFieldOps 2) (fun x => x)
            (fun _ _ => List.mem_cons_self) ?_ ?_ (fun _ h => (List.mem_singleton.mp h).symm)
          . intro b hb
            rw [List.mem_singleton.mp hb]
            exact List.mem_filter.mpr (And.intro (mem_allVecs K 2 _)
              (decide_eq_true (quadForm_zero_left K.toFieldOps _ _)))
          . intro v hv
            exact (honly v (of_decide_eq_true (List.mem_filter.mp hv).2)).symm
        exact hbij
      rw [hcnt]
      change 1 + (K.elems.length - 1) * K.elems.length ^ 0 = K.elems.length ^ 1
      simp only [Nat.pow_zero, Nat.mul_one, Nat.pow_one]
      have hq := finField_card_ge_two K; omega
  | m + 1 => by
      dsimp only [ellMat]
      rw [solCount_matCast, solCount_blockDiag_blockH K hodd (ellMat K.toFieldOps nu m)]
      have ih := solCount_ellMat_zero K hodd hnu m
      let q := K.elems.length
      have hq := finField_card_ge_two K
      have h1 : q * solCount K (ellMat K.toFieldOps nu m) K.zero + (q - 1) * q ^ (m + 1) =
          q ^ (2 * m + 2) := by
        have hmul : q * (solCount K (ellMat K.toFieldOps nu m) K.zero + (q - 1) * q ^ m) =
            q * q ^ (2 * m + 1) := congrArg (fun t => q * t) ih
        rw [Nat.mul_add] at hmul
        have ha : q * ((q - 1) * q ^ m) = (q - 1) * q ^ (m + 1) := by
          rw [<- Nat.mul_assoc, Nat.mul_comm q (q - 1), Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm q]
        have hb : q * q ^ (2 * m + 1) = q ^ (2 * m + 2) := by
          conv => rhs; rw [Nat.pow_succ, Nat.mul_comm]
        rw [ha, hb] at hmul
        exact hmul
      have h2 : q ^ (2 * m + 2) + (q - 1) * q ^ (2 * (m + 1)) = q ^ (2 * (m + 1) + 1) := by
        have heq1 : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [heq1]
        have hadd := Nat.add_mul 1 (q - 1) (q ^ (2 * m + 2))
        rw [Nat.one_mul, show 1 + (q - 1) = q by omega] at hadd
        rw [<- hadd]; conv => rhs; rw [Nat.pow_succ, Nat.mul_comm]
      change q * solCount K (ellMat K.toFieldOps nu m) K.zero +
          (q - 1) * q ^ (2 * (m + 1)) + (q - 1) * q ^ (m + 1) = q ^ (2 * (m + 1) + 1)
      omega

/-- Recursive parabolic symmetric matrix of odd order `2 * m + 1`: `m` hyperbolic planes plus `I_1`. -/
def parabMat {F : Type} (K : FieldOps F) : (m : Nat) -> Mat F (2 * m + 1) (2 * m + 1)
  | 0 => matId K 1
  | m + 1 =>
      matCast (show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega)
        (matBlockDiag K (blockH K) (parabMat K m))

/-- `parabMat K m` is symmetric for every `m`. -/
theorem isSymmetric_parabMat {F : Type} (K : FieldOps F) :
    forall m : Nat, IsSymmetric (parabMat K m)
  | 0 => isSymmetric_id K 1
  | m + 1 => isSymmetric_matCast _ (isSymmetric_blockDiag K (isSymmetric_blockH K)
      (isSymmetric_parabMat K m))

/-- `parabMat K m` is invertible for every `m`. -/
theorem isInvertible_parabMat {F : Type} (K : FieldOps F) :
    forall m : Nat, IsInvertible K (parabMat K m)
  | 0 => isInvertible_id K 1
  | m + 1 => isInvertible_matCast K _ (isInvertible_blockDiag K (isInvertible_blockH K)
      (isInvertible_parabMat K m))

/-- Closed-form affine zero-solution count for `parabMat K m` (order `2m + 1`) in odd characteristic:
`solCount K (parabMat K m) 0 = q^(2m)`. -/
theorem solCount_parabMat_zero {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps) :
    forall m : Nat, solCount K (parabMat K.toFieldOps m) K.zero = K.elems.length ^ (2 * m)
  | 0 => by
      letI := K.decEq
      have honly : forall v : Fin 1 -> F,
          quadForm K.toFieldOps (matId K.toFieldOps 1) v v = K.zero ->
          v = vecZero K.toFieldOps 1 := by
        intro v hq
        dsimp only [quadForm, matId] at hq
        rw [sumFin_succ K.toFieldOps 0, sumFin_zero, K.add_zero] at hq
        rw [sumFin_succ K.toFieldOps 0, sumFin_zero, K.add_zero] at hq
        simp only [ite_true, K.one_mul] at hq
        have hv0 : v (Fin.mk 0 (by omega)) = K.zero :=
          (K.mul_eq_zero_iff _ _).mp hq |>.elim id id
        funext i
        have hi : i = Fin.mk 0 (by omega) := Fin.ext (by omega)
        rw [hi]; exact hv0
      letI := decEqVec K.toFieldOps (m := 1)
      dsimp only [solCount, parabMat]
      have hbij : ((allVecs K 1).filter (fun v =>
          decide (quadForm K.toFieldOps (matId K.toFieldOps 1) v v = K.zero))).length =
          ([vecZero K.toFieldOps 1] : List (Fin 1 -> F)).length := by
        refine list_length_eq_of_bij _ [vecZero K.toFieldOps 1]
          (nodup_filter _ (nodup_allVecs K 1)) (nodup_singleton _)
          (fun _ => vecZero K.toFieldOps 1) (fun x => x)
          (fun _ _ => List.mem_cons_self) ?_ ?_ (fun _ h => (List.mem_singleton.mp h).symm)
        . intro b hb
          rw [List.mem_singleton.mp hb]
          exact List.mem_filter.mpr (And.intro (mem_allVecs K 1 _)
            (decide_eq_true (quadForm_zero_left K.toFieldOps _ _)))
        . intro v hv
          exact (honly v (of_decide_eq_true (List.mem_filter.mp hv).2)).symm
      exact hbij
  | m + 1 => by
      dsimp only [parabMat]
      rw [solCount_matCast, solCount_blockDiag_blockH K hodd (parabMat K.toFieldOps m),
        solCount_parabMat_zero K hodd m]
      let q := K.elems.length
      have hq := finField_card_ge_two K
      have h1 : q * q ^ (2 * m) = q ^ (2 * m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : q ^ (2 * m + 1) + (q - 1) * q ^ (2 * m + 1) = q ^ (2 * (m + 1)) := by
        have hadd := Nat.add_mul 1 (q - 1) (q ^ (2 * m + 1))
        rw [Nat.one_mul, show 1 + (q - 1) = q by omega] at hadd
        have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [heq, <- hadd]; conv => rhs; rw [Nat.pow_succ, Nat.mul_comm]
      change q * q ^ (2 * m) + (q - 1) * q ^ (2 * m + 1) = q ^ (2 * (m + 1))
      rw [h1, h2]

/-- Over an odd-characteristic finite field, two invertible symmetric matrices of equal order are
congruent iff their determinants have the same squareness. -/
theorem odd_congr_iff_det_square {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    {k : Nat} (B1 B2 : Mat F k k)
    (hs1 : IsSymmetric B1) (hi1 : IsInvertible K.toFieldOps B1)
    (hs2 : IsSymmetric B2) (hi2 : IsInvertible K.toFieldOps B2) :
    IsCongruent K.toFieldOps B1 B2 <->
      (IsSquare K.toFieldOps (matDet K.toFieldOps B1) <->
        IsSquare K.toFieldOps (matDet K.toFieldOps B2)) := by
  constructor
  . exact lemma3_9_det_square_invariant K.toFieldOps
  . intro hiff
    cases k with
    | zero =>
        have hEq : B1 = B2 := funext (fun i => Fin.elim0 i)
        subst hEq; exact isCongruent_refl K.toFieldOps B1
    | succ k' =>
        let (Exists.intro nu (And.intro _ hnu)) := finField_odd_exists_nonsquare K hodd
        rcases lemma3_8_odd_inv_sym_congr K hodd hnu B1 hs1 hi1 with h1I | h1N <;>
          rcases lemma3_8_odd_inv_sym_congr K hodd hnu B2 hs2 hi2 with h2I | h2N
        . exact isCongruent_trans K.toFieldOps h1I (isCongruent_symm K.toFieldOps h2I)
        . exfalso
          have hs1_sq : IsSquare K.toFieldOps (matDet K.toFieldOps B1) :=
            (lemma3_9_det_square_invariant K.toFieldOps h1I).mpr
              (Exists.intro K.one (by rw [K.one_mul, matDet_id]))
          have hs2_sq := hiff.mp hs1_sq
          have hnu_sq := (lemma3_9_det_square_invariant K.toFieldOps h2N).mp hs2_sq
          rw [matDet_diagLast K.toFieldOps (k' + 1) nu (by omega)] at hnu_sq
          exact hnu hnu_sq
        . exfalso
          have hs2_sq : IsSquare K.toFieldOps (matDet K.toFieldOps B2) :=
            (lemma3_9_det_square_invariant K.toFieldOps h2I).mpr
              (Exists.intro K.one (by rw [K.one_mul, matDet_id]))
          have hs1_sq := hiff.mpr hs2_sq
          have hnu_sq := (lemma3_9_det_square_invariant K.toFieldOps h1N).mp hs1_sq
          rw [matDet_diagLast K.toFieldOps (k' + 1) nu (by omega)] at hnu_sq
          exact hnu hnu_sq
        . exact isCongruent_trans K.toFieldOps h1N (isCongruent_symm K.toFieldOps h2N)

/-- Helper: `signPow K m` is nonzero and satisfies `(signPow K m)^2 = 1`. -/
private theorem signPow_sq {F : Type} (K : FieldOps F) :
    forall m : Nat, K.mul (signPow K m) (signPow K m) = K.one
  | 0 => K.one_mul K.one
  | m + 1 => by
      rw [signPow_succ, field_neg_mul_neg]
      exact signPow_sq K m

private theorem signPow_ne_zero {F : Type} (K : FieldOps F) (m : Nat) :
    Ne (signPow K m) K.zero := by
  intro hz
  have h1 := signPow_sq K m
  rw [hz, K.zero_mul] at h1
  exact K.zero_ne_one h1

/-- Helper: multiplying by `signPow K m` classifies whether `a` has the same squareness as
`signPow K m`. -/
private theorem isSquare_signPow_mul_iff {F : Type} (K : FinField F) (hodd : IsCharOdd K.toFieldOps)
    (m : Nat) {a : F} (ha : Ne a K.zero) :
    IsSquare K.toFieldOps (K.mul (signPow K.toFieldOps m) a) <->
      (IsSquare K.toFieldOps a <-> IsSquare K.toFieldOps (signPow K.toFieldOps m)) := by
  have hs_nz := signPow_ne_zero K.toFieldOps m
  have hss := signPow_sq K.toFieldOps m
  constructor
  . intro (Exists.intro r hr)
    constructor
    . intro (Exists.intro x hx)
      have hx_nz : Ne x K.zero := fun hz => ha (by rw [<- hx, hz, K.zero_mul])
      refine Exists.intro (K.mul r (K.inv x)) ?_
      have h1 : K.mul (K.mul r (K.inv x)) (K.mul r (K.inv x)) =
          K.mul (K.mul r r) (K.mul (K.inv x) (K.inv x)) := by
        rw [K.mul_assoc r, <- K.mul_assoc (K.inv x) r, K.mul_comm (K.inv x) r,
          K.mul_assoc r (K.inv x) (K.inv x), <- K.mul_assoc]
      rw [h1, hr, <- hx, K.mul_assoc (signPow K.toFieldOps m), K.mul_assoc x,
        <- K.mul_assoc x (K.inv x) (K.inv x), K.mul_inv x hx_nz, K.one_mul,
        K.mul_inv x hx_nz, K.mul_one]
    . intro (Exists.intro y hy)
      have hy_nz : Ne y K.zero := fun hz => hs_nz (by rw [<- hy, hz, K.zero_mul])
      refine Exists.intro (K.mul r (K.inv y)) ?_
      have h1 : K.mul (K.mul r (K.inv y)) (K.mul r (K.inv y)) =
          K.mul (K.mul r r) (K.mul (K.inv y) (K.inv y)) := by
        rw [K.mul_assoc r, <- K.mul_assoc (K.inv y) r, K.mul_comm (K.inv y) r,
          K.mul_assoc r (K.inv y) (K.inv y), <- K.mul_assoc]
      rw [h1, hr, <- hy, K.mul_comm (K.mul y y) a, K.mul_assoc a, K.mul_assoc y,
        <- K.mul_assoc y (K.inv y) (K.inv y), K.mul_inv y hy_nz, K.one_mul,
        K.mul_inv y hy_nz, K.mul_one]
  . intro hiff
    by_cases hsa : IsSquare K.toFieldOps a
    . let (Exists.intro x hx) := hsa
      let (Exists.intro y hy) := hiff.mp hsa
      refine Exists.intro (K.mul y x) ?_
      rw [<- hx, <- hy, K.mul_assoc y x, <- K.mul_assoc x y x, K.mul_comm x y,
        K.mul_assoc y x x, <- K.mul_assoc]
    . have hns : Not (IsSquare K.toFieldOps (signPow K.toFieldOps m)) := fun hs => hsa (hiff.mpr hs)
      exact odd_nonsquare_mul_nonsquare_isSquare K hodd hns hsa

/-- Helper: exact algebraic identity for hyperbolic nonlooped vertex count. -/
private theorem hyp_count_arith (q m : Nat) (hq : 2 <= q) (hm : 1 <= m) :
    1 + (q ^ m - 1) * (q ^ (m - 1) + 1) = q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1) := by
  have hp1 : 1 <= q ^ m := Nat.one_le_pow m q (by omega)
  have hp2 : 1 <= q ^ (m - 1) := Nat.one_le_pow (m - 1) q (by omega)
  have hmul_pow : q ^ m * q ^ (m - 1) = q ^ (2 * m - 1) := by
    rw [<- Nat.pow_add]; congr 1; omega
  have hqm : q ^ m = q * q ^ (m - 1) := by
    have heq : m = (m - 1) + 1 := by omega
    conv => lhs; rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hqsub : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
    have h1 := Nat.add_mul (q - 1) 1 (q ^ (m - 1))
    rw [Nat.one_mul, show q - 1 + 1 = q by omega] at h1
    rw [hqm, h1]
  have hexp : (q ^ m - 1) * (q ^ (m - 1) + 1) + (q ^ (m - 1) + 1) =
      q ^ (2 * m - 1) + q ^ m := by
    have h1 := Nat.add_mul (q ^ m - 1) 1 (q ^ (m - 1) + 1)
    rw [Nat.one_mul, show q ^ m - 1 + 1 = q ^ m by omega] at h1
    rw [<- h1, Nat.mul_add, Nat.mul_one, hmul_pow]
  omega

/-- Helper: exact algebraic identity for elliptic nonlooped vertex count (valid including `m = 1`,
where `q^0 - 1 = 0`). -/
private theorem ell_count_arith (q m : Nat) (hq : 2 <= q) (hm : 1 <= m) :
    1 + (q ^ m + 1) * (q ^ (m - 1) - 1) + (q - 1) * q ^ (m - 1) = q ^ (2 * m - 1) := by
  have hp1 : 1 <= q ^ m := Nat.one_le_pow m q (by omega)
  have hp2 : 1 <= q ^ (m - 1) := Nat.one_le_pow (m - 1) q (by omega)
  have hmul_pow : q ^ m * q ^ (m - 1) = q ^ (2 * m - 1) := by
    rw [<- Nat.pow_add]; congr 1; omega
  have hqm : q ^ m = q * q ^ (m - 1) := by
    have heq : m = (m - 1) + 1 := by omega
    conv => lhs; rw [heq, Nat.pow_succ, Nat.mul_comm]
  have hqsub : (q - 1) * q ^ (m - 1) + q ^ (m - 1) = q ^ m := by
    have h1 := Nat.add_mul (q - 1) 1 (q ^ (m - 1))
    rw [Nat.one_mul, show q - 1 + 1 = q by omega] at h1
    rw [hqm, h1]
  have hexp : (q ^ m + 1) * (q ^ (m - 1) - 1) + (q ^ m + 1) =
      q ^ (2 * m - 1) + q ^ (m - 1) := by
    have h1 := Nat.mul_add (q ^ m + 1) (q ^ (m - 1) - 1) 1
    rw [Nat.mul_one, show q ^ (m - 1) - 1 + 1 = q ^ (m - 1) by omega] at h1
    rw [<- h1, Nat.add_mul, Nat.one_mul, hmul_pow]
  omega

/-- Theorem 4.11 (Grout 2010, inline zero-black-box proof for odd characteristic, `k >= 1`):
Number of absolute points (loops in `polarityGraph K B`) in any polarity of `PG(k - 1, q)`
associated with an invertible symmetric `k x k` matrix `B`:
- If `k = 2 * m` (`m >= 1`) and `(-1)^m * det B` is a square (hyperbolic), the count is
  `(q^m - 1) * (q^(m - 1) + 1) / (q - 1)`.
- If `k = 2 * m` (`m >= 1`) and `(-1)^m * det B` is a nonsquare (elliptic), the count is
  `(q^m + 1) * (q^(m - 1) - 1) / (q - 1)` (in particular `0` for `m = 1`, `2` for hyperbolic `m = 1`).
- If `k = 2 * m + 1` (`m >= 0`, parabolic), the count is `(q^(2m) - 1) / (q - 1)`. -/
theorem theorem4_11_odd_absolute_points {F : Type} (K : FinField F)
    (hodd : IsCharOdd K.toFieldOps) :
    let q := K.elems.length
    (forall (m : Nat), 1 <= m -> forall (B : Mat F (2 * m) (2 * m))
      (hsym : IsSymmetric B), IsInvertible K.toFieldOps B ->
      (IsSquare K.toFieldOps (K.mul (signPow K.toFieldOps m) (matDet K.toFieldOps B)) ->
        (q - 1) * (polarityGraph K B hsym).loopedCount = (q ^ m - 1) * (q ^ (m - 1) + 1) /\
        (polarityGraph K B hsym).loopedCount = ((q ^ m - 1) * (q ^ (m - 1) + 1)) / (q - 1)) /\
      (Not (IsSquare K.toFieldOps (K.mul (signPow K.toFieldOps m) (matDet K.toFieldOps B))) ->
        (q - 1) * (polarityGraph K B hsym).loopedCount = (q ^ m + 1) * (q ^ (m - 1) - 1) /\
        (polarityGraph K B hsym).loopedCount = ((q ^ m + 1) * (q ^ (m - 1) - 1)) / (q - 1))) /\
    (forall (m : Nat) (B : Mat F (2 * m + 1) (2 * m + 1))
      (hsym : IsSymmetric B), IsInvertible K.toFieldOps B ->
      (q - 1) * (polarityGraph K B hsym).loopedCount = q ^ (2 * m) - 1 /\
      (polarityGraph K B hsym).loopedCount = (q ^ (2 * m) - 1) / (q - 1)) := by
  intro q
  have hq2 : 2 <= q := finField_card_ge_two K
  have hloop_eq : forall {k : Nat} (hk : 1 <= k) (B : Mat F k k) (hsym : IsSymmetric B),
      (polarityGraph K B hsym).loopedCount = (reducedGraph K B hsym).nonloopedCount := by
    intro k hk B hsym
    have h46 := (theorem4_6_complement_polarity_graph K hk B hsym).1
    dsimp only [LoopedGraph.loopedCount, LoopedGraph.nonloopedCount]
    congr 1
    apply List.filter_congr; intro i _
    rw [h46]
    dsimp only [LoopedGraph.hasLoop, LoopedGraph.compl]
    exact (Bool.not_not _).symm
  refine And.intro ?_ ?_
  . intro m hm B hsym hinv
    have hdet_nz : Ne (matDet K.toFieldOps B) K.zero :=
      (isInvertible_iff_matDet_ne_zero K.toFieldOps B).mp hinv
    have hsol := solCount_zero_eq_one_add_mul_nonloopedCount K (by omega : 1 <= 2 * m) B hsym
    rw [<- hloop_eq (by omega) B hsym] at hsol
    refine And.intro ?_ ?_
    . intro hhyp
      have hsq_iff := (isSquare_signPow_mul_iff K hodd m hdet_nz).mp hhyp
      rw [<- matDet_blockHMat K.toFieldOps m] at hsq_iff
      have hcongr : IsCongruent K.toFieldOps B (blockHMat K.toFieldOps m) :=
        (odd_congr_iff_det_square K hodd B (blockHMat K.toFieldOps m) hsym hinv
          (isSymmetric_blockHMat K.toFieldOps m) (isInvertible_blockHMat K.toFieldOps m)).mpr hsq_iff
      rw [solCount_congr_eq K hcongr K.zero, solCount_blockHMat_zero K hodd m hm] at hsol
      have harith := hyp_count_arith q m hq2 hm
      have hsol' : q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1) =
          1 + (q - 1) * (polarityGraph K B hsym).loopedCount := hsol
      have hmul : (q - 1) * (polarityGraph K B hsym).loopedCount =
          (q ^ m - 1) * (q ^ (m - 1) + 1) := by omega
      exact And.intro hmul (by rw [<- hmul, Nat.mul_div_cancel_left _ (by omega)])
    . intro hell
      cases m with
      | zero => omega
      | succ m' =>
          let (Exists.intro nu (And.intro hnu_nz hnu)) := finField_odd_exists_nonsquare K hodd
          have hnot_iff : Not (IsSquare K.toFieldOps (matDet K.toFieldOps B) <->
              IsSquare K.toFieldOps (signPow K.toFieldOps (m' + 1))) :=
            fun h => hell ((isSquare_signPow_mul_iff K hodd (m' + 1) hdet_nz).mpr h)
          have hdet_ell := matDet_ellMat K.toFieldOps nu m'
          have hdet_ell_iff : IsSquare K.toFieldOps (matDet K.toFieldOps B) <->
              IsSquare K.toFieldOps (matDet K.toFieldOps (ellMat K.toFieldOps nu m')) := by
            rw [hdet_ell]
            by_cases hsB : IsSquare K.toFieldOps (matDet K.toFieldOps B)
            . have hns : Not (IsSquare K.toFieldOps (signPow K.toFieldOps (m' + 1))) :=
                fun hs => hnot_iff (Iff.intro (fun _ => hs) (fun _ => hsB))
              have hsq_prod := odd_nonsquare_mul_nonsquare_isSquare K hodd hns hnu
              exact Iff.intro (fun _ => hsq_prod) (fun _ => hsB)
            . have hs : IsSquare K.toFieldOps (signPow K.toFieldOps (m' + 1)) := by
                by_cases hsign : IsSquare K.toFieldOps (signPow K.toFieldOps (m' + 1))
                . exact hsign
                . exact False.elim (hnot_iff (Iff.intro (fun h => False.elim (hsB h))
                    (fun h => False.elim (hsign h))))
              let (Exists.intro r hr) := hs
              have hr_nz : Ne r K.zero := fun hz =>
                signPow_ne_zero K.toFieldOps (m' + 1) (by rw [<- hr, hz, K.zero_mul])
              have hns_prod : Not (IsSquare K.toFieldOps (K.mul (signPow K.toFieldOps (m' + 1)) nu)) := by
                rw [<- hr, K.mul_comm (K.mul r r) nu]
                exact odd_nonsquare_mul_square_not_square K.toFieldOps hnu hr_nz
              exact Iff.intro (fun h => False.elim (hsB h)) (fun h => False.elim (hns_prod h))
          have hcongr : IsCongruent K.toFieldOps B (ellMat K.toFieldOps nu m') :=
            (odd_congr_iff_det_square K hodd B (ellMat K.toFieldOps nu m') hsym hinv
              (isSymmetric_ellMat K.toFieldOps nu m') (isInvertible_ellMat K.toFieldOps hnu_nz m')).mpr
              hdet_ell_iff
          rw [solCount_congr_eq K hcongr K.zero] at hsol
          have hell_cnt : solCount K (ellMat K.toFieldOps nu m') K.zero + (q - 1) * q ^ m' =
              q ^ (2 * m' + 1) := solCount_ellMat_zero K hodd hnu m'
          have hsol' : solCount K (ellMat K.toFieldOps nu m') K.zero =
              1 + (q - 1) * (polarityGraph K B hsym).loopedCount := hsol
          have harith := ell_count_arith q (m' + 1) hq2 (by omega)
          have hsub : m' + 1 - 1 = m' := by omega
          have hsub2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
          rw [hsub, hsub2] at harith
          have hmul : (q - 1) * (polarityGraph K B hsym).loopedCount =
              (q ^ (m' + 1) + 1) * (q ^ (m' + 1 - 1) - 1) := by
            rw [hsub]; omega
          exact And.intro hmul (by rw [<- hmul, Nat.mul_div_cancel_left _ (by omega)])
  . intro m B hsym hinv
    have hsol := solCount_zero_eq_one_add_mul_nonloopedCount K (by omega : 1 <= 2 * m + 1) B hsym
    rw [<- hloop_eq (by omega) B hsym] at hsol
    have hproj1 := lemma3_11_odd_order_projCongr_id K hodd (by omega : (2 * m + 1) % 2 = 1) B hsym hinv
    have hproj2 := lemma3_11_odd_order_projCongr_id K hodd (by omega : (2 * m + 1) % 2 = 1)
      (parabMat K.toFieldOps m) (isSymmetric_parabMat K.toFieldOps m) (isInvertible_parabMat K.toFieldOps m)
    have hproj := isProjCongruent_trans K.toFieldOps hproj1 (isProjCongruent_symm K.toFieldOps hproj2)
    rw [solCount_projCongr_zero_eq K hproj, solCount_parabMat_zero K hodd m] at hsol
    have hsol' : q ^ (2 * m) = 1 + (q - 1) * (polarityGraph K B hsym).loopedCount := hsol
    have hp : 1 <= q ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
    have hmul : (q - 1) * (polarityGraph K B hsym).loopedCount = q ^ (2 * m) - 1 := by omega
    exact And.intro hmul (by rw [<- hmul, Nat.mul_div_cancel_left _ (by omega)])

/-- Corollary 4.12 (Grout 2010, odd characteristic, `k >= 1`): For even `k = 2 * m` (`m >= 1`) and
any nonsquare `nu`, the two canonical graphs `reducedGraph K I_{2m}` and
`reducedGraph K (diag(I_{2m-1}, nu))` in `g_{2m}(F_q)` have
`(q^m - 1) * (q^(m - 1) + 1) / (q - 1)` and `(q^m + 1) * (q^(m - 1) - 1) / (q - 1)` nonlooped
vertices (in the order determined by whether `(-1)^m` is a square); for odd `k = 2 * m + 1`, the
unique canonical graph has `(q^(2m) - 1) / (q - 1)` nonlooped vertices. -/
theorem corollary4_12_odd_nonlooped_count {F : Type} (K : FinField F)
    (hodd : IsCharOdd K.toFieldOps) {nu : F} (hnu : Not (IsSquare K.toFieldOps nu)) :
    let q := K.elems.length
    (forall m : Nat, 1 <= m ->
      let gId := reducedGraph K (matId K.toFieldOps (2 * m)) (isSymmetric_id K.toFieldOps (2 * m))
      let gNu := reducedGraph K (diagLast K.toFieldOps (2 * m) nu) (isSymmetric_diagLast K.toFieldOps (2 * m) nu)
      (gId.nonloopedCount = ((q ^ m - 1) * (q ^ (m - 1) + 1)) / (q - 1) /\
       gNu.nonloopedCount = ((q ^ m + 1) * (q ^ (m - 1) - 1)) / (q - 1)) \/
      (gId.nonloopedCount = ((q ^ m + 1) * (q ^ (m - 1) - 1)) / (q - 1) /\
       gNu.nonloopedCount = ((q ^ m - 1) * (q ^ (m - 1) + 1)) / (q - 1))) /\
    (forall m : Nat,
      (reducedGraph K (matId K.toFieldOps (2 * m + 1)) (isSymmetric_id K.toFieldOps (2 * m + 1))).nonloopedCount =
        (q ^ (2 * m) - 1) / (q - 1)) := by
  intro q
  have hnu_nz : Ne nu K.zero := fun hz => hnu (Exists.intro K.zero (by rw [hz, K.zero_mul]))
  have h411 := theorem4_11_odd_absolute_points K hodd
  have hnl_eq : forall {k : Nat} (hk : 1 <= k) (B : Mat F k k) (hsym : IsSymmetric B),
      (reducedGraph K B hsym).nonloopedCount = (polarityGraph K B hsym).loopedCount := by
    intro k hk B hsym
    have h46 := (theorem4_6_complement_polarity_graph K hk B hsym).1
    dsimp only [LoopedGraph.loopedCount, LoopedGraph.nonloopedCount]
    congr 1
    apply List.filter_congr; intro i _
    rw [h46]; dsimp only [LoopedGraph.hasLoop, LoopedGraph.compl]
    exact Bool.not_not _
  refine And.intro ?_ ?_
  . intro m hm
    let gId := reducedGraph K (matId K.toFieldOps (2 * m)) (isSymmetric_id K.toFieldOps (2 * m))
    let gNu := reducedGraph K (diagLast K.toFieldOps (2 * m) nu) (isSymmetric_diagLast K.toFieldOps (2 * m) nu)
    have h1 := h411.1 m hm (matId K.toFieldOps (2 * m)) (isSymmetric_id K.toFieldOps (2 * m))
      (isInvertible_id K.toFieldOps (2 * m))
    have h2 := h411.1 m hm (diagLast K.toFieldOps (2 * m) nu)
      (isSymmetric_diagLast K.toFieldOps (2 * m) nu)
      (isInvertible_diagLast K.toFieldOps (2 * m) hnu_nz)
    rw [matDet_id, K.mul_one] at h1
    rw [matDet_diagLast K.toFieldOps (2 * m) nu (by omega)] at h2
    have hnl1 := hnl_eq (by omega) (matId K.toFieldOps (2 * m)) (isSymmetric_id K.toFieldOps (2 * m))
    have hnl2 := hnl_eq (by omega) (diagLast K.toFieldOps (2 * m) nu)
      (isSymmetric_diagLast K.toFieldOps (2 * m) nu)
    by_cases hsq : IsSquare K.toFieldOps (signPow K.toFieldOps m)
    . refine Or.inl (And.intro ?_ ?_)
      . rw [hnl1]; exact (h1.1 hsq).2
      . let (Exists.intro r hr) := hsq
        have hr_nz : Ne r K.zero := fun hz =>
          signPow_ne_zero K.toFieldOps m (by rw [<- hr, hz, K.zero_mul])
        have hns : Not (IsSquare K.toFieldOps (K.mul (signPow K.toFieldOps m) nu)) := by
          rw [<- hr, K.mul_comm (K.mul r r) nu]
          exact odd_nonsquare_mul_square_not_square K.toFieldOps hnu hr_nz
        rw [hnl2]; exact (h2.2 hns).2
    . refine Or.inr (And.intro ?_ ?_)
      . rw [hnl1]; exact (h1.2 hsq).2
      . have hsq_prod := odd_nonsquare_mul_nonsquare_isSquare K hodd hsq hnu
        rw [hnl2]; exact (h2.1 hsq_prod).2
  . intro m
    rw [hnl_eq (by omega) (matId K.toFieldOps (2 * m + 1)) (isSymmetric_id K.toFieldOps (2 * m + 1))]
    exact (h411.2 m (matId K.toFieldOps (2 * m + 1)) (isSymmetric_id K.toFieldOps (2 * m + 1))
      (isInvertible_id K.toFieldOps (2 * m + 1))).2

/-- Unified vertex-count theorem for `g_3(F_q)` over EVERY finite field `F_q` (even or odd
characteristic): for any invertible symmetric `3 x 3` matrix `B`, `reducedGraph K B` has
`q^2 + q + 1` vertices, `q + 1` nonlooped vertices, and `q^2` looped vertices. -/
theorem g3_vertex_counts {F : Type} (K : FinField F) (B : Mat F 3 3)
    (hsym : IsSymmetric B) (hinv : IsInvertible K.toFieldOps B) :
    let q := K.elems.length
    (projReps K 3).length = q ^ 2 + q + 1 /\
    (reducedGraph K B hsym).nonloopedCount = q + 1 /\
    (reducedGraph K B hsym).loopedCount = q ^ 2 := by
  intro q
  have hq2 : 2 <= q := finField_card_ge_two K
  have hv : (projReps K 3).length = q ^ 2 + q + 1 := by
    have hmul := projReps_length_mul K 3
    have hcub : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
      have h1 : q ^ 3 = q * q ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
      have h2 : q ^ 2 = q * q := Nat.pow_two q
      have h3 : (q - 1) * (q ^ 2 + q + 1) + (q ^ 2 + q + 1) = q ^ 3 + q ^ 2 + q := by
        have ha := Nat.add_mul (q - 1) 1 (q ^ 2 + q + 1)
        rw [Nat.one_mul, show q - 1 + 1 = q by omega] at ha
        rw [<- ha, Nat.mul_add, Nat.mul_add, Nat.mul_one, <- h1, <- h2]
      have hqp : 1 <= q ^ 3 := Nat.one_le_pow 3 q (by omega)
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (hmul.trans hcub.symm)
  have hnl : (reducedGraph K B hsym).nonloopedCount = q + 1 := by
    letI := K.decEq
    have hproj : IsProjCongruent K.toFieldOps B (matId K.toFieldOps 3) := by
      by_cases h2 : K.add K.one K.one = K.zero
      . exact isProjCongruent_of_congruent K.toFieldOps
          ((lemma3_6_char2_classification K h2).1 3 rfl B hsym hinv)
      . exact lemma3_11_odd_order_projCongr_id K h2 rfl B hsym hinv
    let (Nonempty.intro e) := reducedGraph_projCongr_iso K hsym (isSymmetric_id K.toFieldOps 3) hproj
    rw [loopedGraphIso_nonloopedCount e]
    have hsq : (q - 1) * (q + 1) = q ^ 2 - 1 := by
      have h1 : (q - 1) * (q + 1) + (q + 1) = q ^ 2 + q := by
        have ha := Nat.add_mul (q - 1) 1 (q + 1)
        rw [Nat.one_mul, show q - 1 + 1 = q by omega] at ha
        rw [<- ha, Nat.mul_add, Nat.mul_one, <- Nat.pow_two]
      have hqp : 1 <= q ^ 2 := Nat.one_le_pow 2 q (by omega)
      omega
    by_cases h2 : K.add K.one K.one = K.zero
    . have h410 := ((theorem4_10_char2_nonlooped_count K h2).1 3 (by omega)).1
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (h410.trans hsq.symm)
    . have h411 := (theorem4_11_odd_absolute_points K h2).2 1
        (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3) (isInvertible_id K.toFieldOps 3)
      have hnl_eq : (reducedGraph K (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3)).nonloopedCount =
          (polarityGraph K (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3)).loopedCount := by
        have h46 := (theorem4_6_complement_polarity_graph K (by omega)
          (matId K.toFieldOps 3) (isSymmetric_id K.toFieldOps 3)).1
        dsimp only [LoopedGraph.loopedCount, LoopedGraph.nonloopedCount]
        congr 1; apply List.filter_congr; intro i _
        rw [h46]; dsimp only [LoopedGraph.hasLoop, LoopedGraph.compl]
        exact Bool.not_not _
      rw [hnl_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) (h411.1.trans hsq.symm)
  have hsum := (reducedGraph K B hsym).loopedCount_add_nonloopedCount
  exact And.intro hv (And.intro hnl (by omega))

end PNP.Grout10
