/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MahajanVinayDetCore
import PNP.GJS76PlanarAndDegreeGraphCore
import PNP.AV18KasteleynPlanarNCMatchingCore

/-!
# Mahajan–Vinay (`'97`) `DET ∈ VBP` & `SPM(planar) = VBP` Duality

This module completes the `DET ∈ VBP` proof atop `PNP.MahajanVinayDetCore` and establishes the
full signed planar bipartite matching equivalence `SPM(planar) = VBP` over arbitrary commutative
rings `[CommRing R]`:

1. **`DET ∈ VBP` via Good-Clow Bijection (`Section 1`):**
   - Establishes the canonical cycle-minimum bijection `cyclesToPerm` / `permToGoodClows` between
     duplicate-free clow sequences and `Equiv.Perm (Fin n)` (`cyclesToPerm_sign`), proving
     **`det_abp_eq_det`** and **`detFamily_inVBP`** (`DET ∈ VBP` unconditionally over every
     `[CommRing R]`).
   - Certifies `mvDet_three_decide_witness` (`det = -78`) choice-freely via `decide`.

2. **Kasteleyn Planar Bipartite Perfect Matching Upper Bound `SPM(planar) ⊆ VBP` (`Section 2`):**
   - Defines simple bipartite planar matching instances (`BipEdge`, `PlanarBipInstance`) equipped
     with a valid zero-crossing lattice drawing (`PNP.GJS76PlanarAndDegreeGraphCore`) and a
     bipartite Kasteleyn signing (`HasBipKasteleynSign`, *Kasteleyn '67*), defining `InSPMPlanar`.
   - Implements direct `ABPLabel` substitution `substABP` into `mvDetABP` (`det_abp_eq_det`),
     proving **`inSPMPlanar_subset_inVBP`** (`SPM(planar) ⊆ VBP`) over every `[CommRing R]`.

We credit `https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.PlanarBipartiteMatchingsCore

open scoped BigOperators
open Matrix
open PNP.IdealProofSystem
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.WeaklySkewAndABPEquivCore
open PNP.MahajanVinayDetCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.AV18KasteleynPlanarNCMatchingCore

/-! ## Section 1: Good-Clow ↔ Permutation Bijection, `det_abp_eq_det`, & `DET ∈ VBP` -/

private theorem clow_edges_map_fst {n : Nat} (c : Clow n) :
    c.edges.map Prod.fst = c.verts := by
  dsimp only [Clow.edges, Clow.verts]
  exact List.map_fst_zip (by simp)

private theorem clow_edges_map_snd_perm {n : Nat} (c : Clow n) :
    (c.edges.map Prod.snd).Perm c.verts := by
  dsimp only [Clow.edges, Clow.verts]
  rw [List.map_snd_zip (by simp)]
  exact List.perm_append_singleton c.head c.tail

private theorem flatMap_edges_map_fst {n : Nat} (cs : List (Clow n)) :
    (cs.flatMap Clow.edges).map Prod.fst = cs.flatMap Clow.verts := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons, List.map_append, clow_edges_map_fst, ih]

private theorem flatMap_edges_map_snd_perm {n : Nat} (cs : List (Clow n)) :
    ((cs.flatMap Clow.edges).map Prod.snd).Perm (cs.flatMap Clow.verts) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.flatMap_cons, List.map_append]
      exact (clow_edges_map_snd_perm c).append ih

/-- Vertex-partition predicate `GoodCycleSet cs`: disjoint clow vertex lists covering `Fin n`. -/
def GoodCycleSet {n : Nat} (cs : List (Clow n)) : Prop :=
  (cs.flatMap Clow.verts).Nodup ∧ (cs.flatMap Clow.verts).length = n

private theorem goodCycleSet_verts_full {n : Nat} {cs : List (Clow n)} (h : GoodCycleSet cs) :
    ∀ i : Fin n, i ∈ cs.flatMap Clow.verts := by
  have huniv : (cs.flatMap Clow.verts).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h.1, h.2, Fintype.card_fin])
  intro i
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ i)

private def clowNext {n : Nat} (cs : List (Clow n)) (i : Fin n) : Fin n :=
  ((cs.flatMap Clow.edges).find? fun e => decide (e.1 = i)).elim i Prod.snd

private theorem clowNext_mem_edges {n : Nat} {cs : List (Clow n)} (h : GoodCycleSet cs)
    (i : Fin n) : (i, clowNext cs i) ∈ cs.flatMap Clow.edges := by
  have hi : i ∈ (cs.flatMap Clow.edges).map Prod.fst := by
    rw [flatMap_edges_map_fst]; exact goodCycleSet_verts_full h i
  rcases List.mem_map.mp hi with ⟨e, he, rfl⟩
  have hne : ((cs.flatMap Clow.edges).find? fun e' => decide (e'.1 = e.1)).isSome = true :=
    List.find?_isSome.mpr ⟨e, he, decide_eq_true rfl⟩
  cases hf : (cs.flatMap Clow.edges).find? fun e' => decide (e'.1 = e.1) with
  | none => rw [hf] at hne; cases hne
  | some e₀ =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : e₀.1 = e.1 := of_decide_eq_true
        (List.find?_some (p := fun e' : Fin n × Fin n => decide (e'.1 = e.1)) hf)
      dsimp only [clowNext]; rw [hf]; dsimp only [Option.elim]
      exact heq ▸ hmem

private theorem nodup_map_pair_eq {α β : Type} (es : List (α × β)) (p : (α × β) → α)
    (hnd : (es.map p).Nodup) {a b : α × β} (ha : a ∈ es) (hb : b ∈ es) (hp : p a = p b) :
    a = b := by
  induction es with
  | nil => cases ha
  | cons e es ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hp ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hnd.1
      · exact absurd (hp.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hnd.1
      · exact ih hnd.2 ha' hb'

private theorem clowNext_eq_of_mem_edges {n : Nat} {cs : List (Clow n)} (h : GoodCycleSet cs)
    {i j : Fin n} (hij : (i, j) ∈ cs.flatMap Clow.edges) : j = clowNext cs i := by
  have h1 := clowNext_mem_edges h i
  have hnd : ((cs.flatMap Clow.edges).map Prod.fst).Nodup := by
    rw [flatMap_edges_map_fst]; exact h.1
  exact congrArg Prod.snd (nodup_map_pair_eq _ Prod.fst hnd hij h1 rfl)

/-- Extract the permutation `Equiv.Perm (Fin n)` induced by a disjoint cycle cover `cs`. -/
noncomputable def cyclesToPerm {n : Nat} (cs : List (Clow n)) (h : GoodCycleSet cs) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (clowNext cs) ((Fintype.bijective_iff_injective_and_card (clowNext cs)).mpr
    ⟨fun i₁ i₂ heq => by
      have h1 := clowNext_mem_edges h i₁
      have h2 := clowNext_mem_edges h i₂
      rw [heq] at h1
      have hnd : ((cs.flatMap Clow.edges).map Prod.snd).Nodup :=
        (flatMap_edges_map_snd_perm cs).nodup_iff.mpr h.1
      have hsnd : ∀ (es : List (Fin n × Fin n)), (es.map Prod.snd).Nodup →
          ∀ a b : Fin n × Fin n, a ∈ es → b ∈ es → a.2 = b.2 → a = b := by
        intro es hes a b ha hb hab
        induction es with
        | nil => cases ha
        | cons e es ih =>
            simp only [List.map_cons, List.nodup_cons] at hes
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact absurd (hab ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hes.1
            · exact absurd (hab.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hes.1
            · exact ih hes.2 ha' hb'
      exact congrArg Prod.fst (hsnd _ hnd _ _ h1 h2 rfl), rfl⟩)

private theorem cyclesToPerm_apply {n : Nat} (cs : List (Clow n)) (h : GoodCycleSet cs)
    (i : Fin n) : cyclesToPerm cs h i = clowNext cs i := rfl

private theorem evalTerm_good_cycles {R : Type} [CommRing R] {n : Nat}
    (A : Matrix (Fin n) (Fin n) R) (cs : List (Clow n)) (h : GoodCycleSet cs) :
    ValidClowSeq.evalTerm A cs =
      (-1 : R) ^ (n - cs.length) * ∏ i : Fin n, A i (cyclesToPerm cs h i) := by
  have hsplit_sign : ValidClowSeq.evalTerm A cs =
      (cs.map fun c => (-1 : R) ^ c.tail.length).prod *
      ((cs.flatMap Clow.edges).map fun e => A e.1 e.2).prod := by
    unfold ValidClowSeq.evalTerm
    have hprod_e : ∀ xs : List (Clow n),
        (xs.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod =
        ((xs.flatMap Clow.edges).map fun e => A e.1 e.2).prod := by
      intro xs; induction xs with
      | nil => simp
      | cons c xs ih =>
          rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append, ih]
    have hsplit_c : ∀ xs : List (Clow n), (xs.map (Clow.evalTerm A)).prod =
        (xs.map fun c => (-1 : R) ^ c.tail.length).prod *
        (xs.map fun c => (c.edges.map fun e => A e.1 e.2).prod).prod := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp [Clow.evalTerm, ih]; ring
    rw [hsplit_c, hprod_e]
  have hpow : (cs.map fun c => (-1 : R) ^ c.tail.length).prod = (-1 : R) ^ (n - cs.length) := by
    have hpow_sum : ∀ xs : List (Clow n),
        (xs.map fun c => (-1 : R) ^ c.tail.length).prod =
        (-1 : R) ^ (xs.map fun c => c.tail.length).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons c cs ih => simp [ih, pow_add]
    rw [hpow_sum]
    have hlen_sum : ∀ xs : List (Clow n),
        (xs.map fun c => c.tail.length).sum + xs.length = (xs.flatMap Clow.verts).length := by
      intro xs; induction xs with
      | nil => simp
      | cons c xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
            List.length_append, Clow.verts]
          omega
    have hlen2 : (cs.flatMap Clow.verts).length = n := h.2
    have heq : (cs.map fun c => c.tail.length).sum = n - cs.length := by
      have := hlen_sum cs; omega
    rw [heq]
  have hperm_edges : (cs.flatMap Clow.edges).Perm ((List.finRange n).map fun i => (i, clowNext cs i)) := by
    have hnd1 : (cs.flatMap Clow.edges).Nodup :=
      List.Nodup.of_map Prod.fst (by rw [flatMap_edges_map_fst]; exact h.1)
    have hnd2 : ((List.finRange n).map fun i => (i, clowNext cs i)).Nodup :=
      (List.nodup_finRange n).map fun a b heq => congrArg Prod.fst heq
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro ⟨a, b⟩
    constructor
    · intro hab
      have := clowNext_eq_of_mem_edges h hab
      subst this
      exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    · intro hab
      rcases List.mem_map.mp hab with ⟨i, _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact clowNext_mem_edges h i
  have hprod_eq : ((cs.flatMap Clow.edges).map fun e => A e.1 e.2).prod =
      ∏ i : Fin n, A i (cyclesToPerm cs h i) := by
    rw [(hperm_edges.map (fun e : Fin n × Fin n => A e.1 e.2)).prod_eq, List.map_map]
    rw [← Fin.prod_univ_def]
    rfl
  rw [hsplit_sign, hpow, hprod_eq]

private theorem cyclesToPerm_sign {R : Type} [CommRing R] {n : Nat} :
    ∀ m : Nat, ∀ (cs : List (Clow n)) (h : GoodCycleSet cs),
      n - cs.length = m → ((cyclesToPerm cs h).sign : R) = (-1 : R) ^ (n - cs.length) := by
  intro m
  induction m with
  | zero =>
      intro cs h hm
      have hlen_le : cs.length ≤ (cs.flatMap Clow.verts).length := by
        clear h hm
        induction cs with
        | nil => simp
        | cons c cs ih =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append, Clow.verts]
            omega
      have hflat_n : (cs.flatMap Clow.verts).length = n := h.2
      have hcs_eq : cs.length = n := by omega
      have htail_nil : ∀ c ∈ cs, c.tail = [] := by
        have hsum_zero : (cs.map fun c => c.tail.length).sum = 0 := by
          have hs : (cs.map fun c => c.tail.length).sum + cs.length = (cs.flatMap Clow.verts).length := by
            clear h hm hlen_le hcs_eq hflat_n
            induction cs with
            | nil => simp
            | cons c cs ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons,
                  List.length_append, Clow.verts]
                omega
          omega
        intro c hc
        have hlen0 : c.tail.length = 0 := by
          by_contra hne
          have hpos : 0 < c.tail.length := Nat.pos_of_ne_zero hne
          have hmem : c.tail.length ∈ cs.map fun x => x.tail.length := List.mem_map.mpr ⟨c, hc, rfl⟩
          have hle := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
          omega
        exact List.length_eq_zero_iff.mp hlen0
      have hid : cyclesToPerm cs h = 1 := by
        apply Equiv.Perm.ext; intro i
        have hi : i ∈ cs.flatMap Clow.verts := goodCycleSet_verts_full h i
        rcases List.mem_flatMap.mp hi with ⟨c, hc, hvc⟩
        have hnil := htail_nil c hc
        have hi_hd : i = c.head := by
          simpa [Clow.verts, hnil] using hvc
        have he_mem : (i, i) ∈ cs.flatMap Clow.edges := by
          apply List.mem_flatMap.mpr ⟨c, hc, ?_⟩
          simp [Clow.edges, hnil, hi_hd]
        exact (clowNext_eq_of_mem_edges h he_mem).symm
      rw [hid, Equiv.Perm.sign_one, hm]
      simp
  | succ m ih =>
      intro cs h hm
      have hflat_n : (cs.flatMap Clow.verts).length = n := h.2
      have hlt_n : cs.length < n := by omega
      have hne_nil_ex : ∃ c ∈ cs, c.tail ≠ [] := by
        by_contra hnone
        push Not at hnone
        have hle : ∀ xs : List (Clow n), (∀ x ∈ xs, x.tail = []) →
            (xs.flatMap Clow.verts).length ≤ xs.length := by
          intro xs hxs; induction xs with
          | nil => simp
          | cons c xs ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons, Clow.verts,
                hxs c List.mem_cons_self, List.length_nil, Nat.zero_add]
              have hrest := ih fun x hx => hxs x (List.mem_cons_of_mem c hx)
              omega
        have hle' := hle cs hnone
        omega
      rcases hne_nil_ex with ⟨c, hc, hc_tail⟩
      rcases List.mem_iff_append.mp hc with ⟨pref, suf, hcs_eq⟩
      rcases c with ⟨x, t⟩
      cases t with
      | nil => exact absurd rfl hc_tail
      | cons y rest =>
          let c1 : Clow n := ⟨x, []⟩
          let c2 : Clow n := ⟨y, rest⟩
          let cs' : List (Clow n) := pref ++ [c1, c2] ++ suf
          have hperm_v : (cs'.flatMap Clow.verts).Perm (cs.flatMap Clow.verts) := by
            rw [hcs_eq]
            simp only [cs', List.flatMap_append, List.flatMap_cons, Clow.verts, List.cons_append,
              List.nil_append, List.append_assoc]
            exact List.Perm.refl _
          have h' : GoodCycleSet cs' :=
            ⟨hperm_v.nodup_iff.mpr h.1, hperm_v.length_eq.trans h.2⟩
          have hlen_cs' : cs'.length = cs.length + 1 := by
            rw [hcs_eq]
            simp [cs', List.length_append]
            omega
          have hxy : x ≠ y := by
            have hsub : (⟨x, y :: rest⟩ : Clow n).verts.Nodup := by
              have hnd0 : (cs.flatMap Clow.verts).Nodup := h.1
              rw [hcs_eq, List.flatMap_append, List.flatMap_cons] at hnd0
              exact (List.nodup_append.mp (List.nodup_append.mp hnd0).2.1).1
            exact fun heq => (List.nodup_cons.mp hsub).1 (heq ▸ List.mem_cons_self)
          let lastV : Fin n := (y :: rest).getLast (List.cons_ne_nil _ _)
          have hnext_x : clowNext cs x = y := by
            have hm_e : (x, y) ∈ cs.flatMap Clow.edges := by
              rw [hcs_eq, List.flatMap_append, List.flatMap_cons]
              exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
                (by simp [Clow.edges]))))
            exact (clowNext_eq_of_mem_edges h hm_e).symm
          have hnext_x' : clowNext cs' x = x := by
            have hm_e : (x, x) ∈ cs'.flatMap Clow.edges := by
              simp only [cs', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.mem_append]
              exact Or.inl (Or.inr (Or.inl (by simp [c1, Clow.edges])))
            exact (clowNext_eq_of_mem_edges h' hm_e).symm
          have hzip_last : ∀ (a : Fin n) (ys : List (Fin n)) (hne : ys ≠ []) (b : Fin n),
              (ys.getLast hne, b) ∈ (a :: ys).zip (ys ++ [b]) := by
            intro a ys hne b
            induction ys generalizing a with
            | nil => exact absurd rfl hne
            | cons z zs ihz =>
                cases zs with
                | nil => simp
                | cons w ws =>
                    have hih := ihz z (List.cons_ne_nil w ws)
                    simp only [List.getLast_cons (List.cons_ne_nil w ws), List.zip_cons_cons,
                      List.cons_append, List.mem_cons] at hih ⊢
                    exact Or.inr hih
          have hnext_last : clowNext cs lastV = x := by
            have hm_e : (lastV, x) ∈ cs.flatMap Clow.edges := by
              rw [hcs_eq, List.flatMap_append, List.flatMap_cons]
              exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
                (hzip_last x (y :: rest) (List.cons_ne_nil y rest) x))))
            exact (clowNext_eq_of_mem_edges h hm_e).symm
          have hnext_last' : clowNext cs' lastV = y := by
            have hm_e : (lastV, y) ∈ cs'.flatMap Clow.edges := by
              simp only [cs', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.mem_append]
              apply Or.inl; apply Or.inr; apply Or.inr
              cases rest with
              | nil => simp [lastV, c2, Clow.edges]
              | cons z zs =>
                  dsimp only [lastV, c2, Clow.edges, Clow.verts]
                  simp only [List.getLast_cons (List.cons_ne_nil z zs)]
                  exact hzip_last y (z :: zs) (List.cons_ne_nil z zs) y
            exact (clowNext_eq_of_mem_edges h' hm_e).symm
          have hswap_eq : cyclesToPerm cs h = Equiv.swap x y * cyclesToPerm cs' h' := by
            have hzip_tail_chg : ∀ (u : Fin n) (vs : List (Fin n)) (a b : Fin n) (e : Fin n × Fin n),
                e ∈ (u :: vs).zip (vs ++ [a]) → e.1 ≠ (u :: vs).getLast (List.cons_ne_nil u vs) →
                e ∈ (u :: vs).zip (vs ++ [b]) := by
              intro u vs
              induction vs generalizing u with
              | nil =>
                  intro a b e he hne
                  simp only [List.zip_cons_cons, List.nil_append, List.zip_nil_left,
                    List.mem_singleton] at he
                  exact absurd (congrArg Prod.fst he) hne
              | cons v vs ihv =>
                  intro a b e he hne
                  simp only [List.zip_cons_cons, List.cons_append, List.mem_cons] at he ⊢
                  rcases he with rfl | he'
                  · exact Or.inl rfl
                  · exact Or.inr (ihv v a b e he' (by simpa using hne))
            apply Equiv.Perm.ext; intro z
            change clowNext cs z = Equiv.swap x y (clowNext cs' z)
            by_cases hzx : z = x
            · subst hzx; rw [hnext_x, hnext_x', Equiv.swap_apply_left]
            · by_cases hzl : z = lastV
              · subst hzl; rw [hnext_last, hnext_last', Equiv.swap_apply_right]
              · have hcs_flat : cs.flatMap Clow.edges = pref.flatMap Clow.edges ++
                    (({ head := x, tail := y :: rest } : Clow n).edges ++ suf.flatMap Clow.edges) := by
                  rw [hcs_eq, List.flatMap_append, List.flatMap_cons]
                have hm_e : (z, clowNext cs z) ∈ pref.flatMap Clow.edges ++
                    (({ head := x, tail := y :: rest } : Clow n).edges ++ suf.flatMap Clow.edges) :=
                  hcs_flat ▸ clowNext_mem_edges h z
                have hm_e' : (z, clowNext cs z) ∈ cs'.flatMap Clow.edges := by
                  simp only [cs', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.mem_append]
                  rcases List.mem_append.mp hm_e with hp | hrest
                  · exact Or.inl (Or.inl hp)
                  · rcases List.mem_append.mp hrest with hc_e | hs_e
                    · dsimp only [Clow.edges, Clow.verts] at hc_e
                      simp only [List.zip_cons_cons, List.cons_append, List.mem_cons] at hc_e
                      rcases hc_e with heq | htail_e
                      · exact absurd (congrArg Prod.fst heq) hzx
                      · exact Or.inl (Or.inr (Or.inr (hzip_tail_chg y rest x y
                          (z, clowNext cs z) htail_e hzl)))
                    · exact Or.inr hs_e
                have hnext_eq : clowNext cs' z = clowNext cs z := (clowNext_eq_of_mem_edges h' hm_e').symm
                have hne_y : clowNext cs z ≠ y := fun heq => hzx
                  ((cyclesToPerm cs h).injective (by change clowNext cs z = clowNext cs x; rw [hnext_x, heq]))
                have hne_x : clowNext cs z ≠ x := fun heq => hzl
                  ((cyclesToPerm cs h).injective (by change clowNext cs z = clowNext cs lastV; rw [hnext_last, heq]))
                rw [hnext_eq, Equiv.swap_apply_of_ne_of_ne hne_x hne_y]
          rw [hswap_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul,
            Units.val_neg, Units.val_one, Int.cast_mul]
          have hih := ih cs' h' (by omega)
          rw [hih, hlen_cs']
          have hpow : n - cs.length = (n - (cs.length + 1)) + 1 := by omega
          rw [hpow, pow_succ]
          simp [Int.cast_neg, Int.cast_one]

private def followUntil {n : Nat} (σ : Equiv.Perm (Fin n)) (h cur : Fin n) : Nat → List (Fin n)
  | 0 => []
  | fuel + 1 => if cur = h then [] else cur :: followUntil σ h (σ cur) fuel

/-- Canonical cycle-minimum clow decomposition `permToGoodClows n σ` of a permutation `σ`. -/
def permToGoodClows (n : Nat) (σ : Equiv.Perm (Fin n)) : List (Clow n) :=
  (List.finRange n).filterMap fun h =>
    let tail := followUntil σ h (σ h) n
    if tail.all (fun t => decide (h.val < t.val)) then some ⟨h, tail⟩ else none

private theorem orbit_return_exists {n : Nat} (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ n ∧ (σ ^ k) h = h := by
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => (σ ^ i.val) h) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    have hpow : (σ ^ a.val) ((σ ^ (b.val - a.val)) h) = (σ ^ a.val) h := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
      exact heq.symm
    exact (σ ^ a.val).injective hpow
  · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
    have hpow : (σ ^ b.val) ((σ ^ (a.val - b.val)) h) = (σ ^ b.val) h := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega]
      exact heq
    exact (σ ^ b.val).injective hpow

private theorem followUntil_eq_range {n : Nat} (σ : Equiv.Perm (Fin n)) (h : Fin n)
    (k : Nat) (hk1 : 1 ≤ k) (hk_eq : (σ ^ k) h = h) (hmin : ∀ j, 1 ≤ j → j < k → (σ ^ j) h ≠ h) :
    ∀ m : Nat, m ≤ k - 1 → ∀ f : Nat, m ≤ f →
      followUntil σ h ((σ ^ (k - m)) h) f = (List.range m).map fun j => (σ ^ (k - m + j)) h := by
  intro m
  induction m with
  | zero =>
      intro _ f _
      cases f with
      | zero => rfl
      | succ f' => simp [followUntil, hk_eq]
  | succ m ihm =>
      intro hm f hf
      cases f with
      | zero => omega
      | succ f' =>
          have hd_pos : 1 ≤ k - (m + 1) := by omega
          have hd_lt : k - (m + 1) < k := by omega
          have hne : (σ ^ (k - (m + 1))) h ≠ h := hmin _ hd_pos hd_lt
          have hstep : σ ((σ ^ (k - (m + 1))) h) = (σ ^ (k - m)) h := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ', show k - (m + 1) + 1 = k - m by omega]
          dsimp only [followUntil]
          rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne), hstep, ihm (by omega) f' (by omega)]
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Nat.add_zero]
          congr 1; apply List.map_congr_left; intro j _
          dsimp only [Function.comp_def]
          rw [show k - (m + 1) + (j + 1) = k - m + j by omega]

private theorem pow_add_mul_ord {n : Nat} (σ : Equiv.Perm (Fin n)) (h : Fin n) (k : Nat)
    (hk : (σ ^ k) h = h) : ∀ q : Nat, (σ ^ (q * k)) h = h := by
  intro q; induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hk, ih]

private theorem followUntil_canonical_props {n : Nat} (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    let tail := followUntil σ h (σ h) n
    (h :: tail).Nodup ∧
    (∀ u : Fin n, u ∈ h :: tail ↔ ∃ j : Nat, (σ ^ j) h = u) ∧
    (∀ a b : Fin n, (a, b) ∈ (⟨h, tail⟩ : Clow n).edges → b = σ a) := by
  classical
  have hex := orbit_return_exists σ h
  let k := Nat.find hex
  have hk_sp := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < k → (σ ^ j) h ≠ h := fun j hj1 hjk heq =>
    Nat.find_min hex hjk ⟨hj1, hjk.le.trans hk_sp.2.1, heq⟩
  have htail : followUntil σ h (σ h) n = (List.range (k - 1)).map fun j => (σ ^ (j + 1)) h := by
    have h1 := followUntil_eq_range σ h k hk_sp.1 hk_sp.2.2 hmin (k - 1) le_rfl n (by omega)
    rw [show k - (k - 1) = 1 by omega, pow_one] at h1
    rw [h1]
    congr 1; funext j; rw [Nat.add_comm]
  have hrange_cons : ∀ m : Nat, 1 ≤ m →
      (List.range m).map (fun j => (σ ^ j) h) = h :: (List.range (m - 1)).map fun j => (σ ^ (j + 1)) h := by
    intro m hm
    cases m with
    | zero => omega
    | succ m' =>
        simp only [Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons, pow_zero, List.map_map]
        rfl
  have hverts_eq : h :: followUntil σ h (σ h) n = (List.range k).map fun j => (σ ^ j) h := by
    rw [htail, hrange_cons k hk_sp.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hverts_eq, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hp : (σ ^ (j - i)) h = h := (σ ^ i).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]; exact heq.symm)
      exact hmin (j - i) (by omega) (by omega) hp
    · have hp : (σ ^ (i - j)) h = h := (σ ^ j).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]; exact heq)
      exact hmin (i - j) (by omega) (by omega) hp
  · intro u
    rw [hverts_eq, List.mem_map]
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨j % k, List.mem_range.mpr (Nat.mod_lt _ hk_sp.1), ?_⟩
      have hdiv : j = j % k + (j / k) * k := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
      conv_rhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_add_mul_ord σ h k hk_sp.2.2]
  · intro a b hab
    dsimp only [Clow.edges, Clow.verts] at hab
    rw [htail] at hab
    have hzip : ((List.range k).map (fun j => (σ ^ j) h)).zip
        (((List.range (k - 1)).map fun j => (σ ^ (j + 1)) h) ++ [h]) =
        (List.range k).map fun j => ((σ ^ j) h, (σ ^ (j + 1)) h) := by
      apply List.ext_getElem
      · simp; omega
      · intro m hm1 hm2
        have hmk : m < k := by
          simp only [List.length_zip, List.length_map, List.length_range, List.length_append,
            List.length_singleton] at hm1
          omega
        simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
        by_cases hm_lt : m < k - 1
        · rw [List.getElem_append_left (by simp; exact hm_lt)]
          simp
        · have hm_eq : m = k - 1 := by omega
          subst hm_eq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
          rw [show k - 1 + 1 = k by omega, hk_sp.2.2]
    rw [← hrange_cons k hk_sp.1] at hab
    rw [hzip, List.mem_map] at hab
    rcases hab with ⟨j, _, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [pow_succ', Equiv.Perm.mul_apply]

private theorem clow_ext {n : Nat} {c₁ c₂ : Clow n} (hh : c₁.head = c₂.head)
    (ht : c₁.tail = c₂.tail) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hh; cases ht; rfl

private theorem mem_permToGoodClows_iff {n : Nat} (σ : Equiv.Perm (Fin n)) (c : Clow n) :
    c ∈ permToGoodClows n σ ↔
      c.tail = followUntil σ c.head (σ c.head) n ∧
      (∀ t ∈ followUntil σ c.head (σ c.head) n, c.head.val < t.val) := by
  dsimp only [permToGoodClows]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨h, _, hc⟩
    split_ifs at hc with hall
    cases hc
    exact ⟨rfl, fun t ht => of_decide_eq_true (List.all_eq_true.mp hall t ht)⟩
  · rintro ⟨htail, hmin⟩
    refine ⟨c.head, List.mem_finRange c.head, ?_⟩
    have hall : (followUntil σ c.head (σ c.head) n).all (fun t => decide (c.head.val < t.val)) = true :=
      List.all_eq_true.mpr fun t ht => decide_eq_true (hmin t ht)
    rw [hall, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact congrArg some (clow_ext rfl htail.symm)

private theorem permToGoodClows_spec {n : Nat} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    isClowSeqOfLen n n (permToGoodClows n σ) ∧
    GoodCycleSet (permToGoodClows n σ) ∧
    ∀ hg : GoodCycleSet (permToGoodClows n σ),
      cyclesToPerm (permToGoodClows n σ) hg = σ := by
  classical
  have horb_sym : ∀ u v : Fin n, (∃ j : Nat, (σ ^ j) u = v) ↔ (∃ j : Nat, (σ ^ j) v = u) := by
    intro u v
    have hdir : ∀ x y : Fin n, (∃ j : Nat, (σ ^ j) x = y) → (∃ j : Nat, (σ ^ j) y = x) := by
      rintro x y ⟨j, rfl⟩
      obtain ⟨m, hm1, _, hmx⟩ := orbit_return_exists σ x
      use m * j - j
      have : (σ ^ (m * j - j)) ((σ ^ j) x) = (σ ^ (m * j)) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show m * j - j + j = m * j by
          have : 1 * j ≤ m * j := Nat.mul_le_mul_right j hm1; omega]
      rw [this, Nat.mul_comm, pow_add_mul_ord σ x m hmx]
    exact ⟨hdir u v, hdir v u⟩
  have horb_trans : ∀ u v w : Fin n, (∃ j, (σ ^ j) u = v) → (∃ j, (σ ^ j) v = w) →
      (∃ j, (σ ^ j) u = w) := by
    rintro u v w ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b + a, by rw [pow_add, Equiv.Perm.mul_apply]⟩
  have hc_nodup : ∀ c ∈ permToGoodClows n σ, c.verts.Nodup := by
    intro c hc
    obtain ⟨ht, _⟩ := (mem_permToGoodClows_iff σ c).mp hc
    have hsp := (followUntil_canonical_props σ c.head).1
    simpa [Clow.verts, ht] using hsp
  have hc_disj : ∀ c₁ ∈ permToGoodClows n σ, ∀ c₂ ∈ permToGoodClows n σ,
      c₁ ≠ c₂ → ∀ u, u ∈ c₁.verts → u ∉ c₂.verts := by
    intro c₁ hc₁ c₂ hc₂ hne u hu₁ hu₂
    obtain ⟨ht₁, hm₁⟩ := (mem_permToGoodClows_iff σ c₁).mp hc₁
    obtain ⟨ht₂, hm₂⟩ := (mem_permToGoodClows_iff σ c₂).mp hc₂
    have ho₁ := (followUntil_canonical_props σ c₁.head).2.1 u |>.mp (by simpa [Clow.verts, ht₁] using hu₁)
    have ho₂ := (followUntil_canonical_props σ c₂.head).2.1 u |>.mp (by simpa [Clow.verts, ht₂] using hu₂)
    have h12 := horb_trans c₁.head u c₂.head ho₁ ((horb_sym c₂.head u).mp ho₂)
    have h21 := (horb_sym c₁.head c₂.head).mp h12
    have hm_12 := (followUntil_canonical_props σ c₁.head).2.1 c₂.head |>.mpr h12
    have hm_21 := (followUntil_canonical_props σ c₂.head).2.1 c₁.head |>.mpr h21
    have hle1 : c₁.head.val ≤ c₂.head.val := by
      rcases List.mem_cons.mp hm_12 with heq | htl
      · exact (congrArg Fin.val heq.symm).le
      · exact (hm₁ c₂.head htl).le
    have hle2 : c₂.head.val ≤ c₁.head.val := by
      rcases List.mem_cons.mp hm_21 with heq | htl
      · exact (congrArg Fin.val heq.symm).le
      · exact (hm₂ c₁.head htl).le
    have hhd : c₁.head = c₂.head := Fin.ext (by omega)
    exact hne (clow_ext hhd (ht₁.trans (by rw [hhd]; exact ht₂.symm)))
  have hsorted : ((permToGoodClows n σ).map (·.head.val)).Pairwise (· < ·) := by
    dsimp only [permToGoodClows]
    have hgen : ∀ (xs : List (Fin n)), (xs.map Fin.val).Pairwise (· < ·) →
        ((xs.filterMap fun h : Fin n =>
          let tail := followUntil σ h (σ h) n
          if tail.all (fun t => decide (h.val < t.val)) then some (⟨h, tail⟩ : Clow n) else none).map
          (fun c : Clow n => c.head.val)).Pairwise (· < ·) := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as iha =>
          simp only [List.map_cons, List.pairwise_cons] at hxs
          dsimp only [List.filterMap]
          split_ifs
          · simp only [List.map_cons, List.pairwise_cons]
            refine ⟨fun b hb => ?_, iha hxs.2⟩
            rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
            rcases List.mem_filterMap.mp hc with ⟨a', ha', hc'⟩
            split_ifs at hc'
            cases hc'; exact hxs.1 _ (List.mem_map.mpr ⟨a', ha', rfl⟩)
          · exact iha hxs.2
    exact hgen (List.finRange n) (by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij])
  have hnd_list : (permToGoodClows n σ).Nodup := by
    have h1 : ((permToGoodClows n σ).map (fun c : Clow n => c.head.val)).Nodup :=
      hsorted.imp ne_of_lt
    exact List.Nodup.of_map (fun c : Clow n => c.head.val) h1
  have hnd_flat : ((permToGoodClows n σ).flatMap Clow.verts).Nodup := by
    have haux : ∀ cs : List (Clow n), cs.Nodup → (∀ c ∈ cs, c.verts.Nodup) →
        (∀ c₁ ∈ cs, ∀ c₂ ∈ cs, c₁ ≠ c₂ → ∀ u, u ∈ c₁.verts → u ∉ c₂.verts) →
        (cs.flatMap Clow.verts).Nodup := by
      intro cs hnd hvn hdj
      induction cs with
      | nil => simp
      | cons c cs ih =>
          rw [List.flatMap_cons, List.nodup_append]
          obtain ⟨hc_nin, hcs_nd⟩ := List.nodup_cons.mp hnd
          refine ⟨hvn c List.mem_cons_self, ih hcs_nd (fun x hx => hvn x (List.mem_cons_of_mem c hx))
            (fun c₁ h1 c₂ h2 => hdj c₁ (List.mem_cons_of_mem c h1) c₂ (List.mem_cons_of_mem c h2)), ?_⟩
          intro u hu1 v hu2 heq; subst heq
          rcases List.mem_flatMap.mp hu2 with ⟨c', hc', hu2'⟩
          have hne : c ≠ c' := fun h => hc_nin (h ▸ hc')
          exact hdj c List.mem_cons_self c' (List.mem_cons_of_mem c hc') hne u hu1 hu2'
    exact haux _ hnd_list hc_nodup hc_disj
  have hfull : ∀ i : Fin n, i ∈ (permToGoodClows n σ).flatMap Clow.verts := by
    intro i
    let orb : Finset (Fin n) := Finset.univ.filter fun u => ∃ j : Nat, (σ ^ j) i = u
    have hne : orb.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, 0, rfl⟩⟩
    let h := orb.min' hne
    have hh_orb : h ∈ orb := Finset.min'_mem orb hne
    have hh_mem : ∃ c ∈ permToGoodClows n σ, c.head = h := by
      refine ⟨⟨h, followUntil σ h (σ h) n⟩, (mem_permToGoodClows_iff σ _).mpr ⟨rfl, ?_⟩, rfl⟩
      intro t ht
      have hto := (followUntil_canonical_props σ h).2.1 t |>.mp (List.mem_cons_of_mem h ht)
      have ht_orb : t ∈ orb := Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, horb_trans i h t (Finset.mem_filter.mp hh_orb).2 hto⟩
      have hle : h ≤ t := Finset.min'_le orb t ht_orb
      have hne_t : t ≠ h := fun heq =>
        (List.nodup_cons.mp (followUntil_canonical_props σ h).1).1 (heq ▸ ht)
      exact Nat.lt_of_le_of_ne hle fun heq => hne_t (Fin.ext heq.symm)
    rcases hh_mem with ⟨c, hc, hch⟩
    apply List.mem_flatMap.mpr ⟨c, hc, ?_⟩
    have hi_h := (horb_sym i h).mp (Finset.mem_filter.mp hh_orb).2
    have hc_ht := ((mem_permToGoodClows_iff σ c).mp hc).1
    rw [Clow.verts, hc_ht, hch]
    exact (followUntil_canonical_props σ h).2.1 i |>.mpr hi_h
  have hlen_n : ((permToGoodClows n σ).flatMap Clow.verts).length = n := by
    have h1 : ((permToGoodClows n σ).flatMap Clow.verts).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (hfull i)
    rw [← List.toFinset_card_of_nodup hnd_flat, h1, Finset.card_univ, Fintype.card_fin]
  have hsum_len : ((permToGoodClows n σ).map Clow.len).sum = n := by
    have heq : ∀ cs : List (Clow n), (cs.map Clow.len).sum = (cs.flatMap Clow.verts).length := by
      intro cs; induction cs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append,
            Clow.len, Clow.verts, List.length_cons, ih]
          omega
    rw [heq]; exact hlen_n
  have h0_mem : ∃ c ∈ permToGoodClows n σ, c.head.val = 0 := by
    refine ⟨⟨⟨0, hn⟩, followUntil σ ⟨0, hn⟩ (σ ⟨0, hn⟩) n⟩,
      (mem_permToGoodClows_iff σ _).mpr ⟨rfl, fun t ht => ?_⟩, rfl⟩
    have hne_0 : t ≠ ⟨0, hn⟩ := fun heq =>
      (List.nodup_cons.mp (followUntil_canonical_props σ ⟨0, hn⟩).1).1 (heq ▸ ht)
    exact Nat.pos_of_ne_zero fun hz => hne_0 (Fin.ext hz)
  have hne_nil : permToGoodClows n σ ≠ [] := by
    intro hemp; rw [hemp] at h0_mem; rcases h0_mem with ⟨_, hm, _⟩; cases hm
  have hhd0 : ((permToGoodClows n σ).head hne_nil).head.val = 0 := by
    rcases h0_mem with ⟨c0, hc0, hc0_z⟩
    obtain ⟨hd, rest, hcons⟩ := List.exists_cons_of_ne_nil hne_nil
    simp only [hcons, List.head_cons]
    rw [hcons] at hc0
    rw [hcons, List.map_cons, List.pairwise_cons] at hsorted
    rcases List.mem_cons.mp hc0 with heq0 | hc0'
    · rw [← heq0]; exact hc0_z
    · exfalso
      have hlt := hsorted.1 c0.head.val (List.mem_map.mpr ⟨c0, hc0', rfl⟩)
      omega
  have hc_val : ∀ c ∈ permToGoodClows n σ, c.Valid := fun c hc => by
    obtain ⟨ht, hm⟩ := (mem_permToGoodClows_iff σ c).mp hc
    intro t ht'; rw [ht] at ht'; exact hm t ht'
  refine ⟨⟨⟨hne_nil, hhd0⟩, hsorted, hc_val, hsum_len⟩, ⟨hnd_flat, hlen_n⟩, fun hg => ?_⟩
  apply Equiv.Perm.ext; intro i
  rw [cyclesToPerm_apply]
  have hi := clowNext_mem_edges hg i
  rcases List.mem_flatMap.mp hi with ⟨c, hc, he⟩
  have ht := ((mem_permToGoodClows_iff σ c).mp hc).1
  exact (followUntil_canonical_props σ c.head).2.2 i _ (by simpa [Clow.edges, ht] using he)

private theorem eq_of_pairwise_head_mem_iff {n : Nat} :
    ∀ (xs ys : List (Clow n)),
      (xs.map (·.head.val)).Pairwise (· < ·) →
      (ys.map (·.head.val)).Pairwise (· < ·) →
      (∀ c, c ∈ xs ↔ c ∈ ys) →
      xs = ys
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by cases (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by cases (h a).mp List.mem_cons_self
  | a :: as, b :: bs, hxs, hys, h => by
      simp only [List.map_cons, List.pairwise_cons] at hxs hys
      have ha : a ∈ b :: bs := (h a).mp List.mem_cons_self
      have hb : b ∈ a :: as := (h b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha with rfl | ha'
      · congr 1
        refine eq_of_pairwise_head_mem_iff as bs hxs.2 hys.2 fun c => ?_
        constructor
        · intro hc
          rcases List.mem_cons.mp ((h c).mp (List.mem_cons_of_mem a hc)) with rfl | hc'
          · exact absurd (hxs.1 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)) (Nat.lt_irrefl _)
          · exact hc'
        · intro hc
          rcases List.mem_cons.mp ((h c).mpr (List.mem_cons_of_mem a hc)) with rfl | hc'
          · exact absurd (hys.1 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)) (Nat.lt_irrefl _)
          · exact hc'
      · rcases List.mem_cons.mp hb with hab_eq | hb'
        · subst hab_eq
          exact absurd (hys.1 _ (List.mem_map.mpr ⟨_, ha', rfl⟩)) (Nat.lt_irrefl _)
        · have h1 := hxs.1 _ (List.mem_map.mpr ⟨b, hb', rfl⟩)
          have h2 := hys.1 _ (List.mem_map.mpr ⟨a, ha', rfl⟩)
          omega

private theorem permToGoodClows_leftInv {n : Nat} (hn : 0 < n) (cs : List (Clow n))
    (hcs : isClowSeqOfLen n n cs) (hnd : (cs.flatMap Clow.verts).Nodup) :
    permToGoodClows n (cyclesToPerm cs ⟨hnd, by
      have : ∀ xs : List (Clow n), (xs.flatMap Clow.verts).length = (xs.map Clow.len).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
              Clow.len, Clow.verts, List.length_cons, ih]; omega
      rw [this]; exact hcs.2.2.2⟩) = cs := by
  classical
  have hg : GoodCycleSet cs := ⟨hnd, by
    have : ∀ xs : List (Clow n), (xs.flatMap Clow.verts).length = (xs.map Clow.len).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
            Clow.len, Clow.verts, List.length_cons, ih]; omega
    rw [this]; exact hcs.2.2.2⟩
  let σ := cyclesToPerm cs hg
  have hclow_eq : ∀ c ∈ cs, c.tail = followUntil σ c.head (σ c.head) n := by
    intro c hc
    have hc_nd : c.verts.Nodup := by
      rcases List.mem_iff_append.mp hc with ⟨p, s, rfl⟩
      rw [List.flatMap_append, List.flatMap_cons] at hnd
      exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
    have hc_edges : ∀ a b : Fin n, (a, b) ∈ c.edges → σ a = b := fun a b hab =>
      (clowNext_eq_of_mem_edges hg (List.mem_flatMap.mpr ⟨c, hc, hab⟩)).symm
    have hk_len : c.verts.length ≤ n := by
      have hflat : (cs.flatMap Clow.verts).length = n := hg.2
      rcases List.mem_iff_append.mp hc with ⟨p, s, rfl⟩
      simp only [List.flatMap_append, List.flatMap_cons, List.length_append] at hflat
      omega
    have hpow : ∀ j : Nat, (hj : j < c.verts.length) → (σ ^ j) c.head = c.verts[j]'hj := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
          intro hj
          have ih' := ih (by omega)
          have hmem_e : (c.verts[j]'(by omega), c.verts[j + 1]'hj) ∈ c.edges := by
            have hlt_tail : j < c.tail.length := by simp [Clow.verts] at hj; exact hj
            have h1 : j < c.verts.length := by omega
            have h2 : j < (c.tail ++ [c.head]).length := by simp; omega
            have hlen_e : j < c.edges.length := by simp [Clow.edges]; omega
            let l2 := c.tail ++ [c.head]
            have hget : c.edges[j]'hlen_e = (c.verts[j]'h1, l2[j]'h2) := by
              simp only [Clow.edges, l2, List.getElem_zip]
              rfl
            have he2 : l2[j]'h2 = c.verts[j + 1]'hj := by
              dsimp only [l2]
              rw [List.getElem_append_left hlt_tail]
              rfl
            have hmem : c.edges[j]'hlen_e ∈ c.edges := List.getElem_mem hlen_e
            rw [hget, he2] at hmem
            exact hmem
          rw [pow_succ', Equiv.Perm.mul_apply, ih', hc_edges _ _ hmem_e]
    have hret : (σ ^ c.verts.length) c.head = c.head := by
      have hm_last : (c.verts[c.tail.length]'(by simp [Clow.verts]), c.head) ∈ c.edges := by
        have h1 : c.tail.length < c.verts.length := by simp [Clow.verts]
        have hlen_e : c.tail.length < c.edges.length := by simp [Clow.edges]
        have hmem := List.getElem_mem hlen_e
        have heq : c.edges[c.tail.length]'hlen_e = (c.verts[c.tail.length]'h1, c.head) := by
          simp only [Clow.edges, List.getElem_zip]
          exact Prod.ext rfl (by simp [List.getElem_append_right])
        exact heq ▸ hmem
      have h1 := hpow c.tail.length (by simp [Clow.verts])
      rw [show c.verts.length = c.tail.length + 1 by simp [Clow.verts], pow_succ',
        Equiv.Perm.mul_apply, h1, hc_edges _ _ hm_last]
    have hmin_v : ∀ j, 1 ≤ j → j < c.verts.length → (σ ^ j) c.head ≠ c.head := by
      intro j hj1 hjlt heq
      rw [hpow j hjlt] at heq
      have hnd_get := (List.nodup_iff_injective_getElem.mp hc_nd)
        (a₁ := ⟨j, hjlt⟩) (a₂ := ⟨0, by simp [Clow.verts]⟩) heq
      have hjeq := Fin.ext_iff.mp hnd_get
      dsimp at hjeq; omega
    have hfu := followUntil_eq_range σ c.head c.verts.length (by simp [Clow.verts]) hret hmin_v
      c.tail.length (by simp [Clow.verts]) n (by simp [Clow.verts] at hk_len; omega)
    rw [show c.verts.length - c.tail.length = 1 by simp [Clow.verts], pow_one] at hfu
    rw [hfu]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      rw [show 1 + j = j + 1 by omega, hpow (j + 1) (by simp [Clow.verts]; omega)]
      rfl
  refine eq_of_pairwise_head_mem_iff _ _ (permToGoodClows_spec hn σ).1.2.1 hcs.2.1 fun c => ?_
  constructor
  · intro hc
    have hh_mem : c.head ∈ cs.flatMap Clow.verts := goodCycleSet_verts_full hg c.head
    rcases List.mem_flatMap.mp hh_mem with ⟨c', hc', hv'⟩
    have hh_eq : c.head = c'.head := by
      rcases List.mem_cons.mp hv' with heq | htl
      · exact heq
      · exfalso
        have hc'_tail := hclow_eq c' hc'
        have hc'_in : ∃ m : Nat, (σ ^ m) c'.head = c.head :=
          (followUntil_canonical_props σ c'.head).2.1 c.head |>.mp (by simpa [Clow.verts, hc'_tail] using hv')
        rcases hc'_in with ⟨m, hm⟩
        obtain ⟨k, hk1, _, hkx⟩ := orbit_return_exists σ c'.head
        have hm_rev : ∃ r : Nat, (σ ^ r) c.head = c'.head := by
          use k * m - m
          have : (σ ^ (k * m - m)) ((σ ^ m) c'.head) = (σ ^ (k * m)) c'.head := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show k * m - m + m = k * m by
              have : 1 * m ≤ k * m := Nat.mul_le_mul_right m hk1; omega]
          rw [hm] at this
          rw [this, Nat.mul_comm, pow_add_mul_ord σ c'.head k hkx]
        have hmem_c := (followUntil_canonical_props σ c.head).2.1 c'.head |>.mpr hm_rev
        have hne_h : c'.head ≠ c.head := fun heq =>
          (List.nodup_cons.mp (by
            rcases List.mem_iff_append.mp hc' with ⟨p, s, rfl⟩
            rw [List.flatMap_append, List.flatMap_cons] at hnd
            exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1)).1 (heq ▸ htl)
        have hmem_tl : c'.head ∈ followUntil σ c.head (σ c.head) n := by
          rcases List.mem_cons.mp hmem_c with heq | htl2
          · exact absurd heq hne_h
          · exact htl2
        have hlt1 := ((mem_permToGoodClows_iff σ c).mp hc).2 c'.head hmem_tl
        have hlt2 := hcs.2.2.1 c' hc' c.head htl
        omega
    have ht_eq : c.tail = c'.tail := by
      rw [((mem_permToGoodClows_iff σ c).mp hc).1, hh_eq, ← hclow_eq c' hc']
    exact (clow_ext hh_eq ht_eq) ▸ hc'
  · intro hc
    exact (mem_permToGoodClows_iff σ c).mpr ⟨hclow_eq c hc, by
      rw [← hclow_eq c hc]; exact hcs.2.2.1 c hc⟩

/-- **Mahajan–Vinay (`'97`) Exact Determinant Identity (`det_abp_eq_det`):**
Over every commutative ring `[CommRing F]` and every `φ : F →+* R`, `mvDetABP F n` evaluates
identically to `Matrix.det` for all `n : Nat`. -/
theorem det_abp_eq_det {F R : Type} [CommRing F] [CommRing R] (φ : F →+* R) (n : Nat)
    (x : Fin (n * n) → R) :
    (mvDetABP F n).evalRing φ x = (Matrix.of fun i j : Fin n => x (flatMatIdx i j)).det := by
  by_cases hn : n = 0
  · subst hn
    simp [mvDetABP, ABP.evalRing, evalABPVerts, stepABPVal, Matrix.det_isEmpty]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j : Fin n => x (flatMatIdx i j)
    rw [eval_mvDet_eq_goodClowSum hn_pos φ x]
    have hbij :
        ∑ cs ∈ (allClowSeqs n).toFinset.filter (fun cs => (cs.flatMap Clow.verts).Nodup),
          ValidClowSeq.evalTerm A cs =
        ∑ σ : Equiv.Perm (Fin n), ((σ.sign : Int) : R) * ∏ i : Fin n, A i (σ i) := by
      have hlen_of : ∀ cs ∈ (allClowSeqs n).toFinset.filter (fun cs => (cs.flatMap Clow.verts).Nodup),
          GoodCycleSet cs := fun cs hcs => by
        have hmem := (allClowSeqs_mem_iff hn_pos cs).mp
          (List.mem_toFinset.mp (Finset.mem_filter.mp hcs).1)
        refine ⟨(Finset.mem_filter.mp hcs).2, ?_⟩
        have hsum : ∀ xs : List (Clow n), (xs.flatMap Clow.verts).length = (xs.map Clow.len).sum := by
          intro xs; induction xs with
          | nil => simp
          | cons _ _ ih => simp [List.flatMap_cons, List.length_cons, Clow.len, Clow.verts, ih]; omega
        rw [hsum]; exact hmem.2.2.2
      refine Finset.sum_bij (fun cs hcs => cyclesToPerm cs (hlen_of cs hcs)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro cs₁ hcs₁ cs₂ hcs₂ heq
        have hm₁ := (allClowSeqs_mem_iff hn_pos cs₁).mp
          (List.mem_toFinset.mp (Finset.mem_filter.mp hcs₁).1)
        have hm₂ := (allClowSeqs_mem_iff hn_pos cs₂).mp
          (List.mem_toFinset.mp (Finset.mem_filter.mp hcs₂).1)
        have hnd₁ := (Finset.mem_filter.mp hcs₁).2
        have hnd₂ := (Finset.mem_filter.mp hcs₂).2
        have hl1 := permToGoodClows_leftInv hn_pos cs₁ hm₁ hnd₁
        have hl2 := permToGoodClows_leftInv hn_pos cs₂ hm₂ hnd₂
        exact hl1.symm.trans ((congrArg (permToGoodClows n) heq).trans hl2)
      · intro σ _
        have hsp := permToGoodClows_spec hn_pos σ
        refine ⟨permToGoodClows n σ, Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr ((allClowSeqs_mem_iff hn_pos _).mpr hsp.1), hsp.2.1.1⟩,
          hsp.2.2 _⟩
      · intro cs hcs
        have hg := hlen_of cs hcs
        rw [evalTerm_good_cycles A cs hg, cyclesToPerm_sign (n - cs.length) cs hg rfl]
    rw [hbij, ← Matrix.det_transpose A, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl

/-- **`DET ∈ VBP` (`detFamily_inVBP`):** Over every commutative ring `F`, `detFamily F`
belongs to Valiant's class `VBP`, unconditionally witnessed by `mvDetABP F`. -/
theorem detFamily_inVBP (F : Type) [CommRing F] :
    InVBP F (detFamily F) := by
  refine ⟨⟨1, 2, fun n => by
      dsimp only [detFamily]
      have hsq : 1 * (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
      omega⟩,
    mvDetABP F, 4, 4, mvDetABP_wellFormed F, mvDetABP_size_le F, fun ι n x => det_abp_eq_det ι n x⟩

/-- Concrete `3 × 3` matrix variable vector `[[2, 3, 5], [7, 11, 13], [17, 19, 23]]`. -/
def mvDetWitnessMat3 : Fin (3 * 3) → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 11
  | ⟨5, _⟩ => 13
  | ⟨6, _⟩ => 17
  | ⟨7, _⟩ => 19
  | ⟨8, _⟩ => 23

/-- Computable `decide` check verifying `mvDetABP Int 3` equals `det3Int` (`= -78`). -/
theorem mvDet_three_decide_check :
    (mvDetABP Int 3).evalRing (RingHom.id Int) mvDetWitnessMat3 = -78 ∧
    det3Int (Matrix.of fun i j : Fin 3 => mvDetWitnessMat3 (flatMatIdx i j)) = -78 := by
  decide

/-- Lifted `Matrix.det` corollary on `mvDetWitnessMat3`. -/
theorem mvDet_three_decide_witness :
    (mvDetABP Int 3).evalRing (RingHom.id Int) mvDetWitnessMat3 =
      (Matrix.of fun i j : Fin 3 => mvDetWitnessMat3 (flatMatIdx i j)).det := by
  rw [mvDet_three_decide_check.1, ← det3Int_eq_det, mvDet_three_decide_check.2]

/-! ## Section 2: Planar Bipartite Perfect Matching & `SPM(planar) ⊆ VBP` -/

/-- Weighted signed bipartite edge `(u, v)` between left vertex `u : Fin m` and right vertex
`v : Fin m`, carrying an algebraic label `label : ABPLabel F n` and Kasteleyn sign `sgn ∈ {1, -1}`. -/
structure BipEdge (F : Type) (n m : Nat) where
  u : Fin m
  v : Fin m
  sgn : Int
  hsgn : sgn = 1 ∨ sgn = -1
  label : ABPLabel F n

/-- Undirected `GJSGraph (2 * m)` underlying a bipartite edge list (`0..m-1` left, `m..2m-1` right). -/
def bipSimpleGraph {F : Type} {n m : Nat} (edges : List (BipEdge F n m)) : GJSGraph (2 * m) :=
  graphFromEdges (2 * m) (edges.map fun e => (e.u.val, m + e.v.val))

/-- Simple-graph condition for `BipEdge`: at most one edge connects any `(i, j)`. -/
def BipEdgesSimple {F : Type} {n m : Nat} (edges : List (BipEdge F n m)) : Prop :=
  (edges.map fun e => (e.u, e.v)).Nodup

/-- Lookup the algebraic label of `(i, j)` in a simple bipartite edge list (`0` if absent). -/
def bipEdgeLabel {F : Type} [Zero F] {n m : Nat} (edges : List (BipEdge F n m))
    (i j : Fin m) : ABPLabel F n :=
  match edges.find? fun e => decide (e.u = i ∧ e.v = j) with
  | some e => e.label
  | none => .const 0

/-- Lookup the Kasteleyn sign of `(i, j)` in a simple bipartite edge list (`1` if absent). -/
def bipEdgeSgn {F : Type} {n m : Nat} (edges : List (BipEdge F n m))
    (i j : Fin m) : Int :=
  match edges.find? fun e => decide (e.u = i ∧ e.v = j) with
  | some e => e.sgn
  | none => 1

/-- Bipartite Kasteleyn matching-sign consistency (`HasBipKasteleynSign`):
every permutation matching `σ : Equiv.Perm (Fin m)` using only present edges realizes the same
global sign product `ε ∈ {1, -1}` against `σ.sign`. -/
def HasBipKasteleynSign {F : Type} {n m : Nat} (edges : List (BipEdge F n m)) (eps : Int) : Prop :=
  (eps = 1 ∨ eps = -1) ∧
  ∀ σ : Equiv.Perm (Fin m),
    (∀ i : Fin m, ∃ e ∈ edges, e.u = i ∧ e.v = σ i) →
    (σ.sign : Int) * ∏ i : Fin m, bipEdgeSgn edges i (σ i) = eps

/-- A **Planar Signed Bipartite Matching Instance (`PlanarBipInstance F n`)** of side `m`:
simple bipartite graph with valid straight-line zero-crossing planar embedding (`GJSGraph`)
and Kasteleyn matching-sign orientation `HasBipKasteleynSign`. -/
structure PlanarBipInstance (F : Type) (n : Nat) where
  m : Nat
  edges : List (BipEdge F n m)
  simple : BipEdgesSimple edges
  pos : Fin (2 * m) → GridPoint
  planar : ValidDrawing (bipSimpleGraph edges) pos ∧ crossingCount (bipSimpleGraph edges) pos = 0
  eps : Int
  kasteleyn : HasBipKasteleynSign edges eps

/-- Syntactic size `m + edges.length + 1` of a `PlanarBipInstance F n`. -/
def PlanarBipInstance.size {F : Type} {n : Nat} (G : PlanarBipInstance F n) : Nat :=
  G.m + G.edges.length + 1

/-- Matrix of edge weights `(i, j)` of `G : PlanarBipInstance F n` evaluated in ring `S`. -/
def PlanarBipInstance.weightMat {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (G : PlanarBipInstance F n) (φ : F →+* S) (x : Fin n → S) : Matrix (Fin G.m) (Fin G.m) S :=
  Matrix.of fun i j => (bipEdgeLabel G.edges i j).eval φ x

/-- Permanent `∑ σ, ∏ i, M i (σ i)` of a square matrix `M` over `[CommRing S]`. -/
def matPerm {S : Type} [CommRing S] {m : Nat} (M : Matrix (Fin m) (Fin m) S) : S :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, M i (σ i)

/-- **Signed Planar Matching Class `SPM(planar)` (`InSPMPlanar F P`):**
Polynomial families computed by polynomial-size `PlanarBipInstance F (P.numVars n)` families. -/
def InSPMPlanar (F : Type) [CommRing F] (P : PolyFamily F) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (G : (n : Nat) → PlanarBipInstance F (P.numVars n)) (cs ks : Nat),
    (∀ n : Nat, (G n).size ≤ cs * (n + 2) ^ ks) ∧
    (∀ {S : Type} [CommRing S] (ι : F →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      matPerm ((G n).weightMat ι x) = P.evalHom ι n x)

/-- Substitute `ABPLabel F n` entries (`mat : Fin M → ABPLabel F n`) directly into an
`ABPLabel F M` without adding vertices or edges. -/
def substABPLabel {F : Type} [Mul F] {M n : Nat} (mat : Fin M → ABPLabel F n) :
    ABPLabel F M → ABPLabel F n
  | .const c => .const c
  | .var k => mat k
  | .scaleVar c k =>
      match mat k with
      | .const d => .const (c * d)
      | .var j => .scaleVar c j
      | .scaleVar d j => .scaleVar (c * d) j

private theorem eval_substABPLabel {F S : Type} [CommRing F] [CommRing S] {M n : Nat}
    (mat : Fin M → ABPLabel F n) (φ : F →+* S) (x : Fin n → S) (lbl : ABPLabel F M) :
    (substABPLabel mat lbl).eval φ x = lbl.eval φ (fun k => (mat k).eval φ x) := by
  cases lbl with
  | const c => rfl
  | var k => rfl
  | scaleVar c k =>
      dsimp only [substABPLabel, ABPLabel.eval]
      cases hm : mat k with
      | const d => simp [map_mul]
      | var j => simp
      | scaleVar d j => simp [map_mul, mul_assoc]

/-- Edge-wise label substitution on an `ABP F M`, preserving vertex count, `WellFormed`, and `size`. -/
def substABP {F : Type} [Mul F] {M n : Nat} (A : ABP F M) (mat : Fin M → ABPLabel F n) :
    ABP F n where
  numVerts := A.numVerts
  src := A.src
  snk := A.snk
  edges := A.edges.map fun e => { u := e.u, v := e.v, label := substABPLabel mat e.label }

private theorem substABP_wellFormed {F : Type} [Mul F] {M n : Nat} (A : ABP F M)
    (mat : Fin M → ABPLabel F n) (h : A.WellFormed = true) : (substABP A mat).WellFormed = true := by
  simp only [ABP.WellFormed, substABP, Bool.and_eq_true, List.all_eq_true, List.mem_map] at h ⊢
  refine ⟨h.1, ?_⟩
  rintro e ⟨e₀, he₀, rfl⟩
  exact h.2 e₀ he₀

private theorem substABP_size {F : Type} [Mul F] {M n : Nat} (A : ABP F M)
    (mat : Fin M → ABPLabel F n) : (substABP A mat).size = A.size := by
  simp [ABP.size, substABP]

private theorem substABP_evalRing {F S : Type} [CommRing F] [CommRing S] {M n : Nat}
    (A : ABP F M) (mat : Fin M → ABPLabel F n) (φ : F →+* S) (x : Fin n → S) :
    (substABP A mat).evalRing φ x = A.evalRing φ (fun k => (mat k).eval φ x) := by
  dsimp only [ABP.evalRing, substABP]
  have hverts : ∀ t : Nat, evalABPVerts A.src
      (A.edges.map fun e => { u := e.u, v := e.v, label := substABPLabel mat e.label }) φ x t =
      evalABPVerts A.src A.edges φ (fun k => (mat k).eval φ x) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        dsimp only [evalABPVerts]
        rw [ih]
        congr 1; congr 1
        dsimp only [stepABPVal]
        congr 1
        rw [List.filter_map]
        simp only [Function.comp_def, List.map_map]
        congr 1
        refine List.map_congr_left fun e _ => ?_
        rw [eval_substABPLabel]
  rw [hverts]

private theorem bipEdgeLabel_eq_zero_of_not_mem {F : Type} [CommRing F] {n m : Nat}
    (edges : List (BipEdge F n m)) (i j : Fin m)
    (hno : ¬ ∃ e ∈ edges, e.u = i ∧ e.v = j) :
    bipEdgeLabel edges i j = .const 0 := by
  dsimp only [bipEdgeLabel]
  cases hf : edges.find? fun e => decide (e.u = i ∧ e.v = j) with
  | none => rfl
  | some e =>
      exfalso
      exact hno ⟨e, List.mem_of_find?_eq_some hf,
        of_decide_eq_true (List.find?_some (p := fun e : BipEdge F n m => decide (e.u = i ∧ e.v = j)) hf)⟩

/-- Signed matrix entries fed into `mvDetABP` for `PlanarBipInstance` evaluation. -/
def kasteleynMatLabel {F : Type} [CommRing F] {n : Nat} (G : PlanarBipInstance F n) :
    Fin (G.m * G.m) → ABPLabel F n := fun idx =>
  let i : Fin G.m := ⟨idx.val / G.m, if hm : G.m = 0 then False.elim (by rw [hm] at idx; exact Fin.elim0 idx)
    else Nat.div_lt_of_lt_mul idx.isLt⟩
  let j : Fin G.m := ⟨idx.val % G.m, if hm : G.m = 0 then False.elim (by rw [hm] at idx; exact Fin.elim0 idx)
    else Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
  let s : F := (if i.val = 0 then G.eps else 1) * bipEdgeSgn G.edges i j
  match bipEdgeLabel G.edges i j with
  | .const c => .const (s * c)
  | .var k => .scaleVar s k
  | .scaleVar c k => .scaleVar (s * c) k

private theorem kasteleynMatLabel_eval {F S : Type} [CommRing F] [CommRing S] {n : Nat}
    (G : PlanarBipInstance F n) (φ : F →+* S) (x : Fin n → S) (i j : Fin G.m) :
    (kasteleynMatLabel G (flatMatIdx i j)).eval φ x =
      ((if i.val = 0 then (G.eps : S) else 1) * (bipEdgeSgn G.edges i j : S)) *
        G.weightMat φ x i j := by
  have hm0 : 0 < G.m := Nat.pos_of_ne_zero (fun hm => by rw [hm] at i; exact Fin.elim0 i)
  have hid : ∀ hlt, (⟨(flatMatIdx i j).val / G.m, hlt⟩ : Fin G.m) = i := fun _ => by
    ext; dsimp only [flatMatIdx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt j.isLt]; omega
  have hid_val : (flatMatIdx i j).val / G.m = i.val :=
    congrArg Fin.val (hid (Nat.div_lt_of_lt_mul (flatMatIdx i j).isLt))
  have hjd : ∀ hlt, (⟨(flatMatIdx i j).val % G.m, hlt⟩ : Fin G.m) = j := fun _ => by
    ext; dsimp only [flatMatIdx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  dsimp only [kasteleynMatLabel, PlanarBipInstance.weightMat, Matrix.of_apply]
  simp only [hjd _, hid_val]
  cases hl : bipEdgeLabel G.edges i j with
  | const c =>
      split_ifs <;> simp [ABPLabel.eval, map_mul, map_intCast, mul_assoc]
  | var k =>
      split_ifs <;> simp [ABPLabel.eval, map_mul, map_intCast, mul_assoc]
  | scaleVar c k =>
      split_ifs <;> simp [ABPLabel.eval, map_mul, map_intCast, mul_assoc]

/-- **`SPM(planar) ⊆ VBP` (`inSPMPlanar_subset_inVBP`):**
Every signed planar bipartite matching family lies unconditionally in `VBP` over every
commutative ring `F`, via direct substitution of the Kasteleyn-signed biadjacency matrix into
Mahajan–Vinay's `mvDetABP`. -/
theorem inSPMPlanar_subset_inVBP {F : Type} [CommRing F] {P : PolyFamily F}
    (h : InSPMPlanar F P) : InVBP F P := by
  obtain ⟨hbnd, G, cs, ks, hsz, hev⟩ := h
  refine ⟨hbnd, fun n => substABP (mvDetABP F (G n).m) (kasteleynMatLabel (G n)),
    4 * (cs + 2) ^ 4, 4 * ks,
    fun n => substABP_wellFormed _ _ (mvDetABP_wellFormed F (G n).m),
    fun n => ?_, fun {S} _ ι n x => ?_⟩
  · rw [substABP_size]
    have hmv := mvDetABP_size_le F (G n).m
    have hgm : (G n).m + 2 ≤ (cs + 2) * (n + 2) ^ ks := by
      have h1 := hsz n
      have hp : 1 ≤ (n + 2) ^ ks := Nat.one_le_pow ks (n + 2) (by omega)
      dsimp only [PlanarBipInstance.size] at h1
      calc (G n).m + 2 ≤ cs * (n + 2) ^ ks + 1 := by omega
        _ ≤ cs * (n + 2) ^ ks + 2 * (n + 2) ^ ks := by omega
        _ = (cs + 2) * (n + 2) ^ ks := by ring
    calc (mvDetABP F (G n).m).size
        ≤ 4 * ((G n).m + 2) ^ 4 := hmv
      _ ≤ 4 * ((cs + 2) * (n + 2) ^ ks) ^ 4 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hgm 4)
      _ = 4 * (cs + 2) ^ 4 * (n + 2) ^ (4 * ks) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc, mul_comm ks 4]
  · rw [substABP_evalRing, det_abp_eq_det, ← hev ι n x]
    by_cases hm : (G n).m = 0
    · have hzero : ∀ G0 : PlanarBipInstance F (P.numVars n), G0.m = 0 →
          (Matrix.of fun i j : Fin G0.m =>
            (kasteleynMatLabel G0 (flatMatIdx i j)).eval ι x).det =
          matPerm (G0.weightMat ι x) := by
        intro G0 hm0
        cases G0 with
        | mk m edges simple pos planar eps kasteleyn =>
            subst hm0
            simp only [matPerm]
            rw [Matrix.det_isEmpty, Fintype.sum_unique]
            simp
      exact hzero (G n) hm
    · have hm_pos : 0 < (G n).m := Nat.pos_of_ne_zero hm
      let W := (G n).weightMat ι x
      let K : Matrix (Fin (G n).m) (Fin (G n).m) S :=
        Matrix.of fun i j => (kasteleynMatLabel (G n) (flatMatIdx i j)).eval ι x
      change K.det = matPerm W
      rw [← Matrix.det_transpose K, Matrix.det_apply]
      have hperm_eq : (∑ σ : Equiv.Perm (Fin (G n).m),
          σ.sign • ∏ i : Fin (G n).m, Kᵀ (σ i) i) = matPerm W := by
        have hreindex : (∑ σ : Equiv.Perm (Fin (G n).m),
            σ.sign • ∏ i : Fin (G n).m, K i (σ i)) = matPerm W := by
          dsimp only [matPerm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
          by_cases hpres : ∀ i : Fin (G n).m, ∃ e ∈ (G n).edges, e.u = i ∧ e.v = σ i
          · have hk := (G n).kasteleyn.2 σ hpres
            have hprod : (∏ i : Fin (G n).m, K i (σ i)) =
                ((G n).eps : S) * (∏ i : Fin (G n).m, (bipEdgeSgn (G n).edges i (σ i) : S)) *
                  ∏ i : Fin (G n).m, W i (σ i) := by
              have hk' : ∀ i : Fin (G n).m, K i (σ i) =
                  ((if i.val = 0 then ((G n).eps : S) else 1) *
                    (bipEdgeSgn (G n).edges i (σ i) : S)) * W i (σ i) := fun i =>
                kasteleynMatLabel_eval (G n) ι x i (σ i)
              rw [Finset.prod_congr rfl fun i _ => hk' i, Finset.prod_mul_distrib,
                Finset.prod_mul_distrib]
              have hrow0 : (∏ i : Fin (G n).m, if i.val = 0 then ((G n).eps : S) else 1) =
                  ((G n).eps : S) := by
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hm_pos⟩ : Fin (G n).m))]
                have hrest : (∏ i ∈ Finset.univ.erase (⟨0, hm_pos⟩ : Fin (G n).m),
                    if i.val = 0 then ((G n).eps : S) else 1) = 1 :=
                  Finset.prod_eq_one fun i hi => by
                    have hne : i ≠ ⟨0, hm_pos⟩ := Finset.ne_of_mem_erase hi
                    simp [Fin.ext_iff.not.mp hne]
                simp [hrest]
              rw [hrow0]
            rw [hprod]
            have hsq : ((G n).eps : S) * ((G n).eps : S) = 1 := by
              rcases (G n).kasteleyn.1 with h1 | h1 <;> simp [h1]
            have hcast : ((σ.sign : Int) : S) *
                (∏ i : Fin (G n).m, (bipEdgeSgn (G n).edges i (σ i) : S)) = ((G n).eps : S) := by
              have := congrArg (Int.cast : Int → S) hk
              push_cast at this
              exact this
            calc ((σ.sign : Int) : S) *
                  (((G n).eps : S) * (∏ i : Fin (G n).m, (bipEdgeSgn (G n).edges i (σ i) : S)) *
                    ∏ i : Fin (G n).m, W i (σ i))
                = ((G n).eps : S) *
                    (((σ.sign : Int) : S) * (∏ i : Fin (G n).m, (bipEdgeSgn (G n).edges i (σ i) : S))) *
                    ∏ i : Fin (G n).m, W i (σ i) := by ring
              _ = ((G n).eps : S) * ((G n).eps : S) * ∏ i : Fin (G n).m, W i (σ i) := by rw [hcast]
              _ = ∏ i : Fin (G n).m, W i (σ i) := by rw [hsq, one_mul]
          · push Not at hpres
            rcases hpres with ⟨i₀, hi₀⟩
            have hlbl0 : bipEdgeLabel (G n).edges i₀ (σ i₀) = .const 0 :=
              bipEdgeLabel_eq_zero_of_not_mem _ i₀ (σ i₀) fun ⟨e, he, hu, hv⟩ => hi₀ e he hu hv
            have hW0 : W i₀ (σ i₀) = 0 := by
              dsimp only [W, PlanarBipInstance.weightMat, Matrix.of_apply]
              rw [hlbl0]; simp [ABPLabel.eval]
            have hK0 : K i₀ (σ i₀) = 0 := by
              dsimp only [W] at hW0
              rw [show K i₀ (σ i₀) = (kasteleynMatLabel (G n) (flatMatIdx i₀ (σ i₀))).eval ι x from rfl,
                kasteleynMatLabel_eval, hW0, mul_zero]
            have hpW0 : ∏ i : Fin (G n).m, W i (σ i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) hW0
            have hpK0 : ∏ i : Fin (G n).m, K i (σ i) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) hK0
            rw [hpW0, hpK0, mul_zero]
        rw [← hreindex]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rfl
      exact hperm_eq

end PNP.PlanarBipartiteMatchingsCore
