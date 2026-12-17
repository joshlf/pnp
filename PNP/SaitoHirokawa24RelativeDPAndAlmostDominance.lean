/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.SaitoHirokawa24MPOAndDPSimulationCore
import PNP.SaitoHirokawa24FlatteningCore

/-!
# Saito–Hirokawa (FSCD 2024) Module 3b: Relative DP, Almost-Dominance, Examples, and Witnesses

This module completes the zero-Mathlib relative-termination and almost-dominance development of
Teppei Saito and Nao Hirokawa, *"Simulating Dependency Pairs by Semantic Labeling"*
(*9th International Conference on Formal Structures for Computation and Deduction (FSCD 2024)*,
LIPIcs Vol. 299, Art. 13, pp. 13:1–13:20, `doi:10.4230/LIPIcs.FSCD.2024.13`):

1. **Flattened MPOs for `S`-Steps, Relative DP, and Almost-Dominance (§5–§7 & Appendix B):**
   **Definition 22** (`Dominates`, `NonDuplicating`), **Lemma 38**, **Lemma 55**, **Lemma 39**,
   **Lemma 40**, **Lemma 41** (handling the `tσ↓ = c_0` ground-minimum base case for variable `s`),
   **Theorem 43** (with weak `≿_mpo` conclusion), **Theorem 48** (extended flattened MPO for
   transitional rules), **Theorem 30**, **Theorem 31** (relative DP simulation with non-trivial
   decreasing rules `decRulesRel`), **Definition 45** (`AlmostDominates`), **Theorem 46**
   (ordered-algebra and reduction-pair forms), and bidirectional **Theorem 23** (Iborra et al.).
2. **Certified Paper Examples (§1, §3–§5, §7–§8):** Kernel-checked termination and relative
   termination proofs for **Examples 6 & 8**, **Examples 1, 2, 14 & 16** (Peano division),
   **Examples 24–29** (Peano division relative to `rand` with ordinal `< ω^2` lex algebra, plus
   binary/constant flattening evaluation), **Examples 44 & 49** (AC addition/multiplication/
   squaring with a linear `Nat` algebra), and TPDB benchmark **`Relative_05/rt2-1`**.
3. **Repair and Necessity Witnesses:** Kernel-checked witnesses verifying the repaired decreasing
   rules `decRulesRel` vs. literal `decRulesLiteral`, the `g ∈ G, g ≻ f` Lemma 33 repair, the
   `n = 2, k = 0` Lemma 35 singleton-collapse repair, the variable-`s` Lemma 41 base case, and the
   necessity of groundness (Lemma 39), non-duplication (Lemma 41), and almost-dominance
   (Theorem 46).
-/

set_option autoImplicit false

namespace PNP.SaitoHirokawa24RelativeDPAndAlmostDominance

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.SaitoHirokawa24MPOAndDPSimulationCore
open PNP.SaitoHirokawa24FlatteningCore

/-! ## Section 1: Flattened MPOs for `S`-Steps, Relative DP, and Almost-Dominance (§5–§7) -/

/-- **Definition 22 (Saito–Hirokawa 2024, §5):** `R` dominates `S` if no right-hand side of `S`
contains a defined symbol of `R`. -/
def Dominates {F V : Type} (R S : TRS F V) : Prop :=
  ∀ rl, S rl → ∀ f, rl.rhs.HasFun f → ¬ definedSyms R f

/-- **Definition 22 (Saito–Hirokawa 2024, §5):** Non-duplicating pair `|t|_x ≤ |s|_x` for all `x`. -/
def NonDuplicatingPair {F V : Type} [BEq V] (s t : Term F V) : Prop :=
  ∀ x, t.varList.count x ≤ s.varList.count x

/-- **Definition 22 (Saito–Hirokawa 2024, §5):** Non-duplicating TRS. -/
def NonDuplicating {F V : Type} [BEq V] (S : TRS F V) : Prop :=
  ∀ rl, S rl → NonDuplicatingPair rl.lhs rl.rhs

/-- **Lemma 38 (Saito–Hirokawa 2024, §6):** If `ℓ ≿_G r`, then `ℓσ↓ ≿_mpo rσ↓` for all `σ`. -/
theorem lemma38_precGe_subst_flatten {F V : Type} (P : OrderPair F) (G : F → Prop) [DecidablePred G]
    (σ : Subst (FlatSym F) V) {l r : Term (FlatSym F) V} (h : precGe (extPrec P) (FlatG G) l r) :
    mpoGe (extPrec P) (flattenNorm G (l.subst σ)) (flattenNorm G (r.subst σ)) := by
  rcases h with ⟨f, g, ts, hnf, hfg, rfl, rfl⟩
  cases f with
  | comp _ => exact False.elim (hnf trivial)
  | orig f₀ =>
    simp only [Term.subst_app, flattenNorm_orig_of_not_G G hnf, List.map_map]
    have h1 : mpoGe (extPrec P) (.app (.orig f₀) (ts.map (flattenNorm G ∘ Term.subst σ)))
        (.app g (ts.map (flattenNorm G ∘ Term.subst σ))) :=
      Mpo.of_mulRel hfg (mulWeak_refl (fun _ _ => mpo_refl (extPrec P) _))
    have hfl_eq : flattenNorm G (.app g (ts.map (flattenNorm G ∘ Term.subst σ))) =
        flattenNorm G (.app g (ts.map (Term.subst σ))) := by
      have hmap : ts.map (flattenNorm G ∘ flattenNorm G ∘ Term.subst σ) =
          ts.map (flattenNorm G ∘ Term.subst σ) :=
        List.map_congr_left (fun v _ => flattenNorm_idemp G (v.subst σ))
      cases g with
      | orig g₀ =>
        by_cases hgg : G g₀
        · simp [flattenNorm_orig_of_G G hgg, List.map_map, hmap]
        · simp [flattenNorm_orig_of_not_G G hgg, List.map_map, hmap]
      | comp _ => simp [flattenNorm_comp, List.map_map, hmap]
    have h2 := lemma34_mpoGe_flatten P G (.app g (ts.map (flattenNorm G ∘ Term.subst σ)))
    rw [hfl_eq] at h2
    exact mpo_trans_bool (extPrec P) h1 h2

/-- **Lemma 55 (Saito–Hirokawa 2024, Appendix B):** For a one-layer context `C = f(l, □, r)`,
if `C[t]` is ground then `C[t]↓ ≿_mpo t↓`. -/
theorem lemma55_ctx_step_ground_flatten {F V : Type} (P : OrderPair F) (G : F → Prop)
    [DecidablePred G] (f : FlatSym F) (l r : List (Term (FlatSym F) V)) {t : Term (FlatSym F) V}
    (hg : (Term.app f (l ++ t :: r)).Ground) :
    mpoGe (extPrec P) (flattenNorm G (.app f (l ++ t :: r))) (flattenNorm G t) := by
  have hcomp_case : ∀ (L R : List (Term (FlatSym F) V)),
      (∀ w ∈ L, IsRootRigid G w) → (∀ w ∈ R, IsRootRigid G w) →
      (mkFlat (L ++ unwrapComp (flattenNorm G t) ++ R)).Ground →
      mpoGe (extPrec P) (mkFlat (L ++ unwrapComp (flattenNorm G t) ++ R)) (flattenNorm G t) := by
    intro L R hL hR hg_mk
    cases hT : unwrapComp (flattenNorm G t) with
    | nil =>
      rw [hT] at hg_mk
      have ht0 : flattenNorm G t = .app (.comp 0) [] := by
        rw [← mkFlat_unwrapComp_flattenNorm G t, hT]; rfl
      rw [ht0]; exact mpoGe_comp0_of_ground P hg_mk
    | cons u us =>
      rw [← mkFlat_unwrapComp_flattenNorm G t, hT]
      refine mpo_mkFlat_of_mulRel P (G := G) (fun w hw => ?_) (by simp) ?_
      · rw [List.mem_append, List.mem_append] at hw
        rcases hw with (hw1 | hw2) | hw3
        · exact hL w hw1
        · exact (flattenNorm_invariants G t).1 w (hT ▸ hw2)
        · exact hR w hw3
      · refine ⟨(u :: us).map (fun x => (x, x)), L ++ R, [], ?_, ?_, ?_,
          (fun _ h => by cases h), (fun h => by cases h)⟩
        · have hm : ((u :: us).map (fun x => (x, x))).map Prod.fst = u :: us := by
            simp [List.map_map, Function.comp_def, List.map_id']
          rw [hm]
          exact (List.perm_append_comm.append (List.Perm.refl R)).trans (by rw [List.append_assoc])
        · simp [List.map_map, Function.comp_def, List.map_id']
        · intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨x, _, rfl⟩; exact mpo_refl _ x
  have hL_rig := flatMap_unwrapComp_flattenNorm_rigid G l
  have hR_rig := flatMap_unwrapComp_flattenNorm_rigid G r
  have hg_fl := flattenNorm_ground G hg
  cases f with
  | orig f₀ =>
    by_cases hgf : G f₀
    · simp only [flattenNorm_orig_of_G G hgf, List.map_append, List.map_cons,
        List.flatMap_append, List.flatMap_cons] at hg_fl ⊢
      simpa [List.append_assoc] using hcomp_case _ _ hL_rig hR_rig (by simpa [List.append_assoc] using hg_fl)
    · simp only [flattenNorm_orig_of_not_G G hgf, List.map_append, List.map_cons]
      exact .subterm (by simp) (mpo_refl _ _)
  | comp _ =>
    simp only [flattenNorm_comp, List.map_append, List.map_cons,
      List.flatMap_append, List.flatMap_cons] at hg_fl ⊢
    simpa [List.append_assoc] using hcomp_case _ _ hL_rig hR_rig (by simpa [List.append_assoc] using hg_fl)

/-- **Lemma 39 (Saito–Hirokawa 2024, §6 & Appendix B):** If `s` is ground and `s ▷= t`, then
`s↓ ≿_mpo t↓`. -/
theorem lemma39_ground_subterm_flatten {F V : Type} (P : OrderPair F) (G : F → Prop) [DecidablePred G]
    {s t : Term (FlatSym F) V} (hg : s.Ground) (hsub : Subterm s t) :
    mpoGe (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
  rcases hsub with ⟨c, rfl⟩
  induction c with
  | hole => exact mpo_refl (extPrec P) _
  | app f l c' r ih =>
    have hg' : (c'.fill t).Ground :=
      Subterm.ground hg (strictSubterm_app_iff.mpr ⟨c'.fill t, by simp, Subterm.refl _⟩).toSubterm
    exact mpo_trans_bool (extPrec P) (lemma55_ctx_step_ground_flatten P G f l r hg) (ih hg')

/-- **Lemma 40 (Saito–Hirokawa 2024, §6):** If `t = f(t₁,...,tₙ)` is well-arity, contains no
symbols from `G`, and is a root-normal form of `F(G)`, then `t↓ = f(t₁↓,...,tₙ↓)`. -/
theorem lemma40_rootNF_flatten {F V : Type} {ar : F → Nat} (G : F → Prop) [DecidablePred G]
    {f : FlatSym F} {ts : List (Term (FlatSym F) V)}
    (hwf : (Term.app f ts).WellArity (flatArity ar))
    (hnoG : ∀ g, (Term.app f ts).HasFun (.orig g) → ¬ G g)
    (hrootNF : (∀ g, f = .orig g → ¬ G g) ∧ (f = .comp 1 → ts.length ≠ 1) ∧
      (∀ k, f = .comp k → ∀ u ∈ ts, ∀ m us, u ≠ .app (.comp m) us)) :
    flattenNorm G (.app f ts) = .app f (ts.map (flattenNorm G)) := by
  have hno_comp : ∀ u : Term (FlatSym F) V, (∀ g, u.HasFun (.orig g) → ¬ G g) →
      (∀ m us, u ≠ .app (.comp m) us) → ∀ m us, flattenNorm G u ≠ .app (.comp m) us := by
    intro u hng hnc m us heq
    cases u with
    | var _ => simp at heq
    | app g vs =>
      cases g with
      | orig g₀ => rw [flattenNorm_orig_of_not_G G (hng g₀ (.root vs))] at heq; cases heq
      | comp k => exact hnc k vs rfl
  cases f with
  | orig f₀ => exact flattenNorm_orig_of_not_G G (hrootNF.1 f₀ rfl) ts
  | comp k =>
    rw [flattenNorm_comp]
    have hmap_unwrap : (ts.map (flattenNorm G)).flatMap unwrapComp = ts.map (flattenNorm G) := by
      rw [List.flatMap_map]
      have hpoint : ∀ u ∈ ts, unwrapComp (flattenNorm G u) = [flattenNorm G u] := by
        intro u hu
        have hnc := hno_comp u (fun g hg => hnoG g (.arg hu hg)) (hrootNF.2.2 k rfl u hu)
        cases hfu : flattenNorm G u with
        | var _ => rfl
        | app g _ => cases g with | orig _ => rfl | comp m => exact False.elim (hnc m _ hfu)
      clear hwf hnoG hrootNF
      induction ts with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.flatMap_cons, List.map_cons, hpoint u (by simp),
          List.singleton_append, ihu (fun v hv => hpoint v (by simp [hv]))]
    rw [hmap_unwrap]
    cases hwf with
    | app hlen _ =>
      have hk : ts.length = k := hlen
      cases hts : ts with
      | nil => rw [hts] at hk; subst hk; rfl
      | cons u rest =>
        cases rest with
        | nil =>
          rw [hts] at hk; simp at hk; subst hk
          exact False.elim (hrootNF.2.1 rfl (by simp [hts]))
        | cons _ _ => rw [hts] at hk; subst hk; simp [mkFlat]

-- Peeling off up to `xs`'s multiplicity of elements from `ys` (used for Lemma 41 partitioning).
private def peelList {V : Type} [DecidableEq V] : List V → List V → List V × List V
  | [], ys => ([], ys)
  | x :: xs, ys =>
    if x ∈ ys then
      let pr := peelList xs (ys.erase x)
      (x :: pr.1, pr.2)
    else peelList xs ys

-- Exact permutation and count invariants of `peelList`.
private theorem peelList_spec {V : Type} [DecidableEq V] (xs ys : List V) :
    let pr := peelList xs ys
    ys.Perm (pr.1 ++ pr.2) ∧
    (∀ v, pr.1.count v ≤ xs.count v) ∧
    (∀ v, pr.2.count v = ys.count v - xs.count v) := by
  induction xs generalizing ys with
  | nil => exact ⟨.refl _, fun _ => Nat.le_refl _, fun _ => by simp [peelList]⟩
  | cons x xs ih =>
    by_cases hx : x ∈ ys
    · simp only [peelList, hx, ite_true]
      rcases ih (ys.erase x) with ⟨hperm, hle, hrem⟩
      refine ⟨(List.perm_cons_erase hx).trans (hperm.cons x), fun v => ?_, fun v => ?_⟩
      · have hv := hle v; simp only [List.count_cons]; by_cases hvx : x == v <;> simp [hvx] <;> omega
      · rw [hrem v, List.count_erase]; simp only [List.count_cons]
        by_cases hvx : x == v
        · simp [hvx]; omega
        · simp [hvx]
    · simp only [peelList, hx, ite_false]
      rcases ih ys with ⟨hperm, hle, hrem⟩
      refine ⟨hperm, fun v => ?_, fun v => ?_⟩
      · have hv := hle v; simp only [List.count_cons]; omega
      · rw [hrem v]; simp only [List.count_cons]
        by_cases hvx : x == v
        · have heq : x = v := eq_of_beq hvx; subst heq
          have h0 : ys.count x = 0 := List.count_eq_zero.mpr hx
          simp [h0]
        · simp [hvx]

-- List permutations are preserved under `List.flatMap`.
private theorem perm_flatMap {α β : Type} (f : α → List β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact (List.Perm.refl (f a)).append ih
  | swap a b l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.perm_append_comm.append (.refl _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Lemma 41 (Saito–Hirokawa 2024, §6; with `tσ↓ = c_0` base case for variable `s`):**
If `(s, t)` is non-duplicating, `t ∈ T(G ∪ F_c, V)`, and `sσ` is ground, then `sσ↓ ≿_mpo tσ↓`. -/
theorem lemma41_nondup_G_ground_flatten {F V : Type} [DecidableEq V] (P : OrderPair F)
    (G : F → Prop) [DecidablePred G] {s t : Term (FlatSym F) V} (σ : Subst (FlatSym F) V)
    (hnd : NonDuplicatingPair s t) (hG : OnlyG G t) (hgs : (s.subst σ).Ground) :
    mpoGe (extPrec P) (flattenNorm G (s.subst σ)) (flattenNorm G (t.subst σ)) := by
  let B := t.varList.flatMap (fun x => unwrapComp (flattenNorm G (σ x)))
  rw [flattenNorm_subst_of_onlyG G σ hG]
  change mpoGe (extPrec P) (flattenNorm G (s.subst σ)) (mkFlat B)
  by_cases hB : B = []
  · rw [hB]; exact mpoGe_comp0_of_ground P (flattenNorm_ground G hgs)
  · rw [← mkFlat_unwrapComp_flattenNorm G (s.subst σ), unwrapComp_flattenNorm_subst G σ s]
    let us := unwrapComp (flattenNorm G s)
    have hus_rig : ∀ w ∈ us.flatMap (fun u => unwrapComp (flattenNorm G (u.subst σ))),
        IsRootRigid G w := by
      intro w hw; rw [List.mem_flatMap] at hw; rcases hw with ⟨u, _, hwu⟩
      exact (flattenNorm_invariants G (u.subst σ)).1 w hwu
    have hus_vars : us.flatMap Term.varList = s.varList := by
      have hunwrap : ∀ u : Term (FlatSym F) V, (unwrapComp u).flatMap Term.varList = u.varList := by
        intro u; cases u with | var _ => simp [unwrapComp] | app f _ => cases f <;> simp [unwrapComp]
      rw [hunwrap, flattenNorm_varList]
    have hus_ground : ∀ u ∈ us, (u.subst σ).Ground := by
      intro u hu; apply Term.ground_subst; intro x hx
      apply Term.ground_of_subst hgs x
      unfold Term.hasVar; rw [← hus_vars, List.mem_flatMap]; exact ⟨u, hu, hx⟩
    have hstep_single : ∀ u ∈ us, ∀ X : List V, (∀ v, X.count v ≤ u.varList.count v) →
        MulWeak (mpoGe (extPrec P)) (mpoGt (extPrec P))
          (unwrapComp (flattenNorm G (u.subst σ)))
          (X.flatMap (fun x => unwrapComp (flattenNorm G (σ x)))) := by
      intro u hu X hX
      cases X with
      | nil => exact ⟨[], unwrapComp (flattenNorm G (u.subst σ)), [], .refl _, .refl _,
          (fun _ h => by cases h), (fun _ h => by cases h), (fun h => by cases h)⟩
      | cons x rest =>
        cases rest with
        | nil =>
          have hxu : u.hasVar x := List.count_pos_iff.mp (by
            have := hX x
            simp only [List.count_cons, beq_self_eq_true, ite_true, List.count_nil] at this; omega)
          have hle := lemma39_ground_subterm_flatten P G (hus_ground u hu)
            (Subterm.subst σ (subterm_var_of_hasVar hxu))
          simpa using unwrapComp_mulRel_of_mpo P G hle
        | cons x₂ rest' =>
          have hu_rig : IsRootRigid G u := (flattenNorm_invariants G s).1 u hu
          cases u with
          | var y =>
            have h1 := hX x; have h2 := hX x₂
            simp only [Term.varList_var, List.count_cons, List.count_nil] at h1 h2
            by_cases hxx : x = x₂
            · subst hxx; simp only [beq_self_eq_true, ite_true] at h1
              by_cases hyx : y = x <;> simp [hyx] at h1 <;> omega
            · have hne_xy : ∀ z, (y == z) = false → (x :: x₂ :: rest').count z ≤ [y].count z →
                  (x :: x₂ :: rest').count z = 0 := by
                intro z hz hle; simp only [List.count_cons, List.count_nil, hz, Bool.false_eq_true,
                  ite_false] at hle ⊢; omega
              have hy1 : y = x := Classical.byContradiction (fun h => by
                have h0 := hne_xy x (beq_false_of_ne h) (by simpa using hX x)
                simp only [List.count_cons, beq_self_eq_true, ite_true] at h0; omega)
              have hy2 : y = x₂ := Classical.byContradiction (fun h => by
                have h0 := hne_xy x₂ (beq_false_of_ne h) (by simpa using hX x₂)
                simp only [List.count_cons, beq_self_eq_true, ite_true] at h0; omega)
              exact False.elim (hxx (hy1.symm.trans hy2))
          | app f args =>
            cases f with
            | comp _ => exact False.elim hu_rig
            | orig f₀ =>
              have hfl_u : flattenNorm G ((Term.app (.orig f₀) args).subst σ) =
                  .app (.orig f₀) ((args.map (Term.subst σ)).map (flattenNorm G)) := by
                simp only [Term.subst_app, flattenNorm_orig_of_not_G G hu_rig]
              rw [hfl_u]; simp only [unwrapComp]
              refine (mulStrict_singleton_list (fun w hw => ?_)).toWeak
              rw [List.mem_flatMap] at hw; rcases hw with ⟨z, hz, hwz⟩
              have hzu : (Term.app (.orig f₀) args).hasVar z :=
                List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hz) (hX z))
              have hpgt : precGt (extPrec P) (FlatG G) (.app (.orig f₀) args) (.var z) :=
                .subterm hu_rig (strictSubterm_var_of_hasVar hzu)
              have hgt := lemma33_precGt_flatten P G
                (lemma32_precGt_subst (extPrec P) (FlatG G) σ hpgt)
              rw [hfl_u, Term.subst_var] at hgt
              have hge_w : mpoGe (extPrec P) (flattenNorm G (σ z)) w := by
                cases hfz : flattenNorm G (σ z) with
                | var _ => rw [hfz] at hwz; cases hwz with | head => exact mpo_refl _ _ | tail _ h => cases h
                | app g' vs =>
                  cases g' with
                  | orig _ => rw [hfz] at hwz; cases hwz with | head => exact mpo_refl _ _ | tail _ h => cases h
                  | comp _ => rw [hfz] at hwz; exact .subterm hwz (mpo_refl _ _)
              simpa using mpo_trans_bool (extPrec P) hgt hge_w
    have hmul_part : ∀ (ks : List (Term (FlatSym F) V)) (ys : List V),
        (∀ u ∈ ks, u ∈ us) → (∀ v, ys.count v ≤ (ks.flatMap Term.varList).count v) →
        MulWeak (mpoGe (extPrec P)) (mpoGt (extPrec P))
          (ks.flatMap (fun u => unwrapComp (flattenNorm G (u.subst σ))))
          (ys.flatMap (fun x => unwrapComp (flattenNorm G (σ x)))) := by
      intro ks; induction ks with
      | nil =>
        intro ys _ hys
        cases ys with
        | nil => exact mulWeak_refl (fun _ h => by cases h)
        | cons y _ => have := hys y; simp at this
      | cons u ks' ihk =>
        intro ys hmem hys
        have hspec := peelList_spec u.varList ys
        let p := (peelList u.varList ys).1
        let rem := (peelList u.varList ys).2
        have hrem_le : ∀ v, rem.count v ≤ (ks'.flatMap Term.varList).count v := by
          intro v; have hv := hys v; rw [List.flatMap_cons, List.count_append] at hv
          rw [hspec.2.2 v]; omega
        have h1 := hstep_single u (hmem u (by simp)) p hspec.2.1
        have h2 := ihk rem (fun z hz => hmem z (by simp [hz])) hrem_le
        have hcomb := h1.append h2
        simp only [Bool.false_or, ← List.flatMap_append] at hcomb
        exact hcomb.of_perm (.refl _) (perm_flatMap _ hspec.1.symm)
    refine mpo_mkFlat_of_mulRel P (G := G) hus_rig hB ?_
    exact hmul_part us t.varList (fun _ h => h) (fun v => by rw [hus_vars]; exact hnd v)

/-- **Theorem 43 (Saito–Hirokawa 2024, §6; with `≿_mpo` fix):**
If `S` is non-duplicating and every rule `ℓ → r ∈ S` satisfies `ℓ ≿_G r` or `r ∈ T(G ∪ F_c, V)`,
then every ground step `s →_S t` satisfies `s↓ ≿_mpo t↓`. -/
theorem theorem43_step_S_ground_flatten_mpoGe {F V : Type} [DecidableEq V] (P : OrderPair F)
    (G : F → Prop) [DecidablePred G] {S : TRS (FlatSym F) V}
    (hnd : NonDuplicating S)
    (hS : ∀ rl, S rl → precGe (extPrec P) (FlatG G) rl.lhs rl.rhs ∨ OnlyG G rl.rhs)
    {s t : Term (FlatSym F) V} (hgs : s.Ground) (hstep : Step S s t) :
    mpoGe (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
  rcases hstep with ⟨rl, c, σ, hrl, rfl, rfl⟩
  apply lemma36_42_ctx_flatten_mpo P G c
  rcases hS rl hrl with hge | hG
  · exact lemma38_precGe_subst_flatten P G σ hge
  · exact lemma41_nondup_G_ground_flatten P G σ (hnd rl hrl) hG (Subterm.ground hgs ⟨c, rfl⟩)

/-- **Theorem 48 (Saito–Hirokawa 2024, §7):** Extended flattened-MPO criterion for relative
termination supporting transitional rules `ℓ = f(x₁,...,xₘ) ≿_mpo g(y₁,...,yₙ) = r↓_G`. -/
theorem theorem48_extended_flattened_mpo {F : Type} (P : OrderPair F) (hWF : P.WellFounded)
    (G : F → Prop) [DecidablePred G] {R S : TRS F Nat}
    (hR : TRSOrients R (precGt P G)) (hnd : NonDuplicating S)
    (hS : ∀ rl, S rl →
      precGe P G rl.lhs rl.rhs ∨
      OnlyG G (liftFlat rl.rhs) ∨
      (∃ (f g : F) (xs ys : List Nat), ¬ G f ∧ ¬ G g ∧
        rl.lhs = .app f (xs.map Term.var) ∧
        flattenNorm G (liftFlat rl.rhs) = .app (.orig g) (ys.map Term.var) ∧
        mpoGe (extPrec P) (liftFlat rl.lhs) (flattenNorm G (liftFlat rl.rhs)))) :
    RelTerminating R S := by
  let σ₀ : Subst (FlatSym F) Nat := fun _ => .app (.comp 0) []
  let embed : Term F Nat → Term (FlatSym F) Nat := fun t => flattenNorm G ((liftFlat t).subst σ₀)
  have hground : ∀ t : Term F Nat, ((liftFlat t).subst σ₀).Ground := fun t =>
    Term.ground_subst (fun _ _ => by simp [σ₀, Term.Ground])
  have hprecGt_lift : ∀ {s t : Term F Nat}, precGt P G s t →
      precGt (extPrec P) (FlatG G) (liftFlat s) (liftFlat t) := by
    intro s t h; induction t using Term.ind with
    | hvar _ =>
      cases h with
      | subterm hnf hsub =>
        simp only [liftFlat_app]; exact .subterm hnf (by simpa [liftFlat_app] using liftFlat_strictSubterm hsub)
    | happ g ts ih =>
      cases h with
      | subterm hnf hsub =>
        simp only [liftFlat_app]; exact .subterm hnf (by simpa [liftFlat_app] using liftFlat_strictSubterm hsub)
      | prec hnf hfg hts =>
        simp only [liftFlat_app]
        refine .prec hnf hfg (fun u hu => ?_)
        rw [List.mem_map] at hu; rcases hu with ⟨v, hv, rfl⟩
        simpa only [liftFlat_app] using ih v hv (hts v hv)
  have hstepR : ∀ {s t : Term F Nat}, Step R s t → mpoGt (extPrec P) (embed s) (embed t) := by
    rintro s t ⟨rl, c, σ, hrl, rfl, rfl⟩
    simp only [embed, liftFlat_fill, Ctx.subst_fill, liftFlat_subst, Term.subst_comp]
    apply lemma36_42_ctx_flatten_mpo P G ((liftFlatCtx c).subst σ₀)
    exact lemma33_precGt_flatten P G
      (lemma32_precGt_subst (extPrec P) (FlatG G) _ (hprecGt_lift (hR rl hrl)))
  have hstepS : ∀ {s t : Term F Nat}, Step S s t → mpoGe (extPrec P) (embed s) (embed t) := by
    rintro s t ⟨rl, c, σ, hrl, rfl, rfl⟩
    simp only [embed, liftFlat_fill, Ctx.subst_fill, liftFlat_subst, Term.subst_comp]
    let σ' : Subst (FlatSym F) Nat := fun x => (liftFlat (σ x)).subst σ₀
    apply lemma36_42_ctx_flatten_mpo P G ((liftFlatCtx c).subst σ₀)
    rcases hS rl hrl with ⟨f, g, ts, hnf, hfg, hl, hr⟩ | hG | ⟨f, g, xs, ys, hnf, hng, hl, hr, hmpo⟩
    · exact lemma38_precGe_subst_flatten P G σ'
        ⟨.orig f, .orig g, ts.map liftFlat, hnf, hfg, by rw [hl, liftFlat_app], by rw [hr, liftFlat_app]⟩
    · exact lemma41_nondup_G_ground_flatten P G σ'
        (fun x => by simpa [liftFlat_varList] using hnd rl hrl x) hG
        (Term.ground_subst (fun x _ => hground (σ x)))
    · let τ : Subst (FlatSym F) Nat := fun x => flattenNorm G (σ' x)
      have hL : flattenNorm G ((liftFlat rl.lhs).subst σ') = (liftFlat rl.lhs).subst τ := by
        rw [hl, liftFlat_app, Term.subst_app, flattenNorm_orig_of_not_G G hnf, Term.subst_app]
        simp [List.map_map, Function.comp_def, τ]
      have hR' : flattenNorm G ((liftFlat rl.rhs).subst σ') =
          (flattenNorm G (liftFlat rl.rhs)).subst τ := by
        rw [flattenNorm_subst_left G σ' (liftFlat rl.rhs), hr, Term.subst_app,
            flattenNorm_orig_of_not_G G hng, Term.subst_app]
        simp [List.map_map, Function.comp_def, τ]
      rw [hL, hR']; exact mpo_subst (extPrec P) τ hmpo
  have hstarS : ∀ {s t : Term F Nat}, RedStar (Step S) s t →
      mpoGe (extPrec P) (embed s) (embed t) := by
    intro s t h; induction h with
    | refl => exact mpo_refl (extPrec P) _
    | tail _ hs ih => exact mpo_trans_bool (extPrec P) ih (hstepS hs)
  refine Subrelation.wf (r := InvImage (fun y x => mpoGt (extPrec P) x y) embed) ?_
    (InvImage.wf embed (wf_mpoGt (extPrec P) (extPrec_wf P hWF)))
  rintro t s ⟨s', t', h1, h2, h3⟩
  have h12 : mpoGt (extPrec P) (embed s) (embed t') := by
    simpa using mpo_trans_bool (extPrec P) (hstarS h1) (hstepR h2)
  exact (by simpa using mpo_trans_bool (extPrec P) h12 (hstarS h3) : mpoGt (extPrec P) (embed s) (embed t))

/-- **Theorem 30 (Saito–Hirokawa 2024, §5–§6):** Flattened-MPO criterion for relative termination
(immediate specialization of Theorem 48). -/
theorem theorem30_flattened_mpo_relTerminating {F : Type} (P : OrderPair F) (hWF : P.WellFounded)
    (G : F → Prop) [DecidablePred G] {R S : TRS F Nat}
    (hR : TRSOrients R (precGt P G)) (hnd : NonDuplicating S)
    (hS : ∀ rl, S rl → precGe P G rl.lhs rl.rhs ∨ OnlyG G (liftFlat rl.rhs)) :
    RelTerminating R S :=
  theorem48_extended_flattened_mpo P hWF G hR hnd (fun rl hrl =>
    (hS rl hrl).elim Or.inl (fun h => Or.inr (Or.inl h)))

/-- Lifting `RelTerminating R S` to `RelTerminatingWF ar R S`. -/
theorem relTerminatingWF_of_relTerminating {F V : Type} {ar : F → Nat} {R S : TRS F V}
    (h : RelTerminating R S) : RelTerminatingWF ar R S := by
  refine Subrelation.wf (r := fun y x => RelStep R S x y) ?_ h
  rintro y x ⟨x', y', h1, h2, h3⟩
  exact ⟨x', y', RedStar.mono (fun _ _ hs => hs.2) h1, h2.2, RedStar.mono (fun _ _ hs => hs.2) h3⟩

/-- **Theorem 31 (Saito–Hirokawa 2024, §5; with repaired `decRulesRel`):**
Relative-DP simulation via `A`-induced labeling and precedence with `G = C_R` (all 6 claims). -/
theorem theorem31_relative_dp_simulation {F A : Type} {ar : F → Nat}
    (alg : OrderedAlgebra (MarkedSym F) A) (hWF : alg.ord.WellFounded)
    {R S : TRS F Nat} [DecidablePred (definedSyms R)] (hRval : R.IsValid) :
    let L := aInducedLabeling (definedSyms R) alg
    let P := aInducedPrec (definedSyms R) alg
    let G := fun ls : LabSym L => ctorSyms R ls.sym
    (∀ (f : F) {xs ys : List A}, ListRel alg.ord.ge xs ys →
      alg.ord.ge (L.labFn f xs) (L.labFn f ys)) ∧
    P.WellFounded ∧
    (TRSOrients (dpTRS R) (algGt alg) → TRSOrients (labelTRS (origAlg alg) L R) (precGt P G)) ∧
    (NonDuplicating S → NonDuplicating (labelTRS (origAlg alg) L S)) ∧
    (Dominates R S → Dominates (labelTRS (origAlg alg) L R) (labelTRS (origAlg alg) L S)) ∧
    TRSOrients (decRulesRel ar L alg.ord.ge) (precGe P G) := by
  have h21 := theorem21_dp_simulation (ar := ar) alg hWF hRval
  refine ⟨h21.1, h21.2.1, h21.2.2.1, ?_, ?_, h21.2.2.2⟩
  · rintro hnd rl' ⟨rl, α, hrl, rfl⟩ x
    simp only [labTerm_varList]; exact hnd rl hrl x
  · rintro hdom rl' ⟨rl, α, hrl, rfl⟩ ls hfun ⟨rlR', ⟨rlR, β, hrlR, rfl⟩, hroot⟩
    have hfun_orig : ∀ t : Term F Nat,
        (labTerm (origAlg alg) (aInducedLabeling (definedSyms R) alg) α t).HasFun ls →
        t.HasFun ls.sym := by
      intro t ht; induction t using Term.ind with
      | hvar _ => simp only [labTerm_var] at ht; cases ht
      | happ f ts ih =>
        simp only [labTerm_app] at ht; cases ht with
        | root => exact .root ts
        | arg hmem hsub =>
          rw [List.mem_map] at hmem; rcases hmem with ⟨v, hv, rfl⟩; exact .arg hv (ih v hv hsub)
    have hdef : definedSyms R ls.sym := by
      cases hl : rlR.lhs with
      | var _ => simp [hl, Term.root?] at hroot
      | app f _ =>
        simp only [hl, labTerm_app, Term.root?, Option.some.injEq] at hroot
        exact ⟨rlR, hrlR, by simp [hl, Term.root?, ← hroot]⟩
    exact hdom rl hrl ls.sym (hfun_orig rl.rhs hfun) hdef

/-- **Definition 45 (Saito–Hirokawa 2024, §7):** `R` almost dominates `S` if every rule `ℓ → r ∈ S`
either has `r ∈ T(C_R, V)` or has `ℓ = f(x₁,...,xₙ)` (`f ∈ D_R`) and `r↓_{C_R} = f(y₁,...,yₙ)`. -/
def AlmostDominates {F : Type} (ar : F → Nat) (R S : TRS F Nat) : Prop :=
  ∀ rl, S rl →
    (∀ f, rl.rhs.HasFun f → ctorSyms R f) ∨
    (∃ (f : F) (xs ys : List Nat), definedSyms R f ∧
      rl.lhs = .app f (xs.map Term.var) ∧
      HasNormalForm (FlatStep ar (ctorSyms R)) (liftFlat rl.rhs) (.app (.orig f) (ys.map Term.var)))

/-- Dominance immediately implies almost-dominance. -/
theorem almostDominates_of_dominates {F : Type} (ar : F → Nat) {R S : TRS F Nat}
    (h : Dominates R S) : AlmostDominates ar R S := fun rl hrl => Or.inl (h rl hrl)

-- Unlabeling map on `Term (FlatSym (LabSym L)) V`.
private def unlabFlat {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg} :
    Term (FlatSym (LabSym L)) V → Term (FlatSym F) V
  | .var x => .var x
  | .app (.orig ls) ts => .app (.orig ls.sym) (ts.map unlabFlat)
  | .app (.comp k) ts => .app (.comp k) (ts.map unlabFlat)

@[simp] private theorem unlabFlat_var {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (x : V) : unlabFlat (L := L) (.var x) = .var x := by simp [unlabFlat]

@[simp] private theorem unlabFlat_orig {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (ls : LabSym L) (ts : List (Term (FlatSym (LabSym L)) V)) :
    unlabFlat (.app (.orig ls) ts) = .app (.orig ls.sym) (ts.map unlabFlat) := by simp [unlabFlat]

@[simp] private theorem unlabFlat_comp {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (k : Nat) (ts : List (Term (FlatSym (LabSym L)) V)) :
    unlabFlat (L := L) (.app (.comp k) ts) = .app (.comp k) (ts.map unlabFlat) := by simp [unlabFlat]

-- `unlabFlat` commutes with `flattenNorm ∘ liftFlat ∘ labTerm`.
private theorem unlabFlat_flattenNorm_labTerm {F V A : Type} (alg : OrderedAlgebra F A)
    (L : Labeling alg) (G : F → Prop) [DecidablePred G] (α : V → A) (t : Term F V) :
    unlabFlat (flattenNorm (fun ls : LabSym L => G ls.sym) (liftFlat (labTerm alg L α t))) =
      flattenNorm G (liftFlat t) := by
  have hunw : ∀ u : Term (FlatSym (LabSym L)) V,
      (unwrapComp u).map unlabFlat = unwrapComp (unlabFlat u) := by
    intro u; cases u with
    | var _ => simp [unwrapComp]
    | app f ts => cases f <;> simp [unwrapComp]
  have hmk : ∀ ws : List (Term (FlatSym (LabSym L)) V),
      unlabFlat (mkFlat ws) = mkFlat (ws.map unlabFlat) := by
    intro ws; cases ws with
    | nil => simp [mkFlat]
    | cons w rest => cases rest with | nil => rfl | cons _ _ => simp [mkFlat]
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    have hfm : ((ts.map (fun u => flattenNorm (fun ls : LabSym L => G ls.sym)
        (liftFlat (labTerm alg L α u)))).flatMap unwrapComp).map unlabFlat =
        (ts.map (fun u => flattenNorm G (liftFlat u))).flatMap unwrapComp := by
      rw [List.map_flatMap, List.flatMap_map, List.flatMap_map]
      induction ts with
      | nil => rfl
      | cons u us ihu =>
        simp only [List.flatMap_cons]
        rw [hunw, ih u (by simp), ihu (fun v hv => ih v (by simp [hv]))]
    by_cases hgf : G f
    · rw [labTerm_app, liftFlat_app, flattenNorm_orig_of_G (fun ls : LabSym L => G ls.sym) hgf,
          liftFlat_app, flattenNorm_orig_of_G G hgf, hmk, List.map_map]
      exact congrArg mkFlat (by simpa [Function.comp_def] using hfm)
    · rw [labTerm_app, liftFlat_app, flattenNorm_orig_of_not_G (fun ls : LabSym L => G ls.sym) hgf,
          liftFlat_app, flattenNorm_orig_of_not_G G hgf, unlabFlat_orig]
      simp only [List.map_map]
      exact congrArg (Term.app (FlatSym.orig f)) (List.map_congr_left (fun u hu => ih u hu))

-- Extracting the unique matching subterm `f(targs)` of `r` whose root label governs `lab(r, α)↓`.
private theorem labTerm_transitional_subterm {F A : Type} (alg : OrderedAlgebra (MarkedSym F) A)
    {D : F → Prop} [DecidablePred D] (α : Nat → A) {f : F} (hf : D f)
    {r : Term F Nat} {ys : List Nat}
    (hfl : flattenNorm (fun g => ¬ D g) (liftFlat r) = .app (.orig f) (ys.map Term.var)) :
    let L := aInducedLabeling D alg
    ∃ targs : List (Term F Nat), Subterm r (.app f targs) ∧
      flattenNorm (fun ls : LabSym L => ¬ D ls.sym) (liftFlat (labTerm (origAlg alg) L α r)) =
        .app (.orig ⟨f, L.labFn f (targs.map (eval (origAlg alg) α)), L.labFn_mem f _⟩)
          (ys.map Term.var) := by
  let L := aInducedLabeling D alg
  let Glab : LabSym L → Prop := fun ls => ¬ D ls.sym
  let G : F → Prop := fun g => ¬ D g
  have hunlab_var : ∀ {u : Term (FlatSym (LabSym L)) Nat} {y : Nat},
      unlabFlat u = .var y → u = .var y := by
    intro u y h; cases u with
    | var _ => simp at h; rw [h]
    | app g _ => cases g <;> simp at h
  induction r using Term.ind with
  | hvar _ => simp at hfl
  | happ h args ih =>
    by_cases hdh : D h
    · have hnh : ¬ G h := fun hc => hc hdh
      rw [liftFlat_app, flattenNorm_orig_of_not_G G hnh, List.map_map] at hfl
      injection hfl with hf_eq hargs_eq; injection hf_eq with hhf; subst hhf
      refine ⟨args, Subterm.refl _, ?_⟩
      let hsym : LabSym L := ⟨h, L.labFn h (args.map (eval (origAlg alg) α)), L.labFn_mem h _⟩
      have hnh' : ¬ Glab hsym := hnh
      change flattenNorm Glab (liftFlat (labTerm (origAlg alg) L α (.app h args))) =
        .app (.orig hsym) (ys.map Term.var)
      rw [labTerm_app, liftFlat_app, flattenNorm_orig_of_not_G Glab hnh', List.map_map, List.map_map]
      congr 1
      apply List.ext_getElem
      · have := congrArg List.length hargs_eq; simpa using this
      · intro i hi1 hi2
        have hi_a : i < args.length := by simpa using hi1
        have heq_i := congrArg (fun l => l[i]?) hargs_eq
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi_a,
          List.getElem?_eq_getElem (by simpa using hi2), Option.map_some, Option.some.injEq,
          Function.comp_apply] at heq_i
        have hcomp := unlabFlat_flattenNorm_labTerm (origAlg alg) L G α args[i]
        rw [heq_i] at hcomp
        simpa [hi_a, hi2] using hunlab_var hcomp
    · rw [liftFlat_app, flattenNorm_orig_of_G G hdh, List.map_map] at hfl
      have hws_eq : (args.map (flattenNorm G ∘ liftFlat)).flatMap unwrapComp =
          [.app (.orig f) (ys.map Term.var)] := by
        cases hws : (args.map (flattenNorm G ∘ liftFlat)).flatMap unwrapComp with
        | nil => rw [hws] at hfl; cases hfl
        | cons w rest =>
          cases rest with
          | nil => rw [hws] at hfl; simp only [mkFlat] at hfl; rw [hfl]
          | cons _ _ => rw [hws] at hfl; cases hfl
      have hmem_u : ∃ u ∈ args,
          flattenNorm G (liftFlat u) = .app (.orig f) (ys.map Term.var) := by
        have h1 : Term.app (.orig f) (ys.map Term.var) ∈
            (args.map (flattenNorm G ∘ liftFlat)).flatMap unwrapComp := by
          rw [hws_eq]; simp
        rw [List.mem_flatMap] at h1; rcases h1 with ⟨v, hv, hvw⟩
        rw [List.mem_map] at hv; rcases hv with ⟨u, hu, rfl⟩
        dsimp only [Function.comp_apply] at hvw
        have hlen_u : (unwrapComp (flattenNorm G (liftFlat u))).length ≤ 1 := by
          have hsub : ∀ l : List (Term (FlatSym F) Nat),
              l ∈ (args.map (flattenNorm G ∘ liftFlat)).map unwrapComp →
              l.length ≤ ((args.map (flattenNorm G ∘ liftFlat)).flatMap unwrapComp).length := by
            intro l hl; rw [List.mem_map] at hl; rcases hl with ⟨z, hz, rfl⟩
            rcases List.append_of_mem hz with ⟨a', b', hab⟩
            rw [hab, List.flatMap_append, List.flatMap_cons]; simp; omega
          have := hsub _ (List.mem_map_of_mem (List.mem_map_of_mem hu)); rw [hws_eq] at this; exact this
        have hsingle : unwrapComp (flattenNorm G (liftFlat u)) = [.app (.orig f) (ys.map Term.var)] := by
          cases huc : unwrapComp (flattenNorm G (liftFlat u)) with
          | nil => rw [huc] at hvw; cases hvw
          | cons w rest =>
            cases rest with
            | nil => rw [huc] at hvw; cases hvw with | head => rfl | tail _ hc => cases hc
            | cons _ _ => rw [huc] at hlen_u; simp at hlen_u
        exact ⟨u, hu, by rw [← mkFlat_unwrapComp_flattenNorm G (liftFlat u), hsingle]; rfl⟩
      rcases hmem_u with ⟨u, hu, hu_fl⟩
      rcases ih u hu hu_fl with ⟨targs, hsub_u, hu_lab⟩
      refine ⟨targs, (strictSubterm_app_iff.mpr ⟨u, hu, hsub_u⟩).toSubterm, ?_⟩
      have hcomp := unlabFlat_flattenNorm_labTerm (origAlg alg) L G α (.app h args)
      rw [liftFlat_app, flattenNorm_orig_of_G G hdh, List.map_map, hws_eq] at hcomp
      simp only [mkFlat] at hcomp
      let wsLab := (args.map (fun v =>
        flattenNorm Glab (liftFlat (labTerm (origAlg alg) L α v)))).flatMap unwrapComp
      have hfl_lab : flattenNorm Glab (liftFlat (labTerm (origAlg alg) L α (.app h args))) =
          mkFlat wsLab := by
        rw [labTerm_app, liftFlat_app, flattenNorm_orig_of_G Glab hdh, List.map_map, List.map_map]
        rfl
      rw [hfl_lab] at hcomp ⊢
      cases hws2 : wsLab with
      | nil => rw [hws2] at hcomp; simp [mkFlat] at hcomp
      | cons w rest =>
        cases rest with
        | nil =>
          have hw_mem : Term.app (.orig ⟨f, L.labFn f (targs.map (eval (origAlg alg) α)), L.labFn_mem f _⟩)
              (ys.map Term.var) ∈ w :: [] := by
            rw [← hws2]; dsimp only [wsLab]; rw [List.mem_flatMap]
            exact ⟨flattenNorm Glab (liftFlat (labTerm (origAlg alg) L α u)),
              List.mem_map.mpr ⟨u, hu, rfl⟩, by rw [hu_lab]; simp [L, unwrapComp]⟩
          cases hw_mem with | head => rfl | tail _ hc => cases hc
        | cons _ _ => rw [hws2] at hcomp; simp [mkFlat] at hcomp

-- Sub-multiset variable lists yield `MulWeak (mpoGe P) (mpoGt P)` on `.var` lists.
private theorem mulWeak_var_of_count_le {F V : Type} [DecidableEq V] (P : OrderPair F)
    {xs ys : List V} (h : ∀ v, ys.count v ≤ xs.count v) :
    MulWeak (mpoGe P) (mpoGt P) (xs.map Term.var) (ys.map Term.var) := by
  have hspec := peelList_spec xs ys
  have hrem_nil : (peelList xs ys).2 = [] := by
    cases hEq : (peelList xs ys).2 with
    | nil => rfl
    | cons z zs =>
      have hc := hspec.2.2 z; rw [hEq] at hc
      have hpos : 0 < (z :: zs).count z := by simp
      have := h z; omega
  have hp_perm : ys.Perm (peelList xs ys).1 := by simpa [hrem_nil] using hspec.1
  have hpeel2 := peelList_spec (peelList xs ys).1 xs
  have hrem2_nil : (peelList (peelList xs ys).1 xs).1.Perm (peelList xs ys).1 := by
    have hle_back : ∀ v, (peelList xs ys).1.count v ≤ (peelList (peelList xs ys).1 xs).1.count v := by
      intro v; have h1 := hspec.2.1 v; have h2 := hpeel2.2.2 v
      have hsum : xs.count v = (peelList (peelList xs ys).1 xs).1.count v +
          (peelList (peelList xs ys).1 xs).2.count v := by
        rw [← List.count_append]; exact hpeel2.1.count_eq (a := v)
      omega
    exact List.perm_iff_count.mpr (fun v => Nat.le_antisymm (hpeel2.2.1 v) (hle_back v))
  refine ⟨((peelList xs ys).1).map (fun v => (.var v, .var v)),
    ((peelList (peelList xs ys).1 xs).2).map Term.var, [], ?_, ?_, ?_,
    (fun _ hm => by cases hm), (fun hb => by cases hb)⟩
  · have hpx : xs.Perm ((peelList xs ys).1 ++ (peelList (peelList xs ys).1 xs).2) :=
      hpeel2.1.trans (hrem2_nil.append (List.Perm.refl _))
    simpa [List.map_append, List.map_map, Function.comp_def] using hpx.map Term.var
  · simpa [List.map_map, Function.comp_def] using hp_perm.map Term.var
  · intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨v, _, rfl⟩; exact .varRefl v

/-- **Theorem 46 (Saito–Hirokawa 2024, §7; Ordered-Algebra Form):** If valid well-arity `R` almost
dominates valid well-arity non-duplicating `S`, and a weakly monotone well-founded `(MarkedSym F)`-
algebra `A` satisfies `DP(R) ⊆ >_A` and `R ∪ S ∪ DP_{D_R}(S) ⊆ ≳_A`, then `R / S` is relatively
terminating. -/
theorem theorem46_almost_dominant_relative_dp {F A : Type} {ar : F → Nat} {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hnd : NonDuplicating S) (hAD : AlmostDominates ar R S)
    (alg : OrderedAlgebra (MarkedSym F) A) (hWF : alg.ord.WellFounded)
    (hR : TRSOrients R (algGe (origAlg alg))) (hS : TRSOrients S (algGe (origAlg alg)))
    (hDPR : TRSOrients (dpTRS R) (algGt alg))
    (hDPS : TRSOrients (dpRules (definedSyms R) S) (algGe alg)) :
    RelTerminatingWF ar R S := by
  letI : DecidablePred (definedSyms R) := fun f => Classical.propDecidable (definedSyms R f)
  letI : DecidablePred (ctorSyms R) := fun f => inferInstanceAs (Decidable (¬ definedSyms R f))
  let L := aInducedLabeling (definedSyms R) alg
  let P := aInducedPrec (definedSyms R) alg
  letI : DecidablePred (fun ls : LabSym L => ctorSyms R ls.sym) :=
    fun ls => inferInstanceAs (Decidable (¬ definedSyms R ls.sym))
  have h31 := theorem31_relative_dp_simulation (ar := ar) (S := S) alg hWF hRval
  have hS'_nd : NonDuplicating (trsUnion (labelTRS (origAlg alg) L S) (decRulesRel ar L alg.ord.ge)) := by
    rintro rl (hlab | ⟨f, a, b, ha, hb, _, _, rfl⟩)
    · exact h31.2.2.2.1 hnd rl hlab
    · intro x; simp only [Term.varList_app]; exact Nat.le_refl _
  have hRelLab : RelTerminating (labelTRS (origAlg alg) L R)
      (trsUnion (labelTRS (origAlg alg) L S) (decRulesRel ar L alg.ord.ge)) := by
    refine theorem48_extended_flattened_mpo P h31.2.1 (fun ls : LabSym L => ctorSyms R ls.sym)
      (h31.2.2.1 hDPR) hS'_nd ?_
    rintro rl' (⟨rl, α, hrl, rfl⟩ | hdec)
    · rcases hAD rl hrl with hctor | ⟨f, xs, ys, hf_def, hlhs, hnf⟩
      · refine Or.inr (Or.inl (fun fs hfun => ?_))
        cases fs with
        | comp _ => trivial
        | orig ls =>
          have horig : ∀ t : Term F Nat, (liftFlat (labTerm (origAlg alg) L α t)).HasFun (.orig ls) →
              t.HasFun ls.sym := by
            intro t ht; induction t using Term.ind with
            | hvar _ => simp only [labTerm_var, liftFlat_var] at ht; cases ht
            | happ g ts ih =>
              simp only [labTerm_app, liftFlat_app, List.map_map] at ht
              cases ht with
              | root => exact .root ts
              | arg hm hsub =>
                rw [List.mem_map] at hm; rcases hm with ⟨v, hv, rfl⟩; exact .arg hv (ih v hv hsub)
          exact hctor ls.sym (horig rl.rhs hfun)
      · have hfl_eq : flattenNorm (ctorSyms R) (liftFlat rl.rhs) =
            Term.app (FlatSym.orig f) (ys.map Term.var) :=
          un_implies_unr (confluent_implies_un (flatStep_convergent ar (ctorSyms R)).2) _ _ _
            (flattenNorm_hasNormalForm (ctorSyms R) (liftFlat_wellArity (hSwar rl hrl).2)) hnf
        rcases labTerm_transitional_subterm alg α hf_def hfl_eq with ⟨targs, hsub_t, hlab_fl⟩
        let fa : LabSym L :=
          ⟨f, L.labFn f ((xs.map Term.var).map (eval (origAlg alg) α)), L.labFn_mem f _⟩
        let fb : LabSym L :=
          ⟨f, L.labFn f (targs.map (eval (origAlg alg) α)), L.labFn_mem f _⟩
        have hnot_st : ¬ StrictSubterm rl.lhs (.app f targs) := by
          rw [hlhs]; intro hst
          rcases strictSubterm_app_iff.mp hst with ⟨u, hu, hut⟩
          rw [List.mem_map] at hu; rcases hu with ⟨x, _, rfl⟩
          rcases subterm_iff_eq_or_strict.mp hut with heq | hst2
          · cases heq
          · exact not_strictSubterm_var x _ hst2
        have hdp_S : dpRules (definedSyms R) S ⟨markRoot rl.lhs, markRoot (.app f targs)⟩ :=
          ⟨rl, f, f, xs.map Term.var, targs, hrl, hlhs, hsub_t, hf_def, hf_def, hnot_st, rfl⟩
        have hge_ab : alg.ord.ge fa.label fb.label := by
          have h := hDPS _ hdp_S α
          rw [hlhs, eval_markRoot_app, eval_markRoot_app] at h
          simpa [fa, fb, L, aInducedLabeling, hf_def] using h
        have hcount_le : ∀ v, ys.count v ≤ xs.count v := by
          intro v
          have hys_v : ys = (flattenNorm (ctorSyms R) (liftFlat rl.rhs)).varList := by
            rw [hfl_eq]; simp [Term.varList_app, List.flatMap_map]
          have hxs_v : xs = rl.lhs.varList := by
            rw [hlhs]; simp [Term.varList_app, List.flatMap_map]
          rw [hys_v, flattenNorm_varList, liftFlat_varList, hxs_v]; exact hnd rl hrl v
        have hlab_lhs : labTerm (origAlg alg) L α rl.lhs = .app fa (xs.map Term.var) := by
          rw [hlhs, labTerm_app, List.map_map]; simp [fa, Function.comp_def]
        refine Or.inr (Or.inr ⟨fa, fb, xs, ys, fun hc => hc hf_def, fun hc => hc hf_def,
          hlab_lhs, hlab_fl, ?_⟩)
        dsimp only
        have hlab_fl' : flattenNorm (fun ls : LabSym L => ctorSyms R ls.sym)
            (liftFlat (labTerm (origAlg alg) L α rl.rhs)) = .app (.orig fb) (ys.map Term.var) := hlab_fl
        rw [hlab_lhs, hlab_fl', liftFlat_app, List.map_map]
        exact Mpo.of_mulRel (Or.inl ⟨hf_def, hf_def, hge_ab⟩)
          (by simpa [Function.comp_def] using mulWeak_var_of_count_le (extPrec P) hcount_le)
    · exact Or.inl (h31.2.2.2.2.2 rl' hdec)
  exact (theorem7_geser_semantic_labeling (origAlg alg) L hRval hRwar hSval hSwar hR hS).mpr
    (relTerminatingWF_of_relTerminating hRelLab)

/-- **Theorem 46 (Saito–Hirokawa 2024, §7; Reduction-Pair Form):** Exact statement with a
`ReductionPair (MarkedSym F) Nat` via the term algebra `reductionPairTermAlg`. -/
theorem theorem46_almost_dominant_relative_dp_reductionPair {F : Type} {ar : F → Nat}
    {R S : TRS F Nat} (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hnd : NonDuplicating S) (hAD : AlmostDominates ar R S)
    (M : ReductionPair (MarkedSym F) Nat)
    (hR : TRSOrients (liftTRS R) M.ord.ge) (hS : TRSOrients (liftTRS S) M.ord.ge)
    (hDPR : TRSOrients (dpTRS R) M.ord.gt)
    (hDPS : TRSOrients (dpRules (definedSyms R) S) M.ord.ge) :
    RelTerminatingWF ar R S := by
  refine theorem46_almost_dominant_relative_dp hRval hRwar hSval hSwar hnd hAD
    (reductionPairTermAlg M) M.wf ?_ ?_ ?_ ?_
  · exact (trsOrients_liftTRS_algGe_iff (reductionPairTermAlg M) R).mp (fun rl hrl α => by
      rw [eval_reductionPairTermAlg, eval_reductionPairTermAlg]; exact M.ge_subst α (hR rl hrl))
  · exact (trsOrients_liftTRS_algGe_iff (reductionPairTermAlg M) S).mp (fun rl hrl α => by
      rw [eval_reductionPairTermAlg, eval_reductionPairTermAlg]; exact M.ge_subst α (hS rl hrl))
  · intro dp hdp α
    rw [eval_reductionPairTermAlg, eval_reductionPairTermAlg]; exact M.gt_subst α (hDPR dp hdp)
  · intro dp hdp α
    rw [eval_reductionPairTermAlg, eval_reductionPairTermAlg]; exact M.ge_subst α (hDPS dp hdp)

/-- **Theorem 23 (Saito–Hirokawa 2024, §5; Iborra–Nishida–Vidal–Yamada 2017, Theorem 2):**
If valid well-arity `R` dominates valid well-arity non-duplicating `S`, then `R / S` is relatively
terminating iff `DP(R) ⊆ >_A` and `R ∪ S ⊆ ≳_A` for some weakly monotone well-founded algebra. -/
theorem theorem23_iborra_relative_dp {F : Type} {ar : F → Nat} {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hdom : Dominates R S) (hnd : NonDuplicating S) :
    RelTerminatingWF ar R S ↔
      ∃ (A : Type) (alg : OrderedAlgebra (MarkedSym F) A),
        alg.ord.WellFounded ∧
        TRSOrients R (algGe (origAlg alg)) ∧
        TRSOrients S (algGe (origAlg alg)) ∧
        TRSOrients (dpTRS R) (algGt alg) := by
  constructor
  · intro hTerm
    refine ⟨{ t : Term F Nat // t.WellArity ar },
      wfTermAlg ar hRval hRwar hSval hSwar hTerm,
      wfTermAlg_wf ar hRval hRwar hSval hSwar hTerm,
      (wfTermAlg_orients ar hRval hRwar hSval hSwar hTerm).1,
      (wfTermAlg_orients ar hRval hRwar hSval hSwar hTerm).2.1,
      (wfTermAlg_orients ar hRval hRwar hSval hSwar hTerm).2.2⟩
  · rintro ⟨A, alg, hWF, hR, hS, hDP⟩
    refine theorem46_almost_dominant_relative_dp hRval hRwar hSval hSwar hnd
      (almostDominates_of_dominates ar hdom) alg hWF hR hS hDP ?_
    rintro dp ⟨rl, _, g, _, ts, hrl, _, hsub, _, hg_def, _, rfl⟩
    have hfun : rl.rhs.HasFun g := by
      rcases hsub with ⟨c, heq⟩; rw [heq]; clear heq
      induction c with | hole => exact .root ts | app _ _ _ _ ihc => exact .arg (by simp) ihc
    exact False.elim (hdom rl hrl g hfun hg_def)

/-! ## Section 2: Certified Paper Examples (§1, §3–§5, §7–§8) -/

/-- Signature for Examples 6 and 8 (`f(1)`, `g(1)`). -/
inductive Ex6Sym : Type where | f | g deriving DecidableEq

/-- Arity for `Ex6Sym`. -/
def ex6Ar : Ex6Sym → Nat | .f => 1 | .g => 1

/-- Single-rule TRS `R = { f(f(x)) → f(g(f(x))) }` of Examples 6 and 8. -/
def ex6R : TRS Ex6Sym Nat := fun rl =>
  rl = ⟨.app .f [.app .f [.var 0]], .app .f [.app .g [.app .f [.var 0]]]⟩

/-- **Examples 6 & 8 (Saito–Hirokawa 2024, §3):** `R = { f(f(x)) → f(g(f(x))) }` is terminating
via Theorem 7 (semantic labeling on `{false, true}` with `f_A(x) = true, g_A(x) = false`) and
Theorem 5 (MPO with `f_true ≻ f_false ≻ g`). -/
theorem example6_8_terminating : TerminatingWF ex6Ar ex6R := by
  let alg : OrderedAlgebra Ex6Sym Bool := {
    default := false
    interp := fun s _ => match s with | .f => true | .g => false
    ord := natRankOrderPair (fun b => if b then 1 else 0)
    weakMono := fun s _ _ _ => by cases s <;> exact Nat.le_refl _
  }
  let L : Labeling alg := {
    labels := fun s a => match s with | .f => True | .g => a = false
    labFn := fun s as => match s with | .f => as.headD false | .g => false
    labFn_mem := fun s _ => by cases s <;> simp
    weakMono := fun s xs ys hrel => by
      cases s with
      | g => exact Nat.le_refl _
      | f => cases hrel with | nil => exact Nat.le_refl _ | cons h _ => exact h
  }
  let rank : LabSym L → Nat := fun ls => match ls.sym with
    | .f => if ls.label then 2 else 1
    | .g => 0
  let P : OrderPair (LabSym L) := natRankOrderPair rank
  have hRval : ex6R.IsValid := by
    rintro _ rfl; refine ⟨by simp [Term.isVar], fun x hx => ?_⟩; simpa [Term.hasVar] using hx
  have hRwar : ex6R.WellArity ex6Ar := by
    rintro _ rfl
    exact ⟨wellArity_app1 rfl (wellArity_app1 rfl (.var 0)),
      wellArity_app1 rfl (wellArity_app1 rfl (wellArity_app1 rfl (.var 0)))⟩
  have hRelLab : RelTerminating (labelTRS alg L ex6R)
      (trsUnion (labelTRS alg L trsEmpty) (decRulesRel ex6Ar L alg.ord.ge)) := by
    refine (proposition3_relTerminating_iff _ _).mpr
      ⟨theorem5_mpo_monotoneReductionPair P (natRankOrderPair_wf rank), ?_, ?_⟩
    · rintro rl' (⟨_, _, hf, _⟩ | ⟨s, a, b, ha, hb, _, hge, rfl⟩)
      · exact False.elim hf
      · refine Mpo.of_mulRel ?_ (mulWeak_refl (fun _ _ => mpo_refl P _))
        cases s with
        | g => simp [P, natRankOrderPair, rank]
        | f => cases a <;> cases b <;> simp [P, alg, natRankOrderPair, rank] at hge ⊢
    · rintro rl' ⟨rl, α, rfl, rfl⟩
      simp only [labTerm_app, labTerm_var, List.map_cons, List.map_nil, eval_app, eval_var, alg, L]
      refine .precGt (by simp [P, natRankOrderPair, rank]) (fun u hu => ?_)
      cases hu with | tail _ hc => cases hc | head =>
        refine .precGt (by simp [P, natRankOrderPair, rank]) (fun v hv => ?_)
        cases hv with | tail _ hc => cases hc | head => exact .subterm (by simp) (mpo_refl P _)
  have h7 := (theorem7_geser_semantic_labeling alg L hRval hRwar
    (fun _ h => False.elim h) (fun _ h => False.elim h)
    (by rintro _ rfl α; simp [alg, natRankOrderPair, eval_app])
    (fun _ h => False.elim h)).mpr (relTerminatingWF_of_relTerminating hRelLab)
  exact (relTerminatingWF_empty_iff ex6Ar ex6R).mp h7

/-- Signature for Peano division (Examples 1, 2, 14, 16, 24, 25, 27, 29):
`0`, `s`, `-`, `÷`, and `rand`. -/
inductive DivSym : Type where | zero | succ | minus | div | rand deriving DecidableEq

/-- Arity for `DivSym`. -/
def divAr : DivSym → Nat | .zero => 0 | .succ => 1 | .minus => 2 | .div => 2 | .rand => 1

/-- Peano division TRS `R` of Examples 1, 14, 16, and 24. -/
def divR : TRS DivSym Nat := fun rl =>
  rl = ⟨.app .minus [.var 0, .app .zero []], .var 0⟩ ∨
  rl = ⟨.app .minus [.app .succ [.var 0], .app .succ [.var 1]], .app .minus [.var 0, .var 1]⟩ ∨
  rl = ⟨.app .div [.app .zero [], .app .succ [.var 1]], .app .zero []⟩ ∨
  rl = ⟨.app .div [.app .succ [.var 0], .app .succ [.var 1]],
        .app .succ [.app .div [.app .minus [.var 0, .var 1], .app .succ [.var 1]]]⟩

/-- Weak `rand` TRS `S = { rand(x) → x, rand(x) → rand(s(x)) }` of Example 24. -/
def randS : TRS DivSym Nat := fun rl =>
  rl = ⟨.app .rand [.var 0], .var 0⟩ ∨
  rl = ⟨.app .rand [.var 0], .app .rand [.app .succ [.var 0]]⟩

-- Shared validity, well-arity, defined symbols, and DP classification for `divR`.
private theorem divR_meta :
    divR.IsValid ∧ divR.WellArity divAr ∧ (∀ f, definedSyms divR f ↔ f = .minus ∨ f = .div) ∧
    (∀ dp, dpTRS divR dp →
      dp = ⟨markRoot (.app .minus [.app .succ [.var 0], .app .succ [.var 1]]),
            markRoot (.app .minus [.var 0, .var 1])⟩ ∨
      dp = ⟨markRoot (.app .div [.app .succ [.var 0], .app .succ [.var 1]]),
            markRoot (.app .minus [.var 0, .var 1])⟩ ∨
      dp = ⟨markRoot (.app .div [.app .succ [.var 0], .app .succ [.var 1]]),
            markRoot (.app .div [.app .minus [.var 0, .var 1], .app .succ [.var 1]])⟩) := by
  have hdef : ∀ f, definedSyms divR f ↔ f = .minus ∨ f = .div := by
    intro f; constructor
    · rintro ⟨rl, (rfl | rfl | rfl | rfl), hr⟩ <;> simp [Term.root?] at hr <;> subst hr <;> simp
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  refine ⟨?_, ?_, hdef, ?_⟩
  · rintro rl (rfl | rfl | rfl | rfl)
    · exact ⟨by simp [Term.isVar], fun x hx => by simpa [Term.hasVar] using hx⟩
    · exact ⟨by simp [Term.isVar], fun x hx => by
        simp [Term.hasVar] at hx ⊢; rcases hx with rfl | rfl <;> simp⟩
    · exact ⟨by simp [Term.isVar], fun x hx => by simp [Term.hasVar] at hx⟩
    · exact ⟨by simp [Term.isVar], fun x hx => by
        simp [Term.hasVar] at hx ⊢; rcases hx with (rfl | rfl) | rfl <;> simp⟩
  · have h0 := wellArity_app0 (ar := divAr) (f := .zero) (V := Nat) rfl
    have hs0 := wellArity_app1 (ar := divAr) (f := .succ) rfl (.var 0)
    have hs1 := wellArity_app1 (ar := divAr) (f := .succ) rfl (.var 1)
    rintro rl (rfl | rfl | rfl | rfl)
    · exact ⟨wellArity_app2 rfl (.var 0) h0, .var 0⟩
    · exact ⟨wellArity_app2 rfl hs0 hs1, wellArity_app2 rfl (.var 0) (.var 1)⟩
    · exact ⟨wellArity_app2 rfl h0 hs1, h0⟩
    · exact ⟨wellArity_app2 rfl hs0 hs1,
        wellArity_app1 rfl (wellArity_app2 rfl (wellArity_app2 rfl (.var 0) (.var 1)) hs1)⟩
  · rintro dp ⟨rl, _, g, _, ts, hrl, _, hsub, _, hg_def, _, rfl⟩
    have hgm := (hdef g).mp hg_def
    have hm := mem_subterms_of_subterm hsub
    rcases hrl with rfl | rfl | rfl | rfl <;>
      simp only [subterms_app, subterms_var, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    · cases hm
    · rcases hm with h | h | h <;> first | (cases h; done) | exact Or.inl (by rw [h])
    · cases hm; rcases hgm with h | h <;> cases h
    · rcases hm with h | h | h | h | h | h | h <;>
        first | (cases h; done) | (cases h; rcases hgm with h | h <;> cases h; done) |
          (rw [h]; exact Or.inr (Or.inr rfl)) | (rw [h]; exact Or.inr (Or.inl rfl))

/-- **Examples 1, 2, 14 & 16 (Saito–Hirokawa 2024, §1 & §4):** Peano division `divR` is
terminating via Corollary 13 with `0_A = 0, s_A(a) = a + 1, minus_A(a, b) = div_A(a, b) = a`. -/
theorem example1_14_16_div_terminating : TerminatingWF divAr divR := by
  rcases divR_meta with ⟨hRval, hRwar, _, hdp_cls⟩
  let alg : OrderedAlgebra (MarkedSym DivSym) Nat := {
    default := 0
    interp := fun ms as => match ms with
      | .orig .zero | .mark .zero => 0
      | .orig .succ | .mark .succ => as.headD 0 + 1
      | .orig .minus | .mark .minus | .orig .div | .mark .div | .orig .rand | .mark .rand =>
          as.headD 0
    ord := natRankOrderPair id
    weakMono := fun ms _ _ hrel => by
      have ha : ∀ {xs ys : List Nat}, ListRel (fun a b => b ≤ a) xs ys → ys.headD 0 ≤ xs.headD 0 := by
        intro xs ys hr; cases hr with | nil => exact Nat.le_refl _ | cons h _ => exact h
      have h1 := ha hrel
      cases ms with
      | orig s => cases s <;> dsimp [natRankOrderPair, id] <;> omega
      | mark s => cases s <;> dsimp [natRankOrderPair, id] <;> omega
  }
  refine (corollary13_dp_algebra_iff hRval hRwar).mpr ⟨Nat, alg, natRankOrderPair_wf id, ?_, ?_⟩
  · rintro rl (rfl | rfl | rfl | rfl) α <;> simp [alg, origAlg, natRankOrderPair, eval_app, eval_var]
  · intro dp hdp α
    rcases hdp_cls dp hdp with rfl | rfl | rfl <;>
      simp [alg, natRankOrderPair, markRoot, eval_app, eval_var]

-- Lexicographic order pair on `Nat × Nat` representing ordinals `< ω^2` (`(k, n) ↦ ω·k + n`).
private def omega2OrderPair : OrderPair (Nat × Nat) where
  ge := fun x y => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 ≤ x.2)
  gt := fun x y => y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 < x.2)
  ge_refl := fun _ => Or.inr ⟨rfl, Nat.le_refl _⟩
  ge_trans := fun h1 h2 => by rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
  gt_irrefl := fun _ h => by rcases h with h | ⟨_, h⟩ <;> omega
  gt_trans := fun h1 h2 => by rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
  ge_gt_trans := fun h1 h2 => by rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
  gt_ge_trans := fun h1 h2 => by rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩ <;>
    first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩

-- Well-foundedness of `omega2OrderPair` via nested `Nat` induction (zero Mathlib).
private theorem omega2OrderPair_wf : omega2OrderPair.WellFounded := by
  have hacc : ∀ a b : Nat, Acc (fun y x => omega2OrderPair.gt x y) (a, b) := by
    intro a
    refine WellFounded.induction
      (C := fun a => ∀ b, Acc (fun y x => omega2OrderPair.gt x y) (a, b)) Nat.lt_wfRel.wf a ?_
    intro a iha b
    refine WellFounded.induction
      (C := fun b => Acc (fun y x => omega2OrderPair.gt x y) (a, b)) Nat.lt_wfRel.wf b ?_
    intro b ihb
    refine Acc.intro (a, b) (fun y hy => ?_)
    rcases hy with hlt | ⟨heq, hlt⟩
    · exact iha y.1 hlt y.2
    · cases y; dsimp at heq hlt; subst heq; exact ihb _ hlt
  exact ⟨fun ⟨a, b⟩ => hacc a b⟩

/-- **Examples 24, 25, 27 & 29 (Saito–Hirokawa 2024, §5):** Peano division `divR` is relatively
terminating with respect to `randS = { rand(x) → x, rand(x) → rand(s(x)) }` via Theorem 23 using
the ordinal `< ω^2` algebra `(k, n) ↦ ω·k + n` (`rand_A(ω·k + n) = ω·(k + 1) + 0`, since
`a + 1 + ω = a + ω` in ordinal arithmetic). -/
theorem example24_div_rand_relTerminating : RelTerminatingWF divAr divR randS := by
  rcases divR_meta with ⟨hRval, hRwar, hdef_iff, hdp_cls⟩
  let stepDiv : DivSym → Nat × Nat → Nat × Nat := fun s p => match s with
    | .zero => (0, 0) | .succ => (p.1, p.2 + 1) | .rand => (p.1 + 1, 0) | .minus => p | .div => p
  let alg : OrderedAlgebra (MarkedSym DivSym) (Nat × Nat) := {
    default := (0, 0)
    interp := fun ms as => match ms with
      | .orig s | .mark s => stepDiv s (as.headD (0, 0))
    ord := omega2OrderPair
    weakMono := fun ms xs ys hrel => by
      have ha : omega2OrderPair.ge (xs.headD (0, 0)) (ys.headD (0, 0)) := by
        cases hrel with | nil => exact Or.inr ⟨rfl, Nat.le_refl _⟩ | cons h _ => exact h
      have hdiv : ∀ (s : DivSym) {p q : Nat × Nat}, omega2OrderPair.ge p q →
          omega2OrderPair.ge (stepDiv s p) (stepDiv s q) := by
        intro s p q hpq
        cases s with
        | zero => exact Or.inr ⟨rfl, Nat.le_refl _⟩
        | succ => exact hpq.elim Or.inl (fun ⟨e, le⟩ => Or.inr ⟨e, Nat.succ_le_succ le⟩)
        | minus => exact hpq
        | div => exact hpq
        | rand => exact hpq.elim (fun h => Or.inl (Nat.succ_lt_succ h))
                    (fun ⟨e, _⟩ => Or.inr ⟨congrArg Nat.succ e, Nat.le_refl 0⟩)
      cases ms with | orig s => exact hdiv s ha | mark s => exact hdiv s ha
  }
  have hSval : randS.IsValid := by
    rintro rl (rfl | rfl) <;> exact ⟨by simp [Term.isVar], fun x hx => by simpa [Term.hasVar] using hx⟩
  have hSwar : randS.WellArity divAr := by
    rintro rl (rfl | rfl)
    · exact ⟨wellArity_app1 rfl (.var 0), .var 0⟩
    · exact ⟨wellArity_app1 rfl (.var 0), wellArity_app1 rfl (wellArity_app1 rfl (.var 0))⟩
  have hdom : Dominates divR randS := by
    rintro rl (rfl | rfl) f hf
    · cases hf
    · cases hf with | root => simp [hdef_iff] | arg hm hs =>
        cases hm with | tail _ h => cases h | head =>
          cases hs with | root => simp [hdef_iff] | arg hm2 hs2 =>
            cases hm2 with | head => cases hs2 | tail _ h => cases h
  have hnd : NonDuplicating randS := by
    rintro rl (rfl | rfl) x <;> simp [Term.varList_app, Term.varList_var]
  refine (theorem23_iborra_relative_dp hRval hRwar hSval hSwar hdom hnd).mpr
    ⟨Nat × Nat, alg, omega2OrderPair_wf, ?_, ?_, ?_⟩
  · rintro rl (rfl | rfl | rfl | rfl) α <;>
      simp [alg, origAlg, stepDiv, omega2OrderPair, eval_app, eval_var]
  · rintro rl (rfl | rfl) α <;>
      simp [alg, origAlg, stepDiv, omega2OrderPair, eval_app, eval_var]
  · intro dp hdp α
    rcases hdp_cls dp hdp with rfl | rfl | rfl <;>
      simp [alg, stepDiv, omega2OrderPair, markRoot, eval_app, eval_var]

/-- Signature for Example 28 (`a(0)`, `b(0)`, `f(2)`). -/
inductive Ex28Sym : Type where | a | b | f deriving DecidableEq

/-- **Example 28 (Saito–Hirokawa 2024, §5):** With `G = {a, f}`, flattening sends
`f(f(a, x), a) ↦ x`, `f(f(a, x), b) ↦ c_2(x, b)`, and `f(f(b, x), b) ↦ c_3(b, x, b)`. -/
theorem example28_flattening_eval :
    let G : Ex28Sym → Prop := fun s => s = .a ∨ s = .f
    let t1 : Term (FlatSym Ex28Sym) Nat :=
      .app (.orig .f) [.app (.orig .f) [.app (.orig .a) [], .var 0], .app (.orig .a) []]
    let t2 : Term (FlatSym Ex28Sym) Nat :=
      .app (.orig .f) [.app (.orig .f) [.app (.orig .a) [], .var 0], .app (.orig .b) []]
    let t3 : Term (FlatSym Ex28Sym) Nat :=
      .app (.orig .f) [.app (.orig .f) [.app (.orig .b) [], .var 0], .app (.orig .b) []]
    flattenNorm G t1 = .var 0 ∧
    flattenNorm G t2 = .app (.comp 2) [.var 0, .app (.orig .b) []] ∧
    flattenNorm G t3 = .app (.comp 3) [.app (.orig .b) [], .var 0, .app (.orig .b) []] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [flattenNorm_orig_of_G, flattenNorm_orig_of_not_G, mkFlat, unwrapComp]

/-- Signature for Examples 44 and 49 (`s`, `+`, `×`, `sq`). -/
inductive Ex44Sym : Type where | succ | add | mul | sq deriving DecidableEq

/-- Arity for `Ex44Sym`. -/
def ex44Ar : Ex44Sym → Nat | .succ => 1 | .add => 2 | .mul => 2 | .sq => 1

/-- Duplicating rules `R = {6, 7, 9, 10}` of Example 44. -/
def ex44R : TRS Ex44Sym Nat := fun rl =>
  rl = ⟨.app .mul [.var 0, .app .succ [.var 1]], .app .add [.var 0, .app .mul [.var 0, .var 1]]⟩ ∨
  rl = ⟨.app .mul [.app .succ [.var 0], .var 1], .app .add [.app .mul [.var 0, .var 1], .var 1]⟩ ∨
  rl = ⟨.app .sq [.var 0], .app .mul [.var 0, .var 0]⟩ ∨
  rl = ⟨.app .sq [.app .succ [.var 0]],
        .app .add [.app .mul [.var 0, .var 0], .app .succ [.app .add [.var 0, .var 0]]]⟩

/-- Non-duplicating rules `S = {1, 2, 3, 4, 5, 8}` of Example 44 (including `x × y → y × x`). -/
def ex44S : TRS Ex44Sym Nat := fun rl =>
  rl = ⟨.app .add [.var 0, .app .succ [.var 1]], .app .add [.app .succ [.var 0], .var 1]⟩ ∨
  rl = ⟨.app .add [.app .succ [.var 0], .var 1], .app .add [.var 0, .app .succ [.var 1]]⟩ ∨
  rl = ⟨.app .add [.var 0, .var 1], .app .add [.var 1, .var 0]⟩ ∨
  rl = ⟨.app .add [.app .add [.var 0, .var 1], .var 2], .app .add [.var 0, .app .add [.var 1, .var 2]]⟩ ∨
  rl = ⟨.app .add [.var 0, .app .add [.var 1, .var 2]], .app .add [.app .add [.var 0, .var 1], .var 2]⟩ ∨
  rl = ⟨.app .mul [.var 0, .var 1], .app .mul [.var 1, .var 0]⟩

/-- Linear polynomial algebra over `Nat` for Example 49:
`s(x) = x + 1`, `x + y = 0`, `x × y = x ×♯ y = x + y`, `sq(x) = sq♯(x) = 2x + 1`. -/
def ex49Alg : OrderedAlgebra (MarkedSym Ex44Sym) Nat where
  default := 0
  interp := fun ms as => match ms with
    | .orig .succ | .mark .succ => as.headD 0 + 1
    | .orig .add | .mark .add => 0
    | .orig .mul | .mark .mul => as.headD 0 + (as.tail.headD 0)
    | .orig .sq | .mark .sq => 2 * as.headD 0 + 1
  ord := natRankOrderPair id
  weakMono := fun ms _ _ hrel => by
    have h12 : ∀ {xs ys : List Nat}, ListRel (fun a b => b ≤ a) xs ys →
        ys.headD 0 ≤ xs.headD 0 ∧ ys.tail.headD 0 ≤ xs.tail.headD 0 := by
      intro xs ys hr; cases hr with
      | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons h1 hr2 =>
        refine ⟨h1, ?_⟩; cases hr2 with | nil => exact Nat.le_refl _ | cons h2 _ => exact h2
    have ⟨ha, hb⟩ := h12 hrel
    cases ms with
    | orig s => cases s <;> dsimp [natRankOrderPair, id] <;> omega
    | mark s => cases s <;> dsimp [natRankOrderPair, id] <;> omega

-- Any root-rigid application to variables is a `FlatStep` normal form.
private theorem isNormalForm_flatStep_orig_vars {F V : Type} {ar : F → Nat} {G : F → Prop}
    {f : F} (hng : ¬ G f) (xs : List V) :
    IsNormalForm (FlatStep ar G) (.app (.orig f) (xs.map Term.var)) := by
  intro _ hstep
  generalize hsrc : Term.app (FlatSym.orig f) (xs.map Term.var) = src at hstep
  cases hstep with
  | r1 hgf _ => cases hsrc; exact hng hgf
  | r2 | r3 => cases hsrc
  | @arg _ l r a b hsub =>
    injection hsrc with _ heq
    have hm : a ∈ xs.map Term.var := by rw [heq]; simp
    rw [List.mem_map] at hm; rcases hm with ⟨_, _, rfl⟩; cases hsub

/-- **Examples 44 & 49 (Saito–Hirokawa 2024, §7):** `ex44R` does NOT dominate `ex44S` (rule 8
`x × y → y × x` has `× ∈ D_R`), yet `ex44R` almost dominates `ex44S`, and `ex44R / ex44S` is
relatively terminating via Theorem 46 with the linear `Nat` algebra `ex49Alg`. -/
theorem example44_49_not_dominated_but_relTerminating :
    (¬ Dominates ex44R ex44S) ∧ AlmostDominates ex44Ar ex44R ex44S ∧
      RelTerminatingWF ex44Ar ex44R ex44S := by
  have hdef_iff : ∀ f, definedSyms ex44R f ↔ f = .mul ∨ f = .sq := by
    intro f; constructor
    · rintro ⟨rl, (rfl | rfl | rfl | rfl), hr⟩ <;> simp [Term.root?] at hr <;> subst hr <;> simp
    · rintro (rfl | rfl)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  have hnotdom : ¬ Dominates ex44R ex44S := fun hd =>
    hd _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) .mul (.root _) ((hdef_iff .mul).mpr (Or.inl rfl))
  have hAD : AlmostDominates ex44Ar ex44R ex44S := by
    have hc_v : ∀ (x : Nat) f, (Term.var (F := Ex44Sym) x).HasFun f → ctorSyms ex44R f :=
      fun _ _ h => by cases h
    have hc_s : ∀ {u : Term Ex44Sym Nat}, (∀ f, u.HasFun f → ctorSyms ex44R f) →
        ∀ f, (Term.app .succ [u]).HasFun f → ctorSyms ex44R f := fun hu f hf => by
      cases hf with | root => simp [ctorSyms, hdef_iff] | arg hm hs =>
        cases hm with | head => exact hu f hs | tail _ h => cases h
    have hc_a : ∀ {u v : Term Ex44Sym Nat}, (∀ f, u.HasFun f → ctorSyms ex44R f) →
        (∀ f, v.HasFun f → ctorSyms ex44R f) →
        ∀ f, (Term.app .add [u, v]).HasFun f → ctorSyms ex44R f := fun hu hv f hf => by
      cases hf with | root => simp [ctorSyms, hdef_iff] | arg hm hs =>
        cases hm with | head => exact hu f hs | tail _ h =>
          cases h with | head => exact hv f hs | tail _ hc => cases hc
    rintro rl (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (hc_a (hc_s (hc_v 0)) (hc_v 1))
    · exact Or.inl (hc_a (hc_v 0) (hc_s (hc_v 1)))
    · exact Or.inl (hc_a (hc_v 1) (hc_v 0))
    · exact Or.inl (hc_a (hc_v 0) (hc_a (hc_v 1) (hc_v 2)))
    · exact Or.inl (hc_a (hc_a (hc_v 0) (hc_v 1)) (hc_v 2))
    · exact Or.inr ⟨.mul, [0, 1], [1, 0], (hdef_iff .mul).mpr (Or.inl rfl), rfl,
        by simp [liftFlat_app, liftFlat_var]; exact RedStar.refl _,
        isNormalForm_flatStep_orig_vars (fun hc => hc ((hdef_iff .mul).mpr (Or.inl rfl))) [1, 0]⟩
  have hs0 := wellArity_app1 (ar := ex44Ar) (f := .succ) rfl (.var 0)
  have hs1 := wellArity_app1 (ar := ex44Ar) (f := .succ) rfl (.var 1)
  refine ⟨hnotdom, hAD, theorem46_almost_dominant_relative_dp ?_ ?_ ?_ ?_ ?_ hAD
    ex49Alg (natRankOrderPair_wf id) ?_ ?_ ?_ ?_⟩
  · rintro rl (rfl | rfl | rfl | rfl) <;> refine ⟨by simp [Term.isVar], fun x hx => ?_⟩ <;>
      (simp only [Term.hasVar, Term.varList_app, Term.varList_var, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢;
       first | (rcases hx with rfl | rfl <;> simp) | (rcases hx with rfl | rfl | rfl <;> simp) |
         (rcases hx with rfl | rfl | rfl | rfl <;> simp))
  · rintro rl (rfl | rfl | rfl | rfl)
    · exact ⟨wellArity_app2 rfl (.var 0) hs1, wellArity_app2 rfl (.var 0) (wellArity_app2 rfl (.var 0) (.var 1))⟩
    · exact ⟨wellArity_app2 rfl hs0 (.var 1), wellArity_app2 rfl (wellArity_app2 rfl (.var 0) (.var 1)) (.var 1)⟩
    · exact ⟨wellArity_app1 rfl (.var 0), wellArity_app2 rfl (.var 0) (.var 0)⟩
    · exact ⟨wellArity_app1 rfl hs0, wellArity_app2 rfl (wellArity_app2 rfl (.var 0) (.var 0))
        (wellArity_app1 rfl (wellArity_app2 rfl (.var 0) (.var 0)))⟩
  · rintro rl (rfl | rfl | rfl | rfl | rfl | rfl) <;> refine ⟨by simp [Term.isVar], fun x hx => ?_⟩ <;>
      (simp only [Term.hasVar, Term.varList_app, Term.varList_var, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢;
       first | (rcases hx with rfl | rfl <;> simp) | (rcases hx with rfl | rfl | rfl <;> simp))
  · rintro rl (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨wellArity_app2 rfl (.var 0) hs1, wellArity_app2 rfl hs0 (.var 1)⟩
    · exact ⟨wellArity_app2 rfl hs0 (.var 1), wellArity_app2 rfl (.var 0) hs1⟩
    · exact ⟨wellArity_app2 rfl (.var 0) (.var 1), wellArity_app2 rfl (.var 1) (.var 0)⟩
    · exact ⟨wellArity_app2 rfl (wellArity_app2 rfl (.var 0) (.var 1)) (.var 2),
        wellArity_app2 rfl (.var 0) (wellArity_app2 rfl (.var 1) (.var 2))⟩
    · exact ⟨wellArity_app2 rfl (.var 0) (wellArity_app2 rfl (.var 1) (.var 2)),
        wellArity_app2 rfl (wellArity_app2 rfl (.var 0) (.var 1)) (.var 2)⟩
    · exact ⟨wellArity_app2 rfl (.var 0) (.var 1), wellArity_app2 rfl (.var 1) (.var 0)⟩
  · rintro rl (rfl | rfl | rfl | rfl | rfl | rfl) x <;>
      (simp only [Term.varList_app, Term.varList_var, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.count_cons, List.count_nil]; omega)
  · rintro rl (rfl | rfl | rfl | rfl) α <;>
      (simp [ex49Alg, origAlg, natRankOrderPair, eval_app, eval_var]; try omega)
  · rintro rl (rfl | rfl | rfl | rfl | rfl | rfl) α <;>
      (simp [ex49Alg, origAlg, natRankOrderPair, eval_app, eval_var]; try omega)
  · rintro dp ⟨rl, _, g, _, ts, hrl, _, hsub, _, hg_def, _, rfl⟩ α
    have hgm := (hdef_iff g).mp hg_def
    have hm := mem_subterms_of_subterm hsub
    rcases hrl with rfl | rfl | rfl | rfl <;>
      simp only [subterms_app, subterms_var, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      first
      | (rcases hm with h | h | h | h | h <;>
          first | (cases h; done) | (cases h; rcases hgm with h | h <;> cases h; done) |
            (rw [h]; simp [ex49Alg, natRankOrderPair, markRoot, eval_app, eval_var]; try omega))
      | (rcases hm with h | h | h <;>
          first | (cases h; done) | (rw [h]; simp [ex49Alg, natRankOrderPair, markRoot, eval_app, eval_var]; omega))
      | (rcases hm with h | h | h | h | h | h | h | h <;>
          first | (cases h; done) | (cases h; rcases hgm with h | h <;> cases h; done) |
            (rw [h]; simp [ex49Alg, natRankOrderPair, markRoot, eval_app, eval_var]; omega))
  · rintro dp ⟨rl, _, g, _, ts, hrl, hl, hsub, hf_def, _, _, rfl⟩ α
    have hm := mem_subterms_of_subterm hsub
    rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (cases hl; rcases (hdef_iff _).mp hf_def with h | h <;> cases h; done) |
        (simp only [subterms_app, subterms_var, List.flatMap_cons, List.flatMap_nil,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm;
         rcases hm with h | h | h <;>
          first | (cases h; done) | (rw [h]; simp [ex49Alg, natRankOrderPair, markRoot, eval_app, eval_var]; omega))

/-- Signature for TPDB benchmark `Relative_05/rt2-1` (§8): `T(2)` and `I(1)`. -/
inductive Rt2Sym : Type where | T | I deriving DecidableEq

/-- Arity for `Rt2Sym`. -/
def rt2Ar : Rt2Sym → Nat | .T => 2 | .I => 1

/-- Strict TRS `R = { T(I(x), y) → T(x, y) }` of `Relative_05/rt2-1` (§8). -/
def rt2R : TRS Rt2Sym Nat := fun rl =>
  rl = ⟨.app .T [.app .I [.var 0], .var 1], .app .T [.var 0, .var 1]⟩

/-- Weak TRS `S = { T(x, y) → T(x, I(y)) }` of `Relative_05/rt2-1` (§8). -/
def rt2S : TRS Rt2Sym Nat := fun rl =>
  rl = ⟨.app .T [.var 0, .var 1], .app .T [.var 0, .app .I [.var 1]]⟩

/-- **TPDB `Relative_05/rt2-1` (Saito–Hirokawa 2024, §8):** Not dominated, almost-dominated, and
proved relatively terminating via Theorem 46 with `T_A(x, y) = T♯_A(x, y) = x`, `I_A(x) = x + 1`. -/
theorem relative05_rt2_1_relTerminating :
    (¬ Dominates rt2R rt2S) ∧ AlmostDominates rt2Ar rt2R rt2S ∧
      RelTerminatingWF rt2Ar rt2R rt2S := by
  have hdef_iff : ∀ f, definedSyms rt2R f ↔ f = .T := by
    intro f; constructor
    · rintro ⟨_, rfl, hr⟩; simp [Term.root?] at hr; exact hr.symm
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  let alg : OrderedAlgebra (MarkedSym Rt2Sym) Nat := {
    default := 0
    interp := fun ms as => match ms with
      | .orig .T | .mark .T => as.headD 0
      | .orig .I | .mark .I => as.headD 0 + 1
    ord := natRankOrderPair id
    weakMono := fun ms _ _ hrel => by
      cases ms with
      | orig s | mark s => cases s <;> (cases hrel with | nil => exact Nat.le_refl _ | cons h _ =>
          dsimp [natRankOrderPair, id] at h ⊢; omega)
  }
  have hnotdom : ¬ Dominates rt2R rt2S := fun hd => hd _ rfl .T (.root _) ((hdef_iff .T).mpr rfl)
  have hAD : AlmostDominates rt2Ar rt2R rt2S := by
    rintro _ rfl
    refine Or.inr ⟨.T, [0, 1], [0, 1], (hdef_iff .T).mpr rfl, rfl, ?_⟩
    have hstep1 : FlatStep rt2Ar (ctorSyms rt2R)
        (.app (.orig .T) [.var 0, .app (.orig .I) [.var 1]])
        (.app (.orig .T) [.var 0, .app (.comp 1) [.var 1]]) :=
      .arg (l := [.var 0]) (r := []) (.r1 (by simp [ctorSyms, hdef_iff]) rfl)
    have hstep2 : FlatStep rt2Ar (ctorSyms rt2R)
        (.app (.orig .T) [.var 0, .app (.comp 1) [.var 1]])
        (.app (.orig .T) [.var 0, .var 1]) := .arg (l := [.var 0]) (r := []) .r2
    exact ⟨by simp [liftFlat_app, liftFlat_var]; exact RedStar.head hstep1 (RedStar.single hstep2),
      isNormalForm_flatStep_orig_vars (fun hc => hc ((hdef_iff .T).mpr rfl)) [0, 1]⟩
  refine ⟨hnotdom, hAD, theorem46_almost_dominant_relative_dp
    (by rintro _ rfl; exact ⟨by simp [Term.isVar], fun x hx => by simpa [Term.hasVar] using hx⟩)
    (by rintro _ rfl; exact ⟨wellArity_app2 rfl (wellArity_app1 rfl (.var 0)) (.var 1),
          wellArity_app2 rfl (.var 0) (.var 1)⟩)
    (by rintro _ rfl; exact ⟨by simp [Term.isVar], fun x hx => by simpa [Term.hasVar] using hx⟩)
    (by rintro _ rfl; exact ⟨wellArity_app2 rfl (.var 0) (.var 1),
          wellArity_app2 rfl (.var 0) (wellArity_app1 rfl (.var 1))⟩)
    (by rintro _ rfl x; simp [Term.varList_app, Term.varList_var]) hAD
    alg (natRankOrderPair_wf id) ?_ ?_ ?_ ?_⟩
  · rintro _ rfl α; simp [alg, origAlg, natRankOrderPair, eval_app, eval_var]
  · rintro _ rfl α; simp [alg, origAlg, natRankOrderPair, eval_app, eval_var]
  · rintro dp ⟨_, _, g, _, ts, rfl, _, hsub, _, _, _, rfl⟩ α
    have hm := mem_subterms_of_subterm hsub
    simp only [subterms_app, subterms_var, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;>
      first | (cases h; done) | (rw [h]; simp [alg, natRankOrderPair, markRoot, eval_app, eval_var])
  · rintro dp ⟨_, _, g, _, ts, rfl, _, hsub, _, hg_def, _, rfl⟩ α
    have hgt := (hdef_iff g).mp hg_def
    have hm := mem_subterms_of_subterm hsub
    simp only [subterms_app, subterms_var, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h <;>
      first | (cases h; done) | (cases h; cases hgt; done) |
        (rw [h]; simp [alg, natRankOrderPair, markRoot, eval_app, eval_var])

/-! ## Section 3: Repair and Necessity Witnesses -/

-- Decidable membership in `definedSyms ex6R`.
@[implicit_reducible] private def ex6DecDef : DecidablePred (definedSyms ex6R) := fun s =>
  match s with | .f => isTrue ⟨_, rfl, rfl⟩ | .g => isFalse (by rintro ⟨_, rfl, hr⟩; cases hr)

/-- **Decreasing-Rule Repair Witness (`Theorem 21(4)` & `Theorem 31(6)`):**
Literal `decRulesLiteral` includes constructor self-rules `g(x) → g(x)` violating the `f ∈ F \ G`
guard of `precGe`, whereas repaired `decRulesRel` (excluding trivially labeled constructors)
satisfies `TRSOrients (decRulesRel ...) (precGe P G)`. -/
theorem decRulesLiteral_fails_precGe_but_decRulesRel_holds :
    let alg : OrderedAlgebra (MarkedSym Ex6Sym) Nat := {
      default := 0, interp := fun _ _ => 0, ord := natRankOrderPair id
      weakMono := fun _ _ _ _ => Nat.le_refl _
    }
    letI : DecidablePred (definedSyms ex6R) := ex6DecDef
    let L := aInducedLabeling (definedSyms ex6R) alg
    let P := aInducedPrec (definedSyms ex6R) alg
    let G := fun ls : LabSym L => ctorSyms ex6R ls.sym
    (¬ TRSOrients (decRulesLiteral ex6Ar L alg.ord.ge) (precGe P G)) ∧
    TRSOrients (decRulesRel ex6Ar L alg.ord.ge) (precGe P G) := by
  intro alg L P G
  letI : DecidablePred (definedSyms ex6R) := ex6DecDef
  have hg_ctor : ctorSyms ex6R .g := by rintro ⟨_, rfl, hr⟩; cases hr
  refine ⟨?_, (theorem21_dp_simulation (ar := ex6Ar) (R := ex6R) alg (natRankOrderPair_wf id)
    (by rintro _ rfl; exact ⟨by simp [Term.isVar], fun x hx => by simpa [Term.hasVar] using hx⟩)).2.2.2⟩
  intro hlit
  have hmem : decRulesLiteral ex6Ar L alg.ord.ge
      ⟨.app ⟨.g, 0, rfl⟩ (varTermList 1), .app ⟨.g, 0, rfl⟩ (varTermList 1)⟩ :=
    ⟨.g, 0, 0, rfl, rfl, Nat.le_refl 0, rfl⟩
  rcases hlit _ hmem with ⟨f, _, _, hnf, _, hl, _⟩
  cases hl; exact hnf hg_ctor

/-- **Lemma 33 Repair Witness (`g ∈ G` with `g ≻ f`):**
When `g ∈ G`, `f ∉ G`, and `g ≻ f` (so `¬ P.gt f g`), `f(g(x)) ≻_G g(x)` still holds via the
subterm clause, and `lemma33_precGt_flatten` proves `f(g(x))↓ ≻_mpo g(x)↓` cleanly by routing
through `c_n ∈ F_c` rather than invoking `f ≻ g`. -/
theorem lemma33_g_gt_f_repair_witness :
    let P : OrderPair Ex6Sym := natRankOrderPair (fun s => match s with | .g => 1 | .f => 0)
    let G : Ex6Sym → Prop := fun s => s = .g
    let s : Term (FlatSym Ex6Sym) Nat := .app (.orig .f) [.app (.orig .g) [.var 0]]
    let t : Term (FlatSym Ex6Sym) Nat := .app (.orig .g) [.var 0]
    (¬ P.gt .f .g) ∧ precGt (extPrec P) (FlatG G) s t ∧
    mpoGt (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
  intro P G s t
  have hpg : precGt (extPrec P) (FlatG G) s t :=
    .subterm (by simp [FlatG, G]) (strictSubterm_app_iff.mpr ⟨t, by simp [t], Subterm.refl t⟩)
  exact ⟨by dsimp [P, natRankOrderPair]; omega, hpg, lemma33_precGt_flatten P G hpg⟩

/-- **Lemma 35 Singleton-Collapse Witness (`n = 2, m = 2, k = 0`):**
For `C = c_2(□, h)`, `s = c_2(h, h)`, `t = c_0` (`h ∉ G`), `C[t]↓ = h ≠ c_1(h)`, yet
`lemma35_42_ctx_step_flatten_mpo` proves `C[s]↓ ≻_mpo C[t]↓` via `Mpo.subterm`. -/
theorem lemma35_singleton_collapse_witness :
    let P : OrderPair Ex28Sym := natRankOrderPair (fun _ => 0)
    let G : Ex28Sym → Prop := fun s => s = .a
    let h : Term (FlatSym Ex28Sym) Nat := .app (.orig .b) []
    let s : Term (FlatSym Ex28Sym) Nat := .app (.comp 2) [h, h]
    let t : Term (FlatSym Ex28Sym) Nat := .app (.comp 0) []
    let C : Ctx (FlatSym Ex28Sym) Nat := .app (.comp 2) [] .hole [h]
    flattenNorm G (C.fill t) = h ∧
    flattenNorm G (C.fill t) ≠ .app (.comp 1) [h] ∧
    mpoGt (extPrec P) (flattenNorm G (C.fill s)) (flattenNorm G (C.fill t)) := by
  intro P G h s t C
  have hst : mpoGt (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
    have h1 : flattenNorm G s = .app (.comp 2) [h, h] := by
      simp [s, h, flattenNorm_comp, flattenNorm_orig_of_not_G, mkFlat, unwrapComp, G]
    have h2 : flattenNorm G t = .app (.comp 0) [] := by simp [t, flattenNorm_comp, mkFlat]
    rw [h1, h2]
    exact Mpo.of_mulRel trivial ⟨[], [h, h], [], .refl _, .refl _,
      (fun _ hm => by cases hm), (fun _ hm => by cases hm), (fun _ hc => by cases hc)⟩
  have hct : flattenNorm G (C.fill t) = h := by
    simp [C, t, h, Ctx.fill, flattenNorm_comp, flattenNorm_orig_of_not_G, mkFlat, unwrapComp, G]
  exact ⟨hct, (by rw [hct]; intro hc; cases hc),
    lemma35_42_ctx_step_flatten_mpo P G (.comp 2) [] [h] hst⟩

/-- **Lemma 41 Variable-`s` Base Case Witness (`s = x, t = a ∈ G, σ(x) = b ∉ G`):**
`t↓ = c_0` is handled upfront via ground minimality, yielding `sσ↓ ≿_mpo tσ↓`. -/
theorem lemma41_var_ground_const_witness :
    let P : OrderPair Ex28Sym := natRankOrderPair (fun _ => 0)
    let G : Ex28Sym → Prop := fun s => s = .a
    let σ : Subst (FlatSym Ex28Sym) Nat := fun _ => .app (.orig .b) []
    flattenNorm G ((Term.app (.orig Ex28Sym.a) []).subst σ) = .app (.comp 0) [] ∧
    mpoGe (extPrec P) (flattenNorm G ((Term.var 0).subst σ))
      (flattenNorm G ((Term.app (.orig Ex28Sym.a) []).subst σ)) := by
  intro P G σ
  refine ⟨by simp [Term.subst_app, flattenNorm_orig_of_G, G]; rfl,
    lemma41_nondup_G_ground_flatten P G σ (fun x => by simp) ?_
      (by simp [Term.Ground, Term.subst_var, σ])⟩
  intro fs hfun; cases hfun with | root => exact rfl | arg hm _ => cases hm

/-- **Necessity of Groundness in Lemma 39 (`s = f(x, a) ▷ a = t`, `f, a ∈ G`):**
`s↓ = x`, `t↓ = c_0`, and `¬ mpoGe (extPrec P) x c_0`. -/
theorem lemma39_nonground_counterexample :
    let P : OrderPair Ex28Sym := natRankOrderPair (fun _ => 0)
    let G : Ex28Sym → Prop := fun s => s = .a ∨ s = .f
    let s : Term (FlatSym Ex28Sym) Nat := .app (.orig .f) [.var 0, .app (.orig .a) []]
    let t : Term (FlatSym Ex28Sym) Nat := .app (.orig .a) []
    Subterm s t ∧ flattenNorm G s = .var 0 ∧ flattenNorm G t = .app (.comp 0) [] ∧
    ¬ mpoGe (extPrec P) (flattenNorm G s) (flattenNorm G t) := by
  intro P G s t
  have h1 : flattenNorm G s = .var 0 := by simp [s, flattenNorm_orig_of_G, mkFlat, unwrapComp, G]
  have h2 : flattenNorm G t = .app (.comp 0) [] := by simp [t, flattenNorm_orig_of_G, G]; rfl
  exact ⟨⟨.app (.orig .f) [.var 0] .hole [], rfl⟩, h1, h2, by rw [h1, h2]; intro h; cases h⟩

/-- **Necessity of Non-Duplication in Lemma 41 / Theorem 43 (`s = f(x, a), t = f(x, x)`):**
For duplicating `(s, t)` with `f, a ∈ G` and `σ(x) = b ∉ G`, `sσ↓ = b` and `tσ↓ = c_2(b, b)`,
so `¬ mpoGe (extPrec P) (sσ↓) (tσ↓)`. -/
theorem lemma41_duplicating_counterexample :
    let P : OrderPair Ex28Sym := natRankOrderPair (fun _ => 0)
    let G : Ex28Sym → Prop := fun s => s = .a ∨ s = .f
    let s : Term (FlatSym Ex28Sym) Nat := .app (.orig .f) [.var 0, .app (.orig .a) []]
    let t : Term (FlatSym Ex28Sym) Nat := .app (.orig .f) [.var 0, .var 0]
    let σ : Subst (FlatSym Ex28Sym) Nat := fun _ => .app (.orig .b) []
    (¬ NonDuplicatingPair s t) ∧ OnlyG G t ∧ (s.subst σ).Ground ∧
    ¬ mpoGe (extPrec P) (flattenNorm G (s.subst σ)) (flattenNorm G (t.subst σ)) := by
  intro P G s t σ
  have h1 : flattenNorm G (s.subst σ) = .app (.orig .b) [] := by
    simp [s, σ, Term.subst_app, Term.subst_var, flattenNorm_orig_of_G, flattenNorm_orig_of_not_G,
      mkFlat, unwrapComp, G]
  have h2 : flattenNorm G (t.subst σ) = .app (.comp 2) [.app (.orig .b) [], .app (.orig .b) []] := by
    simp [t, σ, Term.subst_app, Term.subst_var, flattenNorm_orig_of_G, flattenNorm_orig_of_not_G,
      mkFlat, unwrapComp, G]
  refine ⟨fun hnd => by have := hnd 0; simp [s, t] at this, ?_,
    by simp [Term.Ground, Term.subst_app, Term.subst_var, s, σ], ?_⟩
  · intro fs hf; dsimp only [t] at hf; cases hf with
    | root => exact Or.inr rfl
    | arg hm hs =>
      cases hm with | head => cases hs | tail _ h => cases h with | head => cases hs | tail _ hc => cases hc
  · rw [h1, h2]; intro hge
    have hgt : mpoGt (V := Nat) (extPrec P)
        (Term.app (FlatSym.comp 2) [Term.app (FlatSym.orig Ex28Sym.b) [], Term.app (FlatSym.orig Ex28Sym.b) []])
        (Term.app (FlatSym.orig Ex28Sym.b) []) := .subterm (by simp) (mpo_refl _ _)
    exact mpoGt_irrefl (extPrec P) (extPrec_wf P (natRankOrderPair_wf _)) _
      (by simpa using mpo_trans_bool (extPrec P) hge hgt)

/-- **Necessity of Almost-Dominance in Theorem 46 (`R = { f(x) → g(x) }, S = { g(x) → f(x) }`):**
Here `S` is non-duplicating, `DP(R) = ∅`, `DP_{D_R}(S) = ∅`, and the trivial constant algebra
weakly orients `R ∪ S`, yet `¬ AlmostDominates ex6Ar R S` and `¬ RelTerminatingWF ex6Ar R S`
(since `f(x) →_R g(x) →_S f(x)` loops). -/
theorem almostDominance_necessary_counterexample :
    let R : TRS Ex6Sym Nat := fun rl => rl = ⟨.app .f [.var 0], .app .g [.var 0]⟩
    let S : TRS Ex6Sym Nat := fun rl => rl = ⟨.app .g [.var 0], .app .f [.var 0]⟩
    NonDuplicating S ∧ (¬ AlmostDominates ex6Ar R S) ∧ (∀ dp, ¬ dpTRS R dp) ∧
    (∀ dp, ¬ dpRules (definedSyms R) S dp) ∧ ¬ RelTerminatingWF ex6Ar R S := by
  intro R S
  have hdef : ∀ s, definedSyms R s ↔ s = .f := by
    intro s; constructor
    · rintro ⟨_, rfl, hr⟩; simp [Term.root?] at hr; exact hr.symm
    · rintro rfl; exact ⟨_, rfl, rfl⟩
  refine ⟨fun rl hrl x => by rw [hrl]; simp, ?_, ?_, ?_, ?_⟩
  · intro hAD
    rcases hAD _ rfl with hc | ⟨f₀, _, _, hf, hl, _⟩
    · exact hc .f (.root _) ((hdef .f).mpr rfl)
    · injection hl with hf_eq _; subst hf_eq; cases (hdef .g).mp hf
  · rintro dp ⟨_, _, g₀, _, _, rfl, _, hsub, _, hg, _, _⟩
    have hm := mem_subterms_of_subterm hsub
    simp only [subterms_app, subterms_var, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> (cases h; try exact absurd ((hdef .g).mp hg) (by decide))
  · rintro dp ⟨_, f₀, _, _, _, rfl, hl, _, hf, _, _, _⟩
    injection hl with hf_eq _; subst hf_eq; cases (hdef .g).mp hf
  · intro hWF
    have hcyc : RelStepWF ex6Ar R S (.app .f [.var 0]) (.app .f [.var 0]) :=
      ⟨.app .f [.var 0], .app .g [.var 0], RedStar.refl _,
       ⟨wellArity_app1 rfl (.var 0), ⟨_, .hole, Term.var, rfl, by simp [Ctx.fill], by simp [Ctx.fill]⟩⟩,
       RedStar.single ⟨wellArity_app1 rfl (.var 0),
        ⟨_, .hole, Term.var, rfl, by simp [Ctx.fill], by simp [Ctx.fill]⟩⟩⟩
    exact WellFounded.induction (C := fun t => ¬ RelStepWF ex6Ar R S t t) hWF (.app .f [.var 0])
      (fun x ih hxx => ih x hxx hxx) hcyc

end PNP.SaitoHirokawa24RelativeDPAndAlmostDominance
