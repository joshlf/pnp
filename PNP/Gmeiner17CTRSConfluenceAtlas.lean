/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gmeiner17ConfluenceViaUnravelingTheorem
import PNP.CR36ChurchRosserAndNormalFormTheorem

/-!
# Gmeiner (2017): CTRS Confluence Atlas, Example 23 Unsoundness, and Sharpness Controls

Zero-Mathlib (`ml = 0`) capstone module completing the formalization of Karl Gmeiner,
*"Confluence of Conditional Term Rewrite Systems via Transformations"*, *WPTE 2016 / EPTCS*
Vol. 235 (2017), pp. 32–45 (`doi:10.4204/EPTCS.235.3`, `arXiv:1701.00638v1`), over
`PNP.Gmeiner17ConfluenceViaUnravelingTheorem`, `PNP.Huet80AbstractRewritingCore`, and
`PNP.CR36ChurchRosserAndNormalFormTheorem`.

1. **Example 23 Unsoundness & End-to-End Witness (`example23_unsound_yet_confluent`):**
   Constructs the 11-step `U_seq(ex23CTRS)` derivation
   `g(f(a), f(b)) →* h(pair(d, k), pair(d, l))` and proves via a closed reachability invariant
   that `h(pair(d, k), pair(d, l))` is unreachable from `g(f(a), f(b))` in `ex23CTRS`, pairing
   this with `ex23_confluent` from `Theorem 22`.
2. **Sharpness, Negative-Control, and Repair Witnesses:**
   - Non-right-stable unsoundness (`nc5_non_right_stable_unsound`).
   - Example 2 unoptimized `U_seq` binding separation & Proposition 16 `tb`-modulo witness
     (`example2_and_prop16_witnesses`).
   - Published single-step Lemma 10 refutation (`lemma10_single_step_refutation`).
   - Published Definition 7 collapsing-rule loophole (`def7_collapsing_loophole_witness`).
   - Non-confluent unraveling sharpness (`nc8_non_confluent_unraveling_sharpness`).
3. **Unified CTRS/ARS Confluence Atlas (`gmeiner17_ctrs_confluence_atlas`):**
   Packages the core theorems of Gmeiner (2017) alongside the live zero-Mathlib `Huet (1980)` and
   `Church–Rosser (1936)` anchors.
-/

namespace PNP.Gmeiner17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Example 23 Unsoundness Proof and Full End-to-End Witness -/

/-- Unpacks a `CStep R u v` step into its rule, position, substitution, and `CStep` conditions. -/
theorem cStep_elim {Sym : Type} {R : CTRS Sym} {u v : Term Sym} (h : CStep R u v) :
    ∃ α ∈ R, ∃ p σ, u.subterm? p = some (α.lhs.subst σ) ∧ v = u.replace p (α.rhs.subst σ) ∧
      ∀ c ∈ α.conds, RedStar (CStep R) (c.1.subst σ) (c.2.subst σ) := by
  rcases h with ⟨d, hd⟩
  cases d with
  | zero => exact False.elim hd
  | succ d' =>
    rcases hd with ⟨α, hα, p, σ, hp, hv, hc⟩
    exact ⟨α, hα, p, σ, hp, hv, fun c hcm => RedStar.mono (fun _ _ s => ⟨d', s⟩) (hc c hcm)⟩

/-- Explicit 11-step unsound `U_seq(ex23CTRS)` derivation
`g(f(a), f(b)) →* h(pair(d, k), pair(d, l))` (Gmeiner 2017, Example 4 / Example 23). -/
theorem ex23_useq_unsound_deriv :
    RedStar (UStep ex23CTRS)
      (embed (ex23B .g (ex23U .f (ex23C .a)) (ex23U .f (ex23C .b))))
      (embed (ex23B .h (ex23B .pair (ex23C .d) (ex23C .k)) (ex23B .pair (ex23C .d) (ex23C .l)))) := by
  have ha_c : UStep ex23CTRS (ex23UC .a) (ex23UC .c) := ⟨[], _, _, Term.var, InUseq.orig (rIdx := 0) rfl rfl, rfl, rfl⟩
  have ha_d : UStep ex23CTRS (ex23UC .a) (ex23UC .d) := ⟨[], _, _, Term.var, InUseq.orig (rIdx := 1) rfl rfl, rfl, rfl⟩
  have hb_c : UStep ex23CTRS (ex23UC .b) (ex23UC .c) := ⟨[], _, _, Term.var, InUseq.orig (rIdx := 2) rfl rfl, rfl, rfl⟩
  have hb_d : UStep ex23CTRS (ex23UC .b) (ex23UC .d) := ⟨[], _, _, Term.var, InUseq.orig (rIdx := 3) rfl rfl, rfl, rfl⟩
  have hsc_tk : UStep ex23CTRS (ex23UU .s (ex23UC .c)) (ex23UU .t (ex23UC .k)) :=
    ⟨[], _, _, Term.var, InUseq.orig (rIdx := 8) rfl rfl, rfl, rfl⟩
  have hsc_tl : UStep ex23CTRS (ex23UU .s (ex23UC .c)) (ex23UU .t (ex23UC .l)) :=
    ⟨[], _, _, Term.var, InUseq.orig (rIdx := 9) rfl rfl, rfl, rfl⟩
  let u_cd := ex23U1 (ex23UU .s (ex23UC .c)) (ex23UC .d)
  refine RedStar.head (uStep_replace_ctx (p := [0]) rfl (ex23_uStep_f_intro (ex23UC .a))) ?_
  refine RedStar.head (uStep_replace_ctx (p := [0, 0, 0]) rfl ha_c) ?_
  refine RedStar.head (uStep_replace_ctx (p := [0, 1]) rfl ha_d) ?_
  refine RedStar.head (uStep_replace_ctx (p := [1]) rfl (ex23_uStep_f_intro (ex23UC .b))) ?_
  refine RedStar.head (uStep_replace_ctx (p := [1, 0, 0]) rfl hb_c) ?_
  refine RedStar.head (uStep_replace_ctx (p := [1, 1]) rfl hb_d) ?_
  refine RedStar.head (ex23_uStep_g_h u_cd) ?_
  refine RedStar.head (uStep_replace_ctx (p := [0, 0]) rfl hsc_tk) ?_
  refine RedStar.head (uStep_replace_ctx (p := [0]) rfl (ex23_uStep_elim (ex23UC .d) (ex23UC .k))) ?_
  refine RedStar.head (uStep_replace_ctx (p := [1, 0]) rfl hsc_tl) ?_
  exact RedStar.single (uStep_replace_ctx (p := [1]) rfl (ex23_uStep_elim (ex23UC .d) (ex23UC .l)))

/-- Inductive classification of root conditional steps in `ex23CTRS`. -/
inductive Ex23CRoot : Term Ex23Sym → Term Ex23Sym → Prop
  | ac : Ex23CRoot (ex23C .a) (ex23C .c)
  | ad : Ex23CRoot (ex23C .a) (ex23C .d)
  | bc : Ex23CRoot (ex23C .b) (ex23C .c)
  | bd : Ex23CRoot (ex23C .b) (ex23C .d)
  | ce : Ex23CRoot (ex23C .c) (ex23C .e)
  | de : Ex23CRoot (ex23C .d) (ex23C .e)
  | ke : Ex23CRoot (ex23C .k) (ex23C .e)
  | le : Ex23CRoot (ex23C .l) (ex23C .e)
  | sck : Ex23CRoot (ex23U .s (ex23C .c)) (ex23U .t (ex23C .k))
  | scl : Ex23CRoot (ex23U .s (ex23C .c)) (ex23U .t (ex23C .l))
  | see : Ex23CRoot (ex23U .s (ex23C .e)) (ex23U .t (ex23C .e))
  | gh (x : Term Ex23Sym) : Ex23CRoot (ex23B .g x x) (ex23B .h x x)
  | fpair (x y : Term Ex23Sym) :
      RedStar (CStep ex23CTRS) (ex23U .s x) (ex23U .t y) → Ex23CRoot (ex23U .f x) (ex23B .pair x y)

/-- Every root `CStep ex23CTRS` rule application satisfies `Ex23CRoot`. -/
theorem ex23_cStep_to_root {α : CRule Ex23Sym} {σ : Nat → Term Ex23Sym} {u : Term Ex23Sym}
    (hα : α ∈ ex23CTRS) (hu : u = α.lhs.subst σ)
    (hcond : ∀ c ∈ α.conds, RedStar (CStep ex23CTRS) (c.1.subst σ) (c.2.subst σ)) :
    Ex23CRoot u (α.rhs.subst σ) := by
  subst hu
  simp only [ex23CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ex23CRoot.ac
  · exact Ex23CRoot.ad
  · exact Ex23CRoot.bc
  · exact Ex23CRoot.bd
  · exact Ex23CRoot.ce
  · exact Ex23CRoot.de
  · exact Ex23CRoot.ke
  · exact Ex23CRoot.le
  · exact Ex23CRoot.sck
  · exact Ex23CRoot.scl
  · exact Ex23CRoot.see
  · exact Ex23CRoot.gh (σ 0)
  · exact Ex23CRoot.fpair (σ 0) (σ 1) (hcond _ (List.mem_cons_self ..))

/-- Reachability set from `c` in `ex23CTRS`. -/
def Ex23FromC (u : Term Ex23Sym) : Prop := u = ex23C .c ∨ u = ex23C .e
/-- Reachability set from `d` in `ex23CTRS`. -/
def Ex23FromD (u : Term Ex23Sym) : Prop := u = ex23C .d ∨ u = ex23C .e
/-- Reachability set from `k` in `ex23CTRS`. -/
def Ex23FromK (u : Term Ex23Sym) : Prop := u = ex23C .k ∨ u = ex23C .e
/-- Reachability set from `l` in `ex23CTRS`. -/
def Ex23FromL (u : Term Ex23Sym) : Prop := u = ex23C .l ∨ u = ex23C .e
/-- Reachability set from `a` in `ex23CTRS`. -/
def Ex23FromA (u : Term Ex23Sym) : Prop := u = ex23C .a ∨ u = ex23C .c ∨ u = ex23C .d ∨ u = ex23C .e
/-- Reachability set from `b` in `ex23CTRS`. -/
def Ex23FromB (u : Term Ex23Sym) : Prop := u = ex23C .b ∨ u = ex23C .c ∨ u = ex23C .d ∨ u = ex23C .e
/-- Reachability set from `f(c)` in `ex23CTRS`. -/
def Ex23FromFC (u : Term Ex23Sym) : Prop :=
  u = ex23U .f (ex23C .c) ∨ u = ex23U .f (ex23C .e) ∨ ∃ x y, u = ex23B .pair x y ∧ Ex23FromC x
/-- Reachability set from `f(d)` in `ex23CTRS`. -/
def Ex23FromFD (u : Term Ex23Sym) : Prop :=
  u = ex23U .f (ex23C .d) ∨ u = ex23U .f (ex23C .e) ∨ ∃ x, u = ex23B .pair x (ex23C .e) ∧ Ex23FromD x
/-- Reachability set from `f(a)` in `ex23CTRS`. -/
def Ex23FromFA (u : Term Ex23Sym) : Prop :=
  u = ex23U .f (ex23C .a) ∨ Ex23FromFC u ∨ Ex23FromFD u ∨
    ∃ x y, u = ex23B .pair x y ∧ Ex23FromA x ∧ (Ex23FromK y ∨ Ex23FromL y)
/-- Reachability set from `f(b)` in `ex23CTRS`. -/
def Ex23FromFB (u : Term Ex23Sym) : Prop :=
  u = ex23U .f (ex23C .b) ∨ Ex23FromFC u ∨ Ex23FromFD u ∨
    ∃ x y, u = ex23B .pair x y ∧ Ex23FromB x ∧ (Ex23FromK y ∨ Ex23FromL y)
/-- Closed reachability invariant for `g(f(a), f(b))` in `CStep ex23CTRS`. -/
def Ex23FromG (u : Term Ex23Sym) : Prop :=
  (∃ u₁ u₂, u = ex23B .g u₁ u₂ ∧ Ex23FromFA u₁ ∧ Ex23FromFB u₂) ∨
  (∃ u₁ u₂, u = ex23B .h u₁ u₂ ∧
    ((Ex23FromFC u₁ ∧ Ex23FromFC u₂) ∨ (Ex23FromFD u₁ ∧ Ex23FromFD u₂) ∨
     (∃ x₁ y₁ x₂ y₂, u₁ = ex23B .pair x₁ y₁ ∧ u₂ = ex23B .pair x₂ y₂ ∧
       ((Ex23FromK y₁ ∧ Ex23FromK y₂) ∨ (Ex23FromL y₁ ∧ Ex23FromL y₂)))))

/-- Closure of constant reachability sets under `CStep ex23CTRS`. -/
theorem ex23_cStep_const_closed :
    (∀ u v, CStep ex23CTRS u v → u = ex23C .e → False) ∧
    (∀ u v, CStep ex23CTRS u v → Ex23FromC u → Ex23FromC v) ∧
    (∀ u v, CStep ex23CTRS u v → Ex23FromD u → Ex23FromD v) ∧
    (∀ u v, CStep ex23CTRS u v → Ex23FromK u → Ex23FromK v) ∧
    (∀ u v, CStep ex23CTRS u v → Ex23FromL u → Ex23FromL v) ∧
    (∀ u v, CStep ex23CTRS u v → Ex23FromA u → Ex23FromA v) ∧
    (∀ u v, CStep ex23CTRS u v → Ex23FromB u → Ex23FromB v) := by
  have hconst : ∀ sym v, CStep ex23CTRS (ex23C sym) v → Ex23CRoot (ex23C sym) v := by
    intro sym v h; rcases cStep_elim h with ⟨α, hα, p, σ, hp, rfl, hcond⟩
    cases p with
    | cons _ _ => simp [Term.subterm?] at hp
    | nil => simp [Term.subterm?] at hp; exact ex23_cStep_to_root hα hp hcond
  refine ⟨fun _ v h he => (by subst he; cases hconst .e v h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ v h hu; rcases hu with rfl | rfl <;> (cases hconst _ v h <;> exact Or.inr rfl)
  · intro _ v h hu; rcases hu with rfl | rfl <;> (cases hconst _ v h <;> exact Or.inr rfl)
  · intro _ v h hu; rcases hu with rfl | rfl <;> (cases hconst _ v h <;> exact Or.inr rfl)
  · intro _ v h hu; rcases hu with rfl | rfl <;> (cases hconst _ v h <;> exact Or.inr rfl)
  · intro _ v h hu; rcases hu with rfl | rfl | rfl | rfl <;> (cases hconst _ v h <;> simp [Ex23FromA])
  · intro _ v h hu; rcases hu with rfl | rfl | rfl | rfl <;> (cases hconst _ v h <;> simp [Ex23FromB])

/-- If `Ex23FromD x` and `s(x) →*_{ex23} t(y)`, then `y = e`. -/
theorem ex23_s_fromD_reaches_t {x y : Term Ex23Sym} (hx : Ex23FromD x)
    (hred : RedStar (CStep ex23CTRS) (ex23U .s x) (ex23U .t y)) : y = ex23C .e := by
  let P : Term Ex23Sym → Prop := fun u => (∃ z, u = ex23U .s z ∧ Ex23FromD z) ∨ u = ex23U .t (ex23C .e)
  have hclosed : ∀ u v, RedStar (CStep ex23CTRS) u v → P u → P v := by
    intro u v h; induction h with
    | refl => exact id
    | @tail _ _ _ hyz ih =>
      intro hu; rcases ih hu with ⟨x₁, rfl, hx₁⟩ | rfl
      · rcases cStep_elim hyz with ⟨α, hα, p, σ, hp, rfl, hcond⟩
        cases p with
        | nil =>
          simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
          generalize hv : α.rhs.subst σ = v at hr ⊢; cases hr with
          | sck | scl => rcases hx₁ with h | h <;> cases h
          | see => exact Or.inr rfl
        | cons i p' =>
          cases i with
          | succ _ => simp [Term.subterm?] at hp
          | zero =>
            simp only [Term.subterm?, List.getElem?_cons_zero] at hp
            exact Or.inl ⟨_, rfl, ex23_cStep_const_closed.2.2.1 _ _ (cStep_of_conds hα hp hcond) hx₁⟩
      · rcases cStep_elim hyz with ⟨α, hα, p, σ, hp, rfl, hcond⟩
        cases p with
        | nil =>
          simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
          generalize hv : α.rhs.subst σ = v at hr; cases hr
        | cons i p' =>
          cases i with
          | succ _ => simp [Term.subterm?] at hp
          | zero =>
            simp only [Term.subterm?, List.getElem?_cons_zero] at hp
            exact False.elim (ex23_cStep_const_closed.1 _ _ (cStep_of_conds hα hp hcond) rfl)
  rcases hclosed _ _ hred (Or.inl ⟨x, rfl, hx⟩) with ⟨_, h, _⟩ | h
  · cases h
  · injection h with _ ha; injection ha

/-- If `Ex23FromA x ∨ Ex23FromB x` and `s(x) →*_{ex23} t(y)`, then `Ex23FromK y ∨ Ex23FromL y`. -/
theorem ex23_s_fromAB_reaches_t {x y : Term Ex23Sym} (hx : Ex23FromA x ∨ Ex23FromB x)
    (hred : RedStar (CStep ex23CTRS) (ex23U .s x) (ex23U .t y)) : Ex23FromK y ∨ Ex23FromL y := by
  let P : Term Ex23Sym → Prop := fun u =>
    (∃ z, u = ex23U .s z ∧ (Ex23FromA z ∨ Ex23FromB z)) ∨ (∃ w, u = ex23U .t w ∧ (Ex23FromK w ∨ Ex23FromL w))
  have hclosed : ∀ u v, RedStar (CStep ex23CTRS) u v → P u → P v := by
    intro u v h; induction h with
    | refl => exact id
    | @tail _ _ _ hyz ih =>
      intro hu; rcases ih hu with ⟨x₁, rfl, hx₁⟩ | ⟨w₁, rfl, hw₁⟩
      · rcases cStep_elim hyz with ⟨α, hα, p, σ, hp, rfl, hcond⟩
        cases p with
        | nil =>
          simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
          generalize hv : α.rhs.subst σ = v at hr ⊢; cases hr with
          | sck => exact Or.inr ⟨ex23C .k, rfl, Or.inl (Or.inl rfl)⟩
          | scl => exact Or.inr ⟨ex23C .l, rfl, Or.inr (Or.inl rfl)⟩
          | see => exact Or.inr ⟨ex23C .e, rfl, Or.inl (Or.inr rfl)⟩
        | cons i p' =>
          cases i with
          | succ _ => simp [Term.subterm?] at hp
          | zero =>
            simp only [Term.subterm?, List.getElem?_cons_zero] at hp
            exact Or.inl ⟨_, rfl, hx₁.elim
              (fun h => Or.inl (ex23_cStep_const_closed.2.2.2.2.2.1 _ _ (cStep_of_conds hα hp hcond) h))
              (fun h => Or.inr (ex23_cStep_const_closed.2.2.2.2.2.2 _ _ (cStep_of_conds hα hp hcond) h))⟩
      · rcases cStep_elim hyz with ⟨α, hα, p, σ, hp, rfl, hcond⟩
        cases p with
        | nil =>
          simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
          generalize hv : α.rhs.subst σ = v at hr; cases hr
        | cons i p' =>
          cases i with
          | succ _ => simp [Term.subterm?] at hp
          | zero =>
            simp only [Term.subterm?, List.getElem?_cons_zero] at hp
            exact Or.inr ⟨_, rfl, hw₁.elim
              (fun h => Or.inl (ex23_cStep_const_closed.2.2.2.1 _ _ (cStep_of_conds hα hp hcond) h))
              (fun h => Or.inr (ex23_cStep_const_closed.2.2.2.2.1 _ _ (cStep_of_conds hα hp hcond) h))⟩
  rcases hclosed _ _ hred (Or.inl ⟨x, rfl, hx⟩) with ⟨_, h, _⟩ | ⟨w, h, hw⟩
  · cases h
  · injection h with _ ha; injection ha with hwy; subst hwy; exact hw

/-- Single-step decomposition of `pair(x, y)` and `f(x)` under `CStep ex23CTRS`. -/
theorem ex23_cStep_pair_and_f :
    (∀ x y w, CStep ex23CTRS (ex23B .pair x y) w →
      (∃ x', CStep ex23CTRS x x' ∧ w = ex23B .pair x' y) ∨
      (∃ y', CStep ex23CTRS y y' ∧ w = ex23B .pair x y')) ∧
    (∀ x w, CStep ex23CTRS (ex23U .f x) w →
      (∃ x', CStep ex23CTRS x x' ∧ w = ex23U .f x') ∨
      (∃ y, w = ex23B .pair x y ∧ RedStar (CStep ex23CTRS) (ex23U .s x) (ex23U .t y))) := by
  constructor
  · intro x y w h; rcases cStep_elim h with ⟨α, hα, p, σ, hp, rfl, hcond⟩
    cases p with
    | nil =>
      simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
      generalize hv : α.rhs.subst σ = v at hr; cases hr
    | cons i p' =>
      match i with
      | 0 => simp only [Term.subterm?, List.getElem?_cons_zero] at hp
             exact Or.inl ⟨_, cStep_of_conds hα hp hcond, rfl⟩
      | 1 => simp only [Term.subterm?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hp
             exact Or.inr ⟨_, cStep_of_conds hα hp hcond, rfl⟩
      | i + 2 => simp [Term.subterm?] at hp
  · intro x w h; rcases cStep_elim h with ⟨α, hα, p, σ, hp, rfl, hcond⟩
    cases p with
    | nil =>
      simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
      generalize hv : α.rhs.subst σ = v at hr ⊢; cases hr with
      | fpair _ y hred => exact Or.inr ⟨y, rfl, hred⟩
    | cons i p' =>
      cases i with
      | succ _ => simp [Term.subterm?] at hp
      | zero => simp only [Term.subterm?, List.getElem?_cons_zero] at hp
                exact Or.inl ⟨_, cStep_of_conds hα hp hcond, rfl⟩

/-- `Ex23FromFD` is closed under `CStep ex23CTRS` (also reused to refute published single-step Lemma 10). -/
theorem ex23_fromFD_closed {a b : Term Ex23Sym} (hab : CStep ex23CTRS a b) (ha : Ex23FromFD a) :
    Ex23FromFD b := by
  rcases ha with rfl | rfl | ⟨x, rfl, hx⟩
  · rcases ex23_cStep_pair_and_f.2 _ _ hab with ⟨x', hx', rfl⟩ | ⟨y, rfl, hred⟩
    · rcases ex23_cStep_const_closed.2.2.1 _ _ hx' (Or.inl rfl) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [ex23_s_fromD_reaches_t (Or.inl rfl) hred]; exact Or.inr (Or.inr ⟨ex23C .d, rfl, Or.inl rfl⟩)
  · rcases ex23_cStep_pair_and_f.2 _ _ hab with ⟨x', hx', rfl⟩ | ⟨y, rfl, hred⟩
    · exact False.elim (ex23_cStep_const_closed.1 _ _ hx' rfl)
    · rw [ex23_s_fromD_reaches_t (Or.inr rfl) hred]; exact Or.inr (Or.inr ⟨ex23C .e, rfl, Or.inr rfl⟩)
  · rcases ex23_cStep_pair_and_f.1 _ _ _ hab with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
    · exact Or.inr (Or.inr ⟨x', rfl, ex23_cStep_const_closed.2.2.1 _ _ hx' hx⟩)
    · exact False.elim (ex23_cStep_const_closed.1 _ _ hy' rfl)

/-- `Ex23FromG` is closed under `CStep ex23CTRS`. -/
theorem ex23_fromG_closed {u v : Term Ex23Sym} (h : CStep ex23CTRS u v) (hu : Ex23FromG u) : Ex23FromG v := by
  have hFC : ∀ a b, CStep ex23CTRS a b → Ex23FromFC a → Ex23FromFC b := fun a b hab ha => by
    rcases ha with rfl | rfl | ⟨x, y, rfl, hx⟩
    · rcases ex23_cStep_pair_and_f.2 _ _ hab with ⟨x', hx', rfl⟩ | ⟨y, rfl, _⟩
      · rcases ex23_cStep_const_closed.2.1 _ _ hx' (Or.inl rfl) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨ex23C .c, y, rfl, Or.inl rfl⟩)
    · rcases ex23_cStep_pair_and_f.2 _ _ hab with ⟨x', hx', rfl⟩ | ⟨y, rfl, _⟩
      · exact False.elim (ex23_cStep_const_closed.1 _ _ hx' rfl)
      · exact Or.inr (Or.inr ⟨ex23C .e, y, rfl, Or.inr rfl⟩)
    · rcases ex23_cStep_pair_and_f.1 _ _ _ hab with ⟨x', hx', rfl⟩ | ⟨y', _, rfl⟩
      · exact Or.inr (Or.inr ⟨x', y, rfl, ex23_cStep_const_closed.2.1 _ _ hx' hx⟩)
      · exact Or.inr (Or.inr ⟨x, y', rfl, hx⟩)
  have hFA : ∀ a b, CStep ex23CTRS a b → Ex23FromFA a → Ex23FromFA b := fun a b hab ha => by
    rcases ha with rfl | hfc | hfd | ⟨x, y, rfl, hx, hy⟩
    · rcases ex23_cStep_pair_and_f.2 _ _ hab with ⟨x', hx', rfl⟩ | ⟨y, rfl, hred⟩
      · rcases ex23_cStep_const_closed.2.2.2.2.2.1 _ _ hx' (Or.inl rfl) with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr
          ⟨ex23C .a, y, rfl, Or.inl rfl, ex23_s_fromAB_reaches_t (Or.inl (Or.inl rfl)) hred⟩))
    · exact Or.inr (Or.inl (hFC _ _ hab hfc))
    · exact Or.inr (Or.inr (Or.inl (ex23_fromFD_closed hab hfd)))
    · rcases ex23_cStep_pair_and_f.1 _ _ _ hab with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨x', y, rfl, ex23_cStep_const_closed.2.2.2.2.2.1 _ _ hx' hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, y', rfl, hx, hy.elim
          (fun h => Or.inl (ex23_cStep_const_closed.2.2.2.1 _ _ hy' h))
          (fun h => Or.inr (ex23_cStep_const_closed.2.2.2.2.1 _ _ hy' h))⟩))
  have hFB : ∀ a b, CStep ex23CTRS a b → Ex23FromFB a → Ex23FromFB b := fun a b hab ha => by
    rcases ha with rfl | hfc | hfd | ⟨x, y, rfl, hx, hy⟩
    · rcases ex23_cStep_pair_and_f.2 _ _ hab with ⟨x', hx', rfl⟩ | ⟨y, rfl, hred⟩
      · rcases ex23_cStep_const_closed.2.2.2.2.2.2 _ _ hx' (Or.inl rfl) with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inl (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr
          ⟨ex23C .b, y, rfl, Or.inl rfl, ex23_s_fromAB_reaches_t (Or.inr (Or.inl rfl)) hred⟩))
    · exact Or.inr (Or.inl (hFC _ _ hab hfc))
    · exact Or.inr (Or.inr (Or.inl (ex23_fromFD_closed hab hfd)))
    · rcases ex23_cStep_pair_and_f.1 _ _ _ hab with ⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨x', y, rfl, ex23_cStep_const_closed.2.2.2.2.2.2 _ _ hx' hx, hy⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨x, y', rfl, hx, hy.elim
          (fun h => Or.inl (ex23_cStep_const_closed.2.2.2.1 _ _ hy' h))
          (fun h => Or.inr (ex23_cStep_const_closed.2.2.2.2.1 _ _ hy' h))⟩))
  rcases hu with ⟨u₁, u₂, rfl, hu₁, hu₂⟩ | ⟨u₁, u₂, rfl, hcases⟩
  · rcases cStep_elim h with ⟨α, hα, p, σ, hp, rfl, hcond⟩
    cases p with
    | nil =>
      simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
      generalize hv : α.rhs.subst σ = v at hr ⊢; cases hr with
      | gh _ =>
        refine Or.inr ⟨u₁, u₁, rfl, ?_⟩
        rcases hu₁ with rfl | hfc | hfd | ⟨x₁, y₁, rfl, _, hy₁⟩
        · rcases hu₂ with h | h | h | ⟨_, _, h, _, _⟩
          · cases h
          · rcases h with h | h | ⟨_, _, h, _⟩ <;> cases h
          · rcases h with h | h | ⟨_, h, _⟩ <;> cases h
          · cases h
        · exact Or.inl ⟨hfc, hfc⟩
        · exact Or.inr (Or.inl ⟨hfd, hfd⟩)
        · exact Or.inr (Or.inr ⟨x₁, y₁, x₁, y₁, rfl, rfl, hy₁.elim (fun h => Or.inl ⟨h, h⟩) (fun h => Or.inr ⟨h, h⟩)⟩)
    | cons i p' =>
      match i with
      | 0 => simp only [Term.subterm?, List.getElem?_cons_zero] at hp
             exact Or.inl ⟨_, u₂, rfl, hFA _ _ (cStep_of_conds hα hp hcond) hu₁, hu₂⟩
      | 1 => simp only [Term.subterm?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hp
             exact Or.inl ⟨u₁, _, rfl, hu₁, hFB _ _ (cStep_of_conds hα hp hcond) hu₂⟩
      | i + 2 => simp [Term.subterm?] at hp
  · rcases cStep_elim h with ⟨α, hα, p, σ, hp, rfl, hcond⟩
    cases p with
    | nil =>
      simp [Term.subterm?] at hp; have hr := ex23_cStep_to_root hα hp hcond
      generalize hv : α.rhs.subst σ = v at hr; cases hr
    | cons i p' =>
      match i with
      | 0 =>
        simp only [Term.subterm?, List.getElem?_cons_zero] at hp
        have hs₁ : CStep ex23CTRS u₁ _ := cStep_of_conds hα hp hcond
        refine Or.inr ⟨_, u₂, rfl, ?_⟩
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x₁, y₁, x₂, y₂, rfl, rfl, hy⟩
        · exact Or.inl ⟨hFC _ _ hs₁ h1, h2⟩
        · exact Or.inr (Or.inl ⟨ex23_fromFD_closed hs₁ h1, h2⟩)
        · rcases ex23_cStep_pair_and_f.1 _ _ _ hs₁ with ⟨x₁', _, hr⟩ | ⟨y₁', hy₁', hr⟩
          · exact Or.inr (Or.inr ⟨x₁', y₁, x₂, y₂, hr, rfl, hy⟩)
          · exact Or.inr (Or.inr ⟨x₁, y₁', x₂, y₂, hr, rfl, hy.elim
              (fun ⟨a, b⟩ => Or.inl ⟨ex23_cStep_const_closed.2.2.2.1 _ _ hy₁' a, b⟩)
              (fun ⟨a, b⟩ => Or.inr ⟨ex23_cStep_const_closed.2.2.2.2.1 _ _ hy₁' a, b⟩)⟩)
      | 1 =>
        simp only [Term.subterm?, List.getElem?_cons_succ, List.getElem?_cons_zero] at hp
        have hs₂ : CStep ex23CTRS u₂ _ := cStep_of_conds hα hp hcond
        refine Or.inr ⟨u₁, _, rfl, ?_⟩
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨x₁, y₁, x₂, y₂, rfl, rfl, hy⟩
        · exact Or.inl ⟨h1, hFC _ _ hs₂ h2⟩
        · exact Or.inr (Or.inl ⟨h1, ex23_fromFD_closed hs₂ h2⟩)
        · rcases ex23_cStep_pair_and_f.1 _ _ _ hs₂ with ⟨x₂', _, hr⟩ | ⟨y₂', hy₂', hr⟩
          · exact Or.inr (Or.inr ⟨x₁, y₁, x₂', y₂, rfl, hr, hy⟩)
          · exact Or.inr (Or.inr ⟨x₁, y₁, x₂, y₂', rfl, hr, hy.elim
              (fun ⟨a, b⟩ => Or.inl ⟨a, ex23_cStep_const_closed.2.2.2.1 _ _ hy₂' b⟩)
              (fun ⟨a, b⟩ => Or.inr ⟨a, ex23_cStep_const_closed.2.2.2.2.1 _ _ hy₂' b⟩)⟩)
      | i + 2 => simp [Term.subterm?] at hp

/-- `g(f(a), f(b))` does NOT reduce to `h(pair(d, k), pair(d, l))` in `ex23CTRS` (`U_seq` is unsound). -/
theorem ex23_not_cStep_reachable :
    ¬ RedStar (CStep ex23CTRS)
      (ex23B .g (ex23U .f (ex23C .a)) (ex23U .f (ex23C .b)))
      (ex23B .h (ex23B .pair (ex23C .d) (ex23C .k)) (ex23B .pair (ex23C .d) (ex23C .l))) := by
  intro hred
  have hlift : ∀ u v, RedStar (CStep ex23CTRS) u v → Ex23FromG u → Ex23FromG v := by
    intro u v h; induction h with | refl => exact id | tail _ hst ih => exact fun hu => ex23_fromG_closed hst (ih hu)
  rcases hlift _ _ hred (Or.inl ⟨_, _, rfl, Or.inl rfl, Or.inl rfl⟩) with ⟨_, _, h, _, _⟩ | ⟨u₁, u₂, h, hcases⟩
  · cases h
  · injection h with _ ha; injection ha with h1 ha'; injection ha' with h2 _; subst h1; subst h2
    rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨x₁, y₁, x₂, y₂, hp1, hp2, hy⟩
    · rcases h1 with h | h | ⟨x, _, h, hx⟩
      · cases h
      · cases h
      · injection h with _ hb; injection hb with hxd _; subst hxd; rcases hx with h | h <;> cases h
    · rcases h1 with h | h | ⟨_, h, _⟩
      · cases h
      · cases h
      · cases h
    · injection hp1 with _ hb1; injection hb1 with _ hb1'; injection hb1' with hy1 _; subst hy1
      injection hp2 with _ hb2; injection hb2 with _ hb2'; injection hb2' with hy2 _; subst hy2
      rcases hy with ⟨_, h⟩ | ⟨h, _⟩ <;> (rcases h with h | h <;> cases h)

/-- **Example 23 End-to-End Witness (Gmeiner 2017, p. 43):**
`ex23CTRS` is a right-stable DCTRS whose sequential unraveling `U_seq(ex23CTRS)` is **unsound**
yet **convergent**, proving `ex23CTRS` confluent via `Theorem 22`. -/
theorem example23_unsound_yet_confluent :
    IsDCTRS ex23CTRS ∧ IsRightStable ex23CTRS ∧ Convergent (UStep ex23CTRS) ∧ Confluent (CStep ex23CTRS) ∧
    RedStar (UStep ex23CTRS)
      (embed (ex23B .g (ex23U .f (ex23C .a)) (ex23U .f (ex23C .b))))
      (embed (ex23B .h (ex23B .pair (ex23C .d) (ex23C .k)) (ex23B .pair (ex23C .d) (ex23C .l)))) ∧
    ¬ RedStar (CStep ex23CTRS)
      (ex23B .g (ex23U .f (ex23C .a)) (ex23U .f (ex23C .b)))
      (ex23B .h (ex23B .pair (ex23C .d) (ex23C .k)) (ex23B .pair (ex23C .d) (ex23C .l))) :=
  ⟨ex23_isDCTRS, ex23_isRightStable, ex23_convergent, ex23_confluent,
   ex23_useq_unsound_deriv, ex23_not_cStep_reachable⟩

/-! ## Section 2: Sharpness, Negative-Control, and Repair Witnesses -/

/-- Signature for the non-right-stable negative control (`NC5`). -/
inductive NC5Sym : Type | c | d | ok | f | h deriving DecidableEq

/-- The 3-rule non-right-stable DCTRS `c → d, h(c) → d, f(x) → ok ⇐ h(x) →* x`. -/
def nc5CTRS : CTRS NC5Sym :=
  [ ⟨.app .c [], .app .d [], []⟩,
    ⟨.app .h [.app .c []], .app .d [], []⟩,
    ⟨.app .f [.var 0], .app .ok [], [(.app .h [.var 0], .var 0)]⟩ ]

/-- **Negative Control `NC5` (Sharpness of Right-Stability):**
`nc5CTRS` is a valid DCTRS that fails right-stability (`x ∈ Var(t_0) ∩ X_0`), admits a 4-step
strict almost-`U`-eager derivation `embed (f(c)) →*_{U_seq} embed ok`, yet `f(c) ↛*_{nc5} ok`. -/
theorem nc5_non_right_stable_unsound :
    IsDCTRS nc5CTRS ∧ ¬ IsRightStable nc5CTRS ∧
    (∃ steps : List (UStepRec nc5CTRS),
      IsChain (embed (.app .f [.app .c []])) (embed (.app .ok [])) steps ∧ IsAlmostUEager steps) ∧
    ¬ RedStar (CStep nc5CTRS) (.app .f [.app .c []]) (.app .ok []) := by
  have hDCTRS : IsDCTRS nc5CTRS := by
    intro α hα; simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl | rfl
    · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
    · exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
    · exact ⟨by decide, fun j _ _ h => by cases j with
        | zero =>
          simp at h; rcases h with ⟨rfl, rfl⟩; intro x hx
          simpa [Term.vars, Term.varsList, CRule.varList, dedup] using hx
        | succ _ => simp at h,
        fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  have hNotRS : ¬ IsRightStable nc5CTRS := fun hRS => by
    have h0 := (hRS ⟨.app .f [.var 0], .app .ok [], [(.app .h [.var 0], .var 0)]⟩
      (by simp [nc5CTRS]) 0 _ _ rfl).2 0 (by simp [Term.vars])
    exact h0 (by simp [CRule.varList, dedup, Term.vars, Term.varsList])
  have hEag : ∃ steps : List (UStepRec nc5CTRS),
      IsChain (embed (.app .f [.app .c []])) (embed (.app .ok [])) steps ∧ IsAlmostUEager steps := by
    let u0 : Term (USym NC5Sym) := .app (.orig .f) [.app (.orig .c) []]
    let u1 : Term (USym NC5Sym) := .app (.usym 2 0) [.app (.orig .h) [.app (.orig .c) []], .app (.orig .c) []]
    let u2 : Term (USym NC5Sym) := .app (.usym 2 0) [.app (.orig .d) [], .app (.orig .c) []]
    let u3 : Term (USym NC5Sym) := .app (.usym 2 0) [.app (.orig .d) [], .app (.orig .d) []]
    let u4 : Term (USym NC5Sym) := .app (.orig .ok) []
    let s0 : UStepRec nc5CTRS :=
      ⟨u0, u1, [], _, _, fun _ => .app (.orig .c) [], InUseq.intro (rIdx := 2) rfl rfl, rfl, rfl⟩
    let s1 : UStepRec nc5CTRS := ⟨u1, u2, [0], _, _, Term.var, InUseq.orig (rIdx := 1) rfl rfl, rfl, rfl⟩
    let s2 : UStepRec nc5CTRS := ⟨u2, u3, [1], _, _, Term.var, InUseq.orig (rIdx := 0) rfl rfl, rfl, rfl⟩
    let s3 : UStepRec nc5CTRS :=
      ⟨u3, u4, [], _, _, fun _ => .app (.orig .d) [], InUseq.elim (rIdx := 2) (i := 0) rfl rfl rfl, rfl, rfl⟩
    refine ⟨[s0, s1, s2, s3], ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i h1 q uq hq huq hpre => ?_⟩
    match i with
    | 0 =>
      cases q with
      | nil => exact ⟨Pos.prefix_refl [], fun _ => trivial⟩
      | cons a q' =>
        rcases hpre with ⟨_, h⟩; cases a with
        | zero => simp [s1, u1, Term.subterm?] at hq; cases q' with
          | nil => cases hq; exact False.elim huq
          | cons b q'' => cases b with
            | zero => cases q'' with
              | nil => simp [Term.subterm?] at hq; cases hq; exact False.elim huq
              | cons _ _ => simp [Term.subterm?] at hq
            | succ _ => simp [Term.subterm?] at hq
        | succ _ => simp [s1] at h
    | 1 =>
      cases q with
      | nil => exact ⟨⟨[0], rfl⟩, fun h => by cases h⟩
      | cons a q' =>
        rcases hpre with ⟨_, h⟩; match a with
        | 0 => simp [s2] at h
        | 1 => cases q' with
          | nil => simp [s2, u2, Term.subterm?] at hq; cases hq; exact False.elim huq
          | cons _ _ => simp [s2, u2, Term.subterm?] at hq
        | a + 2 => simp [s2] at h
    | 2 =>
      cases q with
      | nil => exact ⟨⟨[1], rfl⟩, fun h => by cases h⟩
      | cons _ _ => rcases hpre with ⟨_, h⟩; simp [s3] at h
    | i + 3 => simp at h1; omega
  have hNotReach : ¬ RedStar (CStep nc5CTRS) (.app .f [.app .c []]) (.app .ok []) := by
    have hD_nf : IsNormalForm (CStep nc5CTRS) (.app .d []) := fun v h => by
      rcases cStep_elim h with ⟨α, hα, p, _, hp, _, _⟩
      cases p with
      | cons _ _ => simp [Term.subterm?] at hp
      | nil =>
        simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
    have hHD_nf : IsNormalForm (CStep nc5CTRS) (.app .h [.app .d []]) := fun v h => by
      rcases cStep_elim h with ⟨α, hα, p, _, hp, _, hcond⟩
      cases p with
      | nil =>
        simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
        rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
      | cons i p' => cases i with
        | succ _ => simp [Term.subterm?] at hp
        | zero => simp only [Term.subterm?, List.getElem?_cons_zero] at hp; exact hD_nf _ (cStep_of_conds hα hp hcond)
    have hH_inv : ∀ u v, RedStar (CStep nc5CTRS) u v →
        (u = .app .h [.app .c []] ∨ u = .app .h [.app .d []] ∨ u = .app .d []) →
        (v = .app .h [.app .c []] ∨ v = .app .h [.app .d []] ∨ v = .app .d []) := by
      intro u v h; induction h with
      | refl => exact id
      | @tail _ _ _ hyz ih =>
        intro hu; rcases ih hu with rfl | rfl | rfl
        · rcases cStep_elim hyz with ⟨α, hα, p, _, hp, rfl, _⟩
          cases p with
          | nil =>
            simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
            rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
            exact Or.inr (Or.inr rfl)
          | cons i p' => cases i with
            | succ _ => simp [Term.subterm?] at hp
            | zero => cases p' with
              | cons _ _ => simp [Term.subterm?] at hp
              | nil =>
                simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
                rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
                exact Or.inr (Or.inl rfl)
        · exact False.elim (hHD_nf _ hyz)
        · exact False.elim (hD_nf _ hyz)
    have hF_inv : ∀ u v, RedStar (CStep nc5CTRS) u v →
        (u = .app .f [.app .c []] ∨ u = .app .f [.app .d []]) →
        (v = .app .f [.app .c []] ∨ v = .app .f [.app .d []]) := by
      intro u v h; induction h with
      | refl => exact id
      | @tail _ _ _ hyz ih =>
        intro hu; rcases cStep_elim hyz with ⟨α, hα, p, σ, hp, rfl, hcond⟩
        rcases ih hu with rfl | rfl
        · cases p with
          | nil =>
            simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
            rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
            have hσ : σ 0 = .app .c [] := hp.symm
            have hc := hcond _ (List.mem_cons_self ..); simp [Term.subst, Term.substList, hσ] at hc
            rcases hH_inv _ _ hc (Or.inl rfl) with h | h | h <;> cases h
          | cons i p' => cases i with
            | succ _ => simp [Term.subterm?] at hp
            | zero => cases p' with
              | cons _ _ => simp [Term.subterm?] at hp
              | nil =>
                simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
                rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
                exact Or.inr rfl
        · cases p with
          | nil =>
            simp only [nc5CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
            rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
            have hσ : σ 0 = .app .d [] := hp.symm
            have hc := hcond _ (List.mem_cons_self ..); simp [Term.subst, Term.substList, hσ] at hc
            have heq := redStar_eq_of_isNormalForm hHD_nf hc; cases heq
          | cons i p' => cases i with
            | succ _ => simp [Term.subterm?] at hp
            | zero => simp only [Term.subterm?, List.getElem?_cons_zero] at hp
                      exact False.elim (hD_nf _ (cStep_of_conds hα hp hcond))
    intro hred; rcases hF_inv _ _ hred (Or.inl rfl) with h | h <;> cases h
  exact ⟨hDCTRS, hNotRS, hEag, hNotReach⟩

/-- Signature for Example 2 (`a → s(b), a → s(c), s(x) → A ⇐ B →* C`, Gmeiner 2017 p. 34). -/
inductive Ex2Sym : Type | a | b | c | A | B | C | s deriving DecidableEq

/-- The 3-rule right-stable DCTRS of Example 2 (unoptimized `U_seq` vs. `U_seq^{opt}`). -/
def ex2CTRS : CTRS Ex2Sym :=
  [ ⟨.app .a [], .app .s [.app .b []], []⟩,
    ⟨.app .a [], .app .s [.app .c []], []⟩,
    ⟨.app .s [.var 0], .app .A [], [(.app .B [], .app .C [])]⟩ ]

/-- **Example 2 & Proposition 16 Witnesses (`[Gmeiner17-E4]` & `[Gmeiner17-E2]`):**
Unoptimized `U_seq(ex2CTRS)` retains `x ∈ X_0`, keeping `U_1(B, b)` and `U_1(B, c)` distinct
with `tb(U_1(B, b)) = s(b) ≠ s(c) = tb(U_1(B, c))`; simultaneously, `s(b)` is an `ex2CTRS`-NF
whose `U_seq(ex2CTRS)`-NF `U_1(B, b)` satisfies `U_1(B, b) ≠ embed(s(b))` and `tb(U_1(B, b)) = s(b)`. -/
theorem example2_and_prop16_witnesses :
    let uB : Term (USym Ex2Sym) := .app (.usym 2 0) [.app (.orig .B) [], .app (.orig .b) []]
    let uC : Term (USym Ex2Sym) := .app (.usym 2 0) [.app (.orig .B) [], .app (.orig .c) []]
    RedStar (UStep ex2CTRS) (embed (.app .a [])) uB ∧
    RedStar (UStep ex2CTRS) (embed (.app .a [])) uC ∧
    tb ex2CTRS uB = .app .s [.app .b []] ∧ tb ex2CTRS uC = .app .s [.app .c []] ∧
    tb ex2CTRS uB ≠ tb ex2CTRS uC ∧
    IsNormalForm (CStep ex2CTRS) (.app .s [.app .b []]) ∧
    IsNormalForm (UStep ex2CTRS) uB ∧ uB ≠ embed (.app .s [.app .b []]) := by
  dsimp only
  have hB_nf : IsNormalForm (CStep ex2CTRS) (.app .B []) := fun v h => by
    rcases cStep_elim h with ⟨α, hα, p, _, hp, _, _⟩
    cases p with
    | cons _ _ => simp [Term.subterm?] at hp
    | nil =>
      simp only [ex2CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
  have hb_nf : IsNormalForm (CStep ex2CTRS) (.app .b []) := fun v h => by
    rcases cStep_elim h with ⟨α, hα, p, _, hp, _, _⟩
    cases p with
    | cons _ _ => simp [Term.subterm?] at hp
    | nil =>
      simp only [ex2CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
  have hsb_nf : IsNormalForm (CStep ex2CTRS) (.app .s [.app .b []]) := fun v h => by
    rcases cStep_elim h with ⟨α, hα, p, _, hp, _, hcond⟩
    cases p with
    | nil =>
      simp only [ex2CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
      rcases hα with rfl | rfl | rfl <;> simp [Term.subterm?, Term.subst, Term.substList] at hp
      have heq := redStar_eq_of_isNormalForm hB_nf (hcond _ (List.mem_cons_self ..)); cases heq
    | cons i p' => cases i with
      | succ _ => simp [Term.subterm?] at hp
      | zero => simp only [Term.subterm?, List.getElem?_cons_zero] at hp; exact hb_nf _ (cStep_of_conds hα hp hcond)
  have huB_nf : IsNormalForm (UStep ex2CTRS) (.app (.usym 2 0) [.app (.orig .B) [], .app (.orig .b) []]) := by
    intro v ⟨p, l, r, σ, hRule, hp, _⟩
    have hnoRoot : ∀ {t : Term (USym Ex2Sym)},
        (t = .app (.orig .B) [] ∨ t = .app (.orig .b) [] ∨
         t = .app (.usym 2 0) [.app (.orig .B) [], .app (.orig .b) []]) →
        t = l.subst σ → False := fun ht hEq => by
      cases hRule with
      | @orig rIdx _ hR hE => match rIdx with
        | 0 | 1 =>
          simp [ex2CTRS] at hR; subst hR
          rcases ht with rfl | rfl | rfl <;> simp [embed, Term.mapSym, Term.subst] at hEq
        | 2 => simp [ex2CTRS] at hR; subst hR; simp at hE
        | rIdx + 3 => simp [ex2CTRS] at hR
      | @intro rIdx _ _ _ hR hC => match rIdx with
        | 0 | 1 => simp [ex2CTRS] at hR; subst hR; simp at hC
        | 2 =>
          simp [ex2CTRS] at hR; subst hR
          rcases ht with rfl | rfl | rfl <;> simp [embed, Term.mapSym, Term.subst] at hEq
        | rIdx + 3 => simp [ex2CTRS] at hR
      | @switch rIdx _ _ _ _ _ _ hR _ hCn => match rIdx with
        | 0 | 1 | 2 => simp [ex2CTRS] at hR; subst hR; simp at hCn | rIdx + 3 => simp [ex2CTRS] at hR
      | @elim rIdx i _ _ _ hR hCi _ => match rIdx with
        | 0 | 1 => simp [ex2CTRS] at hR; subst hR; simp at hCi
        | 2 =>
          simp [ex2CTRS] at hR; subst hR; cases i with
          | succ _ => simp at hCi
          | zero =>
            simp at hCi; rcases hCi with ⟨rfl, rfl⟩
            rcases ht with rfl | rfl | rfl <;>
              simp [CRule.varList, dedup, Term.vars, Term.varsList, embed, Term.mapSym, Term.mapSymList,
                Term.subst, Term.substList] at hEq
        | rIdx + 3 => simp [ex2CTRS] at hR
    cases p with
    | nil => simp [Term.subterm?] at hp; exact hnoRoot (Or.inr (Or.inr rfl)) hp
    | cons i p' => match i with
      | 0 => cases p' with
        | nil => simp [Term.subterm?] at hp; exact hnoRoot (Or.inl rfl) hp
        | cons _ _ => simp [Term.subterm?] at hp
      | 1 => cases p' with
        | nil => simp [Term.subterm?] at hp; exact hnoRoot (Or.inr (Or.inl rfl)) hp
        | cons _ _ => simp [Term.subterm?] at hp
      | i + 2 => simp [Term.subterm?] at hp
  have htbB : tb ex2CTRS (.app (.usym 2 0) [.app (.orig .B) [], .app (.orig .b) []]) = .app .s [.app .b []] := rfl
  have htbC : tb ex2CTRS (.app (.usym 2 0) [.app (.orig .B) [], .app (.orig .c) []]) = .app .s [.app .c []] := rfl
  refine ⟨RedStar.head ⟨[], _, _, Term.var, InUseq.orig (rIdx := 0) rfl rfl, rfl, rfl⟩
      (RedStar.single ⟨[], _, _, fun _ => .app (.orig .b) [], InUseq.intro (rIdx := 2) rfl rfl, rfl, rfl⟩),
    RedStar.head ⟨[], _, _, Term.var, InUseq.orig (rIdx := 1) rfl rfl, rfl, rfl⟩
      (RedStar.single ⟨[], _, _, fun _ => .app (.orig .c) [], InUseq.intro (rIdx := 2) rfl rfl, rfl, rfl⟩),
    htbB, htbC, (by intro h; rw [htbB, htbC] at h; cases h), hsb_nf, huB_nf, (by simp [embed, Term.mapSym])⟩

/-- **Published Single-Step Lemma 10 Refutation:**
On `ex23CTRS`, the elimination step `u_4 = U_1(t(k), d) → u_5 = pair(d, k)` (the final step of a
5-step strict almost-`U`-eager derivation from `f(a)`) has `tb(u_4) = f(d)` and `tb(u_5) = pair(d, k)`,
yet `f(d) ↛*_{ex23} pair(d, k)`. This proves that Gmeiner's published single-step Lemma 10 statement
is false and justifies the repaired strong-induction `lemma10_clean_almostUEager_sound`. -/
theorem lemma10_single_step_refutation :
    let u₄ := ex23U1 (ex23UU .t (ex23UC .k)) (ex23UC .d)
    let u₅ := ex23UB .pair (ex23UC .d) (ex23UC .k)
    UStep ex23CTRS u₄ u₅ ∧ tb ex23CTRS u₄ = ex23U .f (ex23C .d) ∧
    tb ex23CTRS u₅ = ex23B .pair (ex23C .d) (ex23C .k) ∧
    ¬ RedStar (CStep ex23CTRS) (tb ex23CTRS u₄) (tb ex23CTRS u₅) := by
  dsimp only
  have htb4 : tb ex23CTRS (ex23U1 (ex23UU .t (ex23UC .k)) (ex23UC .d)) = ex23U .f (ex23C .d) := rfl
  have htb5 : tb ex23CTRS (ex23UB .pair (ex23UC .d) (ex23UC .k)) = ex23B .pair (ex23C .d) (ex23C .k) := rfl
  refine ⟨ex23_uStep_elim (ex23UC .d) (ex23UC .k), htb4, htb5, fun hred => ?_⟩
  rw [htb4, htb5] at hred
  have hlift : ∀ u v, RedStar (CStep ex23CTRS) u v → Ex23FromFD u → Ex23FromFD v := by
    intro u v h; induction h with | refl => exact id | tail _ hst ih => exact fun hu => ex23_fromFD_closed hst (ih hu)
  rcases hlift _ _ hred (Or.inl rfl) with h | h | ⟨_, h, _⟩ <;> cases h

/-- Published un-repaired Definition 7 predicate (omitting `q = steps[i].pos → steps[i].rhs.isUTerm`). -/
def IsAlmostUEagerPublished {Sym : Type} {R : CTRS Sym} (steps : List (UStepRec R)) : Prop :=
  ∀ i (h1 : i + 1 < steps.length) (q : Pos) (uq : Term (USym Sym)),
    steps[i + 1].src.subterm? q = some uq → uq.isUTerm → Pos.Prefix q steps[i + 1].pos →
    Pos.Prefix q (steps[i]'(by omega)).pos

/-- Signature for the Definition 7 collapsing-rule loophole witness. -/
inductive Def7Sym : Type | a | b | id | f | s | t deriving DecidableEq

/-- Minimal right-stable DCTRS with collapsing rule `id(x) → x` and conditional `f(x) → b ⇐ s(x) →* t`. -/
def def7CTRS : CTRS Def7Sym :=
  [ ⟨.app .id [.var 0], .var 0, []⟩,
    ⟨.app .s [.app .a []], .app .t [], []⟩,
    ⟨.app .f [.var 0], .app .b [], [(.app .s [.var 0], .app .t [])]⟩ ]

/-- **Published Definition 7 Collapsing-Rule Loophole Witness:**
When a collapsing rule `id(x) → x` uncovers a frozen `U`-term `U_1(s(a), a)` at `p₀ = []`,
rewriting inside `U_1` at `p₁ = [0]` satisfies `IsAlmostUEagerPublished` (`[] ≤ []`) yet violates
repaired strict `IsAlmostUEager` (since `id`'s RHS `.var 0` is not a `U`-term). -/
theorem def7_collapsing_loophole_witness :
    ∃ steps : List (UStepRec def7CTRS),
      IsAlmostUEagerPublished steps ∧ ¬ IsAlmostUEager steps := by
  let uFrozen : Term (USym Def7Sym) := .app (.usym 2 0) [.app (.orig .s) [.app (.orig .a) []], .app (.orig .a) []]
  let uNext : Term (USym Def7Sym) := .app (.usym 2 0) [.app (.orig .t) [], .app (.orig .a) []]
  let s0 : UStepRec def7CTRS :=
    ⟨.app (.orig .id) [uFrozen], uFrozen, [], _, _, fun _ => uFrozen, InUseq.orig (rIdx := 0) rfl rfl, rfl, rfl⟩
  let s1 : UStepRec def7CTRS :=
    ⟨uFrozen, uNext, [0], _, _, Term.var, InUseq.orig (rIdx := 1) rfl rfl, rfl, rfl⟩
  refine ⟨[s0, s1], fun i h1 q uq hq huq hpre => ?_, fun hEag => ?_⟩
  · match i with
    | 0 =>
      cases q with
      | nil => exact Pos.prefix_refl []
      | cons a q' =>
        rcases hpre with ⟨_, h⟩; cases a with
        | succ _ => simp [s1] at h
        | zero => cases q' with
          | nil => simp [s1, uFrozen, Term.subterm?] at hq; cases hq; exact False.elim huq
          | cons _ _ => simp [s1] at h
    | i + 1 => simp at h1; omega
  · exact (hEag 0 (by simp) [] uFrozen rfl trivial ⟨[0], rfl⟩).2 rfl

/-- Signature for non-confluent unraveling sharpness control (`NC8`). -/
inductive NC8Sym : Type | a | b | c deriving DecidableEq

/-- Terminating right-stable DCTRS `a → b, a → c` whose unraveling is non-confluent. -/
def nc8CTRS : CTRS NC8Sym :=
  [ ⟨.app .a [], .app .b [], []⟩, ⟨.app .a [], .app .c [], []⟩ ]

/-- **Negative Control `NC8` (Sharpness of Confluence of `U_seq(R)` in Theorem 22):**
`nc8CTRS` is a right-stable DCTRS with terminating `U_seq(nc8CTRS)`, yet `¬ Confluent (CStep nc8CTRS)`. -/
theorem nc8_non_confluent_unraveling_sharpness :
    IsDCTRS nc8CTRS ∧ IsRightStable nc8CTRS ∧ ¬ Confluent (CStep nc8CTRS) := by
  have hDCTRS : IsDCTRS nc8CTRS := fun α hα => by
    simp only [nc8CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl <;>
      exact ⟨by decide, fun _ _ _ h => by simp at h, fun _ hx => by simp [Term.vars, Term.varsList] at hx⟩
  have hRS : IsRightStable nc8CTRS := fun α hα => by
    simp only [nc8CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
    rcases hα with rfl | rfl <;> (intro _ _ _ h; simp at h)
  have hNotConf : ¬ Confluent (CStep nc8CTRS) := fun hConf => by
    have hab : CStep nc8CTRS (.app .a []) (.app .b []) :=
      cStep_of_conds (α := (⟨.app NC8Sym.a [], .app NC8Sym.b [], []⟩ : CRule NC8Sym)) (by simp [nc8CTRS])
        (σ := Term.var) (p := []) rfl (fun _ h => absurd h List.not_mem_nil)
    have hac : CStep nc8CTRS (.app .a []) (.app .c []) :=
      cStep_of_conds (α := (⟨.app NC8Sym.a [], .app NC8Sym.c [], []⟩ : CRule NC8Sym)) (by simp [nc8CTRS])
        (σ := Term.var) (p := []) rfl (fun _ h => absurd h List.not_mem_nil)
    have hnf : ∀ sym, (sym = NC8Sym.b ∨ sym = NC8Sym.c) → IsNormalForm (CStep nc8CTRS) (.app sym []) :=
      fun sym hsym v h => by
        rcases cStep_elim h with ⟨α, hα, p, _, hp, _, _⟩
        cases p with
        | cons _ _ => simp [Term.subterm?] at hp
        | nil =>
          simp only [nc8CTRS, List.mem_cons, List.not_mem_nil, or_false] at hα
          rcases hα with rfl | rfl <;> rcases hsym with rfl | rfl <;>
            simp [Term.subterm?, Term.subst, Term.substList] at hp
    rcases hConf (.app .a []) (.app .b []) (.app .c []) (RedStar.single hab) (RedStar.single hac) with ⟨w, hbw, hcw⟩
    have h1 := redStar_eq_of_isNormalForm (hnf .b (Or.inl rfl)) hbw
    have h2 := redStar_eq_of_isNormalForm (hnf .c (Or.inr rfl)) hcw
    rw [← h1] at h2; cases h2
  exact ⟨hDCTRS, hRS, hNotConf⟩

/-! ## Section 3: Unified CTRS and ARS Confluence Atlas -/

/-- **Unified Gmeiner (2017) CTRS Confluence Atlas:**
Packages the core unraveling completeness (`Lemma 6`), back-translation monotony (`Lemma 9`),
inline `0`-BB extraction (`Lemma 8`), almost-`U`-eager and innermost soundness
(`Lemmas 10–13`, `Theorem 14`), repaired innermost completeness (`Proposition 16`), normalizing
soundness (`Lemma 17`, `Theorem 18`), joinability and confluence lifting (`Lemmas 20–21`,
`Theorem 22`, plus `Huet 1980` `CR`/`UN`/`UNR`), the Example 23 unsound-yet-confluent witness,
all sharpness controls (`NC5`, `Example 2`, single-step `Lemma 10` refutation, `Def. 7` collapsing
loophole, `NC8`), and the live zero-Mathlib `Church–Rosser (1936)` `β`-reduction anchor. -/
theorem gmeiner17_ctrs_confluence_atlas :
    (∀ {Sym : Type} {R : CTRS Sym}, IsDCTRS R → IsRightStable R → Convergent (UStep R) →
      Confluent (CStep R) ∧ CR (CStep R) ∧ UN (CStep R) ∧ UNR (CStep R)) ∧
    (∀ {Sym : Type} {R : CTRS Sym}, IsDCTRS R → IsRightStable R → Convergent (UStep R) →
      ∀ u v, RedStar (CStep R) u v → IsNormalForm (CStep R) v →
        ∃ (v' : Term (USym Sym)) (steps : List (UStepRec R)),
          IsChain (embed u) v' steps ∧ IsInnermostDeriv steps ∧
          IsNormalForm (UStep R) v' ∧ tb R v' = v) ∧
    (∀ {Sym : Type} {R : CTRS Sym}, IsDCTRS R → IsRightStable R → Convergent (UStep R) →
      SoundForJoinability R) ∧
    (IsDCTRS ex23CTRS ∧ IsRightStable ex23CTRS ∧ Convergent (UStep ex23CTRS) ∧ Confluent (CStep ex23CTRS) ∧
      RedStar (UStep ex23CTRS)
        (embed (ex23B .g (ex23U .f (ex23C .a)) (ex23U .f (ex23C .b))))
        (embed (ex23B .h (ex23B .pair (ex23C .d) (ex23C .k)) (ex23B .pair (ex23C .d) (ex23C .l)))) ∧
      ¬ RedStar (CStep ex23CTRS)
        (ex23B .g (ex23U .f (ex23C .a)) (ex23U .f (ex23C .b)))
        (ex23B .h (ex23B .pair (ex23C .d) (ex23C .k)) (ex23B .pair (ex23C .d) (ex23C .l)))) ∧
    (∀ s t : PNP.CR36UntypedLambdaCore.LTerm,
      PNP.CR36UntypedLambdaCore.BetaConv s t →
        ∃ u, PNP.CR36UntypedLambdaCore.BetaStar s u ∧
          PNP.CR36UntypedLambdaCore.BetaStar t u) ∧
    (∀ n₁ n₂ : PNP.CR36UntypedLambdaCore.LTerm,
      PNP.CR36UntypedLambdaCore.BetaConv n₁ n₂ →
      PNP.CR36UntypedLambdaCore.IsBetaNF n₁ →
      PNP.CR36UntypedLambdaCore.IsBetaNF n₂ → n₁ = n₂) :=
  ⟨fun hD hRS hC => ⟨theorem22_soundness_for_confluence hD hRS hC, theorem22_churchRosser_and_un hD hRS hC⟩,
   fun hD hRS hC _ _ hRed hnf => prop16_innermost_completeness hD hRS hC hRed hnf,
   fun hD hRS hC => lemma21_soundForJoinability hD hRS hC,
   example23_unsound_yet_confluent,
   fun _ _ h => PNP.CR36ChurchRosserAndNormalFormTheorem.cr36_church_rosser_beta h,
   fun _ _ hc h1 h2 => PNP.CR36ChurchRosserAndNormalFormTheorem.cr36_unique_normal_form hc h1 h2⟩

end PNP.Gmeiner17
