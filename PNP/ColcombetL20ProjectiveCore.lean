/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ColcombetL20TropicalTreeCore

/-!
# Reachable/productive states, refinement with shift, and the pumping lemma
(Colcombet–Lombardy 2020, Sections 3.2–3.3)

This module formalizes Sections 3.2 and 3.3 of Thomas Colcombet and Sylvain Lombardy,
*"Unambiguous Separators for Tropical Tree Automata"*, *STACS 2020*, LIPIcs 154, Art. 32
(`doi:10.4230/LIPIcs.STACS.2020.32`, `arXiv:1910.02164v1`).

We work with one automaton `M` whose states carry a polarity `pol : Q → Bool`
(`true` = max-plus state, `false` = min-plus state). Transitions must respect polarity
(`PolResp`), and the separation hypothesis `⟦A_max⟧ ≤ ⟦A_min⟧` becomes `PolSep`: on every
term, every accepting run to a max state weighs at most every accepting run to a min state.
The disjoint union `TreeAuto.union` of Section 3.1 is an instance (see the separator module).

## Main results

1. **Lemma 3 (projective automaton).** `reach_node` (bottom-up determinism of `Reach`),
   `prodSet_snoc` (top-down determinism of `Prod`), and the automaton `proAuto` on
   `Finset Q × Finset Q`, with `lemma3_exists_run` and `lemma3_unique_run`.
2. **Definition 4, Lemma 5, Facts 6–7, Lemma 8.** `Refines` (`t` refines `s` for `P` with
   shift `x`), `lemma5_max`/`lemma5_min`, `refines_refl`, `refines_trans`, and the congruence
   `lemma8_refines_node`.
3. **Lemma 9 and Claim 10.** `claim10` uses the Archimedean property; `lemma9` then picks the
   shift `x` as the maximum of a finite set of max-plus loop weights (or the minimum of the
   min-plus ones, or `0`). `lemma9_fails_lex` shows that over the non-Archimedean group
   `ℤ ×ₗ ℤ` (`LexZZ`) the conclusion of Lemma 9 can fail even though the hypothesis holds.
4. **Lemma 11 and Corollary 12 (repaired).** `lemma11` quantifies over productive sets `P₀`
   (the paper writes `P₀ ∈ Reachable`), only uses optimal runs to states reachable in `s`, and
   uses the constant `pumpK Q = |Finset Q × (Q → Q)| = 2^|Q| · |Q|^|Q|`; the second pigeonhole
   coordinate `Prod(d ∘ c)` of the paper is not needed. `cor12` follows by well-founded
   induction on the size of the term.
-/

set_option autoImplicit false

namespace PNP.ColcombetL20

open RankedAlphabet Term

/-- Sums over `Finset.univ` are monotone (a local replacement for `Finset.sum_le_sum`). -/
theorem sum_le_sum_univ {G : Type} [AddCommMonoid G] [PartialOrder G] [IsOrderedAddMonoid G]
    {n : ℕ} {f g : Fin n → G} (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_le_add (h i) ih

namespace TreeAuto

/-! ## Section 1: Reachable and productive states (Section 3.2) -/

section Reach

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommMonoid G] [DecidableEq G]
variable (M : TreeAuto G A Q)

/-- `reach t`: the states reachable in `t`, i.e. reached at the root by some run over `t`. -/
def reach (t : Term A) : Finset Q := (M.runSet t).image Prod.fst

/-- `prodSet c`: the states productive in the context `c`, i.e. from which some run over `c`
reaches a final state. -/
def prodSet (c : Ctx A) : Finset Q :=
  Finset.univ.filter fun p => ∃ x ∈ M.ctxRuns c p, M.final x.1 = true

/-- The set `F` of final states. -/
def finals : Finset Q := Finset.univ.filter fun q => M.final q = true

/-- `R` is in `Reachable` if it is `reach t` for some term `t`. -/
def IsReachable (R : Finset Q) : Prop := ∃ t : Term A, M.reach t = R

/-- `P` is in `Productive` if it is `prodSet c` for some context `c`. -/
def IsProductive (P : Finset Q) : Prop := ∃ c : Ctx A, M.prodSet c = P

/-- The bottom-up rule of `A_pro`: the states reachable by a transition labelled `a` from
children states in `Rs`. -/
def reachStep (a : A) (Rs : Fin (rank a) → Finset Q) : Finset Q :=
  Finset.univ.filter fun r => ∃ qs : Fin (rank a) → Q, (∀ j, qs j ∈ Rs j) ∧ M.trans a qs r = true

/-- The top-down rule of `A_pro`: the states at child `i` of a transition labelled `a` whose
other children lie in `Rs` and whose target lies in `P`. -/
def prodStep (a : A) (Rs : Fin (rank a) → Finset Q) (P : Finset Q) (i : Fin (rank a)) :
    Finset Q :=
  Finset.univ.filter fun r => ∃ qs : Fin (rank a) → Q, qs i = r ∧
    (∀ j, j ≠ i → qs j ∈ Rs j) ∧ ∃ p ∈ P, M.trans a qs p = true

/-- Membership in `reach`. -/
theorem mem_reach {t : Term A} {q : Q} : q ∈ M.reach t ↔ ∃ w, (q, w) ∈ M.runSet t := by
  simp [reach]

/-- Membership in `prodSet`. -/
theorem mem_prodSet {c : Ctx A} {p : Q} :
    p ∈ M.prodSet c ↔ ∃ q w, (q, w) ∈ M.ctxRuns c p ∧ M.final q = true := by
  simp [prodSet]

omit [DecidableEq Q] [AddCommMonoid G] [DecidableEq G] in
/-- Membership in `finals`. -/
theorem mem_finals {q : Q} : q ∈ M.finals ↔ M.final q = true := by
  simp [finals]

/-- The trivial context: `Prod(□) = F`. -/
theorem prodSet_nil : M.prodSet [] = M.finals := by
  ext p
  rw [mem_prodSet, mem_finals]
  constructor
  · rintro ⟨q, w, h, hf⟩
    rw [mem_ctxRuns_nil] at h
    rw [← h.1]
    exact hf
  · intro h
    exact ⟨p, 0, M.nil_mem_ctxRuns p, h⟩

/-- The set `F` of final states is productive. -/
theorem finals_productive : M.IsProductive M.finals := ⟨[], M.prodSet_nil⟩

/-- Runs over a one-level context. -/
theorem mem_ctxRuns_single {e : Step A} {r q : Q} {w : G} :
    (q, w) ∈ M.ctxRuns [e] r ↔ ∃ qs : Fin (rank e.a) → Q, ∃ ws : Fin (rank e.a) → G,
      qs e.i = r ∧ (∀ j, j ≠ e.i → (qs j, ws j) ∈ M.runSet (e.ch j)) ∧
        M.trans e.a qs q = true ∧
          w = M.wt e.a qs q + ((∑ j ∈ Finset.univ.erase e.i, ws j) + 0) := by
  change (q, w) ∈ M.stepCtxRuns e {(r, 0)} ↔ _
  rw [mem_stepCtxRuns]
  constructor
  · rintro ⟨qs, ws, w₁, h1, hS, ht, rfl⟩
    rw [Finset.mem_singleton, Prod.mk.injEq] at h1
    obtain ⟨h1, rfl⟩ := h1
    exact ⟨qs, ws, h1, hS, ht, rfl⟩
  · rintro ⟨qs, ws, h1, hS, ht, rfl⟩
    exact ⟨qs, ws, 0, by rw [h1]; exact Finset.mem_singleton_self _, hS, ht, rfl⟩

/-- **Lemma 3, bottom-up part.** `Reach(a(t₀, …)) ` is computed from the `Reach(tᵢ)` by the
deterministic rule `reachStep`. -/
theorem reach_node (a : A) (ch : Fin (rank a) → Term A) :
    M.reach (.node a ch) = M.reachStep a fun i => M.reach (ch i) := by
  ext r
  simp only [mem_reach, reachStep, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_runSet_node]
  constructor
  · rintro ⟨w, qs, ws, hS, ht, -⟩
    exact ⟨qs, fun j => ⟨ws j, hS j⟩, ht⟩
  · rintro ⟨qs, hS, ht⟩
    choose ws hws using hS
    exact ⟨_, qs, ws, hws, ht, rfl⟩

/-- **Lemma 3, top-down part.** `Prod(c ∘ e)` is computed from `Prod(c)` and the sets
`Reach` of the other children of `e` by the deterministic rule `prodStep`. -/
theorem prodSet_snoc (c : Ctx A) (e : Step A) :
    M.prodSet (c ++ [e]) = M.prodStep e.a (fun j => M.reach (e.ch j)) (M.prodSet c) e.i := by
  ext r
  simp only [mem_prodSet, prodStep, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_ctxRuns_append, mem_reach]
  constructor
  · rintro ⟨q, w, ⟨p, w₁, w₂, h1, h2, -⟩, hf⟩
    obtain ⟨qs, ws, hi, hS, ht, -⟩ := M.mem_ctxRuns_single.1 h1
    exact ⟨qs, hi, fun j hj => ⟨ws j, hS j hj⟩, p, ⟨q, w₂, h2, hf⟩, ht⟩
  · rintro ⟨qs, hi, hS, p, ⟨q, w₂, h2, hf⟩, ht⟩
    choose ws hws using hS
    have h1 : (p, M.wt e.a qs p + ((∑ j ∈ Finset.univ.erase e.i,
        (if hj : j = e.i then (0 : G) else ws j hj)) + 0)) ∈ M.ctxRuns [e] r :=
      M.mem_ctxRuns_single.2 ⟨qs, fun j => if hj : j = e.i then 0 else ws j hj, hi,
        fun j hj => by simpa [hj] using hws j hj, ht, rfl⟩
    exact ⟨q, _, ⟨p, _, w₂, h1, h2, rfl⟩, hf⟩

/-- `Reach(c ∘ u)` depends on `u` only through `Reach(u)`. -/
theorem reach_cplug_congr (c : Ctx A) {u u' : Term A} (h : M.reach u = M.reach u') :
    M.reach (cplug c u) = M.reach (cplug c u') := by
  ext q
  simp only [mem_reach, mem_runSet_cplug]
  constructor
  · rintro ⟨w, r, w₁, w₂, h1, h2, -⟩
    have hr : r ∈ M.reach u' := h ▸ (M.mem_reach.2 ⟨w₁, h1⟩)
    obtain ⟨w₁', h1'⟩ := M.mem_reach.1 hr
    exact ⟨_, r, w₁', w₂, h1', h2, rfl⟩
  · rintro ⟨w, r, w₁, w₂, h1, h2, -⟩
    have hr : r ∈ M.reach u := h.symm ▸ (M.mem_reach.2 ⟨w₁, h1⟩)
    obtain ⟨w₁', h1'⟩ := M.mem_reach.1 hr
    exact ⟨_, r, w₁', w₂, h1', h2, rfl⟩

end Reach

/-! ### The projective automaton `A_pro` (Lemma 3) -/

section Projective

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommMonoid G] [DecidableEq G]
variable (M : TreeAuto G A Q)

/-- The automaton `A_pro` of Section 3.2 on states `(R, P)`: a transition
`((R₀, P₀), …, a, (R, P))` is present when `R = reachStep a R•` and
`Pᵢ = prodStep a R• P i` for every `i`. Final states are `(R, F)`. Weights are irrelevant
(we use `0 : ℕ`). States are all pairs of subsets; on every accepting run they are pairs
`(Reachable, Productive)`, by `lemma3_exists_run`, `prodSet_nil`, and `prodSet_snoc`. -/
def proAuto : TreeAuto ℕ A (Finset Q × Finset Q) where
  trans a qs q := decide (q.1 = M.reachStep a (fun j => (qs j).1) ∧
    ∀ i, (qs i).2 = M.prodStep a (fun j => (qs j).1) q.2 i)
  wt _ _ _ := 0
  final q := decide (q.2 = M.finals)
  fwt _ := 0

/-- Every run of `A_pro` over `t` reaches a state whose first component is `Reach(t)`. -/
theorem proAuto_run_fst : ∀ {t : Term A} {q : Finset Q × Finset Q},
    (M.proAuto).Run t q → q.1 = M.reach t
  | _, _, .node (a := a) (ch := ch) qs q htr sub => by
    simp only [proAuto, decide_eq_true_eq] at htr
    rw [htr.1, M.reach_node]
    congr 1
    funext j
    exact proAuto_run_fst (sub j)

/-- **Lemma 3, existence.** For every `P` and every term `t` there is a run of `A_pro` over
`t` to `(Reach(t), P)`. -/
theorem lemma3_exists_run : ∀ (t : Term A) (P : Finset Q),
    Nonempty ((M.proAuto).Run t (M.reach t, P))
  | .node a ch, P => by
    have sub : ∀ i, Nonempty ((M.proAuto).Run (ch i)
        (M.reach (ch i), M.prodStep a (fun j => M.reach (ch j)) P i)) :=
      fun i => lemma3_exists_run (ch i) _
    exact ⟨Run.node (fun i => (M.reach (ch i), M.prodStep a (fun j => M.reach (ch j)) P i))
      _ (decide_eq_true ⟨M.reach_node a ch, fun _ => rfl⟩) fun i => (sub i).some⟩

/-- **Lemma 3, uniqueness.** Two runs of `A_pro` over the same term reaching states with the
same second component `P` are equal. -/
theorem lemma3_unique_run (t : Term A) (q₁ q₂ : Finset Q × Finset Q)
    (r₁ : (M.proAuto).Run t q₁) (r₂ : (M.proAuto).Run t q₂) (h : q₁.2 = q₂.2) :
    (⟨q₁, r₁⟩ : Σ q, (M.proAuto).Run t q) = ⟨q₂, r₂⟩ := by
  refine Run.sigma_eq_of_key (M.proAuto) Prod.snd
    (fun a ch P i => M.prodStep a (fun j => M.reach (ch j)) P i) ?_ ?_ t q₁ q₂ r₁ r₂ h
  · intro a ch qs q htr sub i
    have htr' := htr
    simp only [proAuto, decide_eq_true_eq] at htr'
    rw [htr'.2 i]
    congr 1
    funext j
    exact M.proAuto_run_fst (sub j)
  · intro a ch qs q₁ q₂ h₁ h₂ _ hk
    simp only [proAuto, decide_eq_true_eq] at h₁ h₂
    exact Prod.ext (h₁.1.trans h₂.1.symm) hk

end Projective

/-! ## Section 2: Polarity and context runs -/

section Polarity

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommMonoid G] [DecidableEq G]
variable (M : TreeAuto G A Q) (pol : Q → Bool)

/-- Transitions respect the polarity: all states of a transition have the same polarity. This
holds for the disjoint union of a max-plus and a min-plus automaton. -/
def PolResp : Prop :=
  ∀ (a : A) (qs : Fin (rank a) → Q) (q : Q), M.trans a qs q = true → ∀ i, pol (qs i) = pol q

/-- Context runs preserve polarity. -/
theorem pol_ctxRuns (hpol : M.PolResp pol) :
    ∀ (c : Ctx A) {p q : Q} {w : G}, (q, w) ∈ M.ctxRuns c p → pol q = pol p
  | [], p, q, w, h => by
    rw [mem_ctxRuns_nil] at h
    rw [h.1]
  | e :: c, p, q, w, h => by
    have h' : (q, w) ∈ M.ctxRuns ([e] ++ c) p := h
    obtain ⟨r, w₁, w₂, h1, h2, -⟩ := M.mem_ctxRuns_append.1 h'
    obtain ⟨qs, ws, hi, -, ht, -⟩ := M.mem_ctxRuns_single.1 h2
    rw [← pol_ctxRuns hpol c h1, ← hi, hpol _ _ _ ht]

end Polarity

/-! ## Section 3: Refinement with shift (Definition 4, Lemma 5, Facts 6–7, Lemma 8) -/

section Refinement

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (M : TreeAuto G A Q) (pol : Q → Bool)

/-- **Definition 4.** `t` refines `s` for `P` with shift `x`: `Reach(s) = Reach(t)`; every run
over `s` to a max state `p ∈ P` is matched by a run over `t` to `p` with
`weight ≤ weight' + x`; every run over `s` to a min state `q ∈ P` is matched by a run over `t`
to `q` with `weight' + x ≤ weight`. -/
def Refines (P : Finset Q) (s t : Term A) (x : G) : Prop :=
  M.reach s = M.reach t ∧
    ∀ y ∈ M.runSet s, y.1 ∈ P →
      (pol y.1 = true → ∃ z ∈ M.runSet t, z.1 = y.1 ∧ y.2 ≤ z.2 + x) ∧
      (pol y.1 = false → ∃ z ∈ M.runSet t, z.1 = y.1 ∧ z.2 + x ≤ y.2)

instance (P : Finset Q) (s t : Term A) (x : G) : Decidable (M.Refines pol P s t x) := by
  unfold Refines
  infer_instance

variable {M pol}

omit [IsOrderedAddMonoid G] in
/-- The max-plus half of refinement, in pointwise form. -/
theorem Refines.max_run {P : Finset Q} {s t : Term A} {x : G} (h : M.Refines pol P s t x)
    {p : Q} {w : G} (hw : (p, w) ∈ M.runSet s) (hp : p ∈ P) (hpol : pol p = true) :
    ∃ w', (p, w') ∈ M.runSet t ∧ w ≤ w' + x := by
  obtain ⟨⟨p', w'⟩, hz, rfl, hle⟩ := (h.2 (p, w) hw hp).1 hpol
  exact ⟨w', hz, hle⟩

omit [IsOrderedAddMonoid G] in
/-- The min-plus half of refinement, in pointwise form. -/
theorem Refines.min_run {P : Finset Q} {s t : Term A} {x : G} (h : M.Refines pol P s t x)
    {q : Q} {w : G} (hw : (q, w) ∈ M.runSet s) (hq : q ∈ P) (hpol : pol q = false) :
    ∃ w', (q, w') ∈ M.runSet t ∧ w' + x ≤ w := by
  obtain ⟨⟨q', w'⟩, hz, rfl, hle⟩ := (h.2 (q, w) hw hq).2 hpol
  exact ⟨w', hz, hle⟩

omit [IsOrderedAddMonoid G] in
/-- Build a refinement from its pointwise halves. -/
theorem Refines.mk' {P : Finset Q} {s t : Term A} {x : G} (hR : M.reach s = M.reach t)
    (hmax : ∀ p w, (p, w) ∈ M.runSet s → p ∈ P → pol p = true →
      ∃ w', (p, w') ∈ M.runSet t ∧ w ≤ w' + x)
    (hmin : ∀ q w, (q, w) ∈ M.runSet s → q ∈ P → pol q = false →
      ∃ w', (q, w') ∈ M.runSet t ∧ w' + x ≤ w) :
    M.Refines pol P s t x := by
  refine ⟨hR, fun ⟨p, w⟩ hy hp => ⟨fun hpp => ?_, fun hpp => ?_⟩⟩
  · obtain ⟨w', h1, h2⟩ := hmax p w hy hp hpp
    exact ⟨(p, w'), h1, rfl, h2⟩
  · obtain ⟨w', h1, h2⟩ := hmin p w hy hp hpp
    exact ⟨(p, w'), h1, rfl, h2⟩

omit [IsOrderedAddMonoid G] in
/-- **Fact 6 (reflexivity).** `s` refines `s` for every `P` with shift `0`. -/
theorem refines_refl (P : Finset Q) (s : Term A) : M.Refines pol P s s 0 :=
  Refines.mk' rfl (fun _ w h _ _ => ⟨w, h, by rw [add_zero]⟩)
    (fun _ w h _ _ => ⟨w, h, by rw [add_zero]⟩)

/-- **Fact 7 (transitivity).** If `t` refines `s` with shift `x` and `u` refines `t` with
shift `y`, then `u` refines `s` with shift `x + y`. -/
theorem refines_trans {P : Finset Q} {s t u : Term A} {x y : G} (h₁ : M.Refines pol P s t x)
    (h₂ : M.Refines pol P t u y) : M.Refines pol P s u (x + y) := by
  refine Refines.mk' (h₁.1.trans h₂.1) (fun p w hw hp hpp => ?_) (fun q w hw hq hqq => ?_)
  · obtain ⟨w', h1, le1⟩ := h₁.max_run hw hp hpp
    obtain ⟨w'', h2, le2⟩ := h₂.max_run h1 hp hpp
    refine ⟨w'', h2, le1.trans ?_⟩
    calc w' + x ≤ w'' + y + x := add_le_add_left le2 x
      _ = w'' + (x + y) := by rw [add_assoc, add_comm y]
  · obtain ⟨w', h1, le1⟩ := h₁.min_run hw hq hqq
    obtain ⟨w'', h2, le2⟩ := h₂.min_run h1 hq hqq
    refine ⟨w'', h2, le_trans ?_ le1⟩
    calc w'' + (x + y) = w'' + y + x := by rw [add_assoc, add_comm x]
      _ ≤ w' + x := add_le_add_left le2 x

variable (M pol)

/-- **Lemma 5 (max-plus half).** If `t` refines `s` for `Prod(c)` with shift `x`, then every
accepting max-plus run over `c ∘ s` is matched by an accepting run over `c ∘ t` to the same
final state, with `weight ≤ weight' + x`. -/
theorem lemma5_max (hpol : M.PolResp pol) {c : Ctx A} {s t : Term A} {x : G}
    (h : M.Refines pol (M.prodSet c) s t x) {q : Q} {w : G}
    (hw : (q, w) ∈ M.runSet (cplug c s)) (hf : M.final q = true) (hq : pol q = true) :
    ∃ w', (q, w') ∈ M.runSet (cplug c t) ∧ w ≤ w' + x := by
  obtain ⟨r, w₁, w₂, h1, h2, rfl⟩ := M.mem_runSet_cplug.1 hw
  have hr : r ∈ M.prodSet c := M.mem_prodSet.2 ⟨q, w₂, h2, hf⟩
  have hrp : pol r = true := (M.pol_ctxRuns pol hpol c h2) ▸ hq
  obtain ⟨w₁', h1', le⟩ := h.max_run h1 hr hrp
  refine ⟨w₂ + w₁', M.glue h1' h2, ?_⟩
  calc w₂ + w₁ ≤ w₂ + (w₁' + x) := add_le_add_right le w₂
    _ = w₂ + w₁' + x := (add_assoc _ _ _).symm

/-- **Lemma 5 (min-plus half).** Symmetric to `lemma5_max`. -/
theorem lemma5_min (hpol : M.PolResp pol) {c : Ctx A} {s t : Term A} {x : G}
    (h : M.Refines pol (M.prodSet c) s t x) {q : Q} {w : G}
    (hw : (q, w) ∈ M.runSet (cplug c s)) (hf : M.final q = true) (hq : pol q = false) :
    ∃ w', (q, w') ∈ M.runSet (cplug c t) ∧ w' + x ≤ w := by
  obtain ⟨r, w₁, w₂, h1, h2, rfl⟩ := M.mem_runSet_cplug.1 hw
  have hr : r ∈ M.prodSet c := M.mem_prodSet.2 ⟨q, w₂, h2, hf⟩
  have hrp : pol r = false := (M.pol_ctxRuns pol hpol c h2) ▸ hq
  obtain ⟨w₁', h1', le⟩ := h.min_run h1 hr hrp
  refine ⟨w₂ + w₁', M.glue h1' h2, ?_⟩
  calc w₂ + w₁' + x = w₂ + (w₁' + x) := add_assoc _ _ _
    _ ≤ w₂ + w₁ := add_le_add_right le w₂

/-- **Lemma 8 (refinement with shift is a congruence).** If for every child `i` the term `tᵢ`
refines `sᵢ` for `Pᵢ = prodStep a Reach(t•) P i` with shift `xᵢ`, then `a(t₀, …)` refines
`a(s₀, …)` for `P` with shift `∑ xᵢ`. (The paper swaps the roles of `s` and `t` and of the
two components of `A_pro` states in the statement; this is the corrected form.) -/
theorem lemma8_refines_node (hpol : M.PolResp pol) {a : A} {ss ts : Fin (rank a) → Term A}
    {P : Finset Q} {xs : Fin (rank a) → G}
    (h : ∀ i, M.Refines pol (M.prodStep a (fun j => M.reach (ts j)) P i) (ss i) (ts i) (xs i)) :
    M.Refines pol P (.node a ss) (.node a ts) (∑ i, xs i) := by
  have hR : M.reach (.node a ss) = M.reach (.node a ts) := by
    rw [M.reach_node, M.reach_node]
    congr 1
    funext i
    exact (h i).1
  have hmem : ∀ (qs : Fin (rank a) → Q) (ws : Fin (rank a) → G) (p : Q),
      (∀ i, (qs i, ws i) ∈ M.runSet (ss i)) → M.trans a qs p = true → p ∈ P →
        ∀ i, qs i ∈ M.prodStep a (fun j => M.reach (ts j)) P i := by
    intro qs ws p hS ht hp i
    simp only [prodStep, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨qs, rfl, fun j _ => (h j).1 ▸ M.mem_reach.2 ⟨ws j, hS j⟩, p, hp, ht⟩
  refine Refines.mk' hR (fun p w hw hp hpp => ?_) (fun p w hw hp hpp => ?_)
  · obtain ⟨qs, ws, hS, ht, rfl⟩ := M.mem_runSet_node.1 hw
    have hc : ∀ i, ∃ w', (qs i, w') ∈ M.runSet (ts i) ∧ ws i ≤ w' + xs i := fun i =>
      (h i).max_run (hS i) (hmem qs ws p hS ht hp i) ((hpol a qs p ht i).trans hpp)
    choose ws' hws' hle using hc
    refine ⟨M.wt a qs p + ∑ i, ws' i, M.mem_runSet_node.2 ⟨qs, ws', hws', ht, rfl⟩, ?_⟩
    calc M.wt a qs p + ∑ i, ws i ≤ M.wt a qs p + ∑ i, (ws' i + xs i) :=
          add_le_add_right (sum_le_sum_univ hle) _
      _ = M.wt a qs p + ∑ i, ws' i + ∑ i, xs i := by rw [Finset.sum_add_distrib, add_assoc]
  · obtain ⟨qs, ws, hS, ht, rfl⟩ := M.mem_runSet_node.1 hw
    have hc : ∀ i, ∃ w', (qs i, w') ∈ M.runSet (ts i) ∧ w' + xs i ≤ ws i := fun i =>
      (h i).min_run (hS i) (hmem qs ws p hS ht hp i) ((hpol a qs p ht i).trans hpp)
    choose ws' hws' hle using hc
    refine ⟨M.wt a qs p + ∑ i, ws' i, M.mem_runSet_node.2 ⟨qs, ws', hws', ht, rfl⟩, ?_⟩
    calc M.wt a qs p + ∑ i, ws' i + ∑ i, xs i = M.wt a qs p + ∑ i, (ws' i + xs i) := by
          rw [Finset.sum_add_distrib, add_assoc]
      _ ≤ M.wt a qs p + ∑ i, ws i := add_le_add_right (sum_le_sum_univ hle) _

end Refinement

/-! ## Section 4: The pumping lemma (Lemma 9 and Claim 10) -/

section Pumping

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (M : TreeAuto G A Q) (pol : Q → Bool)

/-- The separation hypothesis `⟦A_max⟧ ≤ ⟦A_min⟧` for a polarized automaton: on every term,
the weight of every accepting run to a max state is at most the weight of every accepting run
to a min state. -/
def PolSep : Prop :=
  ∀ (t : Term A) (p q : Q) (w₁ w₂ : G), (p, w₁) ∈ M.runSet t → (q, w₂) ∈ M.runSet t →
    M.final p = true → M.final q = true → pol p = true → pol q = false →
      w₁ + M.fwt p ≤ w₂ + M.fwt q

/-- The context `m ∘ ⋯ ∘ m` (`n` times). -/
def ctxPow (m : Ctx A) (n : ℕ) : Ctx A := (List.replicate n m).flatten

omit [IsOrderedAddMonoid G] in
/-- A loop over `m` from `p` to `p` of weight `w` iterates to a loop over `mⁿ` of weight
`n • w`. -/
theorem ctxRuns_pow {m : Ctx A} {p : Q} {w : G} (h : (p, w) ∈ M.ctxRuns m p) :
    ∀ n : ℕ, (p, n • w) ∈ M.ctxRuns (ctxPow m n) p
  | 0 => by
    rw [zero_nsmul]
    exact M.nil_mem_ctxRuns p
  | n + 1 => by
    have e : ctxPow m (n + 1) = ctxPow m n ++ m := by
      simp [ctxPow, List.replicate_succ', List.flatten_append]
    rw [e, succ_nsmul]
    exact M.compose h (ctxRuns_pow h n)

/-- **Claim 10.** Let `P` be productive and `R` reachable. For max states `p` and min states
`q` in `P ∩ R`, every loop over a context `m` at `p` weighs at most every loop over `m` at
`q`. The proof pumps the loops `n` times inside a context realizing `P` above a term realizing
`R`, and uses the Archimedean property where the paper lets `n` tend to infinity. -/
theorem claim10 [IsArchimedeanOrderedAddGroup G] (hpol : M.PolResp pol) (hsep : M.PolSep pol)
    {P R : Finset Q} (hP : M.IsProductive P) (hR : M.IsReachable R) (m : Ctx A) {p q : Q}
    {w₁ w₂ : G} (hp : p ∈ P) (hpR : p ∈ R) (hq : q ∈ P) (hqR : q ∈ R) (hpp : pol p = true)
    (hqq : pol q = false) (h₁ : (p, w₁) ∈ M.ctxRuns m p) (h₂ : (q, w₂) ∈ M.ctxRuns m q) :
    w₁ ≤ w₂ := by
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨t, rfl⟩ := hR
  obtain ⟨f, a₁, hf, hff⟩ := M.mem_prodSet.1 hp
  obtain ⟨g, a₂, hg, hgf⟩ := M.mem_prodSet.1 hq
  obtain ⟨b₁, hb₁⟩ := M.mem_reach.1 hpR
  obtain ⟨b₂, hb₂⟩ := M.mem_reach.1 hqR
  have hfp : pol f = true := (M.pol_ctxRuns pol hpol c hf).trans hpp
  have hgp : pol g = false := (M.pol_ctxRuns pol hpol c hg).trans hqq
  by_contra hlt
  rw [not_le] at hlt
  set X := a₁ + b₁ + M.fwt f
  set Y := a₂ + b₂ + M.fwt g
  have key : ∀ n : ℕ, X + n • w₁ ≤ Y + n • w₂ := by
    intro n
    have r₁ := M.glue (M.glue hb₁ (M.ctxRuns_pow h₁ n)) hf
    have r₂ := M.glue (M.glue hb₂ (M.ctxRuns_pow h₂ n)) hg
    have := hsep _ f g _ _ r₁ r₂ hff hgf hfp hgp
    calc X + n • w₁ = a₁ + (n • w₁ + b₁) + M.fwt f := by
          simp only [X, add_assoc, add_comm, add_left_comm]
      _ ≤ a₂ + (n • w₂ + b₂) + M.fwt g := this
      _ = Y + n • w₂ := by simp only [Y, add_assoc, add_comm, add_left_comm]
  obtain ⟨n, hn⟩ := IsArchimedeanOrderedAddGroup.arch (Y - X) (sub_pos.2 hlt)
  have h1 := sub_le_sub_right (key n) (X + n • w₂)
  rw [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub, ← nsmul_sub] at h1
  exact absurd h1 (not_le.2 hn)

/-- **Lemma 9.** Let `P` be productive, `R` reachable, and `m` a context. There is a shift `x`
above the weights of all loops over `m` at max states of `P ∩ R` and below the weights of all
loops over `m` at min states of `P ∩ R`. The shift is the maximum of a finite set (or the
minimum of another, or `0`), so it lies in `G` without any completeness assumption. -/
theorem lemma9 [IsArchimedeanOrderedAddGroup G] (hpol : M.PolResp pol) (hsep : M.PolSep pol)
    {P R : Finset Q} (hP : M.IsProductive P) (hR : M.IsReachable R) (m : Ctx A) :
    ∃ x : G, (∀ p ∈ P, p ∈ R → pol p = true → ∀ w, (p, w) ∈ M.ctxRuns m p → w ≤ x) ∧
      (∀ q ∈ P, q ∈ R → pol q = false → ∀ w, (q, w) ∈ M.ctxRuns m q → x ≤ w) := by
  classical
  let loops : Bool → Finset G := fun b =>
    ((P ∩ R).filter fun p => pol p = b).biUnion fun p =>
      ((M.ctxRuns m p).filter fun y => y.1 = p).image Prod.snd
  have mem_loops : ∀ b w, w ∈ loops b ↔
      ∃ p, p ∈ P ∧ p ∈ R ∧ pol p = b ∧ (p, w) ∈ M.ctxRuns m p := by
    intro b w
    simp only [loops, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_inter,
      Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨⟨hp, hr⟩, hb⟩, ⟨q, w'⟩, ⟨h, hq⟩, rfl⟩
      simp only at hq
      subst hq
      exact ⟨q, hp, hr, hb, h⟩
    · rintro ⟨p, hp, hr, hb, h⟩
      exact ⟨p, ⟨⟨hp, hr⟩, hb⟩, (p, w), ⟨h, rfl⟩, rfl⟩
  have hYZ : ∀ y ∈ loops true, ∀ z ∈ loops false, y ≤ z := by
    intro y hy z hz
    obtain ⟨p, hp, hpR, hpp, h1⟩ := (mem_loops _ _).1 hy
    obtain ⟨q, hq, hqR, hqq, h2⟩ := (mem_loops _ _).1 hz
    exact M.claim10 pol hpol hsep hP hR m hp hpR hq hqR hpp hqq h1 h2
  by_cases hY : (loops true).Nonempty
  · refine ⟨(loops true).max' hY, fun p hp hpR hpp w hw => ?_, fun q hq hqR hqq w hw => ?_⟩
    · exact Finset.le_max' _ _ ((mem_loops _ _).2 ⟨p, hp, hpR, hpp, hw⟩)
    · exact hYZ _ (Finset.max'_mem _ hY) _ ((mem_loops _ _).2 ⟨q, hq, hqR, hqq, hw⟩)
  · by_cases hZ : (loops false).Nonempty
    · refine ⟨(loops false).min' hZ, fun p hp hpR hpp w hw => ?_,
        fun q hq hqR hqq w hw => ?_⟩
      · exact absurd ⟨w, (mem_loops _ _).2 ⟨p, hp, hpR, hpp, hw⟩⟩ hY
      · exact Finset.min'_le _ _ ((mem_loops _ _).2 ⟨q, hq, hqR, hqq, hw⟩)
    · refine ⟨0, fun p hp hpR hpp w hw => ?_, fun q hq hqR hqq w hw => ?_⟩
      · exact absurd ⟨w, (mem_loops _ _).2 ⟨p, hp, hpR, hpp, hw⟩⟩ hY
      · exact absurd ⟨w, (mem_loops _ _).2 ⟨q, hq, hqR, hqq, hw⟩⟩ hZ

end Pumping

/-! ## Section 5: Shortening terms (Lemma 11 and Corollary 12) -/

section Shortening

variable {G A Q : Type} [RankedAlphabet A] [Fintype Q] [DecidableEq Q]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable (M : TreeAuto G A Q) (pol : Q → Bool)

omit [IsOrderedAddMonoid G] in
/-- **Cutting a run along a branch.** A run over `es ∘ b` to `q` of weight `W` induces a state
`st j` at every position `j` along the branch `es`, with `st 0 = q`, such that for all
`i ≤ j` the run decomposes consistently into a run over the subterm at `j`, a run over the
piece of `es` between `i` and `j`, and a run over the top `i` levels. -/
theorem chain_exists : ∀ (es : Ctx A) (b : Term A) (q : Q) (W : G),
    (q, W) ∈ M.runSet (cplug es b) →
      ∃ st : ℕ → Q, st 0 = q ∧ ∀ i j, i ≤ j → j ≤ es.length →
        ∃ a v u, (st j, a) ∈ M.runSet (cplug (es.drop j) b) ∧
          (st i, v) ∈ M.ctxRuns ((es.drop i).take (j - i)) (st j) ∧
          (q, u) ∈ M.ctxRuns (es.take i) (st i) ∧ W = u + (v + a)
  | [], b, q, W, h => by
    refine ⟨fun _ => q, rfl, fun i j hij hj => ?_⟩
    have hj0 : j = 0 := Nat.le_zero.1 hj
    have hi0 : i = 0 := Nat.le_zero.1 (hj0 ▸ hij)
    subst hj0 hi0
    exact ⟨W, 0, 0, h, M.nil_mem_ctxRuns q, M.nil_mem_ctxRuns q, by rw [zero_add, zero_add]⟩
  | e :: es, b, q, W, h => by
    have h' : (q, W) ∈ M.runSet (cplug [e] (cplug es b)) := h
    obtain ⟨r, w₁, w₂, h1, h2, hW⟩ := M.mem_runSet_cplug.1 h'
    obtain ⟨st', hst0, hst⟩ := chain_exists es b r w₁ h1
    refine ⟨fun n => Nat.casesOn n q st', rfl, fun i j hij hj => ?_⟩
    cases j with
    | zero =>
      have hi0 : i = 0 := Nat.le_zero.1 hij
      subst hi0
      exact ⟨W, 0, 0, h, M.nil_mem_ctxRuns q, M.nil_mem_ctxRuns q, by rw [zero_add, zero_add]⟩
    | succ j =>
      have hj' : j ≤ es.length := by simpa using hj
      cases i with
      | zero =>
        obtain ⟨a, v, u, ha, hv, hu, hw⟩ := hst 0 j (Nat.zero_le _) hj'
        simp only [List.take_zero, List.drop_zero, Nat.sub_zero] at hu hv
        rw [mem_ctxRuns_nil] at hu
        obtain ⟨-, rfl⟩ := hu
        rw [hst0] at hv
        refine ⟨a, w₂ + v, 0, ha, ?_, M.nil_mem_ctxRuns q, ?_⟩
        · have := M.compose hv h2
          simpa using this
        · rw [hW, hw, zero_add, zero_add, add_assoc]
      | succ i =>
        have hij' : i ≤ j := Nat.succ_le_succ_iff.1 hij
        obtain ⟨a, v, u, ha, hv, hu, hw⟩ := hst i j hij' hj'
        refine ⟨a, v, w₂ + u, ha, ?_, ?_, ?_⟩
        · simpa [Nat.add_sub_add_right] using hv
        · have := M.compose hu h2
          simpa using this
        · rw [hW, hw, add_assoc]

/-- The pumping constant `k = |Finset Q × (Q → Q)| = 2^|Q| · |Q|^|Q|`: a branch longer than
`k` has two positions with the same reachable set and the same states of all chosen
optimal runs. -/
def pumpK (Q : Type) [Fintype Q] [DecidableEq Q] : ℕ := Fintype.card (Finset Q × (Q → Q))

/-- The pumping constant factors as `2^|Q|` times the number of maps `Q → Q`. -/
theorem pumpK_eq : pumpK Q = 2 ^ Fintype.card Q * Fintype.card (Q → Q) := by
  rw [pumpK, Fintype.card_prod, Fintype.card_finset]

omit [IsOrderedAddMonoid G] in
/-- Optimal runs exist: for every state `p` reachable in `s` there is a run over `s` to `p`
of maximal weight (if `p` is a max state) or minimal weight (if `p` is a min state). -/
theorem exists_opt_run {s : Term A} {p : Q} (hp : p ∈ M.reach s) :
    ∃ W, (p, W) ∈ M.runSet s ∧ (pol p = true → ∀ w, (p, w) ∈ M.runSet s → w ≤ W) ∧
      (pol p = false → ∀ w, (p, w) ∈ M.runSet s → W ≤ w) := by
  classical
  let S := ((M.runSet s).filter fun y => y.1 = p).image Prod.snd
  have memS : ∀ w, w ∈ S ↔ (p, w) ∈ M.runSet s := by
    intro w
    simp only [S, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨q, w'⟩, ⟨h, hq⟩, rfl⟩
      simp only at hq
      subst hq
      exact h
    · intro h
      exact ⟨(p, w), ⟨h, rfl⟩, rfl⟩
  obtain ⟨w₀, h₀⟩ := M.mem_reach.1 hp
  have hne : S.Nonempty := ⟨w₀, (memS w₀).2 h₀⟩
  cases hpp : pol p
  · exact ⟨S.min' hne, (memS _).1 (Finset.min'_mem _ _), fun h => absurd h (by simp),
      fun _ w hw => Finset.min'_le _ _ ((memS w).2 hw)⟩
  · exact ⟨S.max' hne, (memS _).1 (Finset.max'_mem _ _),
      fun _ w hw => Finset.le_max' _ _ ((memS w).2 hw), fun h => absurd h (by simp)⟩

/-- **Lemma 11 (repaired).** Let `P₀` be productive (the paper writes `P₀ ∈ Reachable`, which
does not provide the context `d` used in its proof). Every term `s` of height greater than
`pumpK Q` is refined for `P₀`, with some shift, by a strictly smaller term. The proof takes
optimal runs only to the states of `P₀` that are reachable in `s` (the paper takes one to
every `p ∈ P₀`, which need not exist), cuts them consistently along a longest branch
(`chain_exists`), finds two positions with the same reachable set and the same run states by
the pigeonhole principle, and removes the piece in between. -/
theorem lemma11 [IsArchimedeanOrderedAddGroup G] (hpol : M.PolResp pol) (hsep : M.PolSep pol)
    {P₀ : Finset Q} (hP₀ : M.IsProductive P₀) {s : Term A} (hs : pumpK Q < s.height) :
    ∃ (t : Term A) (x : G), M.Refines pol P₀ s t x ∧ t.size < s.size := by
  classical
  obtain ⟨d, rfl⟩ := hP₀
  obtain ⟨es, b, hes, hlen⟩ := exists_deep_path s
  subst hes
  have hch : ∀ p, p ∈ M.reach (cplug es b) → ∃ W : G, ∃ st : ℕ → Q,
      ((p, W) ∈ M.runSet (cplug es b) ∧
        (pol p = true → ∀ w, (p, w) ∈ M.runSet (cplug es b) → w ≤ W) ∧
        (pol p = false → ∀ w, (p, w) ∈ M.runSet (cplug es b) → W ≤ w)) ∧
      st 0 = p ∧ ∀ i j, i ≤ j → j ≤ es.length →
        ∃ a v u, (st j, a) ∈ M.runSet (cplug (es.drop j) b) ∧
          (st i, v) ∈ M.ctxRuns ((es.drop i).take (j - i)) (st j) ∧
          (p, u) ∈ M.ctxRuns (es.take i) (st i) ∧ W = u + (v + a) := by
    intro p hp
    obtain ⟨W, hW, hmax, hmin⟩ := M.exists_opt_run pol hp
    obtain ⟨st, hst0, hst⟩ := M.chain_exists es b p W hW
    exact ⟨W, st, ⟨hW, hmax, hmin⟩, hst0, hst⟩
  choose Wf stf hopt _ hchain using hch
  let color : Fin (es.length + 1) → Finset Q × (Q → Q) := fun j =>
    (M.reach (cplug (es.drop j) b),
      fun p => if h : p ∈ M.reach (cplug es b) then stf p h j else p)
  have hcard : (Finset.univ : Finset (Finset Q × (Q → Q))).card <
      (Finset.univ : Finset (Fin (es.length + 1))).card := by
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin]
    change pumpK Q < es.length + 1
    omega
  obtain ⟨j₁, -, j₂, -, hne, hcol⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := color)
      (fun _ _ => Finset.mem_univ _)
  -- Order the two positions.
  have hord : ∃ i j : ℕ, i < j ∧ j ≤ es.length ∧
      M.reach (cplug (es.drop i) b) = M.reach (cplug (es.drop j) b) ∧
      ∀ p (h : p ∈ M.reach (cplug es b)), stf p h i = stf p h j := by
    have hval : (j₁ : ℕ) ≠ j₂ := fun e => hne (Fin.ext e)
    have h1 := congrArg Prod.fst hcol
    have h2 := congrArg Prod.snd hcol
    have hst : ∀ p (h : p ∈ M.reach (cplug es b)), stf p h j₁ = stf p h j₂ := by
      intro p h
      have := congrFun h2 p
      simpa [color, h] using this
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact ⟨j₁, j₂, hlt, Nat.lt_succ_iff.1 j₂.2, h1, hst⟩
    · exact ⟨j₂, j₁, hgt, Nat.lt_succ_iff.1 j₁.2, h1.symm, fun p h => (hst p h).symm⟩
  obtain ⟨i, j, hij, hjl, hreach, hstij⟩ := hord
  set c : Ctx A := es.take i
  set m : Ctx A := (es.drop i).take (j - i)
  set s' : Term A := cplug (es.drop j) b
  have hdrop : cplug (es.drop i) b = cplug m s' := by
    have e1 : es.drop i = m ++ (es.drop i).drop (j - i) := (List.take_append_drop _ _).symm
    have e2 : (es.drop i).drop (j - i) = es.drop j := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e1, cplug_append, e2]
  have hdec : cplug es b = cplug c (cplug m s') := by
    rw [← hdrop, ← cplug_append, List.take_append_drop]
  have hm : m ≠ [] := by
    apply List.ne_nil_of_length_pos
    simp only [m, List.length_take, List.length_drop]
    omega
  obtain ⟨x, hxmax, hxmin⟩ := M.lemma9 pol hpol hsep ⟨d ++ c, rfl⟩ ⟨s', rfl⟩ m
  refine ⟨cplug c s', x, ?_, ?_⟩
  · -- the refinement
    have hR : M.reach (cplug es b) = M.reach (cplug c s') := by
      rw [hdec]
      exact M.reach_cplug_congr c (by rw [← hdrop]; exact hreach)
    -- the common decomposition for a reachable state
    have hpiece : ∀ p (hp : p ∈ M.reach (cplug es b)), p ∈ M.prodSet d →
        ∃ q a v u, (q, a) ∈ M.runSet s' ∧ (q, v) ∈ M.ctxRuns m q ∧
          (p, u) ∈ M.ctxRuns c q ∧ Wf p hp = u + (v + a) ∧ q ∈ M.prodSet (d ++ c) ∧
            q ∈ M.reach s' ∧ pol q = pol p := by
      intro p hp hpd
      obtain ⟨a, v, u, ha, hv, hu, hW⟩ := hchain p hp i j hij.le hjl
      rw [hstij p hp] at hv hu
      refine ⟨stf p hp j, a, v, u, ha, hv, hu, hW, ?_, M.mem_reach.2 ⟨a, ha⟩,
        (M.pol_ctxRuns pol hpol c hu).symm⟩
      obtain ⟨f, a₀, hf, hff⟩ := M.mem_prodSet.1 hpd
      exact M.mem_prodSet.2 ⟨f, a₀ + u, M.compose hu hf, hff⟩
    refine Refines.mk' hR (fun p w hw hpd hpp => ?_) (fun p w hw hpd hpp => ?_)
    · have hp : p ∈ M.reach (cplug es b) := M.mem_reach.2 ⟨w, hw⟩
      obtain ⟨q, a, v, u, ha, hv, hu, hW, hqP, hqR, hqp⟩ := hpiece p hp hpd
      refine ⟨u + a, M.glue ha hu, ?_⟩
      have hvx : v ≤ x := hxmax q hqP hqR (hqp.trans hpp) v hv
      calc w ≤ Wf p hp := (hopt p hp).2.1 hpp w hw
        _ = u + (v + a) := hW
        _ ≤ u + (x + a) := add_le_add_right (add_le_add_left hvx a) u
        _ = u + a + x := by rw [add_comm x, add_assoc]
    · have hp : p ∈ M.reach (cplug es b) := M.mem_reach.2 ⟨w, hw⟩
      obtain ⟨q, a, v, u, ha, hv, hu, hW, hqP, hqR, hqp⟩ := hpiece p hp hpd
      refine ⟨u + a, M.glue ha hu, ?_⟩
      have hvx : x ≤ v := hxmin q hqP hqR (hqp.trans hpp) v hv
      calc u + a + x = u + (x + a) := by rw [add_comm x, add_assoc]
        _ ≤ u + (v + a) := add_le_add_right (add_le_add_left hvx a) u
        _ = Wf p hp := hW.symm
        _ ≤ w := (hopt p hp).2.2 hpp w hw
  · rw [hdec]
    exact size_cplug_lt c (size_lt_cplug hm s')

/-- **Corollary 12.** For every productive `P` and every term `s` there is a term `t` of
height at most `pumpK Q` that refines `s` for `P` with some shift. The proof iterates
`lemma11` by well-founded induction on the size of the term (the size decreases; the height
need not). -/
theorem cor12 [IsArchimedeanOrderedAddGroup G] (hpol : M.PolResp pol) (hsep : M.PolSep pol)
    {P : Finset Q} (hP : M.IsProductive P) (s : Term A) :
    ∃ (t : Term A) (x : G), t.height ≤ pumpK Q ∧ M.Refines pol P s t x := by
  suffices h : ∀ n (s : Term A), s.size = n →
      ∃ (t : Term A) (x : G), t.height ≤ pumpK Q ∧ M.Refines pol P s t x from h _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    by_cases hk : s.height ≤ pumpK Q
    · exact ⟨s, 0, hk, refines_refl P s⟩
    · obtain ⟨t₁, x₁, h₁, hsz⟩ := M.lemma11 pol hpol hsep hP (Nat.lt_of_not_le hk)
      obtain ⟨t₂, x₂, hk₂, h₂⟩ := ih t₁.size (hs ▸ hsz) t₁ rfl
      exact ⟨t₂, x₁ + x₂, hk₂, refines_trans h₁ h₂⟩

end Shortening

end TreeAuto

/-! ## Section 6: Lemma 9 needs the Archimedean property -/

/-- The lexicographically ordered group `ℤ ×ₗ ℤ`: pairs compared first on `hi`, then on
`lo`. It is a linearly ordered abelian group that is not Archimedean. -/
@[ext] structure LexZZ where
  -- The dominant coordinate.
  hi : ℤ
  -- The secondary coordinate.
  lo : ℤ
  deriving DecidableEq

namespace LexZZ

instance : Add LexZZ := ⟨fun x y => ⟨x.hi + y.hi, x.lo + y.lo⟩⟩
instance : Zero LexZZ := ⟨⟨0, 0⟩⟩
instance : Neg LexZZ := ⟨fun x => ⟨-x.hi, -x.lo⟩⟩
instance : Sub LexZZ := ⟨fun x y => ⟨x.hi - y.hi, x.lo - y.lo⟩⟩
instance : SMul ℕ LexZZ := ⟨fun n x => ⟨n • x.hi, n • x.lo⟩⟩
instance : SMul ℤ LexZZ := ⟨fun n x => ⟨n • x.hi, n • x.lo⟩⟩

/-- The underlying pair. -/
def toProd (x : LexZZ) : ℤ × ℤ := (x.hi, x.lo)

/-- `toProd` is injective. -/
theorem toProd_injective : Function.Injective toProd := fun x y h => by
  cases x
  cases y
  cases h
  rfl

instance : AddCommGroup LexZZ :=
  Function.Injective.addCommGroup toProd toProd_injective rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- `hi` of a sum. -/
@[simp] theorem add_hi (x y : LexZZ) : (x + y).hi = x.hi + y.hi := rfl
/-- `lo` of a sum. -/
@[simp] theorem add_lo (x y : LexZZ) : (x + y).lo = x.lo + y.lo := rfl
/-- `hi` of zero. -/
@[simp] theorem zero_hi : (0 : LexZZ).hi = 0 := rfl
/-- `lo` of zero. -/
@[simp] theorem zero_lo : (0 : LexZZ).lo = 0 := rfl
/-- `hi` of a multiple. -/
@[simp] theorem nsmul_hi (n : ℕ) (x : LexZZ) : (n • x).hi = n • x.hi := rfl

instance : LE LexZZ := ⟨fun x y => x.hi < y.hi ∨ (x.hi = y.hi ∧ x.lo ≤ y.lo)⟩
instance : LT LexZZ := ⟨fun x y => x ≤ y ∧ ¬ y ≤ x⟩

/-- The lexicographic order. -/
theorem le_def {x y : LexZZ} : x ≤ y ↔ x.hi < y.hi ∨ (x.hi = y.hi ∧ x.lo ≤ y.lo) := Iff.rfl

/-- Decidability of the lexicographic order. -/
instance decLE : DecidableRel (α := LexZZ) (· ≤ ·) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance : LinearOrder LexZZ where
  le_refl x := Or.inr ⟨rfl, le_rfl⟩
  le_trans x y z := by
    simp only [le_def]
    omega
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by
    simp only [le_def]
    intro h1 h2
    ext <;> omega
  le_total x y := by
    simp only [le_def]
    omega
  toDecidableLE := decLE
  toDecidableEq := instDecidableEqLexZZ

instance : IsOrderedAddMonoid LexZZ where
  add_le_add_left a b h c := by
    simp only [le_def, add_hi, add_lo] at h ⊢
    omega

/-- `ℤ ×ₗ ℤ` is not Archimedean: no multiple of `(0, 1)` exceeds `(1, 0)`. -/
theorem not_archimedean : ¬ IsArchimedeanOrderedAddGroup LexZZ := by
  intro h
  have hpos : (0 : LexZZ) < ⟨0, 1⟩ := by
    refine ⟨Or.inr ⟨rfl, by decide⟩, ?_⟩
    simp only [le_def, zero_hi, zero_lo]
    omega
  obtain ⟨n, hn⟩ := h.arch ⟨1, 0⟩ hpos
  have h1 := hn.1
  simp only [le_def, nsmul_hi, nsmul_zero] at h1
  omega

end LexZZ

/-- A two-letter word alphabet: a constant `e` and a unary letter `a`. -/
inductive UnaryAlpha : Type where
  -- The constant (rank `0`).
  | e
  -- The unary letter (rank `1`).
  | a
  deriving DecidableEq

instance : RankedAlphabet UnaryAlpha := ⟨fun | .e => 0 | .a => 1⟩

/-- Transition weights of `lexAuto`: the max state `true` gains `(0, 1)` per `a`, the min
state `false` starts at `(1, 0)` and gains nothing. -/
def lexWt : UnaryAlpha → Bool → LexZZ
  | .e, true => 0
  | .a, true => ⟨0, 1⟩
  | .e, false => ⟨1, 0⟩
  | .a, false => 0

/-- A polarized automaton over `ℤ ×ₗ ℤ` with one max state (`true`) and one min state
(`false`). On `aⁿ(e)` the max run weighs `(0, n)` and the min run weighs `(1, 0)`. -/
def lexAuto : TreeAuto LexZZ UnaryAlpha Bool where
  trans _ qs q := decide (∀ i, qs i = q)
  wt l _ q := lexWt l q
  final _ := true
  fwt _ := 0

/-- The leaf `e`. -/
def leafE : Term UnaryAlpha := .node .e fun i => i.elim0

/-- The one-level context `a(□)`. -/
def ctxA : Ctx UnaryAlpha := [⟨.a, (⟨0, Nat.one_pos⟩ : Fin 1), fun _ => leafE⟩]

/-- Runs of `lexAuto`: max runs have `hi = 0`, min runs weigh exactly `(1, 0)`. -/
theorem lexAuto_runs : ∀ (t : Term UnaryAlpha) (w : LexZZ),
    ((true, w) ∈ lexAuto.runSet t → w.hi = 0) ∧ ((false, w) ∈ lexAuto.runSet t → w = ⟨1, 0⟩)
  | .node .e ch, w => by
    simp only [TreeAuto.mem_runSet_node]
    have hsum : ∀ ws : Fin (rank UnaryAlpha.e) → LexZZ, ∑ i, ws i = 0 :=
      fun ws => Finset.sum_eq_zero fun i _ => i.elim0
    constructor
    · rintro ⟨qs, ws, -, -, rfl⟩
      rw [hsum]
      simp [lexAuto, lexWt]
    · rintro ⟨qs, ws, -, -, rfl⟩
      rw [hsum]
      simp [lexAuto, lexWt]
  | .node .a ch, w => by
    simp only [TreeAuto.mem_runSet_node]
    have hsum : ∀ ws : Fin (rank UnaryAlpha.a) → LexZZ, ∑ i, ws i = ws ⟨0, Nat.one_pos⟩ :=
      fun ws => Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
        fun j _ hj => absurd (Subsingleton.elim (α := Fin 1) j _) hj
    constructor
    · rintro ⟨qs, ws, hS, ht, rfl⟩
      have hq : qs ⟨0, Nat.one_pos⟩ = true := of_decide_eq_true ht ⟨0, Nat.one_pos⟩
      have := (lexAuto_runs (ch ⟨0, Nat.one_pos⟩) (ws ⟨0, Nat.one_pos⟩)).1
        (hq ▸ hS ⟨0, Nat.one_pos⟩)
      rw [hsum]
      simpa [lexAuto, lexWt] using this
    · rintro ⟨qs, ws, hS, ht, rfl⟩
      have hq : qs ⟨0, Nat.one_pos⟩ = false := of_decide_eq_true ht ⟨0, Nat.one_pos⟩
      have := (lexAuto_runs (ch ⟨0, Nat.one_pos⟩) (ws ⟨0, Nat.one_pos⟩)).2
        (hq ▸ hS ⟨0, Nat.one_pos⟩)
      rw [hsum, this]
      simp [lexAuto, lexWt]

/-- **Negative control for Lemma 9 / Claim 10.** Over the non-Archimedean group `ℤ ×ₗ ℤ`,
`lexAuto` respects polarity and satisfies the separation hypothesis (`(0, n) ≤ (1, 0)` for
all `n`), yet for `P = Prod(□)`, `R = Reach(e)` and `m = a(□)` the max loop weighs `(0, 1)`
and the min loop weighs `(0, 0)`, so no shift `x` as in Lemma 9 exists. Archimedeanity is
therefore needed in Lemma 9 (the paper's conclusion lists it as an assumption). -/
theorem lemma9_fails_lex :
    ¬ IsArchimedeanOrderedAddGroup LexZZ ∧ lexAuto.PolResp id ∧ lexAuto.PolSep id ∧
      lexAuto.IsProductive (lexAuto.prodSet []) ∧ lexAuto.IsReachable (lexAuto.reach leafE) ∧
      ¬ ∃ x : LexZZ,
        (∀ p ∈ lexAuto.prodSet [], p ∈ lexAuto.reach leafE → id p = true →
          ∀ w, (p, w) ∈ lexAuto.ctxRuns ctxA p → w ≤ x) ∧
        (∀ q ∈ lexAuto.prodSet [], q ∈ lexAuto.reach leafE → id q = false →
          ∀ w, (q, w) ∈ lexAuto.ctxRuns ctxA q → x ≤ w) := by
  have hP : ∀ b : Bool, b ∈ lexAuto.prodSet [] := fun b =>
    lexAuto.mem_prodSet.2 ⟨b, 0, lexAuto.nil_mem_ctxRuns b, rfl⟩
  have hR : ∀ b : Bool, b ∈ lexAuto.reach leafE := fun b =>
    lexAuto.mem_reach.2 ⟨_, lexAuto.mem_runSet_node.2
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        by simp only [lexAuto]; exact decide_eq_true fun i => Fin.elim0 i, rfl⟩⟩
  have hloop : ∀ b : Bool, (b, lexWt .a b) ∈ lexAuto.ctxRuns ctxA b := fun b =>
    lexAuto.mem_ctxRuns_single.2 ⟨fun _ => b, fun _ => 0, rfl,
      fun j hj => absurd (Subsingleton.elim (α := Fin 1) j _) hj, by simp [lexAuto],
      by simp [lexAuto]⟩
  refine ⟨LexZZ.not_archimedean, ?_, ?_, ⟨[], rfl⟩, ⟨leafE, rfl⟩, ?_⟩
  · intro l qs q ht i
    simp only [lexAuto, decide_eq_true_eq] at ht
    simp [ht i]
  · intro t p q w₁ w₂ h₁ h₂ _ _ hp hq
    simp only [id] at hp hq
    subst hp hq
    have e1 := (lexAuto_runs t w₁).1 h₁
    have e2 := (lexAuto_runs t w₂).2 h₂
    rw [e2]
    simp only [lexAuto, add_zero, LexZZ.le_def, e1]
    omega
  · rintro ⟨x, h1, h2⟩
    have := le_trans (h1 true (hP _) (hR _) rfl _ (hloop true))
      (h2 false (hP _) (hR _) rfl _ (hloop false))
    simp only [lexWt, LexZZ.le_def, LexZZ.zero_hi, LexZZ.zero_lo] at this
    omega

end PNP.ColcombetL20
