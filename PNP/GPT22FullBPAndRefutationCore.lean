/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPT22LinearBPAndAffineMixedCore

/-!
# Full Read-Once Linear Branching Programs, Sink Splitting, & `Lemma 16` Refutation

This module formalizes Section 5's canonical full-program conversion from Gryaznov, Pudlák, and
Talebanfard (*Linear Branching Programs and Directional Affine Extractors*, *CCC 2022*, LIPIcs
Vol. 234, Art. 4, pp. 4:1–4:16, `https://doi.org/10.4230/LIPIcs.CCC.2022.4`) together with the
full adversarial repairs `[F-GPT22-2]`, `[P2-GPT22-E6]`, and `[P2-GPT22-E7]`:

1. **Fullness & Downstream-Orthogonal Read-Once Models (`IsFullBP`, `IsDownstreamOrthogonal`):**
   - `IsFullBP P` enforces root-to-vertex query-span invariance on **every** reachable inner node
     and every reachable sink (`[P2-GPT22-E6]`).
   - `IsDownstreamOrthogonal P` enforces `Pre(v) ⊓ EffPost(v) = ⊥` (ignoring degenerate multipath
     nodes with `child0 = child1`).
2. **Repaired `Lemma 16` (`splitSinks`, `mkFullBP`, `gpt22_lemma16_repaired_full_bp`):**
   - Splits every sink-targeting edge `(u, b)` into a dedicated per-edge leaf copy so every
     reachable sink has in-degree `1` (`[P2-GPT22-E6]`), inserts linearly independent multipath
     extensions on reachable inner edges, proves `size ≤ (2 * n + 1) * P.size` (and
     `≤ 3 * n * P.size` for `1 ≤ n`), antichain bound `≤ max 1 (2 * P.numInner) ≤ 2 * P.size`,
     weakly read-once preservation, and `IsStronglyReadOnce P → IsDownstreamOrthogonal (mkFullBP P)`.
3. **Refutation of Printed `Lemma 16` (`ce11`, `[P2-GPT22-E7]` / `[F-GPT22-2]`):**
   - Constructs an explicit `11`-node strongly read-once linear BP `ce11` over `𝔽₂^7` whose node
     `b = 8` is a genuine inner node querying `x_7`, proves NO multipath completion on `6 →₁ 8`
     preserves strongly read-once at both `u₁ = 2` and `u₂ = 3`, while `mkFullBP ce11` provides a
     full downstream-orthogonal equivalent program.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPT22FullBPAndRefutationCore

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor
    vecZMod_injective f2Dot)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim orthComp)
open PNP.GPT22LinearBPAndAffineMixedCore
  (LinearBPNode LinearBP BPPath CanReach PreSubspace PostSubspace EffPostSubspace
    IsWeaklyReadOnce IsStronglyReadOnce canReachBool canReachBool_eq_true_iff
    preSubspace_root preSubspace_edge_le effPostSubspace_le_postSubspace
    isStronglyReadOnce_to_weaklyReadOnce stronglyRO_pre_inf_post_eq_bot
    bpPath_querySpan_le_preSubspace)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem bpPath_split_last {n : Nat} {P : LinearBP n} :
    ∀ {u v : Nat} (p : BPPath P u v) {l : Nat}, p.length = l + 1 →
      ∃ (w : Nat) (hw : w < P.numInner) (b : Bool),
        P.child ⟨w, hw⟩ b = v ∧
        ∃ (pref : BPPath P u w),
          pref.length = l ∧
          p.queries = pref.queries ++ [(P.nodes ⟨w, hw⟩).query] ∧
          p.querySpan =
            pref.querySpan ⊔ Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨w, hw⟩).query} := by
  intro u v p
  induction p with
  | nil _ _ => intro l hl; simp [BPPath.length] at hl
  | @cons u_src w_mid v_end hu b hc rest ih =>
      intro l hl
      dsimp only [BPPath.length] at hl
      have hl_eq : rest.length = l := by omega
      cases rest with
      | nil _ _ =>
          have hl0 : l = 0 := by simpa [BPPath.length] using hl_eq.symm
          subst hl0
          refine ⟨u_src, hu, b, hc,
            .nil u_src (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)), rfl, rfl, ?_⟩
          dsimp only [BPPath.querySpan, BPPath.queries]
          have hbot : { z : Fin n → ZMod 2 |
              ∃ q ∈ ([] : List (Assignment n)), z = vecZMod q } = ∅ := by ext; simp
          have h1 : { z : Fin n → ZMod 2 |
              ∃ q ∈ [(P.nodes ⟨u_src, hu⟩).query], z = vecZMod q } =
              {vecZMod (P.nodes ⟨u_src, hu⟩).query} := by ext; simp
          rw [hbot, Submodule.span_empty, bot_sup_eq, h1]
      | cons hu' b' hc' rest' =>
          obtain ⟨w_last, hw_last, b_last, hc_last, pref', hlen', hq', hsp'⟩ :=
            ih (l := rest'.length) rfl
          have hlen_l : pref'.length + 1 = l := by dsimp only [BPPath.length] at hl_eq; omega
          refine ⟨w_last, hw_last, b_last, hc_last, .cons hu b hc pref', hlen_l, ?_, ?_⟩
          · show (P.nodes ⟨u_src, hu⟩).query :: (BPPath.cons hu' b' hc' rest').queries =
                (P.nodes ⟨u_src, hu⟩).query :: pref'.queries ++
                  [(P.nodes ⟨w_last, hw_last⟩).query]
            rw [hq']; rfl
          · have hset : { z : Fin n → ZMod 2 |
                ∃ q ∈ (P.nodes ⟨u_src, hu⟩).query :: (BPPath.cons hu' b' hc' rest').queries,
                z = vecZMod q } =
                {vecZMod (P.nodes ⟨u_src, hu⟩).query} ∪
                { z | ∃ q ∈ (BPPath.cons hu' b' hc' rest').queries, z = vecZMod q } := by
              ext z; simp [eq_comm]
            have hset2 : { z : Fin n → ZMod 2 |
                ∃ q ∈ (P.nodes ⟨u_src, hu⟩).query :: pref'.queries, z = vecZMod q } =
                {vecZMod (P.nodes ⟨u_src, hu⟩).query} ∪
                { z | ∃ q ∈ pref'.queries, z = vecZMod q } := by
              ext z; simp [eq_comm]
            change Submodule.span (ZMod 2) { z | ∃ q ∈ (P.nodes ⟨u_src, hu⟩).query ::
                (BPPath.cons hu' b' hc' rest').queries, z = vecZMod q } = _
            rw [hset, Submodule.span_union]
            change Submodule.span (ZMod 2) {vecZMod (P.nodes ⟨u_src, hu⟩).query} ⊔
                (BPPath.cons hu' b' hc' rest').querySpan = _
            rw [hsp']
            dsimp only [BPPath.querySpan, BPPath.queries]
            rw [hset2, Submodule.span_union, sup_assoc]

private theorem zmod2_eq_one_or_zero (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem two_zmod2 : (2 : ZMod 2) = 0 := rfl

@[simp] private theorem vecZMod_zmodToVec {n : Nat} (v : Fin n → ZMod 2) :
    vecZMod (zmodToVec v) = v :=
  (vecZModEquiv n).right_inv v

private theorem evalAt_congr {n : Nat} (P : LinearBP n) {v₁ v₂ : Nat}
    (hv₁ : v₁ < P.size) (hv₂ : v₂ < P.size) (heq : v₁ = v₂) (x : Assignment n) :
    P.evalAt v₁ hv₁ x = P.evalAt v₂ hv₂ x := by
  subst heq; rfl

private theorem inf_span_singleton_eq_bot {n : Nat} {Q : LinearSubspace n}
    {w : Fin n → ZMod 2} (hw : w ∉ Q) :
    Q ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hxQ, c, rfl⟩
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp
    · simp only [one_smul] at hxQ
      exact False.elim (hw hxQ)
  · rintro rfl
    exact ⟨Q.zero_mem, 0, zero_smul _ _⟩

/-! ## Section 1: Fullness, Downstream-Orthogonality, & Antichains -/

/-- A linear branching program `P : LinearBP n` is **full** (`[P2-GPT22-E6]` enforced across both
reachable inner nodes and reachable sinks) if every root-to-`v` path spans `PreSubspace P v`. -/
def IsFullBP {n : Nat} (P : LinearBP n) : Prop :=
  ∀ v : Nat, v < P.size → CanReach P 0 v → ∀ p : BPPath P 0 v, p.querySpan = PreSubspace P v

/-- **Downstream-Orthogonal Read-Once Condition (`[F-GPT22-2]` / `[P2-GPT22-E7]`):**
Every reachable inner node queries a nonzero linear form and satisfies `Pre(v) ⊓ EffPost(v) = ⊥`,
ignoring degenerate multipath nodes whose two outgoing children coincide. -/
def IsDownstreamOrthogonal {n : Nat} (P : LinearBP n) : Prop :=
  (∀ v : Fin P.numInner, CanReach P 0 v.val → (P.nodes v).query ≠ vecZero n) ∧
  (∀ v : Fin P.numInner, CanReach P 0 v.val → PreSubspace P v.val ⊓ EffPostSubspace P v.val = ⊥)

/-- Any strongly read-once linear branching program is downstream-orthogonal. -/
theorem isStronglyReadOnce_to_downstreamOrthogonal {n : Nat} {P : LinearBP n}
    (hs : IsStronglyReadOnce P) : IsDownstreamOrthogonal P :=
  ⟨hs.1, fun v hv => le_bot_iff.mp <|
    (inf_le_inf_left _ (effPostSubspace_le_postSubspace P v.val)).trans (le_of_eq (hs.2 v hv))⟩

/-- A reachable subset `A : Finset Nat` is an antichain in `P` if no distinct vertices in `A`
are connected by a directed path. -/
def IsAntichain {n : Nat} (P : LinearBP n) (A : Finset Nat) : Prop :=
  (∀ v ∈ A, CanReach P 0 v) ∧ (∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ CanReach P u v)

private def spanList {n : Nat} (l : List (Assignment n)) : LinearSubspace n :=
  Submodule.span (ZMod 2) { w | ∃ q ∈ l, w = vecZMod q }

@[simp] private theorem spanList_nil (n : Nat) : spanList ([] : List (Assignment n)) = ⊥ := by
  have h : { w : Fin n → ZMod 2 | ∃ q ∈ ([] : List (Assignment n)), w = vecZMod q } = ∅ := by
    ext; simp
  dsimp only [spanList]; rw [h, Submodule.span_empty]

private theorem spanList_cons {n : Nat} (q : Assignment n) (qs : List (Assignment n)) :
    spanList (q :: qs) = Submodule.span (ZMod 2) {vecZMod q} ⊔ spanList qs := by
  have h : { w : Fin n → ZMod 2 | ∃ r ∈ q :: qs, w = vecZMod r } =
      {vecZMod q} ∪ { w | ∃ r ∈ qs, w = vecZMod r } := by ext w; simp [eq_comm]
  dsimp only [spanList]; rw [h, Submodule.span_union]

private theorem spanList_append {n : Nat} (l₁ l₂ : List (Assignment n)) :
    spanList (l₁ ++ l₂) = spanList l₁ ⊔ spanList l₂ := by
  have h : { w : Fin n → ZMod 2 | ∃ r ∈ l₁ ++ l₂, w = vecZMod r } =
      { w | ∃ r ∈ l₁, w = vecZMod r } ∪ { w | ∃ r ∈ l₂, w = vecZMod r } := by
    ext w; simp [or_and_right, exists_or]
  dsimp only [spanList]; rw [h, Submodule.span_union]

private theorem list_take_succ_eq {α : Type*} :
    ∀ (l : List α) {i : Nat} (hi : i < l.length), l.take (i + 1) = l.take i ++ [l[i]]
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | a :: l, i + 1, hi => by
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      exact congrArg (a :: ·) (list_take_succ_eq l (by simp at hi; omega))

private noncomputable def extendSubspaceByFuel {n : Nat} :
    ∀ (k : Nat) (U V : LinearSubspace n), U ≤ V → subspaceDim V - subspaceDim U = k →
      { qs : List (Assignment n) //
        qs.length + subspaceDim U = subspaceDim V ∧ U ⊔ spanList qs = V ∧
        ∀ i : Fin qs.length, vecZMod (qs[i]) ∉ U ⊔ spanList (qs.take i.val) }
  | 0, U, V, hUV, hk => by
      have hle : subspaceDim U ≤ subspaceDim V := Submodule.finrank_mono hUV
      dsimp only [subspaceDim] at hle hk
      have hEq : U = V := Submodule.eq_of_le_of_finrank_eq hUV (by omega)
      refine ⟨[], by simp [hEq], by simp [hEq], fun i => Fin.elim0 i⟩
  | k + 1, U, V, hUV, hk => by
      classical
      have hne : U ≠ V := fun hEq => by subst hEq; simp at hk
      have hex : ∃ w ∈ V, w ∉ U := by
        by_contra hnone
        exact hne (le_antisymm hUV fun z hz => by by_contra hzU; exact hnone ⟨z, hz, hzU⟩)
      let w := Classical.choose hex
      have hwV : w ∈ V := (Classical.choose_spec hex).1
      have hwU : w ∉ U := (Classical.choose_spec hex).2
      let U' : LinearSubspace n := U ⊔ Submodule.span (ZMod 2) {w}
      have hU'V : U' ≤ V := sup_le hUV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwV))
      have hw0 : w ≠ 0 := fun h0 => hwU (h0 ▸ U.zero_mem)
      have hdimU' : subspaceDim U' = subspaceDim U + 1 := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {w})
        rw [inf_span_singleton_eq_bot hwU, finrank_bot, add_zero, finrank_span_singleton hw0] at hsup
        exact hsup
      let res := extendSubspaceByFuel k U' V hU'V (by omega)
      let q := zmodToVec w
      refine ⟨q :: res.1, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; have hlen := res.2.1; omega
      · rw [spanList_cons, ← sup_assoc,
          show Submodule.span (ZMod 2) {vecZMod q} = Submodule.span (ZMod 2) {w} by simp [q]]
        exact res.2.2.1
      · intro i
        rcases i with ⟨iv, hiv⟩
        let lst := q :: res.1
        cases iv with
        | zero =>
            change vecZMod (lst[0]'hiv) ∉ U ⊔ spanList (lst.take 0)
            simp only [lst, List.getElem_cons_zero, List.take_zero, spanList_nil, sup_bot_eq,
              q, vecZMod_zmodToVec]
            exact hwU
        | succ j =>
            have hj : j < res.1.length := by simp at hiv; omega
            have hres := res.2.2.2 ⟨j, hj⟩
            have hget' : lst[j + 1]'hiv = res.1[j]'hj := rfl
            have htake : lst.take (j + 1) = q :: res.1.take j := rfl
            change vecZMod (lst[j + 1]'hiv) ∉ U ⊔ spanList (lst.take (j + 1))
            rw [hget', htake, spanList_cons, ← sup_assoc,
              show Submodule.span (ZMod 2) {vecZMod q} = Submodule.span (ZMod 2) {w} by simp [q]]
            exact hres

private noncomputable def extendSubspaceList {n : Nat} (U V : LinearSubspace n) (hUV : U ≤ V) :
    { qs : List (Assignment n) //
      qs.length + subspaceDim U = subspaceDim V ∧ U ⊔ spanList qs = V ∧
      ∀ i : Fin qs.length, vecZMod (qs[i]) ∉ U ⊔ spanList (qs.take i.val) } :=
  extendSubspaceByFuel (subspaceDim V - subspaceDim U) U V hUV rfl

/-! ## Section 2: Sink Splitting & Edge-Expanded Full Conversion (`Lemma 16`) -/

/-- Split every sink-targeting edge `(u, b)` into a dedicated leaf copy `P.numInner + 2 * u + b`
(`[P2-GPT22-E6]`) so every reachable sink has in-degree `1`. -/
def splitSinks {n : Nat} (P : LinearBP n) : LinearBP n where
  numInner := P.numInner
  numSinks := max 1 (2 * P.numInner)
  nonempty := by omega
  nodes u :=
    { query := (P.nodes u).query
      child0 := if (P.nodes u).child0 < P.numInner then (P.nodes u).child0
        else P.numInner + 2 * u.val
      child1 := if (P.nodes u).child1 < P.numInner then (P.nodes u).child1
        else P.numInner + 2 * u.val + 1 }
  sinkLabel s :=
    if h0 : P.numInner = 0 then
      P.sinkLabel ⟨0, by have := P.nonempty; change 0 < P.numInner + P.numSinks at this; omega⟩
    else
      let u : Fin P.numInner := ⟨s.val / 2, by
        have hlt := Nat.lt_of_lt_of_eq s.isLt (Nat.max_eq_right (by omega))
        omega⟩
      let br : Bool := decide (s.val % 2 = 1)
      let c := P.child u br
      if h : P.numInner ≤ c then
        P.sinkLabel ⟨c - P.numInner, by
          have := P.child_lt u br; change c < P.numInner + P.numSinks at this; omega⟩
      else false
  child0_gt u := by dsimp only; split_ifs; exact P.child0_gt u; omega
  child0_lt u := by
    dsimp only; split_ifs
    · omega
    · have := u.isLt; rw [Nat.max_eq_right (by omega)]; omega
  child1_gt u := by dsimp only; split_ifs; exact P.child1_gt u; omega
  child1_lt u := by
    dsimp only; split_ifs
    · omega
    · have := u.isLt; rw [Nat.max_eq_right (by omega)]; omega

private theorem splitSinks_numInner {n : Nat} (P : LinearBP n) :
    (splitSinks P).numInner = P.numInner := rfl

private theorem splitSinks_numSinks {n : Nat} (P : LinearBP n) :
    (splitSinks P).numSinks = max 1 (2 * P.numInner) := rfl

private theorem splitSinks_node_query {n : Nat} (P : LinearBP n) (u : Fin P.numInner) :
    ((splitSinks P).nodes u).query = (P.nodes u).query := rfl

private theorem splitSinks_child_eq {n : Nat} (P : LinearBP n) (u : Fin P.numInner) (b : Bool) :
    (splitSinks P).child u b =
      if P.child u b < P.numInner then P.child u b
      else P.numInner + 2 * u.val + b.toNat := by
  cases b
  · simp only [LinearBP.child, splitSinks, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
      Nat.add_zero]
  · simp only [LinearBP.child, splitSinks, ↓reduceIte, Bool.toNat_true]

private theorem splitSinks_evalAt {n : Nat} (P : LinearBP n) (hpos : 0 < P.numInner)
    (v : Nat) (hv : v < P.numInner) (x : Assignment n) :
    (splitSinks P).evalAt v (by dsimp only [LinearBP.size, splitSinks]; omega) x =
      P.evalAt v (by dsimp only [LinearBP.size]; omega) x := by
  have hne : P.numInner ≠ 0 := by omega
  let Q := splitSinks P
  have hrec : ∀ k v (hv : v < P.numInner), P.numInner - v ≤ k →
      Q.evalAt v (by dsimp only [LinearBP.size, Q, splitSinks]; omega) x =
        P.evalAt v (by dsimp only [LinearBP.size]; omega) x := by
    intro k
    induction k with
    | zero => intro v hv hk; omega
    | succ k ih =>
        intro v hv hk
        have hvQ : v < Q.numInner := hv
        rw [Q.evalAt_inner hvQ x, P.evalAt_inner hv x]
        have hq : (Q.nodes ⟨v, hvQ⟩).query = (P.nodes ⟨v, hv⟩).query := rfl
        set b := f2Dot (P.nodes ⟨v, hv⟩).query x
        have hch := splitSinks_child_eq P ⟨v, hv⟩ b
        by_cases hc : P.child ⟨v, hv⟩ b < P.numInner
        · simp only [hc, ↓reduceIte] at hch
          have hgt := P.child_gt ⟨v, hv⟩ b
          dsimp only at hgt
          have hce : Q.child ⟨v, hvQ⟩ (f2Dot (Q.nodes ⟨v, hvQ⟩).query x) =
              P.child ⟨v, hv⟩ b := by rw [hq]; exact hch
          rw [evalAt_congr Q _ (by dsimp only [LinearBP.size, Q, splitSinks]; omega) hce x]
          exact ih _ hc (by omega)
        · simp only [hc, ↓reduceIte] at hch
          have hce : Q.child ⟨v, hvQ⟩ (f2Dot (Q.nodes ⟨v, hvQ⟩).query x) =
              P.numInner + 2 * v + b.toNat := by rw [hq]; exact hch
          have hltQ : P.numInner + 2 * v + b.toNat < Q.size := by
            have hmax : max 1 (2 * P.numInner) = 2 * P.numInner := Nat.max_eq_right (by omega)
            dsimp only [LinearBP.size, Q, splitSinks]; rw [hmax]
            cases b <;> simp [Bool.toNat] <;> omega
          rw [evalAt_congr Q _ hltQ hce x, Q.evalAt_sink hltQ (by dsimp only [Q, splitSinks]; omega) x,
            P.evalAt_sink (P.child_lt ⟨v, hv⟩ b) (Nat.le_of_not_lt hc) x]
          dsimp only [Q, splitSinks]
          simp only [hne, ↓reduceDIte]
          have hdiv : (P.numInner + 2 * v + b.toNat - P.numInner) / 2 = v := by
            cases b <;> (simp [Bool.toNat]; try omega)
          have hmod : decide ((P.numInner + 2 * v + b.toNat - P.numInner) % 2 = 1) = b := by
            cases b <;> (simp [Bool.toNat]; try omega)
          have hce2 : P.child ⟨(P.numInner + 2 * v + b.toNat - P.numInner) / 2, by omega⟩
              (decide ((P.numInner + 2 * v + b.toNat - P.numInner) % 2 = 1)) =
              P.child ⟨v, hv⟩ b := by
            rw [hmod]; congr 1; exact Fin.ext hdiv
          have hge2 : P.numInner ≤ P.child
              ⟨(P.numInner + 2 * v + b.toNat - P.numInner) / 2, by omega⟩
              (decide ((P.numInner + 2 * v + b.toNat - P.numInner) % 2 = 1)) := by
            rw [hce2]; exact Nat.le_of_not_lt hc
          simp only [hge2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only [Fin.val_mk]; rw [hce2]
  exact hrec P.numInner v hv (by omega)

private theorem splitSinks_computesFn {n : Nat} (P : LinearBP n) :
    (splitSinks P).ComputesFn P.eval := by
  intro x
  by_cases h0 : P.numInner = 0
  · dsimp only [LinearBP.eval]
    rw [P.evalAt_sink (v := 0) P.nonempty (by omega) x,
      (splitSinks P).evalAt_sink (v := 0) (splitSinks P).nonempty
        (by dsimp only [splitSinks]; omega) x]
    dsimp only [splitSinks]; simp only [h0, ↓reduceDIte]
  · exact splitSinks_evalAt P (Nat.pos_of_ne_zero h0) 0 (Nat.pos_of_ne_zero h0) x

private theorem splitSinks_child_eq_split {n : Nat} (P : LinearBP n) {w : Nat}
    (hw : w < (splitSinks P).numInner) (b : Bool) :
    (splitSinks P).child ⟨w, hw⟩ b =
      if P.child ⟨w, hw⟩ b < P.numInner then P.child ⟨w, hw⟩ b
      else P.numInner + 2 * w + b.toNat :=
  splitSinks_child_eq P ⟨w, hw⟩ b

private theorem splitSinks_innerPath {n : Nat} (P : LinearBP n) :
    ∀ {u v : Nat}, u < P.numInner → v < P.numInner →
      (CanReach (splitSinks P) u v ↔ CanReach P u v) := by
  let Q := splitSinks P
  have hstep : ∀ (w : Nat) (hw : w < P.numInner) (b : Bool),
      P.child ⟨w, hw⟩ b < P.numInner → Q.child ⟨w, hw⟩ b = P.child ⟨w, hw⟩ b := by
    intro w hw b hc
    show (splitSinks P).child ⟨w, hw⟩ b = P.child ⟨w, hw⟩ b
    exact (splitSinks_child_eq P ⟨w, hw⟩ b).trans (by simp [hc])
  have hf : ∀ {u v : Nat}, v < P.numInner → BPPath P u v → BPPath Q u v := by
    intro u v hv p
    induction p with
    | nil v _ => exact .nil v (by dsimp only [LinearBP.size, Q, splitSinks]; omega)
    | cons hu b hc rest ih =>
        have hwlt : _ < P.numInner := Nat.lt_of_le_of_lt rest.start_le_end hv
        exact .cons hu b (by rw [hstep _ hu b (hc ▸ hwlt)]; exact hc) (ih hv)
  have hb : ∀ {u v : Nat}, v < P.numInner → BPPath Q u v → BPPath P u v := by
    intro u v hv p
    induction p with
    | nil v _ => exact .nil v (by dsimp only [LinearBP.size]; omega)
    | cons hu b hc rest ih =>
        have hwlt : _ < P.numInner := Nat.lt_of_le_of_lt rest.start_le_end hv
        have hc_eq := splitSinks_child_eq_split P hu b
        have hc' : (splitSinks P).child ⟨_, hu⟩ b = _ := hc
        rw [hc'] at hc_eq
        have hcP : P.child ⟨_, hu⟩ b < P.numInner := by
          split_ifs at hc_eq with h
          · exact h
          · exfalso; omega
        exact .cons hu b (by rw [← hstep _ hu b hcP]; exact hc) (ih hv)
  intro u v _ hv; exact ⟨fun ⟨p⟩ => ⟨hb hv p⟩, fun ⟨p⟩ => ⟨hf hv p⟩⟩

private theorem bpPath_split_nonneg_len {n : Nat} {Q : LinearBP n} {a c : Nat}
    (p : BPPath Q a c) :
    (a = c ∧ p.length = 0) ∨
    (∃ (w : Nat) (hw : w < Q.numInner) (b : Bool), CanReach Q a w ∧ Q.child ⟨w, hw⟩ b = c) := by
  cases p with
  | nil _ _ => exact Or.inl ⟨rfl, rfl⟩
  | cons hu b hc rest =>
      obtain ⟨w, hw, br, hch, pref, _, _, _⟩ :=
        bpPath_split_last (.cons hu b hc rest) rfl
      exact Or.inr ⟨w, hw, br, ⟨pref⟩, hch⟩

private theorem splitSinks_reach_props {n : Nat} (P : LinearBP n) :
    (IsWeaklyReadOnce P → IsWeaklyReadOnce (splitSinks P)) ∧
    (IsStronglyReadOnce P → IsStronglyReadOnce (splitSinks P)) ∧
    (0 < P.numInner → ∀ s : Nat, (splitSinks P).numInner ≤ s → s < (splitSinks P).size →
      CanReach (splitSinks P) 0 s →
      ∃! p : Fin (splitSinks P).numInner × Bool, (splitSinks P).child p.1 p.2 = s) := by
  by_cases h0 : P.numInner = 0
  · refine ⟨fun _ v => Fin.elim0 ⟨v.val,
        by have := Nat.lt_of_lt_of_eq v.isLt (splitSinks_numInner P); omega⟩,
      fun _ => ⟨fun v => Fin.elim0 ⟨v.val,
        by have := Nat.lt_of_lt_of_eq v.isLt (splitSinks_numInner P); omega⟩,
       fun v => Fin.elim0 ⟨v.val,
        by have := Nat.lt_of_lt_of_eq v.isLt (splitSinks_numInner P); omega⟩⟩,
      fun hpos => absurd h0 (by omega)⟩
  · have hpos := Nat.pos_of_ne_zero h0
    let Q := splitSinks P
    have hPreEq : ∀ v : Nat, v < P.numInner → PreSubspace Q v = PreSubspace P v := by
      intro v hv
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro z ⟨u, b, hu, huc, rfl⟩
        have huc_lt : Q.child u b < P.numInner := Nat.lt_of_le_of_lt huc.le_and_lt.1 hv
        have hc_eq := splitSinks_child_eq P u b
        have hc_lt : P.child u b < P.numInner := by
          change Q.child u b = _ at hc_eq
          split_ifs at hc_eq with hc
          · exact hc
          · exfalso; omega
        have hceq : Q.child u b = P.child u b := by rw [hc_eq]; simp [hc_lt]
        rw [hceq] at huc
        exact Submodule.subset_span ⟨u, b, (splitSinks_innerPath P hpos u.isLt).mp hu,
          (splitSinks_innerPath P hc_lt hv).mp huc, rfl⟩
      · rintro z ⟨u, b, hu, huc, rfl⟩
        have huc_lt : P.child u b < P.numInner := Nat.lt_of_le_of_lt huc.le_and_lt.1 hv
        have hceq : Q.child u b = P.child u b := by
          rw [splitSinks_child_eq P u b]; simp [huc_lt]
        exact Submodule.subset_span ⟨u, b, (splitSinks_innerPath P hpos u.isLt).mpr hu,
          by rw [hceq]; exact (splitSinks_innerPath P huc_lt hv).mpr huc, rfl⟩
    have hPostEq : ∀ v : Nat, v < P.numInner → PostSubspace Q v = PostSubspace P v := by
      intro v hv
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro z ⟨u, hvu, rfl⟩
        exact Submodule.subset_span ⟨u, (splitSinks_innerPath P hv u.isLt).mp hvu, rfl⟩
      · rintro z ⟨u, hvu, rfl⟩
        exact Submodule.subset_span ⟨u, (splitSinks_innerPath P hv u.isLt).mpr hvu, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hw v hv
      rw [hPreEq v.val v.isLt]
      exact hw v ((splitSinks_innerPath P hpos v.isLt).mp hv)
    · intro ⟨hs1, hs2⟩
      refine ⟨fun v hv => hs1 v ((splitSinks_innerPath P hpos v.isLt).mp hv), fun v hv => ?_⟩
      rw [hPreEq v.val v.isLt, hPostEq v.val v.isLt]
      exact hs2 v ((splitSinks_innerPath P hpos v.isLt).mp hv)
    · intro _ s hs _ ⟨p⟩
      rcases bpPath_split_nonneg_len p with ⟨rfl, _⟩ | ⟨w, hw, b, _, hc⟩
      · exfalso; dsimp only [Q, splitSinks] at hs; omega
      · refine ⟨(⟨w, hw⟩, b), hc, ?_⟩
        rintro ⟨u', b'⟩ hc'
        have hf : ∀ (u : Fin Q.numInner) (br : Bool),
            Q.child u br = s → s = P.numInner + 2 * u.val + br.toNat := by
          intro u br hcs
          have hceq := splitSinks_child_eq P u br
          rw [hcs] at hceq
          split_ifs at hceq with h
          · exfalso; dsimp only [Q, splitSinks] at hs; omega
          · exact hceq
        have he1 := hf ⟨w, hw⟩ b hc
        have he2 := hf u' b' hc'
        dsimp only at he1 he2
        have hbeq : b' = b := by
          cases b' <;> cases b <;> simp [Bool.toNat] at he1 he2 ⊢ <;> omega
        cases b' <;> cases b
        · simp only [Bool.toNat_false, Nat.add_zero] at he1 he2
          have hu_eq : w = u'.val := by omega
          exact Prod.ext (Fin.ext hu_eq.symm) rfl
        · cases hbeq
        · cases hbeq
        · simp only [Bool.toNat_true] at he1 he2
          have hu_eq : w = u'.val := by omega
          exact Prod.ext (Fin.ext hu_eq.symm) rfl

private def expandBlockLen {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u : Fin Q.numInner) : Nat :=
  1 + (qs u false).length + (qs u true).length

private def expandBase {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (k : Nat) : Nat :=
  ∑ i ∈ Finset.range k, if h : i < Q.numInner then expandBlockLen Q qs ⟨i, h⟩ else 0

private def expandTotIn {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) : Nat :=
  expandBase Q qs Q.numInner

private def expandLift {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (v : Nat) : Nat :=
  if v < Q.numInner then expandBase Q qs v else expandTotIn Q qs + (v - Q.numInner)

private def expandOwner {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u v : Nat) : Nat :=
  if u < Q.numInner then
    if v < expandBase Q qs (u + 1) then u else expandOwner Q qs (u + 1) v
  else u
termination_by Q.numInner - u

private theorem expandBase_succ {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) {u : Nat} (hu : u < Q.numInner) :
    expandBase Q qs (u + 1) = expandBase Q qs u + expandBlockLen Q qs ⟨u, hu⟩ := by
  dsimp only [expandBase]; rw [Finset.sum_range_succ]; simp only [hu, ↓reduceDIte]

private theorem expandBase_succ_fin {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u : Fin Q.numInner) :
    expandBase Q qs (u.val + 1) = expandBase Q qs u.val + expandBlockLen Q qs u :=
  expandBase_succ Q qs u.isLt

private theorem expandBase_mono {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) : Monotone (expandBase Q qs) :=
  fun _ _ hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)

private theorem expandBase_add_le_lift {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) {u : Fin Q.numInner} {c : Nat}
    (huc : u.val < c) :
    expandBase Q qs u.val + expandBlockLen Q qs u ≤ expandLift Q qs c := by
  rw [← expandBase_succ_fin Q qs u]; dsimp only [expandLift]
  split_ifs with hc
  · exact expandBase_mono Q qs (by omega)
  · exact le_trans (expandBase_mono Q qs (by omega)) (Nat.le_add_right _ _)

private theorem expandLift_lt_size {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) {c : Nat} (hc : c < Q.size) :
    expandLift Q qs c < expandTotIn Q qs + Q.numSinks := by
  dsimp only [expandLift]
  split_ifs with h
  · have hb := expandBase_add_le_lift Q qs (u := ⟨c, h⟩) (c := Q.numInner) h
    have hpos_in : 0 < Q.numInner := Nat.lt_of_le_of_lt (Nat.zero_le _) h
    have hpos : 0 < Q.numSinks := by
      have h0 := Q.child0_gt ⟨Q.numInner - 1, by omega⟩
      have h1 := Q.child0_lt ⟨Q.numInner - 1, by omega⟩
      change _ < Q.numInner + Q.numSinks at h1
      dsimp only at h0 h1; omega
    dsimp only [expandLift, expandBlockLen] at hb
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.add_zero] at hb; omega
  · change c < Q.numInner + Q.numSinks at hc; omega

private theorem expandOwner_spec {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u v : Nat)
    (hu : u ≤ Q.numInner) (hge : expandBase Q qs u ≤ v) (hlt : v < expandTotIn Q qs) :
    let w := expandOwner Q qs u v
    w < Q.numInner ∧ expandBase Q qs w ≤ v ∧ v < expandBase Q qs (w + 1) := by
  by_cases hlt_u : u < Q.numInner
  · rw [expandOwner]; simp only [hlt_u, ↓reduceIte]
    split_ifs with hnext
    · exact ⟨hlt_u, hge, hnext⟩
    · exact expandOwner_spec Q qs (u + 1) v hlt_u (Nat.le_of_not_lt hnext) hlt
  · exfalso; have heq : u = Q.numInner := by omega
    subst heq; exact Nat.not_lt_of_le hge hlt
termination_by Q.numInner - u

private theorem expandOwner_zero_exact {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u : Fin Q.numInner)
    {off : Nat} (hoff : off < expandBlockLen Q qs u) :
    expandOwner Q qs 0 (expandBase Q qs u.val + off) = u.val := by
  have hlt : expandBase Q qs u.val + off < expandTotIn Q qs := by
    have hb := expandBase_mono Q qs (show u.val + 1 ≤ Q.numInner by omega)
    rw [expandBase_succ_fin Q qs u] at hb; dsimp only [expandTotIn]; omega
  obtain ⟨_, hlo, hhi⟩ := expandOwner_spec Q qs 0 (expandBase Q qs u.val + off)
    (Nat.zero_le _) (by simp [expandBase]) hlt
  set w := expandOwner Q qs 0 (expandBase Q qs u.val + off)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hltw | hgtw
  · have hle := expandBase_mono Q qs (show w + 1 ≤ u.val by omega); omega
  · have hle := expandBase_mono Q qs (show u.val + 1 ≤ w by omega)
    rw [expandBase_succ_fin Q qs u] at hle; omega

private theorem expandBase_succ_lt_totIn {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u : Fin Q.numInner) :
    expandBase Q qs u.val + expandBlockLen Q qs u ≤ expandTotIn Q qs := by
  rw [← expandBase_succ_fin Q qs u]
  exact expandBase_mono Q qs (by omega)

private def expandEdges {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) : LinearBP n where
  numInner := expandTotIn Q qs
  numSinks := Q.numSinks
  nonempty := by
    by_cases h0 : Q.numInner = 0
    · have := Q.nonempty; change 0 < Q.numInner + Q.numSinks at this; omega
    · have h1 : 1 ≤ expandTotIn Q qs := by
        have := expandBase_mono Q qs (Nat.pos_of_ne_zero h0)
        rw [expandBase_succ Q qs (by omega)] at this
        dsimp only [expandBlockLen, expandTotIn] at this ⊢; omega
      omega
  nodes v :=
    let uNat := expandOwner Q qs 0 v.val
    if hu : uNat < Q.numInner then
      let u : Fin Q.numInner := ⟨uNat, hu⟩
      let off := v.val - expandBase Q qs uNat
      let ql0 := qs u false; let ql1 := qs u true
      let l0 := ql0.length; let l1 := ql1.length
      let t0 := expandLift Q qs (Q.child u false); let t1 := expandLift Q qs (Q.child u true)
      if h0 : off = 0 then
        { query := (Q.nodes u).query
          child0 := if 0 < l0 then expandBase Q qs uNat + 1 else t0
          child1 := if 0 < l1 then expandBase Q qs uNat + 1 + l0 else t1 }
      else if hoff0 : off ≤ l0 then
        let j := off - 1; let nxt := if j + 1 < l0 then v.val + 1 else t0
        { query := ql0[j]'(by omega), child0 := nxt, child1 := nxt }
      else if hoff1 : off < 1 + l0 + l1 then
        let j := off - (1 + l0); let nxt := if j + 1 < l1 then v.val + 1 else t1
        { query := ql1[j]'(by omega), child0 := nxt, child1 := nxt }
      else { query := vecZero n, child0 := v.val + 1, child1 := v.val + 1 }
    else { query := vecZero n, child0 := v.val + 1, child1 := v.val + 1 }
  sinkLabel := Q.sinkLabel
  child0_gt v := by
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v.val (Nat.zero_le _) (by simp [expandBase]) v.isLt
    rw [expandBase_succ Q qs hu] at hhi
    have hb0 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ false)
    have hb1 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ true)
    dsimp only [expandBlockLen] at hhi hb0 hb1
    dsimp only; simp only [hu, ↓reduceDIte]
    by_cases h0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) = 0
    · simp only [h0, ↓reduceDIte]; split_ifs <;> omega
    · simp only [h0, ↓reduceDIte]
      by_cases hoff0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) ≤
          (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length
      · simp only [hoff0, ↓reduceDIte]; split_ifs <;> omega
      · simp only [hoff0, ↓reduceDIte]
        have hoff1 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) <
            1 + (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length +
              (qs ⟨expandOwner Q qs 0 v.val, hu⟩ true).length := by omega
        simp only [hoff1, ↓reduceDIte]; split_ifs <;> omega
  child0_lt v := by
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v.val (Nat.zero_le _) (by simp [expandBase]) v.isLt
    rw [expandBase_succ Q qs hu] at hhi
    dsimp only; simp only [hu, ↓reduceDIte]
    have ht0 := expandLift_lt_size Q qs (Q.child_lt ⟨_, hu⟩ false)
    have ht1 := expandLift_lt_size Q qs (Q.child_lt ⟨_, hu⟩ true)
    have hb0 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ false)
    have hb1 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ true)
    have htot := expandBase_succ_lt_totIn Q qs ⟨_, hu⟩
    dsimp only [expandBlockLen, expandTotIn] at hhi hb0 hb1 htot
    by_cases h0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) = 0
    · simp only [h0, ↓reduceDIte]; split_ifs <;> omega
    · simp only [h0, ↓reduceDIte]
      by_cases hoff0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) ≤
          (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length
      · simp only [hoff0, ↓reduceDIte]; split_ifs <;> omega
      · simp only [hoff0, ↓reduceDIte]
        have hoff1 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) <
            1 + (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length +
              (qs ⟨expandOwner Q qs 0 v.val, hu⟩ true).length := by omega
        simp only [hoff1, ↓reduceDIte]; split_ifs <;> omega
  child1_gt v := by
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v.val (Nat.zero_le _) (by simp [expandBase]) v.isLt
    rw [expandBase_succ Q qs hu] at hhi
    have hb0 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ false)
    have hb1 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ true)
    dsimp only [expandBlockLen] at hhi hb0 hb1
    dsimp only; simp only [hu, ↓reduceDIte]
    by_cases h0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) = 0
    · simp only [h0, ↓reduceDIte]; split_ifs <;> omega
    · simp only [h0, ↓reduceDIte]
      by_cases hoff0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) ≤
          (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length
      · simp only [hoff0, ↓reduceDIte]; split_ifs <;> omega
      · simp only [hoff0, ↓reduceDIte]
        have hoff1 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) <
            1 + (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length +
              (qs ⟨expandOwner Q qs 0 v.val, hu⟩ true).length := by omega
        simp only [hoff1, ↓reduceDIte]; split_ifs <;> omega
  child1_lt v := by
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v.val (Nat.zero_le _) (by simp [expandBase]) v.isLt
    rw [expandBase_succ Q qs hu] at hhi
    dsimp only; simp only [hu, ↓reduceDIte]
    have ht0 := expandLift_lt_size Q qs (Q.child_lt ⟨_, hu⟩ false)
    have ht1 := expandLift_lt_size Q qs (Q.child_lt ⟨_, hu⟩ true)
    have hb0 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ false)
    have hb1 := expandBase_add_le_lift Q qs (Q.child_gt ⟨_, hu⟩ true)
    have htot := expandBase_succ_lt_totIn Q qs ⟨_, hu⟩
    dsimp only [expandBlockLen, expandTotIn] at hhi hb0 hb1 htot
    by_cases h0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) = 0
    · simp only [h0, ↓reduceDIte]; split_ifs <;> omega
    · simp only [h0, ↓reduceDIte]
      by_cases hoff0 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) ≤
          (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length
      · simp only [hoff0, ↓reduceDIte]; split_ifs <;> omega
      · simp only [hoff0, ↓reduceDIte]
        have hoff1 : v.val - expandBase Q qs (expandOwner Q qs 0 v.val) <
            1 + (qs ⟨expandOwner Q qs 0 v.val, hu⟩ false).length +
              (qs ⟨expandOwner Q qs 0 v.val, hu⟩ true).length := by omega
        simp only [hoff1, ↓reduceDIte]; split_ifs <;> omega

private theorem expandEdges_chain_lt {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u : Fin Q.numInner) (b : Bool)
    (j : Nat) :
    let l0 := (qs u false).length
    let l := (qs u b).length
    let st := if b then expandBase Q qs u.val + 1 + l0 else expandBase Q qs u.val + 1
    (if j < l then st + j else expandLift Q qs (Q.child u b)) <
      (expandEdges Q qs).size := by
  dsimp only [LinearBP.size, expandEdges]
  by_cases hlt : j < (qs u b).length
  · simp only [hlt, ↓reduceIte]
    have hb := expandBase_succ_lt_totIn Q qs u
    dsimp only [expandBlockLen, expandTotIn] at hb ⊢
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢ <;> omega
  · simp only [hlt, ↓reduceIte]
    exact expandLift_lt_size Q qs (Q.child_lt u b)

private theorem expandEdges_evalAt_chain {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (u : Fin Q.numInner) (b : Bool)
    (j : Nat) (hj : j ≤ (qs u b).length) (x : Assignment n) :
    let P' := expandEdges Q qs
    let l0 := (qs u false).length
    let l := (qs u b).length
    let st := if b then expandBase Q qs u.val + 1 + l0 else expandBase Q qs u.val + 1
    P'.evalAt (if j < l then st + j else expandLift Q qs (Q.child u b))
      (expandEdges_chain_lt Q qs u b j) x =
      P'.evalAt (expandLift Q qs (Q.child u b))
        (expandLift_lt_size Q qs (Q.child_lt u b)) x := by
  let l0 := (qs u false).length; let l := (qs u b).length
  let st := if b then expandBase Q qs u.val + 1 + l0 else expandBase Q qs u.val + 1
  have hrec : ∀ k j (hj : j ≤ l), l - j ≤ k →
      (expandEdges Q qs).evalAt (if j < l then st + j else expandLift Q qs (Q.child u b))
        (expandEdges_chain_lt Q qs u b j) x =
        (expandEdges Q qs).evalAt (expandLift Q qs (Q.child u b))
          (expandLift_lt_size Q qs (Q.child_lt u b)) x := by
    intro k
    induction k with
    | zero =>
        intro j hj hk
        have hnot : ¬ (j < l) := by omega
        exact evalAt_congr (expandEdges Q qs) _ _ (by simp only [hnot, ↓reduceIte]) x
    | succ k ih =>
        intro j hj hk
        by_cases hlt : j < l
        · have hlt_in : st + j < expandTotIn Q qs := by
            have hb := expandBase_succ_lt_totIn Q qs u
            dsimp only [expandBlockLen] at hb
            cases b <;> simp only [st, Bool.false_eq_true, ↓reduceIte] <;> omega
          have hown : expandOwner Q qs 0 (st + j) = u.val := by
            cases b
            · rw [show st + j = expandBase Q qs u.val + (1 + j) by dsimp only [st]; simp; omega]
              exact expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen]; omega)
            · rw [show st + j = expandBase Q qs u.val + (1 + l0 + j) by dsimp only [st]; simp; omega]
              exact expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen]; omega)
          have hch : (expandEdges Q qs).child ⟨st + j, hlt_in⟩
              (f2Dot ((expandEdges Q qs).nodes ⟨st + j, hlt_in⟩).query x) =
              if j + 1 < l then st + (j + 1) else expandLift Q qs (Q.child u b) := by
            dsimp only [LinearBP.child, expandEdges]; simp only [hown, u.isLt, ↓reduceDIte, Fin.eta]
            cases b
            · dsimp only [st, l, l0] at hlt ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hlt ⊢
              have hoff : expandBase Q qs u.val + 1 + j - expandBase Q qs u.val = 1 + j := by omega
              have hne0 : ¬ (1 + j = 0) := by omega
              have hle0 : 1 + j ≤ (qs u false).length := by omega
              simp only [hoff, hne0, ↓reduceDIte, hle0]
              cases f2Dot _ x <;> split_ifs <;> first | rfl | omega
            · dsimp only [st, l, l0] at hlt ⊢; simp only [↓reduceIte] at hlt ⊢
              have hoff : expandBase Q qs u.val + 1 + (qs u false).length + j -
                  expandBase Q qs u.val = 1 + (qs u false).length + j := by omega
              have hne0 : ¬ (1 + (qs u false).length + j = 0) := by omega
              have hnle : ¬ (1 + (qs u false).length + j ≤ (qs u false).length) := by omega
              have hlt1 : 1 + (qs u false).length + j <
                  1 + (qs u false).length + (qs u true).length := by omega
              simp only [hoff, hne0, ↓reduceDIte, hnle, hlt1]
              cases f2Dot _ x <;> split_ifs <;> first | rfl | omega
          have hst_eq : (if j < l then st + j else expandLift Q qs (Q.child u b)) = st + j := by
            simp only [hlt, ↓reduceIte]
          rw [evalAt_congr (expandEdges Q qs) _ (by dsimp only [LinearBP.size, expandEdges]; omega) hst_eq x,
            (expandEdges Q qs).evalAt_inner hlt_in x,
            evalAt_congr _ _ (expandEdges_chain_lt Q qs u b (j + 1)) hch x]
          exact ih (j + 1) (by omega) (by omega)
        · exact evalAt_congr (expandEdges Q qs) _ _ (by simp only [hlt, ↓reduceIte]) x
  exact hrec l j hj (by omega)

private theorem expandEdges_evalAt_lift {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (v : Nat) (hv : v < Q.size)
    (x : Assignment n) :
    (expandEdges Q qs).evalAt (expandLift Q qs v) (expandLift_lt_size Q qs hv) x =
      Q.evalAt v hv x := by
  have hrec : ∀ k v (hv : v < Q.size), Q.size - v ≤ k →
      (expandEdges Q qs).evalAt (expandLift Q qs v) (expandLift_lt_size Q qs hv) x =
        Q.evalAt v hv x := by
    intro k
    induction k with
    | zero =>
        intro v hv hk
        change v < Q.numInner + Q.numSinks at hv
        change Q.numInner + Q.numSinks - v ≤ 0 at hk
        omega
    | succ k ih =>
        intro v hv hk
        by_cases hvin : v < Q.numInner
        · have hlft : expandLift Q qs v = expandBase Q qs v := by
            dsimp only [expandLift]; simp [hvin]
          have hlt_in : expandLift Q qs v < expandTotIn Q qs := by
            rw [hlft]; have hb := expandBase_succ_lt_totIn Q qs ⟨v, hvin⟩
            dsimp only [expandBlockLen] at hb; omega
          have hown : expandOwner Q qs 0 (expandLift Q qs v) = v := by
            rw [hlft, ← Nat.add_zero (expandBase Q qs v)]
            exact expandOwner_zero_exact Q qs ⟨v, hvin⟩ (by dsimp only [expandBlockLen]; omega)
          have hq : ((expandEdges Q qs).nodes ⟨expandLift Q qs v, hlt_in⟩).query =
              (Q.nodes ⟨v, hvin⟩).query := by
            dsimp only [expandEdges]; simp only [hown, hvin, ↓reduceDIte]
            simp [show expandLift Q qs v - expandBase Q qs v = 0 by rw [hlft, Nat.sub_self]]
          rw [(expandEdges Q qs).evalAt_inner hlt_in x, Q.evalAt_inner hvin x]
          have hch : (expandEdges Q qs).child ⟨expandLift Q qs v, hlt_in⟩
              (f2Dot ((expandEdges Q qs).nodes ⟨expandLift Q qs v, hlt_in⟩).query x) =
              let br := f2Dot (Q.nodes ⟨v, hvin⟩).query x
              if 0 < (qs ⟨v, hvin⟩ br).length then
                (if br then expandBase Q qs v + 1 + (qs ⟨v, hvin⟩ false).length
                 else expandBase Q qs v + 1) + 0
              else expandLift Q qs (Q.child ⟨v, hvin⟩ br) := by
            rw [hq]; dsimp only [LinearBP.child, expandEdges]; simp only [hown, hvin, ↓reduceDIte]
            simp only [show expandLift Q qs v - expandBase Q qs v = 0 by
              rw [hlft, Nat.sub_self], ↓reduceDIte]
            cases f2Dot (Q.nodes ⟨v, hvin⟩).query x <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hchain := expandEdges_evalAt_chain Q qs ⟨v, hvin⟩
            (f2Dot (Q.nodes ⟨v, hvin⟩).query x) 0 (Nat.zero_le _) x
          rw [evalAt_congr _ _ (expandEdges_chain_lt Q qs ⟨v, hvin⟩ _ 0) hch x]
          refine hchain.trans (ih (Q.child ⟨v, hvin⟩ _) (Q.child_lt ⟨v, hvin⟩ _) ?_)
          have hgt := Q.child_gt ⟨v, hvin⟩ (f2Dot (Q.nodes ⟨v, hvin⟩).query x)
          dsimp only [LinearBP.size] at *; omega
        · have hlft : expandLift Q qs v = expandTotIn Q qs + (v - Q.numInner) := by
            dsimp only [expandLift]; simp [hvin]
          have hs_ge : (expandEdges Q qs).numInner ≤ expandLift Q qs v := by
            rw [hlft]; dsimp only [expandEdges]; omega
          rw [(expandEdges Q qs).evalAt_sink (expandLift_lt_size Q qs hv) hs_ge x,
            Q.evalAt_sink hv (Nat.le_of_not_lt hvin) x]
          dsimp only [expandEdges]; congr 1; apply Fin.ext; dsimp only [Fin.val_mk]; omega
  exact hrec Q.size v hv (by omega)

private noncomputable def mkFullQs {n : Nat} (Q : LinearBP n) :
    Fin Q.numInner → Bool → List (Assignment n) := fun u b =>
  if h : CanReach Q 0 u.val ∧ Q.child u b < Q.numInner then
    (extendSubspaceList
      (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
      (PreSubspace Q (Q.child u b)) (preSubspace_edge_le Q h.1 b)).1
  else []

/-- **Repaired Full-Program Transformation (`mkFullBP`):**
First splits sink copies via `splitSinks P` (`[P2-GPT22-E6]`) so every sink has unique incoming
edge, then inserts minimal linearly-independent multipath chains `mkFullQs` on reachable inner
edges so every vertex and sink satisfies `IsFullBP`. -/
noncomputable def mkFullBP {n : Nat} (P : LinearBP n) : LinearBP n :=
  expandEdges (splitSinks P) (mkFullQs (splitSinks P))

private noncomputable def expandPreSpec {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (v' : Nat) : LinearSubspace n :=
  if v' < expandTotIn Q qs then
    let uNat := expandOwner Q qs 0 v'
    if hu : uNat < Q.numInner then
      let u : Fin Q.numInner := ⟨uNat, hu⟩
      let off := v' - expandBase Q qs uNat
      let l0 := (qs u false).length
      if off = 0 then PreSubspace Q uNat
      else if off ≤ l0 then
        PreSubspace Q uNat ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
          spanList ((qs u false).take (off - 1))
      else
        PreSubspace Q uNat ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
          spanList ((qs u true).take (off - (1 + l0)))
    else ⊥
  else PreSubspace Q (Q.numInner + (v' - expandTotIn Q qs))

private def expandReachQ {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (v' : Nat) : Prop :=
  if v' < expandTotIn Q qs then CanReach Q 0 (expandOwner Q qs 0 v')
  else CanReach Q 0 (Q.numInner + (v' - expandTotIn Q qs))

private def expandNodeTarget {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (v' : Nat) : Nat :=
  if v' < expandTotIn Q qs then expandOwner Q qs 0 v' else Q.numInner + (v' - expandTotIn Q qs)

private theorem spanList_append_last_eq {n : Nat} (l : List (Assignment n)) (j : Nat)
    (hj : j < l.length) (htake : l.take (j + 1) = l) :
    spanList l = spanList (l.take j) ⊔ Submodule.span (ZMod 2) {vecZMod l[j]} := by
  calc spanList l
      = spanList (l.take (j + 1)) := by rw [htake]
    _ = spanList (l.take j ++ [l[j]]) := by rw [list_take_succ_eq l hj]
    _ = spanList (l.take j) ⊔ spanList [l[j]] := spanList_append _ _
    _ = spanList (l.take j) ⊔ Submodule.span (ZMod 2) {vecZMod l[j]} := by
          congr 1; ext z; simp [spanList, Submodule.mem_span_singleton]

private theorem expandEdges_path_invariant {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (hInner : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.child u b < Q.numInner →
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
        spanList (qs u b) = PreSubspace Q (Q.child u b))
    (hSink : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.numInner ≤ Q.child u b →
      qs u b = [] ∧
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} =
        PreSubspace Q (Q.child u b)) :
    ∀ {v' : Nat} (p' : BPPath (expandEdges Q qs) 0 v'),
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v' := by
  let P' := expandEdges Q qs
  have hStepTarget : ∀ (w' : Nat) (hw' : w' < P'.numInner) (br : Bool), expandReachQ Q qs w' →
      expandReachQ Q qs (P'.child ⟨w', hw'⟩ br) ∧
      expandPreSpec Q qs w' ⊔ Submodule.span (ZMod 2) {vecZMod (P'.nodes ⟨w', hw'⟩).query} =
        expandPreSpec Q qs (P'.child ⟨w', hw'⟩ br) := by
    intro w' hw' br hwReach
    have hwTot : w' < expandTotIn Q qs := hw'
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 w' (Nat.zero_le _) (by simp [expandBase]) hwTot
    rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
    set uNat := expandOwner Q qs 0 w'; let u : Fin Q.numInner := ⟨uNat, hu⟩
    have huReach : CanReach Q 0 uNat := by
      dsimp only [expandReachQ] at hwReach; simpa [hwTot] using hwReach
    have hStepLift : ∀ (c : Nat) (_hc : c < Q.size),
        expandPreSpec Q qs (expandLift Q qs c) = PreSubspace Q c ∧
        expandReachQ Q qs (expandLift Q qs c) = CanReach Q 0 c := by
      intro c _; dsimp only [expandLift]
      split_ifs with hcin
      · have hctot : expandBase Q qs c < expandTotIn Q qs := by
          have hb := expandBase_succ_lt_totIn Q qs ⟨c, hcin⟩
          dsimp only [expandBlockLen] at hb; omega
        have hownc : expandOwner Q qs 0 (expandBase Q qs c) = c := by
          rw [← Nat.add_zero (expandBase Q qs c)]
          exact expandOwner_zero_exact Q qs ⟨c, hcin⟩ (by dsimp only [expandBlockLen]; omega)
        dsimp only [expandPreSpec, expandReachQ]; simp [hctot, hownc, hcin]
      · dsimp only [expandPreSpec, expandReachQ]
        have hnot : ¬ expandTotIn Q qs + (c - Q.numInner) < expandTotIn Q qs := by omega
        simp only [hnot, ↓reduceIte]
        rw [Nat.add_sub_cancel_left, show Q.numInner + (c - Q.numInner) = c by omega]
        exact ⟨rfl, rfl⟩
    have hFinishEdge : ∀ (br2 : Bool) (_hpre : PreSubspace Q uNat ⊔
          Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔ spanList (qs u br2) =
          expandPreSpec Q qs w' ⊔ Submodule.span (ZMod 2) {vecZMod (P'.nodes ⟨w', hw'⟩).query}),
        expandReachQ Q qs (expandLift Q qs (Q.child u br2)) ∧
        expandPreSpec Q qs w' ⊔ Submodule.span (ZMod 2) {vecZMod (P'.nodes ⟨w', hw'⟩).query} =
          expandPreSpec Q qs (expandLift Q qs (Q.child u br2)) := by
      intro br2 hpre
      obtain ⟨hsp, hrc⟩ := hStepLift (Q.child u br2) (Q.child_lt u br2)
      rw [hsp, hrc, ← hpre]
      refine ⟨huReach.trans (.step u.isLt br2 rfl), ?_⟩
      by_cases hcin : Q.child u br2 < Q.numInner
      · exact hInner u br2 huReach hcin
      · obtain ⟨hqnil, hpeq⟩ := hSink u br2 huReach (Nat.le_of_not_lt hcin)
        rw [hqnil, spanList_nil, sup_bot_eq]; exact hpeq
    have hown_w : expandOwner Q qs 0 w' = uNat := rfl
    by_cases hoff0 : w' - expandBase Q qs uNat = 0
    · have hnd : P'.nodes ⟨w', hw'⟩ =
          { query := (Q.nodes u).query
            child0 := if 0 < (qs u false).length then expandBase Q qs uNat + 1
              else expandLift Q qs (Q.child u false)
            child1 := if 0 < (qs u true).length then expandBase Q qs uNat + 1 + (qs u false).length
              else expandLift Q qs (Q.child u true) } := by
        dsimp only [P', expandEdges]
        simp only [hown_w, hu, ↓reduceDIte, hoff0]
        rfl
      have hspecW : expandPreSpec Q qs w' = PreSubspace Q uNat := by
        dsimp only [expandPreSpec]
        simp only [hwTot, ↓reduceIte, hown_w, hu, ↓reduceDIte, hoff0, ↓reduceIte]
      cases br
      · by_cases hl0 : 0 < (qs u false).length
        · have hch : P'.child ⟨w', hw'⟩ false = expandBase Q qs uNat + 1 := by
            rw [show P'.child ⟨w', hw'⟩ false = (P'.nodes ⟨w', hw'⟩).child0 from rfl,
              congrArg LinearBPNode.child0 hnd]
            simp only [hl0, ↓reduceIte]
          have hnt : expandBase Q qs uNat + 1 < expandTotIn Q qs := by
            have hb := expandBase_succ_lt_totIn Q qs u
            dsimp only [expandBlockLen] at hb
            change expandBase Q qs uNat + (1 + (qs u false).length + (qs u true).length) ≤
              expandTotIn Q qs at hb
            omega
          have hown1 : expandOwner Q qs 0 (expandBase Q qs uNat + 1) = uNat :=
            expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen]; omega)
          rw [hch]
          refine ⟨by dsimp only [expandReachQ]; simpa [hnt, hown1] using huReach, ?_⟩
          rw [congrArg LinearBPNode.query hnd, hspecW]
          have hne0 : expandBase Q qs uNat + 1 - expandBase Q qs uNat ≠ 0 := by omega
          have h1le : expandBase Q qs uNat + 1 - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length := by
            dsimp only [u] at hl0; omega
          dsimp only [expandPreSpec]
          simp only [hnt, ↓reduceIte, hown1, hu, ↓reduceDIte, hne0, h1le]
          rw [show expandBase Q qs uNat + 1 - expandBase Q qs uNat - 1 = 0 by omega,
            List.take_zero, spanList_nil, sup_bot_eq]
        · have hlnil : qs u false = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
          have hch : P'.child ⟨w', hw'⟩ false = expandLift Q qs (Q.child u false) := by
            rw [show P'.child ⟨w', hw'⟩ false = (P'.nodes ⟨w', hw'⟩).child0 from rfl,
              congrArg LinearBPNode.child0 hnd]
            simp only [hl0, ↓reduceIte]
          rw [hch]
          apply hFinishEdge false
          rw [congrArg LinearBPNode.query hnd, hspecW, hlnil, spanList_nil, sup_bot_eq]
      · by_cases hl1 : 0 < (qs u true).length
        · have hch : P'.child ⟨w', hw'⟩ true = expandBase Q qs uNat + 1 + (qs u false).length := by
            rw [show P'.child ⟨w', hw'⟩ true = (P'.nodes ⟨w', hw'⟩).child1 from rfl,
              congrArg LinearBPNode.child1 hnd]
            simp only [hl1, ↓reduceIte]
          have hnt : expandBase Q qs uNat + 1 + (qs u false).length < expandTotIn Q qs := by
            have hb := expandBase_succ_lt_totIn Q qs u
            dsimp only [expandBlockLen] at hb
            change expandBase Q qs uNat + (1 + (qs u false).length + (qs u true).length) ≤
              expandTotIn Q qs at hb
            omega
          have hown1 : expandOwner Q qs 0 (expandBase Q qs uNat + 1 + (qs u false).length) = uNat := by
            rw [show expandBase Q qs uNat + 1 + (qs u false).length =
              expandBase Q qs uNat + (1 + (qs u false).length) by omega]
            exact expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen]; omega)
          rw [hch]
          refine ⟨by dsimp only [expandReachQ]; simpa [hnt, hown1] using huReach, ?_⟩
          rw [congrArg LinearBPNode.query hnd, hspecW]
          dsimp only [expandPreSpec]
          have hne0 : expandBase Q qs uNat + 1 + (qs u false).length - expandBase Q qs uNat ≠ 0 := by omega
          have hnle : ¬ (expandBase Q qs uNat + 1 + (qs u false).length - expandBase Q qs uNat ≤
              (qs ⟨uNat, hu⟩ false).length) := by dsimp only [u]; omega
          simp only [hnt, ↓reduceIte, hown1, hu, ↓reduceDIte, hne0, hnle]
          rw [show expandBase Q qs uNat + 1 + (qs u false).length - expandBase Q qs uNat -
              (1 + (qs ⟨uNat, hu⟩ false).length) = 0 by dsimp only [u]; omega,
            List.take_zero, spanList_nil, sup_bot_eq]
        · have hlnil : qs u true = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
          have hch : P'.child ⟨w', hw'⟩ true = expandLift Q qs (Q.child u true) := by
            rw [show P'.child ⟨w', hw'⟩ true = (P'.nodes ⟨w', hw'⟩).child1 from rfl,
              congrArg LinearBPNode.child1 hnd]
            simp only [hl1, ↓reduceIte]
          rw [hch]
          apply hFinishEdge true
          rw [congrArg LinearBPNode.query hnd, hspecW, hlnil, spanList_nil, sup_bot_eq]
    · by_cases hoff_l0 : w' - expandBase Q qs uNat ≤ (qs u false).length
      · set j := w' - expandBase Q qs uNat - 1
        have hj : j < (qs ⟨uNat, hu⟩ false).length := hoff_l0 |> fun _ => by
          change j < (qs u false).length; omega
        let qsf := qs ⟨uNat, hu⟩ false
        have hle_raw : w' - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length := hoff_l0
        have hspecW : expandPreSpec Q qs w' = PreSubspace Q uNat ⊔
            Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔ spanList (qsf.take j) := by
          dsimp only [expandPreSpec]
          simp only [hwTot, ↓reduceIte, hown_w, hu, ↓reduceDIte, hoff0, ↓reduceIte, hle_raw]
          dsimp only [qsf, u]
        have hnd : P'.nodes ⟨w', hw'⟩ =
            { query := qsf[j]
              child0 := if j + 1 < qsf.length then w' + 1 else expandLift Q qs (Q.child u false)
              child1 := if j + 1 < qsf.length then w' + 1 else expandLift Q qs (Q.child u false) } := by
          dsimp only [P', expandEdges]
          simp only [hown_w, hu, ↓reduceDIte, hoff0, hle_raw]
          dsimp only [qsf, u]
        by_cases hnxt : j + 1 < qsf.length
        · have hch : P'.child ⟨w', hw'⟩ br = w' + 1 := by
            cases br
            · rw [show P'.child ⟨w', hw'⟩ false = (P'.nodes ⟨w', hw'⟩).child0 from rfl,
                congrArg LinearBPNode.child0 hnd]
              simp only [hnxt, ↓reduceIte]
            · rw [show P'.child ⟨w', hw'⟩ true = (P'.nodes ⟨w', hw'⟩).child1 from rfl,
                congrArg LinearBPNode.child1 hnd]
              simp only [hnxt, ↓reduceIte]
          have hnt : w' + 1 < expandTotIn Q qs := by
            have hb := expandBase_succ_lt_totIn Q qs u
            dsimp only [expandBlockLen] at hb
            change expandBase Q qs uNat + (1 + qsf.length + (qs u true).length) ≤
              expandTotIn Q qs at hb
            change w' < expandBase Q qs uNat + (1 + qsf.length + (qs u true).length) at hhi
            omega
          have hown1 : expandOwner Q qs 0 (w' + 1) = uNat := by
            rw [show w' + 1 = expandBase Q qs uNat + (w' - expandBase Q qs uNat + 1) by omega]
            exact expandOwner_zero_exact Q qs u
              (by dsimp only [expandBlockLen]
                  change w' - expandBase Q qs uNat + 1 < 1 + qsf.length + (qs u true).length
                  omega)
          rw [hch]
          refine ⟨by dsimp only [expandReachQ]; simpa [hnt, hown1] using huReach, ?_⟩
          rw [congrArg LinearBPNode.query hnd, hspecW]
          dsimp only [expandPreSpec]
          simp only [hnt, ↓reduceIte, hown1, hu, ↓reduceDIte,
            show ¬ (w' + 1 - expandBase Q qs uNat = 0) by omega,
            show w' + 1 - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length by
              change w' + 1 - expandBase Q qs uNat ≤ qsf.length; omega]
          rw [show w' + 1 - expandBase Q qs uNat - 1 = j + 1 by omega,
            list_take_succ_eq qsf hj, spanList_append, sup_assoc]
          congr 1; congr 1; ext z; simp [spanList, Submodule.mem_span_singleton]
        · have htake : qsf.take (j + 1) = qsf := by
            change j < qsf.length at hj
            rw [show j + 1 = qsf.length by omega, List.take_length]
          have hch : P'.child ⟨w', hw'⟩ br = expandLift Q qs (Q.child u false) := by
            cases br
            · rw [show P'.child ⟨w', hw'⟩ false = (P'.nodes ⟨w', hw'⟩).child0 from rfl,
                congrArg LinearBPNode.child0 hnd]
              simp only [hnxt, ↓reduceIte]
            · rw [show P'.child ⟨w', hw'⟩ true = (P'.nodes ⟨w', hw'⟩).child1 from rfl,
                congrArg LinearBPNode.child1 hnd]
              simp only [hnxt, ↓reduceIte]
          rw [hch]
          apply hFinishEdge false
          rw [congrArg LinearBPNode.query hnd, hspecW, sup_assoc]
          dsimp only [u, qsf] at htake ⊢
          rw [spanList_append_last_eq (qs ⟨uNat, hu⟩ false) j hj htake]
          simp only [sup_assoc]
      · have hoff_lt : w' - expandBase Q qs uNat <
            1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by
          have hhi' : w' < expandBase Q qs uNat +
              (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) := hhi
          omega
        have hnle_raw : ¬ (w' - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length) := hoff_l0
        set j := w' - expandBase Q qs uNat - (1 + (qs u false).length)
        have hj : j < (qs ⟨uNat, hu⟩ true).length := by
          have hhi' : w' < expandBase Q qs uNat +
              (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) := hhi
          dsimp only [j, u] at hoff_l0 ⊢; omega
        let qst := qs ⟨uNat, hu⟩ true
        have hspecW : expandPreSpec Q qs w' = PreSubspace Q uNat ⊔
            Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔ spanList (qst.take j) := by
          dsimp only [expandPreSpec]
          simp only [hwTot, ↓reduceIte, hown_w, hu, ↓reduceDIte, hoff0, ↓reduceIte, hnle_raw]
          rfl
        have hnd : P'.nodes ⟨w', hw'⟩ =
            { query := qst[j]
              child0 := if j + 1 < qst.length then w' + 1 else expandLift Q qs (Q.child u true)
              child1 := if j + 1 < qst.length then w' + 1 else expandLift Q qs (Q.child u true) } := by
          dsimp only [P', expandEdges]
          simp only [hown_w, hu, ↓reduceDIte, hoff0, hnle_raw, hoff_lt]
          rfl
        by_cases hnxt : j + 1 < qst.length
        · have hch : P'.child ⟨w', hw'⟩ br = w' + 1 := by
            cases br
            · rw [show P'.child ⟨w', hw'⟩ false = (P'.nodes ⟨w', hw'⟩).child0 from rfl,
                congrArg LinearBPNode.child0 hnd]
              simp only [hnxt, ↓reduceIte]
            · rw [show P'.child ⟨w', hw'⟩ true = (P'.nodes ⟨w', hw'⟩).child1 from rfl,
                congrArg LinearBPNode.child1 hnd]
              simp only [hnxt, ↓reduceIte]
          have hnt : w' + 1 < expandTotIn Q qs := by
            have hb := expandBase_succ_lt_totIn Q qs u
            dsimp only [expandBlockLen] at hb
            change expandBase Q qs uNat + (1 + (qs u false).length + qst.length) ≤
              expandTotIn Q qs at hb
            change w' < expandBase Q qs uNat + (1 + (qs u false).length + qst.length) at hhi
            omega
          have hown1 : expandOwner Q qs 0 (w' + 1) = uNat := by
            rw [show w' + 1 = expandBase Q qs uNat + (w' - expandBase Q qs uNat + 1) by omega]
            exact expandOwner_zero_exact Q qs u
              (by dsimp only [expandBlockLen]
                  change w' - expandBase Q qs uNat + 1 <
                    1 + (qs u false).length + qst.length; omega)
          rw [hch]
          refine ⟨by dsimp only [expandReachQ]; simpa [hnt, hown1] using huReach, ?_⟩
          rw [congrArg LinearBPNode.query hnd, hspecW]
          dsimp only [expandPreSpec]
          simp only [hnt, ↓reduceIte, hown1, hu, ↓reduceDIte,
            show ¬ (w' + 1 - expandBase Q qs uNat = 0) by omega,
            show ¬ (w' + 1 - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length) by
              change ¬ (w' + 1 - expandBase Q qs uNat ≤ (qs u false).length); omega]
          rw [show w' + 1 - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length) =
              j + 1 by dsimp only [j, u]; omega,
            list_take_succ_eq qst hj, spanList_append, sup_assoc]
          congr 1; congr 1; ext z; simp [spanList, Submodule.mem_span_singleton]
        · have htake : qst.take (j + 1) = qst := by
            change j < qst.length at hj
            rw [show j + 1 = qst.length by omega, List.take_length]
          have hch : P'.child ⟨w', hw'⟩ br = expandLift Q qs (Q.child u true) := by
            cases br
            · rw [show P'.child ⟨w', hw'⟩ false = (P'.nodes ⟨w', hw'⟩).child0 from rfl,
                congrArg LinearBPNode.child0 hnd]
              simp only [hnxt, ↓reduceIte]
            · rw [show P'.child ⟨w', hw'⟩ true = (P'.nodes ⟨w', hw'⟩).child1 from rfl,
                congrArg LinearBPNode.child1 hnd]
              simp only [hnxt, ↓reduceIte]
          rw [hch]
          apply hFinishEdge true
          rw [congrArg LinearBPNode.query hnd, hspecW, sup_assoc]
          dsimp only [u, qst] at htake ⊢
          rw [spanList_append_last_eq (qs ⟨uNat, hu⟩ true) j hj htake]
          simp only [sup_assoc]
  have hrec : ∀ k {v' : Nat} (p' : BPPath P' 0 v'), p'.length = k →
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v' := by
    intro k
    induction k with
    | zero =>
        intro v' p' hp0
        cases p' with
        | nil v' hv' =>
            have htot0 : expandBase Q qs 0 = 0 := by dsimp only [expandBase]; simp
            by_cases h0 : Q.numInner = 0
            · have htin : expandTotIn Q qs = 0 := by dsimp only [expandTotIn]; rw [h0]; exact htot0
              have hnot : ¬ 0 < expandTotIn Q qs := by omega
              dsimp only [expandReachQ, expandPreSpec]
              simp only [hnot, ↓reduceIte, htin, Nat.sub_zero, h0, Nat.add_zero]
              refine ⟨.refl Q Q.nonempty, ?_⟩
              rw [preSubspace_root]; dsimp only [BPPath.querySpan, BPPath.queries]
              rw [← spanList_nil n]; rfl
            · have hpos := Nat.pos_of_ne_zero h0
              have htin : 0 < expandTotIn Q qs := by
                have hb := expandBase_succ_lt_totIn Q qs ⟨0, hpos⟩; dsimp only [expandBlockLen] at hb; omega
              have hown0 : expandOwner Q qs 0 0 = 0 := by
                rw [← htot0, ← Nat.add_zero (expandBase Q qs 0)]
                exact expandOwner_zero_exact Q qs ⟨0, hpos⟩ (by dsimp only [expandBlockLen]; omega)
              dsimp only [expandReachQ, expandPreSpec]
              simp only [htin, ↓reduceIte, hown0, hpos, ↓reduceDIte, Nat.zero_sub]
              refine ⟨.refl Q Q.nonempty, ?_⟩
              rw [preSubspace_root]; dsimp only [BPPath.querySpan, BPPath.queries]
              rw [← spanList_nil n]; rfl
        | cons _ _ _ _ => simp [BPPath.length] at hp0
    | succ k ih =>
        intro v' p' hpk
        obtain ⟨w', hw', br, hc, pref, hlen, _, hsp⟩ := bpPath_split_last p' hpk
        obtain ⟨hwReach, hpref_sp⟩ := ih pref hlen
        obtain ⟨hvReach, hstep_sp⟩ := hStepTarget w' hw' br hwReach
        rw [hc] at hvReach hstep_sp
        exact ⟨hvReach, by rw [hsp, hpref_sp, hstep_sp]⟩
  intro v' p'; exact hrec p'.length p' rfl

private theorem expandEdges_step_target {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (w' : Fin (expandEdges Q qs).numInner) (br : Bool) :
    let P' := expandEdges Q qs
    let uNat := expandOwner Q qs 0 w'.val
    CanReach Q (expandNodeTarget Q qs w'.val) (expandNodeTarget Q qs (P'.child w' br)) ∧
    (0 < w'.val - expandBase Q qs uNat →
      let hu := (expandOwner_spec Q qs 0 w'.val (Nat.zero_le _) (by simp [expandBase]) w'.isLt).1
      let off := w'.val - expandBase Q qs uNat
      let l0 := (qs ⟨uNat, hu⟩ false).length
      let c' := P'.child w' br
      if off ≤ l0 then
        c' = expandLift Q qs (Q.child ⟨uNat, hu⟩ false) ∨
        (c' < expandTotIn Q qs ∧ expandOwner Q qs 0 c' = uNat ∧
          off < c' - expandBase Q qs uNat ∧ c' - expandBase Q qs uNat ≤ l0)
      else
        c' = expandLift Q qs (Q.child ⟨uNat, hu⟩ true) ∨
        (c' < expandTotIn Q qs ∧ expandOwner Q qs 0 c' = uNat ∧
          l0 < c' - expandBase Q qs uNat ∧ off < c' - expandBase Q qs uNat)) := by
  dsimp only at *
  rcases w' with ⟨wNat, hwNat⟩
  have hwTot : wNat < expandTotIn Q qs := hwNat
  let wFin : Fin (expandTotIn Q qs) := ⟨wNat, hwTot⟩
  let uNat := expandOwner Q qs 0 wNat
  obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 wNat (Nat.zero_le _) (by simp [expandBase]) hwTot
  let u : Fin Q.numInner := ⟨uNat, hu⟩
  rw [expandBase_succ_fin Q qs u] at hhi; dsimp only [expandBlockLen, u] at hhi
  have hNT_w : expandNodeTarget Q qs wNat = uNat := by
    dsimp only [expandNodeTarget]; simp only [hwTot, ↓reduceIte]; rfl
  have hNT_lift : ∀ (c : Nat) (_hc : c < Q.size), expandNodeTarget Q qs (expandLift Q qs c) = c := by
    intro c _; dsimp only [expandNodeTarget, expandLift]
    by_cases hc : c < Q.numInner
    · simp only [hc, ↓reduceIte]
      have hctot : expandBase Q qs c < expandTotIn Q qs := by
        have hb := expandBase_succ_lt_totIn Q qs ⟨c, hc⟩; dsimp only [expandBlockLen] at hb; omega
      have hownc : expandOwner Q qs 0 (expandBase Q qs c) = c := by
        rw [← Nat.add_zero (expandBase Q qs c)]
        exact expandOwner_zero_exact Q qs ⟨c, hc⟩ (by dsimp only [expandBlockLen]; omega)
      simp only [hctot, ↓reduceIte, hownc]
    · simp only [hc, ↓reduceIte]
      have hnot : ¬ expandTotIn Q qs + (c - Q.numInner) < expandTotIn Q qs := by omega
      simp only [hnot, ↓reduceIte]
      rw [Nat.add_sub_cancel_left]; omega
  have hown_w : expandOwner Q qs 0 wNat = uNat := rfl
  have hNT_same : ∀ (z : Nat) (hz : z - expandBase Q qs uNat < expandBlockLen Q qs u),
      expandNodeTarget Q qs (expandBase Q qs uNat + (z - expandBase Q qs uNat)) = uNat := by
    intro z hz
    have hlt : expandBase Q qs uNat + (z - expandBase Q qs uNat) < expandTotIn Q qs := by
      have hb := expandBase_succ_lt_totIn Q qs u
      dsimp only [expandBlockLen, u] at hz hb ⊢; omega
    dsimp only [expandNodeTarget]; simp only [hlt, ↓reduceIte]
    exact expandOwner_zero_exact Q qs u hz
  have hNT_next : ∀ z : Nat, z - expandBase Q qs uNat < expandBlockLen Q qs u → expandBase Q qs uNat ≤ z →
      CanReach Q uNat (expandNodeTarget Q qs z) := by
    intro z hz hzl
    have h := hNT_same z hz
    rw [show expandBase Q qs uNat + (z - expandBase Q qs uNat) = z by omega] at h
    rw [h]; exact .refl Q (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _))
  have hch_eq : (expandEdges Q qs).child ⟨wNat, hwNat⟩ br = (expandEdges Q qs).child ⟨wNat, hwTot⟩ br :=
    rfl
  have hu' : uNat < Q.numInner := hu
  have hNT_lift0 :
      expandNodeTarget Q qs (expandLift Q qs (Q.nodes ⟨uNat, hu⟩).child0) =
        (Q.nodes ⟨uNat, hu⟩).child0 :=
    hNT_lift _ (Q.child_lt ⟨uNat, hu⟩ false)
  have hNT_lift1 :
      expandNodeTarget Q qs (expandLift Q qs (Q.nodes ⟨uNat, hu⟩).child1) =
        (Q.nodes ⟨uNat, hu⟩).child1 :=
    hNT_lift _ (Q.child_lt ⟨uNat, hu⟩ true)
  constructor
  · rw [hNT_w, hch_eq]
    cases br <;> simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, expandEdges] <;>
      simp only [hown_w, hu', ↓reduceDIte]
    · by_cases h0 : wNat - expandBase Q qs uNat = 0
      · simp only [h0, ↓reduceDIte]
        by_cases hb0 : 0 < (qs ⟨uNat, hu⟩ false).length
        · simp only [hb0, ↓reduceIte]
          exact hNT_next _ (by dsimp only [expandBlockLen, u] at hb0 ⊢; omega) (by omega)
        · simp only [hb0, ↓reduceIte, hNT_lift0]
          exact CanReach.step hu false rfl
      · simp only [h0, ↓reduceDIte]
        by_cases hle0 : wNat - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
        · simp only [hle0, ↓reduceDIte]
          by_cases hnxt : wNat - expandBase Q qs uNat - 1 + 1 < (qs ⟨uNat, hu⟩ false).length
          · simp only [hnxt, ↓reduceIte]
            exact hNT_next _ (by dsimp only [expandBlockLen, u] at hlo hnxt ⊢; omega) (by omega)
          · simp only [hnxt, ↓reduceIte, hNT_lift0]
            exact CanReach.step hu false rfl
        · have hlt1 : wNat - expandBase Q qs uNat <
              1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by
            change wNat < expandBase Q qs uNat +
              (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) at hhi
            omega
          simp only [hle0, ↓reduceDIte, hlt1]
          by_cases hnxt : wNat - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length) + 1 <
              (qs ⟨uNat, hu⟩ true).length
          · simp only [hnxt, ↓reduceIte]
            exact hNT_next _ (by dsimp only [expandBlockLen, u] at hlo hnxt ⊢; omega) (by omega)
          · simp only [hnxt, ↓reduceIte, hNT_lift1]
            exact CanReach.step hu true rfl
    · by_cases h0 : wNat - expandBase Q qs uNat = 0
      · simp only [h0, ↓reduceDIte]
        by_cases hb1 : 0 < (qs ⟨uNat, hu⟩ true).length
        · simp only [hb1, ↓reduceIte]
          exact hNT_next _ (by dsimp only [expandBlockLen, u] at hb1 ⊢; omega) (by omega)
        · simp only [hb1, ↓reduceIte, hNT_lift1]
          exact CanReach.step hu true rfl
      · simp only [h0, ↓reduceDIte]
        by_cases hle0 : wNat - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
        · simp only [hle0, ↓reduceDIte]
          by_cases hnxt : wNat - expandBase Q qs uNat - 1 + 1 < (qs ⟨uNat, hu⟩ false).length
          · simp only [hnxt, ↓reduceIte]
            exact hNT_next _ (by dsimp only [expandBlockLen, u] at hlo hnxt ⊢; omega) (by omega)
          · simp only [hnxt, ↓reduceIte, hNT_lift0]
            exact CanReach.step hu false rfl
        · have hlt1 : wNat - expandBase Q qs uNat <
              1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by
            change wNat < expandBase Q qs uNat +
              (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) at hhi
            omega
          simp only [hle0, ↓reduceDIte, hlt1]
          by_cases hnxt : wNat - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length) + 1 <
              (qs ⟨uNat, hu⟩ true).length
          · simp only [hnxt, ↓reduceIte]
            exact hNT_next _ (by dsimp only [expandBlockLen, u] at hlo hnxt ⊢; omega) (by omega)
          · simp only [hnxt, ↓reduceIte, hNT_lift1]
            exact CanReach.step hu true rfl
  · intro hoff_pos
    dsimp only at hoff_pos
    rw [show expandOwner Q qs 0 wNat = uNat from rfl] at hoff_pos
    rw [hch_eq]
    cases br <;> simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, expandEdges] <;>
      simp only [hown_w, hu', ↓reduceDIte] <;>
      (have hne0 : ¬ (wNat - expandBase Q qs uNat = 0) := by omega
       simp only [hne0, ↓reduceDIte]
       by_cases hle0 : wNat - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
       · simp only [hle0, ↓reduceDIte]
         by_cases hnxt : wNat - expandBase Q qs uNat - 1 + 1 < (qs ⟨uNat, hu⟩ false).length
         · right
           have hlt_in : wNat + 1 < expandTotIn Q qs := by
             have hb := expandBase_succ_lt_totIn Q qs u
             dsimp only [expandBlockLen, u] at hb hlo hle0 hnxt ⊢; omega
           have hown1 : expandOwner Q qs 0 (wNat + 1) = uNat := by
             rw [show wNat + 1 = expandBase Q qs uNat + (wNat - expandBase Q qs uNat + 1) by omega]
             exact expandOwner_zero_exact Q qs u
               (by dsimp only [expandBlockLen, u] at hlo hle0 hnxt ⊢; omega)
           simp only [hnxt, ↓reduceIte]; exact ⟨hlt_in, hown1, by omega, by omega⟩
         · left; simp only [hnxt, ↓reduceIte]
       · have hlt1 : wNat - expandBase Q qs uNat <
             1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by
           change wNat < expandBase Q qs uNat +
             (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) at hhi
           omega
         simp only [hle0, ↓reduceDIte, hlt1]
         by_cases hnxt : wNat - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length) + 1 <
             (qs ⟨uNat, hu⟩ true).length
         · right
           have hlt_in : wNat + 1 < expandTotIn Q qs := by
             have hb := expandBase_succ_lt_totIn Q qs u
             dsimp only [expandBlockLen, u] at hb hlo hlt1 hnxt ⊢; omega
           have hown1 : expandOwner Q qs 0 (wNat + 1) = uNat := by
             rw [show wNat + 1 = expandBase Q qs uNat + (wNat - expandBase Q qs uNat + 1) by omega]
             exact expandOwner_zero_exact Q qs u
               (by dsimp only [expandBlockLen, u] at hlo hlt1 hnxt ⊢; omega)
           simp only [hnxt, ↓reduceIte]; exact ⟨hlt_in, hown1, by omega, by omega⟩
         · left; simp only [hnxt, ↓reduceIte])

private theorem expandEdges_path_target {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) :
    ∀ {a b : Nat} (_p : BPPath (expandEdges Q qs) a b),
      CanReach Q (expandNodeTarget Q qs a) (expandNodeTarget Q qs b) := by
  intro a b p
  induction p with
  | nil v hv =>
      refine .refl Q ?_
      dsimp only [expandNodeTarget]; split_ifs with h
      · exact Nat.lt_of_lt_of_le (expandOwner_spec Q qs 0 v (Nat.zero_le _)
          (by simp [expandBase]) h).1 (Nat.le_add_right _ _)
      · change v < expandTotIn Q qs + Q.numSinks at hv
        change Q.numInner + (v - expandTotIn Q qs) < Q.numInner + Q.numSinks; omega
  | cons hu br hc rest ih =>
      have h1 := (expandEdges_step_target Q qs ⟨_, hu⟩ br).1
      rw [hc] at h1; exact h1.trans ih

private theorem expandEdges_effPost_sub {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (v' : Nat) :
    EffPostSubspace (expandEdges Q qs) v' ≤ PostSubspace Q (expandNodeTarget Q qs v') := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨⟨xv, hxv⟩, hx_r, hx_ne, rfl⟩
  have hx_tot : xv < expandTotIn Q qs := hxv
  obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 xv (Nat.zero_le _) (by simp [expandBase]) hx_tot
  have hoff0 : xv - expandBase Q qs (expandOwner Q qs 0 xv) = 0 := by
    by_contra hnz
    dsimp only [expandEdges] at hx_ne; simp only [hu, ↓reduceDIte] at hx_ne
    rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
    simp only [hnz, ↓reduceDIte] at hx_ne; split_ifs at hx_ne <;> exact hx_ne rfl
  have hq : ((expandEdges Q qs).nodes ⟨xv, hxv⟩).query =
      (Q.nodes ⟨expandOwner Q qs 0 xv, hu⟩).query := by
    dsimp only [expandEdges]; simp only [hu, ↓reduceDIte]; simp [hoff0]
  have hrQ : CanReach Q (expandNodeTarget Q qs v') (expandOwner Q qs 0 xv) := by
    have h := expandEdges_path_target Q qs hx_r.some
    rwa [show expandNodeTarget Q qs xv = expandOwner Q qs 0 xv by
      simp [expandNodeTarget, hx_tot]] at h
  rw [hq]; exact Submodule.subset_span ⟨⟨expandOwner Q qs 0 xv, hu⟩, hrQ, rfl⟩

private theorem expandEdges_effPost_chain_sub {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) {u : Fin Q.numInner} {b : Bool}
    {v' : Nat} (hv_in : v' < expandTotIn Q qs) (hown : expandOwner Q qs 0 v' = u.val)
    (hoff_pos : 0 < v' - expandBase Q qs u.val)
    (hbranch : if b then (qs u false).length < v' - expandBase Q qs u.val
               else v' - expandBase Q qs u.val ≤ (qs u false).length) :
    EffPostSubspace (expandEdges Q qs) v' ≤ PostSubspace Q (Q.child u b) := by
  refine Submodule.span_le.mpr ?_
  rintro z ⟨⟨xv, hxv⟩, hx_r, hx_ne, rfl⟩
  have hx_tot : xv < expandTotIn Q qs := hxv
  obtain ⟨hux, hlox, hhix⟩ := expandOwner_spec Q qs 0 xv (Nat.zero_le _) (by simp [expandBase]) hx_tot
  have hoffx : xv - expandBase Q qs (expandOwner Q qs 0 xv) = 0 := by
    by_contra hnz
    dsimp only [expandEdges] at hx_ne; simp only [hux, ↓reduceDIte] at hx_ne
    rw [expandBase_succ Q qs hux] at hhix; dsimp only [expandBlockLen] at hhix
    simp only [hnz, ↓reduceDIte] at hx_ne; split_ifs at hx_ne <;> exact hx_ne rfl
  have hq : ((expandEdges Q qs).nodes ⟨xv, hxv⟩).query =
      (Q.nodes ⟨expandOwner Q qs 0 xv, hux⟩).query := by
    dsimp only [expandEdges]; simp only [hux, ↓reduceDIte]; simp [hoffx]
  have hreach_lift : ∀ (c : Nat) (_hc : c < Q.size) (p : BPPath (expandEdges Q qs) (expandLift Q qs c) xv),
      CanReach Q c (expandOwner Q qs 0 xv) := by
    intro c _ p
    have h := expandEdges_path_target Q qs p
    rwa [show expandNodeTarget Q qs (expandLift Q qs c) = c by
      dsimp only [expandNodeTarget, expandLift]
      by_cases hcin : c < Q.numInner
      · simp only [hcin, ↓reduceIte]
        have hm_tot : expandBase Q qs c < expandTotIn Q qs := by
          have hb := expandBase_succ_lt_totIn Q qs ⟨c, hcin⟩
          dsimp only [expandBlockLen] at hb; omega
        have hown_c : expandOwner Q qs 0 (expandBase Q qs c) = c := by
          rw [← Nat.add_zero (expandBase Q qs c)]
          exact expandOwner_zero_exact Q qs ⟨c, hcin⟩ (by dsimp only [expandBlockLen]; omega)
        simp only [hm_tot, ↓reduceIte, hown_c]
      · simp only [hcin, ↓reduceIte]
        have hnot : ¬ expandTotIn Q qs + (c - Q.numInner) < expandTotIn Q qs := by omega
        simp only [hnot, ↓reduceIte]; omega,
      show expandNodeTarget Q qs xv = expandOwner Q qs 0 xv by
        simp [expandNodeTarget, hx_tot]] at h
  have hreach_child : ∀ {w' y : Nat} (p : BPPath (expandEdges Q qs) w' y), y = xv →
      w' < expandTotIn Q qs → expandOwner Q qs 0 w' = u.val → 0 < w' - expandBase Q qs u.val →
      (if b then (qs u false).length < w' - expandBase Q qs u.val
       else w' - expandBase Q qs u.val ≤ (qs u false).length) →
      CanReach Q (Q.child u b) (expandOwner Q qs 0 xv) := by
    intro w' y p
    induction p with
    | nil _ _ => rintro rfl _ hownw hoffw _; rw [hownw] at hoffx; omega
    | @cons w0 mid y_end hw0 br hc rest ih =>
        intro hy hw_tot hown0 hoff0 hbr0
        have hstep := (expandEdges_step_target Q qs ⟨w0, hw0⟩ br).2
        simp only [hown0, Fin.eta] at hstep
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hbr0
          have hstep0 := hstep hoff0; simp only [hbr0, ↓reduceIte] at hstep0
          rcases hstep0 with hlift | ⟨hmtot, hmown, _, hmle⟩
          · rw [← hc, hlift] at rest; exact hreach_lift _ (Q.child_lt u false) (hy ▸ rest)
          · exact ih hy (hc ▸ hmtot) (hc ▸ hmown) (by rw [← hc]; omega) (by simpa [← hc] using hmle)
        · have hnotle : ¬ w0 - expandBase Q qs u.val ≤ (qs u false).length := by
            simp only [↓reduceIte] at hbr0; omega
          have hstep1 := hstep hoff0; simp only [hnotle, ↓reduceIte] at hstep1
          rcases hstep1 with hlift | ⟨hmtot, hmown, hm_gt, _⟩
          · rw [← hc, hlift] at rest; exact hreach_lift _ (Q.child_lt u true) (hy ▸ rest)
          · exact ih hy (hc ▸ hmtot) (hc ▸ hmown) (by rw [← hc]; omega) (by simpa [← hc] using hm_gt)
  rw [hq]
  exact Submodule.subset_span ⟨⟨expandOwner Q qs 0 xv, hux⟩,
    hreach_child hx_r.some rfl hv_in hown hoff_pos hbranch, rfl⟩

private theorem mkFullBP_size_bounds {n : Nat} {P : LinearBP n}
    (hwQ : IsWeaklyReadOnce (splitSinks P)) :
    (mkFullBP P).size ≤ (2 * n + 1) * P.size ∧ (1 ≤ n → (mkFullBP P).size ≤ 3 * n * P.size) := by
  let Q := splitSinks P; let qs := mkFullQs Q; let P' := mkFullBP P
  by_cases h0 : P.numInner = 0
  · have hP'sz : P'.size = 1 := by
      dsimp only [P', mkFullBP, expandEdges, LinearBP.size, expandTotIn, expandBase, Q, splitSinks]
      simp [h0]
    have hPpos := P.nonempty
    rw [hP'sz]; exact ⟨by nlinarith, fun hn1 => by nlinarith⟩
  · have hposP : 0 < P.numInner := Nat.pos_of_ne_zero h0
    have hn1 : 1 ≤ n := by
      by_contra hn0
      have h0n : n = 0 := by omega
      subst h0n
      have hqmem : vecZMod (Q.nodes ⟨0, hposP⟩).query ∈ PreSubspace Q 0 := by
        have hz : vecZMod (Q.nodes ⟨0, hposP⟩).query = 0 := by ext i; exact Fin.elim0 i
        rw [hz]; exact (PreSubspace Q 0).zero_mem
      exact hwQ ⟨0, hposP⟩ (.refl Q (Nat.lt_of_lt_of_le hposP (Nat.le_add_right _ _))) hqmem
    have hlen_le : ∀ (u : Fin Q.numInner) (b : Bool), (qs u b).length ≤ n - 1 := by
      intro u b; dsimp only [qs, mkFullQs]; split_ifs with h
      · let hsub := extendSubspaceList
          (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
          (PreSubspace Q (Q.child u b)) (preSubspace_edge_le Q h.1 b)
        have hq0 : (Q.nodes u).query ≠ vecZero n := fun hz =>
          hwQ u h.1 (by rw [hz, vecZMod_zero]; exact (PreSubspace Q u.val).zero_mem)
        have hdim1 : 1 ≤ Module.finrank (ZMod 2)
            ↥(PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query}) := by
          have := Submodule.finrank_mono
            (le_sup_right : Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ≤
              PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
          have hfin : Module.finrank (ZMod 2)
              ↥(Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query}) = 1 :=
            finrank_span_singleton fun hz =>
              hq0 (vecZMod_injective n (hz.trans (vecZMod_zero n).symm))
          rw [hfin] at this
          exact this
        change 1 ≤ subspaceDim (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
          at hdim1
        have hdimV : subspaceDim (PreSubspace Q (Q.child u b)) ≤ n :=
          (Submodule.finrank_le _).trans_eq (by simp)
        have hlen := hsub.2.1
        dsimp only [hsub] at hlen
        omega
      · simp
    have htot1 : expandTotIn Q qs ≤ P.numInner * (2 * n + 1 - 2) := by
      dsimp only [expandTotIn, expandBase, Q, splitSinks]
      calc ∑ i ∈ Finset.range P.numInner,
            (if h : i < P.numInner then expandBlockLen Q qs ⟨i, h⟩ else 0)
          ≤ ∑ _i ∈ Finset.range P.numInner, (2 * n + 1 - 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_range] at hi; simp only [hi, ↓reduceDIte]; dsimp only [expandBlockLen]
            have h0' := hlen_le ⟨i, hi⟩ false; have h1' := hlen_le ⟨i, hi⟩ true; omega
        _ = P.numInner * (2 * n + 1 - 2) := by simp
    have hQs : Q.numSinks = 2 * P.numInner := by
      dsimp only [Q, splitSinks]; rw [Nat.max_eq_right]; omega
    have hPsz : P.numInner ≤ P.size := Nat.le_add_right _ _
    dsimp only [P', mkFullBP, expandEdges, LinearBP.size]; rw [hQs]
    have hbd1 : expandTotIn Q qs + 2 * P.numInner ≤ (2 * n + 1) * P.numInner := by
      cases n with
      | zero => omega
      | succ m =>
          rw [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega] at htot1
          nlinarith
    refine ⟨hbd1.trans (Nat.mul_le_mul_left _ hPsz), fun _ => ?_⟩
    exact (hbd1.trans (Nat.mul_le_mul_left (2 * n + 1) hPsz)).trans
      (Nat.mul_le_mul_right P.size (by omega))

/-- **Repaired `Lemma 16` (`gpt22_lemma16_repaired_full_bp`):**
Every weakly or strongly read-once `P : LinearBP n` admits an equivalent full program
`P' = mkFullBP P` (`IsFullBP P'` on ALL reachable inner nodes AND sinks, fixing `[P2-GPT22-E6]`)
with `P'.size ≤ (2 * n + 1) * P.size` (`≤ 3 * n * P.size` for `1 ≤ n`), every reachable
antichain `A` of cardinality `≤ max 1 (2 * P.numInner) ≤ 2 * P.size`,
`IsWeaklyReadOnce P → IsWeaklyReadOnce P'`, and `IsStronglyReadOnce P → IsDownstreamOrthogonal P'`. -/
private theorem expandEdges_pre_eq {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (hInv : ∀ {v' : Nat} (p' : BPPath (expandEdges Q qs) 0 v'),
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v')
    {v' : Nat} (_hv' : v' < (expandEdges Q qs).size) (hr' : CanReach (expandEdges Q qs) 0 v') :
    PreSubspace (expandEdges Q qs) v' = expandPreSpec Q qs v' := by
  obtain ⟨p'⟩ := hr'
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro z ⟨u', b', ⟨p0⟩, ⟨p1⟩, rfl⟩
    let full := (p0.snoc u'.isLt b' rfl).append p1
    have hsp := (hInv full).2
    rw [← hsp]
    exact Submodule.subset_span ⟨((expandEdges Q qs).nodes u').query, by simp [full, BPPath.queries], rfl⟩
  · rw [← (hInv p').2]
    exact bpPath_querySpan_le_preSubspace p'

private theorem expandEdges_antichain_card {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (hUniqueSink : 0 < Q.numInner → ∀ s : Nat, Q.numInner ≤ s → s < Q.size →
      CanReach Q 0 s → ∃! p : Fin Q.numInner × Bool, Q.child p.1 p.2 = s)
    (hInv : ∀ {v' : Nat} (p' : BPPath (expandEdges Q qs) 0 v'),
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v')
    (A : Finset Nat) (hA : IsAntichain (expandEdges Q qs) A) :
    A.card ≤ max 1 (2 * Q.numInner) := by
  let P' := expandEdges Q qs
  rcases hA with ⟨hReachA, hAntiA⟩
  by_cases h0A : 0 ∈ A
  · have hsub : A ⊆ {0} := fun v hv => by
      rw [Finset.mem_singleton]; by_contra hne
      exact hAntiA 0 h0A v hv (Ne.symm hne) (hReachA v hv)
    exact ((Finset.card_le_card hsub).trans (by simp)).trans (le_max_left _ _)
  · by_cases hQi0 : Q.numInner = 0
    · have hP'in0 : P'.numInner = 0 := by
        dsimp only [P', expandEdges, expandTotIn, expandBase]; simp [hQi0]
      have hsub : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
        obtain ⟨p⟩ := hReachA v hv
        cases p with
        | nil _ _ => exact h0A hv
        | cons hu _ _ _ => exact absurd (hP'in0 ▸ hu) (Nat.not_lt_zero _)
      simp [hsub]
    · classical
      have hQpos : 0 < Q.numInner := Nat.pos_of_ne_zero hQi0
      have hbucket : ∀ v : A, ∃ eb : Fin Q.numInner × Bool,
          let off_b := if v.1 < expandTotIn Q qs then
              v.1 - expandBase Q qs (expandOwner Q qs 0 v.1)
            else 0
          (v.1 < expandTotIn Q qs ∧ expandOwner Q qs 0 v.1 = eb.1.val ∧ 0 < off_b ∧
            (if eb.2 then (qs eb.1 false).length < off_b
             else off_b ≤ (qs eb.1 false).length)) ∨
           v.1 = expandLift Q qs (Q.child eb.1 eb.2) := by
        intro ⟨v, hvA⟩
        have hrQ := (hInv (hReachA v hvA).some).1
        by_cases hlt : v < expandTotIn Q qs
        · obtain ⟨hu, hlo_v, _⟩ := expandOwner_spec Q qs 0 v (Nat.zero_le _) (by simp [expandBase]) hlt
          let u : Fin Q.numInner := ⟨expandOwner Q qs 0 v, hu⟩
          by_cases hoff0 : v - expandBase Q qs u.val = 0
          · have hu_pos : 0 < u.val := by
              by_contra hu0; have hu0' : u.val = 0 := by omega
              have hb0 : expandBase Q qs 0 = 0 := by dsimp only [expandBase]; simp
              have hu0' : expandOwner Q qs 0 v = 0 := by dsimp only [u] at hu0; omega
              dsimp only [u] at hoff0
              have hv0 : v = 0 := by rw [hu0', hb0] at hoff0 hlo_v; omega
              exact h0A (hv0 ▸ hvA)
            have hrU : CanReach Q 0 u.val := by
              dsimp only [expandReachQ] at hrQ; simpa [hlt] using hrQ
            obtain ⟨pU⟩ := hrU
            rcases bpPath_split_nonneg_len pU with ⟨h0u, _⟩ | ⟨w, hw, br, _, hc⟩
            · exfalso; omega
            · refine ⟨(⟨w, hw⟩, br), Or.inr ?_⟩
              dsimp only [expandLift]; rw [hc]; simp only [u.isLt, ↓reduceIte]
              dsimp only [u] at hoff0 hlo_v ⊢; omega
          · by_cases hle0 : v - expandBase Q qs u.val ≤ (qs u false).length
            · refine ⟨(u, false), Or.inl ⟨hlt, rfl, ?_, ?_⟩⟩
              · simpa [hlt] using Nat.pos_of_ne_zero hoff0
              · simpa [hlt] using hle0
            · refine ⟨(u, true), Or.inl ⟨hlt, rfl, ?_, ?_⟩⟩
              · simpa [hlt] using Nat.pos_of_ne_zero hoff0
              · simpa [hlt] using Nat.lt_of_not_le hle0
        · have hvge : expandTotIn Q qs ≤ v := Nat.le_of_not_lt hlt
          have hrS : CanReach Q 0 (Q.numInner + (v - expandTotIn Q qs)) := by
            dsimp only [expandReachQ] at hrQ; simpa [hlt] using hrQ
          have hlt_s := (hReachA v hvA).le_and_lt.2
          change v < expandTotIn Q qs + Q.numSinks at hlt_s
          have hs_ge : Q.numInner ≤ Q.numInner + (v - expandTotIn Q qs) := Nat.le_add_right _ _
          have hs_lt : Q.numInner + (v - expandTotIn Q qs) < Q.size := by
            change Q.numInner + (v - expandTotIn Q qs) < Q.numInner + Q.numSinks; omega
          obtain ⟨eb, hc, _⟩ := hUniqueSink hQpos _ hs_ge hs_lt hrS
          refine ⟨eb, Or.inr ?_⟩
          have hnot : ¬ Q.numInner + (v - expandTotIn Q qs) < Q.numInner := by omega
          dsimp only [expandLift]; rw [hc]; simp only [hnot, ↓reduceIte]; omega
      let fMap : A → Fin Q.numInner × Bool := fun v => Classical.choose (hbucket v)
      have hReachChain : ∀ (u : Fin Q.numInner) (b : Bool) (v1 v2 : Nat),
          ((v1 < expandTotIn Q qs ∧ expandOwner Q qs 0 v1 = u.val ∧
            0 < v1 - expandBase Q qs u.val ∧
            (if b then (qs u false).length < v1 - expandBase Q qs u.val
             else v1 - expandBase Q qs u.val ≤ (qs u false).length)) ∨
           v1 = expandLift Q qs (Q.child u b)) →
          ((v2 < expandTotIn Q qs ∧ expandOwner Q qs 0 v2 = u.val ∧
            0 < v2 - expandBase Q qs u.val ∧
            (if b then (qs u false).length < v2 - expandBase Q qs u.val
             else v2 - expandBase Q qs u.val ≤ (qs u false).length)) ∨
           v2 = expandLift Q qs (Q.child u b)) →
          v1 ≤ v2 → CanReach P' v1 v2 := by
        intro u b v1 v2 h1 h2 hle
        have hstep : ∀ k (x y : Nat),
            (x < expandTotIn Q qs ∧ expandOwner Q qs 0 x = u.val ∧
              0 < x - expandBase Q qs u.val ∧
              (if b then (qs u false).length < x - expandBase Q qs u.val
               else x - expandBase Q qs u.val ≤ (qs u false).length)) →
            ((y < expandTotIn Q qs ∧ expandOwner Q qs 0 y = u.val ∧
              0 < y - expandBase Q qs u.val ∧
              (if b then (qs u false).length < y - expandBase Q qs u.val
               else y - expandBase Q qs u.val ≤ (qs u false).length)) ∨
             y = expandLift Q qs (Q.child u b)) →
            x ≤ y → y - x ≤ k → CanReach P' x y := by
          intro k
          induction k with
          | zero =>
              intro x y hx _ _ _; have heq : x = y := by omega
              subst heq; exact .refl P' (Nat.lt_of_lt_of_le hx.1 (Nat.le_add_right _ _))
          | succ k ih =>
              intro x y hx hy hle0 _
              by_cases heq : x = y
              · subst heq; exact .refl P' (Nat.lt_of_lt_of_le hx.1 (Nat.le_add_right _ _))
              · have hx_lt : x < P'.numInner := hx.1
                have hnxt := (expandEdges_step_target Q qs ⟨x, hx_lt⟩ false).2
                simp only [hx.2.1, Fin.eta] at hnxt
                have hnxt' := hnxt hx.2.2.1
                cases b
                · have hxbr : x - expandBase Q qs u.val ≤ (qs u false).length := by
                    simpa using hx.2.2.2
                  simp only [hxbr, ↓reduceIte] at hnxt'
                  rcases hnxt' with hlift | hm
                  · have hy_eq : y = expandLift Q qs (Q.child u false) := by
                      rcases hy with hy' | hy'
                      · exfalso
                        obtain ⟨_, hlo_x, hhi_x⟩ := expandOwner_spec Q qs 0 x (Nat.zero_le _)
                          (by simp [expandBase]) hx.1
                        obtain ⟨_, hlo_y, hhi_y⟩ := expandOwner_spec Q qs 0 y (Nat.zero_le _)
                          (by simp [expandBase]) hy'.1
                        have hhi_y' : y < expandBase Q qs u.val + expandBlockLen Q qs u := by
                          rwa [← expandBase_succ_fin Q qs u, ← hy'.2.1]
                        have hb := expandBase_add_le_lift Q qs (Q.child_gt u false)
                        have hy_le : y - expandBase Q qs u.val ≤ (qs u false).length := by
                          simpa using hy'.2.2.2
                        have hlt0 : x - expandBase Q qs u.val - 1 + 1 < (qs u false).length := by
                          dsimp only [expandBlockLen] at hhi_y' hb; omega
                        have hc_eq : P'.child ⟨x, hx.1⟩ false = x + 1 := by
                          simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, P', expandEdges]
                          simp only [hx.2.1, u.isLt, ↓reduceDIte, Fin.eta]
                          have hne0 : ¬ (x - expandBase Q qs u.val = 0) := by omega
                          simp only [hne0, ↓reduceDIte, hxbr, hlt0, ↓reduceIte]
                        have hch_congr : P'.child ⟨x, hx_lt⟩ false = P'.child ⟨x, hx.1⟩ false := rfl
                        dsimp only [expandBlockLen] at hb hhi_y'
                        rw [hch_congr, hc_eq] at hlift; omega
                      · exact hy'
                    rw [← hlift] at hy_eq; exact hy_eq ▸ CanReach.step hx_lt false rfl
                  · have hc_eq : P'.child ⟨x, hx.1⟩ false = x + 1 := by
                      simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, P', expandEdges]
                      simp only [hx.2.1, u.isLt, ↓reduceDIte, Fin.eta]
                      have hne0 : ¬ (x - expandBase Q qs u.val = 0) := by omega
                      simp only [hne0, ↓reduceDIte, hxbr]
                      have hlt0 : x - expandBase Q qs u.val - 1 + 1 < (qs u false).length := by
                        by_contra hnot
                        have hch_lift : P'.child ⟨x, hx.1⟩ false = expandLift Q qs (Q.child u false) := by
                          simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, P', expandEdges]
                          simp only [hx.2.1, u.isLt, ↓reduceDIte, Fin.eta]
                          simp only [hne0, ↓reduceDIte, hxbr, hnot, ↓reduceIte]
                        have hbl := expandBase_add_le_lift Q qs (Q.child_gt u false)
                        obtain ⟨_, _, hhi_c⟩ := expandOwner_spec Q qs 0 (P'.child ⟨x, hx_lt⟩ false)
                          (Nat.zero_le _) (by simp [expandBase]) hm.1
                        have hhi_c' : P'.child ⟨x, hx_lt⟩ false <
                            expandBase Q qs u.val + expandBlockLen Q qs u := by
                          rwa [← expandBase_succ_fin Q qs u, ← hm.2.1]
                        dsimp only [expandBlockLen] at hbl hhi_c'
                        change P'.child ⟨x, hx.1⟩ false < _ at hhi_c'
                        rw [hch_lift] at hhi_c'; omega
                      simp [hlt0]
                    have hle_step : P'.child ⟨x, hx_lt⟩ false ≤ y := by
                      change P'.child ⟨x, hx.1⟩ false ≤ y; omega
                    exact (CanReach.step hx_lt false rfl).trans
                      (ih _ y ⟨hm.1, hm.2.1, Nat.lt_trans hx.2.2.1 (by simpa [P'] using hm.2.2.1),
                        by simpa [P'] using hm.2.2.2⟩ hy hle_step (by
                        change y - P'.child ⟨x, hx.1⟩ false ≤ k; omega))
                · have hnotle : ¬ (x - expandBase Q qs u.val ≤ (qs u false).length) := by
                    have hxb := hx.2.2.2; simp only [↓reduceIte] at hxb; omega
                  simp only [hnotle, ↓reduceIte] at hnxt'
                  rcases hnxt' with hlift | hm
                  · have hy_eq : y = expandLift Q qs (Q.child u true) := by
                      rcases hy with hy' | hy'
                      · exfalso
                        have hb := expandBase_add_le_lift Q qs (Q.child_gt u true)
                        obtain ⟨_, hlo_x, _⟩ := expandOwner_spec Q qs 0 x (Nat.zero_le _)
                          (by simp [expandBase]) hx.1
                        obtain ⟨_, hlo_y, hhi1⟩ := expandOwner_spec Q qs 0 y (Nat.zero_le _)
                          (by simp [expandBase]) hy'.1
                        have hhi1' : y < expandBase Q qs u.val + expandBlockLen Q qs u := by
                          rwa [← expandBase_succ_fin Q qs u, ← hy'.2.1]
                        have hx_gt : (qs u false).length < x - expandBase Q qs u.val := by
                          have hxb := hx.2.2.2; simp only [↓reduceIte] at hxb; exact hxb
                        have hlt1 : x - expandBase Q qs u.val - (1 + (qs u false).length) + 1 <
                            (qs u true).length := by
                          dsimp only [expandBlockLen] at hhi1'; omega
                        have hlt_in : x - expandBase Q qs u.val <
                            1 + (qs u false).length + (qs u true).length := by omega
                        have hne0 : ¬ (x - expandBase Q qs u.val = 0) := by omega
                        have hc_eq : P'.child ⟨x, hx.1⟩ false = x + 1 := by
                          simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, P', expandEdges]
                          simp only [hx.2.1, u.isLt, ↓reduceDIte, Fin.eta]
                          simp only [hne0, ↓reduceDIte, hnotle, hlt_in, hlt1, ↓reduceIte]
                        have hch_congr : P'.child ⟨x, hx_lt⟩ false = P'.child ⟨x, hx.1⟩ false := rfl
                        dsimp only [expandBlockLen] at hb hhi1'
                        rw [hch_congr, hc_eq] at hlift; omega
                      · exact hy'
                    rw [← hlift] at hy_eq; exact hy_eq ▸ CanReach.step hx_lt false rfl
                  · have hc_eq : P'.child ⟨x, hx.1⟩ false = x + 1 := by
                      simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, P', expandEdges]
                      simp only [hx.2.1, u.isLt, ↓reduceDIte, Fin.eta]
                      have hne0 : ¬ (x - expandBase Q qs u.val = 0) := by omega
                      have hlt1 : x - expandBase Q qs u.val <
                          1 + (qs u false).length + (qs u true).length := by
                        obtain ⟨_, _, hhi1⟩ := expandOwner_spec Q qs 0 x (Nat.zero_le _)
                          (by simp [expandBase]) hx.1
                        have hhi1' : x < expandBase Q qs u.val + expandBlockLen Q qs u := by
                          rwa [← expandBase_succ_fin Q qs u, ← hx.2.1]
                        dsimp only [expandBlockLen] at hhi1'; omega
                      simp only [hne0, ↓reduceDIte, hnotle, hlt1]
                      have hnxt1 : x - expandBase Q qs u.val - (1 + (qs u false).length) + 1 <
                          (qs u true).length := by
                        by_contra hnot
                        have hch_lift : P'.child ⟨x, hx.1⟩ false = expandLift Q qs (Q.child u true) := by
                          simp only [LinearBP.child, Bool.false_eq_true, ↓reduceIte, P', expandEdges]
                          simp only [hx.2.1, u.isLt, ↓reduceDIte, Fin.eta]
                          simp only [hne0, ↓reduceDIte, hnotle, hlt1, hnot, ↓reduceIte]
                        have hbl := expandBase_add_le_lift Q qs (Q.child_gt u true)
                        obtain ⟨_, _, hhi_c⟩ := expandOwner_spec Q qs 0 (P'.child ⟨x, hx_lt⟩ false)
                          (Nat.zero_le _) (by simp [expandBase]) hm.1
                        have hhi_c' : P'.child ⟨x, hx_lt⟩ false <
                            expandBase Q qs u.val + expandBlockLen Q qs u := by
                          rwa [← expandBase_succ_fin Q qs u, ← hm.2.1]
                        dsimp only [expandBlockLen] at hbl hhi_c'
                        change P'.child ⟨x, hx.1⟩ false < _ at hhi_c'
                        rw [hch_lift] at hhi_c'; omega
                      simp [hnxt1]
                    obtain ⟨_, hlo_x, _⟩ := expandOwner_spec Q qs 0 x (Nat.zero_le _)
                      (by simp [expandBase]) hx.1
                    have hch_congr : P'.child ⟨x, hx_lt⟩ false = P'.child ⟨x, hx.1⟩ false := rfl
                    exact (CanReach.step hx_lt false rfl).trans
                      (ih _ y ⟨hm.1, hm.2.1,
                        Nat.lt_trans (by omega : 0 < x - expandBase Q qs u.val)
                          (by simpa [P'] using hm.2.2.2),
                        by simp only [↓reduceIte]; exact hm.2.2.1⟩ hy
                        (by rw [hch_congr, hc_eq]; omega)
                        (by rw [hch_congr, hc_eq]; omega))
        rcases h1 with h1' | rfl
        · exact hstep (v2 - v1) v1 v2 h1' h2 hle (le_refl _)
        · rcases h2 with h2' | h2'
          · exfalso; have hb := expandBase_add_le_lift Q qs (Q.child_gt u b)
            obtain ⟨_, _, hhi2⟩ := expandOwner_spec Q qs 0 v2 (Nat.zero_le _)
              (by simp [expandBase]) h2'.1
            have hhi2_lt : v2 < expandBase Q qs u.val + expandBlockLen Q qs u := by
              rwa [← expandBase_succ_fin Q qs u, ← h2'.2.1]
            dsimp only [expandBlockLen] at hb hhi2_lt; omega
          · rw [h2']; exact .refl P' (expandLift_lt_size Q qs (Q.child_lt u b))
      have hinj : Function.Injective fMap := by
        have hunpack : ∀ {z : Nat} {p : Fin Q.numInner × Bool},
            (z < expandTotIn Q qs ∧ expandOwner Q qs 0 z = p.1.val ∧
              0 < (if z < expandTotIn Q qs then z - expandBase Q qs (expandOwner Q qs 0 z) else 0) ∧
              (if p.2 then (qs p.1 false).length <
                  (if z < expandTotIn Q qs then z - expandBase Q qs (expandOwner Q qs 0 z) else 0)
               else (if z < expandTotIn Q qs then z - expandBase Q qs (expandOwner Q qs 0 z) else 0) ≤
                  (qs p.1 false).length)) ∨
              z = expandLift Q qs (Q.child p.1 p.2) →
            (z < expandTotIn Q qs ∧ expandOwner Q qs 0 z = p.1.val ∧
              0 < z - expandBase Q qs p.1.val ∧
              (if p.2 then (qs p.1 false).length < z - expandBase Q qs p.1.val
               else z - expandBase Q qs p.1.val ≤ (qs p.1 false).length)) ∨
              z = expandLift Q qs (Q.child p.1 p.2) := by
          intro z p hz
          rcases hz with ⟨h1, h2, h3, h4⟩ | h
          · simp only [h1, ↓reduceIte, h2] at h3 h4
            exact Or.inl ⟨h1, h2, h3, h4⟩
          · exact Or.inr h
        intro x y heq
        have hx := Classical.choose_spec (hbucket x); have hy := Classical.choose_spec (hbucket y)
        dsimp only [fMap] at heq; rw [← heq] at hy
        dsimp only at hx hy
        have hx' := hunpack hx
        have hy' := hunpack hy
        rcases Nat.le_total x.1 y.1 with hxy | hyx
        · by_contra hne
          exact hAntiA x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
            (hReachChain (fMap x).1 (fMap x).2 x.1 y.1 hx' hy' hxy)
        · by_contra hne
          exact hAntiA y.1 y.2 x.1 x.2 (fun h => hne (Subtype.ext h.symm))
            (hReachChain (fMap x).1 (fMap x).2 y.1 x.1 hy' hx' hyx)
      have hcard := Fintype.card_le_of_injective fMap hinj
      simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
      rw [Nat.mul_comm] at hcard
      exact hcard.trans (le_max_right 1 (2 * Q.numInner))

private theorem expandEdges_node_query {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (v : Fin (expandEdges Q qs).numInner) :
    let uNat := expandOwner Q qs 0 v.val
    let hu := (expandOwner_spec Q qs 0 v.val (Nat.zero_le _) (by simp [expandBase]) v.isLt).1
    let off := v.val - expandBase Q qs uNat
    ((expandEdges Q qs).nodes v).query =
      if hzero : off = 0 then (Q.nodes ⟨uNat, hu⟩).query
      else if h0 : off ≤ (qs ⟨uNat, hu⟩ false).length then
        let qsf := qs ⟨uNat, hu⟩ false
        qsf[off - 1]'(by dsimp only [off, qsf, uNat] at *; omega)
      else
        let qst := qs ⟨uNat, hu⟩ true
        qst[off - (1 + (qs ⟨uNat, hu⟩ false).length)]'(by
          have hhi := (expandOwner_spec Q qs 0 v.val (Nat.zero_le _)
            (by simp [expandBase]) v.isLt).2.2
          rw [expandBase_succ Q qs hu] at hhi
          dsimp only [expandBlockLen, off, qst, uNat] at *; omega) := by
  rcases v with ⟨vNat, hvNat⟩
  have hvTot : vNat < expandTotIn Q qs := hvNat
  have hcongr : ((expandEdges Q qs).nodes ⟨vNat, hvNat⟩).query =
      ((expandEdges Q qs).nodes ⟨vNat, hvTot⟩).query := rfl
  rw [hcongr]
  dsimp only [expandEdges]
  have hu := (expandOwner_spec Q qs 0 vNat (Nat.zero_le _) (by simp [expandBase]) hvTot).1
  have hhi := (expandOwner_spec Q qs 0 vNat (Nat.zero_le _) (by simp [expandBase]) hvTot).2.2
  rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
  simp only [hu, ↓reduceDIte]
  by_cases h0 : vNat - expandBase Q qs (expandOwner Q qs 0 vNat) = 0
  · simp only [h0, ↓reduceDIte]
  · simp only [h0, ↓reduceDIte]
    by_cases hoff0 : vNat - expandBase Q qs (expandOwner Q qs 0 vNat) ≤
        (qs ⟨expandOwner Q qs 0 vNat, hu⟩ false).length
    · simp only [hoff0, ↓reduceDIte]
    · have hoff1 : vNat - expandBase Q qs (expandOwner Q qs 0 vNat) <
          1 + (qs ⟨expandOwner Q qs 0 vNat, hu⟩ false).length +
            (qs ⟨expandOwner Q qs 0 vNat, hu⟩ true).length := by omega
      simp only [hoff0, ↓reduceDIte, hoff1]

private theorem expandEdges_weaklyRO {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (hwQ : IsWeaklyReadOnce Q)
    (hSink : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.numInner ≤ Q.child u b →
      qs u b = [] ∧
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} =
        PreSubspace Q (Q.child u b))
    (hIndep : ∀ (u : Fin Q.numInner) (b : Bool),
      let qs_ub := qs u b
      ∀ (i : Fin qs_ub.length), CanReach Q 0 u.val → Q.child u b < Q.numInner →
      vecZMod qs_ub[i] ∉
        PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
          spanList (qs_ub.take i.val))
    (hInv : ∀ {v' : Nat} (p' : BPPath (expandEdges Q qs) 0 v'),
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v') :
    IsWeaklyReadOnce (expandEdges Q qs) := by
  intro v' hv'
  have hvTot : v'.val < expandTotIn Q qs := v'.isLt
  have hpre := expandEdges_pre_eq Q qs hInv (Nat.lt_of_lt_of_le hvTot (Nat.le_add_right _ _)) hv'
  have hreachQ := (hInv hv'.some).1
  obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v'.val (Nat.zero_le _) (by simp [expandBase]) hvTot
  rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
  set uNat := expandOwner Q qs 0 v'.val; let u : Fin Q.numInner := ⟨uNat, hu⟩
  have huReach : CanReach Q 0 uNat := by
    dsimp only [expandReachQ] at hreachQ; simpa [hvTot] using hreachQ
  have hown_v : expandOwner Q qs 0 v'.val = uNat := rfl
  rw [hpre]; dsimp only [expandPreSpec]
  simp only [hvTot, ↓reduceIte, hown_v, hu, ↓reduceDIte]
  rw [expandEdges_node_query Q qs v']
  dsimp only; simp only [hown_v]
  by_cases hoff0 : v'.val - expandBase Q qs uNat = 0
  · simp only [hoff0, ↓reduceDIte]; exact hwQ u huReach
  · simp only [hoff0, ↓reduceDIte]
    by_cases hle0 : v'.val - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
    · have hle0' : v'.val - expandBase Q qs uNat ≤ (qs u false).length := hle0
      have hpos0 : 0 < (qs u false).length := by omega
      have hc0 : Q.child u false < Q.numInner := by
        by_contra hnot
        rw [(hSink u false huReach (Nat.le_of_not_lt hnot)).1] at hpos0
        simp at hpos0
      simp only [hle0, ↓reduceDIte]
      have hsub := hIndep u false ⟨v'.val - expandBase Q qs uNat - 1, by omega⟩ huReach hc0
      exact hsub
    · have hlt1 : v'.val - expandBase Q qs uNat <
          1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by
        change v'.val < expandBase Q qs uNat +
          (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) at hhi
        omega
      have hpos1 : 0 < (qs u true).length := by
        change ¬ (v'.val - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length) at hle0
        dsimp only [u]; omega
      have hc1 : Q.child u true < Q.numInner := by
        by_contra hnot
        rw [(hSink u true huReach (Nat.le_of_not_lt hnot)).1] at hpos1
        simp at hpos1
      simp only [hle0, ↓reduceDIte]
      exact hIndep u true
        ⟨v'.val - expandBase Q qs uNat - (1 + (qs u false).length), by dsimp only [u]; omega⟩
        huReach hc1

private theorem expandEdges_downstreamOrthogonal {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n))
    (hsQ : IsStronglyReadOnce Q)
    (hInner : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.child u b < Q.numInner →
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
        spanList (qs u b) = PreSubspace Q (Q.child u b))
    (hSink : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.numInner ≤ Q.child u b →
      qs u b = [] ∧
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} =
        PreSubspace Q (Q.child u b))
    (hIndep : ∀ (u : Fin Q.numInner) (b : Bool),
      let qs_ub := qs u b
      ∀ (i : Fin qs_ub.length), CanReach Q 0 u.val → Q.child u b < Q.numInner →
      vecZMod qs_ub[i] ∉
        PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
          spanList (qs_ub.take i.val))
    (hInv : ∀ {v' : Nat} (p' : BPPath (expandEdges Q qs) 0 v'),
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v') :
    IsDownstreamOrthogonal (expandEdges Q qs) := by
  refine ⟨fun v' hv' => ?_, fun v' hv' => ?_⟩
  · have hvTot : v'.val < expandTotIn Q qs := v'.isLt
    have hreachQ := (hInv hv'.some).1
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v'.val (Nat.zero_le _) (by simp [expandBase]) hvTot
    rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
    set uNat := expandOwner Q qs 0 v'.val; let u : Fin Q.numInner := ⟨uNat, hu⟩
    have huReach : CanReach Q 0 uNat := by
      dsimp only [expandReachQ] at hreachQ
      simpa [hvTot] using hreachQ
    have hown_v : expandOwner Q qs 0 v'.val = uNat := rfl
    rw [expandEdges_node_query Q qs v']
    dsimp only; simp only [hown_v]
    by_cases hoff0 : v'.val - expandBase Q qs uNat = 0
    · simp only [hoff0, ↓reduceDIte]; exact hsQ.1 u huReach
    · simp only [hoff0, ↓reduceDIte]
      by_cases hle0 : v'.val - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
      · have hle0' : v'.val - expandBase Q qs uNat ≤ (qs u false).length := hle0
        have hpos0 : 0 < (qs u false).length := by omega
        have hc0 : Q.child u false < Q.numInner := by
          by_contra hnot; rw [(hSink u false huReach (Nat.le_of_not_lt hnot)).1] at hpos0; simp at hpos0
        simp only [hle0, ↓reduceDIte]
        intro hz
        have hmem := hIndep u false ⟨v'.val - expandBase Q qs uNat - 1, by omega⟩ huReach hc0
        dsimp only [u] at hmem; simp only [Fin.getElem_fin] at hmem
        rw [hz, vecZMod_zero] at hmem; exact hmem (Submodule.zero_mem _)
      · have hlt1 : v'.val - expandBase Q qs uNat <
            1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by
          change v'.val < expandBase Q qs uNat +
            (1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length) at hhi
          omega
        have hpos1 : 0 < (qs u true).length := by
          change ¬ (v'.val - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length) at hle0
          dsimp only [u]; omega
        have hc1 : Q.child u true < Q.numInner := by
          by_contra hnot; rw [(hSink u true huReach (Nat.le_of_not_lt hnot)).1] at hpos1; simp at hpos1
        simp only [hle0, ↓reduceDIte]
        intro hz
        have hmem := hIndep u true
          ⟨v'.val - expandBase Q qs uNat - (1 + (qs u false).length), by dsimp only [u]; omega⟩ huReach hc1
        dsimp only [u] at hmem; simp only [Fin.getElem_fin] at hmem
        rw [hz, vecZMod_zero] at hmem; exact hmem (Submodule.zero_mem _)
  · have hvTot : v'.val < expandTotIn Q qs := v'.isLt
    have hpre := expandEdges_pre_eq Q qs hInv (Nat.lt_of_lt_of_le hvTot (Nat.le_add_right _ _)) hv'
    have hreachQ := (hInv hv'.some).1
    obtain ⟨hu, hlo, hhi⟩ := expandOwner_spec Q qs 0 v'.val (Nat.zero_le _) (by simp [expandBase]) hvTot
    rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
    set uNat := expandOwner Q qs 0 v'.val; let u : Fin Q.numInner := ⟨uNat, hu⟩
    have huReach : CanReach Q 0 uNat := by
      dsimp only [expandReachQ] at hreachQ; simpa [hvTot] using hreachQ
    have hown_v : expandOwner Q qs 0 v'.val = uNat := rfl
    rw [hpre]; dsimp only [expandPreSpec]
    simp only [hvTot, ↓reduceIte, hown_v, hu, ↓reduceDIte]
    by_cases hoff0 : v'.val - expandBase Q qs uNat = 0
    · simp only [hoff0, ↓reduceIte]
      have heff := expandEdges_effPost_sub Q qs v'.val
      dsimp only [expandNodeTarget] at heff
      simp only [hvTot, ↓reduceIte, hown_v] at heff
      exact le_bot_iff.mp ((inf_le_inf_left _ heff).trans (le_of_eq (hsQ.2 u huReach)))
    · have hchild_reach : ∀ b : Bool, CanReach Q 0 (Q.child u b) := fun b => huReach.trans (.step hu b rfl)
      by_cases hle0 : v'.val - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
      · simp only [hoff0, ↓reduceIte, hle0]
        have hle0' : v'.val - expandBase Q qs uNat ≤ (qs u false).length := hle0
        have hpre_le : PreSubspace Q uNat ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes ⟨uNat, hu⟩).query} ⊔
            spanList ((qs ⟨uNat, hu⟩ false).take (v'.val - expandBase Q qs uNat - 1)) ≤
            PreSubspace Q (Q.child u false) := by
          refine sup_le (preSubspace_edge_le Q (u := u) huReach false) ?_
          by_cases hc : Q.child u false < Q.numInner
          · rw [← hInner u false huReach hc]
            exact le_sup_right.trans' (Submodule.span_mono fun _ ⟨q, hq, hw⟩ =>
              ⟨q, List.mem_of_mem_take hq, hw⟩)
          · rw [(hSink u false huReach (Nat.le_of_not_lt hc)).1]; simp
        have heff := expandEdges_effPost_chain_sub Q qs (u := u) (b := false) hvTot rfl
          (Nat.pos_of_ne_zero hoff0) (by simpa using hle0')
        exact le_bot_iff.mp ((inf_le_inf hpre_le heff).trans
          (le_of_eq (stronglyRO_pre_inf_post_eq_bot hsQ (hchild_reach false))))
      · simp only [hoff0, ↓reduceIte, hle0]
        have hle0' : ¬ (v'.val - expandBase Q qs uNat ≤ (qs u false).length) := hle0
        have hpre_le : PreSubspace Q uNat ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes ⟨uNat, hu⟩).query} ⊔
            spanList ((qs ⟨uNat, hu⟩ true).take
              (v'.val - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length))) ≤
            PreSubspace Q (Q.child u true) := by
          refine sup_le (preSubspace_edge_le Q (u := u) huReach true) ?_
          by_cases hc : Q.child u true < Q.numInner
          · rw [← hInner u true huReach hc]
            exact le_sup_right.trans' (Submodule.span_mono fun _ ⟨q, hq, hw⟩ =>
              ⟨q, List.mem_of_mem_take hq, hw⟩)
          · rw [(hSink u true huReach (Nat.le_of_not_lt hc)).1]; simp
        have heff := expandEdges_effPost_chain_sub Q qs (u := u) (b := true) hvTot rfl
          (Nat.pos_of_ne_zero hoff0) (by simpa using Nat.lt_of_not_le hle0')
        exact le_bot_iff.mp ((inf_le_inf hpre_le heff).trans
          (le_of_eq (stronglyRO_pre_inf_post_eq_bot hsQ (hchild_reach true))))

private theorem list_getElem_congr {α : Type*} {xs ys : List α} (h : xs = ys)
    {i : Nat} (hi : i < xs.length) : xs[i]'hi = ys[i]'(h ▸ hi) := by
  subst h; rfl

/-- **Repaired `Lemma 16` (`gpt22_lemma16_repaired_full_bp`):**
Every weakly or strongly read-once `P : LinearBP n` admits an equivalent full program
`P' = mkFullBP P` (`IsFullBP P'` on ALL reachable inner nodes AND sinks, fixing `[P2-GPT22-E6]`)
with `P'.size ≤ (2 * n + 1) * P.size` (`≤ 3 * n * P.size` for `1 ≤ n`), every reachable
antichain `A` of cardinality `≤ max 1 (2 * P.numInner) ≤ 2 * P.size`,
`IsWeaklyReadOnce P → IsWeaklyReadOnce P'`, and `IsStronglyReadOnce P → IsDownstreamOrthogonal P'`. -/
theorem gpt22_lemma16_repaired_full_bp {n : Nat} {P : LinearBP n}
    (hRO : IsWeaklyReadOnce P ∨ IsStronglyReadOnce P) :
    let P' := mkFullBP P
    P'.ComputesFn P.eval ∧ IsFullBP P' ∧
    P'.size ≤ (2 * n + 1) * P.size ∧ (1 ≤ n → P'.size ≤ 3 * n * P.size) ∧
    (∀ A : Finset Nat, IsAntichain P' A → A.card ≤ max 1 (2 * P.numInner) ∧ A.card ≤ 2 * P.size) ∧
    (IsWeaklyReadOnce P → IsWeaklyReadOnce P') ∧
    (IsStronglyReadOnce P → IsDownstreamOrthogonal P') := by
  let Q := splitSinks P; let qs := mkFullQs Q; let P' := mkFullBP P
  obtain ⟨hSplitW, hSplitS, hUniqueSink⟩ := splitSinks_reach_props P
  have hwQ : IsWeaklyReadOnce Q := by
    rcases hRO with hw | hs
    · exact hSplitW hw
    · exact isStronglyReadOnce_to_weaklyReadOnce (hSplitS hs)
  have hInner : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.child u b < Q.numInner →
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
        spanList (qs u b) = PreSubspace Q (Q.child u b) := by
    intro u b hu hc
    dsimp only [qs, mkFullQs]; simp only [hu, hc, and_self, ↓reduceDIte]
    exact (extendSubspaceList _ _ (preSubspace_edge_le Q hu b)).2.2.1
  have hSink : ∀ (u : Fin Q.numInner) (b : Bool), CanReach Q 0 u.val → Q.numInner ≤ Q.child u b →
      qs u b = [] ∧
      PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} =
        PreSubspace Q (Q.child u b) := by
    intro u b hu hc
    have hnot : ¬ (CanReach Q 0 u.val ∧ Q.child u b < Q.numInner) := fun h => by omega
    have hnil : qs u b = [] := by dsimp only [qs, mkFullQs]; simp only [hnot, ↓reduceDIte]
    refine ⟨hnil, le_antisymm (preSubspace_edge_le Q hu b) (Submodule.span_le.mpr ?_)⟩
    rintro z ⟨u', b', hu', hreach', rfl⟩
    have hreach_s : CanReach Q 0 (Q.child u b) := hu.trans (.step u.isLt b rfl)
    obtain ⟨_, _, huniq⟩ := hUniqueSink (Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt)
      (Q.child u b) hc (Q.child_lt u b) hreach_s
    obtain ⟨p'⟩ := hreach'
    rcases bpPath_split_nonneg_len p' with ⟨hce, _⟩ | ⟨u_s, hus, b_s, hpref, hc_s⟩
    · have hueq : u' = u := congrArg Prod.fst ((huniq (u', b') hce).trans (huniq (u, b) rfl).symm)
      subst hueq; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · have heq_s : (⟨u_s, hus⟩, b_s) = (u, b) :=
        (huniq (⟨u_s, hus⟩, b_s) hc_s).trans (huniq (u, b) rfl).symm
      have hus_eq : u_s = u.val := congrArg (fun p => p.1.val) heq_s
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨u', b', hu', hus_eq ▸ hpref, rfl⟩)
  have hIndep : ∀ (u : Fin Q.numInner) (b : Bool),
      let qs_ub := qs u b
      ∀ (i : Fin qs_ub.length), CanReach Q 0 u.val → Q.child u b < Q.numInner →
      vecZMod qs_ub[i] ∉
        PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query} ⊔
          spanList (qs_ub.take i.val) := by
    intro u b qs_ub i hu hc
    have hdef : qs_ub = (extendSubspaceList
        (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
        (PreSubspace Q (Q.child u b)) (preSubspace_edge_le Q hu b)).1 := by
      dsimp only [qs_ub, qs, mkFullQs]; simp only [hu, hc, and_self, ↓reduceDIte]
    have hspec := (extendSubspaceList
      (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
      (PreSubspace Q (Q.child u b)) (preSubspace_edge_le Q hu b)).2.2.2 ⟨i.val, hdef ▸ i.isLt⟩
    have helem : qs_ub[i] = (extendSubspaceList
        (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
        (PreSubspace Q (Q.child u b)) (preSubspace_edge_le Q hu b)).1[i.val]'(hdef ▸ i.isLt) :=
      list_getElem_congr hdef i.isLt
    have htake : qs_ub.take i.val = (extendSubspaceList
        (PreSubspace Q u.val ⊔ Submodule.span (ZMod 2) {vecZMod (Q.nodes u).query})
        (PreSubspace Q (Q.child u b)) (preSubspace_edge_le Q hu b)).1.take i.val :=
      congrArg (·.take i.val) hdef
    change vecZMod qs_ub[i] ∉ _
    rw [helem, htake]
    exact hspec
  have hInv : ∀ {v' : Nat} (p' : BPPath P' 0 v'),
      expandReachQ Q qs v' ∧ p'.querySpan = expandPreSpec Q qs v' :=
    expandEdges_path_invariant Q qs hInner hSink
  have hsz := mkFullBP_size_bounds hwQ
  refine ⟨?_, ?_, hsz.1, hsz.2, ?_, ?_, ?_⟩
  · intro x
    dsimp only [LinearBP.eval]
    have hl0 : expandLift Q qs 0 = 0 := by
      dsimp only [expandLift]; split_ifs with h
      · dsimp only [expandBase]; simp
      · dsimp only [expandTotIn, expandBase]; simp [show Q.numInner = 0 by omega]
    have hev := expandEdges_evalAt_lift Q qs 0 Q.nonempty x
    exact (evalAt_congr P' P'.nonempty (expandLift_lt_size Q qs Q.nonempty) hl0.symm x).trans
      (hev.trans (splitSinks_computesFn P x))
  · intro v' hv' hr' p'
    change p'.querySpan = PreSubspace (expandEdges Q qs) v'
    rw [expandEdges_pre_eq Q qs hInv hv' hr', (hInv p').2]
  · intro A hA
    have hcard := expandEdges_antichain_card Q qs hUniqueSink hInv A hA
    rw [splitSinks_numInner] at hcard
    have hPpos : 1 ≤ P.size := P.nonempty
    have hPsz : P.numInner ≤ P.size := Nat.le_add_right _ _
    exact ⟨hcard, hcard.trans (by omega)⟩
  · intro hwP
    exact expandEdges_weaklyRO Q qs (hSplitW hwP) hSink hIndep hInv
  · intro hsP
    exact expandEdges_downstreamOrthogonal Q qs (hSplitS hsP) hInner hSink hIndep hInv

private theorem splitSinks_path_to_orig {n : Nat} (P : LinearBP n)
    (s' : Fin (splitSinks P).numSinks) :
    ∃ s₀ : Fin P.numSinks,
      ∀ (q : BPPath (splitSinks P) 0 ((splitSinks P).numInner + s'.val)) (x : Assignment n),
        q.accepts x = true → ∃ qp : BPPath P 0 (P.numInner + s₀.val), qp.accepts x = true := by
  have hs_pos : 0 < P.numSinks := by
    by_cases h0 : P.numInner = 0
    · have hsz : 0 < P.numInner + P.numSinks := P.nonempty; omega
    · have hgt := P.child_gt ⟨P.numInner - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩ false
      have hlt : P.child ⟨P.numInner - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos⟩ false <
          P.numInner + P.numSinks := P.child_lt _ false
      dsimp only [Fin.val_mk] at hgt
      omega
  by_cases h0 : P.numInner = 0
  · refine ⟨⟨0, hs_pos⟩, fun _ _ _ => ?_⟩
    rw [show P.numInner + (⟨0, hs_pos⟩ : Fin P.numSinks).val = 0 by simp [h0]]
    exact ⟨.nil 0 P.nonempty, rfl⟩
  · have hmax : max 1 (2 * P.numInner) = 2 * P.numInner := Nat.max_eq_right (by omega)
    have hs : s'.val < max 1 (2 * P.numInner) := s'.isLt
    rw [hmax] at hs
    have hu_lt : s'.val / 2 < P.numInner := by omega
    let u : Fin P.numInner := ⟨s'.val / 2, hu_lt⟩
    let br : Bool := decide (s'.val % 2 = 1)
    let s₀ : Fin P.numSinks :=
      if hge : P.numInner ≤ P.child u br then
        ⟨P.child u br - P.numInner, by
          have hlt : P.child u br < P.numInner + P.numSinks := P.child_lt u br; omega⟩
      else ⟨0, hs_pos⟩
    refine ⟨s₀, fun q x hq => ?_⟩
    have hrec : ∀ {a b_end : Nat} (r : BPPath (splitSinks P) a b_end),
        b_end = (splitSinks P).numInner + s'.val → a < P.numInner → r.accepts x = true →
        ∃ qp : BPPath P a (P.numInner + s₀.val), qp.accepts x = true := by
      intro a b_end r
      induction r with
      | nil _ _ => intro htarg ha _; exfalso; subst htarg; dsimp only [splitSinks] at ha; omega
      | @cons a mid _ ha b hc rest ih =>
          intro htarg _ hr
          dsimp only [BPPath.accepts] at hr
          obtain ⟨hax, hrest⟩ := Bool.and_eq_true_iff.mp hr
          have haP : a < P.numInner := ha
          have hq_query : ((splitSinks P).nodes ⟨a, ha⟩).query = (P.nodes ⟨a, haP⟩).query := rfl
          have hdot : f2Dot (P.nodes ⟨a, haP⟩).query x = b := by
            rw [← hq_query]; exact of_decide_eq_true hax
          have hceq : mid = if P.child ⟨a, haP⟩ b < P.numInner then P.child ⟨a, haP⟩ b
              else P.numInner + 2 * a + b.toNat :=
            calc mid = (splitSinks P).child ⟨a, ha⟩ b := hc.symm
              _ = (splitSinks P).child ⟨a, haP⟩ b := rfl
              _ = if P.child ⟨a, haP⟩ b < P.numInner then P.child ⟨a, haP⟩ b
                  else P.numInner + 2 * a + b.toNat := splitSinks_child_eq P ⟨a, haP⟩ b
          by_cases hmid : mid < P.numInner
          · have hcP : P.child ⟨a, haP⟩ b < P.numInner := by
              split_ifs at hceq with h; exact h; exfalso; omega
            have hch : P.child ⟨a, haP⟩ b = mid := by
              have h1 := hceq.symm; simp only [hcP, ↓reduceIte] at h1; exact h1
            obtain ⟨qp, hqp⟩ := ih htarg hmid hrest
            exact ⟨.cons haP b hch qp, by dsimp only [BPPath.accepts]; rw [hqp, decide_eq_true hdot]; rfl⟩
          · have hmid_eq : mid = (splitSinks P).numInner + s'.val := by
              cases rest with
              | nil _ _ => exact htarg
              | cons hm _ _ _ => exfalso; dsimp only [splitSinks] at hm; exact hmid hm
            have hnot_in : ¬ P.child ⟨a, haP⟩ b < P.numInner := by
              intro h; simp only [h, ↓reduceIte] at hceq; exact hmid (hceq.symm ▸ h)
            simp only [hnot_in, ↓reduceIte] at hceq
            have hwb : s'.val = 2 * a + b.toNat := by
              dsimp only [splitSinks] at hceq hmid_eq; omega
            have ha_eq : a = u.val := by
              cases b <;> dsimp only [u]
              · rw [Bool.toNat_false, Nat.add_zero] at hwb; rw [hwb]; omega
              · rw [Bool.toNat_true] at hwb; rw [hwb]; omega
            have hb_eq : b = br := by
              cases b <;> dsimp only [br]
              · rw [Bool.toNat_false, Nat.add_zero] at hwb
                rw [eq_comm, decide_eq_false_iff_not, hwb]; omega
              · rw [Bool.toNat_true] at hwb
                rw [eq_comm, decide_eq_true_iff, hwb]; omega
            have hfin_eq : (⟨a, haP⟩ : Fin P.numInner) = u := Fin.ext ha_eq
            have hgeP : P.numInner ≤ P.child u br := by
              rw [← hfin_eq, ← hb_eq]; exact Nat.le_of_not_lt hnot_in
            have hs0_eq : P.numInner + s₀.val = P.child ⟨a, haP⟩ b := by
              dsimp only [s₀]; simp only [hgeP, ↓reduceDIte, hfin_eq, hb_eq]; omega
            refine ⟨.cons haP b hs0_eq.symm (.nil _ (by
              dsimp only [LinearBP.size]; exact Nat.add_lt_add_left s₀.isLt _)), ?_⟩
            dsimp only [BPPath.accepts]; simp [hdot]
    exact hrec q rfl (Nat.pos_of_ne_zero h0) hq

private def HasAcceptPath {n : Nat} (Q : LinearBP n) (a b : Nat) (x : Assignment n) : Prop :=
  ∃ q : BPPath Q a b, q.accepts x = true

private noncomputable def ExpandProjTarget {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (s' : Fin Q.numSinks)
    (x : Assignment n) (w' : Nat) : Prop :=
  if w' < expandTotIn Q qs then
    if hu : expandOwner Q qs 0 w' < Q.numInner then
      if w' - expandBase Q qs (expandOwner Q qs 0 w') = 0 then
        HasAcceptPath Q (expandOwner Q qs 0 w') (Q.numInner + s'.val) x
      else if w' - expandBase Q qs (expandOwner Q qs 0 w') ≤
          (qs ⟨expandOwner Q qs 0 w', hu⟩ false).length then
        HasAcceptPath Q (Q.child ⟨expandOwner Q qs 0 w', hu⟩ false) (Q.numInner + s'.val) x
      else
        HasAcceptPath Q (Q.child ⟨expandOwner Q qs 0 w', hu⟩ true) (Q.numInner + s'.val) x
    else False
  else w' = expandTotIn Q qs + s'.val

private theorem expandEdges_path_to_Q {n : Nat} (Q : LinearBP n)
    (qs : Fin Q.numInner → Bool → List (Assignment n)) (s' : Fin Q.numSinks)
    (p : BPPath (expandEdges Q qs) 0 ((expandEdges Q qs).numInner + s'.val))
    (x : Assignment n) (hp : p.accepts x = true) :
    ∃ q : BPPath Q 0 (Q.numInner + s'.val), q.accepts x = true := by
  let P' := expandEdges Q qs
  have hfromLift : ∀ {c : Nat} (_hc : c < Q.size),
      ExpandProjTarget Q qs s' x (expandLift Q qs c) →
      HasAcceptPath Q c (Q.numInner + s'.val) x := by
    intro c _ hT
    dsimp only [expandLift] at hT
    by_cases hcin : c < Q.numInner
    · simp only [hcin, ↓reduceIte] at hT
      have hctot : expandBase Q qs c < expandTotIn Q qs := by
        have hb := expandBase_succ_lt_totIn Q qs ⟨c, hcin⟩; dsimp only [expandBlockLen] at hb; omega
      have hownc : expandOwner Q qs 0 (expandBase Q qs c) = c := by
        rw [← Nat.add_zero (expandBase Q qs c)]
        exact expandOwner_zero_exact Q qs ⟨c, hcin⟩ (by dsimp only [expandBlockLen]; omega)
      dsimp only [ExpandProjTarget] at hT
      simp only [hctot, ↓reduceIte, hownc, hcin, ↓reduceDIte, Nat.sub_self] at hT
      exact hT
    · simp only [hcin, ↓reduceIte] at hT
      dsimp only [ExpandProjTarget] at hT
      have hnot : ¬ expandTotIn Q qs + (c - Q.numInner) < expandTotIn Q qs := by omega
      simp only [hnot, ↓reduceIte] at hT
      have hce : c = Q.numInner + s'.val := by omega
      subst hce
      exact ⟨.nil _ (by dsimp only [LinearBP.size]; exact Nat.add_lt_add_left s'.isLt _), rfl⟩
  have hgen : ∀ {w' targ : Nat} (r : BPPath P' w' targ),
      targ = expandTotIn Q qs + s'.val →
      r.accepts x = true → ExpandProjTarget Q qs s' x w' := by
    intro w' targ r
    induction r with
    | nil v hv =>
        intro htarg _
        dsimp only [ExpandProjTarget]
        have hnot : ¬ v < expandTotIn Q qs := by
          dsimp only [P', LinearBP.size, expandEdges] at hv; omega
        simp only [hnot, ↓reduceIte]; exact htarg
    | @cons a mid _ ha br hc rest ih =>
        intro htarg hr
        dsimp only [BPPath.accepts] at hr
        obtain ⟨hax, hrest⟩ := Bool.and_eq_true_iff.mp hr
        have hTmid := ih htarg hrest
        have haTot : a < expandTotIn Q qs := ha
        set uNat := expandOwner Q qs 0 a
        have hown_a : expandOwner Q qs 0 a = uNat := rfl
        have hspec := expandOwner_spec Q qs 0 a (Nat.zero_le _) (by simp [expandBase]) haTot
        change uNat < Q.numInner ∧ expandBase Q qs uNat ≤ a ∧ a < expandBase Q qs (uNat + 1) at hspec
        obtain ⟨hu, hlo, hhi⟩ := hspec
        rw [expandBase_succ Q qs hu] at hhi; dsimp only [expandBlockLen] at hhi
        let u : Fin Q.numInner := ⟨uNat, hu⟩
        have hb_tot := expandBase_succ_lt_totIn Q qs u
        dsimp only [expandBlockLen, u] at hb_tot hhi
        have hax' : f2Dot (P'.nodes ⟨a, ha⟩).query x = br := of_decide_eq_true hax
        dsimp only [ExpandProjTarget]
        simp only [haTot, ↓reduceIte, hown_a, hu, ↓reduceDIte]
        have hfromChain : ∀ (bCh : Bool) (m : Nat),
            m < expandTotIn Q qs → expandOwner Q qs 0 m = uNat →
            0 < m - expandBase Q qs uNat →
            (if bCh then (qs ⟨uNat, hu⟩ false).length < m - expandBase Q qs uNat
             else m - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length) →
            ExpandProjTarget Q qs s' x m →
            HasAcceptPath Q (Q.child u bCh) (Q.numInner + s'.val) x := by
          intro bCh m hm hm_own hm_pos hm_br hTm
          dsimp only [ExpandProjTarget] at hTm
          simp only [hm, ↓reduceIte, hm_own, hu, ↓reduceDIte, Nat.ne_of_gt hm_pos] at hTm
          cases bCh
          · simp only [Bool.false_eq_true, ↓reduceIte] at hm_br
            simp only [hm_br, ↓reduceIte] at hTm; exact hTm
          · simp only [↓reduceIte] at hm_br
            have hnle : ¬ m - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length := by omega
            simp only [hnle, ↓reduceIte] at hTm; exact hTm
        by_cases hoff0 : a - expandBase Q qs uNat = 0
        · simp only [hoff0, ↓reduceIte]
          have hnd : P'.nodes ⟨a, ha⟩ =
              { query := (Q.nodes u).query
                child0 := if 0 < (qs u false).length then expandBase Q qs uNat + 1
                  else expandLift Q qs (Q.child u false)
                child1 := if 0 < (qs u true).length then expandBase Q qs uNat + 1 + (qs u false).length
                  else expandLift Q qs (Q.child u true) } := by
            dsimp only [P', expandEdges]; simp only [hown_a, hu, ↓reduceDIte, hoff0]; rfl
          have hdotQ : f2Dot (Q.nodes u).query x = br := by
            have hq : (P'.nodes ⟨a, ha⟩).query = (Q.nodes u).query := by rw [hnd]
            rwa [← hq]
          have hqChild : HasAcceptPath Q (Q.child u br) (Q.numInner + s'.val) x := by
            cases br
            · have hch : mid = if 0 < (qs u false).length then expandBase Q qs uNat + 1
                  else expandLift Q qs (Q.child u false) := by
                rw [← hc]; exact congrArg LinearBPNode.child0 hnd
              by_cases hl0 : 0 < (qs u false).length
              · simp only [hl0, ↓reduceIte] at hch
                have hl0' : 0 < (qs ⟨uNat, hu⟩ false).length := hl0
                have hm_lt : expandBase Q qs uNat + 1 < expandTotIn Q qs := by omega
                have hm_own : expandOwner Q qs 0 (expandBase Q qs uNat + 1) = uNat :=
                  expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen, u]; omega)
                exact hfromChain false (expandBase Q qs uNat + 1) hm_lt hm_own (by omega)
                  (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                  (by rwa [← hch])
              · simp only [hl0, ↓reduceIte] at hch
                exact hfromLift (Q.child_lt u false) (by rwa [← hch])
            · have hch : mid = if 0 < (qs u true).length
                  then expandBase Q qs uNat + 1 + (qs u false).length
                  else expandLift Q qs (Q.child u true) := by
                rw [← hc]; exact congrArg LinearBPNode.child1 hnd
              by_cases hl1 : 0 < (qs u true).length
              · simp only [hl1, ↓reduceIte] at hch
                have hl1' : 0 < (qs ⟨uNat, hu⟩ true).length := hl1
                have hm_lt : expandBase Q qs uNat + 1 + (qs ⟨uNat, hu⟩ false).length <
                    expandTotIn Q qs := by omega
                have hm_own : expandOwner Q qs 0
                    (expandBase Q qs uNat + 1 + (qs ⟨uNat, hu⟩ false).length) = uNat := by
                  rw [show expandBase Q qs uNat + 1 + (qs ⟨uNat, hu⟩ false).length =
                    expandBase Q qs uNat + (1 + (qs ⟨uNat, hu⟩ false).length) by omega]
                  exact expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen, u]; omega)
                exact hfromChain true (expandBase Q qs uNat + 1 + (qs ⟨uNat, hu⟩ false).length)
                  hm_lt hm_own (by omega) (by simp only [↓reduceIte]; omega) (by rwa [← hch])
              · simp only [hl1, ↓reduceIte] at hch
                exact hfromLift (Q.child_lt u true) (by rwa [← hch])
          obtain ⟨qc, hqc⟩ := hqChild
          exact ⟨.cons hu br rfl qc, by dsimp only [BPPath.accepts]; rw [hqc, decide_eq_true hdotQ]; rfl⟩
        · by_cases hoff0_le : a - expandBase Q qs uNat ≤ (qs ⟨uNat, hu⟩ false).length
          · simp only [hoff0, ↓reduceIte, hoff0_le]
            set j := a - expandBase Q qs uNat - 1
            let qsf := qs ⟨uNat, hu⟩ false
            have hnxt_eq : mid = if j + 1 < qsf.length then a + 1 else expandLift Q qs (Q.child u false) := by
              have hnd : P'.nodes ⟨a, ha⟩ =
                  { query := qsf[j]'(by dsimp only [j, qsf]; omega)
                    child0 := if j + 1 < qsf.length then a + 1 else expandLift Q qs (Q.child u false)
                    child1 := if j + 1 < qsf.length then a + 1 else expandLift Q qs (Q.child u false) } := by
                dsimp only [P', expandEdges]; simp only [hown_a, hu, ↓reduceDIte, hoff0, hoff0_le]; rfl
              rw [← hc]
              cases br
              · exact congrArg LinearBPNode.child0 hnd
              · exact congrArg LinearBPNode.child1 hnd
            by_cases hnxt : j + 1 < qsf.length
            · simp only [hnxt, ↓reduceIte] at hnxt_eq
              have hnxt' : a - expandBase Q qs uNat - 1 + 1 < (qs ⟨uNat, hu⟩ false).length := hnxt
              have hm_lt : a + 1 < expandTotIn Q qs := by omega
              have hm_own : expandOwner Q qs 0 (a + 1) = uNat := by
                rw [show a + 1 = expandBase Q qs uNat + (a - expandBase Q qs uNat + 1) by omega]
                exact expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen, u]; omega)
              exact hfromChain false (a + 1) hm_lt hm_own (by omega)
                (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                (by rwa [← hnxt_eq])
            · simp only [hnxt, ↓reduceIte] at hnxt_eq
              exact hfromLift (Q.child_lt u false) (by rwa [← hnxt_eq])
          · simp only [hoff0, ↓reduceIte, hoff0_le]
            have hoff_lt : a - expandBase Q qs uNat <
                1 + (qs ⟨uNat, hu⟩ false).length + (qs ⟨uNat, hu⟩ true).length := by omega
            set j := a - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length)
            let qst := qs ⟨uNat, hu⟩ true
            have hnxt_eq : mid = if j + 1 < qst.length then a + 1 else expandLift Q qs (Q.child u true) := by
              have hnd : P'.nodes ⟨a, ha⟩ =
                  { query := qst[j]'(by dsimp only [j, qst]; omega)
                    child0 := if j + 1 < qst.length then a + 1 else expandLift Q qs (Q.child u true)
                    child1 := if j + 1 < qst.length then a + 1 else expandLift Q qs (Q.child u true) } := by
                dsimp only [P', expandEdges]
                simp only [hown_a, hu, ↓reduceDIte, hoff0, hoff0_le, hoff_lt]; rfl
              rw [← hc]
              cases br
              · exact congrArg LinearBPNode.child0 hnd
              · exact congrArg LinearBPNode.child1 hnd
            by_cases hnxt : j + 1 < qst.length
            · simp only [hnxt, ↓reduceIte] at hnxt_eq
              have hnxt' : a - expandBase Q qs uNat - (1 + (qs ⟨uNat, hu⟩ false).length) + 1 <
                  (qs ⟨uNat, hu⟩ true).length := hnxt
              have hm_lt : a + 1 < expandTotIn Q qs := by omega
              have hm_own : expandOwner Q qs 0 (a + 1) = uNat := by
                rw [show a + 1 = expandBase Q qs uNat + (a - expandBase Q qs uNat + 1) by omega]
                exact expandOwner_zero_exact Q qs u (by dsimp only [expandBlockLen, u]; omega)
              exact hfromChain true (a + 1) hm_lt hm_own (by omega)
                (by simp only [↓reduceIte]; omega) (by rwa [← hnxt_eq])
            · simp only [hnxt, ↓reduceIte] at hnxt_eq
              exact hfromLift (Q.child_lt u true) (by rwa [← hnxt_eq])
  have hT0 := hgen p rfl hp
  by_cases hq0 : Q.numInner = 0
  · have hrg : Finset.range Q.numInner = ∅ := by rw [hq0]; rfl
    have htin : expandTotIn Q qs = 0 := by
      dsimp only [expandTotIn, expandBase]; rw [hrg, Finset.sum_empty]
    dsimp only [ExpandProjTarget] at hT0
    have hnot : ¬ 0 < expandTotIn Q qs := by omega
    simp only [hnot, ↓reduceIte] at hT0
    have hs0 : s'.val = 0 := by omega
    rw [show Q.numInner + s'.val = 0 by rw [hq0, hs0]]
    exact ⟨.nil 0 Q.nonempty, rfl⟩
  · have hqpos := Nat.pos_of_ne_zero hq0
    have htin : 0 < expandTotIn Q qs := by
      have hb := expandBase_succ_lt_totIn Q qs ⟨0, hqpos⟩; dsimp only [expandBlockLen] at hb; omega
    have hown0 : expandOwner Q qs 0 0 = 0 := by
      have htot0 : expandBase Q qs 0 = 0 := by dsimp only [expandBase]; simp
      rw [← htot0, ← Nat.add_zero (expandBase Q qs 0)]
      exact expandOwner_zero_exact Q qs ⟨0, hqpos⟩ (by dsimp only [expandBlockLen]; omega)
    dsimp only [ExpandProjTarget] at hT0
    simp only [htin, ↓reduceIte, hown0, hqpos, ↓reduceDIte, Nat.zero_sub] at hT0
    exact hT0

/-- Every sink `s'` of `mkFullBP P` targets a fixed underlying sink `s₀` of `P` such that every
assignment accepted by any root-to-`s'` path in `mkFullBP P` also accepts a root-to-`s₀` path in
`P`. -/
theorem mkFullBP_sink_to_orig_path {n : Nat} (P : LinearBP n)
    (s' : Fin (mkFullBP P).numSinks) :
    ∃ s₀ : Fin P.numSinks,
      ∀ (p : BPPath (mkFullBP P) 0 ((mkFullBP P).numInner + s'.val)) (x : Assignment n),
        p.accepts x = true → ∃ qp : BPPath P 0 (P.numInner + s₀.val), qp.accepts x = true := by
  let Q := splitSinks P
  let sQ : Fin Q.numSinks := ⟨s'.val, s'.isLt⟩
  obtain ⟨s₀, hs₀⟩ := splitSinks_path_to_orig P sQ
  refine ⟨s₀, fun p x hp => ?_⟩
  obtain ⟨q, hq⟩ := expandEdges_path_to_Q Q (mkFullQs Q) sQ p x hp
  exact hs₀ q x hq

/-! ## Section 3: Explicit 11-Node Refutation of Printed `Lemma 16` (`[P2-GPT22-E7]`) -/

private def ce11Q5 : Assignment 7 := vecXor (vecUnit 7 ⟨3, by decide⟩) (vecUnit 7 ⟨0, by decide⟩)

private def ce11Nodes : Fin 9 → LinearBPNode 7
  | ⟨0, _⟩ => { query := vecUnit 7 ⟨0, by decide⟩, child0 := 1, child1 := 3 }
  | ⟨1, _⟩ => { query := vecUnit 7 ⟨1, by decide⟩, child0 := 2, child1 := 7 }
  | ⟨2, _⟩ => { query := vecUnit 7 ⟨2, by decide⟩, child0 := 4, child1 := 6 }
  | ⟨3, _⟩ => { query := vecUnit 7 ⟨2, by decide⟩, child0 := 5, child1 := 6 }
  | ⟨4, _⟩ => { query := vecUnit 7 ⟨3, by decide⟩, child0 := 9, child1 := 10 }
  | ⟨5, _⟩ => { query := ce11Q5, child0 := 9, child1 := 10 }
  | ⟨6, _⟩ => { query := vecUnit 7 ⟨5, by decide⟩, child0 := 9, child1 := 8 }
  | ⟨7, _⟩ => { query := vecUnit 7 ⟨3, by decide⟩, child0 := 9, child1 := 8 }
  | ⟨8, _⟩ => { query := vecUnit 7 ⟨6, by decide⟩, child0 := 9, child1 := 10 }

/-- Explicit `11`-node strongly read-once linear branching program over `𝔽₂^7` (`[P2-GPT22-E7]`,
with inner node `b = 8` querying `x_7`) refuting the printed strongly read-once fullness claim
of `Lemma 16` across all multipath completions on edge `a →₁ b` (`6 →₁ 8`). -/
def ce11 : LinearBP 7 where
  numInner := 9
  numSinks := 2
  nonempty := by decide
  nodes := ce11Nodes
  sinkLabel := fun s => decide (s.val = 1)
  child0_gt := fun i => by fin_cases i <;> decide
  child0_lt := fun i => by fin_cases i <;> decide
  child1_gt := fun i => by fin_cases i <;> decide
  child1_lt := fun i => by fin_cases i <;> decide

private def ce11PreCheck (v : Fin 9) (q : Assignment 7) : Bool :=
  match v.val with
  | 0 => !q 0 && !q 1 && !q 2 && !q 3 && !q 4 && !q 5 && !q 6
  | 1 => !q 1 && !q 2 && !q 3 && !q 4 && !q 5 && !q 6
  | 2 => !q 2 && !q 3 && !q 4 && !q 5 && !q 6
  | 3 => !q 1 && !q 2 && !q 3 && !q 4 && !q 5 && !q 6
  | 4 => !q 3 && !q 4 && !q 5 && !q 6
  | 5 => !q 1 && !q 3 && !q 4 && !q 5 && !q 6
  | 6 => !q 3 && !q 4 && !q 5 && !q 6
  | 7 => !q 2 && !q 3 && !q 4 && !q 5 && !q 6
  | _ => !q 4 && !q 6

private def ce11PostCheck (v : Fin 9) (q : Assignment 7) : Bool :=
  match v.val with
  | 0 => true
  | 1 => !q 0 && !q 4
  | 2 => !q 0 && !q 1 && !q 4
  | 3 => decide (q 0 = q 3) && !q 1 && !q 4
  | 4 => !q 0 && !q 1 && !q 2 && !q 4 && !q 5 && !q 6
  | 5 => decide (q 0 = q 3) && !q 1 && !q 2 && !q 4 && !q 5 && !q 6
  | 6 => !q 0 && !q 1 && !q 2 && !q 3 && !q 4
  | 7 => !q 0 && !q 1 && !q 2 && !q 4 && !q 5
  | _ => !q 0 && !q 1 && !q 2 && !q 3 && !q 4 && !q 5

private theorem zmodToVec_add_apply {n : Nat} (a b : Fin n → ZMod 2) (i : Fin n) :
    zmodToVec (a + b) i = xor (zmodToVec a i) (zmodToVec b i) := by
  rcases zmod2_eq_one_or_zero (a i) with h1 | h1 <;>
    rcases zmod2_eq_one_or_zero (b i) with h2 | h2 <;>
    simp [zmodToVec, h1, h2]

private def ce11PreSub (v : Fin 9) : LinearSubspace 7 where
  carrier := { w | ce11PreCheck v (zmodToVec w) = true }
  zero_mem' := by fin_cases v <;> decide
  add_mem' {a b} ha hb := by
    fin_cases v <;> simp only [Set.mem_ofPred_eq, ce11PreCheck] at ha hb ⊢ <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha hb ⊢ <;>
      simp_all [zmodToVec_add_apply]
  smul_mem' c a ha := by
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq]; fin_cases v <;> decide
    · simpa only [one_smul] using ha

private def ce11PostSub (v : Fin 9) : LinearSubspace 7 where
  carrier := { w | ce11PostCheck v (zmodToVec w) = true }
  zero_mem' := by fin_cases v <;> decide
  add_mem' {a b} ha hb := by
    fin_cases v <;> simp only [Set.mem_ofPred_eq, ce11PostCheck] at ha hb ⊢ <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha hb ⊢
    · simp_all [zmodToVec_add_apply]
    · simp_all [zmodToVec_add_apply]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [zmodToVec_add_apply, zmodToVec_add_apply]; simp [ha.1.1, hb.1.1]
      · simp_all [zmodToVec_add_apply]
      · simp_all [zmodToVec_add_apply]
    · simp_all [zmodToVec_add_apply]
    · refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · rw [zmodToVec_add_apply, zmodToVec_add_apply]; simp [ha.1.1.1.1.1, hb.1.1.1.1.1]
      · simp_all [zmodToVec_add_apply]
      · simp_all [zmodToVec_add_apply]
      · simp_all [zmodToVec_add_apply]
      · simp_all [zmodToVec_add_apply]
      · simp_all [zmodToVec_add_apply]
    · simp_all [zmodToVec_add_apply]
    · simp_all [zmodToVec_add_apply]
    · simp_all [zmodToVec_add_apply]
  smul_mem' c a ha := by
    rcases zmod2_eq_one_or_zero c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq]; fin_cases v <;> decide
    · simpa only [one_smul] using ha

private theorem ce11PreSub_query_mem (u c : Fin 9) (b : Bool) (h : ce11.child u b = c.val) :
    vecZMod (ce11.nodes u).query ∈ ce11PreSub c := by
  have hall : ∀ (u' c' : Fin 9) (b' : Bool), ce11.child u' b' = c'.val →
      ce11PreCheck c' (zmodToVec (vecZMod (ce11.nodes u').query)) = true := by decide
  exact hall u c b h

private theorem ce11PreSub_edge_closed (u c : Fin 9) (b : Bool) (h : ce11.child u b = c.val) :
    ce11PreSub u ≤ ce11PreSub c ∧
    vecZMod (ce11.nodes u).query ∈ ce11PreSub c := by
  refine ⟨?_, ce11PreSub_query_mem u c b h⟩
  rcases c with ⟨cv, hcv⟩
  fin_cases u <;> cases b <;>
    simp only [LinearBP.child, ce11, ce11Nodes, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    first
    | (exfalso; omega)
    | (subst h
       intro w hw
       dsimp only [ce11PreSub, SetLike.mem_coe, Submodule.mem_mk, AddSubmonoid.mem_mk,
         AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, ce11PreCheck] at hw ⊢
       simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw ⊢
       simp_all)

private theorem ce11PreSub_mono {u v : Nat} (hr : CanReach ce11 u v) (hu : u < 9) (hv : v < 9) :
    ce11PreSub ⟨u, hu⟩ ≤ ce11PreSub ⟨v, hv⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil _ _ => exact le_refl _
  | @cons a w _ ha b hc rest ih =>
      have hwlt : w < 9 := Nat.lt_of_le_of_lt rest.start_le_end hv
      have hed := (ce11PreSub_edge_closed ⟨a, ha⟩ ⟨w, hwlt⟩ b hc).1
      exact hed.trans (ih hwlt hv)

private theorem preSubspace_le_ce11PreSub (v : Fin 9) : PreSubspace ce11 v.val ≤ ce11PreSub v := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨u, b, _, huc, rfl⟩
  have hclt : ce11.child u b < 9 := Nat.lt_of_le_of_lt huc.le_and_lt.1 v.isLt
  have hed := (ce11PreSub_edge_closed u ⟨ce11.child u b, hclt⟩ b rfl).2
  exact ce11PreSub_mono huc hclt v.isLt hed

private theorem ce11PostSub_edge_le (u c : Fin 9) (b : Bool) (h : ce11.child u b = c.val) :
    ce11PostSub c ≤ ce11PostSub u := by
  rcases c with ⟨cv, hcv⟩
  fin_cases u <;> cases b <;>
    simp only [LinearBP.child, ce11, ce11Nodes, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    first
    | (exfalso; omega)
    | (subst h
       intro w hw
       dsimp only [ce11PostSub, SetLike.mem_coe, Submodule.mem_mk, AddSubmonoid.mem_mk,
         AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, ce11PostCheck] at hw ⊢
       simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw ⊢
       simp_all)

private theorem ce11PostSub_query_mem (u : Fin 9) :
    vecZMod (ce11.nodes u).query ∈ ce11PostSub u := by
  fin_cases u <;> change ce11PostCheck _ (zmodToVec (vecZMod (ce11.nodes _).query)) = true <;> decide

private theorem ce11PostSub_anti {u v : Nat} (hr : CanReach ce11 u v) (hu : u < 9) (hv : v < 9) :
    ce11PostSub ⟨v, hv⟩ ≤ ce11PostSub ⟨u, hu⟩ := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil _ _ => exact le_refl _
  | @cons a w _ ha b hc rest ih =>
      have hwlt : w < 9 := Nat.lt_of_le_of_lt rest.start_le_end hv
      have hed := ce11PostSub_edge_le ⟨a, ha⟩ ⟨w, hwlt⟩ b hc
      exact (ih hwlt hv).trans hed

private theorem postSubspace_le_ce11PostSub (v : Fin 9) : PostSubspace ce11 v.val ≤ ce11PostSub v := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨u, hvu, rfl⟩
  exact ce11PostSub_anti hvu v.isLt u.isLt (ce11PostSub_query_mem u)

/-- `ce11` is strongly read-once (`IsStronglyReadOnce ce11`). -/
theorem ce11_isStronglyReadOnce : IsStronglyReadOnce ce11 := by
  have hq0 : ∀ v : Fin 9, (ce11.nodes v).query ≠ vecZero 7 := by decide
  refine ⟨fun v _ => hq0 v, fun v _ => ?_⟩
  rw [eq_bot_iff]
  intro w ⟨hwPre, hwPost⟩
  have hmem1 := preSubspace_le_ce11PreSub v hwPre
  have hmem2 := postSubspace_le_ce11PostSub v hwPost
  have hvec : zmodToVec w = vecZero 7 := funext fun i => by
    fin_cases v <;> simp only [ce11PreSub, ce11PostSub, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, ce11PreCheck, ce11PostCheck,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem1 hmem2 <;>
      fin_cases i <;> simp_all [vecZero]
  have := congrArg vecZMod hvec
  rwa [vecZMod_zmodToVec, vecZMod_zero] at this

/-- **Refutation of Printed `Lemma 16` (`[P2-GPT22-E7]` / `[F-GPT22-2]`):**
For `ce11` over `𝔽₂^7` (where `b = 8` is a genuine inner node querying `x_7`), no multipath
completion `Q_ms ≤ PreSubspace ce11 8` completing `PreSubspace ce11 8` along edge `6 →₁ 8` can
preserve `Pre ⊓ (Post ⊔ Q_ms) = ⊥` at both `u₁ = 2` and `u₂ = 3`. -/
theorem gpt22_lemma16_strongly_ro_refutation (Q_ms : LinearSubspace 7)
    (hPre8 : Q_ms ≤ PreSubspace ce11 8)
    (hCover : PreSubspace ce11 8 ≤
      PreSubspace ce11 6 ⊔ Submodule.span (ZMod 2) {vecZMod (ce11.nodes ⟨6, by decide⟩).query} ⊔ Q_ms) :
    ¬ (PreSubspace ce11 2 ⊓ (PostSubspace ce11 2 ⊔ Q_ms) = ⊥ ∧
       PreSubspace ce11 3 ⊓ (PostSubspace ce11 3 ⊔ Q_ms) = ⊥) := by
  rintro ⟨hDisj2, hDisj3⟩
  let e : Fin 7 → Fin 7 → ZMod 2 := fun i => vecZMod (vecUnit 7 i)
  have h01 : CanReach ce11 0 1 := .step (u := 0) (by decide) false rfl
  have h07 : CanReach ce11 0 7 := h01.trans (.step (u := 1) (by decide) true rfl)
  have he3_pre8 : e 3 ∈ PreSubspace ce11 8 :=
    Submodule.subset_span ⟨⟨7, by decide⟩, true, h07, .refl ce11 (by decide), rfl⟩
  have hcov := hCover he3_pre8
  rcases Submodule.mem_sup.mp hcov with ⟨lhs, hlhs, qstar, hqstar_ms, hsum⟩
  have hlhs_coord : lhs 3 = 0 := by
    rcases Submodule.mem_sup.mp hlhs with ⟨a, ha, b, hb, rfl⟩
    have ha' := preSubspace_le_ce11PreSub ⟨6, by decide⟩ ha
    dsimp only [ce11PreSub, ce11PreCheck] at ha'
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, Bool.not_eq_true'] at ha'
    have ha3 : a 3 = 0 := by
      rcases zmod2_eq_one_or_zero (a 3) with h0 | h1; exact h0
      exfalso; have : zmodToVec a 3 = true := by simp [zmodToVec, h1]
      simp_all
    rcases Submodule.mem_span_singleton.mp hb with ⟨c, rfl⟩
    have hq3 : (vecZMod (ce11.nodes ⟨6, by decide⟩).query) 3 = 0 := by decide
    simp [Pi.add_apply, Pi.smul_apply, ha3, hq3]
  have hqstar3 : qstar 3 = 1 := by
    have h3 := congrFun hsum 3
    simp only [Pi.add_apply, hlhs_coord, zero_add] at h3
    rw [h3]; decide
  have hqstar_pre : qstar ∈ ce11PreSub ⟨8, by decide⟩ :=
    preSubspace_le_ce11PreSub ⟨8, by decide⟩ (hPre8 hqstar_ms)
  have hq4 : qstar 4 = 0 := by
    dsimp only [ce11PreSub, ce11PreCheck] at hqstar_pre
    rcases zmod2_eq_one_or_zero (qstar 4) with h0 | h1; exact h0
    exfalso; have : zmodToVec qstar 4 = true := by simp [zmodToVec, h1]
    simp_all
  have hq6 : qstar 6 = 0 := by
    dsimp only [ce11PreSub, ce11PreCheck] at hqstar_pre
    rcases zmod2_eq_one_or_zero (qstar 6) with h0 | h1; exact h0
    exfalso; have : zmodToVec qstar 6 = true := by simp [zmodToVec, h1]
    simp_all
  have he_post2 : ∀ i ∈ ({2, 3, 5} : Finset (Fin 7)), e i ∈ PostSubspace ce11 2 := fun i hi => by
    fin_cases hi
    · exact Submodule.subset_span ⟨⟨2, by decide⟩, .refl ce11 (by decide), rfl⟩
    · exact Submodule.subset_span ⟨⟨4, by decide⟩, .step (u := 2) (by decide) false rfl, rfl⟩
    · exact Submodule.subset_span ⟨⟨6, by decide⟩, .step (u := 2) (by decide) true rfl, rfl⟩
  have hpre2_basis : e 0 ∈ PreSubspace ce11 2 ∧ e 1 ∈ PreSubspace ce11 2 :=
    ⟨Submodule.subset_span ⟨⟨0, by decide⟩, false, .refl ce11 (by decide),
       .step (u := 1) (by decide) false rfl, rfl⟩,
     Submodule.subset_span ⟨⟨1, by decide⟩, false, h01, .refl ce11 (by decide), rfl⟩⟩
  have hdecomp : qstar = qstar 0 • e 0 + qstar 1 • e 1 + qstar 2 • e 2 + qstar 3 • e 3 + qstar 5 • e 5 := by
    ext i; fin_cases i <;> simp [e, vecZMod, vecUnit, hq4, hq6]
  have h01 : qstar 0 • e 0 + qstar 1 • e 1 = 0 := by
    have hmem_pre : qstar 0 • e 0 + qstar 1 • e 1 ∈ PreSubspace ce11 2 :=
      (PreSubspace ce11 2).add_mem ((PreSubspace ce11 2).smul_mem _ hpre2_basis.1)
        ((PreSubspace ce11 2).smul_mem _ hpre2_basis.2)
    have hmem_post : e 3 + qstar 2 • e 2 + qstar 5 • e 5 ∈ PostSubspace ce11 2 :=
      (PostSubspace ce11 2).add_mem ((PostSubspace ce11 2).add_mem (he_post2 3 (by decide))
        ((PostSubspace ce11 2).smul_mem _ (he_post2 2 (by decide))))
        ((PostSubspace ce11 2).smul_mem _ (he_post2 5 (by decide)))
    have heq : qstar 0 • e 0 + qstar 1 • e 1 = (e 3 + qstar 2 • e 2 + qstar 5 • e 5) + qstar := by
      rw [hdecomp, hqstar3, one_smul]; ext i
      fin_cases i <;> simp [e, vecZMod, vecUnit] <;> ring_nf <;> simp [two_zmod2]
    have hmem_sup : qstar 0 • e 0 + qstar 1 • e 1 ∈ PostSubspace ce11 2 ⊔ Q_ms := by
      rw [heq]; exact Submodule.add_mem_sup hmem_post hqstar_ms
    have hinf : qstar 0 • e 0 + qstar 1 • e 1 ∈ PreSubspace ce11 2 ⊓ (PostSubspace ce11 2 ⊔ Q_ms) :=
      ⟨hmem_pre, hmem_sup⟩
    rwa [hDisj2, Submodule.mem_bot] at hinf
  have hq0 : qstar 0 = 0 := by have := congrFun h01 0; simpa [e, vecZMod, vecUnit] using this
  have hq1 : qstar 1 = 0 := by have := congrFun h01 1; simpa [e, vecZMod, vecUnit] using this
  have he0_pre3 : e 0 ∈ PreSubspace ce11 3 :=
    Submodule.subset_span ⟨⟨0, by decide⟩, true, .refl ce11 (by decide), .refl ce11 (by decide), rfl⟩
  have hpost3_items : e 2 ∈ PostSubspace ce11 3 ∧ (e 3 + e 0) ∈ PostSubspace ce11 3 ∧
      e 5 ∈ PostSubspace ce11 3 :=
    ⟨Submodule.subset_span ⟨⟨3, by decide⟩, .refl ce11 (by decide), rfl⟩,
     Submodule.subset_span ⟨⟨5, by decide⟩, .step (u := 3) (by decide) false rfl,
       by ext i; fin_cases i <;> simp [e, ce11, ce11Nodes, ce11Q5, vecZMod, vecUnit, vecXor]⟩,
     Submodule.subset_span ⟨⟨6, by decide⟩, .step (u := 3) (by decide) true rfl, rfl⟩⟩
  have he0_sup : e 0 ∈ PostSubspace ce11 3 ⊔ Q_ms := by
    have heq : e 0 = ((e 3 + e 0) + qstar 2 • e 2 + qstar 5 • e 5) + qstar := by
      rw [hdecomp, hq0, hq1, hqstar3, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      ext i; fin_cases i <;> simp [e, vecZMod, vecUnit] <;> ring_nf <;> simp [two_zmod2]
    rw [heq]
    exact Submodule.add_mem_sup
      ((PostSubspace ce11 3).add_mem ((PostSubspace ce11 3).add_mem hpost3_items.2.1
        ((PostSubspace ce11 3).smul_mem _ hpost3_items.1))
        ((PostSubspace ce11 3).smul_mem _ hpost3_items.2.2)) hqstar_ms
  have hinf3 : e 0 ∈ PreSubspace ce11 3 ⊓ (PostSubspace ce11 3 ⊔ Q_ms) := ⟨he0_pre3, he0_sup⟩
  rw [hDisj3, Submodule.mem_bot] at hinf3
  have h10 := congrFun hinf3 0
  simp [e, vecZMod, vecUnit] at h10

/-- Downstream-orthogonal repair witness on `ce11` (`[P2-GPT22-E7]` + `[P2-GPT22-E6]`):
`mkFullBP ce11` is equivalent to `ce11`, full across all inner nodes and split sinks, and
satisfies `IsDownstreamOrthogonal` (`Pre ⊓ EffPost = ⊥`). -/
theorem ce11_repaired_downstream_orthogonal :
    let P' := mkFullBP ce11
    P'.ComputesFn ce11.eval ∧ IsFullBP P' ∧ IsDownstreamOrthogonal P' :=
  let res := gpt22_lemma16_repaired_full_bp (Or.inr ce11_isStronglyReadOnce)
  ⟨res.1, res.2.1, res.2.2.2.2.2.2 ce11_isStronglyReadOnce⟩

end PNP.GPT22FullBPAndRefutationCore
